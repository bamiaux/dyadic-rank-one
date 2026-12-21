module

public import Dyadic.RankOne.RamRootFreeOperands
import Mathlib.Tactic.Ring

@[expose] public section

namespace Dyadic.RamRootFree
open Dyadic.RankOne
variable {n w : ℕ}



theorem mask_val (x : BitVec w) (k : ℕ) :
    (x &&& BitVec.ofNat w (2^k-1)).toNat = x.toNat % 2^k := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat]
  conv => lhs; lhs; rw [← Nat.mod_eq_of_lt x.isLt]
  rw [← Nat.and_mod_two_pow, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.mod_le _ _) x.isLt)]

private theorem mask_one (x : BitVec w) (hw : 1 ≤ w) :
    x &&& BitVec.ofNat w 7 = BitVec.ofNat w 1 ↔ x.toNat % 8 = 1 := by
  have one : (BitVec.ofNat w 1).toNat = 1 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))]
  have m : (x &&& BitVec.ofNat w 7).toNat = x.toNat % 8 := mask_val x 3
  exact ⟨fun h => by rw [← m,h,one], fun h => BitVec.eq_of_toNat_eq (by rw [m,h,one])⟩

set_option maxRecDepth 4096 in
private theorem block439 :
    prog 439 = .movD 7 0 ∧
    prog 440 = .movC 6 3 ∧
    prog 441 = .constD 1 7 ∧
    prog 442 = .andD 0 0 1 ∧
    prog 443 = .constD 1 1 ∧
    prog 444 = .eqD 12 0 1 ∧
    prog 445 = .jumpIfC 12 449 ∧
    prog 446 = .jump 42 := by decide

theorem pivot_dispatch (x : RamState n w) (hp : x.pc = 439) (hs : x.st = .running)
    (hw : 1 ≤ w) :
    let ok := (x.data 0).toNat % 8 = 1
    let y := runStepsAt prog (if ok then 7 else 8) x
    y.st = .running ∧ y.pc = (if ok then 449 else 42) ∧
    y.ctrl 6 = x.ctrl 3 ∧ y.data 7 = x.data 0 ∧ y.data 3 = x.data 3 := by
  obtain ⟨f439, f440, f441, f442, f443, f444, f445, f446⟩ := block439
  by_cases h : (x.data 0).toNat % 8 = 1 <;>
    simp +decide only [runStepsAt, stepAt, ramNextPc, hp, hs, Nat.reduceAdd,
    Function.update_apply, ↓reduceIte, f439, f440, f441, f442, f443, f444, f445, f446, mask_one _ hw, h, true_and]

/-- Segments use actual traces. Stop PCs need not be adjacent. -/
structure Segment (x y : RamState n w) (steps reads : ℕ) : Prop where
  run : runStepsAt prog steps x = y
  loads : (loadAddrsAt prog steps x).length ≤ reads
  running : ∀ t < steps, (runStepsAt prog t x).st = .running

theorem Segment.thenRun {x y z : RamState n w} {a b c d : ℕ}
    (l : Segment x y a b) (r : Segment y z c d) : Segment x z (a+c) (b+d) := by
  constructor
  · rw [runStepsAt_add,l.run,r.run]
  · rw [loadAddrsAt_add,l.run,List.length_append]
    exact Nat.add_le_add l.loads r.loads
  · intro t ht
    by_cases h : t < a
    · exact l.running t h
    · rw [show t = a + (t-a) by omega,runStepsAt_add,l.run]
      exact r.running _ (by omega)

theorem Segment.of_running (x : RamState n w) (k b : ℕ)
    (h : (runStepsAt prog k x).st = .running)
    (hl : (loadAddrsAt prog k x).length ≤ b) :
    Segment x (runStepsAt prog k x) k b := by
  refine ⟨rfl,hl,?_⟩
  intro t ht
  by_contra hn
  rw [show k = t + (k-t) by omega,runStepsAt_add,runStepsAt_of_not_running hn] at h
  exact hn h

set_option maxRecDepth 4096 in
private theorem block779 :
    prog 779 = .mulD 0 0 7 ∧
    prog 780 = .mulD 5 5 6 ∧
    prog 781 = .cmpEQC 12 3 4 ∧
    prog 782 = .jumpIfC 12 784 ∧
    prog 783 = .addD 5 5 5 ∧
    prog 784 = .subD 0 0 5 := by decide

theorem square_frame (x : RamState n w) (hp : x.pc = 779) (hs : x.st = .running) :
    let k := if x.ctrl 3 = x.ctrl 4 then 5 else 6
    let y := runStepsAt prog k x
    y.ctrl 11 = x.ctrl 11 ∧ y.ctrl 2 = x.ctrl 2 ∧ Segment x y k 0 := by
  suffices hh : let k := if x.ctrl 3 = x.ctrl 4 then 5 else 6
                let y := runStepsAt prog k x
                y.ctrl 11 = x.ctrl 11 ∧ y.ctrl 2 = x.ctrl 2 ∧ y.st = .running ∧
                  loadAddrsAt prog k x = [] by
    exact ⟨hh.1, hh.2.1, Segment.of_running _ _ _ hh.2.2.1 (by rw [hh.2.2.2]; exact le_rfl)⟩
  obtain ⟨a,b,c,d,e,f⟩ := block779
  by_cases h : x.ctrl 3 = x.ctrl 4 <;>
      simp +decide only [↓reduceIte, Nat.reduceAdd, true_and, List.nil_append, runStepsAt, loadAddrsAt, stepAt, ramNextPc, hp, hs, h,
        a,b,c,d,e,f,Function.update_apply]
set_option maxRecDepth 4096 in
private theorem block785 :
    prog 785 = .shlD 0 0 11 ∧
    prog 786 = .shrD 0 0 11 ∧
    prog 787 = .constD 4 0 ∧
    prog 788 = .eqD 12 0 4 ∧
    prog 789 = .cmpLTC 12 12 2 ∧
    prog 790 = .jumpIfC 12 42 := by decide

theorem compare_segment (x : RamState n w) (hp : x.pc = 785) (hs : x.st = .running)
    (ho : x.ctrl 2 = 1) (he : x.ctrl 11 < w) :
    Segment x (runStepsAt prog 6 x) 6 0 := by
  apply Segment.of_running _ _ _ (compare785 x hp hs ho he).1
  obtain ⟨a,b,c,d,e,f⟩ := block785
  simp +decide only [↓reduceIte, Nat.reduceAdd, List.nil_append, loadAddrsAt, stepAt,
    ramNextPc, hp, hs, he, a,b,c,d,e,f,Function.update_apply]

theorem square_finish {r : ℕ} (hr : r ≤ w) (T : FormalQuadraticForm n r)
    (j k l : Fin n) (x : RamState n w)
    (hp : x.pc = 779) (hs : x.st = .running)
    (hk : x.ctrl 3 = k.val) (hl : x.ctrl 4 = l.val)
    (d0 : residue r (x.data 0) = T s(k,l))
    (d5 : residue r (x.data 5) = RootFree.squareRow T j k)
    (d6 : residue r (x.data 6) = RootFree.squareRow T j l)
    (d7 : residue r (x.data 7) = T s(j,j))
    (he : x.ctrl 11 < w) (hw : w - x.ctrl 11 = r) (ho : x.ctrl 2 = 1) :
    let steps := (if k = l then 5 else 6) + 6
    let y := runStepsAt prog steps x
    Segment x y steps 0 ∧ y.st = .running ∧
    y.pc = (if T s(j,j) * T s(k,l) =
      formalProduct (RootFree.squareRow T j) (RootFree.squareRow T j) s(k,l)
      then 791 else 42) := by
  obtain ⟨p,s,_,val⟩ := square_residue hr T j k l x hp hs hk hl d0 d5 d6 d7
  have hf := square_frame x hp hs
  simp only [hk,hl,Fin.val_inj] at hf
  dsimp only
  rw [runStepsAt_add]
  generalize runStepsAt prog (if k = l then 5 else 6) x = z at *
  obtain ⟨h11,h2,seg⟩ := hf
  have hz : z.ctrl 11 < w := h11.trans_lt he
  have one := h2.trans ho
  have h := compare785 z p s one hz
  have eq : residue (w-z.ctrl 11) (z.data 0) = 0 ↔
      T s(j,j) * T s(k,l) = formalProduct (RootFree.squareRow T j) (RootFree.squareRow T j) s(k,l) := by
    have e : w-z.ctrl 11 = r := by rw [h11,hw]
    subst r
    rw [e,val,sub_eq_zero]
  simp only [eq] at h
  exact ⟨seg.thenRun (compare_segment z p s one hz), h⟩

end Dyadic.RamRootFree
