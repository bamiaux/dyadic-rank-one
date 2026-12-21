module

public import Dyadic.RankOne.RamRootFreeDiagonal

import all Dyadic.RankOne.Constructive

@[expose] public section

namespace Dyadic.RamRootFree
open Dyadic.RankOne
variable {n w : ℕ}

variable {e : ℕ} {Q : FormalQuadraticForm n w}
variable {x y : RamState n w}

private theorem binary {m : ℕ} (hm : m = 1) (P : FormalQuadraticForm n m)
    (no : ∀ i j : Fin n, i ≠ j → ¬ IsUnit (P s(i,j))) : IsFormalRankOne P := by
  subst m
  let L : CoeffVector n 1 := fun i => P s(i,i)
  refine ⟨L,L,?_⟩
  funext p
  induction p using Sym2.ind with
  | _ i j =>
    rw [formalProduct_apply]
    split
    next eq => subst j; rw [← pow_two]; exact scalar_square_eq_self_width_one
    next ne =>
      have nz := no i j ne
      rw [isUnit_iff_odd_val (by decide),Nat.odd_iff] at nz
      have lt : (P s(i,j)).val < 2 := ZMod.val_lt _
      have zero : P s(i,j) = 0 := by
        apply ZMod.val_injective
        rw [ZMod.val_zero]; omega
      rw [zero,_root_.mul_comm (L j),← two_mul,show (2 : Rw 1) = 0 by decide,zero_mul]

set_option maxRecDepth 4096 in
private theorem fallback : prog 241 = .cmpEQC 12 1 2 ∧ prog 242 = .jumpIfC 12 41 := by decide

theorem activeRun (hn : 1 ≤ n) (hw : 1 ≤ w) (h : Live Q (formContent Q) 43 x)
    (width : x.ctrl 1 = w) (m : x.ctrl 14 = w-formContent Q) :
    ∃ y, Path x y (44+n*116+triangular n*308+11*Nat.clog 2 w) ∧ Answer (decideRankOne Q = true) y := by
  let e := formContent Q
  let P := activeFormAt Q e h.lt.le
  have lt : e < w := h.lt
  have hm : 1 ≤ w-e := by omega
  have ne := h.lt.ne
  simp only [decideRankOne,ne,↓reduceIte]
  have iff' := RootFree.primitiveTest_iff hm hn P (activeForm_primitive hw hn
    (mt (formContent_eq_width_iff_zero hw Q).mpr ne))
  obtain ⟨z,t,res⟩ := crossScan h
  rcases res with found | ⟨l,wz,mz,no⟩
  · obtain ⟨y,p,a⟩ := found_finish (he := h.lt) found
    exact ⟨y,(t.chain p).weaken (by omega),a.congr iff'.symm⟩
  have gate : let u := runStepsAt prog 2 z
              u.st = .running ∧ u.pc = (if w = 1 then 41 else 243) ∧ Keep z u := by
    obtain ⟨a,b⟩ := fallback
    by_cases one : w = 1 <;>
      simp +decide only [runStepsAt,stepAt,ramNextPc,l.pc,l.st,a,b,wz,width,l.one,
        Nat.reduceAdd,one,↓reduceIte,Function.update_self,true_and] <;>
      intro r hr <;> simp [show r ≠ 12 by omega]
  have p : Path z (runStepsAt prog 2 z) 2 := ⟨2,le_rfl,rfl⟩
  generalize runStepsAt prog 2 z = u at *
  obtain ⟨st,pc,k⟩ := gate
  split at pc
  next one =>
    exact ⟨u,(t.chain p).weaken (by omega),st,Or.inl ⟨iff'.mpr (binary (by omega) P no),pc⟩⟩
  next many =>
    have noneFound : firstOddCrossExec? P = none := by
      rw [firstOddCrossExec_eq]
      cases a : firstOddCross? P with
      | none => rfl
      | some ij =>
        obtain ⟨i,j⟩ := ij
        obtain ⟨ij,unit⟩ := firstOddCross_some_spec hm P a
        exact (no i j ij unit).elim
    obtain ⟨y,q,ans⟩ := diagonalRun (by omega) (l.move p pc st k)
      ((k 14 (by decide)).trans (mz.trans m)) noneFound
    exact ⟨y,((t.chain p).chain q).weaken (by omega),ans⟩
end Dyadic.RamRootFree
