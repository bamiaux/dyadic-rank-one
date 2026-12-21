module

public import Dyadic.RankOne.RamRootFreeSquareSweep

@[expose] public section

namespace Dyadic.RamRootFree
open Dyadic.RankOne
variable {n w : ℕ}

variable {e : ℕ} {Q : FormalQuadraticForm n w}
variable {x y : RamState n w}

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


private theorem pivotFrame (h : Live Q e 439 x) (ok : (x.data 0).toNat % 8 = 1) :
    let y := runStepsAt prog 7 x
    y.ctrl 0 = n ∧ y.ctrl 2 = 1 ∧ y.ctrl 13 = e ∧ y.ctrl 5 = x.ctrl 5 ∧
    y.ctrl 15 = x.ctrl 15 ∧ y.ctrl 14 = x.ctrl 14 ∧ y.ctrl 11 = x.ctrl 11 := by
  obtain ⟨a,b,c,d,f,g,i,_⟩ := block439
  have mask : x.data 0 &&& BitVec.ofNat w 7 = BitVec.ofNat w 1 := by
    apply BitVec.eq_of_toNat_eq
    rw [show (x.data 0 &&& BitVec.ofNat w 7).toNat = _ from mask_val _ 3,show 2^3 = (8:ℕ) by decide,ok,
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by have := h.lt; omega))]
  simp +decide only [runStepsAt,stepAt,ramNextPc,h.pc,h.st,Nat.reduceAdd,Function.update_apply,
    ↓reduceIte,a,b,c,d,f,g,i,mask,h.dim,h.one,h.shift,true_and]

theorem primitiveRun {d : ℕ} {i : Fin n} (hw : 1 < w) (hd : d < w-e)
    (h : Live Q e 369 x) (r : Ready Q h.lt i d x) :
    ∃ y, Path x y (14+n*78+triangular n*216) ∧
      Answer (RootFree.primitiveSquare (Reduced Q h.lt i hd) = true) y := by
  let T := Reduced Q h.lt i hd
  obtain ⟨z,t,res⟩ := pivotScan hw hd h r
  unfold RootFree.primitiveSquare
  rcases res with ⟨no,l⟩ | ⟨j,yes,l,a,b,c⟩
  · rw [no]
    exact ⟨z,t.weaken (by omega),l.st,Or.inr ⟨by simp,l.pc⟩⟩
  rw [yes]
  have gate := pivot_dispatch z l.pc l.st (by omega)
  dsimp only at gate
  by_cases ok : (z.data 0).toNat % 8 = 1
  · have frame := pivotFrame l ok
    simp only [ok,↓reduceIte] at gate
    have p : Path z (runStepsAt prog 7 z) 7 := ⟨7,le_rfl,rfl⟩
    dsimp only at frame
    generalize runStepsAt prog 7 z = u at *
    obtain ⟨st,pc,col,v,ca⟩ := gate
    obtain ⟨dim,one,sh,row,off,sz,tot⟩ := frame
    have live : Live Q e 449 u := ⟨pc,st,p.input.trans l.mem,dim,one,sh,h.lt⟩
    have ready : Ready Q h.lt i d u := ⟨row.trans a.row,by rw [ca]; exact a.a,
      off.trans a.shift,sz.trans a.width,tot.trans a.total⟩
    obtain ⟨y,q,ans⟩ := squareSweep hw hd live ready j (col.trans b)
      (by rw [v,residue,c,ZMod.natCast_zmod_val])
    refine ⟨y,((t.chain p).chain q).weaken (by omega),ans.congr ?_⟩
    rw [c] at ok
    simp only [RootFree.squarePivot,ok,decide_true,Bool.true_and,candidateCheck,
      triangleFold_all_iff,decide_eq_true_eq,Pi.smul_apply,smul_eq_mul,SquareOK]
    simp only [eq_comm]
  · simp only [ok,↓reduceIte] at gate
    have p : Path z (runStepsAt prog 8 z) 8 := ⟨8,le_rfl,rfl⟩
    rw [c] at ok
    exact ⟨_,(t.chain p).weaken (by omega),gate.1,Or.inr ⟨by simp [RootFree.squarePivot,ok],gate.2.1⟩⟩
end Dyadic.RamRootFree
