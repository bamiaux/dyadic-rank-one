module

public import Dyadic.RankOne.RamRootFreeCTZ
public import Dyadic.RankOne.RamRootFreeScan

@[expose] public section

namespace Dyadic.RamRootFree
open Dyadic.RankOne
variable {n w : ℕ}


/-- Interface at the final outer guard of the square-target OR scan. -/
structure TargetEnd {m : ℕ} (S : FormalQuadraticForm n m) (x : RamState n w) : Prop where
  pc : x.pc = 272
  running : x.st = .running
  rows : x.ctrl 3 = x.ctrl 0
  one : x.ctrl 2 = 1
  width : x.ctrl 14 = m
  fit : x.ctrl 13 + m ≤ w
  bits : (x.data 7).toNat = aggregateFormBits S

def AfterTarget {m : ℕ} (S : FormalQuadraticForm n m) (x y : RamState n w) : Prop :=
  let d := formContent S
  y.st = .running ∧ (if d = m then y.pc = 41
    else y.ctrl 15 = d ∧ y.ctrl 0 = x.ctrl 0 ∧ y.ctrl 1 = x.ctrl 1 ∧ y.ctrl 2 = 1 ∧
      y.ctrl 5 = x.ctrl 5 ∧ y.ctrl 13 = x.ctrl 13 ∧ y.data 3 = x.data 3 ∧
      (if d % 2 = 1 then y.pc = 42 else y.pc = 369 ∧
        y.ctrl 14 = m - d ∧ y.ctrl 11 = x.ctrl 13 + d))

theorem target_exit {m : ℕ} (S : FormalQuadraticForm n m) (x : RamState n w)
    (h : TargetEnd S x) :
    ∃ t y, Segment x y t 0 ∧ t ≤ 18 + 11 * Nat.clog 2 m ∧ AfterTarget S x y := by
  obtain ⟨_,_,_,_,_,site,_⟩ := scanSites
  obtain ⟨a,b,c,d,e⟩ := site.test x h.pc h.running
  generalize runStepsAt prog 2 x = z at *
  rw [ite_eq_left h.rows] at c
  have wid : z.ctrl 14 = m := by simp +decide [d,h.width]
  have bits : (z.data 7).toNat = aggregateFormBits S := by rw [e,h.bits]
  have range : (z.data 7).toNat < 2 ^ z.ctrl 14 := by
    obtain ⟨eq,lt,_⟩ := aggregateFormBitsExecute_spec S
    rw [wid,bits,← eq]; exact lt
  obtain ⟨t,y,q,l,r⟩ := diagonalCTZ z c b (by simp +decide [d,h.one])
    (by rw [wid]; simpa +decide [d] using h.fit) range
  rw [wid] at l
  refine ⟨_,y,a.thenRun q,by omega,?_⟩
  simp +decide [AfterTarget,formContent,formContentFast,wid,d,e,h.bits] at r ⊢
  exact r

/-- Composition over any actual scan trace satisfying its row contract. -/
theorem target_rows {m : ℕ} (S : FormalQuadraticForm n m)
    (I : ℕ → RamState n w → Prop) (row cell : ℕ)
    (body : ∀ k x, I (k+1) x → ∃ t y, Segment x y t ((k+1)*3) ∧
      t ≤ row+(k+1)*cell ∧ I k y)
    (finish : ∀ x, I 0 x → TargetEnd S x) (x : RamState n w) (start : I n x) :
    ∃ t z y, Segment x y t (triangular n*3) ∧
      t ≤ n*row + triangular n*cell + 18 + 11*Nat.clog 2 m ∧
      TargetEnd S z ∧ AfterTarget S z y := by
  obtain ⟨t,z,q,b,h⟩ := triangleLoop I (fun _ => False) row cell 3
    (by
      intro k a ha
      obtain ⟨s,v,p,l,r⟩ := body k a ha
      exact ⟨s,v,p,l,Or.inl r⟩) n x start
  have hz := finish z (h.resolve_right id)
  obtain ⟨s,y,p,c,d⟩ := target_exit S z hz
  exact ⟨_,z,y,q.thenRun p,by omega,hz,d⟩

end Dyadic.RamRootFree
