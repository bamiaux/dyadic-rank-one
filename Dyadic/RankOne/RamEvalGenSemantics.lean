module

public import Dyadic.RankOne.RamEvalB4
public import Dyadic.RankOne.RamEvalGenArithmetic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

namespace Dyadic.RankOne

/-- The value selected at the Eq/Ne join is the doubled coefficient of the
square target. The two machine branches share their prefix; equality selects
the second subtraction needed for the diagonal doubled-entry convention. -/
theorem ramEvalSquareGenB4Selected_spec {n w e : ℕ}
    (hm1 : 1 ≤ w - e) (hmw : w - e ≤ w) (he : e ≤ w)
    (P : FormalQuadraticForm n (w - e)) (piv sqp k : Fin n)
    (s : RamState n w)
    (hE : s.ctrl rE = e) (hM : s.ctrl rM = sqp.val)
    (hCursor : s.ctrl rCursor = k.val)
    (hCell : truncBV w (w - e) (s.data dCell) =
      enc w (centerCoordinate P piv k))
    (hX : truncBV w (w - e) (s.data dX) =
      enc w (centerCoordinate P piv sqp))
    (hOut : truncBV w (w - e) (s.data dOut) =
      enc w (P s(piv, piv) * P s(sqp, k))) :
    truncBV w (w - e)
      (if s.ctrl rM = s.ctrl rCursor then
        ramEvalSquareGenB4PrefixCell s - s.data dOut
       else ramEvalSquareGenB4PrefixCell s) =
      enc w (doubledEntry (squareTarget P piv) sqp k) := by
  have hprod : truncBV w (w - e) (s.data dCell * s.data dX) =
      enc w (centerCoordinate P piv k * centerCoordinate P piv sqp) := by
    rw [truncBV_mul_congr hm1 hmw, hCell, hX, truncBV_enc_mul hm1 hmw]
  have hsum : truncBV w (w - e)
      (s.data dCell * s.data dX + s.data dCell * s.data dX) =
      enc w (centerCoordinate P piv k * centerCoordinate P piv sqp +
        centerCoordinate P piv k * centerCoordinate P piv sqp) := by
    rw [truncBV_add_congr hm1 hmw, hprod, truncBV_enc_add hm1 hmw]
  have hbase : truncBV w (w - e) (ramEvalSquareGenB4PrefixCell s) =
      enc w ((centerCoordinate P piv k * centerCoordinate P piv sqp +
        centerCoordinate P piv k * centerCoordinate P piv sqp) -
        P s(piv, piv) * P s(sqp, k)) := by
    simp only [ramEvalSquareGenB4PrefixCell]
    rw [hE, shl_shr_eq_truncBV he, truncBV_sub_congr hm1 hmw,
      hsum, truncBV_enc_id hm1 hmw, hOut, truncBV_enc_sub hm1 hmw]
  have hmatch : (s.ctrl rM = s.ctrl rCursor) ↔ sqp = k := by
    constructor
    · intro h
      apply Fin.ext
      rw [hM, hCursor] at h
      exact h
    · intro h
      subst k
      rw [hM, hCursor]
  by_cases hEq : sqp = k
  · have hctrl : s.ctrl rM = s.ctrl rCursor := hmatch.mpr hEq
    simp only [hctrl, ite_true]
    rw [truncBV_sub_congr hm1 hmw, hbase, hOut,
      truncBV_enc_sub hm1 hmw]
    rw [doubledEntry_squareTarget]
    subst k
    simp only [doubledEntry, ite_true]
    simp only [centerCoordinate]
    ring_nf
  · have hctrl : ¬ s.ctrl rM = s.ctrl rCursor := fun h => hEq (hmatch.mp h)
    simp only [hctrl, ite_false]
    rw [hbase, doubledEntry_squareTarget]
    have hp : ¬ sqp = k := hEq
    simp [doubledEntry, hp]
    ring_nf

/-- Semantic value produced by the complete B4 residual branch. The diagonal
divisibility premise is used only to commute exact division with the diagonal
doubling convention; off-diagonal entries need no divisibility assumption. -/
theorem ramEvalSquareGenB4FullResultCell_spec {n w e s0 : ℕ}
    (hm1 : 1 ≤ w - e) (hmw : w - e ≤ w) (he : e ≤ w)
    (h2s : s0 + s0 ≤ w - e) (hr : 1 ≤ w - e - (s0 + s0))
    (P : FormalQuadraticForm n (w - e)) (piv sqp k : Fin n)
    (hdiv : 2 ^ (s0 + s0) ∣
      ((squareTarget P piv) s(sqp, sqp)).val)
    (root : Rw (w - e - (s0 + s0))) (s : RamState n w)
    (hE : s.ctrl rE = e) (hM : s.ctrl rM = sqp.val)
    (hCursor : s.ctrl rCursor = k.val)
    (hCell : truncBV w (w - e) (s.data dCell) =
      enc w (centerCoordinate P piv k))
    (hX : truncBV w (w - e) (s.data dX) =
      enc w (centerCoordinate P piv sqp))
    (hOut : truncBV w (w - e) (s.data dOut) =
      enc w (P s(piv, piv) * P s(sqp, k)))
    (hOne : truncBV w (w - e - (s0 + s0)) (s.data dOne) = enc w root) :
    truncBV w (w - e) (ramEvalSquareGenB4FullResultCell s s0 e) =
      enc w (scaleLift (by omega : s0 ≤ w - e)
        (reprLift (by omega : w - e - (s0 + s0) ≤ w - e - s0)
          (root * half (doubledEntry
            (fun p => exactDivPowTwo h2s ((squareTarget P piv) p)) sqp k)))) := by
  have hselected := ramEvalSquareGenB4Selected_spec hm1 hmw he P piv sqp k s
    hE hM hCursor hCell hX hOut
  have hphys : s0 + s0 + e = w - (w - e - (s0 + s0)) := by omega
  have hraw := ramEvalSquareResidualProduct_spec hm1 hmw h2s hphys hr
    (doubledEntry (squareTarget P piv) sqp k) root (s.data dOne)
    (if s.ctrl rM = s.ctrl rCursor then
      ramEvalSquareGenB4PrefixCell s - s.data dOut
     else ramEvalSquareGenB4PrefixCell s) hOne hselected
  have hcommute := exactDivPowTwo_doubledEntry h2s (squareTarget P piv)
    sqp k hdiv
  simpa [ramEvalSquareGenB4FullResultCell] using hraw.trans
    (congrArg (fun z => enc w (scaleLift (by omega : s0 ≤ w - e)
      (reprLift (by omega : w - e - (s0 + s0) ≤ w - e - s0)
        (root * half z)))) hcommute)

end Dyadic.RankOne
