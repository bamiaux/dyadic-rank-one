module

public import Dyadic.RankOne.RamRootFreeCross

@[expose] public section

namespace Dyadic.RamRootFree
open Dyadic.RankOne
variable {n w : ℕ}

variable {e : ℕ} {Q : FormalQuadraticForm n w}
variable {x y : RamState n w}

structure HalfCode (p : ℕ) (u : Fin 16) (d : Fin 8) : Prop where
  a : prog p = .movD d 3
  b : prog (p+1) = .cmpEQC 12 u 5
  c : prog (p+2) = .jumpIfC 12 (p+19)
  order : OrderCode (p+3) 5 u
  read : ReadCode (p+3+6) d
  shift : prog (p+18) = .shrD d d 2
  ne : d ≠ 3

theorem centerGet {p : ℕ} {u : Fin 16} {d : Fin 8} (hw : 1 < w)
    (h : Live Q e p x) (code : HalfCode p u d) (i j : Fin n)
    (hi : x.ctrl 5 = i.val) (hj : x.ctrl u = j.val)
    (a : residue (w-e) (x.data 3) = activeFormAt Q e h.lt.le s(i,i)) :
    ∃ z, Path x z 19 ∧ Live Q e (p+19) z ∧ Keep x z ∧
      residue (w-e) (z.data d) = centerVector (activeFormAt Q e h.lt.le) i j ∧
      ∀ r, r ≠ d → z.data r = x.data r := by
  obtain ⟨f,g,k,o,r,l,_⟩ := code
  have gate : let y := runStepsAt prog 3 x
              y.pc = (if j = i then p+19 else p+3) ∧ y.st = .running ∧ Keep x y ∧
                y.data = Function.update x.data d (x.data 3) := by
    by_cases q : j = i <;>
      simp +decide only [runStepsAt,stepAt,ramNextPc,h.pc,h.st,hi,hj,
        Nat.add_assoc,Nat.reduceAdd,Function.update_self,Fin.val_inj,q,
        ↓reduceIte,f,g,k,true_and,and_true] <;> intro t ht <;> simp [show t ≠ 12 by omega]
  have pre : Path x (runStepsAt prog 3 x) 3 := ⟨3,le_rfl,rfl⟩
  generalize runStepsAt prog 3 x = y at *
  obtain ⟨pc,st,fr,dy⟩ := gate
  unfold centerVector centerCoordinate
  split at pc
  next eq =>
    subst j
    refine ⟨y,pre.weaken (by decide),h.move pre pc st fr,fr,?_,?_⟩
    · simpa only [dy, Function.update_self, ↓reduceIte] using a
    · intro t ht; simp [dy,ht]
  next ne =>
    obtain ⟨z,t,s',fz,dz⟩ := loadWord (h.move pre pc st fr) 5 u d i j o r
      ((fr 5 (by decide)).trans hi) ((fr u (Or.inl o.hv)).trans hj)
    have step : stepAt prog z =
        {z with pc := z.pc+1, data := Function.update z.data d (z.data d >>> z.ctrl 2)} :=
      stepAt_shrD s'.st (by rw [s'.pc]; exact l) (by rw [s'.one]; exact hw)
    have tail : Path z (stepAt prog z) 1 := ⟨1,le_rfl,rfl⟩
    have same : Keep z (stepAt prog z) := by rw [step]; intro _ _; rfl
    refine ⟨_,(pre.chain t).chain tail,s'.move tail (by rw [step]; exact congrArg (· + 1) s'.pc)
      (by rw [step]; exact s'.st) same,(fr.trans fz).trans same,?_,?_⟩
    · simp only [step,Function.update_self,s'.one,dz,ne,↓reduceIte]
      exact half_shifted _ _ (valShift Q h.lt _)
    · intro a ha; simp [step,dz,dy,ha]

end Dyadic.RamRootFree
