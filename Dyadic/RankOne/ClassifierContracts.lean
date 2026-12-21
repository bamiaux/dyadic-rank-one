module

public import Challenge

@[expose] public section

/-!
# Exact classifier contracts

These are mathematical specifications of complete coset covers. Their list
length bounds concern the supplied cover; duplicate freedom and base
canonicalization are separate properties.
-/

namespace Dyadic.RankOne

/-- A scalar coset `base + 2^power Rw`, with power at most the width. -/
structure ScalarDyadicCoset (w : ℕ) where
  base : DyadicRing w
  power : ℕ
  power_le_width : power ≤ w
  deriving DecidableEq

namespace ScalarDyadicCoset

/-- Membership in the full scalar coset, not just its base representative. -/
def Contains (coset : ScalarDyadicCoset w) (x : DyadicRing w) : Prop :=
  ∃ t, x = coset.base + (2 : DyadicRing w) ^ coset.power * t

end ScalarDyadicCoset

/-- A vector coset with one common power in every coordinate. -/
structure VectorDyadicCoset (m w : ℕ) where
  base : CoeffVector m w
  power : ℕ
  power_le_width : power ≤ w
  deriving DecidableEq

namespace VectorDyadicCoset

/-- Membership in the full vector coset. -/
def Contains (coset : VectorDyadicCoset m w) (x : CoeffVector m w) : Prop :=
  ∀ i, ∃ t, x i = coset.base i + (2 : DyadicRing w) ^ coset.power * t

end VectorDyadicCoset

/-- The point set covered by a list of scalar cosets. -/
def ScalarCosetCoverContains (branches : List (ScalarDyadicCoset w))
    (x : DyadicRing w) : Prop :=
  ∃ coset ∈ branches, coset.Contains x

/-- The point set covered by a list of vector cosets. -/
def VectorCosetCoverContains (branches : List (VectorDyadicCoset m w))
    (x : CoeffVector m w) : Prop :=
  ∃ coset ∈ branches, coset.Contains x

/-- Exact linear-congruence coverage by at most one scalar coset. The zero
coefficient case is stated explicitly: all points when `r = 0`, none otherwise. -/
def ScalarLinearCoverSpec (c r : DyadicRing w)
    (branches : List (ScalarDyadicCoset w)) : Prop :=
  branches.length ≤ 1 ∧
    (∀ x, ScalarCosetCoverContains branches x ↔ c * x = r) ∧
    (c = 0 → ∀ x, ScalarCosetCoverContains branches x ↔ r = 0)

/-- Complete scalar linear-congruence classifier obligation at positive widths. -/
def ScalarLinearClassifierContract : Prop :=
  ∀ w, 1 ≤ w → ∀ c r : DyadicRing w,
    ∃ branches : List (ScalarDyadicCoset w), ScalarLinearCoverSpec c r branches

/-- A scalar coset is maximal among cosets contained in a polynomial's root set. -/
def IsMaximalScalarRootCoset (A B C : DyadicRing w)
    (coset : ScalarDyadicCoset w) : Prop :=
  (∀ x, coset.Contains x → A * x ^ 2 + B * x + C = 0) ∧
    ∀ larger : ScalarDyadicCoset w,
      (∀ x, coset.Contains x → larger.Contains x) →
      (∀ x, larger.Contains x → A * x ^ 2 + B * x + C = 0) →
        ∀ x, larger.Contains x → coset.Contains x

/-- Exact scalar quadratic roots as at most two maximal scalar cosets. -/
def ScalarQuadraticCoverSpec (A B C : DyadicRing w)
    (branches : List (ScalarDyadicCoset w)) : Prop :=
  branches.length ≤ 2 ∧
    (∀ x, ScalarCosetCoverContains branches x ↔ A * x ^ 2 + B * x + C = 0) ∧
    (∀ coset ∈ branches, IsMaximalScalarRootCoset A B C coset) ∧
    ((A = 0 ∧ B = 0 ∧ C = 0) →
      ∀ x, ScalarCosetCoverContains branches x)

/-- Complete scalar quadratic classifier obligation at positive widths. -/
def ScalarQuadraticClassifierContract : Prop :=
  ∀ w, 1 ≤ w → ∀ A B C : DyadicRing w,
    ∃ branches : List (ScalarDyadicCoset w),
      ScalarQuadraticCoverSpec A B C branches

/-- The exact Gram outer-product fiber of a matrix. -/
def IsGramOuterProduct (G : Fin m → Fin m → DyadicRing w)
    (d : CoeffVector m w) : Prop :=
  ∀ i j, G i j = d i * d j

/-- Membership in the zero-Gram fiber `2^ceil(w/2) Rw^m`. -/
def IsZeroGramFiberPoint (d : CoeffVector m w) : Prop :=
  ∀ i, ∃ t, d i = (2 : DyadicRing w) ^ ((w + 1) / 2) * t

/-- Exact Gram-fiber coverage by at most four full vector cosets. -/
def GramVectorCoverSpec (G : Fin m → Fin m → DyadicRing w)
    (branches : List (VectorDyadicCoset m w)) : Prop :=
  branches.length ≤ 4 ∧
    (∀ d, VectorCosetCoverContains branches d ↔ IsGramOuterProduct G d) ∧
    (G = 0 → ∀ d,
      VectorCosetCoverContains branches d ↔ IsZeroGramFiberPoint d)

/-- Complete Gram-fiber classifier obligation for arbitrary matrices,
including nonsymmetric targets and dimension zero. -/
def GramClassifierContract : Prop :=
  ∀ m w, 1 ≤ w → ∀ G : Fin m → Fin m → DyadicRing w,
    ∃ branches : List (VectorDyadicCoset m w), GramVectorCoverSpec G branches

/-- The exact formal-square fiber for a target form. -/
def IsFormalSquareRoot (S : FormalQuadraticForm m w)
    (y : CoeffVector m w) : Prop :=
  formalProduct y y = S

/-- Membership in the zero formal-square fiber `2^ceil(w/2) Rw^m`. -/
def IsZeroFormalSquareFiberPoint (y : CoeffVector m w) : Prop :=
  ∀ i, ∃ t, y i = (2 : DyadicRing w) ^ ((w + 1) / 2) * t

/-- Exact formal-square coverage by at most four full vector cosets. The
width-one and zero-target fibers are specified separately. -/
def FormalSquareVectorCoverSpec (S : FormalQuadraticForm m w)
    (branches : List (VectorDyadicCoset m w)) : Prop :=
  branches.length ≤ 4 ∧
    (∀ y, VectorCosetCoverContains branches y ↔ IsFormalSquareRoot S y) ∧
    (S = 0 → ∀ y,
      VectorCosetCoverContains branches y ↔ IsZeroFormalSquareFiberPoint y) ∧
    (w = 1 → ∀ y,
      VectorCosetCoverContains branches y ↔
        ((∀ i j, i ≠ j → S s(i, j) = 0) ∧
          ∀ i, y i = S s(i, i)))

/-- Complete formal-square classifier obligation at positive widths,
including dimension zero. -/
def FormalSquareClassifierContract : Prop :=
  ∀ m w, 1 ≤ w → ∀ S : FormalQuadraticForm m w,
    ∃ branches : List (VectorDyadicCoset m w),
      FormalSquareVectorCoverSpec S branches

/-- Descriptor-level `List.Nodup`; structurally different descriptors may
still denote the same scalar coset. -/
def ScalarCoverDescriptorNodup (branches : List (ScalarDyadicCoset w)) : Prop :=
  branches.Nodup

/-- Descriptor-level `List.Nodup`; structurally different descriptors may
still denote the same vector coset. -/
def VectorCoverDescriptorNodup (branches : List (VectorDyadicCoset m w)) : Prop :=
  branches.Nodup

end Dyadic.RankOne
