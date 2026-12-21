module

import Dyadic.RankOne.Constructive
public meta import Dyadic.RankOne.Constructive

/-! Small exhaustive comparisons and focused constructive regressions. -/

open Dyadic.RankOne

namespace ExhaustiveCheck

abbrev R (w : Nat) := DyadicRing w

def values (w : Nat) : List (R w) := (List.range (2 ^ w)).map fun k => (k : R w)

def i0 : Fin 2 := ⟨0, by decide⟩
def i1 : Fin 2 := ⟨1, by decide⟩

def form2 {w : Nat} (a b c : R w) : FormalQuadraticForm 2 w := fun p =>
  if p = s(i0, i0) then a else if p = s(i0, i1) then b else c

def vec2 {w : Nat} (a b : R w) : CoeffVector 2 w := fun i =>
  if i = i0 then a else b

namespace PolarExamples

abbrev R4 := R 4
def crossL : CoeffVector 2 4 := vec2 (1 : R4) 3
def crossM : CoeffVector 2 4 := vec2 (2 : R4) 1
def crossP : FormalQuadraticForm 2 4 := formalProduct crossL crossM
def crossD0 : CoeffVector 2 4 := doubledEntry crossP i0
def crossD1 : CoeffVector 2 4 := doubledEntry crossP i1
def crossA : R4 := crossP s(i0,i0)
def crossB : R4 := crossP s(i0,i1)
def crossT : R4 := 3
def crossDelta : R4 := crossB - 2 * crossA * crossT
def crossE : CoeffVector 2 4 := fun k => crossD1 k - crossT * crossD0 k
def crossG : CoeffVector 2 4 := fun k => crossDelta * crossD0 k - crossA * crossE k
def crossX : CoeffVector 2 4 := fun k => 3 * crossE k
def crossY : CoeffVector 2 4 := fun k => crossD0 k - crossA * crossX k

#guard crossP s(i0,i0) = (2 : R4)
#guard crossP s(i0,i1) = (7 : R4)
#guard crossP s(i1,i1) = (3 : R4)
#guard crossA * crossT ^ 2 - crossB * crossT + crossP s(i1,i1) = 0
#guard crossDelta = (11 : R4)
#guard (5 : R4) * 13 = 1
#guard crossX i0 = (1 : R4)
#guard crossX i1 = (3 : R4)
#guard crossY i0 = (2 : R4)
#guard crossY i1 = (1 : R4)
#guard decide (formalProduct crossX crossY s(i0,i0) = crossP s(i0,i0)) = true
#guard decide (formalProduct crossX crossY s(i0,i1) = crossP s(i0,i1)) = true
#guard decide (formalProduct crossX crossY s(i1,i1) = crossP s(i1,i1)) = true

abbrev R3 := R 3
def diagL : CoeffVector 2 3 := vec2 (1 : R3) 2
def diagM : CoeffVector 2 3 := vec2 (1 : R3) 4
def diagP : FormalQuadraticForm 2 3 := formalProduct diagL diagM
def diagC : CoeffVector 2 3 := centerVector diagP i0
def diagH : CoeffVector 2 3 := diagM i0 • diagL - diagC
def diagSquareError : FormalQuadraticForm 2 3 :=
  formalProduct diagC diagC - diagP s(i0,i0) • diagP

#guard diagP s(i0,i0) = (1 : R3)
#guard diagP s(i0,i1) = (6 : R3)
#guard diagP s(i1,i1) = (0 : R3)
#guard diagC i0 = (1 : R3)
#guard diagC i1 = (3 : R3)
#guard doubledEntry diagP i0 = (2 : R3) • diagC
#guard diagH i0 = (0 : R3)
#guard diagH i1 = (7 : R3)
#guard decide (diagSquareError s(i0,i0) = formalProduct diagH diagH s(i0,i0)) = true
#guard decide (diagSquareError s(i0,i1) = formalProduct diagH diagH s(i0,i1)) = true
#guard decide (diagSquareError s(i1,i1) = formalProduct diagH diagH s(i1,i1)) = true
#guard decide (formalProduct (diagC + diagH) (diagC - diagH) s(i0,i0) = diagP s(i0,i0)) = true
#guard decide (formalProduct (diagC + diagH) (diagC - diagH) s(i0,i1) = diagP s(i0,i1)) = true
#guard decide (formalProduct (diagC + diagH) (diagC - diagH) s(i1,i1) = diagP s(i1,i1)) = true

end PolarExamples

def productEq2 {w : Nat} (u v : CoeffVector 2 w) (Q : FormalQuadraticForm 2 w) : Bool :=
  decide (formalProduct u v s(i0, i0) = Q s(i0, i0)) &&
  decide (formalProduct u v s(i0, i1) = Q s(i0, i1)) &&
  decide (formalProduct u v s(i1, i1) = Q s(i1, i1))

def factors2 (w : Nat) : List (CoeffVector 2 w) :=
  (values w).flatMap fun a => (values w).map fun b => vec2 a b

def brute2 {w : Nat} (Q : FormalQuadraticForm 2 w) : Bool :=
  (factors2 w).any fun u => (factors2 w).any fun v => productEq2 u v Q

def solverMatches2 {w : Nat} (hw : 1 ≤ w) (Q : FormalQuadraticForm 2 w) : Bool :=
  match factorRankOne? (by decide) hw Q with
  | none => !(brute2 Q)
  | some (u, v) => brute2 Q && productEq2 u v Q

def allFormsMatch2 (w : Nat) (hw : 1 ≤ w) : Bool :=
  (values w).all fun a => (values w).all fun b => (values w).all fun c =>
    solverMatches2 hw (form2 a b c)

def returnedPairCorrect2 {w : Nat} (hw : 1 ≤ w)
    (Q : FormalQuadraticForm 2 w) : Bool :=
  match factorRankOne? (by decide) hw Q with
  | none => false
  | some (u, v) => productEq2 u v Q

def returnsNone2 (w : Nat) (hw : 1 ≤ w)
    (Q : FormalQuadraticForm 2 w) : Bool :=
  match factorRankOne? (by decide) hw Q with
  | none => true
  | some _ => false

def i2 : Fin 3 := ⟨2, by decide⟩
def j0 : Fin 3 := ⟨0, by decide⟩
def j1 : Fin 3 := ⟨1, by decide⟩

def form3 {w : Nat} (a b c d e f : R w) : FormalQuadraticForm 3 w := fun p =>
  if p = s(j0, j0) then a else if p = s(j0, j1) then b else
  if p = s(j0, i2) then c else if p = s(j1, j1) then d else
  if p = s(j1, i2) then e else f

def vec3 {w : Nat} (a b c : R w) : CoeffVector 3 w := fun i =>
  if i = j0 then a else if i = j1 then b else c

def productEq3 {w : Nat} (u v : CoeffVector 3 w)
    (Q : FormalQuadraticForm 3 w) : Bool :=
  decide (formalProduct u v s(j0, j0) = Q s(j0, j0)) &&
  decide (formalProduct u v s(j0, j1) = Q s(j0, j1)) &&
  decide (formalProduct u v s(j0, i2) = Q s(j0, i2)) &&
  decide (formalProduct u v s(j1, j1) = Q s(j1, j1)) &&
  decide (formalProduct u v s(j1, i2) = Q s(j1, i2)) &&
  decide (formalProduct u v s(i2, i2) = Q s(i2, i2))

def returnedPairCorrect3 {w : Nat} (hw : 1 ≤ w)
    (Q : FormalQuadraticForm 3 w) : Bool :=
  match factorRankOne? (by decide) hw Q with
  | none => false
  | some (u, v) => productEq3 u v Q

def factors3 (w : Nat) : List (CoeffVector 3 w) :=
  (values w).flatMap fun a => (values w).flatMap fun b =>
    (values w).map fun c => vec3 a b c

def brute3 {w : Nat} (Q : FormalQuadraticForm 3 w) : Bool :=
  (factors3 w).any fun u => (factors3 w).any fun v => productEq3 u v Q

def solverMatches3 {w : Nat} (hw : 1 ≤ w)
    (Q : FormalQuadraticForm 3 w) : Bool :=
  match factorRankOne? (by decide) hw Q with
  | none => !(brute3 Q)
  | some (u, v) => brute3 Q && productEq3 u v Q

def allFormsMatch3 (w : Nat) (hw : 1 ≤ w) : Bool :=
  (values w).all fun a => (values w).all fun b => (values w).all fun c =>
  (values w).all fun d => (values w).all fun e => (values w).all fun f =>
    solverMatches3 hw (form3 a b c d e f)

def form1 {w : Nat} (a : R w) : FormalQuadraticForm 1 w := fun _ => a

def vec1 {w : Nat} (a : R w) : CoeffVector 1 w := fun _ => a

def productEq1 {w : Nat} (u v : CoeffVector 1 w) (Q : FormalQuadraticForm 1 w) : Bool :=
  decide (formalProduct u v s((0 : Fin 1), (0 : Fin 1)) = Q s((0 : Fin 1), (0 : Fin 1)))

def factors1 (w : Nat) : List (CoeffVector 1 w) :=
  (values w).map vec1

def brute1 {w : Nat} (Q : FormalQuadraticForm 1 w) : Bool :=
  (factors1 w).any fun u => (factors1 w).any fun v => productEq1 u v Q

def solverMatches1 {w : Nat} (hw : 1 ≤ w) (Q : FormalQuadraticForm 1 w) : Bool :=
  match factorRankOne? (by decide) hw Q with
  | none => !(brute1 Q)
  | some (u, v) => brute1 Q && productEq1 u v Q

def allFormsMatch1 (w : Nat) (hw : 1 ≤ w) : Bool :=
  (values w).all fun a => solverMatches1 hw (form1 a)

#guard allFormsMatch1 1 (by decide) = true
#guard allFormsMatch1 2 (by decide) = true
#guard allFormsMatch1 3 (by decide) = true
#guard allFormsMatch2 1 (by decide) = true
#guard allFormsMatch2 2 (by decide) = true
#guard allFormsMatch2 3 (by decide) = true
#guard allFormsMatch3 1 (by decide) = true
#guard factorRankOne? (by decide) (by decide)
    (0 : FormalQuadraticForm 1 1) = some (canonicalFirstBasis 1 1, 0)
#guard factorRankOne? (by decide) (by decide)
    (0 : FormalQuadraticForm 2 3) = some (canonicalFirstBasis 2 3, 0)
#guard returnedPairCorrect2 (by decide) (form2 (1 : R 4) 0 (-9))
#guard returnedPairCorrect2 (by decide) (form2 (2 : R 4) 0 (-18))
#guard returnedPairCorrect2 (by decide) (form2 (1 : R 5) 0 (-16))
#guard returnedPairCorrect2 (by decide) (form2 (1 : R 6) 0 (-16))
#guard returnedPairCorrect3 (by decide)
    (form3 (1 : R 5) 0 0 (-4) (-8) (-4))
#guard returnsNone2 2 (by decide) (form2 (1 : R 2) 0 1)

#eval allFormsMatch1 1 (by decide)
#eval allFormsMatch1 2 (by decide)
#eval allFormsMatch1 3 (by decide)
#eval allFormsMatch2 1 (by decide)
#eval allFormsMatch2 2 (by decide)
#eval allFormsMatch2 3 (by decide)
#eval allFormsMatch3 1 (by decide)
#eval returnedPairCorrect2 (by decide) (form2 (1 : R 4) 0 (-9))
#eval returnedPairCorrect2 (by decide) (form2 (2 : R 4) 0 (-18))
#eval returnedPairCorrect2 (by decide) (form2 (1 : R 5) 0 (-16))
#eval returnedPairCorrect2 (by decide) (form2 (1 : R 6) 0 (-16))
#eval returnedPairCorrect3 (by decide) (form3 (1 : R 5) 0 0 (-4) (-8) (-4))
#eval returnsNone2 2 (by decide) (form2 (1 : R 2) 0 1)

end ExhaustiveCheck
