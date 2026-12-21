module

import Dyadic.RankOne.CTZ
public meta import Dyadic.RankOne.CTZ

/-! Executable comparison of the source execution with the reference at small widths. -/

open Dyadic.RankOne

def checkWidth (w : Nat) : Bool :=
  (List.range (2 ^ w)).all fun x =>
    decide ((ctzExecute w x).state.lo = ctzBounded w x)

/-- info: true -/
#guard_msgs in
#eval checkWidth 0
/-- info: true -/
#guard_msgs in
#eval checkWidth 1
/-- info: true -/
#guard_msgs in
#eval checkWidth 3
/-- info: true -/
#guard_msgs in
#eval checkWidth 5
/-- info: true -/
#guard_msgs in
#eval checkWidth 8
