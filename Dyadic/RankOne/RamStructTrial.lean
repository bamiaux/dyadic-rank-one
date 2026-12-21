module

public import Dyadic.RankOne.RamRootFreePivot

@[expose] public section

/-!
# Structured coefficient reads in the root-free decision program

This experiment compares a structured description of a packed coefficient read
with the concrete instruction table. The separate `just ram-struct-trial-check`
target checks the compiled instructions at all 30 listed sites. The decision
proof uses the instruction table directly and does not depend on this experiment.
-/

namespace Dyadic.RamRootFree
open Dyadic.RankOne
variable {n w : ℕ}


namespace Trial
inductive Stmt where
  | op (i : Instr)
  | halt (ok : Bool)
  | seq (a b : Stmt)
  | ite (c : Fin 16) (t e : Stmt)
  | whileNZ (c : Fin 16) (cond body : Stmt)
  | ifZero (c : Fin 16) (body : Stmt)

def Stmt.len : Stmt → ℕ
  | .op _ | .halt _ => 1
  | .seq a b => a.len + b.len
  | .ite _ t e => 3 + t.len + e.len
  | .whileNZ _ cond body => cond.len + 3 + body.len
  | .ifZero _ body => 1 + body.len

def Stmt.compile (base : ℕ) : Stmt → List Instr
  | .op i => [i]
  | .halt ok => [if ok then .haltZ else .haltA]
  | .seq a b => a.compile base ++ b.compile (base+a.len)
  | .ite c t e =>
    let bt := base+2
    let be := bt+t.len+1
    [.jumpIfC c bt, .jump be] ++ t.compile bt ++ [.jump (be+e.len)] ++ e.compile be
  | .whileNZ c cond body =>
    let bb := base+cond.len+2
    cond.compile base ++ [.jumpIfC c bb, .jump (bb+body.len+1)] ++
      body.compile bb ++ [.jump base]
  | .ifZero c body => .jumpIfC c (base+1+body.len) :: body.compile (base+1)

theorem Stmt.length (s : Stmt) (base : ℕ) : (s.compile base).length = s.len := by
  induction s generalizing base <;> simp_all [compile,len] <;> omega

def SliceAt (base : ℕ) (xs : List Instr) : Prop :=
  ∀ k (h : k < xs.length), prog (base + k) = xs[k]

theorem splitSlice {p : ℕ} {a b : Stmt} (h : SliceAt p ((Stmt.seq a b).compile p)) :
    SliceAt p (a.compile p) ∧ SliceAt (p+a.len) (b.compile (p+a.len)) := by
  unfold SliceAt at *
  rw [Stmt.compile] at h
  constructor
  · intro k hk
    rw [h k (by rw [List.length_append]; omega), List.getElem_append_left hk]
  · intro k hk
    have q := h (a.len+k) (by rw [List.length_append,Stmt.length]; omega)
    rw [List.getElem_append_right (by rw [Stmt.length]; omega)] at q
    simpa [Stmt.length,Nat.add_assoc] using q

def ops (i : Instr) (xs : List Instr) : Stmt :=
  xs.foldl (fun a b => .seq a (.op b)) (.op i)

def read (u v : Fin 16) (d : Fin 8) : Stmt :=
  .seq (.seq (ops (.movC 7 u) [.movC 8 v,.cmpLTC 12 7 8])
    (.ifZero 12 (ops (.movC 7 v) [.movC 8 u])))
    (ops (.addC 9 0 0) [.subC 9 9 7,.addC 9 9 2,.mulC 9 9 7,.shrC 9 9 2,
      .subC 8 8 7,.addC 9 9 8,.loadD d 9,.shrD d d 13])

theorem read_contract {p : ℕ} {u v : Fin 16} {d : Fin 8}
    (hu : u.val < 7) (hv : v.val < 7) (h : SliceAt p ((read u v d).compile p)) :
    OrderCode p u v ∧ ReadCode (p+6) d := by
  exact ⟨⟨h 0 (by change _ < 15; decide), h 1 (by change _ < 15; decide), h 2 (by change _ < 15; decide), h 3 (by change _ < 15; decide), h 4 (by change _ < 15; decide), h 5 (by change _ < 15; decide), hu, hv⟩,
    ⟨h 6 (by change _ < 15; decide), h 7 (by change _ < 15; decide), h 8 (by change _ < 15; decide), h 9 (by change _ < 15; decide), h 10 (by change _ < 15; decide), h 11 (by change _ < 15; decide), h 12 (by change _ < 15; decide), h 13 (by change _ < 15; decide), h 14 (by change _ < 15; decide)⟩⟩

def binary : Stmt :=
  .whileNZ 12 (ops (.subC 9 8 7) [.cmpLTC 12 2 9])
    (.seq (ops (.shrC 9 9 2) [.addC 10 7 9,.shrD 0 7 10,.shlD 0 0 10,.eqD 12 0 7])
      (.ite 12 (.op (.movC 7 10)) (.op (.movC 8 10))))

example : binary.len = 15 := by decide
example : (read 3 4 5).len = 15 := by decide

def sites : List (ℕ × Fin 16 × Fin 16 × Fin 8) := [
  (51,3,4,5),
  (73,5,5,4),
  (88,6,6,6),
  (119,5,3,0),
  (138,5,4,1),
  (157,6,3,2),
  (176,6,4,3),
  (214,3,4,1),
  (246,3,3,3),
  (280,5,3,0),
  (299,5,4,1),
  (319,3,4,1),
  (375,5,3,0),
  (394,5,3,1),
  (414,3,3,1),
  (462,5,6,0),
  (481,5,3,1),
  (501,6,3,1),
  (526,5,3,0),
  (545,5,3,1),
  (565,3,3,1),
  (593,5,6,0),
  (612,5,4,1),
  (632,6,4,1),
  (657,5,4,0),
  (676,5,4,1),
  (696,4,4,1),
  (720,5,3,0),
  (739,5,4,1),
  (759,3,4,1)
]

def matchesSite (p : ℕ) (u v : Fin 16) (d : Fin 8) : Bool :=
  ((read u v d).compile p).zipIdx.all fun (instr,k) => decide (prog (p+k) = instr)

end Trial
end Dyadic.RamRootFree
