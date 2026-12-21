module

public import Dyadic.RankOne.RamRootFreeTarget

@[expose] public section

namespace Dyadic.RamRootFree
open Dyadic.RankOne
variable {n w : ℕ}

variable {e : ℕ} {Q : FormalQuadraticForm n w}

/-- Existential cost envelope over the actual interpreter. -/
def Path (x y : RamState n w) (cost : ℕ) : Prop :=
  ∃ t, t ≤ cost ∧ runStepsAt prog t x = y

variable {x y z : RamState n w} {a b : ℕ}

theorem Path.chain (h : Path x y a) (g : Path y z b) : Path x z (a+b) := by
  obtain ⟨t,c,r⟩ := h
  obtain ⟨s,d,l⟩ := g
  exact ⟨t+s,Nat.add_le_add c d,by rw [runStepsAt_add,r,l]⟩

theorem Path.weaken (h : Path x y a) (l : a ≤ b) : Path x y b := by
  obtain ⟨t,c,r⟩ := h
  exact ⟨t,c.trans l,r⟩

theorem Path.input (h : Path x y a) : y.input = x.input := by
  obtain ⟨t,_,rfl⟩ := h
  exact runStepsAt_input _ _ _

theorem Path.segment (h : Path x y a) (hs : y.st = .running) :
    ∃ t, t ≤ a ∧ Segment x y t a := by
  obtain ⟨t,c,rfl⟩ := h
  refine ⟨t,c,Segment.of_running _ _ _ hs (le_trans ?_ c)⟩
  clear hs c
  induction t generalizing x with
  | zero => exact le_rfl
  | succ t ih =>
    rw [loadAddrsAt_succ,List.length_append]
    specialize ih (x := stepAt prog x)
    split <;> try split <;> simp only [List.length_cons,List.length_nil] <;> omega
    simpa using ih.trans (Nat.le_succ t)

structure Live (Q : FormalQuadraticForm n w) (e p : ℕ) (x : RamState n w) : Prop where
  pc : x.pc = p
  st : x.st = .running
  mem : x.input = packedInput Q
  dim : x.ctrl 0 = n
  one : x.ctrl 2 = 1
  shift : x.ctrl 13 = e
  lt : e < w

def Keep (x y : RamState n w) : Prop :=
  ∀ r : Fin 16, (r.val < 7 ∨ r = 11 ∨ 13 ≤ r.val) → y.ctrl r = x.ctrl r

theorem Keep.trans (h : Keep x y) (g : Keep y z) : Keep x z :=
  fun i hi => (g i hi).trans (h i hi)

theorem Live.move {p q : ℕ} (h : Live Q e p x) (t : Path x y a)
    (pc : y.pc = q) (st : y.st = .running) (k : Keep x y) : Live Q e q y :=
  ⟨pc,st,t.input.trans h.mem,(k 0 (by decide)).trans h.dim,
    (k 2 (by decide)).trans h.one,(k 13 (by decide)).trans h.shift,h.lt⟩

theorem loadWord {p : ℕ} (h : Live Q e p x) (u v : Fin 16) (d : Fin 8) (i j : Fin n)
    (hc : OrderCode p u v) (hd : ReadCode (p+6) d)
    (ha : x.ctrl u = i.val) (hb : x.ctrl v = j.val) :
    ∃ y, Path x y 15 ∧ Live Q e (p+15) y ∧ Keep x y ∧
      y.data = Function.update x.data d (coeffData Q s(i,j) >>> e) := by
  have move := packed_read x Q u v d i j (by rw [h.pc]; exact hc)
    (by rw [h.pc]; exact hd) h.st h.mem h.dim h.one ha hb (by rw [h.shift]; exact h.lt)
  obtain ⟨pc,st,data,_,fr⟩ := move
  rw [h.pc] at pc
  rw [h.shift] at data
  have k : Keep x (runStepsAt prog ((if i.val < j.val then 4 else 6)+9) x) :=
    fun r hr => fr r (by omega) (by omega) (by omega) (by omega)
  have path : Path x (runStepsAt prog ((if i.val < j.val then 4 else 6)+9) x) 15 :=
    ⟨((if i.val < j.val then 4 else 6)+9),by split <;> decide,rfl⟩
  exact ⟨_,path,h.move path pc st k,k,data⟩

end Dyadic.RamRootFree
