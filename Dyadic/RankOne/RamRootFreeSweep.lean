module

public import Dyadic.RankOne.RamRootFreePolar

@[expose] public section

namespace Dyadic.RamRootFree
open Dyadic.RankOne
variable {n w : ℕ}

variable {e : ℕ} {Q : FormalQuadraticForm n w}
variable {x y : RamState n w}

def Frozen (x y : RamState n w) : Prop :=
  y.data = x.data ∧ ∀ r, r ≠ 3 → r ≠ 4 → r ≠ 12 → y.ctrl r = x.ctrl r

def Stable (F : RamState n w → Prop) : Prop :=
  ∀ ⦃x y⦄, F x → Frozen x y → F y

variable {head inc stop : ℕ} {idx : Fin 16}

theorem ScanCode.enter (c : ScanCode head inc stop idx)
    (h : Live Q e head x) :
    ∃ y, Path x y 2 ∧ Frozen x y ∧ Keep x y ∧
      Live Q e (if x.ctrl idx = n then stop else head+2) y := by
  obtain ⟨a,b,d,f,g⟩ := c.test x h.pc h.st
  generalize runStepsAt prog 2 x = y at *
  have k : Keep x y := by
    intro r hr
    rw [f, Function.update_of_ne (by omega : r ≠ 12)]
  have t : Path x y 2 := ⟨2,le_rfl,a.run⟩
  rw [h.dim] at d
  exact ⟨y,t,⟨g,fun r _ _ hr => by rw [f, Function.update_of_ne hr]⟩,k,h.move t d b k⟩

theorem ScanCode.advance (c : ScanCode head inc stop idx)
    (h : Live Q e inc x) (hi : x.ctrl idx < n) :
    ∃ y, Path x y 2 ∧ Frozen x y ∧ Live Q e head y ∧
      y.ctrl idx = x.ctrl idx + 1 ∧ ∀ r, r ≠ idx → y.ctrl r = x.ctrl r := by
  obtain ⟨a,b,d,f,g⟩ := c.next x h.pc h.st h.one hi
  generalize runStepsAt prog 2 x = y at *
  have t : Path x y 2 := ⟨2,le_rfl,a.run⟩
  have v : ∀ r, r ≠ idx → y.ctrl r = x.ctrl r :=
    fun r hr => by rw [f, Function.update_of_ne hr]
  have ix := c.index
  exact ⟨y,t,⟨g,fun r h3 h4 _ => v r (by omega)⟩,
    ⟨d,b,t.input.trans h.mem,(v 0 (by omega)).trans h.dim,(v 2 (by omega)).trans h.one,
      (v 13 (by omega)).trans h.shift,h.lt⟩,by rw [f,Function.update_self],v⟩

structure SweepCode (start inner ci ri stop : ℕ) : Prop where
  init : prog start = .constC 3 0
  outer : ScanCode (start+1) ri stop 3
  row : prog (start+3) = .movC 4 3
  addr : start+4 = inner
  col : ScanCode inner ci ri 4

set_option maxRecDepth 4096 in
theorem sweeps : SweepCode 43 47 109 111 241 ∧ SweepCode 113 117 237 239 41 ∧
    SweepCode 271 275 339 341 343 ∧ SweepCode 449 453 791 793 41 := by
  obtain ⟨a,b,c,d,_,f,g,_,i,j⟩ := scanSites
  exact ⟨⟨rfl,a,rfl,rfl,b⟩,⟨rfl,c,rfl,rfl,d⟩,⟨rfl,f,rfl,rfl,g⟩,⟨rfl,i,rfl,rfl,j⟩⟩

variable {start inner ci ri cost : ℕ} {F Done : RamState n w → Prop} {Good : Fin n → Fin n → Prop}

def Cell (Q : FormalQuadraticForm n w) (e inner ci cost : ℕ)
    (F Done : RamState n w → Prop) (Good : Fin n → Fin n → Prop) : Prop :=
  ∀ x (i j : Fin n), Live Q e (inner+2) x → F x → x.ctrl 3 = i.val → x.ctrl 4 = j.val →
    i.val ≤ j.val → ∃ y, Path x y cost ∧ (Done y ∨
      (Live Q e ci y ∧ F y ∧ y.ctrl 3 = i.val ∧ y.ctrl 4 = j.val ∧ Good i j))

theorem sweepRow (c : SweepCode start inner ci ri stop) (stable : Stable F)
    (cell : Cell Q e inner ci cost F Done Good) (i : Fin n) (k : ℕ) :
    ∀ x, Live Q e inner x → F x → x.ctrl 3 = i.val → x.ctrl 4 + k = n →
      i.val ≤ x.ctrl 4 → ∃ y, Path x y (k*(cost+4)+2) ∧ (Done y ∨
        (Live Q e ri y ∧ F y ∧ y.ctrl 3 = i.val ∧
          ∀ j : Fin n, x.ctrl 4 ≤ j.val → Good i j)) := by
  induction k with
  | zero =>
    intro x h fx hx len _
    obtain ⟨y,t,f,k,l⟩ := c.col.enter h
    rw [ite_eq_left (by omega)] at l
    exact ⟨y,t.weaken (by omega),Or.inr ⟨l,stable fx f,(k 3 (by decide)).trans hx,
      fun j _ => by omega⟩⟩
  | succ k ih =>
    intro x h fx hx len lo
    obtain ⟨u,t,f,g,l⟩ := c.col.enter h
    rw [ite_eq_right (by omega)] at l
    let j : Fin n := ⟨x.ctrl 4,by omega⟩
    obtain ⟨v,p,d⟩ := cell u i j l (stable fx f) ((g 3 (by decide)).trans hx) (g 4 (by decide)) lo
    rw [Nat.succ_mul]
    rcases d with d | ⟨hv,fv,a,b,ok⟩
    · exact ⟨v,(t.chain p).weaken (by omega),Or.inl d⟩
    obtain ⟨z,r,fr,st,inc,pr⟩ := c.col.advance hv (b.trans_lt j.isLt)
    change v.ctrl 4 = x.ctrl 4 at b
    obtain ⟨y,q,out⟩ := ih z st (stable fv fr) ((pr 3 (by decide)).trans a) (by omega) (by omega)
    refine ⟨y,(((t.chain p).chain r).chain q).weaken (by omega),?_⟩
    rcases out with d | ⟨hy,fy,row,rest⟩
    · exact Or.inl d
    refine Or.inr ⟨hy,fy,row,?_⟩
    intro m hm
    by_cases eq : m = j
    · rwa [eq]
    · apply rest; have : m.val ≠ x.ctrl 4 := fun e => eq (Fin.ext e); omega

theorem initIndex (h : Live Q e start x) (code : prog start = .constC 3 0) :
    ∃ y, Path x y 1 ∧ Live Q e (start+1) y ∧ Frozen x y ∧ y.ctrl 3 = 0 := by
  let y : RamState n w := { x with pc := x.pc+1,ctrl := Function.update x.ctrl 3 0 }
  have t : Path x y 1 := ⟨1,le_rfl,stepAt_constC (s := x) h.st (by rw [h.pc]; exact code)
    (ctrlBound_pos n w)⟩
  refine ⟨y,t,⟨by simp [y,h.pc],h.st,h.mem,?_,?_,?_,h.lt⟩,⟨rfl,?_⟩,?_⟩
  · exact h.dim
  · exact h.one
  · exact h.shift
  · intro r hr _ _; simp [y,hr]
  · simp [y]

theorem startRow (c : SweepCode start inner ci ri stop) (h : Live Q e (start+1+2) x) :
    ∃ y, Path x y 1 ∧ Live Q e inner y ∧ Frozen x y ∧ y.ctrl 3 = x.ctrl 3 ∧ y.ctrl 4 = x.ctrl 3 := by
  let y : RamState n w := { x with pc := x.pc+1,ctrl := Function.update x.ctrl 4 (x.ctrl 3) }
  have t : Path x y 1 := ⟨1,le_rfl,stepAt_movC (s := x) h.st (by rw [h.pc]; exact c.row)⟩
  refine ⟨y,t,⟨?_,h.st,h.mem,h.dim,h.one,h.shift,h.lt⟩,⟨rfl,?_⟩,rfl,?_⟩
  · exact (congrArg (· + 1) h.pc).trans c.addr
  · intro r _ hr _; simp [y,hr]
  · simp [y]

theorem sweep (c : SweepCode start inner ci ri stop) (stable : Stable F)
    (cell : Cell Q e inner ci cost F Done Good) (h : Live Q e start x) (f : F x) :
    ∃ y, Path x y (3 + n*7 + triangular n*(cost+4)) ∧ (Done y ∨
      (Live Q e stop y ∧ F y ∧ ∀ i j : Fin n, i.val ≤ j.val → Good i j)) := by
  have outer : ∀ k z, Live Q e (start+1) z → F z → z.ctrl 3 + k = n →
      ∃ y, Path z y (2 + k*7 + triangular k*(cost+4)) ∧ (Done y ∨
        (Live Q e stop y ∧ F y ∧ ∀ i j : Fin n, z.ctrl 3 ≤ i.val → i.val ≤ j.val → Good i j)) := by
    intro k
    induction k with
    | zero =>
      intro z l a b
      obtain ⟨y,t,fr,_,st⟩ := c.outer.enter l
      rw [ite_eq_left (by omega)] at st
      exact ⟨y,t.weaken (by omega),Or.inr ⟨st,stable a fr,fun i _ _ _ => by omega⟩⟩
    | succ k ih =>
      intro z l a b
      obtain ⟨u,t,fr,keep,st⟩ := c.outer.enter l
      rw [ite_eq_right (by omega)] at st
      obtain ⟨v,p,lv,fv,rv,cv⟩ := startRow c st
      have idx := keep 3 (by decide)
      let i : Fin n := ⟨z.ctrl 3,by omega⟩
      obtain ⟨m,q,d⟩ := sweepRow c stable cell i (k+1) v lv (stable (stable a fr) fv)
        (rv.trans idx) (by omega) (by exact (cv.trans idx).symm.le)
      rw [triangular_succ,Nat.add_mul (triangular k)]
      rcases d with d | ⟨lm,fm,rm,ok⟩
      · exact ⟨m,((t.chain p).chain q).weaken (by omega),Or.inl d⟩
      obtain ⟨o,r,fo,lo,io,_⟩ := c.outer.advance lm (rm.trans_lt i.isLt)
      change m.ctrl 3 = z.ctrl 3 at rm
      obtain ⟨y,s,out⟩ := ih o lo (stable fm fo) (by omega)
      refine ⟨y,((((t.chain p).chain q).chain r).chain s).weaken (by omega),?_⟩
      rcases out with d | ⟨ly,fy,rest⟩
      · exact Or.inl d
      refine Or.inr ⟨ly,fy,?_⟩
      intro j k' hj hle
      by_cases eq : j = i
      · subst j; exact ok k' ((cv.trans idx).le.trans hle)
      · have : j.val ≠ z.ctrl 3 := fun e => eq (Fin.ext e)
        exact rest j k' (by omega) hle
  obtain ⟨z,t,l,fr,zero⟩ := initIndex h c.init
  obtain ⟨y,p,out⟩ := outer n z l (stable f fr) (by omega)
  refine ⟨y,(t.chain p).weaken (by omega),?_⟩
  rcases out with d | ⟨st,fy,g⟩
  · exact Or.inl d
  exact Or.inr ⟨st,fy,fun i j => g i j (by omega)⟩

end Dyadic.RamRootFree
