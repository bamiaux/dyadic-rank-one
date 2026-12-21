module

public import Dyadic.RankOne.RamRootFreeCenter

@[expose] public section

namespace Dyadic.RamRootFree
open Dyadic.RankOne
variable {n w : ℕ}

variable {e : ℕ} {Q : FormalQuadraticForm n w}
variable {x y : RamState n w}

structure SquareCode (p : ℕ) (u v : Fin 16) : Prop where
  left : HalfCode p u 0
  right : HalfCode (p+19) v 1
  center : CenterCode (p+38) u v
  order : OrderCode (p+42) u v
  read : ReadCode (p+42+6) 1
  target : TargetCode (p+57)

set_option maxRecDepth 4096 in
theorem squareSites :
    SquareCode 277 3 4 ∧
    SquareCode 372 3 3 ∧
    SquareCode 459 6 3 ∧
    SquareCode 523 3 3 ∧
    SquareCode 590 6 4 ∧
    SquareCode 654 4 4 ∧
    SquareCode 717 3 4 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,o0,o1,o2,o3,o4,o5,o6,o7,o8,o9,o10,o11,o12,o13,o14,o15,o16,o17,o18,o19,o20⟩ := orderSites
  obtain ⟨_,_,_,_,_,_,_,_,_,r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20⟩ := readSites
  obtain ⟨c0,c1,c2,c3,c4,c5,c6⟩ := centerSites
  obtain ⟨t0,t1,t2,t3,t4,t5,t6⟩ := targetSites
  exact ⟨⟨⟨rfl,rfl,rfl,o0,r0,rfl,by decide⟩,
    ⟨rfl,rfl,rfl,o1,r1,rfl,by decide⟩,c0,o2,r2,t0⟩,
    ⟨⟨rfl,rfl,rfl,o3,r3,rfl,by decide⟩,
    ⟨rfl,rfl,rfl,o4,r4,rfl,by decide⟩,c1,o5,r5,t1⟩,
    ⟨⟨rfl,rfl,rfl,o6,r6,rfl,by decide⟩,
    ⟨rfl,rfl,rfl,o7,r7,rfl,by decide⟩,c2,o8,r8,t2⟩,
    ⟨⟨rfl,rfl,rfl,o9,r9,rfl,by decide⟩,
    ⟨rfl,rfl,rfl,o10,r10,rfl,by decide⟩,c3,o11,r11,t3⟩,
    ⟨⟨rfl,rfl,rfl,o12,r12,rfl,by decide⟩,
    ⟨rfl,rfl,rfl,o13,r13,rfl,by decide⟩,c4,o14,r14,t4⟩,
    ⟨⟨rfl,rfl,rfl,o15,r15,rfl,by decide⟩,
    ⟨rfl,rfl,rfl,o16,r16,rfl,by decide⟩,c5,o17,r17,t5⟩,
    ⟨⟨rfl,rfl,rfl,o18,r18,rfl,by decide⟩,
    ⟨rfl,rfl,rfl,o19,r19,rfl,by decide⟩,c6,o20,r20,t6⟩⟩

theorem squareValue {p : ℕ} {u v : Fin 16} (hw : 1 < w)
    (h : Live Q e p x) (code : SquareCode p u v) (i k l : Fin n)
    (hi : x.ctrl 5 = i.val) (hk : x.ctrl u = k.val) (hl : x.ctrl v = l.val)
    (a : residue (w-e) (x.data 3) = activeFormAt Q e h.lt.le s(i,i)) :
    ∃ z, Path x z 61 ∧ Live Q e (p+61) z ∧ Keep x z ∧
      (z.data 0).toNat = (squareTarget (activeFormAt Q e h.lt.le) i s(k,l)).val ∧
      z.data 3 = x.data 3 ∧ z.data 5 = x.data 5 ∧ z.data 6 = x.data 6 ∧ z.data 7 = x.data 7 := by
  let P := activeFormAt Q e h.lt.le
  obtain ⟨left,right,cc,o,r,tc⟩ := code
  obtain ⟨x1,t1,l1,k1,v1,f1⟩ := centerGet hw h left i k hi hk a
  obtain ⟨x2,t2,l2,k2,v2,f2⟩ := centerGet hw l1 right i l
    ((k1 5 (by decide)).trans hi) ((k1 v (Or.inl o.hv)).trans hl)
    (by rw [f1 3 (by decide)]; exact a)
  have f := k1.trans k2
  have uk := (f u (Or.inl o.hu)).trans hk
  have vl := (f v (Or.inl o.hv)).trans hl
  obtain ⟨ca,cb,cd,ce⟩ := cc
  have hp : x2.pc = p+38 := l2.pc
  have micro : let z := runStepsAt prog (if k = l then 3 else 4) x2
               z.pc = p+42 ∧ z.st = .running ∧ Keep x2 z ∧
                 z.data 3 = x2.data 3 ∧ z.data 5 = x2.data 5 ∧ z.data 6 = x2.data 6 ∧
                 z.data 7 = x2.data 7 ∧ residue (w-e) (z.data 0) =
                   formalProduct (centerVector P i) (centerVector P i) s(k,l) := by
    have d0 := (congrArg (residue (w-e)) (f2 0 (by decide))).trans v1
    have d1 := v2
    have value := center_correct (Nat.sub_le w e) P i k l x2 u v
      (by rw [hp]; exact ⟨ca,cb,cd,ce⟩) l2.st uk vl d0 d1
    dsimp only at value ⊢
    refine ⟨?_,value.2.1,?_,value.2.2.1,?_,?_,value.2.2.2.1,value.2.2.2.2⟩
    all_goals
      by_cases eq : k = l <;>
        simp +decide only [runStepsAt,stepAt,ramNextPc,l2.st,hp,uk,vl,Fin.val_inj,eq,
          Nat.add_assoc,Nat.reduceAdd,Function.update_apply,↓reduceIte,ca,cb,cd,ce]
    all_goals intro j hj; simp [show j ≠ 12 by omega]
  have t3 : Path x2 (runStepsAt prog (if k = l then 3 else 4) x2) 4 :=
    ⟨(if k = l then 3 else 4),by split <;> decide,rfl⟩
  generalize runStepsAt prog (if k = l then 3 else 4) x2 = x3 at *
  obtain ⟨p3,s3,k3,a3,b3,c3,d3,val⟩ := micro
  obtain ⟨x4,t4,l4,k4,d4⟩ := loadWord (l2.move t3 p3 s3 k3) u v 1 k l o r
    ((k3 u (Or.inl o.hu)).trans uk) ((k3 v (Or.inl o.hv)).trans vl)
  have e3 : x4.data 3 = x.data 3 := by
    rw [d4,Function.update_of_ne (by decide : (3:Fin 8) ≠ 1),a3,f2 _ (by decide),f1 _ (by decide)]
  have e5 : x4.data 5 = x.data 5 := by
    rw [d4,Function.update_of_ne (by decide : (5:Fin 8) ≠ 1),b3,f2 _ (by decide),f1 _ (by decide)]
  have e6 : x4.data 6 = x.data 6 := by
    rw [d4,Function.update_of_ne (by decide : (6:Fin 8) ≠ 1),c3,f2 _ (by decide),f1 _ (by decide)]
  have e7 : x4.data 7 = x.data 7 := by
    rw [d4,Function.update_of_ne (by decide : (7:Fin 8) ≠ 1),d3,f2 _ (by decide),f1 _ (by decide)]
  have t5 : Path x4 (runStepsAt prog 4 x4) 4 := ⟨4,le_rfl,rfl⟩
  have fin : let z := runStepsAt prog 4 x4
             z.pc = x4.pc+4 ∧ z.st = .running ∧ z.ctrl = x4.ctrl ∧
               z.data 3 = x4.data 3 ∧ z.data 5 = x4.data 5 ∧ z.data 6 = x4.data 6 ∧
               z.data 7 = x4.data 7 ∧ (z.data 0).toNat = (squareTarget P i s(k,l)).val := by
    have eq := l4.shift
    subst e
    exact target_correct x4 (by rw [l4.pc]; exact tc) l4.st h.lt P i k l
      (by rw [d4,Function.update_of_ne (by decide : (0:Fin 8) ≠ 1)]; exact val)
      (by rw [d4,Function.update_self]; exact shifted_value h.lt.le Q _) (by rw [e3]; exact a)
  generalize runStepsAt prog 4 x4 = z at *
  obtain ⟨pz,sz,cz,az,bz,dz,gz,vz⟩ := fin
  have kz : Keep x4 z := fun j _ => by rw [cz]
  rw [l4.pc] at pz
  exact ⟨z,(((t1.chain t2).chain t3).chain t4).chain t5,l4.move t5 pz sz kz,
    ((f.trans k3).trans k4).trans kz,vz,az.trans e3,bz.trans e5,dz.trans e6,gz.trans e7⟩

end Dyadic.RamRootFree
