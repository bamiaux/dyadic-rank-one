module

public import Dyadic.RankOne.RamEvalBase
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

namespace Dyadic.RankOne


private structure Frame {n w : ℕ} (x y : RamState n w) : Prop where
  data : ∀ d, d ≠ dX → d ≠ dCell → d ≠ dOut → y.data d = x.data d
  ctrl : ∀ c, c ≠ rCond → c ≠ rHi → c ≠ rTmp → c ≠ rTmp2 → c ≠ rMid →
    c ≠ rAddr → c ≠ rI → c ≠ rRowEnd → y.ctrl c = x.ctrl c

variable {n w : ℕ}

private theorem Frame.join {x y z : RamState n w} (p : Frame x y) (q : Frame y z) : Frame x z :=
  ⟨fun d a b c => (q.data d a b c).trans (p.data d a b c),
   fun r a b c d e f g h => (q.ctrl r a b c d e f g h).trans (p.ctrl r a b c d e f g h)⟩

private theorem Frame.keep {x y : RamState n w} (p : Frame x y) (c : Fin 16)
    (h : c ∉ [rCond,rHi,rTmp,rTmp2,rMid,rAddr,rI,rRowEnd]) : y.ctrl c = x.ctrl c := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at h
  exact p.ctrl c h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1
    h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2

private theorem oddEntry (x : RamState n w) (pc : x.pc = 918) (st : x.st = .running)
    (diff : x.ctrl rDiff = 0) (one : x.ctrl rOne = 1) :
    ∃ y, EvalPath x y 7 [] ∧ y.pc = 936 ∧ y.st = .running ∧
      y.ctrl rI = x.ctrl rW ∧ y.ctrl rRowEnd = x.ctrl rCursor ∧ y.data = x.data ∧ Frame x y := by
  have f918 : solverInstrAt 918 = .constC rTmp2 2 := rfl
  have f919 : solverInstrAt 919 = .cmpLTC rCond rDiff rTmp2 := rfl
  have f920 : solverInstrAt 920 = .jumpIfC rCond 926 := rfl
  have f926 : solverInstrAt 926 = .cmpLTC rCond rDiff rOne := rfl
  have f927 : solverInstrAt 927 = .jumpIfC rCond 934 := rfl
  have f934 : solverInstrAt 934 = .movC rI rW := rfl
  have f935 : solverInstrAt 935 = .movC rRowEnd rCursor := rfl
  refine ⟨_,EvalPath.localRun ?_ ?_ ?_,?_⟩ <;>
    simp +decide only [runStepsAt,loadAddrsAt,storeAddrsAt,ReadPrefix,stepAt,ramNextPc,
      Function.update_apply,Nat.reduceAdd,↓reduceIte,List.nil_append,true_and,and_true,
      pc,st,f918,f919,f920,f926,f927,f934,f935,diff,one,show 2 < ctrlBound n w by have := le_512_ctrlBound n w; omega]
  exact ⟨fun _ _ _ _ => rfl,fun c a _ _ b _ _ i j => by simp [a,b,i,j]⟩

private theorem oddNext (x : RamState n w) (pc : x.pc = 959) (st : x.st = .running) :
    ∃ y, EvalPath x y 3 [] ∧ y.pc = 962 ∧ y.st = .running ∧
      y.ctrl rI = x.ctrl rM ∧ y.ctrl rRowEnd = x.ctrl rCursor ∧ y.data dX = x.data dCell ∧ Frame x y := by
  have f959 : solverInstrAt 959 = .movD dX dCell := rfl
  have f960 : solverInstrAt 960 = .movC rI rM := rfl
  have f961 : solverInstrAt 961 = .movC rRowEnd rCursor := rfl
  refine ⟨_,EvalPath.localRun ?_ ?_ ?_,?_⟩ <;>
    simp +decide only [runStepsAt,loadAddrsAt,storeAddrsAt,ReadPrefix,stepAt,ramNextPc,
      Function.update_apply,Nat.reduceAdd,↓reduceIte,List.nil_append,true_and,and_true,
      pc,st,f959,f960,f961]
  exact ⟨fun d a _ _ => by simp [a],fun c _ _ _ _ _ _ i j => by simp [i,j]⟩

private theorem oddLeft (x : RamState n w) (pc : x.pc = 985) (st : x.st = .running) :
    ∃ y, EvalPath x y 8 [] ∧ y.pc = 993 ∧ y.st = .running ∧
      y.ctrl rI = x.ctrl rW ∧ y.ctrl rRowEnd = x.ctrl rW ∧
      y.data dX = BitVec.ofNat w 0 - (x.data dCell - x.data dX * x.data dAcc) * x.data dOne ∧ Frame x y := by
  have f985 : solverInstrAt 985 = .mulD dX dX dAcc := rfl
  have f986 : solverInstrAt 986 = .subD dCell dCell dX := rfl
  have f987 : solverInstrAt 987 = .mulD dCell dCell dOne := rfl
  have f988 : solverInstrAt 988 = .constD dX 0 := rfl
  have f989 : solverInstrAt 989 = .subD dCell dX dCell := rfl
  have f990 : solverInstrAt 990 = .movD dX dCell := rfl
  have f991 : solverInstrAt 991 = .movC rI rW := rfl
  have f992 : solverInstrAt 992 = .movC rRowEnd rW := rfl
  refine ⟨_,EvalPath.localRun ?_ ?_ ?_,?_⟩ <;>
    simp +decide only [runStepsAt,loadAddrsAt,storeAddrsAt,ReadPrefix,stepAt,ramNextPc,
      Function.update_apply,Nat.reduceAdd,↓reduceIte,List.nil_append,true_and,and_true,
      pc,st,f985,f986,f987,f988,f989,f990,f991,f992]
  exact ⟨fun d a b _ => by simp [a,b],fun c _ _ _ _ _ _ i j => by simp [i,j]⟩

private theorem oddProd (x : RamState n w) (pc : x.pc = 1010) (st : x.st = .running) :
    ∃ y, EvalPath x y 4 [] ∧ y.pc = 1014 ∧ y.st = .running ∧
      y.ctrl rI = x.ctrl rW ∧ y.ctrl rRowEnd = x.ctrl rCursor ∧
      y.data dX = x.data dX ∧ y.data dOut = x.data dCell * x.data dX ∧ Frame x y := by
  have f1010 : solverInstrAt 1010 = .mulD dCell dCell dX := rfl
  have f1011 : solverInstrAt 1011 = .movD dOut dCell := rfl
  have f1012 : solverInstrAt 1012 = .movC rI rW := rfl
  have f1013 : solverInstrAt 1013 = .movC rRowEnd rCursor := rfl
  refine ⟨_,EvalPath.localRun ?_ ?_ ?_,?_⟩ <;>
    simp +decide only [runStepsAt,loadAddrsAt,storeAddrsAt,ReadPrefix,stepAt,ramNextPc,
      Function.update_apply,Nat.reduceAdd,↓reduceIte,List.nil_append,true_and,and_true,
      pc,st,f1010,f1011,f1012,f1013]
  exact ⟨fun d _ a b => by simp [a,b],fun c _ _ _ _ _ _ i j => by simp [i,j]⟩

private theorem oddRight (x : RamState n w) (pc : x.pc = 1037) (st : x.st = .running) :
    ∃ y, EvalPath x y 2 [] ∧ y.pc = 1198 ∧ y.st = .running ∧
      y.data dX = x.data dX ∧ y.data dCell = x.data dCell - x.data dOut ∧ Frame x y := by
  have f1037 : solverInstrAt 1037 = .subD dCell dCell dOut := rfl
  have f1038 : solverInstrAt 1038 = .jump 1198 := rfl
  refine ⟨_,EvalPath.localRun ?_ ?_ ?_,?_⟩ <;>
    simp +decide only [runStepsAt,loadAddrsAt,storeAddrsAt,ReadPrefix,stepAt,ramNextPc,
      Function.update_apply,Nat.reduceAdd,↓reduceIte,List.nil_append,true_and,and_true,
      pc,st,f1037,f1038]
  exact ⟨fun d _ b _ => by simp [b],fun _ _ _ _ _ _ _ _ _ => rfl⟩

private theorem oddRead {e : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w) (he : e < w)
    (Q : FormalQuadraticForm n w) (a b : Fin n) (x : RamState n w)
    (st : x.st = .running) (p : ℕ) (pc : x.pc = p)
    (site : p = 936 ∨ p = 962 ∨ p = 993 ∨ p = 1014)
    (hi : x.ctrl rI = a.val) (hj : x.ctrl rRowEnd = b.val) (hN : x.ctrl rN = n)
    (one : x.ctrl rOne = 1) (hE : x.ctrl rE = e)
    (input : x.input = packedInput Q) (bd : CtrlBounded x) :
    ∃ k y, k ≤ 15 ∧ EvalPath x y k [triAddr n a.val b.val] ∧
      y.pc = p+17 ∧ y.st = .running ∧ y.ctrl rI = a.val ∧ y.ctrl rRowEnd = b.val ∧
      y.data dCell = enc w (activeFormAt Q e he.le s(a,b)) ∧
      y.data dX = x.data dX ∧ y.data dOut = x.data dOut ∧ Frame x y := by
  rcases site with rfl|rfl|rfl|rfl <;> first
    | have raw := ramLoadActDik_correct hn hw he Q x st pc hi hj hN one hE input bd
    | have raw := ramLoadActDjk_correct hn hw he Q x st pc hi hj hN one hE input bd
    | have raw := ramLoadActPpOdd_correct hn hw he Q x st pc hi hj hN one hE input bd
    | have raw := ramLoadActDikRe_correct hn hw he Q x st pc hi hj hN one hE input bd
  all_goals
    obtain ⟨k,y,hk,run,py,sy,cell,_,loads,d,c,stores,_,_,_,_,ne,lt,_⟩ := raw
    exact ⟨k,y,hk,⟨run,loads,stores,ne,lt⟩,py,sy,
      (c rI (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hi,
      (c rRowEnd (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hj,
      cell,d _ (by decide),d _ (by decide),fun i _ h _ => d i h,
      fun i a b d e f g _ _ => c i a b d e f g⟩

/-- The three polar reads share exactly the same diagonal adjustment. -/
private theorem adjust {e : ℕ} (he : e < w) (Q : FormalQuadraticForm n w)
    (a b : Fin n) (x : RamState n w) (p : ℕ) (site : p = 953 ∨ p = 979 ∨ p = 1031)
    (pc : x.pc = p) (st : x.st = .running) (hi : x.ctrl rI = a.val)
    (hj : x.ctrl rRowEnd = b.val) (hE : x.ctrl rE = e)
    (cell : x.data dCell = enc w (activeFormAt Q e he.le s(a,b))) :
    ∃ k y, k ≤ 5 ∧ EvalPath x y k [] ∧ y.pc = p+6 ∧ y.st = .running ∧
      truncBV w (w-e) (y.data dCell) = enc w (doubledEntry (activeFormAt Q e he.le) a b) ∧
      y.data dX = x.data dX ∧ y.data dOut = x.data dOut ∧ Frame x y := by
  have code : solverInstrAt p = .cmpEQC rCond rI rRowEnd ∧
      solverInstrAt (p+1) = .jumpIfC rCond (p+3) ∧ solverInstrAt (p+2) = .jump (p+6) ∧
      solverInstrAt (p+3) = .addD dCell dCell dCell ∧
      solverInstrAt (p+4) = .shlD dCell dCell rE ∧ solverInstrAt (p+5) = .shrD dCell dCell rE := by
    rcases site with rfl|rfl|rfl <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨f,g,h,i,j,l⟩ := code
  have m : 1 ≤ w-e := by omega
  have u := Nat.sub_le w e
  by_cases eq : a = b
  · subst b
    refine ⟨5,_,by decide,EvalPath.localRun ?_ ?_ ?_,?_⟩ <;>
      simp +decide only [runStepsAt,loadAddrsAt,storeAddrsAt,ReadPrefix,stepAt,ramNextPc,
      Function.update_apply,Nat.reduceAdd,↓reduceIte,List.nil_append,true_and,and_true,Nat.add_assoc,pc,st,hi,hj,hE,he,f,g,i,j,l]
    · omega
    refine ⟨?_,fun d _ c _ => by simp [c],fun r c _ _ _ _ _ _ _ => by simp [c]⟩
    rw [shl_shr_eq_truncBV he.le,truncBV_add_congr m u,cell,truncBV_enc_id m u,
      truncBV_enc_add m u,truncBV_enc_id m u]
    simp [doubledEntry,two_mul]
  · have ne : a.val ≠ b.val := fun h => eq (Fin.ext h)
    refine ⟨3,_,by decide,EvalPath.localRun ?_ ?_ ?_,?_⟩ <;>
      simp +decide only [runStepsAt,loadAddrsAt,storeAddrsAt,ReadPrefix,stepAt,ramNextPc,
      Function.update_apply,Nat.reduceAdd,↓reduceIte,List.nil_append,true_and,and_true,Nat.add_assoc,pc,st,hi,hj,ne,f,g,h]
    · omega
    refine ⟨?_,fun _ _ _ _ => rfl,fun r c _ _ _ _ _ _ _ => by simp [c]⟩
    rw [cell,truncBV_enc_id m u]
    simp [doubledEntry,eq]

/-- All four index patterns execute the same sequence of reads. Only
the three polar adjustments depend on equality of their indices. -/
theorem ramEvalOdd_correct {n w e : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w) (he : e < w)
    (Q : FormalQuadraticForm n w) (i j k : Fin n) (t u : Rw (w - e))
    (s : RamState n w)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 918)
    (hDiff : s.ctrl rDiff = 0) (hW : s.ctrl rW = i.val)
    (hM : s.ctrl rM = j.val) (hN : s.ctrl rN = n) (hOne : s.ctrl rOne = 1)
    (hE : s.ctrl rE = e) (hCur : s.ctrl rCursor = k.val)
    (hdAcc : s.data dAcc = enc w t) (hdOne : s.data dOne = enc w u)
    (hinput : s.input = packedInput Q) (hbd : CtrlBounded s) :
    ∃ (steps : ℕ) (y : RamState n w), steps ≤ 130 ∧
      runStepsAt solverInstrAt steps s = y ∧ y.pc = 1198 ∧
      y.st = RamStatus.running ∧
      truncBV w (w - e) (y.data dX) =
        enc w (evalLM (activeFormAt Q e he.le) (.oddCross i j t u) k).1 ∧
      truncBV w (w - e) (y.data dCell) =
        enc w (evalLM (activeFormAt Q e he.le) (.oddCross i j t u) k).2 ∧
      loadAddrsAt solverInstrAt steps s =
        [triAddr n i.val k.val, triAddr n j.val k.val, triAddr n i.val i.val,
         triAddr n i.val k.val] ∧
      (∀ d : Fin 8, d ≠ dX → d ≠ dCell → d ≠ dOut → y.data d = s.data d) ∧
      (∀ c : Fin 16, c ≠ rCond → c ≠ rHi → c ≠ rTmp → c ≠ rTmp2 → c ≠ rMid →
        c ≠ rAddr → c ≠ rI → c ≠ rRowEnd → y.ctrl c = s.ctrl c) ∧
      storeAddrsAt solverInstrAt steps s = [] ∧ y.input = s.input ∧
      y.output = s.output ∧ CtrlBounded y ∧
      (∀ q, q < steps →
        (runStepsAt solverInstrAt q s).st = RamStatus.running) ∧
      (∀ q, q < steps → (runStepsAt solverInstrAt q s).pc ≠ 71) ∧
      (∀ q, q < steps → (runStepsAt solverInstrAt q s).pc < 2048) ∧
      newtonEntriesAt solverInstrAt steps s = 0 := by
  have m : 1 ≤ w-e := by omega
  have mw := Nat.sub_le w e
  obtain ⟨x0,p0,pc0,s0,i0,j0,_,f0⟩ := oddEntry s hpc hrun hDiff hOne
  obtain ⟨a,x1,ha,r1,pc1,s1,i1,j1,v1,_,_,g1⟩ :=
    oddRead hn hw he Q i k x0 s0 936 pc0 (by decide) (i0.trans hW) (j0.trans hCur)
      ((f0.keep rN (by decide)).trans hN) ((f0.keep rOne (by decide)).trans hOne)
      ((f0.keep rE (by decide)).trans hE) (p0.input.trans hinput) (p0.bd hbd)
  obtain ⟨b,x2,hb,r2,pc2,s2,v2,_,_,g2⟩ :=
    adjust he Q i k x1 953 (by decide) pc1 s1 i1 j1
      (((f0.join g1).keep rE (by decide)).trans hE) v1
  obtain ⟨x3,r3,pc3,s3,i3,j3,v3,g3⟩ := oddNext x2 pc2 s2
  have p3 := ((p0.join r1).join r2).join r3
  have f2 := (f0.join g1).join g2
  have f3 := f2.join g3
  obtain ⟨c,x4,hc,r4,pc4,s4,i4,j4,v4,l4,_,g4⟩ :=
    oddRead hn hw he Q j k x3 s3 962 pc3 (by decide)
      (i3.trans ((f2.keep rM (by decide)).trans hM))
      (j3.trans ((f2.keep rCursor (by decide)).trans hCur))
      ((f3.keep rN (by decide)).trans hN) ((f3.keep rOne (by decide)).trans hOne)
      ((f3.keep rE (by decide)).trans hE) (p3.input.trans hinput) (p3.bd hbd)
  have f4 := f3.join g4
  obtain ⟨d,x5,hd,r5,pc5,s5,v5,l5,_,g5⟩ :=
    adjust he Q j k x4 979 (by decide) pc4 s4 i4 j4 ((f4.keep rE (by decide)).trans hE) v4
  have f5 := f4.join g5
  obtain ⟨x6,r6,pc6,s6,i6,j6,v6,g6⟩ := oddLeft x5 pc5 s5
  have p6 := ((p3.join r4).join r5).join r6
  have f6 := f5.join g6
  let L := -u * (doubledEntry (activeFormAt Q e he.le) j k -
    t * doubledEntry (activeFormAt Q e he.le) i k)
  have left : truncBV w (w-e) (x6.data dX) = enc w L := by
    have zero : truncBV w (w-e) (BitVec.ofNat w 0) = enc w (0 : Rw (w-e)) := by
      apply BitVec.eq_of_toNat_eq
      simp only [truncBV_toNat m mw,BitVec.toNat_ofNat,enc_toNat mw,ZMod.val_zero,Nat.zero_mod]
    rw [v6,l5,l4,v3,(f5.data dAcc (by decide) (by decide) (by decide)).trans hdAcc,
      (f5.data dOne (by decide) (by decide) (by decide)).trans hdOne,
      truncBV_sub_congr m mw,zero,truncBV_mul_congr m mw,truncBV_sub_congr m mw (x5.data dCell) _,
      v5,truncBV_mul_congr m mw (x2.data dCell) _,v2,truncBV_enc_id m mw,truncBV_enc_mul m mw,
      truncBV_enc_sub m mw,truncBV_enc_id m mw,truncBV_enc_mul m mw,truncBV_enc_sub m mw]
    unfold L
    congr 1
    ring
  have first := (f5.keep rW (by decide)).trans hW
  obtain ⟨g,x7,hg,r7,pc7,s7,_,_,v7,l7,_,g7⟩ :=
    oddRead hn hw he Q i i x6 s6 993 pc6 (by decide) (i6.trans first) (j6.trans first)
      ((f6.keep rN (by decide)).trans hN) ((f6.keep rOne (by decide)).trans hOne)
      ((f6.keep rE (by decide)).trans hE) (p6.input.trans hinput) (p6.bd hbd)
  obtain ⟨x8,r8,pc8,s8,i8,j8,l8,v8,g8⟩ := oddProd x7 pc7 s7
  have p8 := (p6.join r7).join r8
  have f7 := f6.join g7
  have f8 := f7.join g8
  have prod : truncBV w (w-e) (x8.data dOut) = enc w (activeFormAt Q e he.le s(i,i) * L) := by
    rw [v8,l7,v7,truncBV_mul_congr m mw,left,truncBV_enc_id m mw,truncBV_enc_mul m mw]
  obtain ⟨h,x9,hh,r9,pc9,s9,i9,j9,v9,l9,o9,g9⟩ :=
    oddRead hn hw he Q i k x8 s8 1014 pc8 (by decide)
      (i8.trans ((f7.keep rW (by decide)).trans hW))
      (j8.trans ((f7.keep rCursor (by decide)).trans hCur))
      ((f8.keep rN (by decide)).trans hN) ((f8.keep rOne (by decide)).trans hOne)
      ((f8.keep rE (by decide)).trans hE) (p8.input.trans hinput) (p8.bd hbd)
  have f9 := f8.join g9
  obtain ⟨z,x10,hz,r10,pc10,s10,v10,l10,o10,g10⟩ :=
    adjust he Q i k x9 1031 (by decide) pc9 s9 i9 j9 ((f9.keep rE (by decide)).trans hE) v9
  obtain ⟨y,r11,py,sy,ly,vy,g11⟩ := oddRight x10 pc10 s10
  have path := ((p8.join r9).join r10).join r11
  have frame := (f9.join g10).join g11
  refine ⟨7+a+b+3+c+d+8+g+4+h+z+2,y,by omega,path.run,py,sy,?_,?_,path.loads,
    frame.data,frame.ctrl,path.stores,path.input,path.output,path.bd hbd,
    path.running sy,path.ne,path.lt,path.count⟩
  · rw [ly,l10,l9,l8,l7]
    exact left
  · rw [vy,o10,o9,truncBV_sub_congr m mw,v10,prod,truncBV_enc_sub m mw]
    rfl

/-- Compatibility specialization of the unified odd-cross evaluator. -/
theorem ramEvalOddPivot_correct {n w e : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w) (he : e < w)
    (Q : FormalQuadraticForm n w) (i j k : Fin n) (t u : Rw (w - e))
    (s : RamState n w)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 918)
    (hDiff : s.ctrl rDiff = 0) (hW : s.ctrl rW = i.val)
    (hM : s.ctrl rM = j.val) (hN : s.ctrl rN = n) (hOne : s.ctrl rOne = 1)
    (hE : s.ctrl rE = e) (hCur : s.ctrl rCursor = k.val)
    (hdAcc : s.data dAcc = enc w t) (hdOne : s.data dOne = enc w u)
    (hinput : s.input = packedInput Q) (hbd : CtrlBounded s)
    (hikv : i.val = k.val) :
    ∃ (steps : ℕ) (y : RamState n w), steps ≤ 130 ∧
      runStepsAt solverInstrAt steps s = y ∧ y.pc = 1198 ∧
      y.st = RamStatus.running ∧
      truncBV w (w - e) (y.data dX) =
        enc w (evalLM (activeFormAt Q e he.le) (.oddCross i j t u) k).1 ∧
      truncBV w (w - e) (y.data dCell) =
        enc w (evalLM (activeFormAt Q e he.le) (.oddCross i j t u) k).2 ∧
      loadAddrsAt solverInstrAt steps s =
        [triAddr n i.val k.val, triAddr n j.val k.val, triAddr n i.val i.val,
         triAddr n i.val k.val] ∧
      (∀ d : Fin 8, d ≠ dX → d ≠ dCell → d ≠ dOut → y.data d = s.data d) ∧
      (∀ c : Fin 16, c ≠ rCond → c ≠ rHi → c ≠ rTmp → c ≠ rTmp2 → c ≠ rMid →
        c ≠ rAddr → c ≠ rI → c ≠ rRowEnd → y.ctrl c = s.ctrl c) ∧
      storeAddrsAt solverInstrAt steps s = [] ∧ y.input = s.input ∧
      y.output = s.output ∧ CtrlBounded y ∧
      (∀ q, q < steps →
        (runStepsAt solverInstrAt q s).st = RamStatus.running) ∧
      (∀ q, q < steps → (runStepsAt solverInstrAt q s).pc ≠ 71) ∧
      (∀ q, q < steps → (runStepsAt solverInstrAt q s).pc < 2048) ∧
      newtonEntriesAt solverInstrAt steps s = 0 := by
  have _legacyCase := hikv
  exact ramEvalOdd_correct hn hw he Q i j k t u s hrun hpc hDiff hW hM hN hOne hE hCur
    hdAcc hdOne hinput hbd

end Dyadic.RankOne
