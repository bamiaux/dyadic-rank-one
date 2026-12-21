module

public import Dyadic.RankOne.RamCandidateReads
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

namespace Dyadic.RankOne

/-- A read-only solver segment, with the PC facts needed by the evaluator. -/
structure EvalPath {n w : ℕ} (x y : RamState n w) (k : ℕ) (l : List ℕ) : Prop where
  run : runStepsAt solverInstrAt k x = y
  loads : loadAddrsAt solverInstrAt k x = l
  stores : storeAddrsAt solverInstrAt k x = []
  ne : ∀ q, q < k → (runStepsAt solverInstrAt q x).pc ≠ 71
  lt : ∀ q, q < k → (runStepsAt solverInstrAt q x).pc < 2048

namespace EvalPath
variable {n w k m : ℕ} {x y z : RamState n w} {l r : List ℕ}

theorem join (a : EvalPath x y k l) (b : EvalPath y z m r) :
    EvalPath x z (k+m) (l++r) := by
  refine ⟨by rw [runStepsAt_add,a.run,b.run],by rw [loadAddrsAt_add,a.run,a.loads,b.loads],
    by rw [storeAddrsAt_add,a.run,a.stores,b.stores]; rfl,?_,?_⟩
  all_goals
    intro q hq
    by_cases h : q < k
    · first | exact a.ne q h | exact a.lt q h
    rw [show q = k + (q-k) by omega,runStepsAt_add,a.run]
    first | exact b.ne _ (by omega) | exact b.lt _ (by omega)

theorem localRun (a : loadAddrsAt solverInstrAt k x = [])
    (b : storeAddrsAt solverInstrAt k x = [])
    (h : ReadPrefix solverInstrAt (fun _ p => 71 < p ∧ p < 2048) k x) :
    EvalPath x (runStepsAt solverInstrAt k x) k [] :=
  ⟨rfl,a,b,fun q hq => (h.atStep q hq).1.ne',fun q hq => (h.atStep q hq).2⟩

theorem input (h : EvalPath x y k l) : y.input = x.input :=
  h.run ▸ runStepsAt_input _ _ _
theorem output (h : EvalPath x y k l) : y.output = x.output :=
  h.run ▸ runStepsAt_output_of_storeAddrsAt_eq_nil _ x h.stores
theorem bd (h : EvalPath x y k l) (b : CtrlBounded x) : CtrlBounded y :=
  h.run ▸ runStepsAt_ctrlBounded b
theorem running (h : EvalPath x y k l) (s : y.st = .running) :
    ∀ q, q < k → (runStepsAt solverInstrAt q x).st = .running :=
  runningBeforeReadExit (by rw [h.run]; exact s)
theorem count (h : EvalPath x y k l) : newtonEntriesAt solverInstrAt k x = 0 :=
  newtonEntriesAt_eq_zero_of_pc_ne _ _ _ h.ne
end EvalPath

/-- Center-seg return dispatcher (1245): routes on the return code in
`rDiff` by a compare chain to the six caller continuations. Writes only
`rTmp2` and `rCond`; no loads, stores or Newton entries. -/
theorem ramCenterDispatcher_correct_withPc {n w : ℕ} (s : RamState n w)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 1245)
    (hc : s.ctrl rDiff = 1 ∨ s.ctrl rDiff = 2 ∨ s.ctrl rDiff = 3 ∨
      s.ctrl rDiff = 4 ∨ s.ctrl rDiff = 5 ∨ s.ctrl rDiff = 6)
    (hbd : CtrlBounded s) :
    ∃ (steps : ℕ) (y : RamState n w), steps ≤ 19 ∧
      runStepsAt solverInstrAt steps s = y ∧
      ((s.ctrl rDiff = 1 ∧ y.pc = 932) ∨ (s.ctrl rDiff = 2 ∧ y.pc = 1156) ∨
        (s.ctrl rDiff = 3 ∧ y.pc = 1165) ∨ (s.ctrl rDiff = 4 ∧ y.pc = 1191) ∨
        (s.ctrl rDiff = 5 ∧ y.pc = 1087) ∨ (s.ctrl rDiff = 6 ∧ y.pc = 1101)) ∧
      y.st = RamStatus.running ∧
      (∀ d : Fin 8, y.data d = s.data d) ∧
      (∀ c : Fin 16, c ≠ rCond → c ≠ rTmp2 → y.ctrl c = s.ctrl c) ∧
      CtrlBounded y ∧
      loadAddrsAt solverInstrAt steps s = [] ∧
      storeAddrsAt solverInstrAt steps s = [] ∧
      (∀ q, q < steps →
        (runStepsAt solverInstrAt q s).st = RamStatus.running) ∧
      (∀ q, q < steps → (runStepsAt solverInstrAt q s).pc ≠ 71) ∧
      (∀ q, q < steps → (runStepsAt solverInstrAt q s).pc < 2048) ∧
      newtonEntriesAt solverInstrAt steps s = 0 ∧
      (∀ q, q < steps → (runStepsAt solverInstrAt q s).pc ≠ 896) ∧
      (∀ q, q < steps → (runStepsAt solverInstrAt q s).pc ≠ 918) := by
  let k := if s.ctrl rDiff = 6 then 16 else 3 * s.ctrl rDiff
  let y := runStepsAt solverInstrAt k s
  have cert : k ≤ 19 ∧
      ((s.ctrl rDiff = 1 ∧ y.pc = 932) ∨ (s.ctrl rDiff = 2 ∧ y.pc = 1156) ∨
        (s.ctrl rDiff = 3 ∧ y.pc = 1165) ∨ (s.ctrl rDiff = 4 ∧ y.pc = 1191) ∨
        (s.ctrl rDiff = 5 ∧ y.pc = 1087) ∨ (s.ctrl rDiff = 6 ∧ y.pc = 1101)) ∧
      y.st = RamStatus.running ∧
      y.data = s.data ∧
      (∀ c : Fin 16, c ≠ rCond → c ≠ rTmp2 → y.ctrl c = s.ctrl c) ∧
      loadAddrsAt solverInstrAt k s = [] ∧ storeAddrsAt solverInstrAt k s = [] ∧
      ReadPrefix solverInstrAt (fun _ p => 918 < p ∧ p < 2048) k s := by
    have f1245 : solverInstrAt 1245 = .constC rTmp2 1 := rfl
    have f1246 : solverInstrAt 1246 = .cmpEQC rCond rDiff rTmp2 := rfl
    have f1247 : solverInstrAt 1247 = .jumpIfC rCond 932 := rfl
    have f1248 : solverInstrAt 1248 = .constC rTmp2 2 := rfl
    have f1249 : solverInstrAt 1249 = .cmpEQC rCond rDiff rTmp2 := rfl
    have f1250 : solverInstrAt 1250 = .jumpIfC rCond 1156 := rfl
    have f1251 : solverInstrAt 1251 = .constC rTmp2 3 := rfl
    have f1252 : solverInstrAt 1252 = .cmpEQC rCond rDiff rTmp2 := rfl
    have f1253 : solverInstrAt 1253 = .jumpIfC rCond 1165 := rfl
    have f1254 : solverInstrAt 1254 = .constC rTmp2 4 := rfl
    have f1255 : solverInstrAt 1255 = .cmpEQC rCond rDiff rTmp2 := rfl
    have f1256 : solverInstrAt 1256 = .jumpIfC rCond 1191 := rfl
    have f1257 : solverInstrAt 1257 = .constC rTmp2 5 := rfl
    have f1258 : solverInstrAt 1258 = .cmpEQC rCond rDiff rTmp2 := rfl
    have f1259 : solverInstrAt 1259 = .jumpIfC rCond 1087 := rfl
    have f1260 : solverInstrAt 1260 = .jump 1101 := rfl
    rcases hc with h|h|h|h|h|h <;>
      simp +decide only [k,y,runStepsAt,loadAddrsAt,storeAddrsAt,ReadPrefix,stepAt,ramNextPc,
      Function.update_apply,Nat.reduceAdd,↓reduceIte,List.nil_append,true_and,and_true,
        h,hrun,hpc,f1245,f1246,f1247,f1248,f1249,f1250,f1251,f1252,
        f1253,f1254,f1255,f1256,f1257,f1258,f1259,f1260,Nat.reduceMul,or_false,or_true,and_false,
        show 1 < ctrlBound n w by have := le_512_ctrlBound n w; omega,
        show 2 < ctrlBound n w by have := le_512_ctrlBound n w; omega,
        show 3 < ctrlBound n w by have := le_512_ctrlBound n w; omega,
        show 4 < ctrlBound n w by have := le_512_ctrlBound n w; omega,
        show 5 < ctrlBound n w by have := le_512_ctrlBound n w; omega]
    all_goals intros; simp_all
  obtain ⟨bound,ret,st,d,c,l,t,p⟩ := cert
  have safe (q) (lt : q < k) := (p.atStep q lt).1
  have ne (q) (lt : q < k) : (runStepsAt solverInstrAt q s).pc ≠ 71 := by have := safe q lt; omega
  exact ⟨k,y,bound,rfl,ret,st,congrFun d,c,runStepsAt_ctrlBounded hbd,l,t,
    runningBeforeReadExit st,ne,fun q h => (p.atStep q h).2,
    newtonEntriesAt_eq_zero_of_pc_ne _ _ _ ne,
    fun q h => by have := safe q h; omega,fun q h => (safe q h).ne'⟩

/-- Compatibility projection of `ramCenterDispatcher_correct_withPc`,
retaining the existing public dispatcher contract. -/
theorem ramCenterDispatcher_correct {n w : ℕ} (s : RamState n w)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 1245)
    (hc : s.ctrl rDiff = 1 ∨ s.ctrl rDiff = 2 ∨ s.ctrl rDiff = 3 ∨
      s.ctrl rDiff = 4 ∨ s.ctrl rDiff = 5 ∨ s.ctrl rDiff = 6)
    (hbd : CtrlBounded s) :
    ∃ (steps : ℕ) (y : RamState n w), steps ≤ 19 ∧
      runStepsAt solverInstrAt steps s = y ∧
      ((s.ctrl rDiff = 1 ∧ y.pc = 932) ∨ (s.ctrl rDiff = 2 ∧ y.pc = 1156) ∨
        (s.ctrl rDiff = 3 ∧ y.pc = 1165) ∨ (s.ctrl rDiff = 4 ∧ y.pc = 1191) ∨
        (s.ctrl rDiff = 5 ∧ y.pc = 1087) ∨ (s.ctrl rDiff = 6 ∧ y.pc = 1101)) ∧
      y.st = RamStatus.running ∧
      (∀ d : Fin 8, y.data d = s.data d) ∧
      (∀ c : Fin 16, c ≠ rCond → c ≠ rTmp2 → y.ctrl c = s.ctrl c) ∧
      CtrlBounded y ∧ loadAddrsAt solverInstrAt steps s = [] ∧
      storeAddrsAt solverInstrAt steps s = [] ∧
      (∀ q, q < steps → (runStepsAt solverInstrAt q s).st = RamStatus.running) ∧
      (∀ q, q < steps → (runStepsAt solverInstrAt q s).pc ≠ 71) ∧
      (∀ q, q < steps → (runStepsAt solverInstrAt q s).pc < 2048) ∧
      newtonEntriesAt solverInstrAt steps s = 0 := by
  obtain ⟨steps, y, hsteps, hfin, hret, hstY, hdata, hctrl, hbdY,
      hloads, hstores, hpreRun, hpreNe, hpreLt, hnewton, _hno896, _hno918⟩ :=
    ramCenterDispatcher_correct_withPc s hrun hpc hc hbd
  exact ⟨steps, y, hsteps, hfin, hret, hstY, hdata, hctrl, hbdY,
    hloads, hstores, hpreRun, hpreNe, hpreLt, hnewton⟩

-- Each case supplies an exact instruction count. Only the two register frames remain.
local macro "closeCenter " k:num : tactic => `(tactic|
  (refine ⟨$k,_,by decide,EvalPath.localRun ?_ ?_ ?_,?_⟩ <;>
    simp +decide only [runStepsAt,loadAddrsAt,storeAddrsAt,ReadPrefix,stepAt,ramNextPc,
      Function.update_apply,Nat.reduceAdd,↓reduceIte,List.nil_append,true_and,and_true, *]
   try refine And.intro rfl ?_
   exact ⟨fun d hd => by simp [hd],fun c a b => by simp [a,b]⟩))

private theorem centerHalf {n w : ℕ} (x : RamState n w)
    (pc : x.pc = 1224) (st : x.st = .running) (one : x.ctrl rOne = 1)
    (code mm ww : ℕ) (tag : x.ctrl rDiff = code) (m : x.ctrl rM = mm) (u : x.ctrl rW = ww)
    (tags : code = 1 ∨ code = 2 ∨ code = 3 ∨ code = 4 ∨ code = 5 ∨ code = 6)
    (hz : code = 1 → 1 < mm → 1 < w)
    (hg : code = 2 ∨ code = 3 ∨ code = 4 → 1 < w)
    (hr : code = 5 ∨ code = 6 → ww ≠ 1 → 1 < w) :
    ∃ k y, k ≤ 16 ∧ EvalPath x y k [] ∧ y.pc = 1245 ∧ y.st = .running ∧
      y.data dCell = (if x.ctrl rI = x.ctrl rRowEnd then x.data dCell
        else if code = 1 then (if 1 < mm then x.data dCell >>> 1 else 0)
        else if code = 5 ∨ code = 6 then (if ww = 1 then 0 else x.data dCell >>> 1)
        else x.data dCell >>> 1) ∧
      (∀ d, d ≠ dCell → y.data d = x.data d) ∧
      ∀ c, c ≠ rCond → c ≠ rTmp2 → y.ctrl c = x.ctrl c := by
  have f1224 : solverInstrAt 1224 = .cmpEQC rCond rI rRowEnd := rfl
  have f1225 : solverInstrAt 1225 = .jumpIfC rCond 1244 := rfl
  have f1226 : solverInstrAt 1226 = .constC rTmp2 5 := rfl
  have f1227 : solverInstrAt 1227 = .cmpEQC rCond rDiff rTmp2 := rfl
  have f1228 : solverInstrAt 1228 = .jumpIfC rCond 1237 := rfl
  have f1229 : solverInstrAt 1229 = .constC rTmp2 6 := rfl
  have f1230 : solverInstrAt 1230 = .cmpEQC rCond rDiff rTmp2 := rfl
  have f1231 : solverInstrAt 1231 = .jumpIfC rCond 1237 := rfl
  have f1232 : solverInstrAt 1232 = .constC rTmp2 1 := rfl
  have f1233 : solverInstrAt 1233 = .cmpEQC rCond rDiff rTmp2 := rfl
  have f1234 : solverInstrAt 1234 = .jumpIfC rCond 1241 := rfl
  have f1235 : solverInstrAt 1235 = .shrD dCell dCell rOne := rfl
  have f1236 : solverInstrAt 1236 = .jump 1244 := rfl
  have f1237 : solverInstrAt 1237 = .cmpEQC rCond rW rOne := rfl
  have f1238 : solverInstrAt 1238 = .jumpIfC rCond 1243 := rfl
  have f1239 : solverInstrAt 1239 = .shrD dCell dCell rOne := rfl
  have f1240 : solverInstrAt 1240 = .jump 1244 := rfl
  have f1241 : solverInstrAt 1241 = .cmpLTC rCond rOne rM := rfl
  have f1242 : solverInstrAt 1242 = .jumpIfC rCond 1235 := rfl
  have f1243 : solverInstrAt 1243 = .constD dCell 0 := rfl
  have f1244 : solverInstrAt 1244 = .jump 1245 := rfl
  have b1 : 1 < ctrlBound n w := by have := le_512_ctrlBound n w; omega
  have b5 : 5 < ctrlBound n w := by have := le_512_ctrlBound n w; omega
  have b6 : 6 < ctrlBound n w := by have := le_512_ctrlBound n w; omega
  by_cases eq : x.ctrl rI = x.ctrl rRowEnd
  · refine ⟨3,_,by decide,EvalPath.localRun ?_ ?_ ?_,?_⟩ <;>
      simp +decide only [runStepsAt,loadAddrsAt,storeAddrsAt,ReadPrefix,stepAt,ramNextPc,
      Function.update_apply,Nat.reduceAdd,↓reduceIte,List.nil_append,true_and,and_true,pc,st,eq,f1224,f1225,f1244]
    exact fun c h _ => by simp [h]
  have gen : code = 1 ∨ code = 5 ∨ code = 6 ∨ (code ≠ 1 ∧ code ≠ 5 ∧ code ≠ 6 ∧ 1 < w) := by
    by_cases h : code = 2 ∨ code = 3 ∨ code = 4
    · have := hg h; omega
    omega
  rcases gen with h|h|h|⟨a,b,c,width⟩
  · by_cases t : 1 < mm
    · have width := hz h t
      closeCenter 16
    · closeCenter 15
  · by_cases t : ww = 1
    · closeCenter 9
    · have width := hr (Or.inl h) t
      closeCenter 10
  · by_cases t : ww = 1
    · closeCenter 12
    · have width := hr (Or.inr h) t
      closeCenter 13
  · closeCenter 14

/-- Center segment (1207): active load, conditional halving routed by the
return code in `rDiff` (code 1: width-guarded half; codes 5/6: residual
guard on `rW = 1`; codes 2/3/4: plain half), then the return dispatcher.
`mm`/`ww` are the caller's `rM`/`rW` values. -/
theorem ramCenterSeg_correct {n w e : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w) (he : e < w)
    (Q : FormalQuadraticForm n w) {a b : Fin n} (code mm ww : ℕ)
    (s : RamState n w)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 1207)
    (hcoderange : code = 1 ∨ code = 2 ∨ code = 3 ∨ code = 4 ∨ code = 5 ∨ code = 6)
    (hcode : s.ctrl rDiff = code)
    (ha : s.ctrl rI = a.val) (hb : s.ctrl rRowEnd = b.val)
    (hN : s.ctrl rN = n) (hOne : s.ctrl rOne = 1) (hE : s.ctrl rE = e)
    (hM : s.ctrl rM = mm) (hW : s.ctrl rW = ww) (hzero : code = 1 → 1 < mm → 1 < w)
    (hgen : code = 2 ∨ code = 3 ∨ code = 4 → 1 < w)
    (hres : (code = 5 ∨ code = 6) → ww ≠ 1 → 1 < w)
    (hinput : s.input = packedInput Q) (hbd : CtrlBounded s) :
    ∃ (steps : ℕ) (y : RamState n w), steps ≤ 60 ∧
      runStepsAt solverInstrAt steps s = y ∧
      ((code = 1 ∧ y.pc = 932) ∨ (code = 2 ∧ y.pc = 1156) ∨ (code = 3 ∧ y.pc = 1165) ∨
        (code = 4 ∧ y.pc = 1191) ∨ (code = 5 ∧ y.pc = 1087) ∨ (code = 6 ∧ y.pc = 1101)) ∧
      y.st = RamStatus.running ∧
      y.data dCell =
        (if a = b then enc w (activeFormAt Q e he.le s(a, b))
         else if code = 1 then (if 1 < mm then enc w (activeFormAt Q e he.le s(a, b)) >>> 1 else 0)
         else if code = 5 ∨ code = 6 then (if ww = 1 then 0 else enc w (activeFormAt Q e he.le s(a, b)) >>> 1)
         else enc w (activeFormAt Q e he.le s(a, b)) >>> 1) ∧
      loadAddrsAt solverInstrAt steps s = [triAddr n a.val b.val] ∧
      (∀ d : Fin 8, d ≠ dCell → y.data d = s.data d) ∧
      (∀ c : Fin 16, c ≠ rCond → c ≠ rHi → c ≠ rTmp → c ≠ rTmp2 → c ≠ rMid →
        c ≠ rAddr → y.ctrl c = s.ctrl c) ∧
      storeAddrsAt solverInstrAt steps s = [] ∧ y.input = s.input ∧
      y.output = s.output ∧ CtrlBounded y ∧
      (∀ q, q < steps →
        (runStepsAt solverInstrAt q s).st = RamStatus.running) ∧
      (∀ q, q < steps → (runStepsAt solverInstrAt q s).pc ≠ 71) ∧
      (∀ q, q < steps → (runStepsAt solverInstrAt q s).pc < 2048) ∧
      newtonEntriesAt solverInstrAt steps s = 0 := by
  obtain ⟨i,x,hi,rx,px,sx,cell,_,lx,dx,cx,tx,_,_,bx,_,nx,ux,_⟩ :=
    ramLoadActCtr_correct hn hw he Q s hrun hpc ha hb hN hOne hE hinput hbd
  have read : EvalPath s x i [triAddr n a.val b.val] := ⟨rx,lx,tx,nx,ux⟩
  have keep (c : Fin 16) (h : c ≠ rCond ∧ c ≠ rHi ∧ c ≠ rTmp ∧ c ≠ rTmp2 ∧
      c ≠ rMid ∧ c ≠ rAddr) : x.ctrl c = s.ctrl c :=
    cx c h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2
  have tag := (keep rDiff (by decide)).trans hcode
  obtain ⟨j,y,hj,half,py,sy,v,dy,cy⟩ :=
    centerHalf x px sx ((keep rOne (by decide)).trans hOne) code mm ww tag
      ((keep rM (by decide)).trans hM) ((keep rW (by decide)).trans hW)
      hcoderange hzero hgen hres
  simp only [(keep rI (by decide)).trans ha,(keep rRowEnd (by decide)).trans hb,cell,Fin.val_inj] at v
  have tag' := (cy rDiff (by decide) (by decide)).trans tag
  obtain ⟨k,z,hk,rz,ret,sz,dz,cz,bz,lz,tz,_,nz,uz,_⟩ :=
    ramCenterDispatcher_correct y sy py (by rw [tag']; exact hcoderange) (half.bd bx)
  rw [tag'] at ret
  have dispatch : EvalPath y z k [] := ⟨rz,lz,tz,nz,uz⟩
  have path := (read.join half).join dispatch
  exact ⟨i+j+k,z,by omega,path.run,ret,sz,(dz _).trans v,path.loads,
    fun d h => (dz d).trans ((dy d h).trans (dx d h)),
    fun c a b d e f g => (cz c a e).trans ((cy c a e).trans (cx c a b d e f g)),
    path.stores,path.input,path.output,bz,path.running sz,path.ne,path.lt,path.count⟩

end Dyadic.RankOne
