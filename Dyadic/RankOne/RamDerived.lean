module

public import Dyadic.RankOne.RamActiveReads
public import Dyadic.RankOne.RamNewton
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

namespace Dyadic.RankOne

/-- Trace facts that compose across the arithmetic blocks and both shared reads. -/
private structure SquarePath {n w : ℕ} (x y : RamState n w) (k : ℕ) (ls : List ℕ) : Prop where
  run : runStepsAt ramInstrAt2 k x = y
  loads : loadAddrsAt ramInstrAt2 k x = ls
  stores : storeAddrsAt ramInstrAt2 k x = []
  out : y.output = x.output
  safe : ∀ q, q < k → (runStepsAt ramInstrAt2 q x).pc ≠ 71

private theorem SquarePath.join {n w a b : ℕ} {x y z : RamState n w} {l m : List ℕ}
    (h : SquarePath x y a l) (g : SquarePath y z b m) :
    SquarePath x z (a+b) (l ++ m) := by
  refine ⟨by rw [runStepsAt_add,h.run,g.run], by rw [loadAddrsAt_add,h.run,h.loads,g.loads],
    by rw [storeAddrsAt_add,h.run,h.stores,g.stores]; rfl, g.out.trans h.out, ?_⟩
  intro q hq
  by_cases lt : q < a
  · exact h.safe q lt
  rw [show q = a + (q-a) by omega,runStepsAt_add,h.run]
  exact g.safe _ (by omega)

private theorem localPath {n w k : ℕ} {x : RamState n w}
    (h : loadAddrsAt ramInstrAt2 k x = [] ∧ storeAddrsAt ramInstrAt2 k x = [] ∧
      (runStepsAt ramInstrAt2 k x).output = x.output ∧
      ReadPrefix ramInstrAt2 (fun _ pc => pc ≠ 71) k x) :
    SquarePath x (runStepsAt ramInstrAt2 k x) k [] :=
  ⟨rfl,h.1,h.2.1,h.2.2.1,h.2.2.2.atStep⟩

private structure CenterSite (p : ℕ) (idx : Fin 16) (dst : Fin 8) : Prop where
  op0 : ramInstrAt2 p = .movD dst dCell
  op1 : ramInstrAt2 (p+1) = .cmpEQC rCond idx rCursor
  op2 : ramInstrAt2 (p+2) = .jumpIfC rCond (p+10)
  op3 : ramInstrAt2 (p+3) = .constC rTmp2 1
  op4 : ramInstrAt2 (p+4) = .cmpLTC rCond rTmp2 rM
  op5 : ramInstrAt2 (p+5) = .jumpIfC rCond (p+7)
  op6 : ramInstrAt2 (p+6) = .jump (p+9)
  op7 : ramInstrAt2 (p+7) = .shrD dst dst rOne
  op8 : ramInstrAt2 (p+8) = .jump (p+10)
  op9 : ramInstrAt2 (p+9) = .constD dst 0

private theorem centerHalf {p : ℕ} {idx : Fin 16} {dst : Fin 8}
    (site : CenterSite p idx dst) (lo : 71 < p) {n w e : ℕ} (he : e < w) (x : RamState n w)
    (pc : x.pc = p) (st : x.st = .running) (one : x.ctrl rOne = 1)
    (m : x.ctrl rM = w-e) (v : ZMod (2^(w-e))) (cell : x.data dCell = enc w v) :
    ∃ k y, k ≤ 8 ∧ SquarePath x y k [] ∧ y.pc = p+10 ∧ y.st = .running ∧
      y.data dst = enc w (if x.ctrl idx = x.ctrl rCursor then v else halfSafe v) ∧
      (∀ d, d ≠ dst → y.data d = x.data d) ∧
      ∀ c, c ≠ rCond → c ≠ rTmp2 → y.ctrl c = x.ctrl c := by
  have sm : 1 < ctrlBound n w := lt_of_lt_of_le (by decide : 1 < 8192) (le_max_left _ _)
  have halfVal : (halfSafe v).val = v.val / 2 := by
    rw [halfSafe_eq,half,ZMod.val_natCast,Nat.mod_eq_of_lt
      (lt_of_le_of_lt (Nat.div_le_self _ _) (ZMod.val_lt _))]
  by_cases eq : x.ctrl idx = x.ctrl rCursor
  · refine ⟨3,_,by decide,localPath ?_,?_⟩ <;>
      simp +decide only [runStepsAt,loadAddrsAt,storeAddrsAt,ReadPrefix,stepAt,ramNextPc,
        pc,st,Function.update_apply,Nat.add_assoc,Nat.reduceAdd,↓reduceIte,List.nil_append,true_and,and_true,
        site.op0,site.op1,site.op2,
        eq,cell]
    · omega
    · exact ⟨fun d hd => by simp [hd],fun c h _ => by simp [h]⟩
  by_cases big : 1 < w-e
  · have sh : (enc w v >>> (1 : ℕ)) = enc w (halfSafe v) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,enc_toNat (by omega : w-e ≤ w),
        enc_toNat (by omega : w-e ≤ w),halfVal]
    have ok : 1 < w := by omega
    refine ⟨8,_,by decide,localPath ?_,?_⟩ <;>
      simp +decide only [runStepsAt,loadAddrsAt,storeAddrsAt,ReadPrefix,stepAt,ramNextPc,
        pc,st,Function.update_apply,Nat.add_assoc,Nat.reduceAdd,↓reduceIte,List.nil_append,true_and,and_true,
        site.op0,site.op1,site.op2,site.op3,site.op4,site.op5,site.op7,site.op8,
        eq,cell,big,m,sm,one,ok,sh]
    · omega
    · exact ⟨fun d hd => by simp [hd],fun c h t => by simp [h,t]⟩
  · have zero : BitVec.ofNat w 0 = enc w (halfSafe v) := by
      apply BitVec.eq_of_toNat_eq
      have l := ZMod.val_lt v
      have l2 : v.val < 2 := lt_of_lt_of_eq l (by rw [show w-e = 1 by omega]; rfl)
      rw [enc_toNat (by omega : w-e ≤ w),halfVal]
      simp
      omega
    refine ⟨8,_,by decide,localPath ?_,?_⟩ <;>
      simp +decide only [runStepsAt,loadAddrsAt,storeAddrsAt,ReadPrefix,stepAt,ramNextPc,
        pc,st,Function.update_apply,Nat.add_assoc,Nat.reduceAdd,↓reduceIte,List.nil_append,true_and,and_true,
        site.op0,site.op1,site.op2,site.op3,site.op4,site.op5,site.op6,site.op9,
        eq,cell,big,m,sm,zero]
    · omega
    · exact ⟨fun d hd => by simp [hd],fun c h t => by simp [h,t]⟩


private theorem squareSetup {n w : ℕ} (x : RamState n w)
    (pc : x.pc = 238) (st : x.st = .running) {same : Prop} [Decidable same]
    (test : x.ctrl rW = x.ctrl rRowEnd ↔ same) :
    ∃ y, SquarePath x y 4 [] ∧ y.pc = (if same then 305 else 242) ∧ y.st = .running ∧
      y.ctrl rI = x.ctrl rCursor ∧ y.ctrl rRowEnd = x.ctrl rW ∧ y.data = x.data ∧
      ∀ c, c ≠ rI → c ≠ rRowEnd → c ≠ rCond → y.ctrl c = x.ctrl c := by
  have f238 : ramInstrAt2 238 = .cmpEQC rCond rW rRowEnd := rfl
  have f239 : ramInstrAt2 239 = .jumpIfC rCond 303 := rfl
  have f240 : ramInstrAt2 240 = .movC rI rCursor := rfl
  have f241 : ramInstrAt2 241 = .movC rRowEnd rW := rfl
  have f303 : ramInstrAt2 303 = .movC rI rCursor := rfl
  have f304 : ramInstrAt2 304 = .movC rRowEnd rW := rfl
  refine ⟨_,localPath ?_,?_⟩ <;> by_cases eq : same <;>
    simp +decide only [runStepsAt,loadAddrsAt,storeAddrsAt,ReadPrefix,stepAt,ramNextPc,
        pc,st,Function.update_apply,Nat.reduceAdd,↓reduceIte,List.nil_append,true_and,and_true,
        f238,f239,f240,f241,f303,f304,test,eq]
  all_goals intro c i r h; simp [i,r,h]

private theorem squareRead (same second : Prop) [Decidable same] [Decidable second] {n w e : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (he : e < w) (Q : FormalQuadraticForm n w) {i j : Fin n}
    (s : RamState n w)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = (if second then (if same then 334 else 271)
      else (if same then 305 else 242)))
    (hi : s.ctrl rI = i.val) (hj : s.ctrl rRowEnd = j.val)
    (hN : s.ctrl rN = n) (hOne : s.ctrl rOne = 1) (hE : s.ctrl rE = e)
    (hinput : s.input = packedInput Q) (hbd : CtrlBounded s) :
    ∃ y : RamState n w, runStepsAt ramInstrAt2 14 s = y ∧ y.pc = (if second then (if same then 351 else 288)
      else (if same then 322 else 259)) ∧
      y.st = RamStatus.running ∧
      y.data dCell = enc w (activeFormAt Q e he.le s(i, j)) ∧
      y.ctrl rAddr = triAddr n i.val j.val ∧
      loadAddrsAt ramInstrAt2 14 s = [triAddr n i.val j.val] ∧
      (∀ d : Fin 8, d ≠ dCell → y.data d = s.data d) ∧
      (∀ c : Fin 16, c ≠ rLo → c ≠ rHi → c ≠ rDiff → c ≠ rTmp →
        c ≠ rTmp2 → c ≠ rMid → c ≠ rAddr → c ≠ rCond →
        y.ctrl c = s.ctrl c) ∧
      storeAddrsAt ramInstrAt2 14 s = [] ∧ y.output = s.output ∧
      y.input = s.input ∧ CtrlBounded y ∧
      (∀ q, q < 14 → (runStepsAt ramInstrAt2 q s).st = RamStatus.running) ∧
      (∀ q, q < 14 → (runStepsAt ramInstrAt2 q s).pc ≠ 71) := by
  by_cases q : second <;> by_cases h : same <;> simp only [q,h,↓reduceIte] at hpc ⊢
  · exact ramActiveAccessCopy6 hn hw he Q s hrun hpc hi hj hN hOne hE hinput hbd
  · exact ramActiveAccessCopy4 hn hw he Q s hrun hpc hi hj hN hOne hE hinput hbd
  · exact ramActiveAccessCopy5 hn hw he Q s hrun hpc hi hj hN hOne hE hinput hbd
  · exact ramActiveAccessCopy3 hn hw he Q s hrun hpc hi hj hN hOne hE hinput hbd

private theorem squareCenter (same : Prop) [Decidable same] {n w e : ℕ} (he : e < w)
    (x : RamState n w) (pc : x.pc = (if same then 322 else 259)) (st : x.st = .running)
    (one : x.ctrl rOne = 1) (m : x.ctrl rM = w-e) (v : ZMod (2^(w-e)))
    (cell : x.data dCell = enc w v) :
    ∃ k y, k ≤ 10 ∧ SquarePath x y k [] ∧ y.pc = (if same then 334 else 271) ∧ y.st = .running ∧
      y.ctrl rI = x.ctrl rCursor ∧ y.ctrl rRowEnd = x.ctrl rCursor ∧
      y.data dX = enc w (if x.ctrl rW = x.ctrl rCursor then v else halfSafe v) ∧
      (∀ d, d ≠ dX → y.data d = x.data d) ∧
      ∀ c, c ≠ rI → c ≠ rRowEnd → c ≠ rCond → c ≠ rTmp2 → y.ctrl c = x.ctrl c := by
  let p := if same then 322 else 259
  have site : CenterSite p rW dX := by
    unfold p
    split <;> constructor <;> rfl
  have lo : 71 < p := by unfold p; split <;> decide
  obtain ⟨k,z,hk,t,pz,sz,vz,dz,cz⟩ := centerHalf site lo he x pc st one m v cell
  have f : ramInstrAt2 (p+10) = .movC rI rCursor := by unfold p; split <;> rfl
  have g : ramInstrAt2 (p+11) = .movC rRowEnd rCursor := by unfold p; split <;> rfl
  have endPc : p+12 = (if same then 334 else 271) := by unfold p; split <;> rfl
  have cur := cz rCursor (by decide) (by decide)
  refine ⟨k+2,_,by omega,t.join (localPath ?_),?_⟩ <;>
    simp +decide only [runStepsAt,loadAddrsAt,storeAddrsAt,ReadPrefix,stepAt,ramNextPc,
      pz,sz,f,g,Function.update_apply,Nat.add_assoc,Nat.reduceAdd,↓reduceIte,List.nil_append,
      true_and,and_true,endPc,cur,vz]
  · omega
  · refine ⟨dz,?_⟩
    intro c i j h l
    simp [i,j,cz c h l]

private theorem squareFinish (same : Prop) [Decidable same] {n w e : ℕ} (he : e < w) (x : RamState n w)
    (pc : x.pc = (if same then 351 else 288)) (st : x.st = .running) (ee : x.ctrl rE = e)
    (m : x.ctrl rM = w-e) (a b p t : ZMod (2^(w-e)))
    (ha : x.data dX = enc w a) (hb : x.data dTmp = enc w b)
    (hp : x.data dCell = enc w p) (ht : x.data dOut = enc w t) :
    ∃ y, SquarePath x y (if same then 12 else 17) [] ∧ y.pc = 363 ∧ y.st = .running ∧
      y.ctrl rI = x.ctrl rW ∧ y.ctrl rW = w ∧ y.data dCell = enc w ((if same then a*a else 2*(a*b))-p*t) ∧
      (∀ d, d ≠ dCell → d ≠ dAcc → d ≠ dTmp → y.data d = x.data d) ∧
      ∀ c, c ≠ rI → c ≠ rW → y.ctrl c = x.ctrl c := by
  have f351 : ramInstrAt2 351 = .movD dAcc dCell := rfl
  have f352 : ramInstrAt2 352 = .mulD dCell dX dX := rfl
  have f353 : ramInstrAt2 353 = .shlD dCell dCell rE := rfl
  have f354 : ramInstrAt2 354 = .shrD dCell dCell rE := rfl
  have f355 : ramInstrAt2 355 = .mulD dTmp dAcc dOut := rfl
  have f356 : ramInstrAt2 356 = .shlD dTmp dTmp rE := rfl
  have f357 : ramInstrAt2 357 = .shrD dTmp dTmp rE := rfl
  have f358 : ramInstrAt2 358 = .subD dCell dCell dTmp := rfl
  have f359 : ramInstrAt2 359 = .shlD dCell dCell rE := rfl
  have f360 : ramInstrAt2 360 = .shrD dCell dCell rE := rfl
  have f288 : ramInstrAt2 288 = .movD dAcc dCell := rfl
  have f289 : ramInstrAt2 289 = .mulD dCell dX dTmp := rfl
  have f290 : ramInstrAt2 290 = .shlD dCell dCell rE := rfl
  have f291 : ramInstrAt2 291 = .shrD dCell dCell rE := rfl
  have f292 : ramInstrAt2 292 = .addD dCell dCell dCell := rfl
  have f293 : ramInstrAt2 293 = .shlD dCell dCell rE := rfl
  have f294 : ramInstrAt2 294 = .shrD dCell dCell rE := rfl
  have f295 : ramInstrAt2 295 = .mulD dTmp dAcc dOut := rfl
  have f296 : ramInstrAt2 296 = .shlD dTmp dTmp rE := rfl
  have f297 : ramInstrAt2 297 = .shrD dTmp dTmp rE := rfl
  have f298 : ramInstrAt2 298 = .subD dCell dCell dTmp := rfl
  have f299 : ramInstrAt2 299 = .shlD dCell dCell rE := rfl
  have f300 : ramInstrAt2 300 = .shrD dCell dCell rE := rfl
  have f301 : ramInstrAt2 301 = .movC rI rW := rfl
  have f302 : ramInstrAt2 302 = .jump 361 := rfl
  have f361 : ramInstrAt2 361 = .movC rI rW := rfl
  have f362 : ramInstrAt2 362 = .addC rW rE rM := rfl
  have tr (v : BitVec w) : ((v <<< e) >>> e) = truncBV w (w-e) v := by
    unfold truncBV
    rw [show w-(w-e) = e by omega]
  have ok := w_lt_ctrlBound n w
  have h : 1 ≤ w-e := by omega
  have l : w-e ≤ w := by omega
  have add : e+(w-e) = w := by omega
  by_cases eq : same <;> simp only [eq,↓reduceIte] at pc ⊢ <;>
    refine ⟨_,localPath ?_,?_⟩ <;>
    simp +decide only [runStepsAt,loadAddrsAt,storeAddrsAt,ReadPrefix,stepAt,ramNextPc,
        pc,st,Function.update_apply,Nat.reduceAdd,↓reduceIte,List.nil_append,true_and,and_true,
        f351,f352,f353,f354,f355,f356,f357,f358,f359,f360,
        f288,f289,f290,f291,f292,f293,f294,f295,f296,f297,f298,f299,f300,f301,f302,f361,f362,
        ee,m,he,ha,hb,hp,ht,add,ok,tr,truncBV_enc_mul h l,truncBV_enc_add h l,truncBV_enc_sub h l,two_mul]
  all_goals exact ⟨fun d i j k => by simp [i,j,k],fun c i j => by simp [i,j]⟩


private theorem squareBranch {n w e : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (he : e < w) (Q : FormalQuadraticForm n w) (pivot a b : Fin n)
    (sB : RamState n w)
    (hrun : sB.st = RamStatus.running) (hpc : sB.pc = 238)
    (hTmp : sB.data dTmp = enc w (if b = pivot then
      activeFormAt Q e he.le s(pivot, pivot)
      else halfSafe (activeFormAt Q e he.le s(pivot, b))))
    (hOut : sB.data dOut = enc w (activeFormAt Q e he.le s(a, b)))
    (hW : sB.ctrl rW = a.val) (hR : sB.ctrl rRowEnd = b.val)
    (hPiv : sB.ctrl rCursor = pivot.val) (hE : sB.ctrl rE = e)
    (hM : sB.ctrl rM = w - e) (hN : sB.ctrl rN = n) (hOne : sB.ctrl rOne = 1)
    (hinput : sB.input = packedInput Q) (hbd : CtrlBounded sB) :
    ∃ (steps : ℕ) (y : RamState n w), steps ≤ (if a = b then 54 else 59) ∧
      runStepsAt ramInstrAt2 steps sB = y ∧ y.pc = 363 ∧
      y.st = RamStatus.running ∧
      y.data dCell = enc w ((if a = b then ((if a = pivot then
          activeFormAt Q e he.le s(pivot, pivot)
          else halfSafe (activeFormAt Q e he.le s(pivot, a))) *
        (if a = pivot then activeFormAt Q e he.le s(pivot, pivot)
          else halfSafe (activeFormAt Q e he.le s(pivot, a)))) else 2 * ((if a = pivot then
          activeFormAt Q e he.le s(pivot, pivot)
          else halfSafe (activeFormAt Q e he.le s(pivot, a))) *
        (if b = pivot then activeFormAt Q e he.le s(pivot, pivot)
          else halfSafe (activeFormAt Q e he.le s(pivot, b))))) -
        activeFormAt Q e he.le s(pivot, pivot) *
          activeFormAt Q e he.le s(a, b)) ∧
      y.ctrl rW = w ∧ y.ctrl rI = a.val ∧ y.ctrl rCursor = pivot.val ∧
      y.ctrl rM = w - e ∧
      y.ctrl rN = n ∧ y.ctrl rE = e ∧
      loadAddrsAt ramInstrAt2 steps sB =
        [triAddr n pivot.val a.val, triAddr n pivot.val pivot.val] ∧
      (∀ d : Fin 8, d ≠ dCell → d ≠ dAcc → d ≠ dX → d ≠ dTmp → d ≠ dOut →
        y.data d = sB.data d) ∧
      (∀ c : Fin 16, c ≠ rW → c ≠ rI → c ≠ rRowEnd → c ≠ rLo → c ≠ rHi → c ≠ rDiff →
        c ≠ rTmp → c ≠ rTmp2 → c ≠ rMid → c ≠ rAddr → c ≠ rCond → c ≠ rE →
        y.ctrl c = sB.ctrl c) ∧
      storeAddrsAt ramInstrAt2 steps sB = [] ∧ y.output = sB.output ∧
      y.input = sB.input ∧ CtrlBounded y ∧
      (∀ q, q < steps →
        (runStepsAt ramInstrAt2 q sB).st = RamStatus.running) ∧
      (∀ q, q < steps → (runStepsAt ramInstrAt2 q sB).pc ≠ 71) := by
  obtain ⟨x,u,px,sx,ix,jx,dx,cx⟩ := squareSetup (same := a = b) sB hpc hrun
    (by rw [hW,hR,Fin.val_inj])
  have ux := u.run
  have bx : CtrlBounded x := ux ▸ runStepsAt_ctrlBounded hbd
  have inx : x.input = sB.input := ux ▸ runStepsAt_input ramInstrAt2 4 sB
  have nx := (cx rN (by decide) (by decide) (by decide)).trans hN
  have ox := (cx rOne (by decide) (by decide) (by decide)).trans hOne
  have ex := (cx rE (by decide) (by decide) (by decide)).trans hE
  obtain ⟨y,ry,py,sy,vy,_,ly,dy,cy,ty,oy,iy,by',_,ny⟩ :=
    squareRead (a = b) False hn hw he Q (i := pivot) (j := a) x sx px
      (ix.trans hPiv) (jx.trans hW) nx ox ex (inx.trans hinput) bx
  have v : SquarePath x y 14 [triAddr n pivot.val a.val] := ⟨ry,ly,ty,oy,ny⟩
  have fy (c : Fin 16) (h : c = rW ∨ c = rCursor ∨ c = rE ∨ c = rM ∨
      c = rN ∨ c = rOne) : y.ctrl c = sB.ctrl c := by
    refine (cy c ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).trans (cx c ?_ ?_ ?_)
    all_goals rcases h with h|h|h|h|h|h <;> rw [h] <;> decide
  obtain ⟨k,z,hk,t,pz,sz,iz,jz,vz,dz,cz⟩ := squareCenter (a = b) he y py sy
    ((fy rOne (by simp)).trans hOne) ((fy rM (by simp)).trans hM) _ vy
  simp only [fy rW (by simp),fy rCursor (by simp),hW,hPiv,Fin.val_inj] at vz
  have va : z.data dX = enc w (if a = pivot then activeFormAt Q e he.le s(pivot,pivot)
      else halfSafe (activeFormAt Q e he.le s(pivot,a))) := by
    by_cases h : a = pivot <;> simpa only [h, ↓reduceIte] using vz
  have pivotY := (fy rCursor (by simp)).trans hPiv
  have bz : CtrlBounded z := t.run ▸ runStepsAt_ctrlBounded by'
  have inz : z.input = sB.input :=
    (show z.input = y.input from t.run ▸ runStepsAt_input ramInstrAt2 k y).trans (iy.trans inx)
  have fz (c : Fin 16) (h : c = rW ∨ c = rCursor ∨ c = rE ∨ c = rM ∨
      c = rN ∨ c = rOne) : z.ctrl c = sB.ctrl c := by
    refine (cz c ?_ ?_ ?_ ?_).trans (fy c h)
    all_goals rcases h with h|h|h|h|h|h <;> rw [h] <;> decide
  obtain ⟨r,rr,pr,sr,vr,_,lr,dr,cr,tr,orr,ir,_,_,nr⟩ :=
    squareRead (a = b) True hn hw he Q (i := pivot) (j := pivot) z sz pz
      (iz.trans pivotY) (jz.trans pivotY) ((fz rN (by simp)).trans hN)
      ((fz rOne (by simp)).trans hOne) ((fz rE (by simp)).trans hE) (inz.trans hinput) bz
  have l : SquarePath z r 14 [triAddr n pivot.val pivot.val] := ⟨rr,lr,tr,orr,nr⟩
  have fr (c : Fin 16) (h : c = rW ∨ c = rCursor ∨ c = rE ∨ c = rM ∨ c = rN) :
      r.ctrl c = sB.ctrl c := by
    refine (cr c ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).trans (fz c (by rcases h with h|h|h|h|h <;> rw [h] <;> simp))
    all_goals rcases h with h|h|h|h|h <;> rw [h] <;> decide
  have data (d : Fin 8) (i : d ≠ dCell) (j : d ≠ dX) : r.data d = sB.data d :=
    (dr d i).trans ((dz d j).trans ((dy d i).trans (congrFun dx d)))
  have re := (fr rE (by simp)).trans hE
  have rm := (fr rM (by simp)).trans hM
  obtain ⟨f,g,pf,sf,fi,fw,fv,fd,fc⟩ := squareFinish (a = b) he r pr sr re rm _ _ _ _
    ((dr dX (by decide)).trans va) ((data dTmp (by decide) (by decide)).trans hTmp)
    vr ((data dOut (by decide) (by decide)).trans hOut)
  have path := (((u.join v).join t).join l).join g
  have keep (c : Fin 16) (i : c ≠ rI) (j : c ≠ rW) := fc c i j
  refine ⟨_,f,?_,path.run,pf,sf,fv,fw,fi.trans ((fr rW (by simp)).trans hW),
    (keep rCursor (by decide) (by decide)).trans ((fr _ (by simp)).trans hPiv),
    (keep rM (by decide) (by decide)).trans rm,
    (keep rN (by decide) (by decide)).trans ((fr _ (by simp)).trans hN),
    (keep rE (by decide) (by decide)).trans re,path.loads,?_,?_,path.stores,path.out,
    (show f.input = r.input from g.run ▸ runStepsAt_input ramInstrAt2 (if a = b then 12 else 17) r).trans (ir.trans inz),?_,
    runningBeforeReadExit (by rw [path.run]; exact sf),path.safe⟩
  · split <;> omega
  · intro d i j m o _
    exact (fd d i j o).trans (data d i m)
  · intro c W I R L H D T U M A C _
    exact (fc c I W).trans ((cr c L H D T U M A C).trans ((cz c I R C U).trans
      ((cy c L H D T U M A C).trans (cx c I R C))))
  · rw [← path.run]; exact runStepsAt_ctrlBounded hbd

/-- Square-target diff branch (labels 238–302): from the `a = b` test
fallthrough, centerA/pivot reads and `2*cA*cB − pivot*target` arithmetic. -/
theorem ramSquareDiff_from {n w e : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (he : e < w) (Q : FormalQuadraticForm n w) (pivot a b : Fin n)
    (sB : RamState n w)
    (hrun : sB.st = RamStatus.running) (hpc : sB.pc = 238)
    (hTmp : sB.data dTmp = enc w (if b = pivot then
      activeFormAt Q e he.le s(pivot, pivot)
      else halfSafe (activeFormAt Q e he.le s(pivot, b))))
    (hOut : sB.data dOut = enc w (activeFormAt Q e he.le s(a, b)))
    (hW : sB.ctrl rW = a.val) (hR : sB.ctrl rRowEnd = b.val)
    (hPiv : sB.ctrl rCursor = pivot.val) (hE : sB.ctrl rE = e)
    (hM : sB.ctrl rM = w - e) (hN : sB.ctrl rN = n) (hOne : sB.ctrl rOne = 1)
    (hinput : sB.input = packedInput Q) (hbd : CtrlBounded sB)
    (hab : a ≠ b) :
    ∃ (steps : ℕ) (y : RamState n w), steps ≤ 59 ∧
      runStepsAt ramInstrAt2 steps sB = y ∧ y.pc = 363 ∧
      y.st = RamStatus.running ∧
      y.data dCell = enc w (2 * ((if a = pivot then
          activeFormAt Q e he.le s(pivot, pivot)
          else halfSafe (activeFormAt Q e he.le s(pivot, a))) *
        (if b = pivot then activeFormAt Q e he.le s(pivot, pivot)
          else halfSafe (activeFormAt Q e he.le s(pivot, b)))) -
        activeFormAt Q e he.le s(pivot, pivot) *
          activeFormAt Q e he.le s(a, b)) ∧
      y.ctrl rW = w ∧ y.ctrl rI = a.val ∧ y.ctrl rCursor = pivot.val ∧
      y.ctrl rM = w - e ∧
      y.ctrl rN = n ∧ y.ctrl rE = e ∧
      loadAddrsAt ramInstrAt2 steps sB =
        [triAddr n pivot.val a.val, triAddr n pivot.val pivot.val] ∧
      (∀ d : Fin 8, d ≠ dCell → d ≠ dAcc → d ≠ dX → d ≠ dTmp → d ≠ dOut →
        y.data d = sB.data d) ∧
      (∀ c : Fin 16, c ≠ rW → c ≠ rI → c ≠ rRowEnd → c ≠ rLo → c ≠ rHi → c ≠ rDiff →
        c ≠ rTmp → c ≠ rTmp2 → c ≠ rMid → c ≠ rAddr → c ≠ rCond → c ≠ rE →
        y.ctrl c = sB.ctrl c) ∧
      storeAddrsAt ramInstrAt2 steps sB = [] ∧ y.output = sB.output ∧
      y.input = sB.input ∧ CtrlBounded y ∧
      (∀ q, q < steps →
        (runStepsAt ramInstrAt2 q sB).st = RamStatus.running) ∧
      (∀ q, q < steps → (runStepsAt ramInstrAt2 q sB).pc ≠ 71) := by
  simpa only [hab,↓reduceIte] using
    squareBranch hn hw he Q pivot a b sB hrun hpc hTmp hOut hW hR hPiv hE hM hN hOne hinput hbd

/-- Square-target same branch (labels 238–362): `a = b` test taken,
centerA/pivot reads and `cA*cA − pivot*target` arithmetic. -/
theorem ramSquareSame_from {n w e : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (he : e < w) (Q : FormalQuadraticForm n w) (pivot a b : Fin n)
    (sB : RamState n w)
    (hrun : sB.st = RamStatus.running) (hpc : sB.pc = 238)
    (hTmp : sB.data dTmp = enc w (if b = pivot then
      activeFormAt Q e he.le s(pivot, pivot)
      else halfSafe (activeFormAt Q e he.le s(pivot, b))))
    (hOut : sB.data dOut = enc w (activeFormAt Q e he.le s(a, b)))
    (hW : sB.ctrl rW = a.val) (hR : sB.ctrl rRowEnd = b.val)
    (hPiv : sB.ctrl rCursor = pivot.val) (hE : sB.ctrl rE = e)
    (hM : sB.ctrl rM = w - e) (hN : sB.ctrl rN = n) (hOne : sB.ctrl rOne = 1)
    (hinput : sB.input = packedInput Q) (hbd : CtrlBounded sB)
    (hab : a = b) :
    ∃ (steps : ℕ) (y : RamState n w), steps ≤ 54 ∧
      runStepsAt ramInstrAt2 steps sB = y ∧ y.pc = 363 ∧
      y.st = RamStatus.running ∧
      y.data dCell = enc w (((if a = pivot then
          activeFormAt Q e he.le s(pivot, pivot)
          else halfSafe (activeFormAt Q e he.le s(pivot, a))) *
        (if a = pivot then activeFormAt Q e he.le s(pivot, pivot)
          else halfSafe (activeFormAt Q e he.le s(pivot, a)))) -
        activeFormAt Q e he.le s(pivot, pivot) *
          activeFormAt Q e he.le s(a, b)) ∧
      y.ctrl rW = w ∧ y.ctrl rI = a.val ∧ y.ctrl rCursor = pivot.val ∧
      y.ctrl rM = w - e ∧
      y.ctrl rN = n ∧ y.ctrl rE = e ∧
      loadAddrsAt ramInstrAt2 steps sB =
        [triAddr n pivot.val a.val, triAddr n pivot.val pivot.val] ∧
      (∀ d : Fin 8, d ≠ dCell → d ≠ dAcc → d ≠ dX → d ≠ dTmp → d ≠ dOut →
        y.data d = sB.data d) ∧
      (∀ c : Fin 16, c ≠ rW → c ≠ rI → c ≠ rRowEnd → c ≠ rLo → c ≠ rHi → c ≠ rDiff →
        c ≠ rTmp → c ≠ rTmp2 → c ≠ rMid → c ≠ rAddr → c ≠ rCond → c ≠ rE →
        y.ctrl c = sB.ctrl c) ∧
      storeAddrsAt ramInstrAt2 steps sB = [] ∧ y.output = sB.output ∧
      y.input = sB.input ∧ CtrlBounded y ∧
      (∀ q, q < steps →
        (runStepsAt ramInstrAt2 q sB).st = RamStatus.running) ∧
      (∀ q, q < steps → (runStepsAt ramInstrAt2 q sB).pc ≠ 71) := by
  simpa only [hab,↓reduceIte] using
    squareBranch hn hw he Q pivot a b sB hrun hpc hTmp hOut hW hR hPiv hE hM hN hOne hinput hbd

private theorem saveIndex {n w : ℕ} (x : RamState n w)
    (pc : x.pc = 191) (st : x.st = .running) :
    ∃ y, SquarePath x y 1 [] ∧ y.pc = 192 ∧ y.st = .running ∧
      y.ctrl rW = x.ctrl rI ∧ y.data = x.data ∧ ∀ c, c ≠ rW → y.ctrl c = x.ctrl c := by
  have f : ramInstrAt2 191 = .movC rW rI := rfl
  refine ⟨_,localPath ?_,?_⟩ <;>
    simp +decide only [runStepsAt,loadAddrsAt,storeAddrsAt,ReadPrefix,stepAt,ramNextPc,
      pc,st,f,Function.update_apply,Nat.reduceAdd,↓reduceIte,List.nil_append,true_and,and_true]
  intro c h
  simp [h]

private theorem saveTarget {n w : ℕ} (x : RamState n w)
    (pc : x.pc = 209) (st : x.st = .running) :
    ∃ y, SquarePath x y 2 [] ∧ y.pc = 211 ∧ y.st = .running ∧
      y.ctrl rI = x.ctrl rCursor ∧ y.data dOut = x.data dCell ∧
      (∀ d, d ≠ dOut → y.data d = x.data d) ∧ ∀ c, c ≠ rI → y.ctrl c = x.ctrl c := by
  have f : ramInstrAt2 209 = .movD dOut dCell := rfl
  have g : ramInstrAt2 210 = .movC rI rCursor := rfl
  refine ⟨_,localPath ?_,?_⟩ <;>
    simp +decide only [runStepsAt,loadAddrsAt,storeAddrsAt,ReadPrefix,stepAt,ramNextPc,
      pc,st,f,g,Function.update_apply,Nat.reduceAdd,↓reduceIte,List.nil_append,true_and,and_true]
  exact ⟨fun d h => by simp [h],fun c h => by simp [h]⟩

/-- Square-target coefficient (labels 191–362): four charged active reads
(target, centerB, centerA, pivot diagonal), guarded center halving, and the
squared-minus-product arithmetic at logical width `w - e`, agreeing with
`squareTargetCoefficientExecute`. The `a = b` test is taken after the second
read (while `b` is still in `rRowEnd`), branching to duplicated
centerA/pivot reads and arithmetics per case; `rW` (holding `a`) is restored
to `w = e + m` at the exit. -/
theorem ramSquareTarget_correct {n w e : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (he : e < w) (Q : FormalQuadraticForm n w) (pivot a b : Fin n)
    (s : RamState n w)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 191)
    (haI : s.ctrl rI = a.val) (hbR : s.ctrl rRowEnd = b.val)
    (hpiv : s.ctrl rCursor = pivot.val) (hN : s.ctrl rN = n)
    (hOne : s.ctrl rOne = 1) (hE : s.ctrl rE = e) (hM : s.ctrl rM = w - e)
    (hW : s.ctrl rW = w) (hinput : s.input = packedInput Q)
    (hbd : CtrlBounded s) :
    ∃ (steps : ℕ) (y : RamState n w), steps ≤ 112 ∧
      runStepsAt ramInstrAt2 steps s = y ∧ y.pc = 363 ∧
      y.st = RamStatus.running ∧
      y.data dCell =
        enc w (squareTargetCoefficientExecute Q he.le he pivot a b).value ∧
      y.ctrl rW = w ∧ y.ctrl rI = a.val ∧ y.ctrl rCursor = pivot.val ∧
      y.ctrl rM = w - e ∧
      y.ctrl rN = n ∧ y.ctrl rE = e ∧
      loadAddrsAt ramInstrAt2 steps s =
        [triAddr n a.val b.val, triAddr n pivot.val b.val,
         triAddr n pivot.val a.val, triAddr n pivot.val pivot.val] ∧
      (∀ d : Fin 8, d ≠ dCell → d ≠ dAcc → d ≠ dX → d ≠ dTmp → d ≠ dOut →
        y.data d = s.data d) ∧
      (∀ c : Fin 16, c ≠ rW → c ≠ rI → c ≠ rRowEnd → c ≠ rLo → c ≠ rHi → c ≠ rDiff →
        c ≠ rTmp → c ≠ rTmp2 → c ≠ rMid → c ≠ rAddr → c ≠ rCond → c ≠ rE →
        y.ctrl c = s.ctrl c) ∧
      storeAddrsAt ramInstrAt2 steps s = [] ∧ y.output = s.output ∧
      y.input = s.input ∧ CtrlBounded y ∧
      (∀ q, q < steps →
        (runStepsAt ramInstrAt2 q s).st = RamStatus.running) ∧
      (∀ q, q < steps → (runStepsAt ramInstrAt2 q s).pc ≠ 71) := by
  obtain ⟨x,u,px,sx,wx,dx,cx⟩ := saveIndex s hpc hrun
  have ix : x.input = s.input := u.run ▸ runStepsAt_input ramInstrAt2 1 s
  have bx : CtrlBounded x := u.run ▸ runStepsAt_ctrlBounded hbd
  obtain ⟨y,ry,py,sy,vy,_,ly,dy,cy,ty,oy,iy,_,_,ny⟩ :=
    ramActiveAccessCopy1 hn hw he Q (i := a) (j := b) x sx px
      ((cx _ (by decide)).trans haI) ((cx _ (by decide)).trans hbR)
      ((cx _ (by decide)).trans hN) ((cx _ (by decide)).trans hOne)
      ((cx _ (by decide)).trans hE) (ix.trans hinput) bx
  have v : SquarePath x y 14 [triAddr n a.val b.val] := ⟨ry,ly,ty,oy,ny⟩
  obtain ⟨z,t,pz,sz,jz,vz,dz,cz⟩ := saveTarget y py sy
  have first := (u.join v).join t
  have iz : z.input = s.input := first.run ▸ runStepsAt_input ramInstrAt2 17 s
  have bz : CtrlBounded z := first.run ▸ runStepsAt_ctrlBounded hbd
  have fy (c : Fin 16) (h : c = rCursor ∨ c = rRowEnd ∨ c = rN ∨ c = rOne ∨
      c = rE ∨ c = rM) : y.ctrl c = s.ctrl c := by
    refine (cy c ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).trans (cx c ?_)
    all_goals rcases h with h|h|h|h|h|h <;> rw [h] <;> decide
  obtain ⟨r,rr,pr,sr,vr,_,lr,dr,cr,tr,orr,ir,_,_,nr⟩ :=
    ramActiveAccessCopy2 hn hw he Q (i := pivot) (j := b) z sz pz
      (jz.trans ((fy _ (by simp)).trans hpiv))
      ((cz _ (by decide)).trans ((fy _ (by simp)).trans hbR))
      ((cz _ (by decide)).trans ((fy _ (by simp)).trans hN))
      ((cz _ (by decide)).trans ((fy _ (by simp)).trans hOne))
      ((cz _ (by decide)).trans ((fy _ (by simp)).trans hE)) (iz.trans hinput) bz
  have l : SquarePath z r 14 [triAddr n pivot.val b.val] := ⟨rr,lr,tr,orr,nr⟩
  have fr (c : Fin 16) (h : c = rCursor ∨ c = rRowEnd ∨ c = rN ∨ c = rOne ∨
      c = rE ∨ c = rM) : r.ctrl c = s.ctrl c := by
    refine (cr c ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).trans ((cz c ?_).trans (fy c h))
    all_goals rcases h with h|h|h|h|h|h <;> rw [h] <;> decide
  have site : CenterSite 228 rRowEnd dTmp := by constructor <;> rfl
  obtain ⟨k,j,hk,g,pj,sj,vj,dj,cj⟩ := centerHalf site (by decide) he r pr sr
    ((fr _ (by simp)).trans hOne) ((fr _ (by simp)).trans hM) _ vr
  have prePath := ((first.join l).join g)
  have ij : j.input = s.input := prePath.run ▸ runStepsAt_input ramInstrAt2 (31+k) s
  have bj : CtrlBounded j := prePath.run ▸ runStepsAt_ctrlBounded hbd
  have fj (c : Fin 16) (h : c = rCursor ∨ c = rRowEnd ∨ c = rN ∨ c = rOne ∨
      c = rE ∨ c = rM) : j.ctrl c = s.ctrl c := by
    refine (cj c ?_ ?_).trans (fr c h)
    all_goals rcases h with h|h|h|h|h|h <;> rw [h] <;> decide
  have wj : j.ctrl rW = a.val := by
    refine (cj _ (by decide) (by decide)).trans ((cr _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).trans
      ((cz _ (by decide)).trans ((cy _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).trans (wx.trans haI))))
    all_goals decide
  simp only [fr rRowEnd (by simp),fr rCursor (by simp),hbR,hpiv,Fin.val_inj] at vj
  have vb : j.data dTmp = enc w (if b = pivot then activeFormAt Q e he.le s(pivot,pivot)
      else halfSafe (activeFormAt Q e he.le s(pivot,b))) := by
    by_cases h : b = pivot <;> simpa only [h,↓reduceIte] using vj
  obtain ⟨m,f,hm,rf,pf,sf,vf,wf,af,jf,mf,nf,ef,lf,df,cf,tf,of',_,bf,_,nf'⟩ :=
    squareBranch hn hw he Q pivot a b j sj pj vb
      ((dj _ (by decide)).trans ((dr _ (by decide)).trans (vz.trans vy))) wj
      ((fj _ (by simp)).trans hbR) ((fj _ (by simp)).trans hpiv) ((fj _ (by simp)).trans hE)
      ((fj _ (by simp)).trans hM) ((fj _ (by simp)).trans hN) ((fj _ (by simp)).trans hOne)
      (ij.trans hinput) bj
  have suffix : SquarePath j f m [triAddr n pivot.val a.val, triAddr n pivot.val pivot.val] :=
    ⟨rf,lf,tf,of',nf'⟩
  have path := prePath.join suffix
  have restored : f.ctrl rW = s.ctrl rW := wf.trans hW.symm
  refine ⟨_,f,?_,path.run,pf,sf,?_,restored.trans hW,af,jf,mf,nf,ef,path.loads,?_,?_,path.stores,path.out,
    path.run ▸ runStepsAt_input ramInstrAt2 (31+k+m) s,bf,
    runningBeforeReadExit (by rw [path.run]; exact sf),path.safe⟩
  · split at hm <;> omega
  · simp only [squareTargetCoefficientExecute,decide_eq_true_eq,
      (activeCoefficientExecute_contract Q he.le he s(pivot,pivot)).1,
      (activeCoefficientExecute_contract Q he.le he s(pivot,a)).1,
      (activeCoefficientExecute_contract Q he.le he s(pivot,b)).1,
      (activeCoefficientExecute_contract Q he.le he s(a,b)).1]
    rw [← _root_.mul_assoc (2 : Rw (w-e))] at vf
    exact vf
  · intro d C A X T O
    exact (df d C A X T O).trans ((dj d T).trans ((dr d C).trans ((dz d O).trans
      ((dy d C).trans (congrFun dx d)))))
  · intro c W I R L H D T U M A C E
    exact (cf c W I R L H D T U M A C E).trans ((cj c C U).trans
      ((cr c L H D T U M A C).trans ((cz c I).trans
        ((cy c L H D T U M A C).trans (cx c W)))))

/-- Newton return dispatch (labels 131, 364–370): from the Newton exit
(label 131, running) with return tag `rDiff < 3`, jump to the dispatch
block and branch to the caller's continuation label. At most 8 steps. -/
theorem ramNewtonDispatch_correct {n w : ℕ} (s : RamState n w)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = pcNewtonExit)
    (ht : s.ctrl rDiff < 3) (hbd : CtrlBounded s) :
    ∃ (steps : ℕ) (y : RamState n w), steps ≤ 8 ∧
      runStepsAt ramInstrAt2 steps s = y ∧ y.st = RamStatus.running ∧
      y.pc = (if s.ctrl rDiff = 0 then pcRet0
        else if s.ctrl rDiff = 1 then pcRet1 else pcRet2) ∧
      (∀ d, y.data d = s.data d) ∧
      (∀ c, c ≠ rCond → c ≠ rTmp2 → y.ctrl c = s.ctrl c) ∧
      CtrlBounded y ∧ loadAddrsAt ramInstrAt2 steps s = [] ∧
      storeAddrsAt ramInstrAt2 steps s = [] ∧ y.output = s.output ∧
      (∀ q, q < steps →
        (runStepsAt ramInstrAt2 q s).st = RamStatus.running) ∧
      (∀ q, q < steps → (runStepsAt ramInstrAt2 q s).pc ≠ 71) := by
  have h0lt : 0 < ctrlBound n w := ctrlBound_pos n w
  have h1lt : 1 < ctrlBound n w := one_lt_ctrlBound n w
  set x0 : RamState n w := { s with pc := pcNewtonDispatch } with hx0
  have hrunX0 : x0.st = RamStatus.running := hrun
  have ex0 : stepAt ramInstrAt2 s = x0 := by
    rw [hx0, stepAt_jump hrun (by rw [hpc]; rfl)]
  have hbx0 : CtrlBounded x0 := by
    rw [← ex0]
    exact stepAt_ctrlBounded hbd hrun
  have hx0pc : x0.pc = 364 := rfl
  have hfinX0 : runStepsAt ramInstrAt2 1 s = x0 := ex0
  interval_cases hr : s.ctrl rDiff
  · -- Tag 0: const 0, cmp, taken jump to RET0. Total 4 steps.
    set y1 : RamState n w := { x0 with pc := 365, ctrl := Function.update x0.ctrl rTmp2 0 } with hy1
    have hrunY1 : y1.st = RamStatus.running := hrun
    have ey1 : stepAt ramInstrAt2 x0 = y1 := by
      rw [hy1, stepAt_constC hrunX0 (by rw [hx0]; rfl) h0lt, hx0pc]
    have hvY1Tmp2 : y1.ctrl rTmp2 = 0 := by
      rw [hy1]
      simp only [Function.update_self]
    set y2 : RamState n w := { y1 with pc := 366, ctrl := Function.update y1.ctrl rCond (if y1.ctrl rDiff = y1.ctrl rTmp2 then 1 else 0) } with hy2
    have hrunY2 : y2.st = RamStatus.running := hrun
    have ey2 : stepAt ramInstrAt2 y1 = y2 := by
      rw [hy2, stepAt_cmpEQC hrunY1 (by rw [hy1]; rfl)]
    have hcY2 : y2.ctrl rCond = 1 := by
      rw [hy2]
      simp only [Function.update_self]
      have h1Diff : y1.ctrl rDiff = 0 := by
        simp only [hy1, Function.update_of_ne (show rDiff ≠ rTmp2 by decide)]
        exact hr
      rw [ite_eq_left (show y1.ctrl rDiff = y1.ctrl rTmp2 by
        rw [h1Diff, hvY1Tmp2])]
    set y3 : RamState n w := { y2 with pc := pcRet0 } with hy3
    have ey3 : stepAt ramInstrAt2 y2 = y3 := by
      rw [hy3, stepAt_jumpIfC hrunY2 (by rw [hy2]; rfl),
        ite_eq_left (show y2.ctrl rCond ≠ 0 by rw [hcY2]; decide), show pcRet0 = 372 from rfl]
    have hbY1 : CtrlBounded y1 := by
      rw [← ey1]
      exact stepAt_ctrlBounded hbx0 hrunX0
    have hbY2 : CtrlBounded y2 := by
      rw [← ey2]
      exact stepAt_ctrlBounded hbY1 hrunY1
    have hbY3 : CtrlBounded y3 := by
      rw [← ey3]
      exact stepAt_ctrlBounded hbY2 hrunY2
    have hfin : runStepsAt ramInstrAt2 4 s = y3 := by
      rw [runStepsAt_succ, ex0, runStepsAt_succ, ey1, runStepsAt_succ, ey2,
        runStepsAt_succ, ey3, runStepsAt_zero]
    have r1 : runStepsAt ramInstrAt2 1 s = x0 := ex0
    have r2 : runStepsAt ramInstrAt2 2 s = y1 := by
      rw [runStepsAt_succ, ex0]
      exact ey1
    have r3 : runStepsAt ramInstrAt2 3 s = y2 := by
      rw [runStepsAt_succ, ex0, runStepsAt_succ, ey1]
      exact ey2
    have hloads : loadAddrsAt ramInstrAt2 4 s = [] := by
      apply loadAddrsAt_eq_nil
      intro t ht d ca
      interval_cases t
      · show ramInstrAt2 s.pc ≠ .loadD d ca
        rw [hpc]
        intro hh; cases hh
      · rw [r1]
        intro hh; cases hh
      · rw [r2]
        intro hh; cases hh
      · rw [r3]
        intro hh; cases hh
    have hstores : storeAddrsAt ramInstrAt2 4 s = [] := by
      apply storeAddrsAt_eq_nil
      intro t ht ca ds
      interval_cases t
      · show ramInstrAt2 s.pc ≠ .storeD ca ds
        rw [hpc]
        intro hh; cases hh
      · rw [r1]
        intro hh; cases hh
      · rw [r2]
        intro hh; cases hh
      · rw [r3]
        intro hh; cases hh
    have hmin : ∀ q, q < 4 →
        (runStepsAt ramInstrAt2 q s).st = RamStatus.running := by
      intro q hq
      interval_cases q
      · exact hrun
      · rw [r1]
        exact hrun
      · rw [r2]
        exact hrun
      · rw [r3]
        exact hrun
    have hpc71 : ∀ q, q < 4 → (runStepsAt ramInstrAt2 q s).pc ≠ 71 := by
      intro q hq
      interval_cases q
      · show s.pc ≠ 71
        rw [hpc]; decide
      · rw [r1]; simp only [hx0]; decide
      · rw [r2]; simp only [hy1]; decide
      · rw [r3]; simp only [hy2]; decide
    refine ⟨4, y3, by norm_num, hfin, hrun, ?_, fun d => rfl, ?_, hbY3, hloads,
      hstores, ?_, hmin, hpc71⟩
    · rw [ite_eq_left rfl]
    · intro c hc1 hc2
      simp only [hy3, hy2, hy1, hx0, Function.update_of_ne hc1,
        Function.update_of_ne hc2]
    · rw [← hfin]
      exact runStepsAt_output_of_storeAddrsAt_eq_nil 4 s hstores
  · -- Tag 1: total 7 steps to RET1.
    set y1 : RamState n w := { x0 with pc := 365, ctrl := Function.update x0.ctrl rTmp2 0 } with hy1
    have hrunY1 : y1.st = RamStatus.running := hrun
    have ey1 : stepAt ramInstrAt2 x0 = y1 := by
      rw [hy1, stepAt_constC hrunX0 (by rw [hx0]; rfl) h0lt, hx0pc]
    have hvY1Tmp2 : y1.ctrl rTmp2 = 0 := by
      rw [hy1]
      simp only [Function.update_self]
    have hY1Diff : y1.ctrl rDiff = 1 := by
      simp only [hy1, Function.update_of_ne (show rDiff ≠ rTmp2 by decide)]
      exact hr
    set y2 : RamState n w := { y1 with pc := 366, ctrl := Function.update y1.ctrl rCond (if y1.ctrl rDiff = y1.ctrl rTmp2 then 1 else 0) } with hy2
    have hrunY2 : y2.st = RamStatus.running := hrun
    have ey2 : stepAt ramInstrAt2 y1 = y2 := by
      rw [hy2, stepAt_cmpEQC hrunY1 (by rw [hy1]; rfl)]
    have hcY2 : y2.ctrl rCond = 0 := by
      rw [hy2]
      simp only [Function.update_self]
      rw [ite_eq_right (show ¬ y1.ctrl rDiff = y1.ctrl rTmp2 by
        rw [hY1Diff, hvY1Tmp2]; decide)]
    set y3 : RamState n w := { y2 with pc := 367 } with hy3
    have hrunY3 : y3.st = RamStatus.running := hrun
    have ey3 : stepAt ramInstrAt2 y2 = y3 := by
      rw [hy3, stepAt_jumpIfC hrunY2 (by rw [hy2]; rfl),
        ite_eq_right (show ¬ y2.ctrl rCond ≠ 0 by rw [hcY2]; decide)]
    set y4 : RamState n w := { y3 with pc := 368, ctrl := Function.update y3.ctrl rTmp2 1 } with hy4
    have hrunY4 : y4.st = RamStatus.running := hrun
    have ey4 : stepAt ramInstrAt2 y3 = y4 := by
      rw [hy4, stepAt_constC hrunY3 (by rw [hy3]; rfl) h1lt]
    have hvY4Tmp2 : y4.ctrl rTmp2 = 1 := by
      rw [hy4]
      simp only [Function.update_self]
    have hY4Diff : y4.ctrl rDiff = 1 := by
      simp only [hy4, hy3, hy2, hy1, hx0,
        Function.update_of_ne (show rDiff ≠ rTmp2 by decide),
        Function.update_of_ne (show rDiff ≠ rCond by decide)]
      exact hr
    set y5 : RamState n w := { y4 with pc := 369, ctrl := Function.update y4.ctrl rCond (if y4.ctrl rDiff = y4.ctrl rTmp2 then 1 else 0) } with hy5
    have hrunY5 : y5.st = RamStatus.running := hrun
    have ey5 : stepAt ramInstrAt2 y4 = y5 := by
      rw [hy5, stepAt_cmpEQC hrunY4 (by rw [hy4]; rfl)]
    have hcY5 : y5.ctrl rCond = 1 := by
      rw [hy5]
      simp only [Function.update_self]
      rw [ite_eq_left (show y4.ctrl rDiff = y4.ctrl rTmp2 by
        rw [hY4Diff, hvY4Tmp2])]
    set y6 : RamState n w := { y5 with pc := pcRet1 } with hy6
    have ey6 : stepAt ramInstrAt2 y5 = y6 := by
      rw [hy6, stepAt_jumpIfC hrunY5 (by rw [hy5]; rfl),
        ite_eq_left (show y5.ctrl rCond ≠ 0 by rw [hcY5]; decide), show pcRet1 = 373 from rfl]
    have hbY1 : CtrlBounded y1 := by
      rw [← ey1]
      exact stepAt_ctrlBounded hbx0 hrunX0
    have hbY2 : CtrlBounded y2 := by
      rw [← ey2]
      exact stepAt_ctrlBounded hbY1 hrunY1
    have hbY3 : CtrlBounded y3 := by
      rw [← ey3]
      exact stepAt_ctrlBounded hbY2 hrunY2
    have hbY4 : CtrlBounded y4 := by
      rw [← ey4]
      exact stepAt_ctrlBounded hbY3 hrunY3
    have hbY5 : CtrlBounded y5 := by
      rw [← ey5]
      exact stepAt_ctrlBounded hbY4 hrunY4
    have hbY6 : CtrlBounded y6 := by
      rw [← ey6]
      exact stepAt_ctrlBounded hbY5 hrunY5
    have hfin : runStepsAt ramInstrAt2 7 s = y6 := by
      rw [runStepsAt_succ, ex0, runStepsAt_succ, ey1, runStepsAt_succ, ey2,
        runStepsAt_succ, ey3, runStepsAt_succ, ey4, runStepsAt_succ, ey5,
        runStepsAt_succ, ey6, runStepsAt_zero]
    have r1 : runStepsAt ramInstrAt2 1 s = x0 := ex0
    have r2 : runStepsAt ramInstrAt2 2 s = y1 := by
      rw [runStepsAt_succ, ex0]
      exact ey1
    have r3 : runStepsAt ramInstrAt2 3 s = y2 := by
      rw [runStepsAt_succ, ex0, runStepsAt_succ, ey1]
      exact ey2
    have r4 : runStepsAt ramInstrAt2 4 s = y3 := by
      rw [runStepsAt_succ, ex0, runStepsAt_succ, ey1, runStepsAt_succ, ey2]
      exact ey3
    have r5 : runStepsAt ramInstrAt2 5 s = y4 := by
      rw [runStepsAt_succ, ex0, runStepsAt_succ, ey1, runStepsAt_succ, ey2,
        runStepsAt_succ, ey3]
      exact ey4
    have r6 : runStepsAt ramInstrAt2 6 s = y5 := by
      rw [runStepsAt_succ, ex0, runStepsAt_succ, ey1, runStepsAt_succ, ey2,
        runStepsAt_succ, ey3, runStepsAt_succ, ey4]
      exact ey5
    have hloads : loadAddrsAt ramInstrAt2 7 s = [] := by
      apply loadAddrsAt_eq_nil
      intro t ht d ca
      interval_cases t
      · show ramInstrAt2 s.pc ≠ .loadD d ca
        rw [hpc]
        intro hh; cases hh
      · rw [r1]
        intro hh; cases hh
      · rw [r2]
        intro hh; cases hh
      · rw [r3]
        intro hh; cases hh
      · rw [r4]
        intro hh; cases hh
      · rw [r5]
        intro hh; cases hh
      · rw [r6]
        intro hh; cases hh
    have hstores : storeAddrsAt ramInstrAt2 7 s = [] := by
      apply storeAddrsAt_eq_nil
      intro t ht ca ds
      interval_cases t
      · show ramInstrAt2 s.pc ≠ .storeD ca ds
        rw [hpc]
        intro hh; cases hh
      · rw [r1]
        intro hh; cases hh
      · rw [r2]
        intro hh; cases hh
      · rw [r3]
        intro hh; cases hh
      · rw [r4]
        intro hh; cases hh
      · rw [r5]
        intro hh; cases hh
      · rw [r6]
        intro hh; cases hh
    have hmin : ∀ q, q < 7 →
        (runStepsAt ramInstrAt2 q s).st = RamStatus.running := by
      intro q hq
      interval_cases q
      · exact hrun
      · rw [r1]
        exact hrun
      · rw [r2]
        exact hrun
      · rw [r3]
        exact hrun
      · rw [r4]
        exact hrun
      · rw [r5]
        exact hrun
      · rw [r6]
        exact hrun
    have hpc71 : ∀ q, q < 7 → (runStepsAt ramInstrAt2 q s).pc ≠ 71 := by
      intro q hq
      interval_cases q
      · show s.pc ≠ 71
        rw [hpc]; decide
      · rw [r1]; simp only [hx0]; decide
      · rw [r2]; simp only [hy1]; decide
      · rw [r3]; simp only [hy2]; decide
      · rw [r4]; simp only [hy3]; decide
      · rw [r5]; simp only [hy4]; decide
      · rw [r6]; simp only [hy5]; decide
    refine ⟨7, y6, by norm_num, hfin, hrun, ?_, fun d => rfl, ?_, hbY6, hloads,
      hstores, ?_, hmin, hpc71⟩
    · rw [ite_eq_right (by decide : ¬ (1 : ℕ) = 0), ite_eq_left rfl]
    · intro c hc1 hc2
      simp only [hy6, hy5, hy4, hy3, hy2, hy1, hx0, Function.update_of_ne hc1,
        Function.update_of_ne hc2]
    · rw [← hfin]
      exact runStepsAt_output_of_storeAddrsAt_eq_nil 7 s hstores
  · -- Tag 2: total 8 steps to RET2.
    set y1 : RamState n w := { x0 with pc := 365, ctrl := Function.update x0.ctrl rTmp2 0 } with hy1
    have hrunY1 : y1.st = RamStatus.running := hrun
    have ey1 : stepAt ramInstrAt2 x0 = y1 := by
      rw [hy1, stepAt_constC hrunX0 (by rw [hx0]; rfl) h0lt, hx0pc]
    have hvY1Tmp2 : y1.ctrl rTmp2 = 0 := by
      rw [hy1]
      simp only [Function.update_self]
    have hY1Diff : y1.ctrl rDiff = 2 := by
      simp only [hy1, Function.update_of_ne (show rDiff ≠ rTmp2 by decide)]
      exact hr
    set y2 : RamState n w := { y1 with pc := 366, ctrl := Function.update y1.ctrl rCond (if y1.ctrl rDiff = y1.ctrl rTmp2 then 1 else 0) } with hy2
    have hrunY2 : y2.st = RamStatus.running := hrun
    have ey2 : stepAt ramInstrAt2 y1 = y2 := by
      rw [hy2, stepAt_cmpEQC hrunY1 (by rw [hy1]; rfl)]
    have hcY2 : y2.ctrl rCond = 0 := by
      rw [hy2]
      simp only [Function.update_self]
      rw [ite_eq_right (show ¬ y1.ctrl rDiff = y1.ctrl rTmp2 by
        rw [hY1Diff, hvY1Tmp2]; decide)]
    set y3 : RamState n w := { y2 with pc := 367 } with hy3
    have hrunY3 : y3.st = RamStatus.running := hrun
    have ey3 : stepAt ramInstrAt2 y2 = y3 := by
      rw [hy3, stepAt_jumpIfC hrunY2 (by rw [hy2]; rfl),
        ite_eq_right (show ¬ y2.ctrl rCond ≠ 0 by rw [hcY2]; decide)]
    set y4 : RamState n w := { y3 with pc := 368, ctrl := Function.update y3.ctrl rTmp2 1 } with hy4
    have hrunY4 : y4.st = RamStatus.running := hrun
    have ey4 : stepAt ramInstrAt2 y3 = y4 := by
      rw [hy4, stepAt_constC hrunY3 (by rw [hy3]; rfl) h1lt]
    have hvY4Tmp2 : y4.ctrl rTmp2 = 1 := by
      rw [hy4]
      simp only [Function.update_self]
    have hY4Diff : y4.ctrl rDiff = 2 := by
      simp only [hy4, hy3, hy2, hy1, hx0,
        Function.update_of_ne (show rDiff ≠ rTmp2 by decide),
        Function.update_of_ne (show rDiff ≠ rCond by decide)]
      exact hr
    set y5 : RamState n w := { y4 with pc := 369, ctrl := Function.update y4.ctrl rCond (if y4.ctrl rDiff = y4.ctrl rTmp2 then 1 else 0) } with hy5
    have hrunY5 : y5.st = RamStatus.running := hrun
    have ey5 : stepAt ramInstrAt2 y4 = y5 := by
      rw [hy5, stepAt_cmpEQC hrunY4 (by rw [hy4]; rfl)]
    have hcY5 : y5.ctrl rCond = 0 := by
      rw [hy5]
      simp only [Function.update_self]
      rw [ite_eq_right (show ¬ y4.ctrl rDiff = y4.ctrl rTmp2 by
        rw [hY4Diff, hvY4Tmp2]; decide)]
    set y6 : RamState n w := { y5 with pc := 370 } with hy6
    have hrunY6 : y6.st = RamStatus.running := hrun
    have ey6 : stepAt ramInstrAt2 y5 = y6 := by
      rw [hy6, stepAt_jumpIfC hrunY5 (by rw [hy5]; rfl),
        ite_eq_right (show ¬ y5.ctrl rCond ≠ 0 by rw [hcY5]; decide)]
    set y7 : RamState n w := { y6 with pc := pcRet2 } with hy7
    have ey7 : stepAt ramInstrAt2 y6 = y7 := by
      rw [hy7, stepAt_jump hrunY6 (by rw [hy6]; rfl), show pcRet2 = 374 from rfl]
    have hbY1 : CtrlBounded y1 := by
      rw [← ey1]
      exact stepAt_ctrlBounded hbx0 hrunX0
    have hbY2 : CtrlBounded y2 := by
      rw [← ey2]
      exact stepAt_ctrlBounded hbY1 hrunY1
    have hbY3 : CtrlBounded y3 := by
      rw [← ey3]
      exact stepAt_ctrlBounded hbY2 hrunY2
    have hbY4 : CtrlBounded y4 := by
      rw [← ey4]
      exact stepAt_ctrlBounded hbY3 hrunY3
    have hbY5 : CtrlBounded y5 := by
      rw [← ey5]
      exact stepAt_ctrlBounded hbY4 hrunY4
    have hbY6 : CtrlBounded y6 := by
      rw [← ey6]
      exact stepAt_ctrlBounded hbY5 hrunY5
    have hbY7 : CtrlBounded y7 := by
      rw [← ey7]
      exact stepAt_ctrlBounded hbY6 hrunY6
    have hfin : runStepsAt ramInstrAt2 8 s = y7 := by
      rw [runStepsAt_succ, ex0, runStepsAt_succ, ey1, runStepsAt_succ, ey2,
        runStepsAt_succ, ey3, runStepsAt_succ, ey4, runStepsAt_succ, ey5,
        runStepsAt_succ, ey6, runStepsAt_succ, ey7, runStepsAt_zero]
    have r1 : runStepsAt ramInstrAt2 1 s = x0 := ex0
    have r2 : runStepsAt ramInstrAt2 2 s = y1 := by
      rw [runStepsAt_succ, ex0]
      exact ey1
    have r3 : runStepsAt ramInstrAt2 3 s = y2 := by
      rw [runStepsAt_succ, ex0, runStepsAt_succ, ey1]
      exact ey2
    have r4 : runStepsAt ramInstrAt2 4 s = y3 := by
      rw [runStepsAt_succ, ex0, runStepsAt_succ, ey1, runStepsAt_succ, ey2]
      exact ey3
    have r5 : runStepsAt ramInstrAt2 5 s = y4 := by
      rw [runStepsAt_succ, ex0, runStepsAt_succ, ey1, runStepsAt_succ, ey2,
        runStepsAt_succ, ey3]
      exact ey4
    have r6 : runStepsAt ramInstrAt2 6 s = y5 := by
      rw [runStepsAt_succ, ex0, runStepsAt_succ, ey1, runStepsAt_succ, ey2,
        runStepsAt_succ, ey3, runStepsAt_succ, ey4]
      exact ey5
    have r7 : runStepsAt ramInstrAt2 7 s = y6 := by
      rw [runStepsAt_succ, ex0, runStepsAt_succ, ey1, runStepsAt_succ, ey2,
        runStepsAt_succ, ey3, runStepsAt_succ, ey4, runStepsAt_succ, ey5]
      exact ey6
    have hloads : loadAddrsAt ramInstrAt2 8 s = [] := by
      apply loadAddrsAt_eq_nil
      intro t ht d ca
      interval_cases t
      · show ramInstrAt2 s.pc ≠ .loadD d ca
        rw [hpc]
        intro hh; cases hh
      · rw [r1]
        intro hh; cases hh
      · rw [r2]
        intro hh; cases hh
      · rw [r3]
        intro hh; cases hh
      · rw [r4]
        intro hh; cases hh
      · rw [r5]
        intro hh; cases hh
      · rw [r6]
        intro hh; cases hh
      · rw [r7]
        intro hh; cases hh
    have hstores : storeAddrsAt ramInstrAt2 8 s = [] := by
      apply storeAddrsAt_eq_nil
      intro t ht ca ds
      interval_cases t
      · show ramInstrAt2 s.pc ≠ .storeD ca ds
        rw [hpc]
        intro hh; cases hh
      · rw [r1]
        intro hh; cases hh
      · rw [r2]
        intro hh; cases hh
      · rw [r3]
        intro hh; cases hh
      · rw [r4]
        intro hh; cases hh
      · rw [r5]
        intro hh; cases hh
      · rw [r6]
        intro hh; cases hh
      · rw [r7]
        intro hh; cases hh
    have hmin : ∀ q, q < 8 →
        (runStepsAt ramInstrAt2 q s).st = RamStatus.running := by
      intro q hq
      interval_cases q
      · exact hrun
      · rw [r1]
        exact hrun
      · rw [r2]
        exact hrun
      · rw [r3]
        exact hrun
      · rw [r4]
        exact hrun
      · rw [r5]
        exact hrun
      · rw [r6]
        exact hrun
      · rw [r7]
        exact hrun
    have hpc71 : ∀ q, q < 8 → (runStepsAt ramInstrAt2 q s).pc ≠ 71 := by
      intro q hq
      interval_cases q
      · show s.pc ≠ 71
        rw [hpc]; decide
      · rw [r1]; simp only [hx0]; decide
      · rw [r2]; simp only [hy1]; decide
      · rw [r3]; simp only [hy2]; decide
      · rw [r4]; simp only [hy3]; decide
      · rw [r5]; simp only [hy4]; decide
      · rw [r6]; simp only [hy5]; decide
      · rw [r7]; simp only [hy6]; decide
    refine ⟨8, y7, by norm_num, hfin, hrun, ?_, fun d => rfl, ?_, hbY7, hloads,
      hstores, ?_, hmin, hpc71⟩
    · rw [ite_eq_right (by decide : ¬ (2 : ℕ) = 0), ite_eq_right (by decide : ¬ (2 : ℕ) = 1)]
    · intro c hc1 hc2
      simp only [hy7, hy6, hy5, hy4, hy3, hy2, hy1, hx0,
        Function.update_of_ne hc1, Function.update_of_ne hc2]
    · rw [← hfin]
      exact runStepsAt_output_of_storeAddrsAt_eq_nil 8 s hstores

/-- Parameter selection handoff: from the content `ActiveEntry` state, restart at the
parameter-selection entry label in the running status, preserving all
registers, data, input and output (charge one entry step in the final
composition; the returned `ActiveEntry` refers to the original state). -/
theorem ramActive_handoff_to_D {n w : ℕ} (Q : FormalQuadraticForm n w)
    (y : RamState n w) (h : Dyadic.RamSolverContent.ActiveEntry Q y) :
    ∃ y' : RamState n w, y'.pc = pcDEntry ∧
      y'.st = RamStatus.running ∧ y'.ctrl = y.ctrl ∧ y'.data = y.data ∧
      y'.input = y.input ∧ y'.output = y.output ∧
      Dyadic.RamSolverContent.ActiveEntry Q y := by
  exact ⟨{ y with pc := pcDEntry, st := RamStatus.running }, rfl, rfl,
    rfl, rfl, rfl, rfl, h⟩

/-- Odd-cross inner scan (labels 381–411): from column `j0` in row `i`,
find the first odd active entry in this row or reach the row end. -/
theorem ramOddCrossInner_correct {n w e : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (he : e < w) (Q : FormalQuadraticForm n w) :
    ∀ (k i j0 : ℕ) (hi : i < n) (_hj : j0 + k = n) (s : RamState n w),
      s.pc = 381 → s.st = RamStatus.running → s.ctrl rI = i →
      s.ctrl rRowEnd = j0 → s.ctrl rN = n → s.ctrl rOne = 1 →
      s.ctrl rE = e → i ≤ j0 → s.data dZero = BitVec.ofNat w 0 →
      s.input = packedInput Q → CtrlBounded s →
      ∃ (steps : ℕ) (y : RamState n w), steps ≤ 24 * k + 3 ∧
        runStepsAt ramInstrAt2 steps s = y ∧
        ((∃ (j : Fin n), j0 ≤ j.val ∧ j.val ≠ i ∧
          (activeFormAt Q e he.le s(⟨i, hi⟩, j)).val % 2 = 1 ∧
          (∀ j' : Fin n, j0 ≤ j'.val → j'.val < j.val → j'.val ≠ i →
            (activeFormAt Q e he.le s(⟨i, hi⟩, j')).val % 2 ≠ 1) ∧
          y.pc = 412 ∧ y.ctrl rI = i ∧ y.ctrl rRowEnd = j.val ∧
          y.data dCell = enc w (activeFormAt Q e he.le s(⟨i, hi⟩, j)) ∧
          loadAddrsAt ramInstrAt2 steps s =
            (List.range' j0 (j.val - j0 + 1)).filterMap
              (fun j' => if j' = i then none else
                some (triAddr n i j'))) ∨
        (y.pc = 410 ∧ y.ctrl rI = i ∧ y.ctrl rRowEnd = n ∧
          (∀ j' : Fin n, j0 ≤ j'.val → j'.val ≠ i →
            (activeFormAt Q e he.le s(⟨i, hi⟩, j')).val % 2 ≠ 1) ∧
          loadAddrsAt ramInstrAt2 steps s =
            (List.range' j0 k).filterMap
              (fun j' => if j' = i then none else
                some (triAddr n i j')))) ∧
        y.st = RamStatus.running ∧
        (∀ d, d ≠ dCell → d ≠ dTmp → y.data d = s.data d) ∧
        (∀ c, c ≠ rCond → c ≠ rRowEnd → c ≠ rLo → c ≠ rHi → c ≠ rDiff →
          c ≠ rTmp → c ≠ rTmp2 → c ≠ rMid → c ≠ rAddr →
          y.ctrl c = s.ctrl c) ∧
        CtrlBounded y ∧ storeAddrsAt ramInstrAt2 steps s = [] ∧
        y.output = s.output ∧ y.input = s.input ∧
        (∀ q, q < steps →
          (runStepsAt ramInstrAt2 q s).st = RamStatus.running) ∧
        (∀ q, q < steps → (runStepsAt ramInstrAt2 q s).pc ≠ 71) := by
  intro k
  induction k with
  | zero =>
      intro i j0 hi _hj s hpc hrun hI hR hN hOne hE hij hZero hinput hbd
      have hj0 : j0 = n := by omega
      set x1 : RamState n w := { s with pc := 382, ctrl := Function.update s.ctrl rCond (if s.ctrl rRowEnd < s.ctrl rN then 1 else 0) } with hx1
      have hrun1 : x1.st = RamStatus.running := hrun
      have e1 : stepAt ramInstrAt2 s = x1 := by
        rw [hx1, stepAt_cmpLTC hrun (by rw [hpc]; rfl), hpc]
      have hc1 : x1.ctrl rCond = 0 := by
        rw [hx1]
        simp only [Function.update_self]
        rw [ite_eq_right (show ¬ s.ctrl rRowEnd < s.ctrl rN by
          rw [hR, hN, hj0]; omega)]
      set x2 : RamState n w := { x1 with pc := 383 } with hx2
      have hrun2 : x2.st = RamStatus.running := hrun
      have e2 : stepAt ramInstrAt2 x1 = x2 := by
        rw [hx2, stepAt_jumpIfC hrun1 (by rw [hx1]; rfl),
          ite_eq_right (show ¬ x1.ctrl rCond ≠ 0 by rw [hc1]; decide)]
      set x3 : RamState n w := { x2 with pc := 410 } with hx3
      have e3 : stepAt ramInstrAt2 x2 = x3 := by
        rw [hx3, stepAt_jump hrun2 (by rw [hx2]; rfl)]
      have hb1 : CtrlBounded x1 := by
        rw [← e1]
        exact stepAt_ctrlBounded hbd hrun
      have hb2 : CtrlBounded x2 := by
        rw [← e2]
        exact stepAt_ctrlBounded hb1 hrun1
      have hb3 : CtrlBounded x3 := by
        rw [← e3]
        exact stepAt_ctrlBounded hb2 hrun2
      have hfin : runStepsAt ramInstrAt2 3 s = x3 := by
        rw [runStepsAt_succ, e1, runStepsAt_succ, e2, runStepsAt_succ, e3,
          runStepsAt_zero]
      have r1 : runStepsAt ramInstrAt2 1 s = x1 := e1
      have r2 : runStepsAt ramInstrAt2 2 s = x2 := by
        rw [runStepsAt_succ, e1]
        exact e2
      have hloads : loadAddrsAt ramInstrAt2 3 s = [] := by
        apply loadAddrsAt_eq_nil
        intro t ht d ca
        interval_cases t
        · show ramInstrAt2 s.pc ≠ .loadD d ca
          rw [hpc]
          intro hh; cases hh
        · rw [r1]
          intro hh; cases hh
        · rw [r2]
          intro hh; cases hh
      have hstores : storeAddrsAt ramInstrAt2 3 s = [] := by
        apply storeAddrsAt_eq_nil
        intro t ht ca ds
        interval_cases t
        · show ramInstrAt2 s.pc ≠ .storeD ca ds
          rw [hpc]
          intro hh; cases hh
        · rw [r1]
          intro hh; cases hh
        · rw [r2]
          intro hh; cases hh
      have hmin : ∀ q, q < 3 →
          (runStepsAt ramInstrAt2 q s).st = RamStatus.running := by
        intro q hq
        interval_cases q
        · exact hrun
        · rw [r1]
          exact hrun
        · rw [r2]
          exact hrun
      have hpc71 : ∀ q, q < 3 → (runStepsAt ramInstrAt2 q s).pc ≠ 71 := by
        intro q hq
        interval_cases q
        · show s.pc ≠ 71
          rw [hpc]; decide
        · rw [r1]; simp only [hx1]; decide
        · rw [r2]; simp only [hx2]; decide
      refine ⟨3, x3, by simp, hfin, Or.inr ⟨rfl, ?_, ?_, ?_, ?_⟩, hrun,
        ?_, ?_, hb3, hstores, ?_, ?_, hmin, hpc71⟩
      · simp only [hx3, hx2, hx1,
          Function.update_of_ne (show rI ≠ rCond by decide)]
        exact hI
      · simp only [hx3, hx2, hx1,
          Function.update_of_ne (show rRowEnd ≠ rCond by decide)]
        rw [hR, hj0]
      · intro j' h1 h2
        omega
      · rw [hloads]
        simp [hj0]
      · intro d _ _
        simp only [hx3, hx2, hx1]
      · intro c hc1 _ _ _ _ _ _ _ _
        simp only [hx3, hx2, hx1, Function.update_of_ne hc1]
      · rw [← hfin]
        exact runStepsAt_output_of_storeAddrsAt_eq_nil 3 s hstores
      · rw [← hfin]
        exact runStepsAt_input ramInstrAt2 _ _
  | succ k ih =>
      intro i j0 hi hj s hpc hrun hI hR hN hOne hE hij hZero hinput hbd
      have hj0lt : j0 < n := by omega
      set x1 : RamState n w := { s with pc := 382, ctrl := Function.update s.ctrl rCond (if s.ctrl rRowEnd < s.ctrl rN then 1 else 0) } with hx1
      have hrun1 : x1.st = RamStatus.running := hrun
      have e1 : stepAt ramInstrAt2 s = x1 := by
        rw [hx1, stepAt_cmpLTC hrun (by rw [hpc]; rfl), hpc]
      have hc1 : x1.ctrl rCond = 1 := by
        rw [hx1]
        simp only [Function.update_self]
        rw [ite_eq_left (show s.ctrl rRowEnd < s.ctrl rN by
          rw [hR, hN]; exact hj0lt)]
      set x2 : RamState n w := { x1 with pc := 384 } with hx2
      have hrun2 : x2.st = RamStatus.running := hrun
      have e2 : stepAt ramInstrAt2 x1 = x2 := by
        rw [hx2, stepAt_jumpIfC hrun1 (by rw [hx1]; rfl),
          ite_eq_left (show x1.ctrl rCond ≠ 0 by rw [hc1]; decide)]
      set x3 : RamState n w := { x2 with pc := 385, ctrl := Function.update x2.ctrl rCond (if x2.ctrl rI = x2.ctrl rRowEnd then 1 else 0) } with hx3
      have hrun3 : x3.st = RamStatus.running := hrun
      have e3 : stepAt ramInstrAt2 x2 = x3 := by
        rw [hx3, stepAt_cmpEQC hrun2 (by rw [hx2]; rfl)]
      have hx3I : x3.ctrl rI = i := by
        simp only [hx3, hx2, hx1,
          Function.update_of_ne (show rI ≠ rCond by decide)]
        exact hI
      have hx3R : x3.ctrl rRowEnd = j0 := by
        simp only [hx3, hx2, hx1,
          Function.update_of_ne (show rRowEnd ≠ rCond by decide)]
        exact hR
      have hx3N : x3.ctrl rN = n := hN
      have hx3One : x3.ctrl rOne = 1 := hOne
      have hx3E : x3.ctrl rE = e := hE
      have hb1 : CtrlBounded x1 := by
        rw [← e1]
        exact stepAt_ctrlBounded hbd hrun
      have hb2 : CtrlBounded x2 := by
        rw [← e2]
        exact stepAt_ctrlBounded hb1 hrun1
      have hb3 : CtrlBounded x3 := by
        rw [← e3]
        exact stepAt_ctrlBounded hb2 hrun2
      have hfin3 : runStepsAt ramInstrAt2 3 s = x3 := by
        rw [runStepsAt_succ, e1, runStepsAt_succ, e2, runStepsAt_succ, e3,
          runStepsAt_zero]
      have q3 : runStepsAt ramInstrAt2 3 s = x3 := hfin3
      have q1 : runStepsAt ramInstrAt2 1 s = x1 := e1
      have q2 : runStepsAt ramInstrAt2 2 s = x2 := by
        rw [runStepsAt_succ, e1]
        exact e2
      have hloads3 : loadAddrsAt ramInstrAt2 3 s = [] := by
        apply loadAddrsAt_eq_nil
        intro t ht d ca
        interval_cases t
        · show ramInstrAt2 s.pc ≠ .loadD d ca
          rw [hpc]
          intro hh; cases hh
        · rw [q1]
          intro hh; cases hh
        · rw [q2]
          intro hh; cases hh
      have hstores3 : storeAddrsAt ramInstrAt2 3 s = [] := by
        apply storeAddrsAt_eq_nil
        intro t ht ca ds
        interval_cases t
        · show ramInstrAt2 s.pc ≠ .storeD ca ds
          rw [hpc]
          intro hh; cases hh
        · rw [q1]
          intro hh; cases hh
        · rw [q2]
          intro hh; cases hh
      have hmin3 : ∀ q, q < 3 →
          (runStepsAt ramInstrAt2 q s).st = RamStatus.running := by
        intro q hq
        interval_cases q
        · exact hrun
        · rw [q1]
          exact hrun
        · rw [q2]
          exact hrun
      have hpc3 : ∀ q, q < 3 → (runStepsAt ramInstrAt2 q s).pc ≠ 71 := by
        intro q hq
        interval_cases q
        · show s.pc ≠ 71
          rw [hpc]; decide
        · rw [q1]; simp only [hx1]; decide
        · rw [q2]; simp only [hx2]; decide
      by_cases hij : i = j0
      · -- Diagonal skip: jumpIf taken to NEXTJ, addC, jump back (3 more steps).
        have hc3 : x3.ctrl rCond = 1 := by
          rw [hx3]
          simp only [Function.update_self]
          rw [ite_eq_left (show x2.ctrl rI = x2.ctrl rRowEnd by
            have h2I : x2.ctrl rI = i := by
              simp only [hx2, hx1,
                Function.update_of_ne (show rI ≠ rCond by decide)]
              exact hI
            have h2R : x2.ctrl rRowEnd = j0 := by
              simp only [hx2, hx1,
                Function.update_of_ne (show rRowEnd ≠ rCond by decide)]
              exact hR
            rw [h2I, h2R, hij])]
        set x4 : RamState n w := { x3 with pc := 408 } with hx4
        have hrun4 : x4.st = RamStatus.running := hrun
        have e4 : stepAt ramInstrAt2 x3 = x4 := by
          rw [hx4, stepAt_jumpIfC hrun3 (by rw [hx3]; rfl),
            ite_eq_left (show x3.ctrl rCond ≠ 0 by rw [hc3]; decide)]
        set x5 : RamState n w := { x4 with pc := 409, ctrl := Function.update x4.ctrl rRowEnd (x4.ctrl rRowEnd + x4.ctrl rOne) } with hx5
        have hrun5 : x5.st = RamStatus.running := hrun
        have e5 : stepAt ramInstrAt2 x4 = x5 := by
          rw [hx5, stepAt_addC hrun4 (by rw [hx4]; rfl) (by
            have h4R : x4.ctrl rRowEnd = j0 := by
              simp only [hx4, hx3, hx2, hx1,
                Function.update_of_ne (show rRowEnd ≠ rCond by decide)]
              exact hR
            have h4One : x4.ctrl rOne = 1 := hOne
            rw [h4R, h4One]
            have hn1 : j0 + 1 ≤ n := by omega
            exact lt_of_le_of_lt hn1 (n_lt_ctrlBound n w))]
        have hv5R : x5.ctrl rRowEnd = j0 + 1 := by
          rw [hx5]
          simp only [Function.update_self]
          have h4R : x4.ctrl rRowEnd = j0 := by
            simp only [hx4, hx3, hx2, hx1,
              Function.update_of_ne (show rRowEnd ≠ rCond by decide)]
            exact hR
          have h4One : x4.ctrl rOne = 1 := hOne
          rw [h4R, h4One]
        set x6 : RamState n w := { x5 with pc := 381 } with hx6
        have e6 : stepAt ramInstrAt2 x5 = x6 := by
          rw [hx6, stepAt_jump hrun5 (by rw [hx5]; rfl)]
        have hb4 : CtrlBounded x4 := by
          rw [← e4]
          exact stepAt_ctrlBounded hb3 hrun3
        have hb5 : CtrlBounded x5 := by
          rw [← e5]
          exact stepAt_ctrlBounded hb4 hrun4
        have hb6 : CtrlBounded x6 := by
          rw [← e6]
          exact stepAt_ctrlBounded hb5 hrun5
        have hfin6 : runStepsAt ramInstrAt2 6 s = x6 := by
          rw [runStepsAt_succ, e1, runStepsAt_succ, e2, runStepsAt_succ, e3,
            runStepsAt_succ, e4, runStepsAt_succ, e5, runStepsAt_succ, e6,
            runStepsAt_zero]
        have q4 : runStepsAt ramInstrAt2 4 s = x4 := by
          rw [runStepsAt_succ, e1, runStepsAt_succ, e2, runStepsAt_succ, e3]
          exact e4
        have q5 : runStepsAt ramInstrAt2 5 s = x5 := by
          rw [runStepsAt_succ, e1, runStepsAt_succ, e2, runStepsAt_succ, e3,
            runStepsAt_succ, e4]
          exact e5
        have hloads6 : loadAddrsAt ramInstrAt2 6 s = [] := by
          apply loadAddrsAt_eq_nil
          intro t ht d ca
          interval_cases t
          · show ramInstrAt2 s.pc ≠ .loadD d ca
            rw [hpc]
            intro hh; cases hh
          · rw [q1]
            intro hh; cases hh
          · rw [q2]
            intro hh; cases hh
          · rw [q3]
            intro hh; cases hh
          · rw [q4]
            intro hh; cases hh
          · rw [q5]
            intro hh; cases hh
        have hstores6 : storeAddrsAt ramInstrAt2 6 s = [] := by
          apply storeAddrsAt_eq_nil
          intro t ht ca ds
          interval_cases t
          · show ramInstrAt2 s.pc ≠ .storeD ca ds
            rw [hpc]
            intro hh; cases hh
          · rw [q1]
            intro hh; cases hh
          · rw [q2]
            intro hh; cases hh
          · rw [q3]
            intro hh; cases hh
          · rw [q4]
            intro hh; cases hh
          · rw [q5]
            intro hh; cases hh
        have hmin6 : ∀ q, q < 6 →
            (runStepsAt ramInstrAt2 q s).st = RamStatus.running := by
          intro q hq
          interval_cases q
          · exact hrun
          · rw [q1]
            exact hrun
          · rw [q2]
            exact hrun
          · rw [q3]
            exact hrun
          · rw [q4]
            exact hrun
          · rw [q5]
            exact hrun
        have hpc6 : ∀ q, q < 6 → (runStepsAt ramInstrAt2 q s).pc ≠ 71 := by
          intro q hq
          interval_cases q
          · show s.pc ≠ 71
            rw [hpc]; decide
          · rw [q1]; simp only [hx1]; decide
          · rw [q2]; simp only [hx2]; decide
          · rw [q3]; simp only [hx3]; decide
          · rw [q4]; simp only [hx4]; decide
          · rw [q5]; simp only [hx5]; decide
        have hx6I : x6.ctrl rI = i := by
          simp only [hx6, hx5, hx4, hx3, hx2, hx1,
            Function.update_of_ne (show rI ≠ rRowEnd by decide),
            Function.update_of_ne (show rI ≠ rCond by decide)]
          exact hI
        have hx6N : x6.ctrl rN = n := hN
        have hx6One : x6.ctrl rOne = 1 := hOne
        have hx6E : x6.ctrl rE = e := hE
        have hx6Zero : x6.data dZero = BitVec.ofNat w 0 := hZero
        have hIH := ih i (j0 + 1) hi (by omega) x6 rfl hrun hx6I hv5R hx6N hx6One hx6E
            (by omega) hx6Zero hinput hb6
        obtain ⟨steps2, y2, hsteps2, hy2fin, hydisj, hy2st, hy2data, hy2ctrl,
          hy2bd, hy2stores, hy2out, hy2input, hy2min, hy2pc71⟩ := hIH
        have hfinTot : runStepsAt ramInstrAt2 (6 + steps2) s = y2 := by
          rw [runStepsAt_add, hfin6]
          exact hy2fin
        have hstoresTot : storeAddrsAt ramInstrAt2 (6 + steps2) s = [] := by
          rw [storeAddrsAt_add, hfin6, hstores6, hy2stores]
          rfl
        refine ⟨6 + steps2, y2, by omega, hfinTot, ?_, hy2st, ?_, ?_, hy2bd, hstoresTot, ?_, ?_, ?_, ?_⟩
        · cases hydisj with
          | inl hf =>
              obtain ⟨j, hgej, hjne, hodd, hminprev, hypc, hyI, hyR, hycell,
                hyloads⟩ := hf
              refine Or.inl ⟨j, by omega, hjne, hodd, ?_, hypc, hyI, hyR, hycell,
                ?_⟩
              · intro j' hj1 hj2 hj3
                exact hminprev j' (by omega) hj2 hj3
              · rw [loadAddrsAt_add, hfin6, hloads6, hyloads]
                have hlen : j.val - j0 + 1 = (j.val - (j0 + 1) + 1) + 1 := by omega
                rw [hlen]
                show [] ++ (List.range' (j0 + 1) (j.val - (j0 + 1) + 1)).filterMap
                    (fun j' => if j' = i then none else some (triAddr n i j')) =
                  (j0 :: List.range' (j0 + 1) (j.val - (j0 + 1) + 1)).filterMap
                    (fun j' => if j' = i then none else some (triAddr n i j'))
                simp [hij]
          | inr hf =>
              obtain ⟨hypc, hyI, hyR, hminall, hyloads⟩ := hf
              refine Or.inr ⟨hypc, hyI, hyR, ?_, ?_⟩
              · intro j' hj1 hj2
                exact hminall j' (by omega) hj2
              · rw [loadAddrsAt_add, hfin6, hloads6, hyloads]
                show [] ++ (List.range' (j0 + 1) k).filterMap
                    (fun j' => if j' = i then none else some (triAddr n i j')) =
                  (j0 :: List.range' (j0 + 1) k).filterMap
                    (fun j' => if j' = i then none else some (triAddr n i j'))
                simp [hij]
        · intro d hdCell hdTmp
          have hseg : x6.data d = s.data d := by
            simp only [hx6, hx5, hx4, hx3, hx2, hx1]
          exact (hy2data d hdCell hdTmp).trans hseg
        · intro c hcCond hcR hcLo hcHi hcDiff hcTmp hcTmp2 hcMid hcAddr
          have hseg : x6.ctrl c = s.ctrl c := by
            simp only [hx6, hx5, hx4, hx3, hx2, hx1,
              Function.update_of_ne hcCond,
              Function.update_of_ne hcR]
          exact (hy2ctrl c hcCond hcR hcLo hcHi hcDiff hcTmp hcTmp2 hcMid
            hcAddr).trans hseg
        · exact hy2out.trans rfl
        · rw [← hfinTot]
          exact runStepsAt_input ramInstrAt2 _ _
        · intro q hq
          by_cases hq6 : q < 6
          · exact hmin6 q hq6
          · rw [show q = 6 + (q - 6) by omega, runStepsAt_add, hfin6]
            exact hy2min (q - 6) (by omega)
        · intro q hq
          by_cases hq6 : q < 6
          · exact hpc6 q hq6
          · rw [show q = 6 + (q - 6) by omega, runStepsAt_add, hfin6]
            exact hy2pc71 (q - 6) (by omega)
      · -- Read case `i < j0`: fall through to the active read copy.
        have hij' : i < j0 := by omega
        have hc3 : x3.ctrl rCond = 0 := by
          rw [hx3]
          simp only [Function.update_self]
          rw [ite_eq_right (show ¬ x2.ctrl rI = x2.ctrl rRowEnd by
            have h2I : x2.ctrl rI = i := by
              simp only [hx2, hx1,
                Function.update_of_ne (show rI ≠ rCond by decide)]
              exact hI
            have h2R : x2.ctrl rRowEnd = j0 := by
              simp only [hx2, hx1,
                Function.update_of_ne (show rRowEnd ≠ rCond by decide)]
              exact hR
            rw [h2I, h2R]
            omega)]
        set x4 : RamState n w := { x3 with pc := 386 } with hx4
        have hrun4 : x4.st = RamStatus.running := hrun
        have e4 : stepAt ramInstrAt2 x3 = x4 := by
          rw [hx4, stepAt_jumpIfC hrun3 (by rw [hx3]; rfl),
            ite_eq_right (show ¬ x3.ctrl rCond ≠ 0 by rw [hc3]; decide)]
        have hb4 : CtrlBounded x4 := by
          rw [← e4]
          exact stepAt_ctrlBounded hb3 hrun3
        have hfin4 : runStepsAt ramInstrAt2 4 s = x4 := by
          rw [runStepsAt_succ, e1, runStepsAt_succ, e2, runStepsAt_succ, e3,
            runStepsAt_succ, e4, runStepsAt_zero]
        have q3 : runStepsAt ramInstrAt2 3 s = x3 := by
          rw [runStepsAt_succ, e1, runStepsAt_succ, e2]
          exact e3
        have hloads4 : loadAddrsAt ramInstrAt2 4 s = [] := by
          apply loadAddrsAt_eq_nil
          intro t ht d ca
          interval_cases t
          · show ramInstrAt2 s.pc ≠ .loadD d ca
            rw [hpc]
            intro hh; cases hh
          · rw [q1]
            intro hh; cases hh
          · rw [q2]
            intro hh; cases hh
          · rw [q3]
            intro hh; cases hh
        have hstores4 : storeAddrsAt ramInstrAt2 4 s = [] := by
          apply storeAddrsAt_eq_nil
          intro t ht ca ds
          interval_cases t
          · show ramInstrAt2 s.pc ≠ .storeD ca ds
            rw [hpc]
            intro hh; cases hh
          · rw [q1]
            intro hh; cases hh
          · rw [q2]
            intro hh; cases hh
          · rw [q3]
            intro hh; cases hh
        have hmin4 : ∀ q, q < 4 →
            (runStepsAt ramInstrAt2 q s).st = RamStatus.running := by
          intro q hq
          interval_cases q
          · exact hrun
          · rw [q1]
            exact hrun
          · rw [q2]
            exact hrun
          · rw [q3]
            exact hrun
        have hpc4 : ∀ q, q < 4 → (runStepsAt ramInstrAt2 q s).pc ≠ 71 := by
          intro q hq
          interval_cases q
          · show s.pc ≠ 71
            rw [hpc]; decide
          · rw [q1]; simp only [hx1]; decide
          · rw [q2]; simp only [hx2]; decide
          · rw [q3]; simp only [hx3]; decide
        have hx4I : x4.ctrl rI = i := hx3I
        have hx4R : x4.ctrl rRowEnd = j0 := hx3R
        have hx4N : x4.ctrl rN = n := hx3N
        have hx4One : x4.ctrl rOne = 1 := hx3One
        have hx4E : x4.ctrl rE = e := hx3E
        have hx4Zero : x4.data dZero = BitVec.ofNat w 0 := hZero
        obtain ⟨y1, hy1fin, hy1pc, hy1st, hcell1, haddr1, hloadsR, hframeD1,
          hframeC1, hstoresR, houtput1, hinput1, hy1bd, hminR, hpcR⟩ :=
          ramActiveAccessScan (i := ⟨i, hi⟩) (j := ⟨j0, hj0lt⟩) hn hw he Q x4 hrun rfl hx4I hx4R hx4N hx4One hx4E
            hinput hb4
        have hy1E : y1.ctrl rE = e :=
          (hframeC1 rE (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide)).trans hx4E
        have hy1N : y1.ctrl rN = n :=
          (hframeC1 rN (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide)).trans hx4N
        have hy1One : y1.ctrl rOne = 1 :=
          (hframeC1 rOne (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide)).trans hx4One
        have hy1Zero : y1.data dZero = BitVec.ofNat w 0 :=
          (hframeD1 dZero (by decide)).trans hx4Zero
        -- Odd test: `dTmp := active ∧& 1`, then compare against zero.
        set u1 : RamState n w := { y1 with pc := 404, data := Function.update y1.data dTmp (BitVec.ofNat w 1) } with hu1
        have hrunU1 : u1.st = RamStatus.running := hy1st
        have eu1 : stepAt ramInstrAt2 y1 = u1 := by
          rw [hu1, stepAt_constD hy1st (by rw [hy1pc]; rfl), hy1pc]
        have hu1Cell : u1.data dCell =
            enc w (activeFormAt Q e he.le s(⟨i, hi⟩, ⟨j0, hj0lt⟩)) := hcell1
        have hu1Tmp : u1.data dTmp = BitVec.ofNat w 1 := by
          rw [hu1]
          simp only [Function.update_self]
        set u2 : RamState n w := { u1 with pc := 405, data := Function.update u1.data dTmp (u1.data dCell &&& u1.data dTmp) } with hu2
        have hrunU2 : u2.st = RamStatus.running := hy1st
        have eu2 : stepAt ramInstrAt2 u1 = u2 := by
          rw [hu2, stepAt_andD hrunU1 (by rw [hu1]; rfl)]
        have hvU2 : u2.data dTmp = enc w
            (((activeFormAt Q e he.le s(⟨i, hi⟩, ⟨j0, hj0lt⟩)).val % 2 : ℕ) :
              ZMod (2 ^ (w - e))) := by
          rw [hu2]
          simp only [Function.update_self]
          rw [hu1Cell, hu1Tmp]
          exact enc_and_one (by omega) (by omega) _
        have hu2Zero : u2.data dZero = BitVec.ofNat w 0 := hy1Zero
        set u3 : RamState n w := { u2 with pc := 406, ctrl := Function.update u2.ctrl rCond (if u2.data dTmp = u2.data dZero then 1 else 0) } with hu3
        have hrunU3 : u3.st = RamStatus.running := hy1st
        have eu3 : stepAt ramInstrAt2 u2 = u3 := by
          rw [hu3, stepAt_eqD hrunU2 (by rw [hu2]; rfl)]
        have hbu1 : CtrlBounded u1 := by
          rw [← eu1]
          exact stepAt_ctrlBounded hy1bd hy1st
        have hbu2 : CtrlBounded u2 := by
          rw [← eu2]
          exact stepAt_ctrlBounded hbu1 hrunU1
        have hbu3 : CtrlBounded u3 := by
          rw [← eu3]
          exact stepAt_ctrlBounded hbu2 hrunU2
        have hfinU : runStepsAt ramInstrAt2 3 y1 = u3 := by
          rw [runStepsAt_succ, eu1, runStepsAt_succ, eu2, runStepsAt_succ, eu3,
            runStepsAt_zero]
        have p1 : runStepsAt ramInstrAt2 1 y1 = u1 := eu1
        have p2 : runStepsAt ramInstrAt2 2 y1 = u2 := by
          rw [runStepsAt_succ, eu1]
          exact eu2
        have hloadsU : loadAddrsAt ramInstrAt2 3 y1 = [] := by
          apply loadAddrsAt_eq_nil
          intro t ht d ca
          interval_cases t
          · show ramInstrAt2 y1.pc ≠ .loadD d ca
            rw [hy1pc]
            intro hh; cases hh
          · rw [p1]
            intro hh; cases hh
          · rw [p2]
            intro hh; cases hh
        have hstoresU : storeAddrsAt ramInstrAt2 3 y1 = [] := by
          apply storeAddrsAt_eq_nil
          intro t ht ca ds
          interval_cases t
          · show ramInstrAt2 y1.pc ≠ .storeD ca ds
            rw [hy1pc]
            intro hh; cases hh
          · rw [p1]
            intro hh; cases hh
          · rw [p2]
            intro hh; cases hh
        have hminU : ∀ q, q < 3 →
            (runStepsAt ramInstrAt2 q y1).st = RamStatus.running := by
          intro q hq
          interval_cases q
          · exact hy1st
          · rw [p1]
            exact hy1st
          · rw [p2]
            exact hy1st
        by_cases hodd : (activeFormAt Q e he.le s(⟨i, hi⟩, ⟨j0, hj0lt⟩)).val % 2 = 1
        · -- Odd: fall through to FOUND (labels 407–412, 2 more steps).
          have hcU3 : u3.ctrl rCond = 0 := by
            rw [hu3]
            simp only [Function.update_self]
            rw [ite_eq_right (show ¬ u2.data dTmp = u2.data dZero by
              rw [hvU2, hu2Zero]
              intro hEq
              have h2 := congrArg BitVec.toNat hEq
              simp only [enc_toNat (by omega : w - e ≤ w), BitVec.toNat_ofNat] at h2
              rw [ZMod.val_natCast, hodd] at h2
              have hlt : (1 : ℕ) < 2 ^ (w - e) := by
                have h3 : (2 : ℕ) ≤ 2 ^ (w - e) := by
                  calc (2 : ℕ) = 2 ^ 1 := (pow_one 2).symm
                  _ ≤ 2 ^ (w - e) := pow_le_pow_right₀ (by norm_num) (by omega)
                omega
              rw [Nat.mod_eq_of_lt hlt] at h2
              simp at h2)]
          set u4 : RamState n w := { u3 with pc := 407 } with hu4
          have hrunU4 : u4.st = RamStatus.running := hy1st
          have eu4 : stepAt ramInstrAt2 u3 = u4 := by
            rw [hu4, stepAt_jumpIfC hrunU3 (by rw [hu3]; rfl),
              ite_eq_right (show ¬ u3.ctrl rCond ≠ 0 by rw [hcU3]; decide)]
          set u5 : RamState n w := { u4 with pc := 412 } with hu5
          have eu5 : stepAt ramInstrAt2 u4 = u5 := by
            rw [hu5, stepAt_jump hrunU4 (by rw [hu4]; rfl)]
          have hbu4 : CtrlBounded u4 := by
            rw [← eu4]
            exact stepAt_ctrlBounded hbu3 hrunU3
          have hbu5 : CtrlBounded u5 := by
            rw [← eu5]
            exact stepAt_ctrlBounded hbu4 hrunU4
          have hfinU5 : runStepsAt ramInstrAt2 5 y1 = u5 := by
            rw [runStepsAt_succ, eu1, runStepsAt_succ, eu2, runStepsAt_succ, eu3,
              runStepsAt_succ, eu4, runStepsAt_succ, eu5, runStepsAt_zero]
          have p3 : runStepsAt ramInstrAt2 3 y1 = u3 := by
            rw [runStepsAt_succ, eu1, runStepsAt_succ, eu2]
            exact eu3
          have p4 : runStepsAt ramInstrAt2 4 y1 = u4 := by
            rw [runStepsAt_succ, eu1, runStepsAt_succ, eu2, runStepsAt_succ, eu3]
            exact eu4
          have hloadsU5 : loadAddrsAt ramInstrAt2 5 y1 = [] := by
            apply loadAddrsAt_eq_nil
            intro t ht d ca
            interval_cases t
            · show ramInstrAt2 y1.pc ≠ .loadD d ca
              rw [hy1pc]
              intro hh; cases hh
            · rw [p1]
              intro hh; cases hh
            · rw [p2]
              intro hh; cases hh
            · rw [p3]
              intro hh; cases hh
            · rw [p4]
              intro hh; cases hh
          have hstoresU5 : storeAddrsAt ramInstrAt2 5 y1 = [] := by
            apply storeAddrsAt_eq_nil
            intro t ht ca ds
            interval_cases t
            · show ramInstrAt2 y1.pc ≠ .storeD ca ds
              rw [hy1pc]
              intro hh; cases hh
            · rw [p1]
              intro hh; cases hh
            · rw [p2]
              intro hh; cases hh
            · rw [p3]
              intro hh; cases hh
            · rw [p4]
              intro hh; cases hh
          have hminU5 : ∀ q, q < 5 →
              (runStepsAt ramInstrAt2 q y1).st = RamStatus.running := by
            intro q hq
            interval_cases q
            · exact hy1st
            · rw [p1]
              exact hy1st
            · rw [p2]
              exact hy1st
            · rw [p3]
              exact hy1st
            · rw [p4]
              exact hy1st
          have hpcU5 : ∀ q, q < 5 → (runStepsAt ramInstrAt2 q y1).pc ≠ 71 := by
            intro q hq
            interval_cases q
            · show y1.pc ≠ 71
              rw [hy1pc]; decide
            · rw [p1]; simp only [hu1]; decide
            · rw [p2]; simp only [hu2]; decide
            · rw [p3]; simp only [hu3]; decide
            · rw [p4]; simp only [hu4]; decide
          have hfinTot : runStepsAt ramInstrAt2 (4 + 14 + 5) s = u5 := by
            rw [runStepsAt_add, runStepsAt_add, hfin4, hy1fin]
            exact hfinU5
          have hstoresTot : storeAddrsAt ramInstrAt2 (4 + 14 + 5) s = [] := by
            rw [storeAddrsAt_add, storeAddrsAt_add, runStepsAt_add ramInstrAt2 4 14 s, hfin4, hy1fin, hstores4,
              hstoresR, hstoresU5]
            rfl
          refine ⟨4 + 14 + 5, u5, by omega, hfinTot, Or.inl (Exists.intro ⟨j0, hj0lt⟩ ⟨le_rfl,
            by show j0 ≠ i; omega, hodd, ?_, rfl, ?_, ?_, ?_, ?_⟩), hy1st, ?_, ?_, hbu5, hstoresTot, ?_, ?_,
            ?_, ?_⟩
          · intro j' hj1 hj2 _
            change j'.val < j0 at hj2
            omega
          · simp only [hu5, hu4, hu3, hu2, hu1,
              Function.update_of_ne (show rI ≠ rCond by decide)]
            exact (hframeC1 rI (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx4I
          · simp only [hu5, hu4, hu3, hu2, hu1,
              Function.update_of_ne (show rRowEnd ≠ rCond by decide)]
            exact (hframeC1 rRowEnd (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx4R
          · exact hcell1
          · rw [loadAddrsAt_add, loadAddrsAt_add, runStepsAt_add ramInstrAt2 4 14 s, hfin4, hy1fin, hloads4,
              hloadsR, hloadsU5]
            simp [show j0 ≠ i by omega]
          · intro d hdCell hdTmp
            have hseg : u5.data d = x4.data d := by
              simp only [hu5, hu4, hu3, hu2, hu1,
                Function.update_of_ne hdTmp]
              exact (hframeD1 d hdCell).trans rfl
            exact hseg.trans rfl
          · intro c hcCond hcR hcLo hcHi hcDiff hcTmp hcTmp2 hcMid hcAddr
            have hseg : u5.ctrl c = x4.ctrl c := by
              simp only [hu5, hu4, hu3, hu2, hu1,
                Function.update_of_ne hcCond]
              exact hframeC1 c hcLo hcHi hcDiff hcTmp hcTmp2 hcMid hcAddr hcCond
            exact hseg.trans (by
              simp only [hx4, hx3, hx2, hx1,
                Function.update_of_ne hcCond])
          · rw [← hfinTot]
            exact runStepsAt_output_of_storeAddrsAt_eq_nil _ s hstoresTot
          · rw [← hfinTot]
            exact runStepsAt_input ramInstrAt2 _ _
          · intro q hq
            by_cases hq4 : q < 4
            · exact hmin4 q hq4
            · by_cases hq18 : q < 4 + 14
              · rw [show q = 4 + (q - 4) by omega, runStepsAt_add, hfin4]
                exact hminR (q - 4) (by omega)
              · rw [show q = (4 + 14) + (q - (4 + 14)) by omega, runStepsAt_add,
                  runStepsAt_add, hfin4, hy1fin]
                exact hminU5 (q - (4 + 14)) (by omega)
          · intro q hq
            by_cases hq4 : q < 4
            · exact hpc4 q hq4
            · by_cases hq18 : q < 4 + 14
              · rw [show q = 4 + (q - 4) by omega, runStepsAt_add, hfin4]
                exact hpcR (q - 4) (by omega)
              · rw [show q = (4 + 14) + (q - (4 + 14)) by omega, runStepsAt_add,
                  runStepsAt_add, hfin4, hy1fin]
                exact hpcU5 (q - (4 + 14)) (by omega)
        · -- Even: jump to NEXTJ, advance column, recurse.
          have hcU3 : u3.ctrl rCond = 1 := by
            rw [hu3]
            simp only [Function.update_self]
            rw [ite_eq_left (show u2.data dTmp = u2.data dZero by
              rw [hvU2, hu2Zero]
              have h0 : (activeFormAt Q e he.le s(⟨i, hi⟩, ⟨j0, hj0lt⟩)).val % 2 = 0 := by
                have h2 := Nat.mod_two_eq_zero_or_one
                  (activeFormAt Q e he.le s(⟨i, hi⟩, ⟨j0, hj0lt⟩)).val
                omega
              apply BitVec.eq_of_toNat_eq
              rw [enc_toNat (by omega : w - e ≤ w), ZMod.val_natCast, h0]
              simp [BitVec.toNat_ofNat])]
          set u4 : RamState n w := { u3 with pc := 408 } with hu4
          have hrunU4 : u4.st = RamStatus.running := hy1st
          have eu4 : stepAt ramInstrAt2 u3 = u4 := by
            rw [hu4, stepAt_jumpIfC hrunU3 (by rw [hu3]; rfl),
              ite_eq_left (show u3.ctrl rCond ≠ 0 by rw [hcU3]; decide)]
          set u5 : RamState n w := { u4 with pc := 409, ctrl := Function.update u4.ctrl rRowEnd (u4.ctrl rRowEnd + u4.ctrl rOne) } with hu5
          have hrunU5 : u5.st = RamStatus.running := hy1st
          have eu5 : stepAt ramInstrAt2 u4 = u5 := by
            rw [hu5, stepAt_addC hrunU4 (by rw [hu4]; rfl) (by
              have h4R : u4.ctrl rRowEnd = j0 := by
                simp only [hu4, hu3, hu2, hu1,
                  Function.update_of_ne (show rRowEnd ≠ rCond by decide)]
                exact (hframeC1 rRowEnd (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx4R
              have h4One : u4.ctrl rOne = 1 := by
                simp only [hu4, hu3, hu2, hu1,
                  Function.update_of_ne (show rOne ≠ rCond by decide)]
                exact (hframeC1 rOne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx4One
              rw [h4R, h4One]
              have hn1 : j0 + 1 ≤ n := by omega
              exact lt_of_le_of_lt hn1 (n_lt_ctrlBound n w))]
          have hvU5R : u5.ctrl rRowEnd = j0 + 1 := by
            rw [hu5]
            simp only [Function.update_self]
            have h4R : u4.ctrl rRowEnd = j0 := by
              simp only [hu4, hu3, hu2, hu1,
                Function.update_of_ne (show rRowEnd ≠ rCond by decide)]
              exact (hframeC1 rRowEnd (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx4R
            have h4One : u4.ctrl rOne = 1 := by
              simp only [hu4, hu3, hu2, hu1,
                Function.update_of_ne (show rOne ≠ rCond by decide)]
              exact (hframeC1 rOne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx4One
            rw [h4R, h4One]
          set u6 : RamState n w := { u5 with pc := 381 } with hu6
          have eu6 : stepAt ramInstrAt2 u5 = u6 := by
            rw [hu6, stepAt_jump hrunU5 (by rw [hu5]; rfl)]
          have hbu4 : CtrlBounded u4 := by
            rw [← eu4]
            exact stepAt_ctrlBounded hbu3 hrunU3
          have hbu5 : CtrlBounded u5 := by
            rw [← eu5]
            exact stepAt_ctrlBounded hbu4 hrunU4
          have hbu6 : CtrlBounded u6 := by
            rw [← eu6]
            exact stepAt_ctrlBounded hbu5 hrunU5
          have hfinU6 : runStepsAt ramInstrAt2 6 y1 = u6 := by
            rw [runStepsAt_succ, eu1, runStepsAt_succ, eu2, runStepsAt_succ, eu3,
              runStepsAt_succ, eu4, runStepsAt_succ, eu5, runStepsAt_succ, eu6,
              runStepsAt_zero]
          have p3 : runStepsAt ramInstrAt2 3 y1 = u3 := by
            rw [runStepsAt_succ, eu1, runStepsAt_succ, eu2]
            exact eu3
          have p4 : runStepsAt ramInstrAt2 4 y1 = u4 := by
            rw [runStepsAt_succ, eu1, runStepsAt_succ, eu2, runStepsAt_succ, eu3]
            exact eu4
          have p5 : runStepsAt ramInstrAt2 5 y1 = u5 := by
            rw [runStepsAt_succ, eu1, runStepsAt_succ, eu2, runStepsAt_succ, eu3,
              runStepsAt_succ, eu4]
            exact eu5
          have hloadsU6 : loadAddrsAt ramInstrAt2 6 y1 = [] := by
            apply loadAddrsAt_eq_nil
            intro t ht d ca
            interval_cases t
            · show ramInstrAt2 y1.pc ≠ .loadD d ca
              rw [hy1pc]
              intro hh; cases hh
            · rw [p1]
              intro hh; cases hh
            · rw [p2]
              intro hh; cases hh
            · rw [p3]
              intro hh; cases hh
            · rw [p4]
              intro hh; cases hh
            · rw [p5]
              intro hh; cases hh
          have hstoresU6 : storeAddrsAt ramInstrAt2 6 y1 = [] := by
            apply storeAddrsAt_eq_nil
            intro t ht ca ds
            interval_cases t
            · show ramInstrAt2 y1.pc ≠ .storeD ca ds
              rw [hy1pc]
              intro hh; cases hh
            · rw [p1]
              intro hh; cases hh
            · rw [p2]
              intro hh; cases hh
            · rw [p3]
              intro hh; cases hh
            · rw [p4]
              intro hh; cases hh
            · rw [p5]
              intro hh; cases hh
          have hminU6 : ∀ q, q < 6 →
              (runStepsAt ramInstrAt2 q y1).st = RamStatus.running := by
            intro q hq
            interval_cases q
            · exact hy1st
            · rw [p1]
              exact hy1st
            · rw [p2]
              exact hy1st
            · rw [p3]
              exact hy1st
            · rw [p4]
              exact hy1st
            · rw [p5]
              exact hy1st
          have hpcU6 : ∀ q, q < 6 → (runStepsAt ramInstrAt2 q y1).pc ≠ 71 := by
            intro q hq
            interval_cases q
            · show y1.pc ≠ 71
              rw [hy1pc]; decide
            · rw [p1]; simp only [hu1]; decide
            · rw [p2]; simp only [hu2]; decide
            · rw [p3]; simp only [hu3]; decide
            · rw [p4]; simp only [hu4]; decide
            · rw [p5]; simp only [hu5]; decide
          have hu6I : u6.ctrl rI = i := by
            simp only [hu6, hu5, hu4, hu3, hu2, hu1,
              Function.update_of_ne (show rI ≠ rRowEnd by decide),
              Function.update_of_ne (show rI ≠ rCond by decide)]
            exact (hframeC1 rI (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx4I
          have hu6N : u6.ctrl rN = n := by
            simp only [hu6, hu5, hu4, hu3, hu2, hu1,
              Function.update_of_ne (show rN ≠ rRowEnd by decide),
              Function.update_of_ne (show rN ≠ rCond by decide)]
            exact (hframeC1 rN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx4N
          have hu6One : u6.ctrl rOne = 1 := by
            simp only [hu6, hu5, hu4, hu3, hu2, hu1,
              Function.update_of_ne (show rOne ≠ rRowEnd by decide),
              Function.update_of_ne (show rOne ≠ rCond by decide)]
            exact (hframeC1 rOne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx4One
          have hu6E : u6.ctrl rE = e := by
            simp only [hu6, hu5, hu4, hu3, hu2, hu1,
              Function.update_of_ne (show rE ≠ rRowEnd by decide),
              Function.update_of_ne (show rE ≠ rCond by decide)]
            exact (hframeC1 rE (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx4E
          have hu6Zero : u6.data dZero = BitVec.ofNat w 0 := by
            simp only [hu6, hu5, hu4, hu3, hu2, hu1,
              Function.update_of_ne (show dZero ≠ dTmp by decide)]
            exact (hframeD1 dZero (by decide)).trans hx4Zero
          have hu6input : u6.input = packedInput Q := by
            rw [← hfinU6, runStepsAt_input]
            exact hinput1.trans hinput
          have hIH := ih i (j0 + 1) hi (by omega) u6 rfl hy1st hu6I hvU5R hu6N hu6One
              hu6E (by omega) hu6Zero hu6input hbu6
          obtain ⟨steps2, y2, hsteps2, hy2fin, hydisj, hy2st, hy2data, hy2ctrl,
            hy2bd, hy2stores, hy2out, hy2input, hy2min, hy2pc71⟩ := hIH
          have hfinTot : runStepsAt ramInstrAt2 (4 + 14 + 6 + steps2) s = y2 := by
            rw [runStepsAt_add, runStepsAt_add, runStepsAt_add, hfin4, hy1fin,
              hfinU6]
            exact hy2fin
          have hstoresTot : storeAddrsAt ramInstrAt2 (4 + 14 + 6 + steps2) s = [] := by
            rw [storeAddrsAt_add, storeAddrsAt_add, storeAddrsAt_add, runStepsAt_add ramInstrAt2 (4 + 14) 6 s, runStepsAt_add ramInstrAt2 4 14 s, hfin4,
              hy1fin, hfinU6, hstores4, hstoresR, hstoresU6, hy2stores]
            rfl
          refine ⟨4 + 14 + 6 + steps2, y2, by omega, hfinTot, ?_, hy2st, ?_, ?_,
            hy2bd, hstoresTot, ?_, ?_, ?_, ?_⟩
          · cases hydisj with
            | inl hf =>
                obtain ⟨j, hgej, hjne, hodd2, hminprev, hypc, hyI, hyR, hycell,
                  hyloads⟩ := hf
                refine Or.inl ⟨j, by omega, hjne, hodd2, ?_, hypc, hyI, hyR, hycell,
                  ?_⟩
                · intro j' hj1 hj2 hj3
                  by_cases hjj0 : j'.val = j0
                  · have hjj0' : j' = ⟨j0, hj0lt⟩ := Fin.eq_of_val_eq hjj0
                    subst hjj0'
                    exact hodd
                  · exact hminprev j' (by omega) hj2 hj3
                · rw [loadAddrsAt_add, loadAddrsAt_add, loadAddrsAt_add, runStepsAt_add ramInstrAt2 (4 + 14) 6 s, runStepsAt_add ramInstrAt2 4 14 s, hfin4,
                    hy1fin, hfinU6, hloads4, hloadsR, hloadsU6, hyloads]
                  have hlen : j.val - j0 + 1 = (j.val - (j0 + 1) + 1) + 1 := by omega
                  rw [hlen]
                  show [triAddr n i j0] ++ (List.range' (j0 + 1) (j.val - (j0 + 1) + 1)).filterMap
                      (fun j' => if j' = i then none else some (triAddr n i j')) =
                    (j0 :: List.range' (j0 + 1) (j.val - (j0 + 1) + 1)).filterMap
                      (fun j' => if j' = i then none else some (triAddr n i j'))
                  simp [show j0 ≠ i by omega]
            | inr hf =>
                obtain ⟨hypc, hyI, hyR, hminall, hyloads⟩ := hf
                refine Or.inr ⟨hypc, hyI, hyR, ?_, ?_⟩
                · intro j' hj1 hj2
                  by_cases hjj0 : j'.val = j0
                  · have hjj0' : j' = ⟨j0, hj0lt⟩ := Fin.eq_of_val_eq hjj0
                    subst hjj0'
                    exact hodd
                  · exact hminall j' (by omega) hj2
                · rw [loadAddrsAt_add, loadAddrsAt_add, loadAddrsAt_add, runStepsAt_add ramInstrAt2 (4 + 14) 6 s, runStepsAt_add ramInstrAt2 4 14 s, hfin4,
                    hy1fin, hfinU6, hloads4, hloadsR, hloadsU6, hyloads]
                  show [triAddr n i j0] ++ (List.range' (j0 + 1) k).filterMap
                      (fun j' => if j' = i then none else some (triAddr n i j')) =
                    (j0 :: List.range' (j0 + 1) k).filterMap
                      (fun j' => if j' = i then none else some (triAddr n i j'))
                  simp [show j0 ≠ i by omega]
          · intro d hdCell hdTmp
            have hseg : u6.data d = x4.data d := by
              simp only [hu6, hu5, hu4, hu3, hu2, hu1,
                Function.update_of_ne hdTmp]
              exact (hframeD1 d hdCell).trans rfl
            exact (hy2data d hdCell hdTmp).trans (hseg.trans rfl)
          · intro c hcCond hcR hcLo hcHi hcDiff hcTmp hcTmp2 hcMid hcAddr
            have hseg : u6.ctrl c = x4.ctrl c := by
              simp only [hu6, hu5, hu4, hu3, hu2, hu1,
                Function.update_of_ne hcCond,
                Function.update_of_ne hcR]
              exact hframeC1 c hcLo hcHi hcDiff hcTmp hcTmp2 hcMid hcAddr hcCond
            exact (hy2ctrl c hcCond hcR hcLo hcHi hcDiff hcTmp hcTmp2 hcMid
              hcAddr).trans (hseg.trans (by
              simp only [hx4, hx3, hx2, hx1,
                Function.update_of_ne hcCond]))
          · exact hy2out.trans ((rfl : u6.output = y1.output).trans (houtput1.trans rfl))
          · rw [← hfinTot]
            exact runStepsAt_input ramInstrAt2 _ _
          · intro q hq
            by_cases hq4 : q < 4
            · exact hmin4 q hq4
            · by_cases hq18 : q < 4 + 14
              · rw [show q = 4 + (q - 4) by omega, runStepsAt_add, hfin4]
                exact hminR (q - 4) (by omega)
              · by_cases hq24 : q < 4 + 14 + 6
                · rw [show q = (4 + 14) + (q - (4 + 14)) by omega, runStepsAt_add,
                    runStepsAt_add, hfin4, hy1fin]
                  exact hminU6 (q - (4 + 14)) (by omega)
                · rw [show q = (4 + 14 + 6) + (q - (4 + 14 + 6)) by omega,
                    runStepsAt_add, runStepsAt_add, runStepsAt_add, hfin4, hy1fin,
                    hfinU6]
                  exact hy2min (q - (4 + 14 + 6)) (by omega)
          · intro q hq
            by_cases hq4 : q < 4
            · exact hpc4 q hq4
            · by_cases hq18 : q < 4 + 14
              · rw [show q = 4 + (q - 4) by omega, runStepsAt_add, hfin4]
                exact hpcR (q - 4) (by omega)
              · by_cases hq24 : q < 4 + 14 + 6
                · rw [show q = (4 + 14) + (q - (4 + 14)) by omega, runStepsAt_add,
                    runStepsAt_add, hfin4, hy1fin]
                  exact hpcU6 (q - (4 + 14)) (by omega)
                · rw [show q = (4 + 14 + 6) + (q - (4 + 14 + 6)) by omega,
                    runStepsAt_add, runStepsAt_add, runStepsAt_add, hfin4, hy1fin,
                    hfinU6]
                  exact hy2pc71 (q - (4 + 14 + 6)) (by omega)
theorem triangular_ge (k : ℕ) : k ≤ triangular k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
      show k + 1 ≤ triangular k + (k + 1)
      omega

/-- Odd-cross outer scan (labels 377–411): row-major search over all rows,
exiting at 412 on the first odd cross entry or at 430 when none exists. -/
theorem ramOddCrossOuter_correct {n w e : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (he : e < w) (Q : FormalQuadraticForm n w) :
    ∀ (k i : ℕ) (_hk : i + k = n) (s : RamState n w),
      s.pc = 377 → s.st = RamStatus.running → s.ctrl rI = i →
      s.ctrl rN = n → s.ctrl rOne = 1 → s.ctrl rE = e →
      s.ctrl rM = w - e → s.ctrl rW = w →
      s.data dZero = BitVec.ofNat w 0 →
      s.input = packedInput Q → CtrlBounded s →
      (∀ i' j' : Fin n, i'.val < i → i'.val ≤ j'.val → j'.val ≠ i'.val →
        (activeFormAt Q e he.le s(i', j')).val % 2 ≠ 1) →
      ∃ (steps : ℕ) (y : RamState n w),
        steps ≤ 24 * triangular k + 8 * k + 5 ∧
        runStepsAt ramInstrAt2 steps s = y ∧
        ((∃ (i' j' : Fin n), i ≤ i'.val ∧ i'.val ≤ j'.val ∧ j'.val ≠ i'.val ∧
          (activeFormAt Q e he.le s(i', j')).val % 2 = 1 ∧
          (∀ i'' j'' : Fin n,
            (i''.val < i'.val ∨ (i''.val = i'.val ∧ j''.val < j'.val)) →
            i''.val ≤ j''.val → j''.val ≠ i''.val →
            (activeFormAt Q e he.le s(i'', j'')).val % 2 ≠ 1) ∧
          y.pc = 412 ∧ y.ctrl rI = i'.val ∧ y.ctrl rRowEnd = j'.val ∧
          y.data dCell = enc w (activeFormAt Q e he.le s(i', j'))) ∨
        (y.pc = 430 ∧ y.ctrl rI = 0 ∧
          (∀ i' j' : Fin n, i'.val ≤ j'.val → j'.val ≠ i'.val →
            (activeFormAt Q e he.le s(i', j')).val % 2 ≠ 1))) ∧
        y.st = RamStatus.running ∧ y.ctrl rW = w ∧
        (∃ L, loadAddrsAt ramInstrAt2 steps s = L ∧
          L.length ≤ triangular k ∧
          ∀ x ∈ L, ∃ i' j' : Fin n, x = triAddr n i'.val j'.val) ∧
        (∀ d, d ≠ dCell → d ≠ dTmp → y.data d = s.data d) ∧
        (∀ c, c ≠ rCond → c ≠ rRowEnd → c ≠ rI → c ≠ rLo → c ≠ rHi →
          c ≠ rDiff → c ≠ rTmp → c ≠ rTmp2 → c ≠ rMid → c ≠ rAddr →
          y.ctrl c = s.ctrl c) ∧
        CtrlBounded y ∧ storeAddrsAt ramInstrAt2 steps s = [] ∧
        y.output = s.output ∧ y.input = s.input ∧
        (∀ q, q < steps →
          (runStepsAt ramInstrAt2 q s).st = RamStatus.running) ∧
        (∀ q, q < steps → (runStepsAt ramInstrAt2 q s).pc ≠ 71) := by
  intro k
  induction k with
  | zero =>
      intro i hk s hpc hrun hI hN hOne hE hM hW hZero hinput hbd hinv
      have hi_eq : i = n := by omega
      set x1 : RamState n w := { s with pc := 378, ctrl := Function.update s.ctrl rCond (if s.ctrl rI < s.ctrl rN then 1 else 0) } with hx1
      have hrun1 : x1.st = RamStatus.running := hrun
      have e1 : stepAt ramInstrAt2 s = x1 := by
        rw [hx1, stepAt_cmpLTC hrun (by rw [hpc]; rfl), hpc]
      have hc1 : x1.ctrl rCond = 0 := by
        rw [hx1]
        simp only [Function.update_self]
        rw [ite_eq_right (show ¬ s.ctrl rI < s.ctrl rN by
          rw [hI, hN, hi_eq]; omega)]
      set x2 : RamState n w := { x1 with pc := 379 } with hx2
      have hrun2 : x2.st = RamStatus.running := hrun
      have e2 : stepAt ramInstrAt2 x1 = x2 := by
        rw [hx2, stepAt_jumpIfC hrun1 (by rw [hx1]; rfl),
          ite_eq_right (show ¬ x1.ctrl rCond ≠ 0 by rw [hc1]; decide)]
      set x3 : RamState n w := { x2 with pc := 427 } with hx3
      have hrun3 : x3.st = RamStatus.running := hrun
      have e3 : stepAt ramInstrAt2 x2 = x3 := by
        rw [hx3, stepAt_jump hrun2 (by rw [hx2]; rfl)]
      set x4 : RamState n w := { x3 with pc := 428, ctrl := Function.update x3.ctrl rI 0 } with hx4
      have hrun4 : x4.st = RamStatus.running := hrun
      have e4 : stepAt ramInstrAt2 x3 = x4 := by
        rw [hx4, stepAt_constC hrun3 (by rw [hx3]; rfl) (ctrlBound_pos n w)]
      set x5 : RamState n w := { x4 with pc := 430 } with hx5
      have e5 : stepAt ramInstrAt2 x4 = x5 := by
        rw [hx5, stepAt_jump hrun4 (by rw [hx4]; rfl)]
      have hb1 : CtrlBounded x1 := by
        rw [← e1]
        exact stepAt_ctrlBounded hbd hrun
      have hb2 : CtrlBounded x2 := by
        rw [← e2]
        exact stepAt_ctrlBounded hb1 hrun1
      have hb3 : CtrlBounded x3 := by
        rw [← e3]
        exact stepAt_ctrlBounded hb2 hrun2
      have hb4 : CtrlBounded x4 := by
        rw [← e4]
        exact stepAt_ctrlBounded hb3 hrun3
      have hb5 : CtrlBounded x5 := by
        rw [← e5]
        exact stepAt_ctrlBounded hb4 hrun4
      have hfin : runStepsAt ramInstrAt2 5 s = x5 := by
        rw [runStepsAt_succ, e1, runStepsAt_succ, e2, runStepsAt_succ, e3,
          runStepsAt_succ, e4, runStepsAt_succ, e5, runStepsAt_zero]
      have r1 : runStepsAt ramInstrAt2 1 s = x1 := e1
      have r2 : runStepsAt ramInstrAt2 2 s = x2 := by
        rw [runStepsAt_succ, e1]
        exact e2
      have r3 : runStepsAt ramInstrAt2 3 s = x3 := by
        rw [runStepsAt_succ, e1, runStepsAt_succ, e2]
        exact e3
      have r4 : runStepsAt ramInstrAt2 4 s = x4 := by
        rw [runStepsAt_succ, e1, runStepsAt_succ, e2, runStepsAt_succ, e3]
        exact e4
      have hloads : loadAddrsAt ramInstrAt2 5 s = [] := by
        apply loadAddrsAt_eq_nil
        intro t ht d ca
        interval_cases t
        · show ramInstrAt2 s.pc ≠ .loadD d ca
          rw [hpc]
          intro hh; cases hh
        · rw [r1]
          intro hh; cases hh
        · rw [r2]
          intro hh; cases hh
        · rw [r3]
          intro hh; cases hh
        · rw [r4]
          intro hh; cases hh
      have hstores : storeAddrsAt ramInstrAt2 5 s = [] := by
        apply storeAddrsAt_eq_nil
        intro t ht ca ds
        interval_cases t
        · show ramInstrAt2 s.pc ≠ .storeD ca ds
          rw [hpc]
          intro hh; cases hh
        · rw [r1]
          intro hh; cases hh
        · rw [r2]
          intro hh; cases hh
        · rw [r3]
          intro hh; cases hh
        · rw [r4]
          intro hh; cases hh
      have hmin : ∀ q, q < 5 →
          (runStepsAt ramInstrAt2 q s).st = RamStatus.running := by
        intro q hq
        interval_cases q
        · exact hrun
        · rw [r1]
          exact hrun
        · rw [r2]
          exact hrun
        · rw [r3]
          exact hrun
        · rw [r4]
          exact hrun
      have hpc71 : ∀ q, q < 5 → (runStepsAt ramInstrAt2 q s).pc ≠ 71 := by
        intro q hq
        interval_cases q
        · show s.pc ≠ 71
          rw [hpc]; decide
        · rw [r1]; simp only [hx1]; decide
        · rw [r2]; simp only [hx2]; decide
        · rw [r3]; simp only [hx3]; decide
        · rw [r4]; simp only [hx4]; decide
      refine ⟨5, x5, by decide, hfin, Or.inr ⟨rfl, ?_, ?_⟩, hrun, ?_, ?_, ?_, ?_,
        hb5, hstores, ?_, ?_, hmin, hpc71⟩
      · simp only [hx5, hx4, Function.update_self]
      · intro i' j' hle hne
        exact hinv i' j' (by omega) hle hne
      · simp only [hx5, hx4, hx3, hx2, hx1,
          Function.update_of_ne (show rW ≠ rI by decide),
          Function.update_of_ne (show rW ≠ rCond by decide)]
        exact hW
      · exact ⟨[], hloads, Nat.zero_le _, by simp⟩
      · intro d _ _
        simp only [hx5, hx4, hx3, hx2, hx1]
      · intro c hcCond _ hcI _ _ _ _ _ _ _
        simp only [hx5, hx4, hx3, hx2, hx1, Function.update_of_ne hcCond,
          Function.update_of_ne hcI]
      · rw [← hfin]
        exact runStepsAt_output_of_storeAddrsAt_eq_nil 5 s hstores
      · rw [← hfin]
        exact runStepsAt_input ramInstrAt2 _ _
  | succ k ih =>
      intro i hk s hpc hrun hI hN hOne hE hM hW hZero hinput hbd hinv
      have hilt : i < n := by omega
      have htri : triangular (k + 1) = triangular k + (k + 1) := rfl
      set x1 : RamState n w := { s with pc := 378, ctrl := Function.update s.ctrl rCond (if s.ctrl rI < s.ctrl rN then 1 else 0) } with hx1
      have hrun1 : x1.st = RamStatus.running := hrun
      have e1 : stepAt ramInstrAt2 s = x1 := by
        rw [hx1, stepAt_cmpLTC hrun (by rw [hpc]; rfl), hpc]
      have hc1 : x1.ctrl rCond = 1 := by
        rw [hx1]
        simp only [Function.update_self]
        rw [ite_eq_left (show s.ctrl rI < s.ctrl rN by rw [hI, hN]; exact hilt)]
      set x2 : RamState n w := { x1 with pc := 380 } with hx2
      have hrun2 : x2.st = RamStatus.running := hrun
      have e2 : stepAt ramInstrAt2 x1 = x2 := by
        rw [hx2, stepAt_jumpIfC hrun1 (by rw [hx1]; rfl),
          ite_eq_left (show x1.ctrl rCond ≠ 0 by rw [hc1]; decide)]
      set x3 : RamState n w := { x2 with pc := 381, ctrl := Function.update x2.ctrl rRowEnd (x2.ctrl rI) } with hx3
      have e3 : stepAt ramInstrAt2 x2 = x3 := by
        rw [hx3, stepAt_movC hrun2 (by rw [hx2]; rfl)]
      have hx3R : x3.ctrl rRowEnd = i := by
        rw [hx3]
        simp only [Function.update_self]
        have h2I : x2.ctrl rI = i := by
          simp only [hx2, hx1,
            Function.update_of_ne (show rI ≠ rCond by decide)]
          exact hI
        exact h2I
      have hx3I : x3.ctrl rI = i := by
        simp only [hx3, hx2, hx1,
          Function.update_of_ne (show rI ≠ rRowEnd by decide),
          Function.update_of_ne (show rI ≠ rCond by decide)]
        exact hI
      have hx3N : x3.ctrl rN = n := hN
      have hx3One : x3.ctrl rOne = 1 := hOne
      have hx3E : x3.ctrl rE = e := hE
      have hx3M : x3.ctrl rM = w - e := hM
      have hx3W : x3.ctrl rW = w := hW
      have hx3Zero : x3.data dZero = BitVec.ofNat w 0 := hZero
      have hb1 : CtrlBounded x1 := by
        rw [← e1]
        exact stepAt_ctrlBounded hbd hrun
      have hb2 : CtrlBounded x2 := by
        rw [← e2]
        exact stepAt_ctrlBounded hb1 hrun1
      have hb3 : CtrlBounded x3 := by
        rw [← e3]
        exact stepAt_ctrlBounded hb2 hrun2
      have hfin3 : runStepsAt ramInstrAt2 3 s = x3 := by
        rw [runStepsAt_succ, e1, runStepsAt_succ, e2, runStepsAt_succ, e3,
          runStepsAt_zero]
      have q1 : runStepsAt ramInstrAt2 1 s = x1 := e1
      have q2 : runStepsAt ramInstrAt2 2 s = x2 := by
        rw [runStepsAt_succ, e1]
        exact e2
      have hloads3 : loadAddrsAt ramInstrAt2 3 s = [] := by
        apply loadAddrsAt_eq_nil
        intro t ht d ca
        interval_cases t
        · show ramInstrAt2 s.pc ≠ .loadD d ca
          rw [hpc]
          intro hh; cases hh
        · rw [q1]
          intro hh; cases hh
        · rw [q2]
          intro hh; cases hh
      have hstores3 : storeAddrsAt ramInstrAt2 3 s = [] := by
        apply storeAddrsAt_eq_nil
        intro t ht ca ds
        interval_cases t
        · show ramInstrAt2 s.pc ≠ .storeD ca ds
          rw [hpc]
          intro hh; cases hh
        · rw [q1]
          intro hh; cases hh
        · rw [q2]
          intro hh; cases hh
      have hmin3 : ∀ q, q < 3 →
          (runStepsAt ramInstrAt2 q s).st = RamStatus.running := by
        intro q hq
        interval_cases q
        · exact hrun
        · rw [q1]
          exact hrun
        · rw [q2]
          exact hrun
      have hpc3 : ∀ q, q < 3 → (runStepsAt ramInstrAt2 q s).pc ≠ 71 := by
        intro q hq
        interval_cases q
        · show s.pc ≠ 71
          rw [hpc]; decide
        · rw [q1]; simp only [hx1]; decide
        · rw [q2]; simp only [hx2]; decide
      obtain ⟨steps1, y1, hsteps1, hy1fin, hdisj1, hy1st, hy1data, hy1ctrl,
        hy1bd, hy1stores, hy1out, hy1input, hy1min, hy1pc71⟩ :=
        ramOddCrossInner_correct hn hw he Q (k + 1) i i hilt hk x3 rfl hrun
          hx3I hx3R hx3N hx3One hx3E le_rfl hx3Zero hinput hb3
      have hx3M' : x3.ctrl rM = w - e := hx3M
      have hy1M : y1.ctrl rM = w - e :=
        (hy1ctrl rM (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)).trans hx3M'
      have hy1W : y1.ctrl rW = w :=
        (hy1ctrl rW (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)).trans hx3W
      have hy1Zero : y1.data dZero = BitVec.ofNat w 0 :=
        (hy1data dZero (by decide) (by decide)).trans hx3Zero
      cases hdisj1 with
      | inl hf =>
          obtain ⟨j'', hge, hjne, hodd, hminprev, hypc, hyI, hyR, hycell,
            hyloads⟩ := hf
          have hfinTot : runStepsAt ramInstrAt2 (3 + steps1) s = y1 := by
            rw [runStepsAt_add, hfin3]
            exact hy1fin
          have hstoresTot : storeAddrsAt ramInstrAt2 (3 + steps1) s = [] := by
            rw [storeAddrsAt_add, hfin3, hstores3, hy1stores]
            rfl
          refine ⟨3 + steps1, y1, by rw [htri]; omega, hfinTot,
            Or.inl ⟨⟨i, hilt⟩, j'', le_rfl, hge, hjne, hodd, ?_, hypc, hyI, hyR,
              hycell⟩, hy1st, hy1W, ?_, ?_, ?_, hy1bd, hstoresTot, ?_, ?_, ?_, ?_⟩
          · intro i'' jj hlt hle hne
            rcases hlt with h | h
            · exact hinv i'' jj h hle hne
            · obtain ⟨hrow, hcol⟩ := h
              have hrow' : i'' = ⟨i, hilt⟩ := Fin.eq_of_val_eq hrow
              subst hrow'
              exact hminprev jj hle hcol hne
          · refine ⟨(List.range' i (j''.val - i + 1)).filterMap
              (fun j' => if j' = i then none else some (triAddr n i j')), ?_, ?_, ?_⟩
            · rw [loadAddrsAt_add, hfin3, hloads3, hyloads]
              rfl
            · calc ((List.range' i (j''.val - i + 1)).filterMap
                    (fun j' => if j' = i then none else
                      some (triAddr n i j'))).length
                  ≤ (List.range' i (j''.val - i + 1)).length :=
                    List.length_filterMap_le _ _
                _ = j''.val - i + 1 := List.length_range'
                _ ≤ triangular (k + 1) := by
                    rw [htri]
                    have h1 : j''.val < n := j''.isLt
                    omega
            · intro x hx
              rw [List.mem_filterMap] at hx
              obtain ⟨j', hj'mem, hj'eq⟩ := hx
              rw [List.mem_range'] at hj'mem
              obtain ⟨t, ht, hjeq⟩ := hj'mem
              by_cases hji : j' = i
              · subst hji
                simp at hj'eq
              · simp [hji] at hj'eq
                refine ⟨⟨i, hilt⟩, ⟨j', by omega⟩, ?_⟩
                exact hj'eq.symm
          · intro d hdCell hdTmp
            have hseg : x3.data d = s.data d := by
              simp only [hx3, hx2, hx1]
            exact (hy1data d hdCell hdTmp).trans hseg
          · intro c hcCond hcR hcI hcLo hcHi hcDiff hcTmp hcTmp2 hcMid hcAddr
            have hseg : x3.ctrl c = s.ctrl c := by
              simp only [hx3, hx2, hx1, Function.update_of_ne hcCond,
                Function.update_of_ne hcR]
            exact (hy1ctrl c hcCond hcR hcLo hcHi hcDiff hcTmp hcTmp2 hcMid
              hcAddr).trans hseg
          · exact hy1out.trans (show x3.output = s.output from rfl)
          · rw [← hfinTot]
            exact runStepsAt_input ramInstrAt2 _ _
          · intro q hq
            by_cases hq3 : q < 3
            · exact hmin3 q hq3
            · rw [show q = 3 + (q - 3) by omega, runStepsAt_add, hfin3]
              exact hy1min (q - 3) (by omega)
          · intro q hq
            by_cases hq3 : q < 3
            · exact hpc3 q hq3
            · rw [show q = 3 + (q - 3) by omega, runStepsAt_add, hfin3]
              exact hy1pc71 (q - 3) (by omega)
      | inr hf =>
          obtain ⟨hypc, hyI, hyR, hminall, hyloads⟩ := hf
          -- NEXT ROW segment: `rI += 1`, jump back to the outer head.
          set z1 : RamState n w := { y1 with pc := 411, ctrl := Function.update y1.ctrl rI (y1.ctrl rI + y1.ctrl rOne) } with hz1
          have hrunZ1 : z1.st = RamStatus.running := hy1st
          have hy1N : y1.ctrl rN = n :=
            (hy1ctrl rN (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide)).trans hx3N
          have hy1One : y1.ctrl rOne = 1 :=
            (hy1ctrl rOne (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide)).trans hx3One
          have hy1E : y1.ctrl rE = e :=
            (hy1ctrl rE (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide)).trans hx3E
          have ez1 : stepAt ramInstrAt2 y1 = z1 := by
            rw [hz1, stepAt_addC hy1st (by rw [hypc]; rfl) (by
              rw [hyI, hy1One]
              have hn1 : i + 1 ≤ n := by omega
              exact lt_of_le_of_lt hn1 (n_lt_ctrlBound n w)), hypc]
          have hvZ1I : z1.ctrl rI = i + 1 := by
            rw [hz1]
            simp only [Function.update_self]
            rw [hyI, hy1One]
          set z2 : RamState n w := { z1 with pc := 377 } with hz2
          have ez2 : stepAt ramInstrAt2 z1 = z2 := by
            rw [hz2, stepAt_jump hrunZ1 (by rw [hz1]; rfl)]
          have hbZ1 : CtrlBounded z1 := by
            rw [← ez1]
            exact stepAt_ctrlBounded hy1bd hy1st
          have hbZ2 : CtrlBounded z2 := by
            rw [← ez2]
            exact stepAt_ctrlBounded hbZ1 hrunZ1
          have hfinZ : runStepsAt ramInstrAt2 2 y1 = z2 := by
            rw [runStepsAt_succ, ez1, runStepsAt_succ, ez2, runStepsAt_zero]
          have hz2run : z2.st = RamStatus.running := hy1st
          have hz2I : z2.ctrl rI = i + 1 := hvZ1I
          have hz2N : z2.ctrl rN = n := hy1N
          have hz2One : z2.ctrl rOne = 1 := hy1One
          have hz2E : z2.ctrl rE = e := hy1E
          have hz2M : z2.ctrl rM = w - e := hy1M
          have hz2W : z2.ctrl rW = w := hy1W
          have hz2Zero : z2.data dZero = BitVec.ofNat w 0 := hy1Zero
          have hz2input : z2.input = packedInput Q := hy1input.trans hinput
          have hloadsZ : loadAddrsAt ramInstrAt2 2 y1 = [] := by
            apply loadAddrsAt_eq_nil
            intro t ht d ca
            interval_cases t
            · show ramInstrAt2 y1.pc ≠ .loadD d ca
              rw [hypc]
              intro hh; cases hh
            · rw [show runStepsAt ramInstrAt2 1 y1 = z1 from ez1]
              intro hh; cases hh
          have hstoresZ : storeAddrsAt ramInstrAt2 2 y1 = [] := by
            apply storeAddrsAt_eq_nil
            intro t ht ca ds
            interval_cases t
            · show ramInstrAt2 y1.pc ≠ .storeD ca ds
              rw [hypc]
              intro hh; cases hh
            · rw [show runStepsAt ramInstrAt2 1 y1 = z1 from ez1]
              intro hh; cases hh
          have hminZ : ∀ q, q < 2 →
              (runStepsAt ramInstrAt2 q y1).st = RamStatus.running := by
            intro q hq
            interval_cases q
            · exact hy1st
            · rw [show runStepsAt ramInstrAt2 1 y1 = z1 from ez1]
              exact hy1st
          have hpcZ : ∀ q, q < 2 → (runStepsAt ramInstrAt2 q y1).pc ≠ 71 := by
            intro q hq
            interval_cases q
            · show y1.pc ≠ 71
              rw [hypc]; decide
            · rw [show runStepsAt ramInstrAt2 1 y1 = z1 from ez1]; simp only [hz1]; decide
          obtain ⟨steps2, y2, hsteps2, hy2fin, hydisj2, hy2st, hy2W, hy2loads,
            hy2data, hy2ctrl, hy2bd, hy2stores, hy2out, hy2input, hy2min, hy2pc71⟩ :=
            ih (i + 1) (by omega) z2 rfl hz2run hz2I hz2N hz2One hz2E hz2M
              hz2W hz2Zero hz2input hbZ2 (by
                intro i' j' hlt hle hne
                by_cases hrow : i'.val = i
                · have hrow' : i' = ⟨i, hilt⟩ := Fin.eq_of_val_eq hrow
                  subst hrow'
                  exact hminall j' hle hne
                · exact hinv i' j' (by omega) hle hne)
          obtain ⟨L2, hL2eq, hL2len, hL2mem⟩ := hy2loads
          have hfinTot : runStepsAt ramInstrAt2 (3 + steps1 + 2 + steps2) s = y2 := by
            rw [runStepsAt_add, runStepsAt_add, runStepsAt_add, hfin3, hy1fin,
              hfinZ]
            exact hy2fin
          have hstoresTot : storeAddrsAt ramInstrAt2
              (3 + steps1 + 2 + steps2) s = [] := by
            rw [storeAddrsAt_add, storeAddrsAt_add, storeAddrsAt_add,
              runStepsAt_add ramInstrAt2 (3 + steps1) 2 s,
              runStepsAt_add ramInstrAt2 3 steps1 s, hfin3, hy1fin, hfinZ,
              hstores3, hy1stores, hstoresZ, hy2stores]
            rfl
          have hloadsTot : loadAddrsAt ramInstrAt2 (3 + steps1 + 2 + steps2) s =
              (List.range' i (k + 1)).filterMap
                (fun j' => if j' = i then none else some (triAddr n i j')) ++ L2 := by
            rw [loadAddrsAt_add, loadAddrsAt_add, loadAddrsAt_add,
              runStepsAt_add ramInstrAt2 (3 + steps1) 2 s,
              runStepsAt_add ramInstrAt2 3 steps1 s, hfin3, hy1fin, hfinZ,
              hloads3, hyloads, hloadsZ, hL2eq]
            simp only [List.nil_append, List.append_nil]
          have hloadsComp : ∃ L, loadAddrsAt ramInstrAt2 (3 + steps1 + 2 + steps2) s = L ∧
              L.length ≤ triangular (k + 1) ∧
              ∀ x ∈ L, ∃ i' j' : Fin n, x = triAddr n i'.val j'.val := by
            refine ⟨(List.range' i (k + 1)).filterMap
              (fun j' => if j' = i then none else some (triAddr n i j')) ++ L2,
              hloadsTot, ?_, ?_⟩
            · rw [List.length_append, htri]
              have h1 : ((List.range' i (k + 1)).filterMap
                  (fun j' => if j' = i then none else
                    some (triAddr n i j'))).length ≤ k + 1 :=
                (List.length_filterMap_le _ _).trans_eq List.length_range'
              omega
            · intro x hx
              rw [List.mem_append] at hx
              rcases hx with hx | hx
              · rw [List.mem_filterMap] at hx
                obtain ⟨j', hj'mem, hj'eq⟩ := hx
                rw [List.mem_range'] at hj'mem
                obtain ⟨t, ht, hjeq⟩ := hj'mem
                by_cases hji : j' = i
                · subst hji
                  simp at hj'eq
                · simp [hji] at hj'eq
                  exact ⟨⟨i, hilt⟩, ⟨j', by omega⟩, hj'eq.symm⟩
              · exact hL2mem x hx
          have hdataComp : ∀ d, d ≠ dCell → d ≠ dTmp → y2.data d = s.data d := by
            intro d hdCell hdTmp
            have hsegZ : z2.data d = y1.data d := by
              simp only [hz2, hz1]
            have hseg3 : x3.data d = s.data d := by
              simp only [hx3, hx2, hx1]
            exact (hy2data d hdCell hdTmp).trans
              (hsegZ.trans ((hy1data d hdCell hdTmp).trans hseg3))
          have hctrlComp : ∀ c, c ≠ rCond → c ≠ rRowEnd → c ≠ rI →
              c ≠ rLo → c ≠ rHi → c ≠ rDiff → c ≠ rTmp → c ≠ rTmp2 →
              c ≠ rMid → c ≠ rAddr → y2.ctrl c = s.ctrl c := by
            intro c hcCond hcR hcI hcLo hcHi hcDiff hcTmp hcTmp2 hcMid hcAddr
            have hsegZ : z2.ctrl c = y1.ctrl c := by
              simp only [hz2, hz1, Function.update_of_ne hcI]
            have hseg3 : x3.ctrl c = s.ctrl c := by
              simp only [hx3, hx2, hx1, Function.update_of_ne hcCond,
                Function.update_of_ne hcR]
            exact (hy2ctrl c hcCond hcR hcI hcLo hcHi hcDiff hcTmp hcTmp2 hcMid
              hcAddr).trans (hsegZ.trans
              ((hy1ctrl c hcCond hcR hcLo hcHi hcDiff hcTmp hcTmp2 hcMid
                hcAddr).trans hseg3))
          have houtComp : y2.output = s.output :=
            hy2out.trans ((show z2.output = y1.output from rfl).trans
              (hy1out.trans (show x3.output = s.output from rfl)))
          have hminComp : ∀ q, q < 3 + steps1 + 2 + steps2 →
              (runStepsAt ramInstrAt2 q s).st = RamStatus.running := by
            intro q hq
            by_cases hq3 : q < 3
            · exact hmin3 q hq3
            · by_cases hq31 : q < 3 + steps1
              · rw [show q = 3 + (q - 3) by omega, runStepsAt_add, hfin3]
                exact hy1min (q - 3) (by omega)
              · by_cases hq312 : q < 3 + steps1 + 2
                · rw [show q = (3 + steps1) + (q - (3 + steps1)) by omega,
                    runStepsAt_add, runStepsAt_add, hfin3, hy1fin]
                  exact hminZ (q - (3 + steps1)) (by omega)
                · rw [show q = (3 + steps1 + 2) + (q - (3 + steps1 + 2)) by omega,
                    runStepsAt_add, runStepsAt_add, runStepsAt_add, hfin3,
                    hy1fin, hfinZ]
                  exact hy2min (q - (3 + steps1 + 2)) (by omega)
          have hpcComp : ∀ q, q < 3 + steps1 + 2 + steps2 →
              (runStepsAt ramInstrAt2 q s).pc ≠ 71 := by
            intro q hq
            by_cases hq3 : q < 3
            · exact hpc3 q hq3
            · by_cases hq31 : q < 3 + steps1
              · rw [show q = 3 + (q - 3) by omega, runStepsAt_add, hfin3]
                exact hy1pc71 (q - 3) (by omega)
              · by_cases hq312 : q < 3 + steps1 + 2
                · rw [show q = (3 + steps1) + (q - (3 + steps1)) by omega,
                    runStepsAt_add, runStepsAt_add, hfin3, hy1fin]
                  exact hpcZ (q - (3 + steps1)) (by omega)
                · rw [show q = (3 + steps1 + 2) + (q - (3 + steps1 + 2)) by omega,
                    runStepsAt_add, runStepsAt_add, runStepsAt_add, hfin3,
                    hy1fin, hfinZ]
                  exact hy2pc71 (q - (3 + steps1 + 2)) (by omega)
          cases hydisj2 with
          | inl hf2 =>
              obtain ⟨i', j', hge2, hle2, hne2, hodd2, hmin2, hypc2, hyI2, hyR2,
                hycell2⟩ := hf2
              refine ⟨3 + steps1 + 2 + steps2, y2, by rw [htri]; omega, hfinTot,
                Or.inl ⟨i', j', by omega, hle2, hne2, hodd2, hmin2, hypc2, hyI2,
                  hyR2, hycell2⟩, hy2st, hy2W, hloadsComp, hdataComp, hctrlComp,
                hy2bd, hstoresTot, houtComp, ?_, hminComp, hpcComp⟩
              rw [← hfinTot]
              exact runStepsAt_input ramInstrAt2 _ _
          | inr hf2 =>
              obtain ⟨hypc2, hyI2, hminall2⟩ := hf2
              refine ⟨3 + steps1 + 2 + steps2, y2, by rw [htri]; omega, hfinTot,
                Or.inr ⟨hypc2, hyI2, ?_⟩, hy2st, hy2W, hloadsComp, hdataComp,
                hctrlComp, hy2bd, hstoresTot, houtComp, ?_, hminComp, hpcComp⟩
              · intro i' j' hle hne
                by_cases heq : i'.val = i
                · have heq' : i' = ⟨i, hilt⟩ := Fin.eq_of_val_eq heq
                  subst heq'
                  exact hminall j' hle hne
                · exact hminall2 i' j' hle hne
              · rw [← hfinTot]
                exact runStepsAt_input ramInstrAt2 _ _

end Dyadic.RankOne
