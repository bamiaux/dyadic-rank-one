module

public import Dyadic.RankOne.RamEvalSquareRes1
public import Dyadic.RankOne.RamEvalOddPivot
public import Dyadic.RankOne.RamEvalOddOther
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

namespace Dyadic.RankOne

/-- Eval return (1198): trampoline truncates `dCell` to the active width,
then routes by `rCursor = rLo` (cross) and the caller bit in `dTmp`
(1 = diagonal, otherwise emission). -/
theorem ramEvalReturn_correct {n w e : ℕ} (_hw : 1 ≤ w) (he : e < w)
    (s : RamState n w)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 1198)
    (hE : s.ctrl rE = e) (hbd : CtrlBounded s) :
    ∃ (steps : ℕ) (y : RamState n w), steps ≤ 8 ∧
      runStepsAt solverInstrAt steps s = y ∧
      ((s.ctrl rCursor ≠ s.ctrl rLo ∧ y.pc = 847) ∨
        (s.ctrl rCursor = s.ctrl rLo ∧ s.data dTmp = 1 ∧ y.pc = 872) ∨
        (s.ctrl rCursor = s.ctrl rLo ∧ s.data dTmp ≠ 1 ∧ y.pc = 911)) ∧
      y.st = RamStatus.running ∧
      y.data dCell = (s.data dCell <<< e) >>> e ∧
      (∀ d : Fin 8, d ≠ dCell → d ≠ dOut → y.data d = s.data d) ∧
      (∀ c : Fin 16, c ≠ rCond → y.ctrl c = s.ctrl c) ∧
      loadAddrsAt solverInstrAt steps s = [] ∧
      storeAddrsAt solverInstrAt steps s = [] ∧ y.input = s.input ∧
      y.output = s.output ∧ CtrlBounded y ∧
      (∀ q, q < steps →
        (runStepsAt solverInstrAt q s).st = RamStatus.running) ∧
      (∀ q, q < steps → (runStepsAt solverInstrAt q s).pc ≠ 71) ∧
      (∀ q, q < steps → (runStepsAt solverInstrAt q s).pc < 2048) ∧
      newtonEntriesAt solverInstrAt steps s = 0 ∧
      (∀ q, q < steps → (runStepsAt solverInstrAt q s).pc ≠ 896) ∧
      (∀ q, q < steps → (runStepsAt solverInstrAt q s).pc ≠ 918) := by
  let k := if s.ctrl rCursor = s.ctrl rLo then (if s.data dTmp = 1 then 7 else 8) else 5
  let y := runStepsAt solverInstrAt k s
  have one : BitVec.ofNat w 1 = (1 : BitVec w) := rfl
  have f1198 : solverInstrAt 1198 = .shlD dCell dCell rE := rfl
  have f1199 : solverInstrAt 1199 = .shrD dCell dCell rE := rfl
  have f1200 : solverInstrAt 1200 = .cmpEQC rCond rCursor rLo := rfl
  have f1201 : solverInstrAt 1201 = .jumpIfC rCond 1203 := rfl
  have f1202 : solverInstrAt 1202 = .jump 847 := rfl
  have f1203 : solverInstrAt 1203 = .constD dOut 1 := rfl
  have f1204 : solverInstrAt 1204 = .eqD rCond dTmp dOut := rfl
  have f1205 : solverInstrAt 1205 = .jumpIfC rCond 872 := rfl
  have f1206 : solverInstrAt 1206 = .jump 911 := rfl
  have cert : k ≤ 8 ∧
      ((s.ctrl rCursor ≠ s.ctrl rLo ∧ y.pc = 847) ∨
        (s.ctrl rCursor = s.ctrl rLo ∧ s.data dTmp = 1 ∧ y.pc = 872) ∨
        (s.ctrl rCursor = s.ctrl rLo ∧ s.data dTmp ≠ 1 ∧ y.pc = 911)) ∧
      y.st = RamStatus.running ∧
      y.data dCell = (s.data dCell <<< e) >>> e ∧
      (∀ d : Fin 8, d ≠ dCell → d ≠ dOut → y.data d = s.data d) ∧
      (∀ c : Fin 16, c ≠ rCond → y.ctrl c = s.ctrl c) ∧
      loadAddrsAt solverInstrAt k s = [] ∧ storeAddrsAt solverInstrAt k s = [] ∧
      ReadPrefix solverInstrAt (fun _ p => 918 < p ∧ p < 2048) k s := by
    by_cases hcur : s.ctrl rCursor = s.ctrl rLo <;> by_cases htmp : s.data dTmp = 1 <;>
      simp +decide only [runStepsAt, loadAddrsAt, storeAddrsAt, ReadPrefix, stepAt, ramNextPc,
      Function.update_apply, Nat.reduceAdd, ↓reduceIte, List.nil_append, true_and, and_true,
      hrun, hpc, f1198, f1199, f1200, f1201, f1202, f1203, f1204, f1205, f1206, k, y, he, hE, hcur, htmp, one, or_false, or_true, and_false]
    all_goals simp_all
  obtain ⟨bound,ret,st,cell,d,c,loads,stores,p⟩ := cert
  have hi (q) (hq : q < k) := (p.atStep q hq).1
  have path : EvalPath s y k [] :=
    ⟨rfl,loads,stores,fun q hq => by have := hi q hq; omega,fun q hq => (p.atStep q hq).2⟩
  exact ⟨k,y,bound,rfl,ret,st,cell,d,c,loads,stores,path.input,path.output,path.bd hbd,
    path.running st,path.ne,path.lt,path.count,fun q hq => by have := hi q hq; omega,
    fun q hq => (hi q hq).ne'⟩

/-- Zero-branch evaluation (918): decode, load center coordinate through the
center segment, scale by the pivot inverse. -/
theorem ramEvalZero_correct {n w e : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w) (he : e < w)
    (Q : FormalQuadraticForm n w) (piv k : Fin n) (aInv : Rw (w - e))
    (s : RamState n w)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 918)
    (hDiff : s.ctrl rDiff = 1) (hW : s.ctrl rW = piv.val)
    (hM : s.ctrl rM = w - e) (hN : s.ctrl rN = n) (hOne : s.ctrl rOne = 1)
    (hE : s.ctrl rE = e) (hCur : s.ctrl rCursor = k.val)
    (hdAcc : s.data dAcc = enc w aInv)
    (hinput : s.input = packedInput Q) (hbd : CtrlBounded s) :
    ∃ (steps : ℕ) (y : RamState n w), steps ≤ 80 ∧
      runStepsAt solverInstrAt steps s = y ∧ y.pc = 1198 ∧
      y.st = RamStatus.running ∧
      truncBV w (w - e) (y.data dX) =
        enc w (evalLM (activeFormAt Q e he.le) (.diagonalZero piv aInv) k).1 ∧
      truncBV w (w - e) (y.data dCell) =
        enc w (evalLM (activeFormAt Q e he.le) (.diagonalZero piv aInv) k).2 ∧
      loadAddrsAt solverInstrAt steps s = [triAddr n piv.val k.val] ∧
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
  have hm1 : 1 ≤ w - e := by omega
  have hm2le : w - e ≤ w := by omega
  obtain ⟨u,pre,st,pc,hd,hi,hb,data,ctrl⟩ : ∃ u : RamState n w,
      EvalPath s u 9 [] ∧ u.st = .running ∧ u.pc = 1207 ∧ u.ctrl rDiff = 1 ∧
      u.ctrl rI = s.ctrl rW ∧ u.ctrl rRowEnd = s.ctrl rCursor ∧ u.data = s.data ∧
      (∀ c, c ≠ rCond → c ≠ rTmp2 → c ≠ rI → c ≠ rRowEnd → u.ctrl c = s.ctrl c) := by
    have f918 : solverInstrAt 918 = .constC rTmp2 2 := rfl
    have f919 : solverInstrAt 919 = .cmpLTC rCond rDiff rTmp2 := rfl
    have f920 : solverInstrAt 920 = .jumpIfC rCond 926 := rfl
    have f926 : solverInstrAt 926 = .cmpLTC rCond rDiff rOne := rfl
    have f927 : solverInstrAt 927 = .jumpIfC rCond 934 := rfl
    have f928 : solverInstrAt 928 = .movC rI rW := rfl
    have f929 : solverInstrAt 929 = .movC rRowEnd rCursor := rfl
    have f930 : solverInstrAt 930 = .constC rDiff 1 := rfl
    have f931 : solverInstrAt 931 = .jump 1207 := rfl
    refine ⟨_,EvalPath.localRun ?_ ?_ ?_,?_⟩ <;>
      simp +decide only [runStepsAt, loadAddrsAt, storeAddrsAt, ReadPrefix, stepAt, ramNextPc,
      Function.update_apply, Nat.reduceAdd, ↓reduceIte, List.nil_append, true_and, and_true,
      hrun, hpc, f918, f919, f920, f926, f927, f928, f929, f930, f931, hOne, hDiff,
      show 1 < ctrlBound n w by have := le_512_ctrlBound n w; omega,
      show 2 < ctrlBound n w by have := le_512_ctrlBound n w; omega]
    intro c h1 h2 h3 h4
    by_cases h : c = rDiff <;> simp_all
  obtain ⟨stepsCtr,wCtr,hleCtr,hfinCtr,hpcCtr,hstCtr,hcellCtr,hloadsCtr,hdataCtr,hctrlCtr,
      hstoresCtr,_,_,_,_,hpc71Ctr,hpc2048Ctr,_⟩ :=
    ramCenterSeg_correct hn hw he Q 1 (w-e) piv.val u st pc (Or.inl rfl) hd (hi.trans hW)
      (hb.trans hCur) (by rw [ctrl rN (by decide) (by decide) (by decide) (by decide),hN])
      (by rw [ctrl rOne (by decide) (by decide) (by decide) (by decide),hOne])
      (by rw [ctrl rE (by decide) (by decide) (by decide) (by decide),hE])
      (by rw [ctrl rM (by decide) (by decide) (by decide) (by decide),hM])
      (by rw [ctrl rW (by decide) (by decide) (by decide) (by decide),hW])
      (fun _ _ => by omega) (by simp) (by simp) (pre.input.trans hinput) (pre.bd hbd)
  have mid : EvalPath u wCtr stepsCtr [triAddr n piv.val k.val] :=
    ⟨hfinCtr,hloadsCtr,hstoresCtr,hpc71Ctr,hpc2048Ctr⟩
  have hpcCtr' : wCtr.pc = 932 := by
    rcases hpcCtr with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> first | exact absurd h1 (by decide) | exact h2
  have hvCellCtr : truncBV w (w - e) (wCtr.data dCell) =
      enc w (centerCoordinate (activeFormAt Q e he.le) piv k) := by
    rw [hcellCtr]
    by_cases hik : piv = k
    · rw [ite_eq_left hik]
      unfold centerCoordinate
      rw [ite_eq_left (Eq.symm hik), hik]
      exact truncBV_enc_id hm1 hm2le _
    · rw [ite_eq_right hik, ite_eq_left rfl]
      unfold centerCoordinate
      rw [ite_eq_right (fun h => hik (Eq.symm h))]
      by_cases hm1' : 1 < w - e
      · rw [ite_eq_left hm1']
        exact truncBV_shr_one_enc hm1 hm2le _
      · rw [ite_eq_right hm1']
        have hm1eq : w - e = 1 := by omega
        have h2 : (2 : ℕ) ^ (w - e) = 2 := by rw [hm1eq]; norm_num
        have hv1 : (activeFormAt Q e he.le s(piv, k)).val < 2 := by
          have h := ZMod.val_lt (activeFormAt Q e he.le s(piv, k))
          omega
        apply BitVec.eq_of_toNat_eq
        unfold half
        simp only [truncBV_toNat hm1 hm2le, enc_toNat hm2le, ZMod.val_natCast, h2]
        show (0 : ℕ) % 2 = ((activeFormAt Q e he.le s(piv, k)).val / 2) % 2
        omega
  have hvAccCtr : truncBV w (w - e) (wCtr.data dAcc) = enc w aInv := by
    rw [hdataCtr dAcc (by decide)]
    rw [data]
    rw [hdAcc]
    exact truncBV_enc_id hm1 hm2le aInv

  have f932 : solverInstrAt 932 = .mulD dX dCell dAcc := rfl
  have f933 : solverInstrAt 933 = .jump 1198 := rfl
  obtain ⟨y,post,py,sy,dy,cy⟩ : ∃ y : RamState n w, EvalPath wCtr y 2 [] ∧
      y.pc = 1198 ∧ y.st = .running ∧
      y.data = Function.update wCtr.data dX (wCtr.data dCell * wCtr.data dAcc) ∧
      y.ctrl = wCtr.ctrl := by
    refine ⟨_,EvalPath.localRun ?_ ?_ ?_,?_⟩ <;>
      simp +decide only [runStepsAt,loadAddrsAt,storeAddrsAt,ReadPrefix,stepAt,ramNextPc,
        hstCtr,hpcCtr',f932,f933,↓reduceIte,Nat.reduceAdd,List.nil_append,and_true]
  have path := (pre.join mid).join post
  refine ⟨_,y,show 9 + stepsCtr + 2 ≤ 80 by omega,path.run,py,sy,?_,?_,path.loads,?_,?_,
    path.stores,path.input,path.output,path.bd hbd,path.running sy,path.ne,path.lt,path.count⟩
  · dsimp only [evalLM]
    rw [dy,Function.update_self,truncBV_mul_congr hm1 hm2le,hvCellCtr,hvAccCtr,
      truncBV_enc_mul hm1 hm2le]
    apply BitVec.eq_of_toNat_eq
    rw [enc_toNat hm2le, enc_toNat hm2le, ZMod.val_mul, ZMod.val_mul, Nat.mul_comm]
  · rw [dy,Function.update_of_ne (show dCell ≠ dX by decide)]
    exact hvCellCtr
  · intro d dx dc _
    rw [dy,Function.update_of_ne dx,hdataCtr d dc,data]
  · intro c a b d f g i j k
    rw [cy,hctrlCtr c a b d f g i,ctrl c a f j k]

end Dyadic.RankOne
