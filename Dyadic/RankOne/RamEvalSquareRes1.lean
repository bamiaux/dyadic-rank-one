module

public import Dyadic.RankOne.RamEvalBase
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

namespace Dyadic.RankOne

set_option maxRecDepth 8192 in
theorem truncBV_shr_enc_exactDivPowTwo {w m t : ℕ} (hm1 : 1 ≤ m) (hmw : m ≤ w)
    (ht : t ≤ m) (x : ZMod (2 ^ m)) :
    truncBV w m (enc w x >>> t) = enc w (exactDivPowTwo ht x) := by
  apply BitVec.eq_of_toNat_eq
  have hvdiv : x.val / 2 ^ t < 2 ^ (m - t) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity : 0 < 2 ^ t)]
    calc x.val < 2 ^ m := ZMod.val_lt x
      _ = 2 ^ (m - t) * 2 ^ t := by rw [← pow_add]; congr 1; omega
  rw [truncBV_toNat hm1 hmw, BitVec.toNat_ushiftRight, enc_toNat hmw,
    enc_toNat (by omega : m - t ≤ w)]
  unfold exactDivPowTwo
  rw [ZMod.val_natCast, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (lt_of_lt_of_le hvdiv (Nat.pow_le_pow_right (by norm_num) (by omega : m - t ≤ m))),
    Nat.mod_eq_of_lt hvdiv]

set_option maxRecDepth 8192 in
theorem truncBV_shl_shr_enc_scale_repr {w m s r : ℕ} (hm1 : 1 ≤ m) (hmw : m ≤ w)
    (h2s : s + s ≤ m) (hres : m - (s + s) = r) (x : ZMod (2 ^ m)) :
    truncBV w m ((enc w x >>> (s + s)) <<< s) =
      enc w (scaleLift (by omega : s ≤ m)
        (reprLift (by omega : m - (s + s) ≤ m - s) (exactDivPowTwo h2s x))) := by
  apply BitVec.eq_of_toNat_eq
  have hT2 : (exactDivPowTwo h2s x).val < 2 ^ r := by
    unfold exactDivPowTwo
    rw [ZMod.val_natCast, hres]
    exact Nat.mod_lt _ (by positivity)
  have hTval : (exactDivPowTwo h2s x).val = x.val / 2 ^ (s + s) := by
    unfold exactDivPowTwo
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by
      rw [Nat.div_lt_iff_lt_mul (by positivity : 0 < 2 ^ (s + s))]
      calc x.val < 2 ^ m := ZMod.val_lt x
        _ = 2 ^ (m - (s + s)) * 2 ^ (s + s) := by rw [← pow_add]; congr 1; omega)]
  have hlt : (exactDivPowTwo h2s x).val * 2 ^ s < 2 ^ m := by
    calc (exactDivPowTwo h2s x).val * 2 ^ s < 2 ^ r * 2 ^ s :=
        Nat.mul_lt_mul_of_pos_right hT2 (by positivity)
      _ = 2 ^ (r + s) := by rw [pow_add]
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hlt' : 2 ^ s * (exactDivPowTwo h2s x).val < 2 ^ m := by
    rw [Nat.mul_comm]; exact hlt
  have hzval : (scaleLift (by omega : s ≤ m)
        (reprLift (by omega : m - (s + s) ≤ m - s) (exactDivPowTwo h2s x))).val =
      (2 ^ s * (exactDivPowTwo h2s x).val) % 2 ^ m := by
    have hTlt : (exactDivPowTwo h2s x).val < 2 ^ (m - s) :=
      lt_of_lt_of_le hT2 (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hrepr : (reprLift (by omega : m - (s + s) ≤ m - s)
        (exactDivPowTwo h2s x)).val = (exactDivPowTwo h2s x).val := by
      unfold reprLift
      exact ZMod.val_natCast_of_lt hTlt
    have hpow : (2 ^ s : Rw m) = ((2 ^ s : ℕ) : Rw m) := by norm_num
    rw [scaleLift_apply, hrepr, hpow, ← Nat.cast_mul, ZMod.val_natCast]
  simp only [truncBV_toNat hm1 hmw, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
    enc_toNat hmw, hzval, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hmw), Nat.mod_eq_of_lt hlt', ← hTval,
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt hlt, Nat.mul_comm]

-- rW and rDiff are scratch registers until the last block restores them.
private structure ResFrame {n w : ℕ} (x y : RamState n w) : Prop where
  data : ∀ d, d ≠ dX → d ≠ dCell → d ≠ dOut → y.data d = x.data d
  ctrl : ∀ c, c ≠ rCond → c ≠ rHi → c ≠ rTmp → c ≠ rTmp2 → c ≠ rMid →
    c ≠ rAddr → c ≠ rI → c ≠ rRowEnd → c ≠ rW → c ≠ rDiff → y.ctrl c = x.ctrl c

variable {n w : ℕ}

private theorem ResFrame.join {x y z : RamState n w} (p : ResFrame x y) (q : ResFrame y z) :
    ResFrame x z :=
  ⟨fun d a b c => (q.data d a b c).trans (p.data d a b c),
   fun r a b c d e f g h i j =>
     (q.ctrl r a b c d e f g h i j).trans (p.ctrl r a b c d e f g h i j)⟩

private theorem ResFrame.keep {x y : RamState n w} (p : ResFrame x y) (c : Fin 16)
    (h : c ∉ [rCond,rHi,rTmp,rTmp2,rMid,rAddr,rI,rRowEnd,rW,rDiff]) : y.ctrl c = x.ctrl c := by
  apply p.ctrl <;> intro eq <;> subst c <;> simp at h

private theorem resEntry (x : RamState n w) (pc : x.pc = 918) (st : x.st = .running)
    {a : ℕ} (ha : a+a < w)
    (diff : x.ctrl rDiff = 2*a+3) (one : x.ctrl rOne = 1) :
    ∃ y, EvalPath x y 11 [] ∧ y.pc = 1042 ∧ y.st = .running ∧
      y.ctrl rI = x.ctrl rW ∧ y.ctrl rRowEnd = x.ctrl rW ∧
      y.ctrl rW = x.ctrl rW ∧ y.ctrl rDiff = 2*a+3 ∧ y.data = x.data ∧ ResFrame x y := by
  have shr : (2*a+3) >>> 1 = a+1 := by rw [Nat.shiftRight_eq_div_pow]; norm_num; omega
  have inc : a+1+(a+1) < ctrlBound n w := lt_ctrlBound_of_le_two_mul (by omega)
  have ne : 2*a+3 ≠ a+1+(a+1) := by omega
  have lt : ¬2*a+3 < 2 := by omega
  have b1 : 1 < ctrlBound n w := by have := le_512_ctrlBound n w; omega
  have b2 : 2 < ctrlBound n w := by have := le_512_ctrlBound n w; omega
  have f918 : solverInstrAt 918 = .constC rTmp2 2 := rfl
  have f919 : solverInstrAt 919 = .cmpLTC rCond rDiff rTmp2 := rfl
  have f920 : solverInstrAt 920 = .jumpIfC rCond 926 := rfl
  have f921 : solverInstrAt 921 = .shrC rMid rDiff rOne := rfl
  have f922 : solverInstrAt 922 = .addC rMid rMid rMid := rfl
  have f923 : solverInstrAt 923 = .cmpEQC rCond rDiff rMid := rfl
  have f924 : solverInstrAt 924 = .jumpIfC rCond 1108 := rfl
  have f925 : solverInstrAt 925 = .jump 1039 := rfl
  have f1039 : solverInstrAt 1039 = .constC rOne 1 := rfl
  have f1040 : solverInstrAt 1040 = .movC rI rW := rfl
  have f1041 : solverInstrAt 1041 = .movC rRowEnd rW := rfl
  refine ⟨_,EvalPath.localRun ?_ ?_ ?_,?_⟩ <;>
    simp +decide only [runStepsAt,loadAddrsAt,storeAddrsAt,ReadPrefix,stepAt,ramNextPc,
      Function.update_apply,Nat.reduceAdd,↓reduceIte,List.nil_append,true_and,and_true,
      pc,st,f918,f919,f920,f921,f922,f923,f924,f925,f1039,f1040,f1041,one,diff,shr,inc,ne,lt,b1,b2]
  exact ⟨fun _ _ _ _ => rfl,fun c h _ _ t m _ i j _ _ => by
    by_cases e : c = rOne
    · subst c; simp +decide [one]
    simp [e,h,t,m,i,j]⟩

private theorem resNext (x : RamState n w) (pc : x.pc = 1059) (st : x.st = .running) :
    ∃ y, EvalPath x y 3 [] ∧ y.pc = 1062 ∧ y.st = .running ∧
      y.ctrl rI = x.ctrl rCursor ∧ y.ctrl rRowEnd = x.ctrl rCursor ∧
      y.ctrl rW = x.ctrl rW ∧ y.ctrl rDiff = x.ctrl rDiff ∧ y.data dX = x.data dCell ∧ ResFrame x y := by
  have f1059 : solverInstrAt 1059 = .movD dX dCell := rfl
  have f1060 : solverInstrAt 1060 = .movC rI rCursor := rfl
  have f1061 : solverInstrAt 1061 = .movC rRowEnd rCursor := rfl
  refine ⟨_,EvalPath.localRun ?_ ?_ ?_,?_⟩ <;>
    simp +decide only [runStepsAt,loadAddrsAt,storeAddrsAt,ReadPrefix,stepAt,ramNextPc,
      Function.update_apply,Nat.reduceAdd,↓reduceIte,List.nil_append,true_and,and_true,
      pc,st,f1059,f1060,f1061]
  exact ⟨fun d a _ _ => by simp [a],fun c _ _ _ _ _ _ i j _ _ => by simp [i,j]⟩

private theorem resProd (x : RamState n w) (pc : x.pc = 1079) (st : x.st = .running)
    {a : ℕ} (diff : x.ctrl rDiff = 2*a+3) (one : x.ctrl rOne = 1) :
    ∃ y, EvalPath x y 8 [] ∧ y.pc = 1207 ∧ y.st = .running ∧
      y.ctrl rI = x.ctrl rW ∧ y.ctrl rRowEnd = x.ctrl rCursor ∧
      y.ctrl rW = a+1 ∧ y.ctrl rDiff = 5 ∧ y.data dX = x.data dCell * x.data dX ∧ ResFrame x y := by
  have shr : (2*a+3) >>> 1 = a+1 := by rw [Nat.shiftRight_eq_div_pow]; norm_num; omega
  have b5 : 5 < ctrlBound n w := by have := le_512_ctrlBound n w; omega
  have f1079 : solverInstrAt 1079 = .mulD dCell dCell dX := rfl
  have f1080 : solverInstrAt 1080 = .movD dX dCell := rfl
  have f1081 : solverInstrAt 1081 = .movC rTmp2 rW := rfl
  have f1082 : solverInstrAt 1082 = .shrC rW rDiff rOne := rfl
  have f1083 : solverInstrAt 1083 = .constC rDiff 5 := rfl
  have f1084 : solverInstrAt 1084 = .movC rI rTmp2 := rfl
  have f1085 : solverInstrAt 1085 = .movC rRowEnd rCursor := rfl
  have f1086 : solverInstrAt 1086 = .jump 1207 := rfl
  refine ⟨_,EvalPath.localRun ?_ ?_ ?_,?_⟩ <;>
    simp +decide only [runStepsAt,loadAddrsAt,storeAddrsAt,ReadPrefix,stepAt,ramNextPc,
      Function.update_apply,Nat.reduceAdd,↓reduceIte,List.nil_append,true_and,and_true,
      pc,st,f1079,f1080,f1081,f1082,f1083,f1084,f1085,f1086,one,diff,shr,b5]
  exact ⟨fun d a b _ => by simp [a,b],fun c _ _ _ t _ _ i j u v => by simp [t,i,j,u,v]⟩

private theorem resScale (x : RamState n w) (pc : x.pc = 1087) (st : x.st = .running)
    {a e : ℕ} (ha : a+a < w) (he : e < w)
    (hw : x.ctrl rW = a+1) (one : x.ctrl rOne = 1) (ee : x.ctrl rE = e) :
    ∃ y, EvalPath x y 14 [] ∧ y.pc = 1207 ∧ y.st = .running ∧
      y.ctrl rI = x.ctrl rI ∧ y.ctrl rRowEnd = x.ctrl rCursor ∧
      y.ctrl rW = a+1 ∧ y.ctrl rDiff = 6 ∧
      y.data dX = ((((x.data dCell * x.data dCell - x.data dX) <<< e) >>> e) >>> (a+a)) <<< a ∧ ResFrame x y := by
  have sub : a+1-1 = a := by omega
  have ok : a+a < ctrlBound n w := lt_ctrlBound_of_le_two_mul (by omega)
  have ok2 : a+1 < ctrlBound n w := lt_ctrlBound_of_le_two_mul (by omega)
  have lt : a < w := by omega
  have b6 : 6 < ctrlBound n w := by have := le_512_ctrlBound n w; omega
  have f1087 : solverInstrAt 1087 = .subC rDiff rW rOne := rfl
  have f1088 : solverInstrAt 1088 = .mulD dCell dCell dCell := rfl
  have f1089 : solverInstrAt 1089 = .subD dCell dCell dX := rfl
  have f1090 : solverInstrAt 1090 = .shlD dCell dCell rE := rfl
  have f1091 : solverInstrAt 1091 = .shrD dCell dCell rE := rfl
  have f1092 : solverInstrAt 1092 = .addC rTmp2 rDiff rDiff := rfl
  have f1093 : solverInstrAt 1093 = .shrD dCell dCell rTmp2 := rfl
  have f1094 : solverInstrAt 1094 = .shlD dCell dCell rDiff := rfl
  have f1095 : solverInstrAt 1095 = .movC rTmp2 rI := rfl
  have f1096 : solverInstrAt 1096 = .addC rW rDiff rOne := rfl
  have f1097 : solverInstrAt 1097 = .constC rDiff 6 := rfl
  have f1098 : solverInstrAt 1098 = .movD dX dCell := rfl
  have f1099 : solverInstrAt 1099 = .movC rRowEnd rCursor := rfl
  have f1100 : solverInstrAt 1100 = .jump 1207 := rfl
  refine ⟨_,EvalPath.localRun ?_ ?_ ?_,?_⟩ <;>
    simp +decide only [runStepsAt,loadAddrsAt,storeAddrsAt,ReadPrefix,stepAt,ramNextPc,
      Function.update_apply,Nat.reduceAdd,↓reduceIte,List.nil_append,true_and,and_true,
      pc,st,f1087,f1088,f1089,f1090,f1091,f1092,f1093,f1094,f1095,f1096,f1097,f1098,f1099,f1100,hw,one,ee,he,ha,sub,ok,ok2,lt,b6,Nat.le_add_left]
  exact ⟨fun d a b _ => by simp [a,b],fun c _ _ _ t _ _ _ j u v => by simp [t,j,u,v]⟩

private theorem resFinish (x : RamState n w) (pc : x.pc = 1101) (st : x.st = .running)
    {a : ℕ} (ha : a+a < w) (hw : x.ctrl rW = a+1) (one : x.ctrl rOne = 1) :
    ∃ y, EvalPath x y 7 [] ∧ y.pc = 1198 ∧ y.st = .running ∧
      y.ctrl rW = x.ctrl rI ∧ y.ctrl rDiff = 2*a+3 ∧
      y.data dX = (x.data dCell + x.data dX) * x.data dAcc ∧ y.data dCell = x.data dCell - x.data dX ∧ ResFrame x y := by
  have ok : a+1+(a+1) < ctrlBound n w := lt_ctrlBound_of_le_two_mul (by omega)
  have ok2 : a+1+(a+1)+1 < ctrlBound n w := lt_ctrlBound_of_le_two_mul (by omega)
  have f1101 : solverInstrAt 1101 = .addC rDiff rW rW := rfl
  have f1102 : solverInstrAt 1102 = .movC rW rI := rfl
  have f1103 : solverInstrAt 1103 = .addD dOut dCell dX := rfl
  have f1104 : solverInstrAt 1104 = .subD dCell dCell dX := rfl
  have f1105 : solverInstrAt 1105 = .mulD dX dOut dAcc := rfl
  have f1106 : solverInstrAt 1106 = .addC rDiff rDiff rOne := rfl
  have f1107 : solverInstrAt 1107 = .jump 1198 := rfl
  refine ⟨_,EvalPath.localRun ?_ ?_ ?_,?_⟩ <;>
    simp +decide only [runStepsAt,loadAddrsAt,storeAddrsAt,ReadPrefix,stepAt,ramNextPc,
      Function.update_apply,Nat.reduceAdd,↓reduceIte,List.nil_append,true_and,and_true,
      pc,st,f1101,f1102,f1103,f1104,f1105,f1106,f1107,hw,one,ok,ok2]
  exact ⟨by omega,fun d a b c => by simp [a,b,c],fun c _ _ _ _ _ _ _ _ u v => by simp [u,v]⟩

private theorem resRead {e : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w) (he : e < w)
    (Q : FormalQuadraticForm n w) (a : Fin n) (x : RamState n w)
    (st : x.st = .running) (p : ℕ) (pc : x.pc = p) (site : p = 1042 ∨ p = 1062)
    (hi : x.ctrl rI = a.val) (hj : x.ctrl rRowEnd = a.val) (hN : x.ctrl rN = n)
    (one : x.ctrl rOne = 1) (hE : x.ctrl rE = e)
    (input : x.input = packedInput Q) (bd : CtrlBounded x) :
    ∃ k y, k ≤ 15 ∧ EvalPath x y k [triAddr n a.val a.val] ∧
      y.pc = p+17 ∧ y.st = .running ∧ y.ctrl rW = x.ctrl rW ∧ y.ctrl rDiff = x.ctrl rDiff ∧
      y.data dCell = enc w (activeFormAt Q e he.le s(a,a)) ∧ y.data dX = x.data dX ∧
      ResFrame x y := by
  rcases site with rfl|rfl <;> first
    | have raw := ramLoadActPpRes1_correct hn hw he Q x st pc hi hj hN one hE input bd
    | have raw := ramLoadActPaa_correct hn hw he Q x st pc hi hj hN one hE input bd
  all_goals
    obtain ⟨k,y,hk,run,py,sy,cell,_,loads,d,c,stores,_,_,_,_,ne,lt,_⟩ := raw
    exact ⟨k,y,hk,⟨run,loads,stores,ne,lt⟩,py,sy,c rW (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      c rDiff (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),cell,d _ (by decide),
      fun i _ h _ => d i h,fun i a b d e f g _ _ _ _ => c i a b d e f g⟩

private theorem resCenter {e s0 : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w) (he : e < w)
    (hres1 : w-e-(s0+s0) = 1) (Q : FormalQuadraticForm n w) (piv k : Fin n)
    (x : RamState n w) (st : x.st = .running) (pc : x.pc = 1207)
    (tag : ℕ) (ht : tag = 5 ∨ tag = 6) (diff : x.ctrl rDiff = tag)
    (hi : x.ctrl rI = piv.val) (hj : x.ctrl rRowEnd = k.val) (hN : x.ctrl rN = n)
    (one : x.ctrl rOne = 1) (hE : x.ctrl rE = e) (hw' : x.ctrl rW = s0+1)
    {mm : ℕ} (hm : x.ctrl rM = mm)
    (input : x.input = packedInput Q) (bd : CtrlBounded x) :
    ∃ l y, l ≤ 60 ∧ EvalPath x y l [triAddr n piv.val k.val] ∧
      y.pc = (if tag = 5 then 1087 else 1101) ∧ y.st = .running ∧
      y.ctrl rI = piv.val ∧ y.ctrl rW = s0+1 ∧ y.data dX = x.data dX ∧
      truncBV w (w-e) (y.data dCell) = enc w (centerCoordinate (activeFormAt Q e he.le) piv k) ∧
      ResFrame x y := by
  obtain ⟨l,y,hl,run,ret,sy,cell,loads,d,c,stores,_,_,_,_,ne,lt,_⟩ :=
    ramCenterSeg_correct hn hw he Q tag mm (s0+1) x st pc (by omega)
      diff hi hj hN one hE hm hw' (by omega) (by omega) (by omega) input bd
  refine ⟨l,y,hl,⟨run,loads,stores,ne,lt⟩,by split <;> omega,sy,
    (c rI (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hi,(c rW (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hw',
    d _ (by decide),?_,fun i _ h _ => d i h,fun i a b d e f g _ _ _ _ => c i a b d e f g⟩
  have hm1 : 1 ≤ w-e := by omega
  have hm2le := Nat.sub_le w e
  rw [cell]
  by_cases hik : piv = k
  · rw [ite_eq_left hik]
    unfold centerCoordinate
    rw [ite_eq_left (Eq.symm hik), show s(piv, k) = s(piv, piv) from by rw [hik]]
    exact truncBV_enc_id hm1 hm2le _
  · rw [ite_eq_right hik, ite_eq_right (by omega : ¬ (tag = 1)), ite_eq_left ht]
    unfold centerCoordinate
    rw [ite_eq_right (fun h => hik (Eq.symm h))]
    by_cases hs0 : s0 = 0
    · have hww1 : s0 + 1 = 1 := by omega
      rw [ite_eq_left hww1]
      have hm1eq : w - e = 1 := by omega
      have h2 : (2 : ℕ) ^ (w - e) = 2 := by rw [hm1eq]; norm_num
      have hv1 : ((activeFormAt Q e he.le) s(piv, k)).val < 2 := by
        have h := ZMod.val_lt ((activeFormAt Q e he.le) s(piv, k))
        omega
      apply BitVec.eq_of_toNat_eq
      unfold half
      simp only [truncBV_toNat hm1 hm2le, enc_toNat hm2le, ZMod.val_natCast, h2]
      show (0 : ℕ) % 2 = (((activeFormAt Q e he.le) s(piv, k)).val / 2) % 2
      omega
    · have hww1 : s0 + 1 ≠ 1 := by omega
      rw [ite_eq_right hww1]
      exact truncBV_shr_one_enc hm1 hm2le _

/-- Residual-one square evaluation (918): decode by `rDiff` parity, two
center-coordinate calls, residual truncation and scaling. -/
theorem ramEvalSquareRes1_correct {n w e : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w) (he : e < w)
    (Q : FormalQuadraticForm n w) (piv sqp k : Fin n) (s0 : ℕ) (h2s : s0 + s0 ≤ w - e) (hres1 : w - e - (s0 + s0) = 1)
    (aInv : Rw (w - e)) (rInv : Rw (w - e - (s0 + s0)))
    (s : RamState n w)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 918)
    (hDiff : s.ctrl rDiff = 2 * s0 + 3) (hW : s.ctrl rW = piv.val)
    (hM : s.ctrl rM = sqp.val) (hN : s.ctrl rN = n) (hOne : s.ctrl rOne = 1)
    (hE : s.ctrl rE = e) (hCur : s.ctrl rCursor = k.val)
    (hdAcc : s.data dAcc = enc w aInv)
    (hinput : s.input = packedInput Q) (hbd : CtrlBounded s) :
    ∃ (steps : ℕ) (y : RamState n w), steps ≤ 230 ∧
      runStepsAt solverInstrAt steps s = y ∧ y.pc = 1198 ∧
      y.st = RamStatus.running ∧
      truncBV w (w - e) (y.data dX) =
        enc w (evalLM (activeFormAt Q e he.le) (.diagonalSquare piv sqp aInv s0 h2s rInv) k).1 ∧
      truncBV w (w - e) (y.data dCell) =
        enc w (evalLM (activeFormAt Q e he.le) (.diagonalSquare piv sqp aInv s0 h2s rInv) k).2 ∧
      loadAddrsAt solverInstrAt steps s =
        [triAddr n piv.val piv.val, triAddr n k.val k.val, triAddr n piv.val k.val,
         triAddr n piv.val k.val] ∧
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
  classical
  have hsle : s0 ≤ w - e := by omega
  have hrle : w - e - (s0 + s0) ≤ w - e - s0 := by omega
  have hm1 : 1 ≤ w - e := by omega
  have hm2le : w - e ≤ w := by omega
  have ha : s0+s0 < w := by omega
  obtain ⟨x0,p0,pc0,sx0,i0,j0,w0,d0,_,f0⟩ := resEntry s hpc hrun ha hDiff hOne
  obtain ⟨a,x1,ba,r1,pc1,s1,w1,d1,v1,_,g1⟩ :=
    resRead hn hw he Q piv x0 sx0 1042 pc0 (by decide)
      (i0.trans hW) (j0.trans hW) ((f0.keep rN (by decide)).trans hN) ((f0.keep rOne (by decide)).trans hOne)
      ((f0.keep rE (by decide)).trans hE) (p0.input.trans hinput) (p0.bd hbd)
  obtain ⟨x2,r2,pc2,s2,i2,j2,w2,d2,v2,g2⟩ := resNext x1 pc1 s1
  have p2 := (p0.join r1).join r2
  have f1 := f0.join g1
  have f2 := f1.join g2
  have cur := (f1.keep rCursor (by decide)).trans hCur
  obtain ⟨b,x3,bb,r3,pc3,s3,w3,d3,v3,l3,g3⟩ :=
    resRead hn hw he Q k x2 s2 1062 pc2 (by decide) (i2.trans cur) (j2.trans cur)
      ((f2.keep rN (by decide)).trans hN) ((f2.keep rOne (by decide)).trans hOne)
      ((f2.keep rE (by decide)).trans hE) (p2.input.trans hinput) (p2.bd hbd)
  have f3 := f2.join g3
  obtain ⟨x4,r4,pc4,s4,i4,j4,w4,d4,v4,g4⟩ :=
    resProd x3 pc3 s3 (a := s0) (by rw [d3,d2,d1,d0]) ((f3.keep rOne (by decide)).trans hOne)
  have f4 := f3.join g4
  have p4 := (p2.join r3).join r4
  obtain ⟨c,x5,bc,r5,pc5,s5,i5,w5,l5,v5,g5⟩ :=
    resCenter hn hw he hres1 Q piv k x4 s4 pc4 5 (by decide) d4
      (by rw [i4,w3,w2,w1,w0,hW]) (j4.trans ((f3.keep rCursor (by decide)).trans hCur))
      ((f4.keep rN (by decide)).trans hN) ((f4.keep rOne (by decide)).trans hOne)
      ((f4.keep rE (by decide)).trans hE) w4
      ((f4.keep rM (by decide)).trans hM) (p4.input.trans hinput) (p4.bd hbd)
  have f5 := f4.join g5
  obtain ⟨x6,r6,pc6,s6,i6,j6,w6,d6,v6,g6⟩ :=
    resScale x5 pc5 s5 ha he w5 ((f5.keep rOne (by decide)).trans hOne)
      ((f5.keep rE (by decide)).trans hE)
  have p6 := (p4.join r5).join r6
  have f6 := f5.join g6
  obtain ⟨d,x7,bd,r7,pc7,s7,i7,w7,l7,v7,g7⟩ :=
    resCenter hn hw he hres1 Q piv k x6 s6 pc6 6 (by decide) d6 (i6.trans i5)
      (j6.trans ((f5.keep rCursor (by decide)).trans hCur))
      ((f6.keep rN (by decide)).trans hN) ((f6.keep rOne (by decide)).trans hOne)
      ((f6.keep rE (by decide)).trans hE) w6
      ((f6.keep rM (by decide)).trans hM) (p6.input.trans hinput) (p6.bd hbd)
  have f7 := f6.join g7
  obtain ⟨y,r8,py,sy,wy,dy,ly,ry,g8⟩ :=
    resFinish x7 pc7 s7 ha w7 ((f7.keep rOne (by decide)).trans hOne)
  have path := (p6.join r7).join r8
  have frame := f7.join g8
  let P := activeFormAt Q e he.le
  let C := centerCoordinate P piv k
  let S := C*C - P s(piv,piv) * P s(k,k)
  let Z := scaleLift hsle (reprLift hrle (exactDivPowTwo h2s S))
  have prod : truncBV w (w-e) (x5.data dX) = enc w (P s(piv,piv) * P s(k,k)) := by
    rw [l5,v4,l3,v2,v1,v3,truncBV_mul_congr hm1 hm2le,truncBV_enc_id hm1 hm2le,
      truncBV_enc_id hm1 hm2le,truncBV_enc_mul hm1 hm2le]
    apply BitVec.eq_of_toNat_eq
    rw [enc_toNat hm2le,enc_toNat hm2le,ZMod.val_mul,ZMod.val_mul,Nat.mul_comm]
  have scaled : truncBV w (w-e) (x7.data dX) = enc w Z := by
    rw [l7,v6,shl_shr_eq_truncBV he.le,truncBV_sub_congr hm1 hm2le,
      truncBV_mul_congr hm1 hm2le,v5,truncBV_enc_mul hm1 hm2le,prod,truncBV_enc_sub hm1 hm2le]
    exact truncBV_shl_shr_enc_scale_repr hm1 hm2le h2s hres1 S
  refine ⟨11+a+3+b+8+c+14+d+7,y,by omega,path.run,py,sy,?_,?_,path.loads,
    frame.data,?_,path.stores,path.input,path.output,path.bd hbd,path.running sy,
    path.ne,path.lt,path.count⟩
  · dsimp only [evalLM]
    rw [ite_eq_left hres1]
    unfold squareTarget
    rw [Pi.sub_apply,formalProduct_apply,ite_eq_left rfl,Pi.smul_apply,smul_eq_mul,
      ly,truncBV_mul_congr hm1 hm2le,truncBV_add_congr hm1 hm2le,v7,scaled,
      truncBV_enc_add hm1 hm2le,(f7.data dAcc (by decide) (by decide) (by decide)).trans hdAcc,
      truncBV_enc_id hm1 hm2le,truncBV_enc_mul hm1 hm2le]
    apply BitVec.eq_of_toNat_eq
    rw [enc_toNat hm2le,enc_toNat hm2le,ZMod.val_mul,ZMod.val_mul,Nat.mul_comm]
    rfl
  · dsimp only [evalLM]
    rw [ite_eq_left hres1]
    unfold squareTarget
    rw [Pi.sub_apply,formalProduct_apply,ite_eq_left rfl,Pi.smul_apply,smul_eq_mul,
      ry,truncBV_sub_congr hm1 hm2le,v7,scaled,truncBV_enc_sub hm1 hm2le]
    rfl
  · intro r a b c d e f g h
    by_cases u : r = rW
    · subst r; exact wy.trans (i7.trans hW.symm)
    by_cases v : r = rDiff
    · subst r; exact dy.trans hDiff.symm
    exact frame.ctrl r a b c d e f g h u v

end Dyadic.RankOne
