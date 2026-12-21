module

public import Dyadic.RankOne.RamDerived
public import Dyadic.RankOne.RamTrace
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

namespace Dyadic.RankOne

private structure DPath {n w : ℕ} (x y : RamState n w) (k : ℕ) (ls : List ℕ) (calls : ℕ) : Prop where
  run : runStepsAt ramInstrAt2 k x = y
  loads : loadAddrsAt ramInstrAt2 k x = ls
  stores : storeAddrsAt ramInstrAt2 k x = []
  count : newtonEntriesAt ramInstrAt2 k x = calls

private theorem DPath.join {n w a b i j : ℕ} {x y z : RamState n w} {l m : List ℕ}
    (h : DPath x y a l i) (g : DPath y z b m j) : DPath x z (a+b) (l ++ m) (i+j) := by
  refine ⟨by rw [runStepsAt_add,h.run,g.run], by rw [loadAddrsAt_add,h.run,h.loads,g.loads],
    by rw [storeAddrsAt_add,h.run,h.stores,g.stores]; rfl, ?_⟩
  rw [newtonEntriesAt_add,h.run,h.count,g.count]


section
variable {n w k : ℕ} {x y : RamState n w}
private theorem DPath.ofLocal
    (l : loadAddrsAt ramInstrAt2 k x = []) (t : storeAddrsAt ramInstrAt2 k x = [])
    (p : ReadPrefix ramInstrAt2 (fun _ pc => pc ≠ 71) k x) :
    DPath x (runStepsAt ramInstrAt2 k x) k [] 0 :=
  ⟨rfl,l,t,newtonEntriesAt_eq_zero_of_pc_ne _ _ _ p.atStep⟩

private theorem DPath.ofNewton (run : runStepsAt ramInstrAt2 k x = y)
    (l : loadAddrsAt ramInstrAt2 k x = []) (t : storeAddrsAt ramInstrAt2 k x = [])
    (hk : 1 ≤ k) (p : x.pc = 71) (s : x.st = .running)
    (avoid : ∀ q, q < k → q ≠ 0 → (runStepsAt ramInstrAt2 q x).pc ≠ 71) :
    DPath x y k [] 1 :=
  ⟨run,l,t,newtonEntriesAt_eq_one_of_pc _ hk p s avoid⟩

variable {ls : List ℕ} {a : ℕ}

private theorem DPath.input (p : DPath x y k ls a) : y.input = x.input :=
  p.run ▸ runStepsAt_input ramInstrAt2 k x

private theorem DPath.output (p : DPath x y k ls a) : y.output = x.output :=
  p.run ▸ runStepsAt_output_of_storeAddrsAt_eq_nil k x p.stores

private theorem DPath.bd (p : DPath x y k ls a) (b : CtrlBounded x) : CtrlBounded y :=
  p.run ▸ runStepsAt_ctrlBounded b

private theorem DPath.running (p : DPath x y k ls a) (st : y.st = .running) :
    ∀ q, q < k → (runStepsAt ramInstrAt2 q x).st = .running :=
  runningBeforeReadExit (by rw [p.run]; exact st)

private theorem DPath.safe (p : DPath x y k ls 0) (st : y.st = .running) :
    ∀ q, q < k → (runStepsAt ramInstrAt2 q x).pc ≠ 71 := by
  intro q lt eq
  have h := p.count
  have nz := p.running st q lt
  rw [show k = q + (k-q-1+1) by omega,newtonEntriesAt_add,newtonEntriesAt_succ,
    ite_eq_left ⟨nz,eq⟩] at h
  omega

private abbrev NewtonFreePath (x y : RamState n w) (k : ℕ) (ls : List ℕ) := DPath x y k ls 0

/-- Retain coordinate witnesses, as required by the public parameter contracts. -/
private def ValidLoads (n b : ℕ) (ls : List ℕ) :=
  ls.length ≤ b ∧ ∀ a ∈ ls, ∃ i j : Fin n, a = triAddr n i.val j.val
private theorem ValidLoads.append {a b : ℕ} {l r : List ℕ}
    (u : ValidLoads n a l) (v : ValidLoads n b r) : ValidLoads n (a+b) (l++r) := by
  refine ⟨by rw [List.length_append]; exact Nat.add_le_add u.1 v.1, ?_⟩
  intro i hi
  exact (List.mem_append.mp hi).elim (u.2 i) (v.2 i)
end


/-! ## Diagonal active coefficient access on the combined program

The straight-line suffix at labels 140–148 of `ramActiveAccess_correct`
(address arithmetic from `rLo`/`rHi`, one packed load, one active shift) is
factored here into opaque segment contracts, relocated by a finite-prefix
`ShiftRel` simulation to the two diagonal-access sites at labels 440 and
463. Each contract is proved once; the two concrete 11-step diagonal reads
are compositions of two moves and the relocated suffix.

## Diagonal content register map and costs (labels 419–534)

Entry at 419 (diagonal hit): `rI` = pivot, `dCell` = `enc w a` (odd active
diagonal), `rE` = e, `rM` = m = w−e, `rW` = w, `rN` = n, `rOne` = 1,
`dZero` = 0, packed input, empty output.

| segment | labels | steps | loads | live registers written |
|---|---|---|---|---|
| inverse setup | 419–426 | 8 | 0 | `dAcc`=0, `dX`=−1, tag `rDiff`=1, `rMid`=e |
| Newton (k=m) | 71–131 | `14+52·clog₂m` | 0 | outputs in `dSh1`/`dOne` |
| dispatch+return | 131, 364–375, 572/574/575 | ≤9 | 0 | `dOne` ← inverse, `dZero` reinit |
| OR setup | 576–579 | 4 | 0 | `rCursor`=pivot, `rI`=0, `dSh1`=0 |
| OR loop/row | 488–490, 580–487 | ≤120 | 4 | squareTarget scratch |
| CTZ entry | 582–584 | 3 | 0 | `dAcc` ← OR |
| CTZ copy | 500–521 | ≤10+11·clog₂w | 0 | `rE`=phys CTZ, scratch |
| clamp/exit | 522–530 | 7 | 0 | `rRowEnd`=d, `rE`=e restored, `rI`=pivot |

Exit at 534 (running, before the `d = m` test): `rRowEnd` =
`diagonalContent S`, `rI` = `rCursor` = pivot, `dOne` = inverse,
`rE` = e, `rM` = m, `rN` = n, `rW` = w, `rOne` = 1, `dZero` = 0.
Total ≤ `120n + 63·clog₂w + 61` steps, exactly `4n` original loads. -/

/-- Address-arithmetic segment of the active suffix (labels 140–146): seven
steps computing `baseAddr n i` into `rAddr` from `rLo = rHi = i`. -/
theorem ramSuffixAddr_correct {n w : ℕ} (hn : 1 ≤ n) (_hw : 1 ≤ w)
    {i : Fin n} (s : RamState n w)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 140)
    (hLo : s.ctrl rLo = i.val) (hHi : s.ctrl rHi = i.val)
    (hN : s.ctrl rN = n) (hOne : s.ctrl rOne = 1)
    (hbd : CtrlBounded s) :
    ∃ y : RamState n w, runStepsAt ramInstrAt2 7 s = y ∧ y.pc = 147 ∧
      y.st = RamStatus.running ∧ y.ctrl rAddr = baseAddr n i.val ∧
      (∀ d : Fin 8, y.data d = s.data d) ∧
      (∀ c : Fin 16, c ≠ rDiff → c ≠ rTmp → c ≠ rTmp2 → c ≠ rMid →
        c ≠ rAddr → y.ctrl c = s.ctrl c) ∧
      loadAddrsAt ramInstrAt2 7 s = [] ∧ storeAddrsAt ramInstrAt2 7 s = [] ∧
      y.input = s.input ∧ y.output = s.output ∧ CtrlBounded y ∧
      (∀ q, q < 7 → (runStepsAt ramInstrAt2 q s).st = RamStatus.running) ∧
      (∀ q, q < 7 → (runStepsAt ramInstrAt2 q s).pc = 140 + q) := by
  have f140 : ramInstrAt2 140 = .subC rDiff rHi rLo := rfl
  have f141 : ramInstrAt2 141 = .addC rTmp rN rN := rfl
  have f142 : ramInstrAt2 142 = .addC rTmp rTmp rOne := rfl
  have f143 : ramInstrAt2 143 = .subC rTmp2 rTmp rLo := rfl
  have f144 : ramInstrAt2 144 = .mulC rMid rLo rTmp2 := rfl
  have f145 : ramInstrAt2 145 = .shrC rMid rMid rOne := rfl
  have f146 : ramInstrAt2 146 = .addC rAddr rMid rDiff := rfl
  have lo : i.val ≤ n := i.isLt.le
  have b1 : n+n < ctrlBound n w := lt_ctrlBound_of_le_two_mul (by omega)
  have b2 : n+n+1 < ctrlBound n w := lt_ctrlBound_of_le_two_mul (by omega)
  have b3 : i.val ≤ n+n+1 := by omega
  have b4 : i.val * (n+n+1-i.val) < ctrlBound n w := mul_lt_ctrlBound_aux hn lo (by omega)
  have addr : (i.val * (n+n+1-i.val)) >>> 1 = baseAddr n i.val := by
    rw [Nat.shiftRight_eq_div_pow,baseAddr_eq_div lo,show n+n+1-i.val = 2*n-i.val+1 by omega]
  have ok : baseAddr n i.val < ctrlBound n w := by
    have lt := triAddrOfLe_lt (le_refl i.val) i.isLt
    simp only [triAddrOfLe,Nat.sub_self,add_zero] at lt
    exact lt_of_le_of_lt lt.le (lt_ctrlBound_of_le_sq
      ((triangular_le_sq n).trans (by rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega))))
  let y := runStepsAt ramInstrAt2 7 s
  have facts : y.pc = 147 ∧ y.st = .running ∧ y.ctrl rAddr = baseAddr n i.val ∧
      y.data = s.data ∧ (∀ c, c ≠ rDiff → c ≠ rTmp → c ≠ rTmp2 → c ≠ rMid →
        c ≠ rAddr → y.ctrl c = s.ctrl c) ∧ loadAddrsAt ramInstrAt2 7 s = [] ∧
      storeAddrsAt ramInstrAt2 7 s = [] ∧
      ReadPrefix ramInstrAt2 (fun r pc => pc = 140 + (6-r)) 7 s := by
    simp +decide only [y,runStepsAt,stepAt,ramNextPc,loadAddrsAt,storeAddrsAt,ReadPrefix,
      Function.update_apply,↓reduceIte,Nat.reduceAdd,Nat.reduceSub,List.nil_append,true_and,and_true,
      f140,f141,f142,f143,f144,f145,f146,hrun,hpc,hLo,hHi,hN,hOne,Nat.sub_self,le_refl,
      Nat.add_zero,b1,b2,b3,b4,addr,ok]
    intros; simp_all only [↓reduceIte]
  obtain ⟨pc,st,a,d,c,l,t,p⟩ := facts
  refine ⟨y,rfl,pc,st,a,congrFun d,c,l,t,runStepsAt_input _ _ _,
    runStepsAt_output_of_storeAddrsAt_eq_nil _ _ t,runStepsAt_ctrlBounded hbd,
    runningBeforeReadExit st,?_⟩
  intro q hq
  have e := p.atStep q hq
  omega

/-- Load step of the active suffix (label 147): one packed load into `dCell`. -/
theorem ramSuffixLoad_correct {n w : ℕ} (Q : FormalQuadraticForm n w)
    {i : Fin n} (s : RamState n w)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 147)
    (hAddr : s.ctrl rAddr = baseAddr n i.val)
    (hinput : s.input = packedInput Q) (hbd : CtrlBounded s) :
    ∃ y : RamState n w, runStepsAt ramInstrAt2 1 s = y ∧ y.pc = 148 ∧
      y.st = RamStatus.running ∧
      y.data dCell = coeffData Q s(i, i) ∧
      y.ctrl rAddr = baseAddr n i.val ∧
      loadAddrsAt ramInstrAt2 1 s = [baseAddr n i.val] ∧
      (∀ d : Fin 8, d ≠ dCell → y.data d = s.data d) ∧
      (∀ c : Fin 16, y.ctrl c = s.ctrl c) ∧
      storeAddrsAt ramInstrAt2 1 s = [] ∧ y.input = s.input ∧
      y.output = s.output ∧ CtrlBounded y ∧
      (∀ q, q < 1 → (runStepsAt ramInstrAt2 q s).st = RamStatus.running) := by
  have hi_lt : i.val < n := i.isLt
  have hbase_lt : baseAddr n i.val < triangular n := by
    have heq : triAddrOfLe n i.val i.val = baseAddr n i.val := by
      simp only [triAddrOfLe, Nat.sub_self, add_zero]
    rw [← heq]
    exact triAddrOfLe_lt le_rfl hi_lt
  have haddr_lt : s.ctrl rAddr < s.input.length := by
    rw [hAddr, hinput, packedInput_length]
    exact hbase_lt
  have hval : s.input[s.ctrl rAddr]'haddr_lt = coeffData Q s(i, i) := by
    have hget : s.input[s.ctrl rAddr]? = some (coeffData Q s(i, i)) := by
      rw [hinput, hAddr,
        show baseAddr n i.val = triAddrOfLe n i.val i.val from by
          simp only [triAddrOfLe, Nat.sub_self, add_zero],
        List.getElem?_eq_getElem (by
          rw [packedInput_length]
          exact triAddrOfLe_lt le_rfl hi_lt),
        packedInput_get Q le_rfl hi_lt]
    exact Option.some.inj (by
      rw [← List.getElem?_eq_getElem haddr_lt, hget])
  set y1 : RamState n w := { s with pc := 148, data := Function.update s.data dCell (coeffData Q s(i, i)) } with hy1
  have hrun1 : y1.st = RamStatus.running := hrun
  have f1 : stepAt ramInstrAt2 s = y1 := by
    rw [hy1, stepAt_loadD hrun (by rw [hpc]; rfl) haddr_lt, hval, hpc]
  refine ⟨_,f1,rfl,hrun1,?_,hAddr,?_,?_,fun _ => rfl,?_,rfl,rfl,?_,
    runningBeforeReadExit (by rw [show runStepsAt ramInstrAt2 1 s = y1 from f1]; exact hrun1)⟩
  · simp [hy1]
  · simp only [loadAddrsAt,hrun,hpc,show ramInstrAt2 147 = .loadD dCell rAddr by rfl,
      hAddr,↓reduceIte,List.append_nil]
  · intro d hd; simp [hy1,hd]
  · simp only [storeAddrsAt,hrun,hpc,show ramInstrAt2 147 = .loadD dCell rAddr by rfl,
      ↓reduceIte,List.append_nil]
  · rw [← f1]; exact stepAt_ctrlBounded hbd hrun

/-- Shift step of the active suffix (label 148): the active right shift by
`e` into the encoded active coefficient. -/
theorem ramSuffixShift_correct {n w e : ℕ} (he : e < w)
    (Q : FormalQuadraticForm n w) {i : Fin n} (s : RamState n w)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 148)
    (hE : s.ctrl rE = e)
    (hcell : s.data dCell = coeffData Q s(i, i)) (hbd : CtrlBounded s) :
    ∃ y : RamState n w, runStepsAt ramInstrAt2 1 s = y ∧ y.pc = 149 ∧
      y.st = RamStatus.running ∧
      y.data dCell = enc w (activeFormAt Q e he.le s(i, i)) ∧
      (∀ d : Fin 8, d ≠ dCell → y.data d = s.data d) ∧
      (∀ c : Fin 16, y.ctrl c = s.ctrl c) ∧
      loadAddrsAt ramInstrAt2 1 s = [] ∧ storeAddrsAt ramInstrAt2 1 s = [] ∧
      y.input = s.input ∧ y.output = s.output ∧ CtrlBounded y ∧
      (∀ q, q < 1 → (runStepsAt ramInstrAt2 q s).st = RamStatus.running) := by
  have f148 : ramInstrAt2 148 = .shrD dCell dCell rE := rfl
  refine ⟨_,rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,runStepsAt_ctrlBounded hbd,
    runningBeforeReadExit ?_⟩ <;>
    simp +decide only [runStepsAt,stepAt,ramNextPc,loadAddrsAt,storeAddrsAt,Function.update_apply,
      hrun,hpc,f148,hE,hcell,he,enc_activeFormAt he.le,↓reduceIte,List.nil_append]
  intros; simp_all only [↓reduceIte]

/-- The full nine-step diagonal suffix at labels 140–148, composed from the
address, load and shift segment contracts. -/
theorem ramActiveSuffix140_correct {n w e : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (he : e < w) (Q : FormalQuadraticForm n w) {i : Fin n}
    (s : RamState n w)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 140)
    (hLo : s.ctrl rLo = i.val) (hHi : s.ctrl rHi = i.val)
    (hN : s.ctrl rN = n) (hOne : s.ctrl rOne = 1) (hE : s.ctrl rE = e)
    (hinput : s.input = packedInput Q) (hbd : CtrlBounded s) :
    ∃ y : RamState n w, runStepsAt ramInstrAt2 9 s = y ∧ y.pc = 149 ∧
      y.st = RamStatus.running ∧
      y.data dCell = enc w (activeFormAt Q e he.le s(i, i)) ∧
      y.ctrl rAddr = triAddr n i.val i.val ∧
      loadAddrsAt ramInstrAt2 9 s = [triAddr n i.val i.val] ∧
      (∀ d : Fin 8, d ≠ dCell → y.data d = s.data d) ∧
      (∀ c : Fin 16, c ≠ rDiff → c ≠ rTmp → c ≠ rTmp2 → c ≠ rMid →
        c ≠ rAddr → y.ctrl c = s.ctrl c) ∧
      storeAddrsAt ramInstrAt2 9 s = [] ∧ y.input = s.input ∧
      y.output = s.output ∧ CtrlBounded y ∧
      (∀ q, q < 9 → (runStepsAt ramInstrAt2 q s).st = RamStatus.running) ∧
      (∀ q, q < 9 → (runStepsAt ramInstrAt2 q s).pc = 140 + q) := by
  obtain ⟨y1, hfin1, hpc1, hst1, hAddr1, hdata1, hctrl1, hloads1, hstores1,
    hinput1, houtput1, hb1, hmin1, hpcpre1⟩ :=
    ramSuffixAddr_correct hn hw s hrun hpc hLo hHi hN hOne hbd
  have hinput1' : y1.input = packedInput Q := hinput1.trans hinput
  obtain ⟨y2, hfin2, hpc2, hst2, hcell2, hAddr2, hloads2, hdata2, hctrl2,
    hstores2, hinput2, houtput2, hb2, hmin2⟩ :=
    ramSuffixLoad_correct Q y1 hst1 hpc1 hAddr1 hinput1' hb1
  have hE2 : y2.ctrl rE = e :=
    (hctrl2 rE).trans ((hctrl1 rE (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans hE)
  obtain ⟨y3, hfin3, hpc3, hst3, hcell3, hdata3, hctrl3, hloads3, hstores3,
    hinput3, houtput3, hb3, hmin3⟩ :=
    ramSuffixShift_correct he Q y2 hst2 hpc2 hE2 hcell2 hb2
  have htri : baseAddr n i.val = triAddr n i.val i.val := by
    simp only [triAddr, min_self, max_self, Nat.sub_self, add_zero]
  have hfin9 : runStepsAt ramInstrAt2 9 s = y3 := by
    rw [show (9 : ℕ) = 7 + 1 + 1 from rfl, runStepsAt_add, runStepsAt_add,
      hfin1, hfin2]
    exact hfin3
  have hfin8 : runStepsAt ramInstrAt2 8 s = y2 := by
    rw [show (8 : ℕ) = 7 + 1 from rfl, runStepsAt_add, hfin1]
    exact hfin2
  have hloads9 : loadAddrsAt ramInstrAt2 9 s =
      [triAddr n i.val i.val] := by
    rw [show (9 : ℕ) = 7 + 1 + 1 from rfl, loadAddrsAt_add, loadAddrsAt_add,
      runStepsAt_add ramInstrAt2 7 1 s, hfin1, hfin2, hloads1, hloads2,
      hloads3, htri]
    rfl
  have hstores9 : storeAddrsAt ramInstrAt2 9 s = [] := by
    rw [show (9 : ℕ) = 7 + 1 + 1 from rfl, storeAddrsAt_add, storeAddrsAt_add,
      runStepsAt_add ramInstrAt2 7 1 s, hfin1, hfin2, hstores1, hstores2,
      hstores3]
    rfl
  have hinput9 : y3.input = s.input :=
    hinput3.trans (hinput2.trans hinput1)
  have houtput9 : y3.output = s.output :=
    houtput3.trans (houtput2.trans houtput1)
  have hmin9 : ∀ q, q < 9 →
      (runStepsAt ramInstrAt2 q s).st = RamStatus.running := by
    intro q hq
    by_cases hq7 : q < 7
    · exact hmin1 q hq7
    · by_cases hq8 : q < 8
      · rw [show q = 7 + (q - 7) by omega, runStepsAt_add, hfin1]
        exact hmin2 (q - 7) (by omega)
      · rw [show q = 8 + (q - 8) by omega, runStepsAt_add, hfin8]
        exact hmin3 (q - 8) (by omega)
  have hpcpre9 : ∀ q, q < 9 → (runStepsAt ramInstrAt2 q s).pc = 140 + q := by
    intro q hq
    by_cases hq7 : q < 7
    · exact hpcpre1 q hq7
    · by_cases hq8 : q < 8
      · have hqeq : q = 7 := by omega
        rw [hqeq, hfin1, hpc1]
      · have hqeq : q = 8 := by omega
        rw [hqeq, hfin8, hpc2]
  refine ⟨y3, hfin9, hpc3, hst3, hcell3, ?_, hloads9, ?_, ?_, hstores9,
    hinput9, houtput9, hb3, hmin9, hpcpre9⟩
  · exact ((hctrl3 rAddr).trans ((hctrl2 rAddr).trans hAddr1)).trans htri
  · intro d hd
    exact (hdata3 d hd).trans ((hdata2 d hd).trans (hdata1 d))
  · intro c hcDiff hcTmp hcTmp2 hcMid hcAddr
    exact (hctrl3 c).trans ((hctrl2 c).trans
      (hctrl1 c hcDiff hcTmp hcTmp2 hcMid hcAddr))


/-- Finite-prefix `ShiftRel` simulation: correspondence is required only at
the reference PCs visited strictly before the final step. -/
theorem runStepsAt_shiftRel_prefix {n w : ℕ} {prog prog' : ℕ → Instr}
    {off : ℕ} :
    ∀ (k : ℕ) {s s' : RamState n w}, ShiftRel off s s' →
      (∀ t, t < k → prog' ((runStepsAt prog t s).pc + off) =
        shiftInstr off (prog (runStepsAt prog t s).pc)) →
      ShiftRel off (runStepsAt prog k s) (runStepsAt prog' k s') := by
  intro k
  induction k with
  | zero =>
      intro s s' hrel _
      exact hrel
  | succ k ih =>
      intro s s' hrel hcorr
      have h0 := hcorr 0 (Nat.zero_lt_succ k)
      rw [runStepsAt_zero] at h0
      have htail : ∀ t, t < k →
          prog' ((runStepsAt prog t (stepAt prog s)).pc + off) =
            shiftInstr off (prog (runStepsAt prog t (stepAt prog s)).pc) := by
        intro t ht
        have h1 := hcorr (t + 1) (by omega)
        rwa [runStepsAt_succ] at h1
      rw [runStepsAt_succ, runStepsAt_succ]
      exact ih (stepAt_shiftRel hrel h0) htail

/-- Finite-prefix transfer of load traces under `ShiftRel`. -/
theorem loadAddrsAt_shiftRel_prefix {n w : ℕ} {prog prog' : ℕ → Instr}
    {off : ℕ} :
    ∀ (k : ℕ) {s s' : RamState n w}, ShiftRel off s s' →
      (∀ t, t < k → prog' ((runStepsAt prog t s).pc + off) =
        shiftInstr off (prog (runStepsAt prog t s).pc)) →
      loadAddrsAt prog' k s' = loadAddrsAt prog k s := by
  intro k
  induction k with
  | zero =>
      intro s s' _ _
      rfl
  | succ k ih =>
      intro s s' hrel hcorr
      have h0 := hcorr 0 (Nat.zero_lt_succ k)
      rw [runStepsAt_zero] at h0
      have htail : ∀ t, t < k →
          prog' ((runStepsAt prog t (stepAt prog s)).pc + off) =
            shiftInstr off (prog (runStepsAt prog t (stepAt prog s)).pc) := by
        intro t ht
        have h1 := hcorr (t + 1) (by omega)
        rwa [runStepsAt_succ] at h1
      have ih' := ih (stepAt_shiftRel hrel h0) htail
      rw [loadAddrsAt_succ, loadAddrsAt_succ, ih']
      congr 1
      rw [hrel.st, hrel.pc, h0, hrel.ctrl]
      cases hh : prog s.pc <;> rfl

/-- Finite-prefix transfer of store traces under `ShiftRel`. -/
theorem storeAddrsAt_shiftRel_prefix {n w : ℕ} {prog prog' : ℕ → Instr}
    {off : ℕ} :
    ∀ (k : ℕ) {s s' : RamState n w}, ShiftRel off s s' →
      (∀ t, t < k → prog' ((runStepsAt prog t s).pc + off) =
        shiftInstr off (prog (runStepsAt prog t s).pc)) →
      storeAddrsAt prog' k s' = storeAddrsAt prog k s := by
  intro k
  induction k with
  | zero =>
      intro s s' _ _
      rfl
  | succ k ih =>
      intro s s' hrel hcorr
      have h0 := hcorr 0 (Nat.zero_lt_succ k)
      rw [runStepsAt_zero] at h0
      have htail : ∀ t, t < k →
          prog' ((runStepsAt prog t (stepAt prog s)).pc + off) =
            shiftInstr off (prog (runStepsAt prog t (stepAt prog s)).pc) := by
        intro t ht
        have h1 := hcorr (t + 1) (by omega)
        rwa [runStepsAt_succ] at h1
      have ih' := ih (stepAt_shiftRel hrel h0) htail
      rw [storeAddrsAt_succ, storeAddrsAt_succ, ih']
      congr 1
      rw [hrel.st, hrel.pc, h0, hrel.ctrl]
      cases hh : prog s.pc <;> rfl

/-- Relocated diagonal suffix: the nine-step suffix at `140 + off`, given
the nine concrete instruction correspondences. -/
theorem ramDiagSuffixReloc {n w e off : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (he : e < w) (Q : FormalQuadraticForm n w) {i : Fin n}
    (s' : RamState n w)
    (hrun : s'.st = RamStatus.running) (hpc : s'.pc = 140 + off)
    (hLo : s'.ctrl rLo = i.val) (hHi : s'.ctrl rHi = i.val)
    (hN : s'.ctrl rN = n) (hOne : s'.ctrl rOne = 1) (hE : s'.ctrl rE = e)
    (hinput : s'.input = packedInput Q) (hbd : CtrlBounded s')
    (hoff : ∀ t, t < 9 → ramInstrAt2 (140 + t + off) =
      shiftInstr off (ramInstrAt2 (140 + t))) :
    ∃ y : RamState n w, runStepsAt ramInstrAt2 9 s' = y ∧
      y.pc = 140 + off + 9 ∧ y.st = RamStatus.running ∧
      y.data dCell = enc w (activeFormAt Q e he.le s(i, i)) ∧
      y.ctrl rAddr = triAddr n i.val i.val ∧
      loadAddrsAt ramInstrAt2 9 s' = [triAddr n i.val i.val] ∧
      (∀ d : Fin 8, d ≠ dCell → y.data d = s'.data d) ∧
      (∀ c : Fin 16, c ≠ rDiff → c ≠ rTmp → c ≠ rTmp2 → c ≠ rMid →
        c ≠ rAddr → y.ctrl c = s'.ctrl c) ∧
      storeAddrsAt ramInstrAt2 9 s' = [] ∧ y.input = s'.input ∧
      y.output = s'.output ∧ CtrlBounded y ∧
      (∀ q, q < 9 → (runStepsAt ramInstrAt2 q s').st = RamStatus.running) ∧
      (∀ q, q < 9 → (runStepsAt ramInstrAt2 q s').pc ≠ 71) := by
  set s0 : RamState n w := { s' with pc := 140 } with hs0
  obtain ⟨y0, hfin0, hpc0, hst0, hcell0, hAddr0, hloads0, hdata0, hctrl0,
    hstores0, hinput0, houtput0, hb0, hmin0, hpcpre0⟩ :=
    ramActiveSuffix140_correct hn hw he Q s0 hrun rfl hLo hHi hN hOne hE
      hinput hbd
  have hrel : ShiftRel off s0 s' :=
    ⟨by rw [hpc], rfl, rfl, rfl, rfl, rfl⟩
  have hcorr : ∀ t, t < 9 →
      ramInstrAt2 ((runStepsAt ramInstrAt2 t s0).pc + off) =
        shiftInstr off (ramInstrAt2 (runStepsAt ramInstrAt2 t s0).pc) := by
    intro t ht
    rw [hpcpre0 t ht]
    exact hoff t ht
  have hrel9 := runStepsAt_shiftRel_prefix 9 hrel hcorr
  have hpc0' : (runStepsAt ramInstrAt2 9 s0).pc = 149 := by
    rw [hfin0]
    exact hpc0
  have hst0' : (runStepsAt ramInstrAt2 9 s0).st = RamStatus.running := by
    rw [hfin0]
    exact hst0
  have hcell0' : (runStepsAt ramInstrAt2 9 s0).data dCell =
      enc w (activeFormAt Q e he.le s(i, i)) := by
    rw [hfin0]
    exact hcell0
  have hAddr0' : (runStepsAt ramInstrAt2 9 s0).ctrl rAddr =
      triAddr n i.val i.val := by
    rw [hfin0]
    exact hAddr0
  have hdata0' : ∀ d : Fin 8, d ≠ dCell →
      (runStepsAt ramInstrAt2 9 s0).data d = s'.data d := by
    intro d hd
    rw [hfin0]
    exact hdata0 d hd
  have hctrl0' : ∀ c : Fin 16, c ≠ rDiff → c ≠ rTmp → c ≠ rTmp2 →
      c ≠ rMid → c ≠ rAddr → (runStepsAt ramInstrAt2 9 s0).ctrl c =
      s'.ctrl c := by
    intro c hc1 hc2 hc3 hc4 hc5
    rw [hfin0]
    exact hctrl0 c hc1 hc2 hc3 hc4 hc5
  have hinput0' : (runStepsAt ramInstrAt2 9 s0).input = s'.input := by
    rw [hfin0]
    exact hinput0
  have houtput0' : (runStepsAt ramInstrAt2 9 s0).output = s'.output := by
    rw [hfin0]
    exact houtput0
  have hpcEq : 149 + off = 140 + off + 9 := by omega
  refine ⟨runStepsAt ramInstrAt2 9 s', rfl,
    (hrel9.pc.trans (congrArg (· + off) hpc0')).trans hpcEq,
    hrel9.st.trans hst0',
    (congrFun hrel9.data dCell).trans hcell0',
    (congrFun hrel9.ctrl rAddr).trans hAddr0',
    (loadAddrsAt_shiftRel_prefix 9 hrel hcorr).trans hloads0, ?_, ?_,
    (storeAddrsAt_shiftRel_prefix 9 hrel hcorr).trans hstores0,
    hrel9.input.trans hinput0', hrel9.output.trans houtput0', ?_, ?_, ?_⟩
  · intro d hd
    exact (congrFun hrel9.data d).trans (hdata0' d hd)
  · intro c hc1 hc2 hc3 hc4 hc5
    exact (congrFun hrel9.ctrl c).trans (hctrl0' c hc1 hc2 hc3 hc4 hc5)
  · intro c
    rw [congrFun hrel9.ctrl c, hfin0]
    exact hb0 c
  · intro q hq
    have hrelq := runStepsAt_shiftRel_prefix q hrel
      (fun t ht => hcorr t (by omega))
    rw [hrelq.st]
    exact hmin0 q hq
  · intro q hq
    have hrelq := runStepsAt_shiftRel_prefix q hrel
      (fun t ht => hcorr t (by omega))
    rw [hrelq.pc, hpcpre0 q hq]; omega

/-- Generic 11-step diagonal access at entry `138 + off`: two moves setting
`rLo = rHi = i`, then the relocated nine-step suffix. -/
theorem ramDiagCopy_correct {n w e off : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (he : e < w) (Q : FormalQuadraticForm n w) {i : Fin n}
    (s' : RamState n w)
    (hrun : s'.st = RamStatus.running) (hpc : s'.pc = 138 + off)
    (hi : s'.ctrl rI = i.val) (hN : s'.ctrl rN = n) (hOne : s'.ctrl rOne = 1)
    (hE : s'.ctrl rE = e) (hinput : s'.input = packedInput Q)
    (hbd : CtrlBounded s')
    (hm0 : ramInstrAt2 (138 + off) = .movC rLo rI)
    (hm1 : ramInstrAt2 (139 + off) = .movC rHi rI)
    (hoff : ∀ t, t < 9 → ramInstrAt2 (140 + t + off) =
      shiftInstr off (ramInstrAt2 (140 + t))) :
    ∃ y : RamState n w, runStepsAt ramInstrAt2 11 s' = y ∧
      y.pc = 149 + off ∧ y.st = RamStatus.running ∧
      y.data dCell = enc w (activeFormAt Q e he.le s(i, i)) ∧
      y.ctrl rAddr = triAddr n i.val i.val ∧
      loadAddrsAt ramInstrAt2 11 s' = [triAddr n i.val i.val] ∧
      (∀ d : Fin 8, d ≠ dCell → y.data d = s'.data d) ∧
      (∀ c : Fin 16, c ≠ rLo → c ≠ rHi → c ≠ rDiff → c ≠ rTmp →
        c ≠ rTmp2 → c ≠ rMid → c ≠ rAddr → y.ctrl c = s'.ctrl c) ∧
      storeAddrsAt ramInstrAt2 11 s' = [] ∧ y.input = s'.input ∧
      y.output = s'.output ∧ CtrlBounded y ∧
      (∀ q, q < 11 → (runStepsAt ramInstrAt2 q s').st = RamStatus.running) ∧
      (∀ q, q < 11 → (runStepsAt ramInstrAt2 q s').pc ≠ 71) := by
  have next : 138+off+1 = 139+off := by omega
  have last : 139+off+1 = 140+off := by omega
  let x := runStepsAt ramInstrAt2 2 s'
  have setup : x.pc = 140+off ∧ x.st = .running ∧ x.ctrl rLo = i.val ∧ x.ctrl rHi = i.val ∧
      x.data = s'.data ∧ (∀ c, c ≠ rLo → c ≠ rHi → x.ctrl c = s'.ctrl c) ∧
      DPath s' x 2 [] 0 := by
    refine ⟨?_,?_,?_,?_,?_,?_,DPath.ofLocal ?_ ?_ ?_⟩ <;>
      simp +decide only [x,runStepsAt,stepAt,ramNextPc,loadAddrsAt,storeAddrsAt,ReadPrefix,
        Function.update_apply,↓reduceIte,List.nil_append,hrun,hpc,hm0,hm1,hi,next,last,and_true]
    · intros; simp_all only [↓reduceIte]
    · omega
  obtain ⟨pc,st,l,r,d,c,h⟩ := setup
  obtain ⟨y,run,py,sy,v,a,ls,dy,cy,t,_,_,_,_,safe⟩ :=
    ramDiagSuffixReloc hn hw he Q x st pc l r ((c _ (by decide) (by decide)).trans hN)
      ((c _ (by decide) (by decide)).trans hOne) ((c _ (by decide) (by decide)).trans hE)
      (h.input.trans hinput) (h.bd hbd) hoff
  have tail : DPath x y 9 [triAddr n i.val i.val] 0 :=
    ⟨run,ls,t,newtonEntriesAt_eq_zero_of_pc_ne _ _ _ safe⟩
  have path := h.join tail
  refine ⟨_,path.run,by omega,sy,v,a,path.loads,fun j ne => (dy j ne).trans (congrFun d j),
    ?_,path.stores,path.input,path.output,path.bd hbd,path.running sy,path.safe sy⟩
  intro j u v' b e f g k
  exact (cy j b e f g k).trans (c j u v')
/-- Diagonal access at labels 440–450 (offset 302), landing at 451. -/
theorem ramDiagCopy440_correct {n w e : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (he : e < w) (Q : FormalQuadraticForm n w) {i : Fin n}
    (s' : RamState n w)
    (hrun : s'.st = RamStatus.running) (hpc : s'.pc = 440)
    (hi : s'.ctrl rI = i.val) (hN : s'.ctrl rN = n) (hOne : s'.ctrl rOne = 1)
    (hE : s'.ctrl rE = e) (hinput : s'.input = packedInput Q)
    (hbd : CtrlBounded s') :
    ∃ y : RamState n w, runStepsAt ramInstrAt2 11 s' = y ∧ y.pc = 451 ∧
      y.st = RamStatus.running ∧
      y.data dCell = enc w (activeFormAt Q e he.le s(i, i)) ∧
      y.ctrl rAddr = triAddr n i.val i.val ∧
      loadAddrsAt ramInstrAt2 11 s' = [triAddr n i.val i.val] ∧
      (∀ d : Fin 8, d ≠ dCell → y.data d = s'.data d) ∧
      (∀ c : Fin 16, c ≠ rLo → c ≠ rHi → c ≠ rDiff → c ≠ rTmp →
        c ≠ rTmp2 → c ≠ rMid → c ≠ rAddr → y.ctrl c = s'.ctrl c) ∧
      storeAddrsAt ramInstrAt2 11 s' = [] ∧ y.input = s'.input ∧
      y.output = s'.output ∧ CtrlBounded y ∧
      (∀ q, q < 11 → (runStepsAt ramInstrAt2 q s').st = RamStatus.running) ∧
      (∀ q, q < 11 → (runStepsAt ramInstrAt2 q s').pc ≠ 71) :=
  ramDiagCopy_correct hn hw he Q s' hrun hpc hi hN hOne hE hinput hbd
    (off := 302) rfl rfl (fun t ht => by interval_cases t <;> rfl)

/-- Diagonal access at labels 463–473 (offset 325), landing at 474. -/
theorem ramDiagCopy463_correct {n w e : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (he : e < w) (Q : FormalQuadraticForm n w) {i : Fin n}
    (s' : RamState n w)
    (hrun : s'.st = RamStatus.running) (hpc : s'.pc = 463)
    (hi : s'.ctrl rI = i.val) (hN : s'.ctrl rN = n) (hOne : s'.ctrl rOne = 1)
    (hE : s'.ctrl rE = e) (hinput : s'.input = packedInput Q)
    (hbd : CtrlBounded s') :
    ∃ y : RamState n w, runStepsAt ramInstrAt2 11 s' = y ∧ y.pc = 474 ∧
      y.st = RamStatus.running ∧
      y.data dCell = enc w (activeFormAt Q e he.le s(i, i)) ∧
      y.ctrl rAddr = triAddr n i.val i.val ∧
      loadAddrsAt ramInstrAt2 11 s' = [triAddr n i.val i.val] ∧
      (∀ d : Fin 8, d ≠ dCell → y.data d = s'.data d) ∧
      (∀ c : Fin 16, c ≠ rLo → c ≠ rHi → c ≠ rDiff → c ≠ rTmp →
        c ≠ rTmp2 → c ≠ rMid → c ≠ rAddr → y.ctrl c = s'.ctrl c) ∧
      storeAddrsAt ramInstrAt2 11 s' = [] ∧ y.input = s'.input ∧
      y.output = s'.output ∧ CtrlBounded y ∧
      (∀ q, q < 11 → (runStepsAt ramInstrAt2 q s').st = RamStatus.running) ∧
      (∀ q, q < 11 → (runStepsAt ramInstrAt2 q s').pc ≠ 71) :=
  ramDiagCopy_correct hn hw he Q s' hrun hpc hi hN hOne hE hinput hbd
    (off := 325) rfl rfl (fun t ht => by interval_cases t <;> rfl)


/-- Both loops test the index, then copy it into the second coordinate. -/
private theorem diagHead {n w j : ℕ} (x : RamState n w)
    (st : x.st = .running) (hi : x.ctrl rI = j) (hn : x.ctrl rN = n)
    (p q stop body : ℕ) (pc : x.pc = p) (lp : 71 < p) (lq : 71 < q)
    (f : ramInstrAt2 p = .cmpLTC rCond rI rN)
    (g : ramInstrAt2 (p+1) = .jumpIfC rCond q)
    (h : ramInstrAt2 (p+2) = .jump stop)
    (u : ramInstrAt2 q = .movC rRowEnd rI)
    (v : ramInstrAt2 (q+1) = .jump body) :
    ∃ y, DPath x y (if j < n then 4 else 3) [] 0 ∧ y.pc = (if j < n then body else stop) ∧
      y.st = .running ∧ y.data = x.data ∧ (j < n → y.ctrl rRowEnd = j) ∧
      ∀ c, c ≠ rCond → c ≠ rRowEnd → y.ctrl c = x.ctrl c := by
  by_cases lt : j < n <;> simp only [lt,↓reduceIte] <;>
    refine ⟨_,DPath.ofLocal ?_ ?_ ?_,?_⟩ <;>
    simp +decide only [runStepsAt,stepAt,ramNextPc,loadAddrsAt,storeAddrsAt,ReadPrefix,
      Function.update_apply,Nat.add_assoc,Nat.reduceAdd,↓reduceIte,List.nil_append,
      true_and,and_true,pc,st,hi,hn,f,g,h,u,v,lt]
  all_goals first | omega | (intros; simp_all)

private theorem parityExit {n w m i : ℕ} (x : RamState n w)
    (pc : x.pc = 474) (st : x.st = .running) (hi : x.ctrl rI = i)
    (one : x.ctrl rOne = 1) (inc : i+1 < ctrlBound n w)
    (zero : x.data dZero = BitVec.ofNat w 0)
    (hm : 1 ≤ m) (mw : m ≤ w) (a : Rw m) (cell : x.data dCell = enc w a) :
    ∃ k y, k ≤ 6 ∧ DPath x y k [] 0 ∧ y.st = .running ∧
      y.pc = (if a.val % 2 = 1 then 419 else 430) ∧
      y.ctrl rI = (if a.val % 2 = 1 then i else i+1) ∧
      (∀ d, d ≠ dTmp → y.data d = x.data d) ∧
      ∀ c, c ≠ rCond → c ≠ rI → y.ctrl c = x.ctrl c := by
  have f474 : ramInstrAt2 474 = .constD dTmp 1 := rfl
  have f475 : ramInstrAt2 475 = .andD dTmp dCell dTmp := rfl
  have f476 : ramInstrAt2 476 = .eqD rCond dTmp dZero := rfl
  have f477 : ramInstrAt2 477 = .jumpIfC rCond 479 := rfl
  have f478 : ramInstrAt2 478 = .jump 419 := rfl
  have f479 : ramInstrAt2 479 = .addC rI rI rOne := rfl
  have f480 : ramInstrAt2 480 = .jump 430 := rfl
  have test : (enc w a &&& BitVec.ofNat w 1 = BitVec.ofNat w 0) ↔ a.val % 2 = 0 := by
    have l : 1 < 2^w := Nat.one_lt_two_pow_iff.mpr (by omega)
    rw [← BitVec.toNat_inj,BitVec.toNat_and,enc_toNat mw,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt l,BitVec.toNat_ofNat,Nat.zero_mod,Nat.and_one_is_mod]
  by_cases odd : a.val % 2 = 1
  · refine ⟨5,_,by decide,DPath.ofLocal ?_ ?_ ?_,?_⟩ <;>
      simp +decide only [runStepsAt,stepAt,ramNextPc,loadAddrsAt,storeAddrsAt,ReadPrefix,
        Function.update_apply,Nat.reduceAdd,↓reduceIte,List.nil_append,true_and,and_true,
        pc,st,hi,f474,f475,f476,f477,f478,cell,zero,test,odd]
    exact ⟨fun d t => by simp [t],fun c t _ => by simp [t]⟩
  · have even : a.val % 2 = 0 := by omega
    refine ⟨6,_,by decide,DPath.ofLocal ?_ ?_ ?_,?_⟩ <;>
      simp +decide only [runStepsAt,stepAt,ramNextPc,loadAddrsAt,storeAddrsAt,ReadPrefix,
        Function.update_apply,Nat.reduceAdd,↓reduceIte,List.nil_append,true_and,and_true,
        pc,st,hi,f474,f475,f476,f477,f479,f480,cell,zero,test,even,one,inc]
    exact ⟨fun d t => by simp [t],fun c t u => by simp [t,u]⟩

/-- First odd diagonal scan (labels 430–480, reading block at 463): from
row `i`, find the first odd active diagonal entry, exiting at 419 on a hit
or at 498 when the remaining diagonal is entirely even. -/
theorem ramDiagScan_correct {n w e : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (he : e < w) (Q : FormalQuadraticForm n w) :
    ∀ (k i : ℕ) (_hk : i + k = n) (s : RamState n w),
      s.pc = 430 → s.st = RamStatus.running → s.ctrl rI = i →
      s.ctrl rN = n → s.ctrl rOne = 1 → s.ctrl rE = e →
      s.ctrl rM = w - e → s.ctrl rW = w →
      s.data dZero = BitVec.ofNat w 0 →
      s.input = packedInput Q → CtrlBounded s →
      (∀ i' : Fin n, i'.val < i →
        (activeFormAt Q e he.le s(i', i')).val % 2 ≠ 1) →
      ∃ (steps : ℕ) (y : RamState n w),
        steps ≤ 21 * k + 3 ∧
        runStepsAt ramInstrAt2 steps s = y ∧
        ((∃ i' : Fin n, i ≤ i'.val ∧
          (activeFormAt Q e he.le s(i', i')).val % 2 = 1 ∧
          (∀ i'' : Fin n, i''.val < i'.val →
            (activeFormAt Q e he.le s(i'', i'')).val % 2 ≠ 1) ∧
          y.pc = 419 ∧ y.ctrl rI = i'.val ∧
          y.data dCell = enc w (activeFormAt Q e he.le s(i', i')) ∧
          loadAddrsAt ramInstrAt2 steps s =
            (List.range' i (i'.val - i + 1)).map (fun j' => triAddr n j' j')) ∨
        (y.pc = 498 ∧ y.ctrl rI = n ∧
          (∀ i' : Fin n,
            (activeFormAt Q e he.le s(i', i')).val % 2 ≠ 1) ∧
          loadAddrsAt ramInstrAt2 steps s =
            (List.range' i k).map (fun j' => triAddr n j' j'))) ∧
        y.st = RamStatus.running ∧ y.ctrl rW = w ∧
        (∃ L, loadAddrsAt ramInstrAt2 steps s = L ∧ L.length ≤ k ∧
          ∀ x ∈ L, ∃ i' : Fin n, x = triAddr n i'.val i'.val) ∧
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
    obtain ⟨x,head,px,sx,dx,_,cx⟩ := diagHead s hrun hI hN 430 433 498 463 hpc
      (by decide) (by decide) rfl rfl rfl rfl rfl
    have eq : i = n := by omega
    simp only [eq,lt_self_iff_false,↓reduceIte] at head px
    exact ⟨3,x,by omega,head.run,Or.inr ⟨px,(cx rI (by decide) (by decide)).trans
      (hI.trans eq),fun j => hinv j (by omega),head.loads⟩,sx,
      (cx rW (by decide) (by decide)).trans hW,⟨[],head.loads,by simp⟩,
      fun d _ _ => congrFun dx d,fun c h1 h2 _ _ _ _ _ _ _ _ => cx c h1 h2,
      head.bd hbd,head.stores,head.output,head.input,head.running sx,head.safe sx⟩
  | succ k ih =>
    intro i hk s hpc hrun hI hN hOne hE hM hW hZero hinput hbd hinv
    obtain ⟨x,head,px,sx,dx,_,cx⟩ := diagHead s hrun hI hN 430 433 498 463 hpc
      (by decide) (by decide) rfl rfl rfl rfl rfl
    have lt : i < n := by omega
    rw [ite_eq_left lt] at head px
    let u : Fin n := ⟨i,lt⟩
    obtain ⟨y,ry,py,sy,cell,_,ly,dy,cy,ty,_,_,_,_,safe⟩ :=
      ramDiagCopy463_correct hn hw he Q (i := u) x sx px
        ((cx rI (by decide) (by decide)).trans hI) ((cx rN (by decide) (by decide)).trans hN) ((cx rOne (by decide) (by decide)).trans hOne)
        ((cx rE (by decide) (by decide)).trans hE) (head.input.trans hinput) (head.bd hbd)
    have read : DPath x y 11 [triAddr n i i] 0 :=
      ⟨ry,ly,ty,newtonEntriesAt_eq_zero_of_pc_ne _ _ _ safe⟩
    obtain ⟨b,z,hb,exit,sz,pz,iz,dz,cz⟩ := parityExit y py sy
      ((cy rI (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((cx rI (by decide) (by decide)).trans hI))
      ((cy rOne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((cx rOne (by decide) (by decide)).trans hOne))
      (lt_of_le_of_lt lt (n_lt_ctrlBound n w))
      ((dy _ (by decide)).trans ((congrFun dx _).trans hZero))
      (by omega : 1 ≤ w-e) (Nat.sub_le w e) _ cell
    have path := (head.join read).join exit
    have fd := fun d c t => (dz d t).trans ((dy d c).trans (congrFun dx d))
    have fc := fun c h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
      (cz c h1 h3).trans ((cy c h4 h5 h6 h7 h8 h9 h10).trans (cx c h1 h2))
    have wz := (fc rW (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hW
    by_cases hit : (activeFormAt Q e he.le s(u,u)).val % 2 = 1
    · rw [ite_eq_left hit] at pz iz
      refine ⟨15+b,z,by omega,path.run,Or.inl ⟨u,le_rfl,hit,hinv,pz,iz,
        (dz _ (by decide)).trans cell,?_⟩,sz,wz,⟨_,path.loads,by simp,?_⟩,fd,fc,
        path.bd hbd,path.stores,path.output,path.input,path.running sz,path.safe sz⟩
      · rw [path.loads,show u.val-i+1=1 by simp [u]]; rfl
      · intro v hv; simp at hv; exact ⟨u,hv⟩
    rw [ite_eq_right hit] at pz iz
    have prev : ∀ j : Fin n, j.val < i+1 → (activeFormAt Q e he.le s(j,j)).val % 2 ≠ 1 := by
      intro j h
      by_cases eq : j.val = i
      · have : j = u := Fin.ext eq
        subst j; exact hit
      exact hinv j (by omega)
    obtain ⟨m,r,hm,run,casesR,sr,wr,⟨L,lr,len,mem⟩,dr,cr,br,tr,_,_,_,nr⟩ :=
      ih (i+1) (by omega) z pz sz iz ((fc rN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hN)
        ((fc rOne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hOne) ((fc rE (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hE)
        ((fc rM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hM) wz ((fd dZero (by decide) (by decide)).trans hZero)
        (path.input.trans hinput) (path.bd hbd) prev
    have rest : DPath z r m L 0 := ⟨run,lr,tr,newtonEntriesAt_eq_zero_of_pc_ne _ _ _ nr⟩
    have tot := path.join rest
    refine ⟨15+b+m,r,by omega,tot.run,?_,sr,wr,⟨_,tot.loads,by simpa using len,?_⟩,
      fun d h g => (dr d h g).trans (fd d h g),
      fun c a b c1 d e f g h i j => (cr c a b c1 d e f g h i j).trans (fc c a b c1 d e f g h i j),
      br,tot.stores,tot.output,tot.input,tot.running sr,tot.safe sr⟩
    · rcases casesR with ⟨j,hj,h,prev,pr,ir,v,l⟩ | ⟨pr,ir,v,l⟩
      · refine Or.inl ⟨j,by omega,h,prev,pr,ir,v,?_⟩
        rw [tot.loads,← lr,l,show j.val-i+1=(j.val-(i+1)+1)+1 by omega,List.range'_succ,List.map_cons]
        rfl
      · exact Or.inr ⟨pr,ir,v,by rw [tot.loads,← lr,l,List.range'_succ,List.map_cons]; rfl⟩
    · intro v hv
      simp at hv
      exact hv.elim (fun h => ⟨u,h⟩) (mem v)


/-- Composition of the exhausted odd-cross scan edge (labels 377–430, with
the one-time `rI` reset at 427) with the first odd diagonal scan: from the
outer head, either the cross scan hits at 412, or it exhausts to 430 with
`rI = 0` and the diagonal scan decides hit at 419 or absence at 498. -/
theorem ramCrossDiagScan_correct {n w e : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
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
        steps ≤ (24 * triangular k + 8 * k + 5) + (21 * n + 3) ∧
        runStepsAt ramInstrAt2 steps s = y ∧
        ((∃ (i' j' : Fin n), i ≤ i'.val ∧ i'.val ≤ j'.val ∧ j'.val ≠ i'.val ∧
          (activeFormAt Q e he.le s(i', j')).val % 2 = 1 ∧
          (∀ i'' j'' : Fin n,
            (i''.val < i'.val ∨ (i''.val = i'.val ∧ j''.val < j'.val)) →
            i''.val ≤ j''.val → j''.val ≠ i''.val →
            (activeFormAt Q e he.le s(i'', j'')).val % 2 ≠ 1) ∧
          y.pc = 412 ∧ y.ctrl rI = i'.val ∧ y.ctrl rRowEnd = j'.val ∧
          y.data dCell = enc w (activeFormAt Q e he.le s(i', j'))) ∨
        ((∀ i' j' : Fin n, i'.val ≤ j'.val → j'.val ≠ i'.val →
            (activeFormAt Q e he.le s(i', j')).val % 2 ≠ 1) ∧
          ((∃ i' : Fin n, (activeFormAt Q e he.le s(i', i')).val % 2 = 1 ∧
            (∀ i'' : Fin n, i''.val < i'.val →
              (activeFormAt Q e he.le s(i'', i'')).val % 2 ≠ 1) ∧
            y.pc = 419 ∧ y.ctrl rI = i'.val ∧
            y.data dCell = enc w (activeFormAt Q e he.le s(i', i'))) ∨
          (y.pc = 498 ∧ y.ctrl rI = n ∧
            (∀ i' : Fin n,
              (activeFormAt Q e he.le s(i', i')).val % 2 ≠ 1))))) ∧
        y.st = RamStatus.running ∧ y.ctrl rW = w ∧
        (∃ L, loadAddrsAt ramInstrAt2 steps s = L ∧
          L.length ≤ triangular k + n ∧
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
  intro k i hk s hpc hrun hI hN hOne hE hM hW hZero hinput hbd hinv
  obtain ⟨steps1, y1, hsteps1, hy1fin, hdisj1, hy1st, hy1W, hy1loads,
    hy1data, hy1ctrl, hy1bd, hy1stores, hy1out, hy1input, hy1min, hy1pc71⟩ :=
    ramOddCrossOuter_correct hn hw he Q k i hk s hpc hrun hI hN hOne hE hM
      hW hZero hinput hbd hinv
  obtain ⟨L1, hL1eq, hL1len, hL1mem⟩ := hy1loads
  cases hdisj1 with
  | inl hf =>
      obtain ⟨i', j', hge, hle, hjne, hodd, hminprev, hypc, hyI, hyR, hycell⟩ := hf
      refine ⟨steps1, y1, by omega, hy1fin, Or.inl ⟨i', j', hge, hle, hjne,
        hodd, hminprev, hypc, hyI, hyR, hycell⟩, hy1st, hy1W,
        ⟨L1, hL1eq, by omega, hL1mem⟩, hy1data, hy1ctrl, hy1bd, hy1stores,
        hy1out, hy1input, hy1min, hy1pc71⟩
  | inr hf =>
      obtain ⟨hypc, hyI0, hcrossEven⟩ := hf
      have hy1N : y1.ctrl rN = n :=
        (hy1ctrl rN (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)).trans hN
      have hy1One : y1.ctrl rOne = 1 :=
        (hy1ctrl rOne (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)).trans hOne
      have hy1E : y1.ctrl rE = e :=
        (hy1ctrl rE (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)).trans hE
      have hy1M : y1.ctrl rM = w - e :=
        (hy1ctrl rM (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)).trans hM
      have hy1Zero : y1.data dZero = BitVec.ofNat w 0 :=
        (hy1data dZero (by decide) (by decide)).trans hZero
      have hy1input' : y1.input = packedInput Q := hy1input.trans hinput
      obtain ⟨steps2, y2, hsteps2, hy2fin, hydisj2, hy2st, hy2W, hy2loads,
        hy2data, hy2ctrl, hy2bd, hy2stores, hy2out, hy2input, hy2min, hy2pc71⟩ :=
        ramDiagScan_correct hn hw he Q n 0 (by omega) y1 hypc hy1st hyI0
          hy1N hy1One hy1E hy1M hy1W hy1Zero hy1input' hy1bd (by
            intro i' hlt'
            exact absurd hlt' (by omega))
      obtain ⟨L2, hL2eq, hL2len, hL2mem⟩ := hy2loads
      have hfinTot : runStepsAt ramInstrAt2 (steps1 + steps2) s = y2 := by
        rw [runStepsAt_add, hy1fin]
        exact hy2fin
      have hstoresTot : storeAddrsAt ramInstrAt2 (steps1 + steps2) s = [] := by
        rw [storeAddrsAt_add, hy1fin, hy1stores, hy2stores]
        rfl
      have hloadsTot : loadAddrsAt ramInstrAt2 (steps1 + steps2) s =
          L1 ++ L2 := by
        rw [loadAddrsAt_add, hy1fin, hL1eq, hL2eq]
      have hloadsComp : ∃ L, loadAddrsAt ramInstrAt2 (steps1 + steps2) s = L ∧
          L.length ≤ triangular k + n ∧
          ∀ x ∈ L, ∃ i' j' : Fin n, x = triAddr n i'.val j'.val := by
        have left : ValidLoads n (triangular k) L1 := ⟨hL1len,hL1mem⟩
        have right : ValidLoads n n L2 := by
          refine ⟨hL2len,?_⟩
          intro x hx
          obtain ⟨i,hi⟩ := hL2mem x hx
          exact ⟨i,i,hi⟩
        exact ⟨_,hloadsTot,left.append right⟩
      have hdataComp : ∀ d, d ≠ dCell → d ≠ dTmp → y2.data d = s.data d := by
        intro d hd1 hd2
        exact (hy2data d hd1 hd2).trans (hy1data d hd1 hd2)
      have hctrlComp : ∀ c, c ≠ rCond → c ≠ rRowEnd → c ≠ rI →
          c ≠ rLo → c ≠ rHi → c ≠ rDiff → c ≠ rTmp → c ≠ rTmp2 →
          c ≠ rMid → c ≠ rAddr → y2.ctrl c = s.ctrl c := by
        intro c hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10
        exact (hy2ctrl c hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10).trans
          (hy1ctrl c hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10)
      have hminComp : ∀ q, q < steps1 + steps2 →
          (runStepsAt ramInstrAt2 q s).st = RamStatus.running := by
        intro q hq
        by_cases hq1 : q < steps1
        · exact hy1min q hq1
        · rw [show q = steps1 + (q - steps1) by omega, runStepsAt_add, hy1fin]
          exact hy2min (q - steps1) (by omega)
      have hpcComp : ∀ q, q < steps1 + steps2 →
          (runStepsAt ramInstrAt2 q s).pc ≠ 71 := by
        intro q hq
        by_cases hq1 : q < steps1
        · exact hy1pc71 q hq1
        · rw [show q = steps1 + (q - steps1) by omega, runStepsAt_add, hy1fin]
          exact hy2pc71 (q - steps1) (by omega)
      cases hydisj2 with
      | inl hf2 =>
          obtain ⟨i', _hge2, hodd2, hmin2, hypc2, hyI2, hycell2, _hyloads2⟩ := hf2
          refine ⟨steps1 + steps2, y2, by omega, hfinTot,
            Or.inr ⟨hcrossEven, Or.inl ⟨i', hodd2, hmin2, hypc2, hyI2,
              hycell2⟩⟩, hy2st, hy2W, hloadsComp, hdataComp, hctrlComp,
            hy2bd, hstoresTot, hy2out.trans hy1out, hy2input.trans hy1input,
            hminComp, hpcComp⟩
      | inr hf2 =>
          obtain ⟨hypc2, hyI2, hdiagEven, _hyloads2⟩ := hf2
          refine ⟨steps1 + steps2, y2, by omega, hfinTot,
            Or.inr ⟨hcrossEven, Or.inr ⟨hypc2, hyI2, hdiagEven⟩⟩, hy2st,
            hy2W, hloadsComp, hdataComp, hctrlComp, hy2bd, hstoresTot,
            hy2out.trans hy1out, hy2input.trans hy1input, hminComp, hpcComp⟩


/-- Row-loop minimality for the triangular fold finder: a hit in a single
row is either carried in the accumulator or is the first hit of the row. -/
theorem triangleRowLoop_find_min {n : ℕ} (q : Fin n → Fin n → Bool)
    (i : Fin n) :
    ∀ (rem j : ℕ) (h : j + rem = n) (_hij : i.val ≤ j)
      (acc : Option (Fin n × Fin n)) (x y : Fin n),
      triangleRowLoop (triangleFindStep q) i rem j h acc = some (x, y) →
      acc = some (x, y) ∨
      (acc = none ∧ x = i ∧ j ≤ y.val ∧ q i y = true ∧
        ∀ b : Fin n, j ≤ b.val → b.val < y.val → q i b = false) := by
  intro rem
  induction rem with
  | zero =>
      intro j h hij acc x y hfind
      simp only [triangleRowLoop] at hfind
      exact Or.inl hfind
  | succ rem ih =>
      intro j h hij acc x y hfind
      have hj : j < n := by omega
      rw [triangleRowLoop] at hfind
      cases acc with
      | some z =>
          have hstep : triangleFindStep q (some z) i ⟨j, hj⟩ = some z := rfl
          rw [hstep] at hfind
          rcases ih (j + 1) (by omega) (by omega) (some z) x y hfind with h | h
          · exact Or.inl h
          · cases h.1
      | none =>
          have hstep : triangleFindStep q none i ⟨j, hj⟩ =
              if decide (i.val ≤ j) && q i ⟨j, hj⟩ then some (i, ⟨j, hj⟩)
              else none := rfl
          rw [hstep] at hfind
          by_cases hhit : (decide (i.val ≤ j) && q i ⟨j, hj⟩) = true
          · rw [ite_eq_left hhit] at hfind
            rcases ih (j + 1) (by omega) (by omega) (some (i, ⟨j, hj⟩)) x y
              hfind with h | h
            · have hxy : (i, ⟨j, hj⟩) = (x, y) := Option.some.inj h
              obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. |>.mp hxy
              refine Or.inr ⟨rfl, rfl, le_rfl, ?_, ?_⟩
              · cases hq : q i ⟨j, hj⟩ with
                | false => simp [hq] at hhit
                | true => rfl
              · intro b hb1 hb2
                exact absurd hb2 (by show ¬ b.val < j; omega)
            · cases h.1
          · rw [ite_eq_right hhit] at hfind
            rcases ih (j + 1) (by omega) (by omega) none x y hfind with h | h
            · cases h
            · obtain ⟨_, hx, hjy, hq, hmin⟩ := h
              refine Or.inr ⟨rfl, hx, by omega, hq, ?_⟩
              intro b hb1 hb2
              by_cases hb1eq : b.val = j
              · have hb_eq : b = ⟨j, hj⟩ := Fin.eq_of_val_eq hb1eq
                subst hb_eq
                cases hqb : q i ⟨j, hj⟩ with
                | false => rfl
                | true => simp [hij, hqb] at hhit
              · exact hmin b (by omega) hb2

/-- Rows-loop minimality: a hit is either carried in the accumulator or is
the first hit at or after the starting row. -/
theorem triangleRowsLoop_find_min {n : ℕ} (q : Fin n → Fin n → Bool) :
    ∀ (rem i0 : ℕ) (h : i0 + rem = n) (acc : Option (Fin n × Fin n))
      (x y : Fin n),
      triangleRowsLoop (triangleFindStep q) rem i0 h acc = some (x, y) →
      acc = some (x, y) ∨
      (acc = none ∧ x.val ≤ y.val ∧ q x y = true ∧
        ∀ a b : Fin n, a.val ≤ b.val → i0 ≤ a.val →
          (a.val < x.val ∨ (a.val = x.val ∧ b.val < y.val)) →
          q a b = false) := by
  intro rem
  induction rem with
  | zero =>
      intro i0 h acc x y hfind
      simp only [triangleRowsLoop] at hfind
      exact Or.inl hfind
  | succ rem ih =>
      intro i0 h acc x y hfind
      have hi0 : i0 < n := by omega
      have hrowSome : ∀ (rc j : ℕ) (hh : j + rc = n) (z : Fin n × Fin n),
          triangleRowLoop (triangleFindStep q) ⟨i0, hi0⟩ rc j hh (some z) =
            some z := by
        intro rc
        induction rc with
        | zero => intro j hh z; simp only [triangleRowLoop]
        | succ rc ihrc =>
            intro j hh z
            have hj : j < n := by omega
            rw [triangleRowLoop]
            simp only [triangleFindStep]
            exact ihrc (j + 1) (by omega) z
      have hrowNone : ∀ (rc j : ℕ) (hh : j + rc = n) (hij : i0 ≤ j),
          triangleRowLoop (triangleFindStep q) ⟨i0, hi0⟩ rc j hh none = none →
          ∀ b : Fin n, j ≤ b.val → q ⟨i0, hi0⟩ b = false := by
        intro rc
        induction rc with
        | zero => intro j hh hij hnone b hb1; omega
        | succ rc ihrc =>
            intro j hh hij hnone b hb1
            have hj : j < n := by omega
            rw [triangleRowLoop] at hnone
            have hstep : triangleFindStep q none ⟨i0, hi0⟩ ⟨j, hj⟩ =
                if decide (i0 ≤ j) && q ⟨i0, hi0⟩ ⟨j, hj⟩
                  then some (⟨i0, hi0⟩, ⟨j, hj⟩) else none := rfl
            by_cases hb1eq : b.val = j
            · have hb_eq : b = ⟨j, hj⟩ := Fin.eq_of_val_eq hb1eq
              subst hb_eq
              rw [hstep] at hnone
              cases hq : q ⟨i0, hi0⟩ ⟨j, hj⟩ with
              | false => rfl
              | true =>
                  rw [ite_eq_left (by simp [hij, hq] :
                    (decide (i0 ≤ j) && q ⟨i0, hi0⟩ ⟨j, hj⟩) = true)] at hnone
                  rw [hrowSome rc (j + 1) (by omega)
                    (⟨i0, hi0⟩, ⟨j, hj⟩)] at hnone
                  exact absurd hnone (Option.some_ne_none _)
            · rw [hstep] at hnone
              by_cases hhit : (decide (i0 ≤ j) && q ⟨i0, hi0⟩ ⟨j, hj⟩) = true
              · rw [ite_eq_left hhit] at hnone
                rw [hrowSome rc (j + 1) (by omega)
                  (⟨i0, hi0⟩, ⟨j, hj⟩)] at hnone
                exact absurd hnone (Option.some_ne_none _)
              · rw [ite_eq_right hhit] at hnone
                exact ihrc (j + 1) (by omega) (by omega) hnone b (by omega)
      rw [triangleRowsLoop] at hfind
      cases acc with
      | some z =>
          rw [show triangleRow (triangleFindStep q) ⟨i0, hi0⟩ (some z) =
              some z from hrowSome (n - i0) i0 (by omega) z] at hfind
          rcases ih (i0 + 1) (by omega) (some z) x y hfind with h | h
          · exact Or.inl h
          · cases h.1
      | none =>
          cases hrowAcc : triangleRow (triangleFindStep q) ⟨i0, hi0⟩ none with
          | none =>
              rw [hrowAcc] at hfind
              rcases ih (i0 + 1) (by omega) none x y hfind with h | h
              · cases h
              · obtain ⟨_, hxy, hq, hmin⟩ := h
                refine Or.inr ⟨rfl, hxy, hq, ?_⟩
                intro a b hab ha0 heq
                by_cases ha0eq : a.val = i0
                · have ha_eq : a = ⟨i0, hi0⟩ := Fin.eq_of_val_eq ha0eq
                  subst ha_eq
                  exact hrowNone (n - i0) i0 (by omega) le_rfl hrowAcc b (by omega)
                · exact hmin a b hab (by omega) heq
          | some w =>
              rw [hrowAcc] at hfind
              have hrow := triangleRowLoop_find_min q ⟨i0, hi0⟩ (n - i0) i0
                (by omega) le_rfl none w.1 w.2 (by
                  simpa [triangleRow] using hrowAcc)
              rcases hrow with h | h
              · cases h
              · obtain ⟨_, hxw, hi0yw, hqw, hminw⟩ := h
                rcases ih (i0 + 1) (by omega) (some w) x y hfind with h2 | h2
                · have hwx : w = (x, y) := Option.some.inj h2
                  subst hwx
                  have hxw' : x = ⟨i0, hi0⟩ := hxw
                  have hqw' : q x y = true := by
                    rw [hxw']
                    exact hqw
                  refine Or.inr ⟨rfl, ?_, hqw', ?_⟩
                  · rw [hxw']
                    exact hi0yw
                  · intro a b hab ha0 heq
                    by_cases ha0eq : a.val = i0
                    · have ha_eq : a = ⟨i0, hi0⟩ := Fin.eq_of_val_eq ha0eq
                      subst ha_eq
                      rcases heq with heq | heq
                      · have heq' : i0 < i0 := by
                          rw [hxw'] at heq
                          exact heq
                        omega
                      · exact hminw b (by omega) heq.2
                    · rcases heq with heq | heq
                      · have heq' : a.val < i0 := by
                          rw [hxw'] at heq
                          exact heq
                        omega
                      · have heq' : a.val = i0 := by
                          rw [hxw'] at heq
                          exact heq.1
                        exact absurd heq' ha0eq
                · cases h2.1

/-- Row-major minimality of the triangular finder. -/
theorem triangleFind?_minimal {n : ℕ} (q : Fin n → Fin n → Bool)
    {i j : Fin n} (hfind : triangleFind? q = some (i, j)) :
    i.val ≤ j.val ∧ q i j = true ∧
    ∀ a b : Fin n, a.val ≤ b.val →
      (a.val < i.val ∨ (a.val = i.val ∧ b.val < j.val)) → q a b = false := by
  have hfind' : triangleRowsLoop (triangleFindStep q) n 0 (by omega) none =
      some (i, j) := hfind
  rcases triangleRowsLoop_find_min q n 0 (by omega) none i j hfind' with h | h
  · cases h
  · obtain ⟨_, hle, hq, hmin⟩ := h
    exact ⟨hle, hq, fun a b hab heq => hmin a b hab (Nat.zero_le _) heq⟩

/-- Diagonal finder characterization, hit case: the predicate holds at the
witness and at no earlier index. -/
theorem triangleFindDiagonal?_eq_some_of {n : ℕ} (p : Fin n → Bool)
    {i' : Fin n} (hpi : p i' = true)
    (hmin : ∀ a : Fin n, a.val < i'.val → p a = false) :
    triangleFindDiagonal? p = some i' := by
  classical
  cases hscan : triangleFindDiagonal? p with
  | none =>
      have hfalse := (triangleFindDiagonal?_eq_none_iff p).mp hscan i'
      rw [hpi] at hfalse
      cases hfalse
  | some j =>
      have hpj : p j = true := triangleFindDiagonal?_some_spec p hscan
      have hqscan : triangleFind? (fun a b => decide (a = b) && p a) =
          some (j, j) := by
        cases h2 : triangleFind? (fun a b => decide (a = b) && p a) with
        | none => simp [triangleFindDiagonal?, h2] at hscan
        | some ij =>
            have hfst : ij.1 = j := by
              simpa [triangleFindDiagonal?, h2] using hscan
            have hvalid := triangleFind?_some_spec _ h2
            have hq : (decide (ij.1 = ij.2) && p ij.1) = true := hvalid.2
            have hij : ij.1 = ij.2 := by
              by_contra hne
              simp [hne] at hq
            exact congrArg some (Prod.ext hfst (hij.symm.trans hfst))
      have hminj := (triangleFind?_minimal _ hqscan).2.2
      by_contra hne
      have hvalne : j.val ≠ i'.val :=
        fun hv => hne (congrArg some (Fin.eq_of_val_eq hv))
      rcases lt_or_gt_of_ne hvalne with hlt | hgt
      · have hfalse := hmin j hlt
        rw [hpj] at hfalse
        cases hfalse
      · have hfalse := hminj i' i' le_rfl (Or.inl hgt)
        simp [hpi] at hfalse

/-- The executable odd-diagonal scan equals `some i'` exactly on the
first-hit data. -/
theorem firstOddDiagonalExec?_eq_some_of {n m : ℕ} (hm : 1 ≤ m)
    (P : FormalQuadraticForm n m) {i' : Fin n}
    (hodd : (P s(i', i')).val % 2 = 1)
    (hmin : ∀ a : Fin n, a.val < i'.val → (P s(a, a)).val % 2 ≠ 1) :
    firstOddDiagonalExec? P = some i' := by
  rw [firstOddDiagonalExec_eq, ← firstOddDiagonalFast_eq hm]
  show triangleFindDiagonal? (fun i => decide ((P s(i, i)).val % 2 = 1)) =
    some i'
  apply triangleFindDiagonal?_eq_some_of
  · exact decide_eq_true hodd
  · intro a ha
    exact decide_eq_false_iff_not.mpr (hmin a ha)

/-- The executable odd-diagonal scan equals `none` when every diagonal
entry is even. -/
theorem firstOddDiagonalExec?_eq_none_of {n m : ℕ} (hm : 1 ≤ m)
    (P : FormalQuadraticForm n m)
    (heven : ∀ i' : Fin n, (P s(i', i')).val % 2 ≠ 1) :
    firstOddDiagonalExec? P = none := by
  rw [firstOddDiagonalExec_eq, ← firstOddDiagonalFast_eq hm]
  show triangleFindDiagonal? (fun i => decide ((P s(i, i)).val % 2 = 1)) =
    none
  rw [triangleFindDiagonal?_eq_none_iff]
  intro i'
  exact decide_eq_false_iff_not.mpr (heven i')


/-- Encoded zero at logical width. -/
theorem enc_w_zero {w m : ℕ} (hm : m ≤ w) :
    enc w (0 : ZMod (2 ^ m)) = BitVec.ofNat w 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [enc_toNat hm, BitVec.toNat_ofNat]
  simp

/-- Encoded logical negation of one: `enc w (-1)` at width `w - e`. -/
theorem enc_w_neg_one {w e : ℕ} (he : e < w) :
    enc w (-1 : ZMod (2 ^ (w - e))) =
      ((BitVec.ofNat w 0 - BitVec.ofNat w 1) <<< e) >>> e := by
  apply BitVec.eq_of_toNat_eq
  have hm : w - e ≤ w := by omega
  have h2m : (1 : ℕ) ≤ 2 ^ (w - e) := Nat.one_le_two_pow
  have hneg1 : (-1 : ZMod (2 ^ (w - e))).val = 2 ^ (w - e) - 1 := by
    have h1 : (-1 : ZMod (2 ^ (w - e))) =
        ((2 ^ (w - e) - 1 : ℕ) : ZMod (2 ^ (w - e))) := by
      rw [Nat.cast_sub h2m, Nat.cast_one, ZMod.natCast_self]
      simp
    rw [h1, ZMod.val_natCast_of_lt (by omega : 2 ^ (w - e) - 1 < 2 ^ (w - e))]
  rw [enc_toNat hm, hneg1, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft,
    BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have hAB : 2 ^ e * 2 ^ (w - e) = 2 ^ w := by
    rw [← pow_add]
    congr 1
    omega
  have hAw : (2 : ℕ) ^ e ≤ 2 ^ w :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hAe : 0 < 2 ^ e := Nat.two_pow_pos e
  have hmod : (2 ^ w - 1) * 2 ^ e % 2 ^ w = 2 ^ w - 2 ^ e := by
    have hrewrite : (2 ^ w - 1) * 2 ^ e =
        (2 ^ e - 1) * 2 ^ w + (2 ^ w - 2 ^ e) := by
      rw [Nat.sub_mul, Nat.sub_mul, Nat.one_mul, Nat.one_mul, Nat.mul_comm (2 ^ w) (2 ^ e)]
      have hP : 2 ^ w ≤ 2 ^ e * 2 ^ w :=
        Nat.le_mul_of_pos_left _ (Nat.two_pow_pos e)
      omega
    rw [hrewrite, Nat.add_comm ((2 ^ e - 1) * 2 ^ w) (2 ^ w - 2 ^ e),
      Nat.mul_comm (2 ^ e - 1) (2 ^ w), Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega : 2 ^ w - 2 ^ e < 2 ^ w)]
  have hdiv : (2 ^ w - 2 ^ e) / 2 ^ e = 2 ^ (w - e) - 1 := by
    have hrewrite : 2 ^ w - 2 ^ e = 2 ^ e * (2 ^ (w - e) - 1) := by
      rw [Nat.mul_sub, Nat.mul_one, ← hAB]
    rw [hrewrite, Nat.mul_div_cancel_left _ (Nat.two_pow_pos e)]
  have h2w : (1 : ℕ) < 2 ^ w := Nat.one_lt_two_pow_iff.mpr (by omega)
  simp only [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt h2w, Nat.zero_mod, add_zero,
    Nat.mod_eq_of_lt (show 2 ^ w - 1 < 2 ^ w by omega), hmod, hdiv]

/-- Inverse-Newton setup (labels 419–426): eight steps arranging
`(A, B, C) = (0, a, -1)` at logical width `w - e` and tag 1 in `rDiff`. -/
theorem ramNewton1Setup_correct {n w e : ℕ} (_hn : 1 ≤ n) (hw : 1 ≤ w)
    (he : e < w) {i : Fin n} {a : ZMod (2 ^ (w - e))} (s : RamState n w)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 419)
    (hi : s.ctrl rI = i.val) (hN : s.ctrl rN = n) (hOne : s.ctrl rOne = 1)
    (hE : s.ctrl rE = e) (hM : s.ctrl rM = w - e) (hW : s.ctrl rW = w)
    (hZero : s.data dZero = BitVec.ofNat w 0) (hbd : CtrlBounded s)
    (hcell : s.data dCell = enc w a) :
    ∃ y : RamState n w, runStepsAt ramInstrAt2 8 s = y ∧ y.pc = pcNewton ∧
      y.st = RamStatus.running ∧
      y.data dAcc = enc w (0 : ZMod (2 ^ (w - e))) ∧
      y.data dCell = enc w a ∧
      y.data dX = enc w (-1 : ZMod (2 ^ (w - e))) ∧
      y.ctrl rDiff = 1 ∧ y.ctrl rMid = w - (w - e) ∧
      y.ctrl rI = i.val ∧ y.ctrl rM = w - e ∧ y.ctrl rN = n ∧
      y.ctrl rE = e ∧ y.ctrl rOne = 1 ∧ y.ctrl rW = w ∧
      (∀ d : Fin 8, d ≠ dAcc → d ≠ dX → y.data d = s.data d) ∧
      (∀ c : Fin 16, c ≠ rDiff → c ≠ rMid → y.ctrl c = s.ctrl c) ∧
      loadAddrsAt ramInstrAt2 8 s = [] ∧ storeAddrsAt ramInstrAt2 8 s = [] ∧
      y.input = s.input ∧ y.output = s.output ∧ CtrlBounded y ∧
      (∀ q, q < 8 → (runStepsAt ramInstrAt2 q s).st = RamStatus.running) ∧
      newtonEntriesAt ramInstrAt2 8 s = 0 := by
  have f419 : ramInstrAt2 419 = .constD dAcc 0 := rfl
  have f420 : ramInstrAt2 420 = .constD dX 1 := rfl
  have f421 : ramInstrAt2 421 = .subD dX dZero dX := rfl
  have f422 : ramInstrAt2 422 = .shlD dX dX rE := rfl
  have f423 : ramInstrAt2 423 = .shrD dX dX rE := rfl
  have f424 : ramInstrAt2 424 = .constC rDiff 1 := rfl
  have f425 : ramInstrAt2 425 = .movC rMid rE := rfl
  have f426 : ramInstrAt2 426 = .jump 71 := rfl
  have sm : 1 < ctrlBound n w := lt_of_le_of_lt hw (w_lt_ctrlBound n w)
  have sub : w - (w-e) = e := by omega
  refine ⟨runStepsAt ramInstrAt2 8 s,rfl,?_⟩
  simp only [← and_assoc]
  refine ⟨⟨⟨?_,runStepsAt_ctrlBounded hbd⟩,runningBeforeReadExit ?_⟩,
    newtonEntriesAt_eq_zero_of_pc_ne _ _ _ (show ReadPrefix ramInstrAt2 (fun _ pc => pc ≠ 71) 8 s from ?_).atStep⟩ <;>
    simp +decide only [runStepsAt,loadAddrsAt,storeAddrsAt,ReadPrefix,stepAt,ramNextPc,Function.update_apply,
      Nat.reduceAdd,↓reduceIte,List.nil_append,true_and,and_true,f419,f420,f421,f422,f423,f424,f425,
      f426,hrun,hpc,hi,hN,hOne,hE,hM,hW,hZero,hcell,he,sm,enc_w_zero (Nat.sub_le w e),
      enc_w_neg_one he,pcNewton,sub]
  repeat' first | constructor | (intros; simp_all only [↓reduceIte])

/-- Tag-1 return segment (labels 373, 572, 574, 575): reinitialize `dZero`
and save the Newton inverse output `.1` from `dSh1` into the live register
`dOne`, landing at the diagonal-content setup label 576. -/
theorem ramNewton1Ret_correct {n w : ℕ} {inv : BitVec w} (s : RamState n w)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 373)
    (hsh1 : s.data dSh1 = inv) (hbd : CtrlBounded s) :
    ∃ y : RamState n w, runStepsAt ramInstrAt2 4 s = y ∧ y.pc = 576 ∧
      y.st = RamStatus.running ∧ y.data dOne = inv ∧
      y.data dZero = BitVec.ofNat w 0 ∧
      (∀ d : Fin 8, d ≠ dOne → d ≠ dZero → y.data d = s.data d) ∧
      (∀ c : Fin 16, y.ctrl c = s.ctrl c) ∧
      loadAddrsAt ramInstrAt2 4 s = [] ∧ storeAddrsAt ramInstrAt2 4 s = [] ∧
      y.input = s.input ∧ y.output = s.output ∧ CtrlBounded y ∧
      (∀ q, q < 4 → (runStepsAt ramInstrAt2 q s).st = RamStatus.running) ∧
      newtonEntriesAt ramInstrAt2 4 s = 0 := by
  have f373 : ramInstrAt2 373 = .jump 572 := rfl
  have f572 : ramInstrAt2 572 = .jump 574 := rfl
  have f574 : ramInstrAt2 574 = .constD dZero 0 := rfl
  have f575 : ramInstrAt2 575 = .movD dOne dSh1 := rfl
  refine ⟨runStepsAt ramInstrAt2 4 s,rfl,?_⟩
  simp only [← and_assoc]
  refine ⟨⟨⟨?_,runStepsAt_ctrlBounded hbd⟩,runningBeforeReadExit ?_⟩,
    newtonEntriesAt_eq_zero_of_pc_ne _ _ _ (show ReadPrefix ramInstrAt2 (fun _ pc => pc ≠ 71) 4 s from ?_).atStep⟩ <;>
    simp +decide only [runStepsAt,loadAddrsAt,storeAddrsAt,ReadPrefix,stepAt,ramNextPc,Function.update_apply,
      Nat.reduceAdd,↓reduceIte,List.nil_append,true_and,and_true,f373,f572,f574,f575,hrun,hpc,
      hsh1]
  intros; simp_all only [↓reduceIte]

/-- The inverse Newton block from the diagonal hit at 419 to the
diagonal-content setup at 576: setup `(0, a, -1)`, coupled Newton, tag-1
dispatch, and the return segment saving the inverse into `dOne`. -/
theorem ramDiagNewton1_correct {n w e : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (he : e < w) (Q : FormalQuadraticForm n w) {i : Fin n} {a : ZMod (2 ^ (w - e))} (s : RamState n w)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 419)
    (hi : s.ctrl rI = i.val) (hN : s.ctrl rN = n) (hOne : s.ctrl rOne = 1)
    (hE : s.ctrl rE = e) (hM : s.ctrl rM = w - e) (hW : s.ctrl rW = w)
    (hZero : s.data dZero = BitVec.ofNat w 0)
    (_hinput : s.input = packedInput Q) (hbd : CtrlBounded s)
    (houtput : s.output = [])
    (hcell : s.data dCell = enc w a) :
    ∃ (steps : ℕ) (y : RamState n w),
      steps ≤ 34 + 52 * Nat.clog 2 (w - e) ∧
      runStepsAt ramInstrAt2 steps s = y ∧ y.pc = 576 ∧
      y.st = RamStatus.running ∧
      y.data dOne = enc w (newtonInverse (w - e) a) ∧
      y.data dZero = BitVec.ofNat w 0 ∧
      y.ctrl rI = i.val ∧ y.ctrl rM = w - e ∧ y.ctrl rN = n ∧
      y.ctrl rE = e ∧ y.ctrl rOne = 1 ∧ y.ctrl rW = w ∧
      loadAddrsAt ramInstrAt2 steps s = [] ∧
      storeAddrsAt ramInstrAt2 steps s = [] ∧
      y.input = s.input ∧ y.output = [] ∧ CtrlBounded y ∧
      (∀ q, q < steps →
        (runStepsAt ramInstrAt2 q s).st = RamStatus.running) ∧
      newtonEntriesAt ramInstrAt2 steps s = 1 := by
  have hm1 : 1 ≤ w - e := by omega
  have hmle : w - e ≤ w := by omega
  obtain ⟨x1, hfin1, hpc1, hst1, hacc1, hcell1, hx1, hdiff1, hmid1, hi1,
    hm1', hn1, he1, hone1, hw1, hdata1, hctrl1, hloads1, hstores1, hinput1,
    houtput1, hb1, hmin1, hent1⟩ :=
    ramNewton1Setup_correct hn hw he s hrun hpc hi hN hOne hE hM hW hZero hbd
      hcell
  obtain ⟨_stepsN, yN, hstepsN, hyNfin, hyNpc, hyNst, hyNT, hyNU, hyNT2, hyNU2, hyNacc,
    hyNcell, hyNx, hyNM, hyNN, hyNW, hyNE, hyNI, hyNR, hyNDiff, hyNZero, hyNOne,
    hyNMid, hyNbd, hyNpcLt, hyNloads, hyNstores, hyNout, hyNinput, hyNmin, hyNpc71⟩ :=
    ramNewton_correct hm1 hmle 0 a (-1) x1 hst1 hpc1 hm1' hone1 hmid1 hacc1
      hcell1 hx1 hb1
  have hyNDiff1 : yN.ctrl rDiff = 1 := hyNDiff.trans hdiff1
  have hyNfin' : runStepsAt ramInstrAt2 (14 + 52 * Nat.clog 2 (w - e)) x1 = yN := by
    rw [← hstepsN]
    exact hyNfin
  have hyNstores' : storeAddrsAt ramInstrAt2 (14 + 52 * Nat.clog 2 (w - e)) x1 = [] := by
    rw [← hstepsN]
    exact hyNstores
  have hyNloads' : loadAddrsAt ramInstrAt2 (14 + 52 * Nat.clog 2 (w - e)) x1 = [] := by
    rw [← hstepsN]
    exact hyNloads
  have hyNmin' : ∀ q, q < 14 + 52 * Nat.clog 2 (w - e) →
      (runStepsAt ramInstrAt2 q x1).st = RamStatus.running := by
    intro q hq
    exact hyNmin q (by omega)
  obtain ⟨stepsD, yD, hstepsD, hyDfin, hyDst, hyDpc, hyDdata, hyDctrl, hyDbd,
    hyDloads, hyDstores, hyDout, hyDmin, hyDpc71⟩ :=
    ramNewtonDispatch_correct yN hyNst hyNpc (by omega) hyNbd
  have hyDpc1 : yD.pc = 373 := by
    simp [hyDpc, hyNDiff1, pcRet1]
  have hyDsh1 : yD.data dSh1 = enc w (newtonInverse (w - e) a) := by
    have e1 : yD.data dSh1 = yN.data dSh1 := hyDdata dSh1
    rw [e1, hyNT2]
    rfl
  obtain ⟨y, hfinR, hpcR, hstR, hdone, hdzeroR, hdataR, hctrlR, hloadsR,
    hstoresR, hinputR, houtputR, hbR, hminR, hentR⟩ :=
    ramNewton1Ret_correct yD hyDst hyDpc1 hyDsh1 hyDbd
  have hfinTot : runStepsAt ramInstrAt2
      (8 + (14 + 52 * Nat.clog 2 (w - e)) + stepsD + 4) s = y := by
    rw [runStepsAt_add, runStepsAt_add, runStepsAt_add, hfin1, hyNfin', hyDfin]
    exact hfinR
  have hstoresTot : storeAddrsAt ramInstrAt2
      (8 + (14 + 52 * Nat.clog 2 (w - e)) + stepsD + 4) s = [] := by
    rw [storeAddrsAt_add, storeAddrsAt_add, storeAddrsAt_add,
      runStepsAt_add ramInstrAt2 (8 + (14 + 52 * Nat.clog 2 (w - e))) stepsD s,
      runStepsAt_add ramInstrAt2 8 (14 + 52 * Nat.clog 2 (w - e)) s,
      hfin1, hyNfin', hyDfin, hstores1, hyNstores', hyDstores, hstoresR]
    rfl
  have hloadsTot : loadAddrsAt ramInstrAt2
      (8 + (14 + 52 * Nat.clog 2 (w - e)) + stepsD + 4) s = [] := by
    rw [loadAddrsAt_add, loadAddrsAt_add, loadAddrsAt_add,
      runStepsAt_add ramInstrAt2 (8 + (14 + 52 * Nat.clog 2 (w - e))) stepsD s,
      runStepsAt_add ramInstrAt2 8 (14 + 52 * Nat.clog 2 (w - e)) s,
      hfin1, hyNfin', hyDfin, hloads1, hyNloads', hyDloads, hloadsR]
    rfl
  have hyI : y.ctrl rI = i.val := by
    have e1 : y.ctrl rI = yD.ctrl rI := hctrlR rI
    have e2 : yD.ctrl rI = yN.ctrl rI := hyDctrl rI (by decide) (by decide)
    exact e1.trans (e2.trans (hyNI.trans hi1))
  have hyM : y.ctrl rM = w - e := by
    have e1 : y.ctrl rM = yD.ctrl rM := hctrlR rM
    have e2 : yD.ctrl rM = yN.ctrl rM := hyDctrl rM (by decide) (by decide)
    exact e1.trans (e2.trans (hyNM.trans hm1'))
  have hyN' : y.ctrl rN = n := by
    have e1 : y.ctrl rN = yD.ctrl rN := hctrlR rN
    have e2 : yD.ctrl rN = yN.ctrl rN := hyDctrl rN (by decide) (by decide)
    exact e1.trans (e2.trans (hyNN.trans hn1))
  have hyE : y.ctrl rE = e := by
    have e1 : y.ctrl rE = yD.ctrl rE := hctrlR rE
    have e2 : yD.ctrl rE = yN.ctrl rE := hyDctrl rE (by decide) (by decide)
    exact e1.trans (e2.trans (hyNE.trans he1))
  have hyOne : y.ctrl rOne = 1 := by
    have e1 : y.ctrl rOne = yD.ctrl rOne := hctrlR rOne
    have e2 : yD.ctrl rOne = yN.ctrl rOne := hyDctrl rOne (by decide) (by decide)
    exact e1.trans (e2.trans hyNOne)
  have hyW : y.ctrl rW = w := by
    have e1 : y.ctrl rW = yD.ctrl rW := hctrlR rW
    have e2 : yD.ctrl rW = yN.ctrl rW := hyDctrl rW (by decide) (by decide)
    exact e1.trans (e2.trans (hyNW.trans hw1))
  have hyDinput : yD.input = yN.input := by
    rw [← hyDfin]
    exact runStepsAt_input ramInstrAt2 stepsD yN
  have hinputTot : y.input = s.input :=
    hinputR.trans (hyDinput.trans (hyNinput.trans hinput1))
  have houtputTot : y.output = [] :=
    (houtputR.trans (hyDout.trans (hyNout.trans houtput1))).trans houtput
  have hentN : newtonEntriesAt ramInstrAt2 (14 + 52 * Nat.clog 2 (w - e)) x1 = 1 := by
    apply newtonEntriesAt_eq_one_of_pc
    · omega
    · exact hpc1
    · exact hst1
    · intro q hq hq0
      exact hyNpc71 q (by omega) hq0
  have hcumN : runStepsAt ramInstrAt2 (8 + (14 + 52 * Nat.clog 2 (w - e))) s = yN := by
    rw [runStepsAt_add, hfin1]
    exact hyNfin'
  have hcumD : runStepsAt ramInstrAt2 (8 + (14 + 52 * Nat.clog 2 (w - e)) + stepsD) s = yD := by
    rw [runStepsAt_add, hcumN]
    exact hyDfin
  have hentTot : newtonEntriesAt ramInstrAt2
      (8 + (14 + 52 * Nat.clog 2 (w - e)) + stepsD + 4) s = 1 := by
    rw [newtonEntriesAt_add, newtonEntriesAt_add, newtonEntriesAt_add, hcumD, hentR,
      hcumN, newtonEntriesAt_eq_zero_of_pc_ne ramInstrAt2 stepsD yN hyDpc71, hfin1,
      hentN, hent1]
  refine ⟨8 + (14 + 52 * Nat.clog 2 (w - e)) + stepsD + 4, y, by omega,
    hfinTot, hpcR, hstR, hdone, hdzeroR, hyI, hyM, hyN', hyE, hyOne, hyW,
    hloadsTot, hstoresTot, hinputTot, houtputTot, hbR, ?_, hentTot⟩
  · intro q hq
    by_cases hq8 : q < 8
    · exact hmin1 q hq8
    · by_cases hqN : q < 8 + (14 + 52 * Nat.clog 2 (w - e))
      · rw [show q = 8 + (q - 8) by omega, runStepsAt_add, hfin1]
        exact hyNmin' (q - 8) (by omega)
      · by_cases hqD : q < 8 + (14 + 52 * Nat.clog 2 (w - e)) + stepsD
        · rw [show q = (8 + (14 + 52 * Nat.clog 2 (w - e))) + (q - (8 + (14 + 52 * Nat.clog 2 (w - e)))) by omega,
            runStepsAt_add, runStepsAt_add, hfin1, hyNfin']
          exact hyDmin (q - (8 + (14 + 52 * Nat.clog 2 (w - e)))) (by omega)
        · rw [show q = (8 + (14 + 52 * Nat.clog 2 (w - e)) + stepsD) +
            (q - (8 + (14 + 52 * Nat.clog 2 (w - e)) + stepsD)) by omega,
            runStepsAt_add, runStepsAt_add, runStepsAt_add, hfin1, hyNfin',
            hyDfin]
          exact hminR (q - (8 + (14 + 52 * Nat.clog 2 (w - e)) + stepsD))
            (by omega)


/-- Partial diagonal OR accumulator over the first `j` diagonal entries. -/
def diagAccNat {n m : ℕ} (S : FormalQuadraticForm n m) (j : ℕ) : ℕ :=
  (List.range' 0 j).foldl
    (fun a t => if h : t < n then a ||| (S s(⟨t, h⟩, ⟨t, h⟩)).val else a) 0

theorem diagAccNat_zero {n m : ℕ} (S : FormalQuadraticForm n m) :
    diagAccNat S 0 = 0 := rfl

theorem diagAccNat_succ {n m : ℕ} (S : FormalQuadraticForm n m) {j : ℕ}
    (hj : j < n) :
    diagAccNat S (j + 1) =
      diagAccNat S j ||| (S s(⟨j, hj⟩, ⟨j, hj⟩)).val := by
  have h1 : List.range' 0 (j + 1) = List.range' 0 j ++ [j] := by
    rw [← List.range'_append (s := 0) (m := j) (n := 1) (step := 1)]
    simp
  unfold diagAccNat
  rw [h1, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil]
  rw [dite_eq_left hj]

theorem diagAccNat_lt {n m : ℕ} (S : FormalQuadraticForm n m) :
    ∀ {j : ℕ}, j ≤ n → diagAccNat S j < 2 ^ m := by
  intro j
  induction j with
  | zero =>
      intro _
      simp [diagAccNat]
  | succ j ih =>
      intro hj
      have hjlt : j < n := by omega
      rw [diagAccNat_succ S hjlt]
      exact Nat.or_lt_two_pow (ih (by omega)) (ZMod.val_lt _)

theorem diagAccNat_eq_diagonalBits {n m : ℕ} (S : FormalQuadraticForm n m) :
    diagAccNat S n = diagonalBits S := by
  rw [diagonalBits_eq_diagonalFold]
  have aux : ∀ (rem i : ℕ) (h : i + rem = n) (a : ℕ),
      (List.range' i rem).foldl
          (fun a t => if h : t < n then a ||| (S s(⟨t, h⟩, ⟨t, h⟩)).val else a)
          a =
        diagonalFoldLoop (fun a i => a ||| (S s(i, i)).val) rem i h a := by
    intro rem
    induction rem with
    | zero => intro i h a; simp [diagonalFoldLoop]
    | succ rem ih =>
        intro i h a
        have hi : i < n := by omega
        simp only [List.range'_succ, List.foldl_cons, dite_eq_left hi,
          diagonalFoldLoop]
        exact ih (i + 1) (by omega) _
  unfold diagAccNat diagonalFold
  exact aux n 0 (by omega) 0

/-- Diagonal-content setup (labels 576–579): save the pivot in `rCursor`,
zero the scan index and the OR accumulator, branch to the loop head 488. -/
theorem ramDiagContentSetup_correct {n w e : ℕ} (_hn : 1 ≤ n) (_hw : 1 ≤ w)
    (he : e < w) (Q : FormalQuadraticForm n w) {pivot : Fin n}
    {inv : BitVec w} (s : RamState n w)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 576)
    (hi : s.ctrl rI = pivot.val) (hN : s.ctrl rN = n) (hOne : s.ctrl rOne = 1)
    (hE : s.ctrl rE = e) (hM : s.ctrl rM = w - e) (hW : s.ctrl rW = w)
    (hZero : s.data dZero = BitVec.ofNat w 0) (hinv : s.data dOne = inv)
    (hbd : CtrlBounded s) (houtput : s.output = []) :
    ∃ y : RamState n w, runStepsAt ramInstrAt2 4 s = y ∧ y.pc = 488 ∧
      y.st = RamStatus.running ∧ y.ctrl rI = 0 ∧
      y.ctrl rCursor = pivot.val ∧
      y.data dSh1 =
        BitVec.ofNat w (diagAccNat (squareTarget (activeFormAt Q e he.le) pivot) 0) ∧
      y.data dOne = inv ∧ y.data dZero = BitVec.ofNat w 0 ∧
      y.ctrl rN = n ∧ y.ctrl rOne = 1 ∧ y.ctrl rE = e ∧
      y.ctrl rM = w - e ∧ y.ctrl rW = w ∧
      loadAddrsAt ramInstrAt2 4 s = [] ∧ storeAddrsAt ramInstrAt2 4 s = [] ∧
      y.input = s.input ∧ y.output = [] ∧ CtrlBounded y ∧
      (∀ q, q < 4 → (runStepsAt ramInstrAt2 q s).st = RamStatus.running) ∧
      newtonEntriesAt ramInstrAt2 4 s = 0 := by
  have f576 : ramInstrAt2 576 = .movC rCursor rI := rfl
  have f577 : ramInstrAt2 577 = .constC rI 0 := rfl
  have f578 : ramInstrAt2 578 = .constD dSh1 0 := rfl
  have f579 : ramInstrAt2 579 = .jump 488 := rfl
  have ok : 0 < ctrlBound n w := lt_of_lt_of_le (by decide) (le_512_ctrlBound n w)
  refine ⟨runStepsAt ramInstrAt2 4 s,rfl,?_⟩
  simp only [← and_assoc]
  refine ⟨⟨⟨?_,runStepsAt_ctrlBounded hbd⟩,runningBeforeReadExit ?_⟩,
    newtonEntriesAt_eq_zero_of_pc_ne _ _ _ (show ReadPrefix ramInstrAt2 (fun _ pc => pc ≠ 71) 4 s from ?_).atStep⟩ <;>
    simp +decide only [runStepsAt,loadAddrsAt,storeAddrsAt,ReadPrefix,stepAt,ramNextPc,Function.update_apply,
      Nat.reduceAdd,↓reduceIte,List.nil_append,and_true,f576,f577,f578,f579,hrun,hpc,hi,hN,
      hOne,hE,hM,hW,hZero,hinv,houtput,diagAccNat_zero,ok]



private theorem orTail {n w j : ℕ} (x : RamState n w)
    (pc : x.pc = 363) (st : x.st = .running) (hi : x.ctrl rI = j)
    (one : x.ctrl rOne = 1) (inc : j+1 < ctrlBound n w)
    (zero : x.data dZero = BitVec.ofNat w 0) :
    ∃ y, DPath x y 6 [] 0 ∧ y.pc = 488 ∧ y.st = .running ∧ y.ctrl rI = j+1 ∧
      y.data dSh1 = x.data dSh1 ||| x.data dCell ∧
      (∀ d, d ≠ dSh1 → d ≠ dTmp → y.data d = x.data d) ∧
      ∀ c, c ≠ rCond → c ≠ rI → y.ctrl c = x.ctrl c := by
  have f363 : ramInstrAt2 363 = .jump 482 := rfl
  have f482 : ramInstrAt2 482 = .constD dTmp 0 := rfl
  have f483 : ramInstrAt2 483 = .eqD rCond dZero dTmp := rfl
  have f484 : ramInstrAt2 484 = .jumpIfC rCond 486 := rfl
  have f486 : ramInstrAt2 486 = .orD dSh1 dCell := rfl
  have f487 : ramInstrAt2 487 = .addC rI rI rOne := rfl

  refine ⟨_,DPath.ofLocal ?_ ?_ ?_,?_⟩ <;>
    simp +decide only [runStepsAt,stepAt,ramNextPc,loadAddrsAt,storeAddrsAt,ReadPrefix,
      Function.update_apply,Nat.reduceAdd,↓reduceIte,List.nil_append,true_and,and_true,
      pc,st,hi,one,zero,inc,f363,f482,f483,f484,f486,f487]
  exact ⟨fun d t u => by simp [t,u],fun c t u => by simp [t,u]⟩

/-- Diagonal OR loop (labels 488–490 head, body 580–487): OR-accumulates
the diagonal of `squareTarget P pivot` over rows `j … n-1` with four packed
reads per row, exiting at 582. -/
theorem ramDiagContentLoop_correct {n w e : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (he : e < w) (Q : FormalQuadraticForm n w) {pivot : Fin n}
    {inv : BitVec w} :
    ∀ (rem j : ℕ) (_h : j + rem = n) (s : RamState n w),
      s.pc = 488 → s.st = RamStatus.running → s.ctrl rI = j →
      s.ctrl rN = n → s.ctrl rOne = 1 → s.ctrl rE = e →
      s.ctrl rM = w - e → s.ctrl rW = w → s.ctrl rCursor = pivot.val →
      s.data dZero = BitVec.ofNat w 0 → s.data dOne = inv →
      s.data dSh1 =
        BitVec.ofNat w (diagAccNat (squareTarget (activeFormAt Q e he.le) pivot) j) →
      s.input = packedInput Q → s.output = [] → CtrlBounded s →
      ∃ (steps : ℕ) (y : RamState n w),
        steps ≤ 122 * rem + 3 ∧
        runStepsAt ramInstrAt2 steps s = y ∧ y.pc = 582 ∧
        y.st = RamStatus.running ∧ y.ctrl rI = n ∧
        y.ctrl rCursor = pivot.val ∧
        y.data dSh1 =
          BitVec.ofNat w (diagonalBits (squareTarget (activeFormAt Q e he.le) pivot)) ∧
        y.data dOne = inv ∧ y.data dZero = BitVec.ofNat w 0 ∧
        y.ctrl rN = n ∧ y.ctrl rE = e ∧ y.ctrl rM = w - e ∧
        y.ctrl rW = w ∧ y.ctrl rOne = 1 ∧
        loadAddrsAt ramInstrAt2 steps s =
          (List.range' j rem).flatMap
            (fun t => [triAddr n t t, triAddr n pivot.val t,
              triAddr n pivot.val t, triAddr n pivot.val pivot.val]) ∧
        (∀ d : Fin 8, d ≠ dSh1 → d ≠ dCell → d ≠ dAcc → d ≠ dX →
          d ≠ dTmp → d ≠ dOut → y.data d = s.data d) ∧
        (∀ c : Fin 16, c ≠ rCond → c ≠ rRowEnd → c ≠ rI → c ≠ rLo →
          c ≠ rHi → c ≠ rDiff → c ≠ rTmp → c ≠ rTmp2 → c ≠ rMid →
          c ≠ rAddr → c ≠ rW → c ≠ rE → y.ctrl c = s.ctrl c) ∧
        storeAddrsAt ramInstrAt2 steps s = [] ∧
        y.input = s.input ∧ y.output = [] ∧ CtrlBounded y ∧
        (∀ q, q < steps →
          (runStepsAt ramInstrAt2 q s).st = RamStatus.running) ∧
        (∀ q, q < steps → (runStepsAt ramInstrAt2 q s).pc ≠ 71) := by
  intro rem
  induction rem with
  | zero =>
      intro j hjn s hpc hrun hI hN hOne hE hM hW hPiv hZero hinv hSh1 hinput houtput hbd
      obtain ⟨a4,head,pa,sa,da,row,ca⟩ := diagHead s hrun hI hN 488 580 582 191 hpc
        (by decide) (by decide) rfl rfl rfl rfl rfl
      have eq : j = n := by omega
      simp only [eq,lt_self_iff_false,↓reduceIte] at head pa
      refine ⟨3,a4,by omega,head.run,pa,sa,(ca rI (by decide) (by decide)).trans (hI.trans eq),(ca rCursor (by decide) (by decide)).trans hPiv,?_,
        (congrFun da _).trans hinv,(congrFun da _).trans hZero,
        (ca rN (by decide) (by decide)).trans hN,(ca rE (by decide) (by decide)).trans hE,(ca rM (by decide) (by decide)).trans hM,(ca rW (by decide) (by decide)).trans hW,(ca rOne (by decide) (by decide)).trans hOne,head.loads,
        fun d _ _ _ _ _ _ => congrFun da d,fun c a b _ _ _ _ _ _ _ _ _ _ => ca c a b,
        head.stores,head.input,head.output.trans houtput,head.bd hbd,head.running sa,head.safe sa⟩
      rw [da,hSh1,eq,diagAccNat_eq_diagonalBits]
  | succ rem ih =>
      intro j hjn s hpc hrun hI hN hOne hE hM hW hPiv hZero hinv hSh1 hinput houtput hbd
      obtain ⟨a4,head,pa,sa,da,row,ca⟩ := diagHead s hrun hI hN 488 580 582 191 hpc
        (by decide) (by decide) rfl rfl rfl rfl rfl
      have hjlt : j < n := by omega
      rw [ite_eq_left hjlt] at head pa
      have ha4I := (ca rI (by decide) (by decide)).trans hI
      have ha4R := row hjlt
      have hbA4 : CtrlBounded a4 := head.run ▸ runStepsAt_ctrlBounded hbd
      have ha4input : a4.input = packedInput Q :=
        (show a4.input = s.input from head.run ▸ runStepsAt_input ramInstrAt2 4 s).trans hinput
      have ha4One := (ca rOne (by decide) (by decide)).trans hOne
      obtain ⟨steps1,y1,hsteps1,hfin1,hpc1,hst1,hcell1,hrW1,hrI1,hPiv1,hM1,hN1,hE1,
        hloads1,hdata1,hctrl1,hstores1,houtput1,_,_,_,hpcSq⟩ :=
        ramSquareTarget_correct hn hw he Q pivot ⟨j,hjlt⟩ ⟨j,hjlt⟩ a4 sa pa ha4I ha4R
          ((ca _ (by decide) (by decide)).trans hPiv) ((ca _ (by decide) (by decide)).trans hN)
          ha4One ((ca _ (by decide) (by decide)).trans hE) ((ca _ (by decide) (by decide)).trans hM)
          ((ca _ (by decide) (by decide)).trans hW) ha4input hbA4
      have square : NewtonFreePath a4 y1 steps1 [triAddr n j j,triAddr n pivot.val j,
          triAddr n pivot.val j,triAddr n pivot.val pivot.val] :=
        ⟨hfin1,hloads1,hstores1,newtonEntriesAt_eq_zero_of_pc_ne _ _ _ hpcSq⟩
      rw [(squareTargetCoefficientExecute_contract Q he.le he pivot ⟨j,hjlt⟩ ⟨j,hjlt⟩).1] at hcell1
      have keep (dd : Fin 8) (l : dd = dOne ∨ dd = dZero ∨ dd = dSh1) :
          y1.data dd = s.data dd := by
        refine (hdata1 dd ?_ ?_ ?_ ?_ ?_).trans (congrFun da dd)
        all_goals rcases l with h|h|h <;> rw [h] <;> decide
      have hy1One : y1.ctrl rOne = 1 :=
        (hctrl1 rOne (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)).trans ha4One

      obtain ⟨z,tail,pz,sz,iz,acc,dz,cz⟩ := orTail y1 hpc1 hst1 hrI1 hy1One
        (lt_of_le_of_lt hjlt (n_lt_ctrlBound n w)) ((keep dZero (by simp)).trans hZero)
      have path := (head.join square).join tail
      have fd := fun d a b c e f g =>
        (dz d a f).trans ((hdata1 d b c e f g).trans (congrFun da d))
      have fc := fun c a b i d e f g h l m u v =>
        (cz c a i).trans ((hctrl1 c u i b d e f g h l m a v).trans (ca c a b))
      have hmle := Nat.sub_le w e
      have nextAcc : z.data dSh1 =
          BitVec.ofNat w (diagAccNat (squareTarget (activeFormAt Q e he.le) pivot) (j + 1)) := by
        have hy1sh1 := (keep dSh1 (by simp)).trans hSh1
        have haccLt : diagAccNat (squareTarget (activeFormAt Q e he.le) pivot) j <
            2 ^ (w - e) :=
          diagAccNat_lt _ (by omega)
        have hvalLt : (squareTarget (activeFormAt Q e he.le) pivot
            s(⟨j, hjlt⟩, ⟨j, hjlt⟩)).val < 2 ^ (w - e) := ZMod.val_lt _
        apply BitVec.eq_of_toNat_eq
        rw [acc, BitVec.toNat_or, hy1sh1, hcell1,
          BitVec.toNat_ofNat, enc_toNat hmle,
          Nat.mod_eq_of_lt (show diagAccNat (squareTarget (activeFormAt Q e he.le) pivot) j
            < 2 ^ w by
            exact lt_of_lt_of_le haccLt (pow_le_pow_right₀ (by norm_num) hmle)),
          diagAccNat_succ _ hjlt, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (show diagAccNat (squareTarget (activeFormAt Q e he.le) pivot) j |||
              (squareTarget (activeFormAt Q e he.le) pivot s(⟨j, hjlt⟩, ⟨j, hjlt⟩)).val
            < 2 ^ w by
            exact lt_of_lt_of_le (Nat.or_lt_two_pow haccLt hvalLt)
              (pow_le_pow_right₀ (by norm_num) hmle))]

      obtain ⟨m,r,hm,run,pr,sr,ir,piv,accR,invR,zeroR,nR,eR,mR,wR,oR,lr,dr,cr,tr,_,_,br,_,nr⟩ :=
        ih (j+1) (by omega) z pz sz iz ((cz rN (by decide) (by decide)).trans hN1)
          ((cz rOne (by decide) (by decide)).trans hy1One) ((cz rE (by decide) (by decide)).trans hE1)
          ((cz rM (by decide) (by decide)).trans hM1) ((cz rW (by decide) (by decide)).trans hrW1) ((cz rCursor (by decide) (by decide)).trans hPiv1)
          ((dz dZero (by decide) (by decide)).trans ((keep dZero (by simp)).trans hZero))
          ((dz dOne (by decide) (by decide)).trans ((keep dOne (by simp)).trans hinv)) nextAcc
          (path.input.trans hinput) (path.output.trans houtput) (path.bd hbd)
      have rest := DPath.mk run lr tr (newtonEntriesAt_eq_zero_of_pc_ne _ _ _ nr)
      have tot := path.join rest
      refine ⟨4+steps1+6+m,r,by omega,tot.run,pr,sr,ir,piv,accR,invR,zeroR,nR,eR,mR,wR,oR,?_,
        fun d a b c e f g => (dr d a b c e f g).trans (fd d a b c e f g),
        fun c a b i d e f g h l m u v =>
          (cr c a b i d e f g h l m u v).trans (fc c a b i d e f g h l m u v),
        tot.stores,tot.input,tot.output.trans houtput,br,tot.running sr,tot.safe sr⟩
      rw [tot.loads,List.range'_succ,List.flatMap_cons]
      rfl


/-- States reachable from a non-running state stay non-running. -/
theorem runStepsAt_st_of_not_running {n w : ℕ} (prog : ℕ → Instr) :
    ∀ (k : ℕ) (u : RamState n w), u.st ≠ RamStatus.running →
      (runStepsAt prog k u).st = u.st := by
  intro k
  induction k with
  | zero => intro u _; rfl
  | succ k ih =>
      intro u hu
      rw [runStepsAt_succ, stepAt_of_not_running hu]
      exact ih u hu

/-- Exclusion chase: from the CTZ exit label 37, a running store-free
execution never returns to 37. -/
theorem ramCTZ37_ne {n w : ℕ} :
    ∀ (k : ℕ) {u : RamState n w}, 37 ≤ u.pc → u.pc ≤ 53 →
      u.st = RamStatus.running →
      (runStepsAt ramInstrAt k u).st = RamStatus.running →
      storeAddrsAt ramInstrAt k u = [] →
      k = 0 ∨ (runStepsAt ramInstrAt k u).pc ≠ 37 := by
  intro k
  induction k with
  | zero => intro u _ _ _ _ _; exact Or.inl rfl
  | succ k ih =>
      intro u h1 h2 hst hrunK hstoresK
      have hrun1 : (runStepsAt ramInstrAt k (stepAt ramInstrAt u)).st =
          RamStatus.running := hrunK
      have hdisj : u.pc = 37 ∨ u.pc = 38 ∨ u.pc = 39 ∨ u.pc = 40 ∨
          u.pc = 41 ∨ u.pc = 42 ∨ u.pc = 43 ∨ u.pc = 44 ∨ u.pc = 45 ∨
          u.pc = 46 ∨ u.pc = 47 ∨ u.pc = 48 ∨ u.pc = 49 ∨ u.pc = 50 ∨
          u.pc = 51 ∨ u.pc = 52 ∨ u.pc = 53 := by omega
      have hstoresTail : ∀ {instr : Instr}, ramInstrAt u.pc = instr →
          (∀ ca ds, instr ≠ .storeD ca ds) →
          storeAddrsAt ramInstrAt k (stepAt ramInstrAt u) = [] := by
        intro instr hfetch hns
        have hs := hstoresK
        rw [storeAddrsAt_succ] at hs
        cases instr <;> simp only [hst, hfetch] at hs <;>
          first | exact hs | simp at hs
      have hfault : ∀ {u' : RamState n w}, u'.st ≠ RamStatus.running →
          (runStepsAt ramInstrAt k u').st ≠ RamStatus.running := by
        intro u' hu'
        rw [runStepsAt_st_of_not_running ramInstrAt k u' hu']
        exact hu'
      rcases hdisj with h | h | h | h | h | h | h | h | h | h | h | h | h | h |
        h | h | h
      · -- pc = 37: cmpEQC falls through to 38.
        have hfetch : ramInstrAt u.pc = .cmpEQC rCond rE rW := by rw [h]; rfl
        have hpc1 : (stepAt ramInstrAt u).pc = 38 := by
          rw [stepAt_cmpEQC hst hfetch, h]
        have hst1 : (stepAt ramInstrAt u).st = RamStatus.running := by
          rw [stepAt_cmpEQC hst hfetch]
          exact hst
        have hstores1 := hstoresTail hfetch (by
          intro ca ds hh; cases hh)
        rcases ih (by omega) (by omega) hst1 hrun1 hstores1 with hk0 | hkpc
        · subst hk0
          exact Or.inr (by
            show (stepAt ramInstrAt u).pc ≠ 37
            rw [hpc1]; norm_num)
        · exact Or.inr hkpc
      · -- pc = 38: jumpIfC to 41 or fallthrough to 39.
        have hfetch : ramInstrAt u.pc = .jumpIfC rCond 41 := by rw [h]; rfl
        have hstores1 := hstoresTail hfetch (by
          intro ca ds hh; cases hh)
        by_cases hcond : u.ctrl rCond ≠ 0
        · have hpc1 : (stepAt ramInstrAt u).pc = 41 := by
            rw [stepAt_jumpIfC hst hfetch, ite_eq_left hcond]
          have hst1 : (stepAt ramInstrAt u).st = RamStatus.running := by
            rw [stepAt_jumpIfC hst hfetch, ite_eq_left hcond]
            exact hst
          rcases ih (by omega) (by omega) hst1 hrun1 hstores1 with hk0 | hkpc
          · subst hk0
            exact Or.inr (by
              show (stepAt ramInstrAt u).pc ≠ 37
              rw [hpc1]; norm_num)
          · exact Or.inr hkpc
        · have hpc1 : (stepAt ramInstrAt u).pc = 39 := by
            rw [stepAt_jumpIfC hst hfetch, ite_eq_right hcond, h]
          have hst1 : (stepAt ramInstrAt u).st = RamStatus.running := by
            rw [stepAt_jumpIfC hst hfetch, ite_eq_right hcond]
            exact hst
          rcases ih (by omega) (by omega) hst1 hrun1 hstores1 with hk0 | hkpc
          · subst hk0
            exact Or.inr (by
              show (stepAt ramInstrAt u).pc ≠ 37
              rw [hpc1]; norm_num)
          · exact Or.inr hkpc
      · -- pc = 39: subC rM rW rE to 40, or fault.
        have hfetch : ramInstrAt u.pc = .subC rM rW rE := by rw [h]; rfl
        by_cases hb : u.ctrl rE ≤ u.ctrl rW
        · have hpc1 : (stepAt ramInstrAt u).pc = 40 := by
            rw [stepAt_subC hst hfetch hb, h]
          have hst1 : (stepAt ramInstrAt u).st = RamStatus.running := by
            rw [stepAt_subC hst hfetch hb]
            exact hst
          have hstores1 := hstoresTail hfetch (by
            intro ca ds hh; cases hh)
          rcases ih (by omega) (by omega) hst1 hrun1 hstores1 with hk0 | hkpc
          · subst hk0
            exact Or.inr (by
              show (stepAt ramInstrAt u).pc ≠ 37
              rw [hpc1]; norm_num)
          · exact Or.inr hkpc
        · have h1st : (stepAt ramInstrAt u).st ≠ RamStatus.running := by
            simp [stepAt, hst, hfetch, hb, ramFaultedState]
          exact absurd hrun1 (hfault h1st)
      · -- pc = 40: haltA.
        have hfetch : ramInstrAt u.pc = .haltA := by rw [h]; rfl
        have h1st : (stepAt ramInstrAt u).st ≠ RamStatus.running := by
          rw [stepAt_haltA hst hfetch]
          simp
        exact absurd hrun1 (hfault h1st)
      · -- pc = 41: movD to 42.
        have hfetch : ramInstrAt u.pc = .movD dOut dOne := by rw [h]; rfl
        have hpc1 : (stepAt ramInstrAt u).pc = 42 := by
          rw [stepAt_movD hst hfetch, h]
        have hst1 : (stepAt ramInstrAt u).st = RamStatus.running := by
          rw [stepAt_movD hst hfetch]
          exact hst
        have hstores1 := hstoresTail hfetch (by
          intro ca ds hh; cases hh)
        rcases ih (by omega) (by omega) hst1 hrun1 hstores1 with hk0 | hkpc
        · subst hk0
          exact Or.inr (by
            show (stepAt ramInstrAt u).pc ≠ 37
            rw [hpc1]; norm_num)
        · exact Or.inr hkpc
      · -- pc = 42: addC to 43, or fault.
        have hfetch : ramInstrAt u.pc = .addC rTmp rN rN := by rw [h]; rfl
        by_cases hb : u.ctrl rN + u.ctrl rN < ctrlBound n w
        · have hpc1 : (stepAt ramInstrAt u).pc = 43 := by
            rw [stepAt_addC hst hfetch hb, h]
          have hst1 : (stepAt ramInstrAt u).st = RamStatus.running := by
            rw [stepAt_addC hst hfetch hb]
            exact hst
          have hstores1 := hstoresTail hfetch (by
            intro ca ds hh; cases hh)
          rcases ih (by omega) (by omega) hst1 hrun1 hstores1 with hk0 | hkpc
          · subst hk0
            exact Or.inr (by
              show (stepAt ramInstrAt u).pc ≠ 37
              rw [hpc1]; norm_num)
          · exact Or.inr hkpc
        · have h1st : (stepAt ramInstrAt u).st ≠ RamStatus.running := by
            simp [stepAt, hst, hfetch, hb, ramFaultedState]
          exact absurd hrun1 (hfault h1st)
      · -- pc = 43: cmpEQC to 44.
        have hfetch : ramInstrAt u.pc = .cmpEQC rCond rAddr rTmp := by rw [h]; rfl
        have hpc1 : (stepAt ramInstrAt u).pc = 44 := by
          rw [stepAt_cmpEQC hst hfetch, h]
        have hst1 : (stepAt ramInstrAt u).st = RamStatus.running := by
          rw [stepAt_cmpEQC hst hfetch]
          exact hst
        have hstores1 := hstoresTail hfetch (by
          intro ca ds hh; cases hh)
        rcases ih (by omega) (by omega) hst1 hrun1 hstores1 with hk0 | hkpc
        · subst hk0
          exact Or.inr (by
            show (stepAt ramInstrAt u).pc ≠ 37
            rw [hpc1]; norm_num)
        · exact Or.inr hkpc
      · -- pc = 44: jumpIfC to 53 or fallthrough to 45.
        have hfetch : ramInstrAt u.pc = .jumpIfC rCond 53 := by rw [h]; rfl
        have hstores1 := hstoresTail hfetch (by
          intro ca ds hh; cases hh)
        by_cases hcond : u.ctrl rCond ≠ 0
        · have hpc1 : (stepAt ramInstrAt u).pc = 53 := by
            rw [stepAt_jumpIfC hst hfetch, ite_eq_left hcond]
          have hst1 : (stepAt ramInstrAt u).st = RamStatus.running := by
            rw [stepAt_jumpIfC hst hfetch, ite_eq_left hcond]
            exact hst
          rcases ih (by omega) (by omega) hst1 hrun1 hstores1 with hk0 | hkpc
          · subst hk0
            exact Or.inr (by
              show (stepAt ramInstrAt u).pc ≠ 37
              rw [hpc1]; norm_num)
          · exact Or.inr hkpc
        · have hpc1 : (stepAt ramInstrAt u).pc = 45 := by
            rw [stepAt_jumpIfC hst hfetch, ite_eq_right hcond, h]
          have hst1 : (stepAt ramInstrAt u).st = RamStatus.running := by
            rw [stepAt_jumpIfC hst hfetch, ite_eq_right hcond]
            exact hst
          rcases ih (by omega) (by omega) hst1 hrun1 hstores1 with hk0 | hkpc
          · subst hk0
            exact Or.inr (by
              show (stepAt ramInstrAt u).pc ≠ 37
              rw [hpc1]; norm_num)
          · exact Or.inr hkpc
      · -- pc = 45: storeD contradicts the empty store trace.
        have hfetch : ramInstrAt u.pc = .storeD rAddr dOut := by rw [h]; rfl
        have hs := hstoresK
        rw [storeAddrsAt_succ] at hs
        simp [hst, hfetch] at hs
      · -- pc = 46: addC to 47, or fault.
        have hfetch : ramInstrAt u.pc = .addC rDiff rAddr rOne := by rw [h]; rfl
        by_cases hb : u.ctrl rAddr + u.ctrl rOne < ctrlBound n w
        · have hpc1 : (stepAt ramInstrAt u).pc = 47 := by
            rw [stepAt_addC hst hfetch hb, h]
          have hst1 : (stepAt ramInstrAt u).st = RamStatus.running := by
            rw [stepAt_addC hst hfetch hb]
            exact hst
          have hstores1 := hstoresTail hfetch (by
            intro ca ds hh; cases hh)
          rcases ih (by omega) (by omega) hst1 hrun1 hstores1 with hk0 | hkpc
          · subst hk0
            exact Or.inr (by
              show (stepAt ramInstrAt u).pc ≠ 37
              rw [hpc1]; norm_num)
          · exact Or.inr hkpc
        · have h1st : (stepAt ramInstrAt u).st ≠ RamStatus.running := by
            simp [stepAt, hst, hfetch, hb, ramFaultedState]
          exact absurd hrun1 (hfault h1st)
      · -- pc = 47: storeD contradicts the empty store trace.
        have hfetch : ramInstrAt u.pc = .storeD rDiff dZero := by rw [h]; rfl
        have hs := hstoresK
        rw [storeAddrsAt_succ] at hs
        simp [hst, hfetch] at hs
      · -- pc = 48: constD to 49.
        have hfetch : ramInstrAt u.pc = .constD dOut 0 := by rw [h]; rfl
        have hpc1 : (stepAt ramInstrAt u).pc = 49 := by
          rw [stepAt_constD hst hfetch, h]
        have hst1 : (stepAt ramInstrAt u).st = RamStatus.running := by
          rw [stepAt_constD hst hfetch]
          exact hst
        have hstores1 := hstoresTail hfetch (by
          intro ca ds hh; cases hh)
        rcases ih (by omega) (by omega) hst1 hrun1 hstores1 with hk0 | hkpc
        · subst hk0
          exact Or.inr (by
            show (stepAt ramInstrAt u).pc ≠ 37
            rw [hpc1]; norm_num)
        · exact Or.inr hkpc
      · -- pc = 49: addC to 50, or fault.
        have hfetch : ramInstrAt u.pc = .addC rAddr rAddr rOne := by rw [h]; rfl
        by_cases hb : u.ctrl rAddr + u.ctrl rOne < ctrlBound n w
        · have hpc1 : (stepAt ramInstrAt u).pc = 50 := by
            rw [stepAt_addC hst hfetch hb, h]
          have hst1 : (stepAt ramInstrAt u).st = RamStatus.running := by
            rw [stepAt_addC hst hfetch hb]
            exact hst
          have hstores1 := hstoresTail hfetch (by
            intro ca ds hh; cases hh)
          rcases ih (by omega) (by omega) hst1 hrun1 hstores1 with hk0 | hkpc
          · subst hk0
            exact Or.inr (by
              show (stepAt ramInstrAt u).pc ≠ 37
              rw [hpc1]; norm_num)
          · exact Or.inr hkpc
        · have h1st : (stepAt ramInstrAt u).st ≠ RamStatus.running := by
            simp [stepAt, hst, hfetch, hb, ramFaultedState]
          exact absurd hrun1 (hfault h1st)
      · -- pc = 50: addC to 51, or fault.
        have hfetch : ramInstrAt u.pc = .addC rAddr rAddr rOne := by rw [h]; rfl
        by_cases hb : u.ctrl rAddr + u.ctrl rOne < ctrlBound n w
        · have hpc1 : (stepAt ramInstrAt u).pc = 51 := by
            rw [stepAt_addC hst hfetch hb, h]
          have hst1 : (stepAt ramInstrAt u).st = RamStatus.running := by
            rw [stepAt_addC hst hfetch hb]
            exact hst
          have hstores1 := hstoresTail hfetch (by
            intro ca ds hh; cases hh)
          rcases ih (by omega) (by omega) hst1 hrun1 hstores1 with hk0 | hkpc
          · subst hk0
            exact Or.inr (by
              show (stepAt ramInstrAt u).pc ≠ 37
              rw [hpc1]; norm_num)
          · exact Or.inr hkpc
        · have h1st : (stepAt ramInstrAt u).st ≠ RamStatus.running := by
            simp [stepAt, hst, hfetch, hb, ramFaultedState]
          exact absurd hrun1 (hfault h1st)
      · -- pc = 51: jump back to 43.
        have hfetch : ramInstrAt u.pc = .jump 43 := by rw [h]; rfl
        have hpc1 : (stepAt ramInstrAt u).pc = 43 := by
          rw [stepAt_jump hst hfetch]
        have hst1 : (stepAt ramInstrAt u).st = RamStatus.running := by
          rw [stepAt_jump hst hfetch]
          exact hst
        have hstores1 := hstoresTail hfetch (by
          intro ca ds hh; cases hh)
        rcases ih (by omega) (by omega) hst1 hrun1 hstores1 with hk0 | hkpc
        · subst hk0
          exact Or.inr (by
            show (stepAt ramInstrAt u).pc ≠ 37
            rw [hpc1]; norm_num)
        · exact Or.inr hkpc
      · -- pc = 52: faultI.
        have hfetch : ramInstrAt u.pc = .faultI := by rw [h]; rfl
        have h1st : (stepAt ramInstrAt u).st ≠ RamStatus.running := by
          simp [stepAt, hst, hfetch, ramFaultedState]
        exact absurd hrun1 (hfault h1st)
      · -- pc = 53: haltZ.
        have hfetch : ramInstrAt u.pc = .haltZ := by rw [h]; rfl
        have h1st : (stepAt ramInstrAt u).st ≠ RamStatus.running := by
          rw [stepAt_haltZ hst hfetch]
          simp
        exact absurd hrun1 (hfault h1st)


/-- Step bound inside the content CTZ block: PCs in `[15, 36]` step to PCs
in `[15, 37]`. -/
theorem ramCTZ_stepAt_pc_bound {n w : ℕ} {u : RamState n w}
    (hst : u.st = RamStatus.running) (h1 : 15 ≤ u.pc) (h2 : u.pc ≤ 36) :
    15 ≤ (stepAt ramInstrAt u).pc ∧ (stepAt ramInstrAt u).pc ≤ 37 := by
  have htgt : ∀ pc : ℕ, 15 ≤ pc → pc ≤ 36 →
      15 ≤ (match ramInstrAt pc with
        | .jump t => t | .jumpIfC _ t => t | _ => pc) ∧
      (match ramInstrAt pc with
        | .jump t => t | .jumpIfC _ t => t | _ => pc) ≤ 37 := by
    intro pc hp1 hp2
    interval_cases pc <;> decide
  have ht := htgt u.pc h1 h2
  have hpc' : (stepAt ramInstrAt u).pc =
        (match ramInstrAt u.pc with
          | .jump t => t | .jumpIfC _ t => t | _ => u.pc) ∨
      (stepAt ramInstrAt u).pc = u.pc + 1 ∨
      (stepAt ramInstrAt u).pc = u.pc := by
    unfold stepAt
    rw [ite_eq_left hst]
    cases hh2 : ramInstrAt u.pc <;> simp <;>
      split_ifs <;> simp
  rcases hpc' with hpc' | hpc' | hpc'
  · rw [hpc']
    exact ht
  · rw [hpc']
    omega
  · rw [hpc']
    omega

/-- Per-step preservation inside the CTZ block: the only data writes are
to `dX`/`dSh1`, and `rM`/`rCursor` are never written. -/
theorem ramCTZ_stepAt_preserves {n w : ℕ} {s : RamState n w}
    (hrun : s.st = RamStatus.running) (h1 : 15 ≤ s.pc) (h2 : s.pc < 37)
    {d : Fin 8} (hd1 : d ≠ dX) (hd2 : d ≠ dSh1) :
    (stepAt ramInstrAt s).data d = s.data d ∧
    (stepAt ramInstrAt s).ctrl rM = s.ctrl rM ∧
    (stepAt ramInstrAt s).ctrl rCursor = s.ctrl rCursor ∧
    (stepAt ramInstrAt s).ctrl rI = s.ctrl rI := by
  have hdisj : s.pc = 15 ∨ s.pc = 16 ∨ s.pc = 17 ∨ s.pc = 18 ∨ s.pc = 19 ∨
      s.pc = 20 ∨ s.pc = 21 ∨ s.pc = 22 ∨ s.pc = 23 ∨ s.pc = 24 ∨ s.pc = 25 ∨
      s.pc = 26 ∨ s.pc = 27 ∨ s.pc = 28 ∨ s.pc = 29 ∨ s.pc = 30 ∨ s.pc = 31 ∨
      s.pc = 32 ∨ s.pc = 33 ∨ s.pc = 34 ∨ s.pc = 35 ∨ s.pc = 36 := by omega
  rcases hdisj with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h
  · have hfetch : ramInstrAt s.pc = .eqD rCond dAcc dZero := by rw [h]; rfl
    rw [stepAt_eqD hrun hfetch]
    refine ⟨rfl, ?_, ?_, ?_⟩
    · show Function.update s.ctrl rCond (if s.data dAcc = s.data dZero then 1 else 0) rM = s.ctrl rM
      exact Function.update_of_ne (show rM ≠ rCond by decide) _ _
    · show Function.update s.ctrl rCond (if s.data dAcc = s.data dZero then 1 else 0) rCursor = s.ctrl rCursor
      exact Function.update_of_ne (show rCursor ≠ rCond by decide) _ _
    · show Function.update s.ctrl rCond (if s.data dAcc = s.data dZero then 1 else 0) rI = s.ctrl rI
      exact Function.update_of_ne (show rI ≠ rCond by decide) _ _
  · have hfetch : ramInstrAt s.pc = .jumpIfC rCond 35 := by rw [h]; rfl
    rw [stepAt_jumpIfC hrun hfetch]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · have hfetch : ramInstrAt s.pc = .constC rLo 0 := by rw [h]; rfl
    rw [stepAt_constC hrun hfetch (ctrlBound_pos n w)]
    refine ⟨rfl, ?_, ?_, ?_⟩
    · show Function.update s.ctrl rLo 0 rM = s.ctrl rM
      exact Function.update_of_ne (show rM ≠ rLo by decide) _ _
    · show Function.update s.ctrl rLo 0 rCursor = s.ctrl rCursor
      exact Function.update_of_ne (show rCursor ≠ rLo by decide) _ _
    · show Function.update s.ctrl rLo 0 rI = s.ctrl rI
      exact Function.update_of_ne (show rI ≠ rLo by decide) _ _
  · have hfetch : ramInstrAt s.pc = .movC rHi rW := by rw [h]; rfl
    rw [stepAt_movC hrun hfetch]
    refine ⟨rfl, ?_, ?_, ?_⟩
    · show Function.update s.ctrl rHi (s.ctrl rW) rM = s.ctrl rM
      exact Function.update_of_ne (show rM ≠ rHi by decide) _ _
    · show Function.update s.ctrl rHi (s.ctrl rW) rCursor = s.ctrl rCursor
      exact Function.update_of_ne (show rCursor ≠ rHi by decide) _ _
    · show Function.update s.ctrl rHi (s.ctrl rW) rI = s.ctrl rI
      exact Function.update_of_ne (show rI ≠ rHi by decide) _ _
  · have hfetch : ramInstrAt s.pc = .movD dX dAcc := by rw [h]; rfl
    rw [stepAt_movD hrun hfetch]
    refine ⟨?_, rfl, rfl, rfl⟩
    show Function.update s.data dX (s.data dAcc) d = s.data d
    exact Function.update_of_ne hd1 _ _
  · have hfetch : ramInstrAt s.pc = .subC rDiff rHi rLo := by rw [h]; rfl
    by_cases hb : s.ctrl rLo ≤ s.ctrl rHi
    · rw [stepAt_subC hrun hfetch hb]
      refine ⟨rfl, ?_, ?_, ?_⟩
      · show Function.update s.ctrl rDiff (s.ctrl rHi - s.ctrl rLo) rM = s.ctrl rM
        exact Function.update_of_ne (show rM ≠ rDiff by decide) _ _
      · show Function.update s.ctrl rDiff (s.ctrl rHi - s.ctrl rLo) rCursor = s.ctrl rCursor
        exact Function.update_of_ne (show rCursor ≠ rDiff by decide) _ _
      · show Function.update s.ctrl rDiff (s.ctrl rHi - s.ctrl rLo) rI = s.ctrl rI
        exact Function.update_of_ne (show rI ≠ rDiff by decide) _ _
    · have hstep : stepAt ramInstrAt s = ramFaultedState s := by
        unfold stepAt
        rw [ite_eq_left hrun]
        simp only [hfetch]
        rw [ite_eq_right hb]
      rw [hstep]
      exact ⟨rfl, rfl, rfl, rfl⟩
  · have hfetch : ramInstrAt s.pc = .cmpLTC rCond rOne rDiff := by rw [h]; rfl
    rw [stepAt_cmpLTC hrun hfetch]
    refine ⟨rfl, ?_, ?_, ?_⟩
    · show Function.update s.ctrl rCond (if s.ctrl rOne < s.ctrl rDiff then 1 else 0) rM = s.ctrl rM
      exact Function.update_of_ne (show rM ≠ rCond by decide) _ _
    · show Function.update s.ctrl rCond (if s.ctrl rOne < s.ctrl rDiff then 1 else 0) rCursor = s.ctrl rCursor
      exact Function.update_of_ne (show rCursor ≠ rCond by decide) _ _
    · show Function.update s.ctrl rCond (if s.ctrl rOne < s.ctrl rDiff then 1 else 0) rI = s.ctrl rI
      exact Function.update_of_ne (show rI ≠ rCond by decide) _ _
  · have hfetch : ramInstrAt s.pc = .jumpIfC rCond 25 := by rw [h]; rfl
    rw [stepAt_jumpIfC hrun hfetch]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · have hfetch : ramInstrAt s.pc = .movC rE rLo := by rw [h]; rfl
    rw [stepAt_movC hrun hfetch]
    refine ⟨rfl, ?_, ?_, ?_⟩
    · show Function.update s.ctrl rE (s.ctrl rLo) rM = s.ctrl rM
      exact Function.update_of_ne (show rM ≠ rE by decide) _ _
    · show Function.update s.ctrl rE (s.ctrl rLo) rCursor = s.ctrl rCursor
      exact Function.update_of_ne (show rCursor ≠ rE by decide) _ _
    · show Function.update s.ctrl rE (s.ctrl rLo) rI = s.ctrl rI
      exact Function.update_of_ne (show rI ≠ rE by decide) _ _
  · have hfetch : ramInstrAt s.pc = .jump 37 := by rw [h]; rfl
    rw [stepAt_jump hrun hfetch]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · have hfetch : ramInstrAt s.pc = .shrC rTmp rDiff rOne := by rw [h]; rfl
    rw [stepAt_shrC hrun hfetch]
    refine ⟨rfl, ?_, ?_, ?_⟩
    · show Function.update s.ctrl rTmp (s.ctrl rDiff >>> s.ctrl rOne) rM = s.ctrl rM
      exact Function.update_of_ne (show rM ≠ rTmp by decide) _ _
    · show Function.update s.ctrl rTmp (s.ctrl rDiff >>> s.ctrl rOne) rCursor = s.ctrl rCursor
      exact Function.update_of_ne (show rCursor ≠ rTmp by decide) _ _
    · show Function.update s.ctrl rTmp (s.ctrl rDiff >>> s.ctrl rOne) rI = s.ctrl rI
      exact Function.update_of_ne (show rI ≠ rTmp by decide) _ _
  · have hfetch : ramInstrAt s.pc = .addC rMid rLo rTmp := by rw [h]; rfl
    by_cases hb : s.ctrl rLo + s.ctrl rTmp < ctrlBound n w
    · rw [stepAt_addC hrun hfetch hb]
      refine ⟨rfl, ?_, ?_, ?_⟩
      · show Function.update s.ctrl rMid (s.ctrl rLo + s.ctrl rTmp) rM = s.ctrl rM
        exact Function.update_of_ne (show rM ≠ rMid by decide) _ _
      · show Function.update s.ctrl rMid (s.ctrl rLo + s.ctrl rTmp) rCursor = s.ctrl rCursor
        exact Function.update_of_ne (show rCursor ≠ rMid by decide) _ _
      · show Function.update s.ctrl rMid (s.ctrl rLo + s.ctrl rTmp) rI = s.ctrl rI
        exact Function.update_of_ne (show rI ≠ rMid by decide) _ _
    · have hstep : stepAt ramInstrAt s = ramFaultedState s := by
        unfold stepAt
        rw [ite_eq_left hrun]
        simp only [hfetch]
        rw [ite_eq_right hb]
      rw [hstep]
      exact ⟨rfl, rfl, rfl, rfl⟩
  · have hfetch : ramInstrAt s.pc = .shrD dSh1 dX rMid := by rw [h]; rfl
    by_cases hb : s.ctrl rMid < w
    · rw [stepAt_shrD hrun hfetch hb]
      refine ⟨?_, rfl, rfl, rfl⟩
      show Function.update s.data dSh1 (s.data dX >>> s.ctrl rMid) d = s.data d
      exact Function.update_of_ne hd2 _ _
    · have hstep : stepAt ramInstrAt s = ramFaultedState s := by
        unfold stepAt
        rw [ite_eq_left hrun]
        simp only [hfetch]
        rw [ite_eq_right hb]
      rw [hstep]
      exact ⟨rfl, rfl, rfl, rfl⟩
  · have hfetch : ramInstrAt s.pc = .shlD dSh1 dSh1 rMid := by rw [h]; rfl
    by_cases hb : s.ctrl rMid < w
    · rw [stepAt_shlD hrun hfetch hb]
      refine ⟨?_, rfl, rfl, rfl⟩
      show Function.update s.data dSh1 (s.data dSh1 <<< s.ctrl rMid) d = s.data d
      exact Function.update_of_ne hd2 _ _
    · have hstep : stepAt ramInstrAt s = ramFaultedState s := by
        unfold stepAt
        rw [ite_eq_left hrun]
        simp only [hfetch]
        rw [ite_eq_right hb]
      rw [hstep]
      exact ⟨rfl, rfl, rfl, rfl⟩
  · have hfetch : ramInstrAt s.pc = .eqD rCond dSh1 dX := by rw [h]; rfl
    rw [stepAt_eqD hrun hfetch]
    refine ⟨rfl, ?_, ?_, ?_⟩
    · show Function.update s.ctrl rCond (if s.data dSh1 = s.data dX then 1 else 0) rM = s.ctrl rM
      exact Function.update_of_ne (show rM ≠ rCond by decide) _ _
    · show Function.update s.ctrl rCond (if s.data dSh1 = s.data dX then 1 else 0) rCursor = s.ctrl rCursor
      exact Function.update_of_ne (show rCursor ≠ rCond by decide) _ _
    · show Function.update s.ctrl rCond (if s.data dSh1 = s.data dX then 1 else 0) rI = s.ctrl rI
      exact Function.update_of_ne (show rI ≠ rCond by decide) _ _
  · have hfetch : ramInstrAt s.pc = .jumpIfC rCond 33 := by rw [h]; rfl
    rw [stepAt_jumpIfC hrun hfetch]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · have hfetch : ramInstrAt s.pc = .movC rHi rMid := by rw [h]; rfl
    rw [stepAt_movC hrun hfetch]
    refine ⟨rfl, ?_, ?_, ?_⟩
    · show Function.update s.ctrl rHi (s.ctrl rMid) rM = s.ctrl rM
      exact Function.update_of_ne (show rM ≠ rHi by decide) _ _
    · show Function.update s.ctrl rHi (s.ctrl rMid) rCursor = s.ctrl rCursor
      exact Function.update_of_ne (show rCursor ≠ rHi by decide) _ _
    · show Function.update s.ctrl rHi (s.ctrl rMid) rI = s.ctrl rI
      exact Function.update_of_ne (show rI ≠ rHi by decide) _ _
  · have hfetch : ramInstrAt s.pc = .jump 20 := by rw [h]; rfl
    rw [stepAt_jump hrun hfetch]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · have hfetch : ramInstrAt s.pc = .movC rLo rMid := by rw [h]; rfl
    rw [stepAt_movC hrun hfetch]
    refine ⟨rfl, ?_, ?_, ?_⟩
    · show Function.update s.ctrl rLo (s.ctrl rMid) rM = s.ctrl rM
      exact Function.update_of_ne (show rM ≠ rLo by decide) _ _
    · show Function.update s.ctrl rLo (s.ctrl rMid) rCursor = s.ctrl rCursor
      exact Function.update_of_ne (show rCursor ≠ rLo by decide) _ _
    · show Function.update s.ctrl rLo (s.ctrl rMid) rI = s.ctrl rI
      exact Function.update_of_ne (show rI ≠ rLo by decide) _ _
  · have hfetch : ramInstrAt s.pc = .jump 20 := by rw [h]; rfl
    rw [stepAt_jump hrun hfetch]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · have hfetch : ramInstrAt s.pc = .movC rE rW := by rw [h]; rfl
    rw [stepAt_movC hrun hfetch]
    refine ⟨rfl, ?_, ?_, ?_⟩
    · show Function.update s.ctrl rE (s.ctrl rW) rM = s.ctrl rM
      exact Function.update_of_ne (show rM ≠ rE by decide) _ _
    · show Function.update s.ctrl rE (s.ctrl rW) rCursor = s.ctrl rCursor
      exact Function.update_of_ne (show rCursor ≠ rE by decide) _ _
    · show Function.update s.ctrl rE (s.ctrl rW) rI = s.ctrl rI
      exact Function.update_of_ne (show rI ≠ rE by decide) _ _
  · have hfetch : ramInstrAt s.pc = .jump 37 := by rw [h]; rfl
    rw [stepAt_jump hrun hfetch]
    exact ⟨rfl, rfl, rfl, rfl⟩

/-- Relocated content CTZ block at labels 500–521 (offset 485), landing at
522 before its instruction executes. Finite-prefix `ShiftRel` relocation
of `ramCTZ_correct`; the reference PC range `[15, 37)` on strict prefixes
comes from `ramCTZ37_ne`. -/
theorem ramCTZ2_correct {n w : ℕ} {accB : BitVec w} (s' : RamState n w)
    (hrun : s'.st = RamStatus.running) (hpc : s'.pc = 500)
    (hacc : s'.data dAcc = accB)
    (hZero : s'.data dZero = BitVec.ofNat w 0)
    (hN : s'.ctrl rN = n) (hW : s'.ctrl rW = w) (hOne : s'.ctrl rOne = 1)
    (houtput : s'.output = []) (hbd : CtrlBounded s') :
    ∃ (steps : ℕ) (y : RamState n w),
      steps ≤ 10 + 11 * Nat.clog 2 w ∧
      runStepsAt ramInstrAt2 steps s' = y ∧ y.pc = 522 ∧
      y.st = RamStatus.running ∧
      y.ctrl rE = ctzBounded w accB.toNat ∧
      y.ctrl rN = n ∧ y.ctrl rW = w ∧ y.ctrl rOne = 1 ∧
      y.data dAcc = accB ∧ y.data dOne = s'.data dOne ∧
      y.data dZero = BitVec.ofNat w 0 ∧
      y.ctrl rAddr = s'.ctrl rAddr ∧
      y.ctrl rM = s'.ctrl rM ∧ y.ctrl rCursor = s'.ctrl rCursor ∧
      y.ctrl rI = s'.ctrl rI ∧
      (∀ d : Fin 8, d ≠ dX → d ≠ dSh1 → y.data d = s'.data d) ∧
      y.input = s'.input ∧ y.output = [] ∧ CtrlBounded y ∧
      loadAddrsAt ramInstrAt2 steps s' = [] ∧
      storeAddrsAt ramInstrAt2 steps s' = [] ∧
      (∀ q, q < steps →
        (runStepsAt ramInstrAt2 q s').st = RamStatus.running) ∧
      (∀ q, q < steps → (runStepsAt ramInstrAt2 q s').pc ≠ 71) := by
  set x : RamState n w := { s' with pc := 15 } with hx
  obtain ⟨steps, y0, hsteps, hfin0, hpc0, hst0, hrE0, hrN0, hrW0, hrOne0,
    hdAcc0, hdOne0, hdZero0, hrAddr0, hinput0, houtput0, hb0, hloads0,
    hstores0, hmin0⟩ :=
    Dyadic.RamCTZ.ramCTZ_correct accB x hrun rfl hacc hZero hN hW hOne
      houtput hbd
  have hxpc : x.pc = 15 := rfl
  have hpcrange : ∀ t, t ≤ steps →
      (runStepsAt ramInstrAt t x).st = RamStatus.running ∧
      15 ≤ (runStepsAt ramInstrAt t x).pc ∧
      (runStepsAt ramInstrAt t x).pc ≤ 37 ∧
      (t < steps → (runStepsAt ramInstrAt t x).pc < 37) := by
    intro t
    induction t with
    | zero =>
        intro _
        exact ⟨hrun, by show 15 ≤ x.pc; omega, by show x.pc ≤ 37; omega,
          fun _ => by
            show x.pc < 37
            omega⟩
    | succ t iht =>
        intro htsteps
        obtain ⟨hstt, hge, hle, hlt⟩ := iht (by omega)
        have hplt : (runStepsAt ramInstrAt t x).pc < 37 := hlt (by omega)
        have hb := ramCTZ_stepAt_pc_bound hstt hge (by omega)
        have hstsucc : (runStepsAt ramInstrAt (t + 1) x).st =
            RamStatus.running := by
          by_cases hlt1 : t + 1 < steps
          · exact hmin0 (t + 1) hlt1
          · have heq : t + 1 = steps := by omega
            rw [heq, hfin0]
            exact hst0
        rw [runStepsAt_succ']
        refine ⟨?_, hb.1, hb.2, ?_⟩
        · have e1 : runStepsAt ramInstrAt (t + 1) x =
              stepAt ramInstrAt (runStepsAt ramInstrAt t x) :=
            runStepsAt_succ' ramInstrAt t x
          rw [← e1]
          exact hstsucc
        · intro htlt
          by_contra hcon
          push Not at hcon
          have h37 : (runStepsAt ramInstrAt (t + 1) x).pc = 37 := by
            have e1 : runStepsAt ramInstrAt (t + 1) x =
                stepAt ramInstrAt (runStepsAt ramInstrAt t x) :=
              runStepsAt_succ' ramInstrAt t x
            rw [e1]
            omega
          have hadd : runStepsAt ramInstrAt (steps - (t + 1))
              (runStepsAt ramInstrAt (t + 1) x) =
              runStepsAt ramInstrAt steps x := by
            rw [← runStepsAt_add, show t + 1 + (steps - (t + 1)) = steps by omega]
          have hstfin : (runStepsAt ramInstrAt steps x).st =
              RamStatus.running := by
            rw [hfin0]
            exact hst0
          have hsttail : (runStepsAt ramInstrAt (steps - (t + 1))
              (runStepsAt ramInstrAt (t + 1) x)).st = RamStatus.running := by
            rw [hadd]
            exact hstfin
          have hstoretail : storeAddrsAt ramInstrAt (steps - (t + 1))
              (runStepsAt ramInstrAt (t + 1) x) = [] := by
            have hs := hstores0
            rw [show steps = (t + 1) + (steps - (t + 1)) by omega,
              storeAddrsAt_add] at hs
            cases h1 : storeAddrsAt ramInstrAt (t + 1) x
            · simp [h1] at hs
              exact hs
            · simp [h1] at hs
          have hch := ramCTZ37_ne (steps - (t + 1))
            (u := runStepsAt ramInstrAt (t + 1) x) (by omega) (by omega)
            hstsucc hsttail hstoretail
          rcases hch with hk0 | hkpc
          · omega
          · have hpcfin : (runStepsAt ramInstrAt steps x).pc = 37 := by
              rw [hfin0]
              exact hpc0
            rw [hadd] at hkpc
            exact hkpc hpcfin
  have hframeRM : ∀ t, t ≤ steps →
      (runStepsAt ramInstrAt t x).ctrl rM = x.ctrl rM := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t iht =>
        intro ht
        have hpcr := hpcrange t (by omega)
        rw [runStepsAt_succ']
        exact (ramCTZ_stepAt_preserves (d := dCell) hpcr.1 hpcr.2.1
          (hpcr.2.2.2 (by omega)) (by decide) (by decide)).2.1.trans
          (iht (by omega))
  have hframeRC : ∀ t, t ≤ steps →
      (runStepsAt ramInstrAt t x).ctrl rCursor = x.ctrl rCursor := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t iht =>
        intro ht
        have hpcr := hpcrange t (by omega)
        rw [runStepsAt_succ']
        exact (ramCTZ_stepAt_preserves (d := dCell) hpcr.1 hpcr.2.1
          (hpcr.2.2.2 (by omega)) (by decide) (by decide)).2.2.1.trans
          (iht (by omega))
  have hframeRI : ∀ t, t ≤ steps →
      (runStepsAt ramInstrAt t x).ctrl rI = x.ctrl rI := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t iht =>
        intro ht
        have hpcr := hpcrange t (by omega)
        rw [runStepsAt_succ']
        exact (ramCTZ_stepAt_preserves (d := dCell) hpcr.1 hpcr.2.1
          (hpcr.2.2.2 (by omega)) (by decide) (by decide)).2.2.2.trans
          (iht (by omega))
  have hframeD : ∀ t, t ≤ steps → ∀ d : Fin 8, d ≠ dX → d ≠ dSh1 →
      (runStepsAt ramInstrAt t x).data d = x.data d := by
    intro t
    induction t with
    | zero => intro _ d _ _; rfl
    | succ t iht =>
        intro ht d hd1 hd2
        have hpcr := hpcrange t (by omega)
        rw [runStepsAt_succ']
        exact (ramCTZ_stepAt_preserves hpcr.1 hpcr.2.1
          (hpcr.2.2.2 (by omega)) hd1 hd2).1.trans (iht (by omega) d hd1 hd2)
  have hrel : ShiftRel 485 x s' :=
    ⟨by rw [hpc], rfl, rfl, rfl, rfl, rfl⟩
  have hcorr : ∀ t, t < steps →
      ramInstrAt2 ((runStepsAt ramInstrAt t x).pc + 485) =
        shiftInstr 485 (ramInstrAt (runStepsAt ramInstrAt t x).pc) := by
    intro t ht
    have hpcr := hpcrange t (le_of_lt ht)
    have hplt : (runStepsAt ramInstrAt t x).pc < 37 := hpcr.2.2.2 ht
    have hdisj : (runStepsAt ramInstrAt t x).pc = 15 ∨
        (runStepsAt ramInstrAt t x).pc = 16 ∨
        (runStepsAt ramInstrAt t x).pc = 17 ∨
        (runStepsAt ramInstrAt t x).pc = 18 ∨
        (runStepsAt ramInstrAt t x).pc = 19 ∨
        (runStepsAt ramInstrAt t x).pc = 20 ∨
        (runStepsAt ramInstrAt t x).pc = 21 ∨
        (runStepsAt ramInstrAt t x).pc = 22 ∨
        (runStepsAt ramInstrAt t x).pc = 23 ∨
        (runStepsAt ramInstrAt t x).pc = 24 ∨
        (runStepsAt ramInstrAt t x).pc = 25 ∨
        (runStepsAt ramInstrAt t x).pc = 26 ∨
        (runStepsAt ramInstrAt t x).pc = 27 ∨
        (runStepsAt ramInstrAt t x).pc = 28 ∨
        (runStepsAt ramInstrAt t x).pc = 29 ∨
        (runStepsAt ramInstrAt t x).pc = 30 ∨
        (runStepsAt ramInstrAt t x).pc = 31 ∨
        (runStepsAt ramInstrAt t x).pc = 32 ∨
        (runStepsAt ramInstrAt t x).pc = 33 ∨
        (runStepsAt ramInstrAt t x).pc = 34 ∨
        (runStepsAt ramInstrAt t x).pc = 35 ∨
        (runStepsAt ramInstrAt t x).pc = 36 := by omega
    rcases hdisj with h | h | h | h | h | h | h | h | h | h | h | h | h | h |
      h | h | h | h | h | h | h | h <;> rw [h] <;> rfl
  have hrel9 := runStepsAt_shiftRel_prefix steps hrel hcorr
  have hpc0' : (runStepsAt ramInstrAt steps x).pc = 37 := by
    rw [hfin0]
    exact hpc0
  have hst0' : (runStepsAt ramInstrAt steps x).st = RamStatus.running := by
    rw [hfin0]
    exact hst0
  have hrE0' : (runStepsAt ramInstrAt steps x).ctrl rE =
      ctzBounded w accB.toNat := by
    rw [hfin0]
    exact hrE0
  have hrN0' : (runStepsAt ramInstrAt steps x).ctrl rN = n := by
    rw [hfin0]
    exact hrN0
  have hrW0' : (runStepsAt ramInstrAt steps x).ctrl rW = w := by
    rw [hfin0]
    exact hrW0
  have hrOne0' : (runStepsAt ramInstrAt steps x).ctrl rOne = 1 := by
    rw [hfin0]
    exact hrOne0
  have hdAcc0' : (runStepsAt ramInstrAt steps x).data dAcc = accB := by
    rw [hfin0]
    exact hdAcc0
  have hdOne0' : (runStepsAt ramInstrAt steps x).data dOne = x.data dOne := by
    rw [hfin0]
    exact hdOne0
  have hdZero0' : (runStepsAt ramInstrAt steps x).data dZero =
      BitVec.ofNat w 0 := by
    rw [hfin0, hdZero0]
    exact hZero
  have hrAddr0' : (runStepsAt ramInstrAt steps x).ctrl rAddr =
      x.ctrl rAddr := by
    rw [hfin0]
    exact hrAddr0
  have hinput0' : (runStepsAt ramInstrAt steps x).input = x.input := by
    rw [hfin0]
    exact hinput0
  have houtput0' : (runStepsAt ramInstrAt steps x).output = [] := by
    rw [hfin0]
    exact houtput0
  have hb0' : CtrlBounded (runStepsAt ramInstrAt steps x) := by
    rw [hfin0]
    exact hb0
  refine ⟨steps, runStepsAt ramInstrAt2 steps s', hsteps, rfl, ?_,
    hrel9.st.trans hst0',
    (congrFun hrel9.ctrl rE).trans hrE0',
    (congrFun hrel9.ctrl rN).trans hrN0',
    (congrFun hrel9.ctrl rW).trans hrW0',
    (congrFun hrel9.ctrl rOne).trans hrOne0',
    (congrFun hrel9.data dAcc).trans hdAcc0',
    (congrFun hrel9.data dOne).trans hdOne0',
    (congrFun hrel9.data dZero).trans hdZero0',
    (congrFun hrel9.ctrl rAddr).trans hrAddr0',
    (congrFun hrel9.ctrl rM).trans (hframeRM steps le_rfl),
    (congrFun hrel9.ctrl rCursor).trans (hframeRC steps le_rfl),
    (congrFun hrel9.ctrl rI).trans (hframeRI steps le_rfl),
    ?_, hrel9.input.trans hinput0', hrel9.output.trans houtput0', ?_,
    (loadAddrsAt_shiftRel_prefix steps hrel hcorr).trans hloads0,
    (storeAddrsAt_shiftRel_prefix steps hrel hcorr).trans hstores0, ?_, ?_⟩
  · exact (hrel9.pc.trans (congrArg (· + 485) hpc0'))
  · intro d hd1 hd2
    exact (congrFun hrel9.data d).trans (hframeD steps le_rfl d hd1 hd2)
  · intro c
    rw [congrFun hrel9.ctrl c]
    exact hb0' c
  · intro q hq
    have hrelq := runStepsAt_shiftRel_prefix q hrel
      (fun t ht => hcorr t (by omega))
    rw [hrelq.st]
    exact hmin0 q hq
  · intro q hq
    have hrelq := runStepsAt_shiftRel_prefix q hrel
      (fun t ht => hcorr t (by omega))
    rw [hrelq.pc]
    have hge := (hpcrange q (le_of_lt hq)).2.1
    omega


/-- Logical-width clamp: physical CTZ at width `w` truncated to `m`. -/
theorem ctzBounded_eq_min {m w x : ℕ} (hm : m ≤ w) (hx : x < 2 ^ m) :
    ctzBounded m x = min m (ctzBounded w x) := by
  rw [ctzBounded_eq_truncatedFactorization, ctzBounded_eq_truncatedFactorization]
  by_cases hx0 : x = 0
  · simp [hx0, min_eq_left hm]
  · have hfact : x.factorization 2 < m := by
      by_contra hcon
      push Not at hcon
      have hdvd : 2 ^ m ∣ x :=
        (Nat.prime_two.pow_dvd_iff_le_factorization hx0).mpr hcon
      have hle : 2 ^ m ≤ x := Nat.le_of_dvd (Nat.pos_of_ne_zero hx0) hdvd
      omega
    rw [ite_eq_right hx0, ite_eq_right hx0]
    omega

/-- Exit prefix at labels 522–528: clamp `rRowEnd := min m dphys` and set
`rE := w - m`, landing at 529 before the sentinel test on `rAddr`. -/
theorem ramCTZ2ExitPrefix_correct {n w m dphys : ℕ} (hmle : m ≤ w)
    (s : RamState n w)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 522)
    (hE : s.ctrl rE = dphys) (hM : s.ctrl rM = m) (hW : s.ctrl rW = w)
    (hbd : CtrlBounded s) :
    ∃ y : RamState n w, runStepsAt ramInstrAt2 5 s = y ∧ y.pc = 529 ∧
      y.st = RamStatus.running ∧
      y.ctrl rRowEnd = min m dphys ∧ y.ctrl rE = w - m ∧
      y.ctrl rM = m ∧ y.ctrl rW = w ∧
      y.ctrl rCursor = s.ctrl rCursor ∧ y.ctrl rAddr = s.ctrl rAddr ∧
      y.ctrl rI = s.ctrl rI ∧
      (∀ d : Fin 8, y.data d = s.data d) ∧
      (∀ c : Fin 16, c ≠ rCond → c ≠ rRowEnd → c ≠ rE → y.ctrl c = s.ctrl c) ∧
      loadAddrsAt ramInstrAt2 5 s = [] ∧ storeAddrsAt ramInstrAt2 5 s = [] ∧
      y.input = s.input ∧ y.output = s.output ∧ CtrlBounded y ∧
      (∀ q, q < 5 → (runStepsAt ramInstrAt2 q s).st = RamStatus.running) ∧
      (∀ q, q < 5 → (runStepsAt ramInstrAt2 q s).pc ≠ 71) := by
  have f522 : ramInstrAt2 522 = .movC rRowEnd rE := rfl
  have f523 : ramInstrAt2 523 = .cmpLTC rCond rM rRowEnd := rfl
  have f524 : ramInstrAt2 524 = .jumpIfC rCond 527 := rfl
  have f525 : ramInstrAt2 525 = .jump 528 := rfl
  have f527 : ramInstrAt2 527 = .movC rRowEnd rM := rfl
  have f528 : ramInstrAt2 528 = .subC rE rW rM := rfl
  by_cases lt : m < dphys <;> have mn : min m dphys = (if m < dphys then m else dphys) := by split <;> omega
  all_goals refine ⟨runStepsAt ramInstrAt2 5 s,rfl,?_⟩
  all_goals simp only [← and_assoc]
  all_goals
    refine ⟨⟨⟨?_,runStepsAt_ctrlBounded hbd⟩,runningBeforeReadExit ?_⟩,
      (show ReadPrefix ramInstrAt2 (fun _ pc => pc ≠ 71) 5 s from ?_).atStep⟩ <;>
      simp +decide only [runStepsAt,loadAddrsAt,storeAddrsAt,ReadPrefix,stepAt,ramNextPc,Function.update_apply,
      Nat.reduceAdd,↓reduceIte,List.nil_append,true_and,and_true,f522,f523,f524,f525,f527,f528,hrun,
      hpc,hE,hM,hW,hmle,lt,mn]
  all_goals intros; simp_all only [↓reduceIte]

/-- Exit sentinel, FOUND form (`rAddr ≥ 1`, entered from the min-scan at
605 via CTZ): labels 529–530 test `rAddr < rOne` and land at 531 before
the jump to FOUND2B at 662. -/
theorem ramCTZ2ExitFound_correct {n w m dphys : ℕ} (hmle : m ≤ w)
    (s : RamState n w)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 522)
    (hE : s.ctrl rE = dphys) (hM : s.ctrl rM = m) (hW : s.ctrl rW = w)
    (hOne : s.ctrl rOne = 1) (hAddr : 1 ≤ s.ctrl rAddr)
    (hbd : CtrlBounded s) :
    ∃ y : RamState n w, runStepsAt ramInstrAt2 7 s = y ∧ y.pc = 531 ∧
      y.st = RamStatus.running ∧
      y.ctrl rRowEnd = min m dphys ∧ y.ctrl rE = w - m ∧
      y.ctrl rM = m ∧ y.ctrl rW = w ∧
      y.ctrl rCursor = s.ctrl rCursor ∧ y.ctrl rAddr = s.ctrl rAddr ∧
      y.ctrl rI = s.ctrl rI ∧
      (∀ d : Fin 8, y.data d = s.data d) ∧
      (∀ c : Fin 16, c ≠ rCond → c ≠ rRowEnd → c ≠ rE → y.ctrl c = s.ctrl c) ∧
      loadAddrsAt ramInstrAt2 7 s = [] ∧ storeAddrsAt ramInstrAt2 7 s = [] ∧
      y.input = s.input ∧ y.output = s.output ∧ CtrlBounded y ∧
      (∀ q, q < 7 → (runStepsAt ramInstrAt2 q s).st = RamStatus.running) ∧
      (∀ q, q < 7 → (runStepsAt ramInstrAt2 q s).pc ≠ 71) := by
  have f522 : ramInstrAt2 522 = .movC rRowEnd rE := rfl
  have f523 : ramInstrAt2 523 = .cmpLTC rCond rM rRowEnd := rfl
  have f524 : ramInstrAt2 524 = .jumpIfC rCond 527 := rfl
  have f525 : ramInstrAt2 525 = .jump 528 := rfl
  have f527 : ramInstrAt2 527 = .movC rRowEnd rM := rfl
  have f528 : ramInstrAt2 528 = .subC rE rW rM := rfl
  have f529 : ramInstrAt2 529 = .cmpLTC rCond rAddr rOne := rfl
  have f530 : ramInstrAt2 530 = .jumpIfC rCond 532 := rfl
  have addr : ¬ s.ctrl rAddr < 1 := by omega
  by_cases lt : m < dphys <;> have mn : min m dphys = (if m < dphys then m else dphys) := by split <;> omega
  all_goals refine ⟨runStepsAt ramInstrAt2 7 s,rfl,?_⟩
  all_goals simp only [← and_assoc]
  all_goals
    refine ⟨⟨⟨?_,runStepsAt_ctrlBounded hbd⟩,runningBeforeReadExit ?_⟩,
      (show ReadPrefix ramInstrAt2 (fun _ pc => pc ≠ 71) 7 s from ?_).atStep⟩ <;>
      simp +decide only [runStepsAt,loadAddrsAt,storeAddrsAt,ReadPrefix,stepAt,ramNextPc,Function.update_apply,
      Nat.reduceAdd,↓reduceIte,List.nil_append,true_and,and_true,f522,f523,f524,f525,f527,f528,f529,
      f530,hrun,hpc,hE,hM,hW,hOne,hmle,lt,mn,addr]
  all_goals intros; simp_all only [↓reduceIte]

/-- Exit sentinel, dispatch form (`rAddr = 0`, entered from the diagonal
evaluation at 584 via CTZ): labels 529–533 test `rAddr < rOne`, restore
`rI := rCursor` (the pivot) at 532 and land at the dispatch head 534. -/
theorem ramCTZ2ExitDispatch_correct {n w m dphys : ℕ} (hmle : m ≤ w)
    (s : RamState n w)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 522)
    (hE : s.ctrl rE = dphys) (hM : s.ctrl rM = m) (hW : s.ctrl rW = w)
    (hOne : s.ctrl rOne = 1) (hAddr : s.ctrl rAddr = 0)
    (hbd : CtrlBounded s) :
    ∃ y : RamState n w, runStepsAt ramInstrAt2 9 s = y ∧ y.pc = 534 ∧
      y.st = RamStatus.running ∧
      y.ctrl rRowEnd = min m dphys ∧ y.ctrl rE = w - m ∧
      y.ctrl rI = s.ctrl rCursor ∧
      y.ctrl rM = m ∧ y.ctrl rW = w ∧
      y.ctrl rCursor = s.ctrl rCursor ∧ y.ctrl rAddr = s.ctrl rAddr ∧
      (∀ d : Fin 8, y.data d = s.data d) ∧
      (∀ c : Fin 16, c ≠ rCond → c ≠ rRowEnd → c ≠ rE → c ≠ rI →
        y.ctrl c = s.ctrl c) ∧
      loadAddrsAt ramInstrAt2 9 s = [] ∧ storeAddrsAt ramInstrAt2 9 s = [] ∧
      y.input = s.input ∧ y.output = s.output ∧ CtrlBounded y ∧
      (∀ q, q < 9 → (runStepsAt ramInstrAt2 q s).st = RamStatus.running) ∧
      (∀ q, q < 9 → (runStepsAt ramInstrAt2 q s).pc ≠ 71) := by
  have f522 : ramInstrAt2 522 = .movC rRowEnd rE := rfl
  have f523 : ramInstrAt2 523 = .cmpLTC rCond rM rRowEnd := rfl
  have f524 : ramInstrAt2 524 = .jumpIfC rCond 527 := rfl
  have f525 : ramInstrAt2 525 = .jump 528 := rfl
  have f527 : ramInstrAt2 527 = .movC rRowEnd rM := rfl
  have f528 : ramInstrAt2 528 = .subC rE rW rM := rfl
  have f529 : ramInstrAt2 529 = .cmpLTC rCond rAddr rOne := rfl
  have f530 : ramInstrAt2 530 = .jumpIfC rCond 532 := rfl
  have f532 : ramInstrAt2 532 = .movC rI rCursor := rfl
  have f533 : ramInstrAt2 533 = .jump 534 := rfl
  by_cases lt : m < dphys <;> have mn : min m dphys = (if m < dphys then m else dphys) := by split <;> omega
  all_goals refine ⟨runStepsAt ramInstrAt2 9 s,rfl,?_⟩
  all_goals simp only [← and_assoc]
  all_goals
    refine ⟨⟨⟨?_,runStepsAt_ctrlBounded hbd⟩,runningBeforeReadExit ?_⟩,
      (show ReadPrefix ramInstrAt2 (fun _ pc => pc ≠ 71) 9 s from ?_).atStep⟩ <;>
      simp +decide only [runStepsAt,loadAddrsAt,storeAddrsAt,ReadPrefix,stepAt,ramNextPc,Function.update_apply,
      Nat.reduceAdd,↓reduceIte,List.nil_append,true_and,and_true,f522,f523,f524,f525,f527,f528,f529,
      f530,f532,f533,hrun,hpc,hE,hM,hW,hOne,hAddr,hmle,lt,mn]
  all_goals intros; simp_all only [↓reduceIte]

/-- Diagonal-content evaluation (labels 582–584, CTZ copy 500–521, exit
segment 522–530): from the loop exit state at 582, compute
`d = diagonalContent S` into `rRowEnd` at the running boundary 534. -/
theorem ramDiagContentEval_correct {n w e : ℕ} (_hn : 1 ≤ n) (hw : 1 ≤ w)
    (he : e < w) (Q : FormalQuadraticForm n w) {pivot : Fin n}
    {inv : BitVec w} (s : RamState n w)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 582)
    (hSh1 : s.data dSh1 =
      BitVec.ofNat w (diagonalBits (squareTarget (activeFormAt Q e he.le) pivot)))
    (hM : s.ctrl rM = w - e) (hW : s.ctrl rW = w)
    (hCursor : s.ctrl rCursor = pivot.val) (hInv : s.data dOne = inv)
    (hZero : s.data dZero = BitVec.ofNat w 0)
    (hN : s.ctrl rN = n) (hOne : s.ctrl rOne = 1)
    (hinput : s.input = packedInput Q) (houtput : s.output = [])
    (hbd : CtrlBounded s) :
    ∃ (steps : ℕ) (y : RamState n w),
      steps ≤ 22 + 11 * Nat.clog 2 w ∧
      runStepsAt ramInstrAt2 steps s = y ∧ y.pc = 534 ∧
      y.st = RamStatus.running ∧
      y.ctrl rRowEnd =
        diagonalContent (squareTarget (activeFormAt Q e he.le) pivot) ∧
      y.ctrl rI = pivot.val ∧ y.ctrl rE = e ∧
      y.ctrl rM = w - e ∧ y.ctrl rW = w ∧ y.ctrl rCursor = pivot.val ∧
      y.ctrl rN = n ∧ y.ctrl rOne = 1 ∧
      y.data dOne = inv ∧ y.data dZero = BitVec.ofNat w 0 ∧
      (∀ d : Fin 8, d ≠ dAcc → d ≠ dSh1 → d ≠ dX → y.data d = s.data d) ∧
      (∀ c : Fin 16, c ≠ rCond → c ≠ rRowEnd → c ≠ rE → c ≠ rI →
        c ≠ rLo → c ≠ rHi → c ≠ rDiff → c ≠ rTmp → c ≠ rTmp2 →
        c ≠ rMid → c ≠ rAddr → y.ctrl c = s.ctrl c) ∧
      loadAddrsAt ramInstrAt2 steps s = [] ∧
      storeAddrsAt ramInstrAt2 steps s = [] ∧
      y.input = s.input ∧ y.output = [] ∧ CtrlBounded y ∧
      (∀ q, q < steps →
        (runStepsAt ramInstrAt2 q s).st = RamStatus.running) ∧
      (∀ q, q < steps → (runStepsAt ramInstrAt2 q s).pc ≠ 71) := by
  have hmle : w - e ≤ w := by omega
  set v1 : RamState n w := { s with pc := 583, data := Function.update s.data dAcc (s.data dSh1) } with hv1
  have hrunv1 : v1.st = RamStatus.running := hrun
  have ev1 : stepAt ramInstrAt2 s = v1 := by
    rw [hv1, stepAt_movD hrun (by rw [hpc]; rfl), hpc]
  set v2 : RamState n w := { v1 with pc := 584, ctrl := Function.update v1.ctrl rAddr 0 } with hv2
  have hrunv2 : v2.st = RamStatus.running := hrun
  have ev2 : stepAt ramInstrAt2 v1 = v2 := by
    rw [hv2, stepAt_constC hrunv1 (by rw [hv1]; rfl) (ctrlBound_pos n w)]
  set v3 : RamState n w := { v2 with pc := 500 } with hv3
  have h584 : ramInstrAt2 584 = .jump 500 := by decide
  have ev3 : stepAt ramInstrAt2 v2 = v3 := by
    rw [hv3, stepAt_jump hrunv2 (by rw [hv2]; exact h584)]
  have hv3data : ∀ d : Fin 8, d ≠ dAcc → v3.data d = s.data d := by
    intro d hd
    simp only [hv3, hv2, hv1, Function.update_of_ne hd]
  have hv3ctrl : ∀ c : Fin 16, c ≠ rAddr → v3.ctrl c = s.ctrl c := by
    intro c hc
    simp only [hv3, hv2, hv1, Function.update_of_ne hc]
  have hv3acc : v3.data dAcc =
      BitVec.ofNat w (diagonalBits (squareTarget (activeFormAt Q e he.le) pivot)) := by
    have e1 : v3.data dAcc = s.data dSh1 := by
      simp only [hv3, hv2, hv1, Function.update_self]
    exact e1.trans hSh1
  have hv3M : v3.ctrl rM = w - e := (hv3ctrl rM (by decide)).trans hM
  have hv3W : v3.ctrl rW = w := (hv3ctrl rW (by decide)).trans hW
  have hv3N : v3.ctrl rN = n := (hv3ctrl rN (by decide)).trans hN
  have hv3One : v3.ctrl rOne = 1 := (hv3ctrl rOne (by decide)).trans hOne
  have hv3Cursor : v3.ctrl rCursor = pivot.val :=
    (hv3ctrl rCursor (by decide)).trans hCursor
  have hv3input : v3.input = packedInput Q := hinput
  have hv3output : v3.output = [] := houtput
  have hbv1 : CtrlBounded v1 := by
    rw [← ev1]
    exact stepAt_ctrlBounded hbd hrun
  have hbv2 : CtrlBounded v2 := by
    rw [← ev2]
    exact stepAt_ctrlBounded hbv1 hrunv1
  have hbv3 : CtrlBounded v3 := by
    rw [← ev3]
    exact stepAt_ctrlBounded hbv2 hrunv2
  have hfinSeg : runStepsAt ramInstrAt2 3 s = v3 := by
    rw [runStepsAt_succ, ev1, runStepsAt_succ, ev2, runStepsAt_succ, ev3,
      runStepsAt_zero]
  have qv1 : runStepsAt ramInstrAt2 1 s = v1 := ev1
  have qv2 : runStepsAt ramInstrAt2 2 s = v2 := by
    rw [runStepsAt_succ, ev1]
    exact ev2
  have hloadsSeg : loadAddrsAt ramInstrAt2 3 s = [] := by
    apply loadAddrsAt_eq_nil
    intro t ht d ca
    interval_cases t
    · show ramInstrAt2 s.pc ≠ .loadD d ca
      rw [hpc]
      intro hh; cases hh
    · rw [qv1]
      intro hh; cases hh
    · rw [qv2]
      intro hh; cases hh
  have hstoresSeg : storeAddrsAt ramInstrAt2 3 s = [] := by
    apply storeAddrsAt_eq_nil
    intro t ht ca ds
    interval_cases t
    · show ramInstrAt2 s.pc ≠ .storeD ca ds
      rw [hpc]
      intro hh; cases hh
    · rw [qv1]
      intro hh; cases hh
    · rw [qv2]
      intro hh; cases hh
  have hminSeg : ∀ q, q < 3 →
      (runStepsAt ramInstrAt2 q s).st = RamStatus.running := by
    intro q hq
    interval_cases q
    · exact hrun
    · rw [qv1]
      exact hrun
    · rw [qv2]
      exact hrun
  have hpcSeg : ∀ q, q < 3 → (runStepsAt ramInstrAt2 q s).pc ≠ 71 := by
    intro q hq
    interval_cases q
    · show s.pc ≠ 71
      rw [hpc]; decide
    · rw [qv1]; simp only [hv1]; decide
    · rw [qv2]; simp only [hv2]; decide
  have hv3Zero : v3.data dZero = BitVec.ofNat w 0 := by
    rw [hv3data dZero (by decide)]
    exact hZero
  obtain ⟨stepsC, yC, hstepsC, hfinC, hpcC, hstC, hrEC, hrNC, hrWC, hrOneC,
    hdAccC, hdOneC, hdZeroC, hrAddrC, hrMC, hrCursorC, hrIC, hdataC, hinputC,
    houtputC, hbC, hloadsC, hstoresC, hminC, hpcC71⟩ :=
    ramCTZ2_correct v3 hrun rfl hv3acc hv3Zero
      hv3N hv3W hv3One hv3output hbv3
  have hltDiag : diagonalBits (squareTarget (activeFormAt Q e he.le) pivot) <
      2 ^ (w - e) := by
    rw [← diagAccNat_eq_diagonalBits]
    exact diagAccNat_lt _ le_rfl
  have haccNat : (BitVec.ofNat w
      (diagonalBits (squareTarget (activeFormAt Q e he.le) pivot))).toNat =
      diagonalBits (squareTarget (activeFormAt Q e he.le) pivot) := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt
      (lt_of_lt_of_le hltDiag (pow_le_pow_right₀ (by norm_num) hmle))]
  have hrE' : yC.ctrl rE =
      ctzBounded w (diagonalBits (squareTarget (activeFormAt Q e he.le) pivot)) :=
    hrEC.trans (congrArg (ctzBounded w) haccNat)
  have hyCM : yC.ctrl rM = w - e := hrMC.trans hv3M
  have hyCursor : yC.ctrl rCursor = pivot.val := hrCursorC.trans hv3Cursor
  have hv3Addr : v3.ctrl rAddr = 0 := by
    simp only [hv3, hv2, Function.update_self]
  have hv3AddrC : yC.ctrl rAddr = 0 := hrAddrC.trans hv3Addr
  obtain ⟨y, hfinE, hpcE, hstE, hR, hEE, hI, hME, hWE, hCursorE, hAddrE, hdataE,
    hctrlE, hloadsE, hstoresE, hinputE, houtputE, hbE, hminE, hpcE71⟩ :=
    ramCTZ2ExitDispatch_correct hmle yC hstC hpcC hrE' hyCM hrWC hrOneC hv3AddrC hbC
  have hdEq : min (w - e)
      (ctzBounded w (diagonalBits (squareTarget (activeFormAt Q e he.le) pivot))) =
      diagonalContent (squareTarget (activeFormAt Q e he.le) pivot) := by
    rw [← ctzBounded_eq_min hmle hltDiag]
    exact diagonalContentFast_eq_diagonalContent (by omega) _
  have hfinTot : runStepsAt ramInstrAt2 (3 + stepsC + 9) s = y := by
    rw [runStepsAt_add, runStepsAt_add, hfinSeg, hfinC]
    exact hfinE
  have hstoresTot : storeAddrsAt ramInstrAt2 (3 + stepsC + 9) s = [] := by
    rw [storeAddrsAt_add, storeAddrsAt_add,
      runStepsAt_add ramInstrAt2 3 stepsC s, hfinSeg, hfinC, hstoresSeg,
      hstoresC, hstoresE]
    rfl
  have hloadsTot : loadAddrsAt ramInstrAt2 (3 + stepsC + 9) s = [] := by
    rw [loadAddrsAt_add, loadAddrsAt_add,
      runStepsAt_add ramInstrAt2 3 stepsC s, hfinSeg, hfinC, hloadsSeg,
      hloadsC, hloadsE]
    rfl
  refine ⟨3 + stepsC + 9, y, by omega, hfinTot, hpcE, hstE, ?_, ?_, ?_, hME,
    hWE, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hloadsTot, hstoresTot, ?_, ?_, hbE, ?_, ?_⟩
  · exact hR.trans hdEq
  · exact hI.trans hyCursor
  · exact hEE.trans (by omega : w - (w - e) = e)
  · exact hCursorE.trans hyCursor
  · exact (hctrlE rN (by decide) (by decide) (by decide) (by decide)).trans hrNC
  · exact (hctrlE rOne (by decide) (by decide) (by decide) (by decide)).trans
      hrOneC
  · exact (hdataE dOne).trans ((hdOneC).trans ((hv3data dOne (by decide)).trans hInv))
  · exact (hdataE dZero).trans hdZeroC
  · intro d hd1 hd2 hd3
    exact (hdataE d).trans ((hdataC d hd3 hd2).trans (hv3data d hd1))
  · intro c hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10 hc11
    have hdisj : c = rN ∨ c = rOne ∨ c = rM ∨ c = rW ∨ c = rCursor := by
      fin_cases c <;> first
        | decide
        | exact absurd rfl hc1
        | exact absurd rfl hc2
        | exact absurd rfl hc3
        | exact absurd rfl hc4
        | exact absurd rfl hc5
        | exact absurd rfl hc6
        | exact absurd rfl hc7
        | exact absurd rfl hc8
        | exact absurd rfl hc9
        | exact absurd rfl hc10
        | exact absurd rfl hc11
    have e1 : y.ctrl c = yC.ctrl c := hctrlE c hc1 hc2 hc3 hc4
    rcases hdisj with rfl | rfl | rfl | rfl | rfl
    · exact e1.trans (hrNC.trans hN.symm)
    · exact e1.trans (hrOneC.trans hOne.symm)
    · exact e1.trans (hrMC.trans (hv3M.trans hM.symm))
    · exact e1.trans (hrWC.trans hW.symm)
    · exact e1.trans (hrCursorC.trans (hv3Cursor.trans hCursor.symm))
  · exact hinputE.trans (hinputC.trans (show v3.input = s.input from rfl))
  · exact houtputE.trans houtputC
  · intro q hq
    by_cases hq3 : q < 3
    · exact hminSeg q hq3
    · by_cases hqC : q < 3 + stepsC
      · rw [show q = 3 + (q - 3) by omega, runStepsAt_add, hfinSeg]
        exact hminC (q - 3) (by omega)
      · rw [show q = (3 + stepsC) + (q - (3 + stepsC)) by omega,
          runStepsAt_add, runStepsAt_add, hfinSeg, hfinC]
        exact hminE (q - (3 + stepsC)) (by omega)
  · intro q hq
    by_cases hq3 : q < 3
    · exact hpcSeg q hq3
    · by_cases hqC : q < 3 + stepsC
      · rw [show q = 3 + (q - 3) by omega, runStepsAt_add, hfinSeg]
        exact hpcC71 (q - 3) (by omega)
      · rw [show q = (3 + stepsC) + (q - (3 + stepsC)) by omega,
          runStepsAt_add, runStepsAt_add, hfinSeg, hfinC]
        exact hpcE71 (q - (3 + stepsC)) (by omega)


/-- Pivot inversion and diagonal content: from the diagonal hit at 419 (pivot `i`, active
diagonal value `a` in `dCell`), run the inverse Newton, save the inverse in
`dOne`, OR-accumulate the square-target diagonal, and compute
`d = diagonalContent (squareTarget P i)` into `rRowEnd` at the running
boundary 534. Register map at exit: `rI` = pivot, `rRowEnd` = d,
`rCursor` = pivot, `rE` = e, `rM` = m, `rN` = n, `rW` = w, `rOne` = 1,
`dOne` = inverse, `dZero` = 0. -/
theorem ramDiagContent_correct {n w e : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (he : e < w) (Q : FormalQuadraticForm n w) {pivot : Fin n}
    {a : ZMod (2 ^ (w - e))} (s : RamState n w)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 419)
    (hi : s.ctrl rI = pivot.val) (hN : s.ctrl rN = n) (hOne : s.ctrl rOne = 1)
    (hE : s.ctrl rE = e) (hM : s.ctrl rM = w - e) (hW : s.ctrl rW = w)
    (hZero : s.data dZero = BitVec.ofNat w 0)
    (hinput : s.input = packedInput Q) (hbd : CtrlBounded s)
    (houtput : s.output = []) (hcell : s.data dCell = enc w a) :
    ∃ (steps : ℕ) (y : RamState n w),
      steps ≤ 122 * n + 63 * Nat.clog 2 w + 63 ∧
      runStepsAt ramInstrAt2 steps s = y ∧ y.pc = 534 ∧
      y.st = RamStatus.running ∧
      y.ctrl rRowEnd =
        diagonalContent (squareTarget (activeFormAt Q e he.le) pivot) ∧
      y.ctrl rI = pivot.val ∧ y.ctrl rE = e ∧
      y.ctrl rM = w - e ∧ y.ctrl rW = w ∧ y.ctrl rCursor = pivot.val ∧
      y.ctrl rN = n ∧ y.ctrl rOne = 1 ∧
      y.data dOne = enc w (newtonInverse (w - e) a) ∧
      y.data dZero = BitVec.ofNat w 0 ∧
      loadAddrsAt ramInstrAt2 steps s =
        (List.range' 0 n).flatMap
          (fun t => [triAddr n t t, triAddr n pivot.val t,
            triAddr n pivot.val t, triAddr n pivot.val pivot.val]) ∧
      (∀ c : Fin 16, c ≠ rCond → c ≠ rRowEnd → c ≠ rE → c ≠ rI →
        c ≠ rLo → c ≠ rHi → c ≠ rDiff → c ≠ rTmp → c ≠ rTmp2 →
        c ≠ rMid → c ≠ rAddr → c ≠ rCursor → y.ctrl c = s.ctrl c) ∧
      storeAddrsAt ramInstrAt2 steps s = [] ∧
      y.input = s.input ∧ y.output = [] ∧ CtrlBounded y ∧
      (∀ q, q < steps →
        (runStepsAt ramInstrAt2 q s).st = RamStatus.running) ∧
      newtonEntriesAt ramInstrAt2 steps s = 1 := by
  have hmle : w - e ≤ w := by omega
  have hclog : Nat.clog 2 (w - e) ≤ Nat.clog 2 w :=
    Nat.clog_mono_right 2 hmle
  obtain ⟨steps1, y1, hsteps1, hfin1, hpc1, hst1, hdOne1, hdZero1, hi1, hm1,
    hn1, he1, hone1, hw1, hloads1, hstores1, hinput1, houtput1, hb1,
    hmin1, hent1⟩ :=
    ramDiagNewton1_correct hn hw he Q s hrun hpc hi hN hOne hE hM hW hZero
      hinput hbd houtput hcell
  obtain ⟨y2, hfin2, hpc2, hst2, hi2, hcursor2, hdSh12, hdOne2, hdZero2, hn2,
    hone2, he2, hm2, hw2, hloads2, hstores2, hinput2, houtput2, hb2,
    hmin2, hent2⟩ :=
    ramDiagContentSetup_correct hn hw he Q y1 hst1 hpc1 hi1 hn1 hone1 he1 hm1
      hw1 hdZero1 hdOne1 hb1 houtput1
  obtain ⟨steps3, y3, hsteps3, hfin3, hpc3, hst3, hi3, hcursor3, hdSh13,
    hdOne3, hdZero3, hn3, he3, hm3, hw3, hone3, hloads3, hdata3, hctrl3,
    hstores3, hinput3, houtput3, hb3, hmin3, hpc3pc⟩ :=
    ramDiagContentLoop_correct hn hw he Q n 0 (by omega) y2 hpc2 hst2 hi2 hn2
      hone2 he2 hm2 hw2 hcursor2 hdZero2 hdOne2 hdSh12
      ((hinput2.trans hinput1).trans hinput) houtput2 hb2
  obtain ⟨steps4, y4, hsteps4, hfin4, hpc4, hst4, hR4, hI4, hE4, hM4, hW4,
    hCursor4, hN4, hOne4, hdOne4, hdZero4, hdata4, hctrl4, hloads4,
    hstores4, hinput4, houtput4, hb4, hmin4, hpc4pc⟩ :=
    ramDiagContentEval_correct hn hw he Q y3 hst3 hpc3 hdSh13 hm3 hw3
      hcursor3 hdOne3 hdZero3 hn3 hone3
      (((hinput3.trans hinput2).trans hinput1).trans hinput) houtput3 hb3
  have hfinTot : runStepsAt ramInstrAt2 (steps1 + 4 + steps3 + steps4) s = y4 := by
    rw [runStepsAt_add, runStepsAt_add, runStepsAt_add, hfin1, hfin2, hfin3]
    exact hfin4
  have hstoresTot : storeAddrsAt ramInstrAt2 (steps1 + 4 + steps3 + steps4) s = [] := by
    rw [storeAddrsAt_add, storeAddrsAt_add, storeAddrsAt_add,
      runStepsAt_add ramInstrAt2 (steps1 + 4) steps3 s,
      runStepsAt_add ramInstrAt2 steps1 4 s, hfin1, hfin2, hfin3,
      hstores1, hstores2, hstores3, hstores4]
    rfl
  have hloadsTot : loadAddrsAt ramInstrAt2 (steps1 + 4 + steps3 + steps4) s =
      (List.range' 0 n).flatMap
        (fun t => [triAddr n t t, triAddr n pivot.val t,
          triAddr n pivot.val t, triAddr n pivot.val pivot.val]) := by
    rw [loadAddrsAt_add, loadAddrsAt_add, loadAddrsAt_add,
      runStepsAt_add ramInstrAt2 (steps1 + 4) steps3 s,
      runStepsAt_add ramInstrAt2 steps1 4 s, hfin1, hfin2, hfin3, hloads1,
      hloads2, hloads3, hloads4]
    simp only [List.nil_append, List.append_nil]
  have hentTot : newtonEntriesAt ramInstrAt2 (steps1 + 4 + steps3 + steps4) s = 1 := by
    have hcum2 : runStepsAt ramInstrAt2 (steps1 + 4) s = y2 := by
      rw [runStepsAt_add, hfin1]
      exact hfin2
    have hcum3 : runStepsAt ramInstrAt2 (steps1 + 4 + steps3) s = y3 := by
      rw [runStepsAt_add, hcum2]
      exact hfin3
    rw [newtonEntriesAt_add, newtonEntriesAt_add, newtonEntriesAt_add, hcum3,
      newtonEntriesAt_eq_zero_of_pc_ne ramInstrAt2 steps4 y3 hpc4pc, hcum2,
      newtonEntriesAt_eq_zero_of_pc_ne ramInstrAt2 steps3 y2 hpc3pc, hfin1, hent2,
      hent1]
  refine ⟨steps1 + 4 + steps3 + steps4, y4, by omega, hfinTot, hpc4, hst4,
    hR4, hI4, hE4, hM4, hW4, hCursor4, hN4, hOne4, hdOne4, hdZero4,
    hloadsTot, ?_, hstoresTot, ?_, houtput4, hb4, ?_, hentTot⟩
  · intro c hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10 hc11 hc12
    have hdisj : c = rN ∨ c = rOne ∨ c = rM ∨ c = rW := by
      fin_cases c <;> first
        | decide
        | exact absurd rfl hc1
        | exact absurd rfl hc2
        | exact absurd rfl hc3
        | exact absurd rfl hc4
        | exact absurd rfl hc5
        | exact absurd rfl hc6
        | exact absurd rfl hc7
        | exact absurd rfl hc8
        | exact absurd rfl hc9
        | exact absurd rfl hc10
        | exact absurd rfl hc11
        | exact absurd rfl hc12
    have e1 : y4.ctrl c = y3.ctrl c := hctrl4 c hc1 hc2 hc3 hc4 hc5 hc6 hc7
      hc8 hc9 hc10 hc11
    rcases hdisj with rfl | rfl | rfl | rfl
    · exact e1.trans (hctrl3 rN hc1 hc2 hc4 hc5 hc6 hc7 hc8 hc9 hc10 hc11
        (by decide) hc3 |>.trans (hn2.trans hN.symm))
    · exact e1.trans (hctrl3 rOne hc1 hc2 hc4 hc5 hc6 hc7 hc8 hc9 hc10 hc11
        (by decide) hc3 |>.trans (hone2.trans hOne.symm))
    · exact e1.trans (hctrl3 rM hc1 hc2 hc4 hc5 hc6 hc7 hc8 hc9 hc10 hc11
        (by decide) hc3 |>.trans (hm2.trans hM.symm))
    · exact e1.trans (hw3.trans hW.symm)
  · exact hinput4.trans (hinput3.trans (hinput2.trans hinput1))
  · intro q hq
    by_cases hq1 : q < steps1
    · exact hmin1 q hq1
    · by_cases hq2 : q < steps1 + 4
      · rw [show q = steps1 + (q - steps1) by omega, runStepsAt_add, hfin1]
        exact hmin2 (q - steps1) (by omega)
      · by_cases hq3 : q < steps1 + 4 + steps3
        · rw [show q = (steps1 + 4) + (q - (steps1 + 4)) by omega,
            runStepsAt_add, runStepsAt_add, hfin1, hfin2]
          exact hmin3 (q - (steps1 + 4)) (by omega)
        · rw [show q = (steps1 + 4 + steps3) + (q - (steps1 + 4 + steps3)) by omega,
            runStepsAt_add, runStepsAt_add, runStepsAt_add, hfin1, hfin2,
            hfin3]
          exact hmin4 (q - (steps1 + 4 + steps3)) (by omega)

/-- Pivot search and diagonal content: from the outer head at 377, either the cross scan
hits at 412, or it exhausts (one-time `rI` reset) and the diagonal scan
either hits (then the block at 419 computes the inverse and diagonal content, exiting at
531) or exhausts to the reject label 498. -/
theorem ramCrossDiagContent_correct {n w e : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (he : e < w) (Q : FormalQuadraticForm n w) :
    ∀ (k i : ℕ) (_hk : i + k = n) (s : RamState n w),
      s.pc = 377 → s.st = RamStatus.running → s.ctrl rI = i →
      s.ctrl rN = n → s.ctrl rOne = 1 → s.ctrl rE = e →
      s.ctrl rM = w - e → s.ctrl rW = w →
      s.data dZero = BitVec.ofNat w 0 →
      s.input = packedInput Q → s.output = [] → CtrlBounded s →
      (∀ i' j' : Fin n, i'.val < i → i'.val ≤ j'.val → j'.val ≠ i'.val →
        (activeFormAt Q e he.le s(i', j')).val % 2 ≠ 1) →
      ∃ (steps : ℕ) (y : RamState n w),
        steps ≤ (24 * triangular k + 8 * k + 5) + (21 * n + 3) +
          (122 * n + 63 * Nat.clog 2 w + 63) ∧
        runStepsAt ramInstrAt2 steps s = y ∧
        ((∃ (i' j' : Fin n), i ≤ i'.val ∧ i'.val ≤ j'.val ∧ j'.val ≠ i'.val ∧
          (activeFormAt Q e he.le s(i', j')).val % 2 = 1 ∧
          (∀ i'' j'' : Fin n,
            (i''.val < i'.val ∨ (i''.val = i'.val ∧ j''.val < j'.val)) →
            i''.val ≤ j''.val → j''.val ≠ i''.val →
            (activeFormAt Q e he.le s(i'', j'')).val % 2 ≠ 1) ∧
          y.pc = 412 ∧ y.ctrl rI = i'.val ∧ y.ctrl rRowEnd = j'.val ∧
          y.data dCell = enc w (activeFormAt Q e he.le s(i', j')) ∧
          y.ctrl rE = e) ∨
        ((∀ i' j' : Fin n, i'.val ≤ j'.val → j'.val ≠ i'.val →
            (activeFormAt Q e he.le s(i', j')).val % 2 ≠ 1) ∧
          ((∃ i' : Fin n, (activeFormAt Q e he.le s(i', i')).val % 2 = 1 ∧
            (∀ i'' : Fin n, i''.val < i'.val →
              (activeFormAt Q e he.le s(i'', i'')).val % 2 ≠ 1) ∧
            y.pc = 534 ∧ y.ctrl rI = i'.val ∧
            y.ctrl rRowEnd =
              diagonalContent (squareTarget (activeFormAt Q e he.le) i') ∧
            y.data dOne =
              enc w (newtonInverse (w - e) (activeFormAt Q e he.le s(i', i'))) ∧
            y.ctrl rE = e ∧ y.ctrl rCursor = i'.val) ∨
          (y.pc = 498 ∧ y.ctrl rI = n ∧
            (∀ i' : Fin n,
              (activeFormAt Q e he.le s(i', i')).val % 2 ≠ 1))))) ∧
        y.st = RamStatus.running ∧ y.ctrl rW = w ∧ y.ctrl rE = e ∧
        (∃ L, loadAddrsAt ramInstrAt2 steps s = L ∧
          L.length ≤ triangular k + n + 4 * n ∧
          ∀ x ∈ L, ∃ i' j' : Fin n, x = triAddr n i'.val j'.val) ∧
        y.data dZero = BitVec.ofNat w 0 ∧
        (∀ c, c ≠ rCond → c ≠ rRowEnd → c ≠ rE → c ≠ rI → c ≠ rLo →
          c ≠ rHi → c ≠ rDiff → c ≠ rTmp → c ≠ rTmp2 → c ≠ rMid →
          c ≠ rAddr → c ≠ rCursor → y.ctrl c = s.ctrl c) ∧
        CtrlBounded y ∧ storeAddrsAt ramInstrAt2 steps s = [] ∧
        y.output = [] ∧ y.input = s.input ∧
        (∀ q, q < steps →
          (runStepsAt ramInstrAt2 q s).st = RamStatus.running) ∧
        ((y.pc = 534 ∧ newtonEntriesAt ramInstrAt2 steps s = 1) ∨
          (y.pc ≠ 534 ∧ newtonEntriesAt ramInstrAt2 steps s = 0)) := by
  intro k i hk s hpc hrun hI hN hOne hE hM hW hZero hinput houtput hbd hinv
  obtain ⟨steps1, y1, hsteps1, hy1fin, hdisj1, hy1st, hy1W, hy1loads,
    hy1data, hy1ctrl, hy1bd, hy1stores, hy1out, hy1input, hy1min, hy1pc71⟩ :=
    ramCrossDiagScan_correct hn hw he Q k i hk s hpc hrun hI hN hOne hE hM
      hW hZero hinput hbd hinv
  obtain ⟨L1, hL1eq, hL1len, hL1mem⟩ := hy1loads
  cases hdisj1 with
  | inl hf =>
      obtain ⟨i', j', hge, hle, hjne, hodd, hminprev, hypc, hyI, hyR, hycell⟩ := hf
      have hy1E : y1.ctrl rE = e :=
        (hy1ctrl rE (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)).trans hE
      refine ⟨steps1, y1, by omega, hy1fin, Or.inl ⟨i', j', hge, hle, hjne,
        hodd, hminprev, hypc, hyI, hyR, hycell, hy1E⟩, hy1st, hy1W, hy1E,
        ⟨L1, hL1eq, by omega, hL1mem⟩, ?_, ?_, hy1bd, hy1stores, ?_,
        hy1input, hy1min, ?_⟩
      · exact (hy1data dZero (by decide) (by decide)).trans hZero
      · intro c hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10 hc11 hc12
        exact hy1ctrl c hc1 hc2 hc4 hc5 hc6 hc7 hc8 hc9 hc10 hc11
      · exact hy1out.trans houtput
      · exact Or.inr ⟨by rw [hypc]; decide, newtonEntriesAt_eq_zero_of_pc_ne ramInstrAt2 steps1 s hy1pc71⟩
  | inr hf =>
      obtain ⟨hcrossEven, hdiagDisj⟩ := hf
      cases hdiagDisj with
      | inr hf2 =>
          obtain ⟨hypc, hyI, hdiagEven⟩ := hf2
          have hy1E : y1.ctrl rE = e :=
            (hy1ctrl rE (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide)).trans hE
          refine ⟨steps1, y1, by omega, hy1fin,
            Or.inr ⟨hcrossEven, Or.inr ⟨hypc, hyI, hdiagEven⟩⟩, hy1st, hy1W, hy1E,
            ⟨L1, hL1eq, by omega, hL1mem⟩, ?_, ?_, hy1bd, hy1stores, ?_,
            hy1input, hy1min, ?_⟩
          · exact (hy1data dZero (by decide) (by decide)).trans hZero
          · intro c hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10 hc11 hc12
            exact hy1ctrl c hc1 hc2 hc4 hc5 hc6 hc7 hc8 hc9 hc10 hc11
          · exact hy1out.trans houtput
          · exact Or.inr ⟨by rw [hypc]; decide, newtonEntriesAt_eq_zero_of_pc_ne ramInstrAt2 steps1 s hy1pc71⟩
      | inl hf2 =>
          obtain ⟨i', hodd2, hmin2, hypc2, hyI2, hycell2⟩ := hf2
          have hy1N : y1.ctrl rN = n :=
            (hy1ctrl rN (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide)).trans hN
          have hy1One : y1.ctrl rOne = 1 :=
            (hy1ctrl rOne (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide)).trans hOne
          have hy1E : y1.ctrl rE = e :=
            (hy1ctrl rE (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide)).trans hE
          have hy1M : y1.ctrl rM = w - e :=
            (hy1ctrl rM (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide)).trans hM
          have hy1Zero : y1.data dZero = BitVec.ofNat w 0 :=
            (hy1data dZero (by decide) (by decide)).trans hZero
          have hy1input' : y1.input = packedInput Q := hy1input.trans hinput
          have hy1output' : y1.output = [] := hy1out.trans houtput
          obtain ⟨steps2, y2, hsteps2, hy2fin, hypc2', hy2st, hR2, hI2, hE2,
            hM2, hW2, hCursor2, hN2, hOne2, hdOne2, hdZero2, hloads2, hctrl2,
            hstores2, hinput2, houtput2, hb2, hminD2, hentD2⟩ :=
            ramDiagContent_correct hn hw he Q y1 hy1st hypc2 hyI2 hy1N hy1One
              hy1E hy1M hy1W hy1Zero hy1input' hy1bd hy1output' hycell2
          have hfinTot : runStepsAt ramInstrAt2 (steps1 + steps2) s = y2 := by
            rw [runStepsAt_add, hy1fin]
            exact hy2fin
          have hstoresTot : storeAddrsAt ramInstrAt2 (steps1 + steps2) s = [] := by
            rw [storeAddrsAt_add, hy1fin, hy1stores, hstores2]
            rfl
          have hflatlen : ((List.range' 0 n).flatMap
              (fun t => [triAddr n t t, triAddr n i'.val t,
                triAddr n i'.val t, triAddr n i'.val i'.val])).length =
              4 * n := by
            simp [List.length_flatMap, List.length_range', Nat.mul_comm n 4]
          have hloadsComp : ∃ L, loadAddrsAt ramInstrAt2 (steps1 + steps2) s = L ∧
              L.length ≤ triangular k + n + 4 * n ∧
              ∀ x ∈ L, ∃ a b : Fin n, x = triAddr n a.val b.val := by
            refine ⟨L1 ++ (List.range' 0 n).flatMap
              (fun t => [triAddr n t t, triAddr n i'.val t,
                triAddr n i'.val t, triAddr n i'.val i'.val]), ?_, ?_, ?_⟩
            · rw [loadAddrsAt_add, hy1fin, hL1eq, hloads2]
            · rw [List.length_append, hflatlen]
              omega
            · intro x hx
              rw [List.mem_append] at hx
              rcases hx with hx | hx
              · exact hL1mem x hx
              · rw [List.mem_flatMap] at hx
                obtain ⟨t, htmem, hxt⟩ := hx
                rw [List.mem_range'] at htmem
                obtain ⟨u, hu, htu⟩ := htmem
                have htu' : t = u := by omega
                have htlt : u < n := hu
                rw [htu'] at hxt
                simp only [List.mem_cons] at hxt
                rcases hxt with h | h | h | h | h
                · rw [h]
                  exact ⟨⟨u, htlt⟩, ⟨u, htlt⟩, rfl⟩
                · rw [h]
                  exact ⟨i', ⟨u, htlt⟩, rfl⟩
                · rw [h]
                  exact ⟨i', ⟨u, htlt⟩, rfl⟩
                · rw [h]
                  exact ⟨i', i', rfl⟩
                · simp at h
          have hctrlComp : ∀ c, c ≠ rCond → c ≠ rRowEnd → c ≠ rE → c ≠ rI →
              c ≠ rLo → c ≠ rHi → c ≠ rDiff → c ≠ rTmp → c ≠ rTmp2 →
              c ≠ rMid → c ≠ rAddr → c ≠ rCursor → y2.ctrl c = s.ctrl c := by
            intro c hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10 hc11 hc12
            have e1 : y2.ctrl c = y1.ctrl c := hctrl2 c hc1 hc2 hc3 hc4 hc5
              hc6 hc7 hc8 hc9 hc10 hc11 hc12
            exact e1.trans (hy1ctrl c hc1 hc2 hc4 hc5 hc6 hc7 hc8 hc9 hc10 hc11)
          have hminComp : ∀ q, q < steps1 + steps2 →
              (runStepsAt ramInstrAt2 q s).st = RamStatus.running := by
            intro q hq
            by_cases hq1 : q < steps1
            · exact hy1min q hq1
            · rw [show q = steps1 + (q - steps1) by omega, runStepsAt_add,
                hy1fin]
              exact hminD2 (q - steps1) (by omega)
          refine ⟨steps1 + steps2, y2, by omega, hfinTot,
            Or.inr ⟨hcrossEven, Or.inl ⟨i', hodd2, hmin2, hypc2', hI2, hR2,
              hdOne2, hE2, hCursor2⟩⟩, hy2st, hW2, hE2, hloadsComp, hdZero2,
            hctrlComp, hb2,
            hstoresTot, houtput2, ?_, hminComp, ?_⟩
          · exact hinput2.trans hy1input
          · exact Or.inl ⟨hypc2', by rw [newtonEntriesAt_add, hy1fin, newtonEntriesAt_eq_zero_of_pc_ne ramInstrAt2 steps1 s hy1pc71, hentD2]⟩


/-! ## Diagonal dispatch (labels 534–550)

Entry is the diagonal-content exit boundary at 534 (`rRowEnd = d`,
`rI = rCursor = pivot`, `dOne` = first coupled-Newton inverse, `dZero = 0`).
The dispatch tests, in order, `d = m` (diagonalZero, exit 496),
`d` odd (rejection, exit 498), and otherwise prepares the first-minimum
scan at 596 (`dSh1 = dTmp = 2^d`, scan flag `dZero = 1`, `rI = 0`). -/

theorem ramInstrAt2_534 : ramInstrAt2 534 = .cmpEQC rCond rRowEnd rM := by decide
theorem ramInstrAt2_535 : ramInstrAt2 535 = .jumpIfC rCond 542 := by decide
theorem ramInstrAt2_536 : ramInstrAt2 536 = .movC rTmp rRowEnd := by decide
theorem ramInstrAt2_537 : ramInstrAt2 537 = .shrC rTmp rTmp rOne := by decide
theorem ramInstrAt2_538 : ramInstrAt2 538 = .addC rTmp rTmp rTmp := by decide
theorem ramInstrAt2_539 : ramInstrAt2 539 = .cmpEQC rCond rTmp rRowEnd := by decide
theorem ramInstrAt2_540 : ramInstrAt2 540 = .jumpIfC rCond 545 := by decide
theorem ramInstrAt2_541 : ramInstrAt2 541 = .jump 498 := by decide
theorem ramInstrAt2_542 : ramInstrAt2 542 = .movD dAcc dOne := by decide
theorem ramInstrAt2_543 : ramInstrAt2 543 = .constC rDiff 1 := by decide
theorem ramInstrAt2_544 : ramInstrAt2 544 = .jump 496 := by decide
theorem ramInstrAt2_545 : ramInstrAt2 545 = .constD dTmp 1 := by decide
theorem ramInstrAt2_546 : ramInstrAt2 546 = .shlD dTmp dTmp rRowEnd := by decide
theorem ramInstrAt2_547 : ramInstrAt2 547 = .movD dSh1 dTmp := by decide
theorem ramInstrAt2_548 : ramInstrAt2 548 = .constD dZero 1 := by decide
theorem ramInstrAt2_549 : ramInstrAt2 549 = .constC rI 0 := by decide
theorem ramInstrAt2_550 : ramInstrAt2 550 = .jump 596 := by decide

theorem ramDiagDispatchZero_correct {n w e m d piv : ℕ} {inv1 : BitVec w}
    (s : RamState n w)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 534)
    (hd : s.ctrl rRowEnd = d) (hdm : d = m)
    (hi : s.ctrl rI = piv) (hcursor : s.ctrl rCursor = piv)
    (hE : s.ctrl rE = e) (hM : s.ctrl rM = m) (hW : s.ctrl rW = w)
    (hN : s.ctrl rN = n) (hOne : s.ctrl rOne = 1)
    (hinv1 : s.data dOne = inv1) (hZero : s.data dZero = BitVec.ofNat w 0)
    (houtput : s.output = []) (hbd : CtrlBounded s) :
    ∃ y : RamState n w, runStepsAt ramInstrAt2 5 s = y ∧ y.pc = 496 ∧
      y.st = RamStatus.running ∧
      y.ctrl rDiff = 1 ∧ y.data dAcc = inv1 ∧ y.data dOne = inv1 ∧
      y.ctrl rRowEnd = d ∧ y.ctrl rI = piv ∧ y.ctrl rCursor = piv ∧
      y.ctrl rE = e ∧ y.ctrl rM = m ∧ y.ctrl rW = w ∧ y.ctrl rN = n ∧
      y.ctrl rOne = 1 ∧ y.data dZero = BitVec.ofNat w 0 ∧
      (∀ dd : Fin 8, dd ≠ dAcc → y.data dd = s.data dd) ∧
      (∀ c : Fin 16, c ≠ rCond → c ≠ rDiff → y.ctrl c = s.ctrl c) ∧
      loadAddrsAt ramInstrAt2 5 s = [] ∧ storeAddrsAt ramInstrAt2 5 s = [] ∧
      y.input = s.input ∧ y.output = [] ∧ CtrlBounded y ∧
      (∀ q, q < 5 → (runStepsAt ramInstrAt2 q s).st = RamStatus.running) ∧
      newtonEntriesAt ramInstrAt2 5 s = 0 := by
  have sm : 1 < ctrlBound n w := lt_of_lt_of_le (by decide) (le_512_ctrlBound n w)
  refine ⟨runStepsAt ramInstrAt2 5 s,rfl,?_⟩
  simp only [← and_assoc]
  refine ⟨⟨⟨?_,runStepsAt_ctrlBounded hbd⟩,runningBeforeReadExit ?_⟩,
    newtonEntriesAt_eq_zero_of_pc_ne _ _ _ (show ReadPrefix ramInstrAt2 (fun _ pc => pc ≠ 71) 5 s from ?_).atStep⟩ <;>
    simp +decide only [runStepsAt,loadAddrsAt,storeAddrsAt,ReadPrefix,stepAt,ramNextPc,Function.update_apply,
      Nat.reduceAdd,↓reduceIte,List.nil_append,true_and,and_true,ramInstrAt2_534,ramInstrAt2_535,
      ramInstrAt2_542,ramInstrAt2_543,ramInstrAt2_544,hrun,hpc,hd,hi,hcursor,hE,hM,hW,hN,hOne,
      hinv1,hZero,houtput,hdm,sm]
  repeat' first | constructor | (intros; simp_all only [↓reduceIte])

theorem ramDiagDispatchOdd_correct {n w e m d piv : ℕ} {inv1 : BitVec w}
    (s : RamState n w)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 534)
    (hd : s.ctrl rRowEnd = d) (hdm : d ≠ m) (hodd : d % 2 = 1)
    (hdmw : d ≤ m) (hmw : m ≤ w)
    (hi : s.ctrl rI = piv) (hcursor : s.ctrl rCursor = piv)
    (hE : s.ctrl rE = e) (hM : s.ctrl rM = m) (hW : s.ctrl rW = w)
    (hN : s.ctrl rN = n) (hOne : s.ctrl rOne = 1)
    (hinv1 : s.data dOne = inv1) (hZero : s.data dZero = BitVec.ofNat w 0)
    (houtput : s.output = []) (hbd : CtrlBounded s) :
    ∃ y : RamState n w, runStepsAt ramInstrAt2 8 s = y ∧ y.pc = 498 ∧
      y.st = RamStatus.running ∧
      y.ctrl rRowEnd = d ∧ y.ctrl rI = piv ∧ y.ctrl rCursor = piv ∧
      y.ctrl rE = e ∧ y.ctrl rM = m ∧ y.ctrl rW = w ∧ y.ctrl rN = n ∧
      y.ctrl rOne = 1 ∧ y.data dOne = inv1 ∧
      y.data dZero = BitVec.ofNat w 0 ∧
      (∀ dd : Fin 8, y.data dd = s.data dd) ∧
      (∀ c : Fin 16, c ≠ rCond → c ≠ rTmp → y.ctrl c = s.ctrl c) ∧
      loadAddrsAt ramInstrAt2 8 s = [] ∧ storeAddrsAt ramInstrAt2 8 s = [] ∧
      y.input = s.input ∧ y.output = [] ∧ CtrlBounded y ∧
      (∀ q, q < 8 → (runStepsAt ramInstrAt2 q s).st = RamStatus.running) ∧
      newtonEntriesAt ramInstrAt2 8 s = 0 := by
  have shr : d >>> 1 = d / 2 := by simp [Nat.shiftRight_eq_div_pow]
  have ok : d / 2 + d / 2 < ctrlBound n w := by have := w_lt_ctrlBound n w; omega
  have neq : d/2 + d/2 ≠ d := by omega
  refine ⟨runStepsAt ramInstrAt2 8 s,rfl,?_⟩
  simp only [← and_assoc]
  refine ⟨⟨⟨?_,runStepsAt_ctrlBounded hbd⟩,runningBeforeReadExit ?_⟩,
    newtonEntriesAt_eq_zero_of_pc_ne _ _ _ (show ReadPrefix ramInstrAt2 (fun _ pc => pc ≠ 71) 8 s from ?_).atStep⟩ <;>
    simp +decide only [runStepsAt,loadAddrsAt,storeAddrsAt,ReadPrefix,stepAt,ramNextPc,Function.update_apply,
      Nat.reduceAdd,↓reduceIte,List.nil_append,true_and,and_true,ramInstrAt2_534,ramInstrAt2_535,
      ramInstrAt2_536,ramInstrAt2_537,ramInstrAt2_538,ramInstrAt2_539,ramInstrAt2_540,
      ramInstrAt2_541,hrun,hpc,hd,hi,hcursor,hE,hM,hW,hN,hOne,hinv1,hZero,houtput,hdm,shr,ok,
      neq]
  intros; simp_all only [↓reduceIte]

theorem ramDiagDispatchEven_correct {n w e m d piv : ℕ} {inv1 : BitVec w}
    (s : RamState n w)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 534)
    (hd : s.ctrl rRowEnd = d) (hdm : d ≠ m) (heven : d % 2 = 0)
    (_hdmw : d ≤ m) (_hmw : m ≤ w) (hdltw : d < w)
    (_hi : s.ctrl rI = piv) (hcursor : s.ctrl rCursor = piv)
    (hE : s.ctrl rE = e) (hM : s.ctrl rM = m) (hW : s.ctrl rW = w)
    (hN : s.ctrl rN = n) (hOne : s.ctrl rOne = 1)
    (hinv1 : s.data dOne = inv1) (_hZero : s.data dZero = BitVec.ofNat w 0)
    (houtput : s.output = []) (hbd : CtrlBounded s) :
    ∃ y : RamState n w, runStepsAt ramInstrAt2 13 s = y ∧ y.pc = 596 ∧
      y.st = RamStatus.running ∧
      y.ctrl rI = 0 ∧ y.ctrl rRowEnd = d ∧ y.ctrl rTmp = d ∧
      y.data dSh1 = BitVec.ofNat w (2 ^ d) ∧
      y.data dTmp = BitVec.ofNat w (2 ^ d) ∧
      y.data dZero = BitVec.ofNat w 1 ∧ y.data dOne = inv1 ∧
      y.ctrl rCursor = piv ∧ y.ctrl rE = e ∧ y.ctrl rM = m ∧
      y.ctrl rW = w ∧ y.ctrl rN = n ∧ y.ctrl rOne = 1 ∧
      (∀ dd : Fin 8, dd ≠ dSh1 → dd ≠ dTmp → dd ≠ dZero →
        y.data dd = s.data dd) ∧
      (∀ c : Fin 16, c ≠ rCond → c ≠ rTmp → c ≠ rI → y.ctrl c = s.ctrl c) ∧
      loadAddrsAt ramInstrAt2 13 s = [] ∧ storeAddrsAt ramInstrAt2 13 s = [] ∧
      y.input = s.input ∧ y.output = [] ∧ CtrlBounded y ∧
      (∀ q, q < 13 → (runStepsAt ramInstrAt2 q s).st = RamStatus.running) ∧
      newtonEntriesAt ramInstrAt2 13 s = 0 := by
  have shr : d >>> 1 = d / 2 := by simp [Nat.shiftRight_eq_div_pow]
  have ok : d < ctrlBound n w := by have := w_lt_ctrlBound n w; omega
  have eq : d/2 + d/2 = d := by omega
  have pos : 0 < ctrlBound n w := by omega
  have mask : BitVec.ofNat w 1 <<< d = BitVec.ofNat w (2^d) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have h1w : 1 < 2 ^ w := Nat.one_lt_two_pow_iff.mpr (by omega)
    rw [Nat.mod_eq_of_lt h1w, Nat.shiftLeft_eq, Nat.one_mul]
  refine ⟨runStepsAt ramInstrAt2 13 s,rfl,?_⟩
  simp only [← and_assoc]
  refine ⟨⟨⟨?_,runStepsAt_ctrlBounded hbd⟩,runningBeforeReadExit ?_⟩,
    newtonEntriesAt_eq_zero_of_pc_ne _ _ _ (show ReadPrefix ramInstrAt2 (fun _ pc => pc ≠ 71) 13 s from ?_).atStep⟩ <;>
    simp +decide only [runStepsAt,loadAddrsAt,storeAddrsAt,ReadPrefix,stepAt,ramNextPc,Function.update_apply,
      Nat.reduceAdd,↓reduceIte,List.nil_append,true_and,and_true,ramInstrAt2_534,ramInstrAt2_535,
      ramInstrAt2_536,ramInstrAt2_537,ramInstrAt2_538,ramInstrAt2_539,ramInstrAt2_540,
      ramInstrAt2_545,ramInstrAt2_546,ramInstrAt2_547,ramInstrAt2_548,ramInstrAt2_549,
      ramInstrAt2_550,hrun,hpc,hd,hcursor,hE,hM,hW,hN,hOne,hinv1,houtput,hdm,shr,ok,eq,hdltw,
      mask,pos]
  repeat' first | constructor | (intros; simp_all only [↓reduceIte])


theorem nat_and_two_pow_sub_one (v d : ℕ) : v &&& (2 ^ d - 1) = v % 2 ^ d := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < d <;> simp [hi]

theorem nat_and_two_pow_eq_zero_iff (v d : ℕ) :
    (v &&& 2 ^ d = 0) ↔ v.testBit d = false := by
  constructor
  · intro h
    have := congrArg (fun x : ℕ => x.testBit d) h
    simp only [Nat.testBit_and, Nat.testBit_two_pow_self, Bool.and_true] at this
    simpa using this
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    by_cases hi : i = d
    · subst i
      simp [h]
    · have ht : (2 ^ d).testBit i = false := by
        rw [Nat.testBit_two_pow]
        exact decide_eq_false_iff_not.mpr (by omega)
      simp [ht]

theorem testBit_eq_shift_testBit_zero (v d : ℕ) :
    v.testBit d = (v >>> d).testBit 0 := by
  rw [Nat.testBit_shiftRight]
  simp

theorem dyadicVal_eq_iff_and {m : ℕ} (hm : 1 ≤ m) (x : Rw m) {d : ℕ} (hd : d < m) :
    dyadicVal x = d ↔ x.val &&& (2 ^ d - 1) = 0 ∧ x.val &&& 2 ^ d ≠ 0 := by
  have hdvd : (2 ^ d ∣ x.val) ↔ d ≤ dyadicVal x :=
    powTwo_dvd_val_iff_le_dyadicVal hm (le_of_lt hd) x
  have hdvd1 : (2 ^ (d + 1) ∣ x.val) ↔ d + 1 ≤ dyadicVal x :=
    powTwo_dvd_val_iff_le_dyadicVal hm hd x
  constructor
  · intro hval
    have hdvd' : 2 ^ d ∣ x.val := hdvd.mpr (le_of_eq hval.symm)
    refine ⟨?_, ?_⟩
    · rw [nat_and_two_pow_sub_one, ← Nat.dvd_iff_mod_eq_zero]
      exact hdvd'
    · intro hz
      have hbit : x.val.testBit d = false := (nat_and_two_pow_eq_zero_iff _ _).mp hz
      have hev : (x.val >>> d) % 2 = 0 := by
        have e1 : x.val.testBit d = (x.val >>> d).testBit 0 :=
          testBit_eq_shift_testBit_zero _ _
        rw [Nat.testBit_zero, hbit] at e1
        have h2 := Nat.mod_two_eq_zero_or_one (x.val >>> d)
        have hne : ¬ (x.val >>> d) % 2 = 1 := by
          intro hh
          rw [hh] at e1
          simp at e1
        omega
      obtain ⟨q, hq⟩ := hdvd'
      have hq2 : x.val >>> d = q := by
        rw [Nat.shiftRight_eq_div_pow, hq]
        exact Nat.mul_div_cancel_left q (pow_pos (by norm_num) d)
      have hqe : q % 2 = 0 := by
        rw [← hq2]
        exact hev
      have hdvd1' : 2 ^ (d + 1) ∣ x.val := by
        rw [hq]
        refine ⟨q / 2, ?_⟩
        have h2dvd : 2 ∣ q := Nat.dvd_iff_mod_eq_zero.mpr hqe
        calc 2 ^ d * q = 2 ^ d * (2 * (q / 2)) := by
              rw [Nat.mul_div_cancel' h2dvd]
          _ = 2 ^ (d + 1) * (q / 2) := by rw [pow_succ]; ring
      have hle := hdvd1.mp hdvd1'
      omega
  · rintro ⟨hlo, hbit⟩
    have hdvd' : 2 ^ d ∣ x.val := by
      rw [Nat.dvd_iff_mod_eq_zero, ← nat_and_two_pow_sub_one]
      exact hlo
    have hle : d ≤ dyadicVal x := hdvd.mp hdvd'
    have hnot : ¬ 2 ^ (d + 1) ∣ x.val := by
      intro hd1
      apply hbit
      rw [nat_and_two_pow_eq_zero_iff]
      obtain ⟨r, hr⟩ := hd1
      have hq2 : x.val >>> d = 2 * r := by
        rw [Nat.shiftRight_eq_div_pow, hr, pow_succ]
        have he : 2 ^ d * 2 * r = 2 ^ d * (2 * r) := by ring
        rw [he]
        exact Nat.mul_div_cancel_left _ (pow_pos (by norm_num) d)
      have e1 : x.val.testBit d = (x.val >>> d).testBit 0 :=
        testBit_eq_shift_testBit_zero _ _
      rw [e1, hq2, Nat.testBit_zero]
      have hmod : (2 * r) % 2 = 0 := by omega
      rw [hmod]
      simp
    have hlt : ¬ d + 1 ≤ dyadicVal x := fun hh => hnot (hdvd1.mpr hh)
    omega

theorem ctzBounded_two_pow {w d : ℕ} (hd : d < w) : ctzBounded w (2 ^ d) = d := by
  rw [ctzBounded_eq_truncatedFactorization]
  have hne : (2 ^ d : ℕ) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [ite_eq_right hne]
  have hfac : (2 ^ d).factorization 2 = d := by
    rw [Nat.factorization_pow]
    simp [Nat.prime_two.factorization]
  rw [hfac, min_eq_right (le_of_lt hd)]

/-! ## First-minimum scan (labels 585–607, CTZ 500–521, CTZ exit 522–531)

From the dispatch-even setup at 596 (`rI = j`, mask `dSh1 = 2^d`, scan flag
`dZero = 1`), each iteration evaluates the square target at `(j, j)` through
the shared square block (return via the mode flag at 482–485 to the mask
test at 585–595) and stops at the first `j` with
`dyadicVal (S s(j, j)) = d`, exiting at 531 through the FOUND sentinel. -/

theorem ramInstrAt2_363 : ramInstrAt2 363 = .jump 482 := by decide
theorem ramInstrAt2_482 : ramInstrAt2 482 = .constD dTmp 0 := by decide
theorem ramInstrAt2_483 : ramInstrAt2 483 = .eqD rCond dZero dTmp := by decide
theorem ramInstrAt2_484 : ramInstrAt2 484 = .jumpIfC rCond 486 := by decide
theorem ramInstrAt2_485 : ramInstrAt2 485 = .jump 585 := by decide
theorem ramInstrAt2_585 : ramInstrAt2 585 = .constD dTmp 1 := by decide
theorem ramInstrAt2_586 : ramInstrAt2 586 = .subD dTmp dSh1 dTmp := by decide
theorem ramInstrAt2_587 : ramInstrAt2 587 = .andD dTmp dCell dTmp := by decide
theorem ramInstrAt2_588 : ramInstrAt2 588 = .constD dAcc 0 := by decide
theorem ramInstrAt2_589 : ramInstrAt2 589 = .eqD rCond dTmp dAcc := by decide
theorem ramInstrAt2_590 : ramInstrAt2 590 = .jumpIfC rCond 592 := by decide
theorem ramInstrAt2_591 : ramInstrAt2 591 = .jump 601 := by decide
theorem ramInstrAt2_592 : ramInstrAt2 592 = .andD dTmp dCell dSh1 := by decide
theorem ramInstrAt2_593 : ramInstrAt2 593 = .eqD rCond dTmp dAcc := by decide
theorem ramInstrAt2_594 : ramInstrAt2 594 = .jumpIfC rCond 601 := by decide
theorem ramInstrAt2_595 : ramInstrAt2 595 = .jump 603 := by decide
theorem ramInstrAt2_596 : ramInstrAt2 596 = .cmpLTC rCond rI rN := by decide
theorem ramInstrAt2_597 : ramInstrAt2 597 = .jumpIfC rCond 599 := by decide
theorem ramInstrAt2_599 : ramInstrAt2 599 = .movC rRowEnd rI := by decide
theorem ramInstrAt2_600 : ramInstrAt2 600 = .jump 191 := by decide
theorem ramInstrAt2_601 : ramInstrAt2 601 = .addC rI rI rOne := by decide
theorem ramInstrAt2_602 : ramInstrAt2 602 = .jump 596 := by decide
theorem ramInstrAt2_603 : ramInstrAt2 603 = .constC rAddr 1 := by decide
theorem ramInstrAt2_604 : ramInstrAt2 604 = .movD dAcc dSh1 := by decide
theorem ramInstrAt2_605 : ramInstrAt2 605 = .jump 606 := by decide
theorem ramInstrAt2_606 : ramInstrAt2 606 = .constD dZero 0 := by decide
theorem ramInstrAt2_607 : ramInstrAt2 607 = .jump 500 := by decide

private theorem minHead {n w j : ℕ} (x : RamState n w) (pc : x.pc = 596)
    (st : x.st = .running) (hi : x.ctrl rI = j) (hn : x.ctrl rN = n) (lt : j < n) :
    ∃ y, NewtonFreePath x y 4 [] ∧ y.pc = 191 ∧ y.st = .running ∧ y.ctrl rI = j ∧
      y.ctrl rRowEnd = j ∧ y.data = x.data ∧ y.output = x.output ∧
      ∀ c, c ≠ rCond → c ≠ rRowEnd → y.ctrl c = x.ctrl c := by
  refine ⟨_,⟨rfl,?_,?_,?_⟩,?_⟩ <;>
    simp +decide only [runStepsAt,stepAt,ramNextPc,loadAddrsAt,storeAddrsAt,newtonEntriesAt,
      Function.update_apply,↓reduceIte,Nat.reduceAdd,List.nil_append,pc,st,hi,hn,lt,
      ramInstrAt2_596,ramInstrAt2_597,ramInstrAt2_599,ramInstrAt2_600,true_and]
  intros; simp_all only [↓reduceIte]

private theorem maskProbe {n w m d : ℕ} (hm : m ≤ w) (hd : d < m)
    (x : RamState n w) (pc : x.pc = 363) (st : x.st = .running)
    (flag : x.data dZero = BitVec.ofNat w 1) (bit : x.data dSh1 = BitVec.ofNat w (2^d))
    (v : Rw m) (cell : x.data dCell = enc w v) :
    ∃ k y, k ≤ 15 ∧ NewtonFreePath x y k [] ∧ y.pc = (if dyadicVal v = d then 603 else 601) ∧
      y.st = .running ∧ y.output = x.output ∧
      (∀ a, a ≠ dAcc → a ≠ dTmp → y.data a = x.data a) ∧
      ∀ c, c ≠ rCond → y.ctrl c = x.ctrl c := by
  have lt : 2^d < 2^w := Nat.pow_lt_pow_right (by decide) (by omega)
  have pos : 0 < 2^d := pow_pos (by decide) _
  have one : (BitVec.ofNat w 1).toNat = 1 := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have nz : BitVec.ofNat w 1 ≠ BitVec.ofNat w 0 := by
    intro h
    rw [h,BitVec.toNat_ofNat,Nat.zero_mod] at one
    contradiction
  have pow : (BitVec.ofNat w (2^d)).toNat = 2^d := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt lt]
  have sub : (BitVec.ofNat w (2^d) - BitVec.ofNat w 1).toNat = 2^d - 1 := by
    rw [BitVec.toNat_sub,pow,one,show 2^w-1+2^d = 2^d-1+2^w by omega,
      Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have test (u : BitVec w) : (enc w v &&& u = BitVec.ofNat w 0) ↔ v.val &&& u.toNat = 0 := by
    rw [← BitVec.toNat_inj,BitVec.toNat_and,enc_toNat hm,BitVec.toNat_ofNat,Nat.zero_mod]
  have spec := dyadicVal_eq_iff_and (by omega) v hd
  by_cases low : v.val &&& (2^d - 1) = 0
  · by_cases high : v.val &&& 2^d = 0
    · refine ⟨14,_,by decide,⟨rfl,?_,?_,?_⟩,?_⟩ <;>
        simp +decide only [runStepsAt,stepAt,ramNextPc,loadAddrsAt,storeAddrsAt,newtonEntriesAt,
          Function.update_apply,↓reduceIte,Nat.reduceAdd,List.nil_append,pc,st,flag,bit,cell,nz,
          ramInstrAt2_363,ramInstrAt2_482,ramInstrAt2_483,ramInstrAt2_484,ramInstrAt2_485,
          ramInstrAt2_585,ramInstrAt2_586,ramInstrAt2_587,ramInstrAt2_588,ramInstrAt2_589,
          ramInstrAt2_590,ramInstrAt2_592,ramInstrAt2_593,ramInstrAt2_594,
          spec,test,sub,low,pow,high,true_and]
      exact ⟨fun a i j => by simp [i,j],fun c i => by simp [i]⟩
    · refine ⟨15,_,by decide,⟨rfl,?_,?_,?_⟩,?_⟩ <;>
        simp +decide only [runStepsAt,stepAt,ramNextPc,loadAddrsAt,storeAddrsAt,newtonEntriesAt,
          Function.update_apply,↓reduceIte,Nat.reduceAdd,List.nil_append,pc,st,flag,bit,cell,nz,
          ramInstrAt2_363,ramInstrAt2_482,ramInstrAt2_483,ramInstrAt2_484,ramInstrAt2_485,
          ramInstrAt2_585,ramInstrAt2_586,ramInstrAt2_587,ramInstrAt2_588,ramInstrAt2_589,
          ramInstrAt2_590,ramInstrAt2_592,ramInstrAt2_593,ramInstrAt2_594,
          ramInstrAt2_595,
          spec,test,sub,low,pow,Ne,high,true_and]
      exact ⟨fun a i j => by simp [i,j],fun c i => by simp [i]⟩
  · refine ⟨12,_,by decide,⟨rfl,?_,?_,?_⟩,?_⟩ <;>
      simp +decide only [runStepsAt,stepAt,ramNextPc,loadAddrsAt,storeAddrsAt,newtonEntriesAt,
        Function.update_apply,↓reduceIte,Nat.reduceAdd,List.nil_append,pc,st,flag,bit,cell,nz,
        ramInstrAt2_363,ramInstrAt2_482,ramInstrAt2_483,ramInstrAt2_484,ramInstrAt2_485,
        ramInstrAt2_585,ramInstrAt2_586,ramInstrAt2_587,ramInstrAt2_588,ramInstrAt2_589,
        ramInstrAt2_590,ramInstrAt2_591,
        spec,test,sub,low,false_and,true_and]
    exact ⟨fun a i j => by simp [i,j],fun c i => by simp [i]⟩

private theorem minFound {n w : ℕ} (x : RamState n w) (pc : x.pc = 603) (st : x.st = .running) :
    ∃ y, NewtonFreePath x y 5 [] ∧ y.pc = 500 ∧ y.st = .running ∧ y.ctrl rAddr = 1 ∧
      y.data dAcc = x.data dSh1 ∧ y.data dZero = BitVec.ofNat w 0 ∧ y.output = x.output ∧
      (∀ a, a ≠ dAcc → a ≠ dZero → y.data a = x.data a) ∧
      ∀ c, c ≠ rAddr → y.ctrl c = x.ctrl c := by
  have ok : 1 < ctrlBound n w := lt_of_lt_of_le (by decide) (le_512_ctrlBound n w)
  refine ⟨_,⟨rfl,?_,?_,?_⟩,?_⟩ <;>
    simp +decide only [runStepsAt,stepAt,ramNextPc,loadAddrsAt,storeAddrsAt,newtonEntriesAt,
      Function.update_apply,↓reduceIte,Nat.reduceAdd,List.nil_append,pc,st,ok,
      ramInstrAt2_603,ramInstrAt2_604,ramInstrAt2_605,ramInstrAt2_606,ramInstrAt2_607,
      true_and]
  exact ⟨fun a i j => by simp [i,j],fun c i => by simp [i]⟩

private theorem minNext {n w j : ℕ} (x : RamState n w) (pc : x.pc = 601) (st : x.st = .running)
    (hi : x.ctrl rI = j) (one : x.ctrl rOne = 1) (lt : j+1 < ctrlBound n w) :
    ∃ y, NewtonFreePath x y 2 [] ∧ y.pc = 596 ∧ y.st = .running ∧ y.ctrl rI = j+1 ∧
      y.output = x.output ∧ y.data = x.data ∧ ∀ c, c ≠ rI → y.ctrl c = x.ctrl c := by
  refine ⟨_,⟨rfl,?_,?_,?_⟩,?_⟩ <;>
    simp +decide only [runStepsAt,stepAt,ramNextPc,loadAddrsAt,storeAddrsAt,newtonEntriesAt,
      Function.update_apply,↓reduceIte,Nat.reduceAdd,List.nil_append,pc,st,hi,one,lt,
      ramInstrAt2_601,ramInstrAt2_602,true_and]
  intros; simp_all only [↓reduceIte]

theorem ramMinScan_correct {n w e : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (he : e < w) (Q : FormalQuadraticForm n w) {pivot : Fin n}
    {inv1 : BitVec w} {d : ℕ} (hdlt : d < w - e) :
    ∀ (rem j : ℕ) (_h : j + rem = n) (s : RamState n w),
      s.pc = 596 → s.st = RamStatus.running → s.ctrl rI = j →
      s.ctrl rN = n → s.ctrl rOne = 1 → s.ctrl rE = e →
      s.ctrl rM = w - e → s.ctrl rW = w → s.ctrl rCursor = pivot.val →
      s.data dZero = BitVec.ofNat w 1 →
      s.data dSh1 = BitVec.ofNat w (2 ^ d) →
      s.data dOne = inv1 →
      s.input = packedInput Q → s.output = [] → CtrlBounded s →
      (∀ i : Fin n, i.val < j →
        dyadicVal (squareTarget (activeFormAt Q e he.le) pivot s(i, i)) ≠ d) →
      (∃ jj : Fin n, j ≤ jj.val ∧
        dyadicVal (squareTarget (activeFormAt Q e he.le) pivot s(jj, jj)) = d) →
      ∃ (steps : ℕ) (jj : Fin n) (y : RamState n w),
        steps ≤ 133 * rem + 30 + 11 * Nat.clog 2 w ∧
        runStepsAt ramInstrAt2 steps s = y ∧ y.pc = 531 ∧
        y.st = RamStatus.running ∧
        dyadicVal (squareTarget (activeFormAt Q e he.le) pivot s(jj, jj)) = d ∧
        (∀ i : Fin n, i.val < jj.val →
          dyadicVal (squareTarget (activeFormAt Q e he.le) pivot s(i, i)) ≠ d) ∧
        y.ctrl rI = jj.val ∧ y.ctrl rRowEnd = d ∧
        y.ctrl rCursor = pivot.val ∧ y.ctrl rE = e ∧ y.ctrl rM = w - e ∧
        y.ctrl rW = w ∧ y.ctrl rN = n ∧ y.ctrl rOne = 1 ∧ y.ctrl rAddr = 1 ∧
        y.data dCell =
          enc w (squareTarget (activeFormAt Q e he.le) pivot s(jj, jj)) ∧
        y.data dOne = inv1 ∧ y.data dZero = BitVec.ofNat w 0 ∧
        loadAddrsAt ramInstrAt2 steps s =
          (List.range' j (jj.val + 1 - j)).flatMap
            (fun t => [triAddr n t t, triAddr n pivot.val t,
              triAddr n pivot.val t, triAddr n pivot.val pivot.val]) ∧
        (∀ dd : Fin 8, dd ≠ dAcc → dd ≠ dCell → dd ≠ dX → dd ≠ dTmp →
          dd ≠ dSh1 → dd ≠ dOut → dd ≠ dZero → y.data dd = s.data dd) ∧
        (∀ c : Fin 16, c ≠ rCond → c ≠ rRowEnd → c ≠ rI → c ≠ rLo →
          c ≠ rHi → c ≠ rDiff → c ≠ rTmp → c ≠ rTmp2 → c ≠ rMid →
          c ≠ rAddr → c ≠ rE → y.ctrl c = s.ctrl c) ∧
        storeAddrsAt ramInstrAt2 steps s = [] ∧
        y.input = s.input ∧ y.output = [] ∧ CtrlBounded y ∧
        (∀ q, q < steps →
          (runStepsAt ramInstrAt2 q s).st = RamStatus.running) ∧
        newtonEntriesAt ramInstrAt2 steps s = 0 := by
  have hmle : w - e ≤ w := Nat.sub_le w e
  have hm1 : 1 ≤ w - e := by omega
  have hdltw : d < w := lt_of_lt_of_le hdlt hmle
  have h2dw : 2 ^ d < 2 ^ w := Nat.pow_lt_pow_right (by norm_num) hdltw
  intro rem
  induction rem with
  | zero =>
      intro j hjn s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hex
      obtain ⟨jj, hjj1, -⟩ := hex
      exfalso
      have := jj.isLt
      omega
  | succ rem ih =>
      intro j hjn s hpc hrun hI hN hOne hE hM hW hPiv hZero1 hSh1 hinv1 hinput
        houtput hbd hmin hex
      have hjlt : j < n := by omega
      obtain ⟨a4,head,pa,sa,ha4I,ha4R,da,oa,ca⟩ := minHead s hpc hrun hI hN hjlt
      have hbA4 : CtrlBounded a4 := head.run ▸ runStepsAt_ctrlBounded hbd
      have ha4input : a4.input = packedInput Q :=
        (show a4.input = s.input from head.run ▸ runStepsAt_input ramInstrAt2 4 s).trans hinput
      have ha4One := (ca rOne (by decide) (by decide)).trans hOne
      obtain ⟨steps1,y1,hsteps1,hfin1,hpc1,hst1,hcell1,hrW1,hrI1,hPiv1,hM1,hN1,hE1,
        hloads1,hdata1,hctrl1,hstores1,houtput1,_,_,_,hpcSq⟩ :=
        ramSquareTarget_correct hn hw he Q pivot ⟨j,hjlt⟩ ⟨j,hjlt⟩ a4 sa pa ha4I ha4R
          ((ca _ (by decide) (by decide)).trans hPiv) ((ca _ (by decide) (by decide)).trans hN)
          ha4One ((ca _ (by decide) (by decide)).trans hE) ((ca _ (by decide) (by decide)).trans hM)
          ((ca _ (by decide) (by decide)).trans hW) ha4input hbA4
      have square : NewtonFreePath a4 y1 steps1 [triAddr n j j,triAddr n pivot.val j,
          triAddr n pivot.val j,triAddr n pivot.val pivot.val] :=
        ⟨hfin1,hloads1,hstores1,newtonEntriesAt_eq_zero_of_pc_ne _ _ _ hpcSq⟩
      rw [(squareTargetCoefficientExecute_contract Q he.le he pivot ⟨j,hjlt⟩ ⟨j,hjlt⟩).1] at hcell1
      have keep (dd : Fin 8) (l : dd = dOne ∨ dd = dZero ∨ dd = dSh1) :
          y1.data dd = s.data dd := by
        refine (hdata1 dd ?_ ?_ ?_ ?_ ?_).trans (congrFun da dd)
        all_goals rcases l with h|h|h <;> rw [h] <;> decide
      have hy1One : y1.ctrl rOne = 1 :=
        (hctrl1 rOne (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)).trans ha4One
      obtain ⟨k,z,hk,probe,pz,sz,oz,dz,cz⟩ := maskProbe hmle hdlt y1 hpc1 hst1
        ((keep dZero (by simp)).trans hZero1) ((keep dSh1 (by simp)).trans hSh1) _ hcell1
      have pre := (head.join square).join probe
      have out := oz.trans (houtput1.trans (oa.trans houtput))
      have zOne := (cz rOne (by decide)).trans hy1One
      have zI : z.ctrl rI = j := (cz rI (by decide)).trans hrI1
      have zInv := (dz dOne (by decide) (by decide)).trans ((keep dOne (by simp)).trans hinv1)
      have zSh := (dz dSh1 (by decide) (by decide)).trans ((keep dSh1 (by simp)).trans hSh1)
      have zData (dd : Fin 8) (i : dd ≠ dAcc) (l : dd ≠ dCell) (m : dd ≠ dX)
          (t : dd ≠ dTmp) (p : dd ≠ dOut) : z.data dd = s.data dd :=
        (dz dd i t).trans ((hdata1 dd l i m t p).trans (congrFun da dd))
      by_cases hval : dyadicVal (squareTarget (activeFormAt Q e he.le) pivot
          s(⟨j, hjlt⟩, ⟨j, hjlt⟩)) = d
      · rw [ite_eq_left hval] at pz
        obtain ⟨f5,found,pf,hrunf5,hf5Addr,hacc,hf5Zero,of5,df,cf⟩ := minFound z pz sz
        have first := pre.join found
        have hbF5 : CtrlBounded f5 := first.run ▸ runStepsAt_ctrlBounded hbd
        have hf5Acc := hacc.trans zSh
        have hf5output := of5.trans out
        have hf5N := (cf rN (by decide)).trans ((cz rN (by decide)).trans hN1)
        have hf5W := (cf rW (by decide)).trans ((cz rW (by decide)).trans hrW1)
        have hf5M := (cf rM (by decide)).trans ((cz rM (by decide)).trans hM1)
        have hf5Piv := (cf rCursor (by decide)).trans ((cz rCursor (by decide)).trans hPiv1)
        have hf5I := (cf rI (by decide)).trans zI
        have hf5One := (cf rOne (by decide)).trans zOne
        have hf5Inv := (df dOne (by decide) (by decide)).trans zInv
        have hf5Cell := (df dCell (by decide) (by decide)).trans (dz dCell (by decide) (by decide))
        obtain ⟨stepsC, yC, hstepsC, hfinC2, hpcC, hstC, hrEC, hrNC, hrWC, hrOneC,
          hdAccC, hdOneC, hdZeroC, hrAddrC, hrMC, hrCursorC, hrIC, hdataC, hinputC,
          houtputC, hbC, hloadsC2, hstoresC2, hminC2, hpcC71⟩ :=
          ramCTZ2_correct f5 hrunf5 pf hf5Acc hf5Zero hf5N hf5W hf5One hf5output hbF5
        have hyCE : yC.ctrl rE = d := by
          rw [hrEC, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2dw]
          exact ctzBounded_two_pow hdltw
        have hyCM : yC.ctrl rM = w - e := hrMC.trans hf5M
        have hyCursor : yC.ctrl rCursor = pivot.val := hrCursorC.trans hf5Piv
        have hyI : yC.ctrl rI = j := hrIC.trans hf5I
        have hyAddr : yC.ctrl rAddr = 1 := hrAddrC.trans hf5Addr
        have hyCell : yC.data dCell = y1.data dCell :=
          (hdataC dCell (by decide) (by decide)).trans hf5Cell
        have hyInv : yC.data dOne = inv1 := hdOneC.trans hf5Inv
        obtain ⟨y, hfinE, hpcE, hstE, hR, hEE, hME, hWE, hCursorE, hAddrE, hIE,
          hdataE, hctrlE, hloadsE, hstoresE, hinputE, houtputE, hbE, hminE, hpcE71⟩ :=
          ramCTZ2ExitFound_correct hmle yC hstC hpcC hyCE hyCM hrWC hrOneC
            (by rw [hyAddr]) hbC
        have ctz : NewtonFreePath f5 yC stepsC [] :=
          ⟨hfinC2,hloadsC2,hstoresC2,newtonEntriesAt_eq_zero_of_pc_ne _ _ _ hpcC71⟩
        have done : NewtonFreePath yC y 7 [] :=
          ⟨hfinE,hloadsE,hstoresE,newtonEntriesAt_eq_zero_of_pc_ne _ _ _ hpcE71⟩
        have path := (first.join ctz).join done
        refine ⟨_,⟨j,hjlt⟩,y,?_,path.run,hpcE,hstE,hval,hmin,
          hIE.trans hyI, hR.trans (min_eq_right (le_of_lt hdlt)),
          hCursorE.trans hyCursor, hEE.trans (by omega : w - (w - e) = e),
          hME, hWE,
          (hctrlE rN (by decide) (by decide) (by decide)).trans hrNC,
          (hctrlE rOne (by decide) (by decide) (by decide)).trans hrOneC,
          hAddrE.trans hyAddr, (hdataE dCell).trans (hyCell.trans hcell1),
          (hdataE dOne).trans hyInv,(hdataE dZero).trans hdZeroC,?_,
          ?_,?_,path.stores,?_,houtputE.trans houtputC,hbE,
          runningBeforeReadExit (by rw [path.run]; exact hstE),path.count⟩
        · omega
        · rw [path.loads,show (⟨j,hjlt⟩ : Fin n).val+1-j = 1 by simp]
          rfl
        · intro dd i l m t u p q
          exact (hdataE dd).trans ((hdataC dd m u).trans ((df dd i q).trans (zData dd i l m t p)))
        · intro c hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10 hc11
          have hdisj : c = rN ∨ c = rOne ∨ c = rM ∨ c = rW ∨ c = rCursor := by
            fin_cases c <;> first
              | decide
              | exact absurd rfl hc1
              | exact absurd rfl hc2
              | exact absurd rfl hc3
              | exact absurd rfl hc4
              | exact absurd rfl hc5
              | exact absurd rfl hc6
              | exact absurd rfl hc7
              | exact absurd rfl hc8
              | exact absurd rfl hc9
              | exact absurd rfl hc10
              | exact absurd rfl hc11
          have e1 : y.ctrl c = yC.ctrl c := hctrlE c hc1 hc2 hc11
          rcases hdisj with rfl | rfl | rfl | rfl | rfl
          · exact e1.trans (hrNC.trans hN.symm)
          · exact e1.trans (hrOneC.trans hOne.symm)
          · exact e1.trans ((hrMC.trans hf5M).trans hM.symm)
          · exact e1.trans (hrWC.trans hW.symm)
          · exact e1.trans ((hrCursorC.trans hf5Piv).trans hPiv.symm)
        · rw [← path.run,runStepsAt_input]
      · rw [ite_eq_right hval] at pz
        obtain ⟨u2,nextStep,pu,su,iu,ou,du,cu⟩ :=
          minNext z pz sz zI zOne (lt_of_le_of_lt hjlt (n_lt_ctrlBound n w))
        have first := pre.join nextStep
        have bu : CtrlBounded u2 := first.run ▸ runStepsAt_ctrlBounded hbd
        have input : u2.input = s.input := first.run ▸ runStepsAt_input ramInstrAt2 (4+steps1+k+2) s
        have hu2min : ∀ i : Fin n, i.val < j + 1 →
            dyadicVal (squareTarget (activeFormAt Q e he.le) pivot s(i, i)) ≠ d := by
          intro i hi
          by_cases hie : i.val = j
          · have hii : i = ⟨j, hjlt⟩ := Fin.ext hie
            rw [hii]
            exact fun hh => hval hh
          · exact hmin i (by omega)
        have hu2ex : ∃ jj : Fin n, j + 1 ≤ jj.val ∧
            dyadicVal (squareTarget (activeFormAt Q e he.le) pivot s(jj, jj)) = d := by
          obtain ⟨jj, hjj1, hjj2⟩ := hex
          refine ⟨jj, ?_, hjj2⟩
          by_contra hlt
          have hlt : jj.val < j + 1 := Nat.lt_of_not_ge hlt
          have hdisj : jj.val = j ∨ jj.val < j := by omega
          rcases hdisj with hjj | hjj
          · have hiii : jj = ⟨j, hjlt⟩ := Fin.ext hjj
            rw [hiii] at hjj2
            exact hval hjj2
          · exact hmin jj hjj hjj2
        obtain ⟨steps2, jj, y2, hsteps2, hfin2, hpc2, hst2, hval2, hmin2, hI2y,
          hR2, hPiv2, hE2, hM2, hW2, hN2, hOne2, hAddr2, hCell2, hInv2, hZero2,
          hloads2, hdata2, hctrl2, hstores2, hinput2, houtput2, hb2, hminI2, hy2ent⟩ :=
          ih (j+1) (by omega) u2 pu su iu
            ((cu _ (by decide)).trans ((cz _ (by decide)).trans hN1))
            ((cu _ (by decide)).trans zOne)
            ((cu _ (by decide)).trans ((cz _ (by decide)).trans hE1))
            ((cu _ (by decide)).trans ((cz _ (by decide)).trans hM1))
            ((cu _ (by decide)).trans ((cz _ (by decide)).trans hrW1))
            ((cu _ (by decide)).trans ((cz _ (by decide)).trans hPiv1))
            ((congrFun du dZero).trans ((zData _ (by decide) (by decide) (by decide)
              (by decide) (by decide)).trans hZero1))
            ((congrFun du _).trans zSh) ((congrFun du _).trans zInv)
            (input.trans hinput) (ou.trans out) bu hu2min hu2ex
        have last : NewtonFreePath u2 y2 steps2 ((List.range' (j+1) (jj.val+1-(j+1))).flatMap
            (fun t => [triAddr n t t,triAddr n pivot.val t,triAddr n pivot.val t,
              triAddr n pivot.val pivot.val])) := ⟨hfin2,hloads2,hstores2,hy2ent⟩
        have path := first.join last
        refine ⟨_,jj,y2,?_,path.run,hpc2,hst2,hval2,hmin2,hI2y,hR2,hPiv2,hE2,hM2,hW2,hN2,
          hOne2,hAddr2,hCell2,hInv2,hZero2,?_,?_,?_,path.stores,hinput2.trans input,houtput2,
          hb2,runningBeforeReadExit (by rw [path.run]; exact hst2),path.count⟩
        · omega
        · have ge : j+1 ≤ jj.val := by
            by_contra! h
            exact hu2min jj h hval2
          rw [path.loads,show jj.val+1-j = (jj.val+1-(j+1))+1 by omega,List.range'_succ,List.flatMap_cons]
          rfl
        · intro dd i l m t u p q
          exact (hdata2 dd i l m t u p q).trans ((congrFun du dd).trans (zData dd i l m t p))
        · intro c C R I L H D T U M A E
          refine (hctrl2 c C R I L H D T U M A E).trans ((cu c I).trans ((cz c C).trans ?_))
          by_cases cw : c = rW
          · subst c; exact hrW1.trans hW.symm
          exact (hctrl1 c cw I R L H D T U M A C E).trans (ca c C R)


/-! ## Square normalization, small widths and the second Newton call (labels 662–729)

Entry is the FOUND sentinel boundary at 531 (`rRowEnd = d` even,
`rI = j`, `rCursor = pivot`, `dCell` = square-target value at `j`,
`dOne` = first inverse). Label 663 computes `k = m - d`; widths `k < 3`
take SMALL at 694 (root inverse `1`), otherwise the normalized target
`U` gives `q = 2 * (U.val / 8)`, the coupled Newton runs at tag 2 on
`(1, 1, -q)`, and RET2 at 720 restores both inverses and the pivots. -/

theorem ramInstrAt2_374 : ramInstrAt2 374 = .jump 720 := by decide
theorem ramInstrAt2_662 : ramInstrAt2 662 = .constD dZero 0 := by decide
theorem ramInstrAt2_663 : ramInstrAt2 663 = .subC rM rM rRowEnd := by decide
theorem ramInstrAt2_664 : ramInstrAt2 664 = .constC rTmp2 3 := by decide
theorem ramInstrAt2_665 : ramInstrAt2 665 = .cmpLTC rCond rM rTmp2 := by decide
theorem ramInstrAt2_666 : ramInstrAt2 666 = .jumpIfC rCond 694 := by decide
theorem ramInstrAt2_667 : ramInstrAt2 667 = .constC rTmp2 3 := by decide
theorem ramInstrAt2_668 : ramInstrAt2 668 = .cmpEQC rCond rM rTmp2 := by decide
theorem ramInstrAt2_669 : ramInstrAt2 669 = .jumpIfC rCond 678 := by decide
theorem ramInstrAt2_670 : ramInstrAt2 670 = .shrD dCell dCell rRowEnd := by decide
theorem ramInstrAt2_671 : ramInstrAt2 671 = .shrD dTmp dCell rTmp2 := by decide
theorem ramInstrAt2_672 : ramInstrAt2 672 = .shlD dTmp dTmp rOne := by decide
theorem ramInstrAt2_673 : ramInstrAt2 673 = .jump 680 := by decide
theorem ramInstrAt2_678 : ramInstrAt2 678 = .shrD dCell dCell rRowEnd := by decide
theorem ramInstrAt2_679 : ramInstrAt2 679 = .constD dTmp 0 := by decide
theorem ramInstrAt2_680 : ramInstrAt2 680 = .movD dX dTmp := by decide
theorem ramInstrAt2_681 : ramInstrAt2 681 = .subD dX dZero dX := by decide
theorem ramInstrAt2_682 : ramInstrAt2 682 = .subC rAddr rW rM := by decide
theorem ramInstrAt2_683 : ramInstrAt2 683 = .shlD dX dX rAddr := by decide
theorem ramInstrAt2_684 : ramInstrAt2 684 = .shrD dX dX rAddr := by decide
theorem ramInstrAt2_685 : ramInstrAt2 685 = .movD dZero dOne := by decide
theorem ramInstrAt2_686 : ramInstrAt2 686 = .constD dAcc 1 := by decide
theorem ramInstrAt2_687 : ramInstrAt2 687 = .constD dCell 1 := by decide
theorem ramInstrAt2_688 : ramInstrAt2 688 = .movC rMid rAddr := by decide
theorem ramInstrAt2_689 : ramInstrAt2 689 = .constC rDiff 2 := by decide
theorem ramInstrAt2_690 : ramInstrAt2 690 = .jump 691 := by decide
theorem ramInstrAt2_691 : ramInstrAt2 691 = .movC rRowEnd rI := by decide
theorem ramInstrAt2_692 : ramInstrAt2 692 = .movC rI rCursor := by decide
theorem ramInstrAt2_693 : ramInstrAt2 693 = .jump 71 := by decide
theorem ramInstrAt2_694 : ramInstrAt2 694 = .movD dAcc dOne := by decide
theorem ramInstrAt2_695 : ramInstrAt2 695 = .constD dOne 1 := by decide
theorem ramInstrAt2_696 : ramInstrAt2 696 = .constC rDiff 2 := by decide
theorem ramInstrAt2_697 : ramInstrAt2 697 = .movC rRowEnd rI := by decide
theorem ramInstrAt2_698 : ramInstrAt2 698 = .movC rI rCursor := by decide
theorem ramInstrAt2_699 : ramInstrAt2 699 = .subC rTmp rW rE := by decide
theorem ramInstrAt2_700 : ramInstrAt2 700 = .subC rTmp rTmp rM := by decide
theorem ramInstrAt2_701 : ramInstrAt2 701 = .shrC rLo rTmp rOne := by decide
theorem ramInstrAt2_702 : ramInstrAt2 702 = .subC rM rW rE := by decide
theorem ramInstrAt2_703 : ramInstrAt2 703 = .jump 496 := by decide
theorem ramInstrAt2_720 : ramInstrAt2 720 = .movC rRowEnd rRowEnd := by decide
theorem ramInstrAt2_721 : ramInstrAt2 721 = .subC rTmp rW rE := by decide
theorem ramInstrAt2_722 : ramInstrAt2 722 = .subC rTmp rTmp rM := by decide
theorem ramInstrAt2_723 : ramInstrAt2 723 = .shrC rLo rTmp rOne := by decide
theorem ramInstrAt2_724 : ramInstrAt2 724 = .subC rM rW rE := by decide
theorem ramInstrAt2_725 : ramInstrAt2 725 = .movD dAcc dZero := by decide
theorem ramInstrAt2_726 : ramInstrAt2 726 = .constD dZero 0 := by decide
theorem ramInstrAt2_727 : ramInstrAt2 727 = .constC rDiff 2 := by decide
theorem ramInstrAt2_728 : ramInstrAt2 728 = .movC rI rI := by decide
theorem ramInstrAt2_729 : ramInstrAt2 729 = .jump 496 := by decide

theorem zmod_neg_val {k : ℕ} (q : Rw k) :
    (-q).val = (2 ^ k - q.val) % 2 ^ k := by
  have h1 : ((2 ^ k - q.val : ℕ) : ZMod (2 ^ k)) = -q := by
    rw [Nat.cast_sub (le_of_lt (ZMod.val_lt q)), ZMod.natCast_self,
      ZMod.natCast_zmod_val, zero_sub]
  rw [← h1, ZMod.val_natCast]

theorem mask_neg_val {w k qv : ℕ} (_hk1 : 1 ≤ k) (_hkw : k ≤ w) (hqv : qv < 2 ^ k) :
    ((((2 ^ w - qv) % 2 ^ w) <<< (w - k)) % 2 ^ w) >>> (w - k) =
      (2 ^ k - qv) % 2 ^ k := by
  set t : ℕ := 2 ^ (w - k) with ht
  set u : ℕ := 2 ^ k with hu
  have htpos : 0 < t := pow_pos (by norm_num) _
  have hupos : 0 < u := pow_pos (by norm_num) _
  have h2wpos : 0 < 2 ^ w := pow_pos (by norm_num) _
  have h2kpos : 0 < 2 ^ k := pow_pos (by norm_num) _
  have htu : t * u = 2 ^ w := by
    rw [ht, hu, ← pow_add]
    congr 1
    omega
  by_cases hq0 : qv = 0
  · subst hq0
    simp [Nat.mod_self, Nat.zero_shiftLeft, Nat.zero_shiftRight]
  · have hqpos : 0 < qv := by omega
    have hS1 : (2 ^ w - qv) % 2 ^ w = 2 ^ w - qv :=
      Nat.mod_eq_of_lt (by omega)
    rw [hS1, Nat.shiftLeft_eq]
    have hle : qv * t ≤ 2 ^ w := by
      rw [← htu, Nat.mul_comm qv t]
      exact Nat.mul_le_mul le_rfl (le_of_lt hqv)
    have hdecomp : (2 ^ w - qv) * t = 2 ^ w * (t - 1) + (2 ^ w - qv * t) := by
      have hmul : 2 ^ w * (t - 1) + 2 ^ w = 2 ^ w * t := by
        rw [Nat.mul_sub_left_distrib, Nat.mul_one,
          Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ htpos)]
      rw [Nat.sub_mul, ← hmul, Nat.add_sub_assoc hle]
    rw [hdecomp, Nat.add_comm (2 ^ w * (t - 1)) (2 ^ w - qv * t),
      Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by have := Nat.mul_pos hqpos htpos; omega),
      Nat.shiftRight_eq_div_pow]
    have hdiv : 2 ^ w - qv * t = t * (u - qv) := by
      rw [← htu, Nat.mul_sub_left_distrib, Nat.mul_comm qv t]
    rw [hdiv, Nat.mul_div_cancel_left _ htpos,
      Nat.mod_eq_of_lt (by omega : u - qv < u)]

theorem shr_toNat {w : ℕ} (y : BitVec w) (a : ℕ) :
    (y >>> a).toNat = y.toNat >>> a := by
  simp


theorem ramFound2bSmall_correct {n w e d s k : ℕ} {pivot jj : Fin n}
    {inv1 : BitVec w} {U : Rw k}
    (hk1 : 1 ≤ k) (hk3 : k ≤ 2) (_hkw : k ≤ w) (hkm : k ≤ w - e) (hmk : (w - e) - k = d)
    (hsd : d = s + s) (hew : e ≤ w)
    (st : RamState n w)
    (hrun : st.st = RamStatus.running) (hpc : st.pc = 694)
    (hM : st.ctrl rM = k) (hE : st.ctrl rE = e) (hW : st.ctrl rW = w)
    (hN : st.ctrl rN = n) (hOne : st.ctrl rOne = 1)
    (hI : st.ctrl rI = jj.val) (hCursor : st.ctrl rCursor = pivot.val)
    (hinv1 : st.data dOne = inv1) (hZero : st.data dZero = BitVec.ofNat w 0)
    (houtput : st.output = []) (hbd : CtrlBounded st) :
    ∃ y : RamState n w, runStepsAt ramInstrAt2 10 st = y ∧ y.pc = 496 ∧
      y.st = RamStatus.running ∧
      y.ctrl rDiff = 2 ∧ y.ctrl rI = pivot.val ∧ y.ctrl rRowEnd = jj.val ∧
      y.ctrl rLo = s ∧ y.ctrl rM = w - e ∧ y.ctrl rE = e ∧ y.ctrl rW = w ∧
      y.ctrl rN = n ∧ y.ctrl rOne = 1 ∧
      y.data dAcc = inv1 ∧
      y.data dOne = enc w (newtonOddSquareInverse k U) ∧
      y.data dZero = BitVec.ofNat w 0 ∧
      (∀ c : Fin 16, c ≠ rCond → c ≠ rRowEnd → c ≠ rI → c ≠ rLo →
        c ≠ rHi → c ≠ rDiff → c ≠ rTmp → c ≠ rTmp2 → c ≠ rMid →
        c ≠ rAddr → c ≠ rE → c ≠ rCursor → c ≠ rM → y.ctrl c = st.ctrl c) ∧
      loadAddrsAt ramInstrAt2 10 st = [] ∧ storeAddrsAt ramInstrAt2 10 st = [] ∧
      y.input = st.input ∧ y.output = [] ∧ CtrlBounded y ∧
      (∀ q, q < 10 → (runStepsAt ramInstrAt2 q st).st = RamStatus.running) ∧
      newtonEntriesAt ramInstrAt2 10 st = 0 := by
  have ok : 2 < ctrlBound n w := lt_of_lt_of_le (by decide) (le_512_ctrlBound n w)
  have shr : (w-e-k) >>> 1 = s := by rw [Nat.shiftRight_eq_div_pow]; norm_num; omega
  have inv : enc w (newtonOddSquareInverse k U) = BitVec.ofNat w 1 := by
    have eq : newtonOddSquareInverse k U = 1 := by
      unfold newtonOddSquareInverse newtonOddSquareData
      simp [hk3]
    rw [eq,enc_one hk1]
  refine ⟨runStepsAt ramInstrAt2 10 st,rfl,?_⟩
  simp only [← and_assoc]
  refine ⟨⟨⟨?_,runStepsAt_ctrlBounded hbd⟩,runningBeforeReadExit ?_⟩,
    newtonEntriesAt_eq_zero_of_pc_ne _ _ _ (show ReadPrefix ramInstrAt2 (fun _ pc => pc ≠ 71) 10 st from ?_).atStep⟩ <;>
    simp +decide only [runStepsAt,loadAddrsAt,storeAddrsAt,ReadPrefix,stepAt,ramNextPc,Function.update_apply,
      Nat.reduceAdd,↓reduceIte,List.nil_append,true_and,and_true,ramInstrAt2_694,ramInstrAt2_695,
      ramInstrAt2_696,ramInstrAt2_697,ramInstrAt2_698,ramInstrAt2_699,ramInstrAt2_700,
      ramInstrAt2_701,ramInstrAt2_702,ramInstrAt2_703,hrun,hpc,hM,hE,hW,hN,hOne,hI,hCursor,
      hinv1,hZero,houtput,ok,hkm,hew,shr,inv]
  intros; simp_all only [↓reduceIte]


theorem ramFound2bNewton_correct {n w e d s k : ℕ} {pivot jj : Fin n}
    {inv1 : BitVec w} {U q : Rw k}
    (hk1 : 1 ≤ k) (hk2 : 2 < k) (hkw : k ≤ w) (hkm : k ≤ w - e) (hmk : (w - e) - k = d)
    (hsd : d = s + s) (hew : e ≤ w)
    (hq : q = ((2 * (U.val / 8) : ℕ) : Rw k))
    (st : RamState n w)
    (hrun : st.st = RamStatus.running) (hpc : st.pc = 680)
    (hM : st.ctrl rM = k) (hE : st.ctrl rE = e) (hW : st.ctrl rW = w)
    (hN : st.ctrl rN = n) (hOne : st.ctrl rOne = 1)
    (hI : st.ctrl rI = jj.val) (hCursor : st.ctrl rCursor = pivot.val)
    (hinv1 : st.data dOne = inv1) (hZero : st.data dZero = BitVec.ofNat w 0)
    (hdTmp : st.data dTmp = enc w q)
    (houtput : st.output = []) (hbd : CtrlBounded st) :
    ∃ (steps : ℕ) (y : RamState n w),
      steps ≤ 47 + 52 * Nat.clog 2 k ∧
      runStepsAt ramInstrAt2 steps st = y ∧ y.pc = 496 ∧
      y.st = RamStatus.running ∧
      y.ctrl rDiff = 2 ∧ y.ctrl rI = pivot.val ∧ y.ctrl rRowEnd = jj.val ∧
      y.ctrl rLo = s ∧ y.ctrl rM = w - e ∧ y.ctrl rE = e ∧ y.ctrl rW = w ∧
      y.ctrl rN = n ∧ y.ctrl rOne = 1 ∧
      y.data dAcc = inv1 ∧
      y.data dOne = enc w (newtonOddSquareInverse k U) ∧
      y.data dZero = BitVec.ofNat w 0 ∧
      (∀ c : Fin 16, c ≠ rCond → c ≠ rRowEnd → c ≠ rI → c ≠ rLo →
        c ≠ rHi → c ≠ rDiff → c ≠ rTmp → c ≠ rTmp2 → c ≠ rMid →
        c ≠ rAddr → c ≠ rE → c ≠ rCursor → c ≠ rM → y.ctrl c = st.ctrl c) ∧
      loadAddrsAt ramInstrAt2 steps st = [] ∧
      storeAddrsAt ramInstrAt2 steps st = [] ∧
      y.input = st.input ∧ y.output = [] ∧ CtrlBounded y ∧
      (∀ qq, qq < steps →
        (runStepsAt ramInstrAt2 qq st).st = RamStatus.running) ∧
      newtonEntriesAt ramInstrAt2 steps st = 1 := by
  have h2lt : 2 < ctrlBound n w :=
    lt_of_lt_of_le (by norm_num) (le_512_ctrlBound n w)
  have shift : w-k < w := by omega
  have neg : ((BitVec.ofNat w 0 - enc w q) <<< (w-k)) >>> (w-k) = enc w (-q) := by
    apply BitVec.eq_of_toNat_eq
    rw [shr_toNat,BitVec.toNat_shiftLeft,BitVec.toNat_sub,enc_toNat hkw,
      BitVec.toNat_ofNat,enc_toNat hkw,zmod_neg_val]
    simp only [Nat.zero_mod,add_zero]
    exact mask_neg_val hk1 hkw (ZMod.val_lt q)
  let m14 := runStepsAt ramInstrAt2 14 st
  have setup : m14.pc = 71 ∧ m14.st = .running ∧ m14.ctrl rM = k ∧
      m14.ctrl rOne = 1 ∧ m14.ctrl rMid = w-k ∧ m14.data dAcc = enc w (1 : Rw k) ∧
      m14.data dCell = enc w (1 : Rw k) ∧ m14.data dX = enc w (-q) ∧
      m14.ctrl rDiff = 2 ∧ m14.ctrl rW = w ∧ m14.ctrl rE = e ∧ m14.ctrl rN = n ∧
      m14.ctrl rI = pivot.val ∧ m14.ctrl rRowEnd = jj.val ∧
      m14.data dZero = inv1 ∧ m14.output = [] ∧
      loadAddrsAt ramInstrAt2 14 st = [] ∧ storeAddrsAt ramInstrAt2 14 st = [] ∧
      newtonEntriesAt ramInstrAt2 14 st = 0 := by
    simp +decide only [m14,runStepsAt,stepAt,ramNextPc,loadAddrsAt,storeAddrsAt,newtonEntriesAt,
      Function.update_apply,↓reduceIte,Nat.reduceAdd,List.nil_append,true_and,
      ramInstrAt2_680,ramInstrAt2_681,ramInstrAt2_682,ramInstrAt2_683,ramInstrAt2_684,
      ramInstrAt2_685,ramInstrAt2_686,ramInstrAt2_687,ramInstrAt2_688,ramInstrAt2_689,
      ramInstrAt2_690,ramInstrAt2_691,ramInstrAt2_692,ramInstrAt2_693,hrun,hpc,hW,hM,hOne,hE,hN,hI,hCursor,
      hinv1,hZero,houtput,hdTmp,h2lt,shift,hkw,neg,enc_one hk1]
  obtain ⟨entry,hrunm14,hm14M,hm14One,hm14Mid,hm14Acc,hm14Cell,hm14X,hm14Diff,
    hm14W,hm14E,hm14N,hm14I,hm14R,hm14Zero,out,l,t,count⟩ := setup
  have hb14 : CtrlBounded m14 := runStepsAt_ctrlBounded hbd
  obtain ⟨stepsN, yN, hstepsN, hfinN, hpcN, hstN, hdSh1N1, hdOneN1, hdSh1N2,
    hdOneN2, hdAccN, hdCellN, hdXN, hrMN, hrNN, hrWN, hrEN, hrIN, hrRN, hrDiffN,
    hdZeroN, hrOneN, hrMidN, hbN, hpcNlt, hloadsN, hstoresN, houtputN, hinputN,
    hminN, hpcN71⟩ :=
    ramNewton_correct hk1 hkw 1 1 (-q) m14 hrunm14 entry hm14M hm14One hm14Mid
      hm14Acc hm14Cell hm14X hb14
  have htag : yN.ctrl rDiff < 3 := by
    have h2 : yN.ctrl rDiff = 2 := hrDiffN.trans hm14Diff
    omega
  obtain ⟨stepsD, yD, hstepsD, hfinD, hstD, hpcD, hdataD, hctrlD, hbD, hloadsD,
    hstoresD, houtputD, hminD, hpcD71⟩ :=
    ramNewtonDispatch_correct yN hstN hpcN htag hbN
  have htag2 : yN.ctrl rDiff = 2 := hrDiffN.trans hm14Diff
  have hpcD374 : yD.pc = 374 := by
    rw [htag2] at hpcD
    rw [ite_eq_right (by norm_num : ¬ (2 : ℕ) = 0), ite_eq_right (by norm_num : ¬ (2 : ℕ) = 1)] at hpcD
    exact hpcD
  have hyDW : yD.ctrl rW = w :=
    (hctrlD rW (by decide) (by decide)).trans (hrWN.trans hm14W)
  have hyDE : yD.ctrl rE = e :=
    (hctrlD rE (by decide) (by decide)).trans (hrEN.trans hm14E)
  have hyDN : yD.ctrl rN = n :=
    (hctrlD rN (by decide) (by decide)).trans (hrNN.trans hm14N)
  have hyDOne : yD.ctrl rOne = 1 :=
    (hctrlD rOne (by decide) (by decide)).trans hrOneN
  have hyDM : yD.ctrl rM = k :=
    (hctrlD rM (by decide) (by decide)).trans (hrMN.trans hm14M)
  have hyDI : yD.ctrl rI = pivot.val :=
    (hctrlD rI (by decide) (by decide)).trans (hrIN.trans hm14I)
  have hyDR : yD.ctrl rRowEnd = jj.val :=
    (hctrlD rRowEnd (by decide) (by decide)).trans (hrRN.trans hm14R)
  have hyDZero : yD.data dZero = inv1 :=
    (hdataD dZero).trans (hdZeroN.trans hm14Zero)
  have hspec : newtonOddSquareInverse k U =
      (CoupledNewton.execute k 1 1 (-q)).output.2 := by
    simp only [newtonOddSquareInverse, newtonOddSquareData,
      ite_eq_right (show ¬ k ≤ 2 by omega), ← hq]
  have hyDOneD : yD.data dOne = enc w (newtonOddSquareInverse k U) :=
    (hdataD dOne).trans (hdOneN2.trans (congrArg (enc w) hspec.symm))
  have shr : (w-e-k) >>> 1 = s := by rw [Nat.shiftRight_eq_div_pow]; norm_num; omega
  have outD := houtputD.trans (houtputN.trans out)
  let y := runStepsAt ramInstrAt2 11 yD
  have ret : y.pc = 496 ∧ y.st = .running ∧ y.ctrl rDiff = 2 ∧ y.ctrl rI = pivot.val ∧
      y.ctrl rRowEnd = jj.val ∧ y.ctrl rLo = s ∧ y.ctrl rM = w-e ∧ y.ctrl rE = e ∧
      y.ctrl rW = w ∧ y.ctrl rN = n ∧ y.ctrl rOne = 1 ∧ y.data dAcc = inv1 ∧
      y.data dOne = enc w (newtonOddSquareInverse k U) ∧ y.data dZero = BitVec.ofNat w 0 ∧
      y.output = [] ∧ loadAddrsAt ramInstrAt2 11 yD = [] ∧ storeAddrsAt ramInstrAt2 11 yD = [] ∧
      newtonEntriesAt ramInstrAt2 11 yD = 0 := by
    simp +decide only [y,runStepsAt,stepAt,ramNextPc,loadAddrsAt,storeAddrsAt,newtonEntriesAt,
      Function.update_apply,↓reduceIte,Nat.reduceAdd,List.nil_append,true_and,
      ramInstrAt2_374,ramInstrAt2_720,ramInstrAt2_721,ramInstrAt2_722,ramInstrAt2_723,ramInstrAt2_724,
      ramInstrAt2_725,ramInstrAt2_726,ramInstrAt2_727,ramInstrAt2_728,
      ramInstrAt2_729,hstD,hpcD374,hyDW,hyDE,hyDN,
      hyDOne,hyDM,hyDI,hyDR,hyDZero,hyDOneD,outD,h2lt,hew,hkm,shr]
  obtain ⟨py,sy,dy,iy,ry,lo,my,ey,wy,ny,oy,acc,inv,zero,output,lr,tr,cr⟩ := ret
  have hfin14 : runStepsAt ramInstrAt2 14 st = m14 := rfl
  have hentN : newtonEntriesAt ramInstrAt2 stepsN m14 = 1 := by
    apply newtonEntriesAt_eq_one_of_pc ramInstrAt2 (s := m14) (t := stepsN)
    · omega
    · exact entry
    · exact hrunm14
    · intro qq hqq hqq0
      exact hpcN71 qq hqq hqq0
  have hcumN : runStepsAt ramInstrAt2 (14 + stepsN) st = yN := by
    rw [runStepsAt_add, hfin14]
    exact hfinN
  have hcumD : runStepsAt ramInstrAt2 (14 + stepsN + stepsD) st = yD := by
    rw [runStepsAt_add, hcumN]
    exact hfinD
  have path : runStepsAt ramInstrAt2 (14+stepsN+stepsD+11) st = y := by
    rw [runStepsAt_add,hcumD]
  refine ⟨_,y,?_,path,py,sy,dy,iy,ry,lo,my,ey,wy,ny,oy,acc,inv,zero,?_,?_,?_,
    path ▸ runStepsAt_input _ _ _,output,runStepsAt_ctrlBounded hbD,
    runningBeforeReadExit (by rw [path]; exact sy),?_⟩
  · omega
  · intro c hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10 hc11 hc12 hc13
    have hdisj : c = rN ∨ c = rOne ∨ c = rW := by
      fin_cases c <;> first
        | decide
        | exact absurd rfl hc1
        | exact absurd rfl hc2
        | exact absurd rfl hc3
        | exact absurd rfl hc4
        | exact absurd rfl hc5
        | exact absurd rfl hc6
        | exact absurd rfl hc7
        | exact absurd rfl hc8
        | exact absurd rfl hc9
        | exact absurd rfl hc10
        | exact absurd rfl hc11
        | exact absurd rfl hc12
        | exact absurd rfl hc13
    rcases hdisj with rfl | rfl | rfl
    · exact ny.trans hN.symm
    · exact oy.trans hOne.symm
    · exact wy.trans hW.symm
  · rw [loadAddrsAt_add,loadAddrsAt_add,loadAddrsAt_add,hcumD,hcumN,hfin14,l,hloadsN,hloadsD,lr]
    rfl
  · rw [storeAddrsAt_add,storeAddrsAt_add,storeAddrsAt_add,hcumD,hcumN,hfin14,t,hstoresN,hstoresD,tr]
    rfl
  · rw [newtonEntriesAt_add,newtonEntriesAt_add,newtonEntriesAt_add,hcumD,hcumN,hfin14,
      count,hentN,newtonEntriesAt_eq_zero_of_pc_ne _ _ _ hpcD71,cr]


theorem ramInstrAt2_531 : ramInstrAt2 531 = .jump 662 := by decide

private theorem normalizeSeed {w m d : ℕ} (hm : m ≤ w) (hd : d ≤ m)
    (v : Rw m) :
    (((enc w v >>> d) >>> (3 : ℕ)) <<< (1 : ℕ)) =
      enc w ((2 * ((exactDivPowTwo hd v).val / 8) : ℕ) : Rw (m-d)) := by
  let u := exactDivPowTwo hd v
  have hv : u.val = v.val / 2^d := by
    change ((v.val / 2^d : ℕ) : Rw (m-d)).val = _
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt]
    rw [Nat.div_lt_iff_lt_mul (pow_pos (by decide) _),← pow_add,Nat.sub_add_cancel hd]
    exact ZMod.val_lt _
  have lt := ZMod.val_lt u
  have l : 2 * (u.val / 8) < 2^(m-d) := by omega
  have lw : u.val / 8 * 2 < 2^w := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : m-d ≤ w)
    omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft,shr_toNat,shr_toNat,enc_toNat hm,enc_toNat (by omega : m-d ≤ w),
    ZMod.val_natCast,Nat.mod_eq_of_lt l,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,
    ← hv,Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt lw,Nat.mul_comm]

/-- The residual-width dispatch, including the guarded shift by three.
Only the wide path needs the actual square coefficient. -/
private theorem normalizeRun {n w m d : ℕ} (hm : m ≤ w) (hd : d ≤ m)
    (v : Rw m) (x : RamState n w)
    (st : x.st = .running) (pc : x.pc = 531) (row : x.ctrl rRowEnd = d)
    (width : x.ctrl rM = m) (one : x.ctrl rOne = 1)
    (cell : 3 < m-d → x.data dCell = enc w v) :
    ∃ k y, k ≤ 13 ∧ runStepsAt ramInstrAt2 k x = y ∧
      y.pc = (if m-d < 3 then 694 else 680) ∧ y.st = .running ∧ y.ctrl rM = m-d ∧
      y.data dZero = BitVec.ofNat w 0 ∧ y.data dOne = x.data dOne ∧
      (3 ≤ m-d → y.data dTmp =
        enc w ((2 * ((exactDivPowTwo hd v).val / 8) : ℕ) : Rw (m-d))) ∧
      (∀ c, c ≠ rM → c ≠ rTmp2 → c ≠ rCond → y.ctrl c = x.ctrl c) ∧
      loadAddrsAt ramInstrAt2 k x = [] ∧ storeAddrsAt ramInstrAt2 k x = [] ∧
      y.output = x.output ∧ newtonEntriesAt ramInstrAt2 k x = 0 := by
  have ok : 3 < ctrlBound n w := lt_of_lt_of_le (by decide) (le_512_ctrlBound n w)
  by_cases small : m-d < 3
  · have no : ¬ 3 ≤ m-d := by omega
    refine ⟨6,_,by decide,rfl,?_⟩
    simp +decide only [runStepsAt,loadAddrsAt,storeAddrsAt,newtonEntriesAt,stepAt,ramNextPc,
      Function.update_apply,Nat.reduceAdd,↓reduceIte,List.nil_append,true_and,and_true,
      ramInstrAt2_531,ramInstrAt2_662,ramInstrAt2_663,ramInstrAt2_664,ramInstrAt2_665,
      ramInstrAt2_666,
      st,pc,row,width,hd,ok,small,no]
    simp_all
  have dw : d < w := by omega
  by_cases eq : m-d = 3
  · have zero : enc w ((2 * ((exactDivPowTwo hd v).val / 8) : ℕ) : Rw (m-d)) =
        BitVec.ofNat w 0 := by
      have l := ZMod.val_lt (exactDivPowTwo hd v)
      have p : 2^(m-d) = 8 := by rw [eq]; rfl
      rw [Nat.div_eq_of_lt (lt_of_lt_of_eq l p),Nat.mul_zero,Nat.cast_zero]
      simp [enc]
    refine ⟨11,_,by decide,rfl,?_⟩
    simp +decide only [runStepsAt,loadAddrsAt,storeAddrsAt,newtonEntriesAt,stepAt,ramNextPc,
      Function.update_apply,Nat.reduceAdd,↓reduceIte,List.nil_append,true_and,and_true,
      ramInstrAt2_531,ramInstrAt2_662,ramInstrAt2_663,ramInstrAt2_664,ramInstrAt2_665,
      ramInstrAt2_666,ramInstrAt2_667,ramInstrAt2_668,ramInstrAt2_669,ramInstrAt2_678,
      ramInstrAt2_679,
      st,pc,row,width,hd,ok,zero,dw,eq]
    simp_all
  · have big : 3 < m-d := by omega
    have sw : 3 < w := by omega
    have ow : 1 < w := by omega
    refine ⟨13,_,by decide,rfl,?_⟩
    simp +decide only [runStepsAt,loadAddrsAt,storeAddrsAt,newtonEntriesAt,stepAt,ramNextPc,
      Function.update_apply,Nat.reduceAdd,↓reduceIte,List.nil_append,true_and,and_true,
      ramInstrAt2_531,ramInstrAt2_662,ramInstrAt2_663,ramInstrAt2_664,ramInstrAt2_665,
      ramInstrAt2_666,ramInstrAt2_667,ramInstrAt2_668,ramInstrAt2_669,ramInstrAt2_670,
      ramInstrAt2_671,ramInstrAt2_672,ramInstrAt2_673,
      st,pc,row,width,hd,ok,small,dw,eq,cell big,one,sw,ow,normalizeSeed hm hd]
    simp_all

private theorem normalizedResult {n w e : ℕ} (he : e < w)
    (Q : FormalQuadraticForm n w) {pivot jj : Fin n}
    {inv1 : BitVec w} {d s : ℕ}
    (hdlt : d < w - e) (hsd : d = s + s) (hsle : s + s ≤ w - e)
    (st : RamState n w)
    (hrun : st.st = RamStatus.running) (hpc : st.pc = 531)
    (hd : st.ctrl rRowEnd = d) (hM : st.ctrl rM = w - e) (hE : st.ctrl rE = e)
    (hW : st.ctrl rW = w) (hN : st.ctrl rN = n) (hOne : st.ctrl rOne = 1)
    (hI : st.ctrl rI = jj.val) (hCursor : st.ctrl rCursor = pivot.val)
    (_hAddr : st.ctrl rAddr = 1)
    (hCell : 3 < w-e-(s+s) → st.data dCell =
      enc w (squareTarget (activeFormAt Q e he.le) pivot s(jj, jj)))
    (hinv1 : st.data dOne = inv1) (_hZero : st.data dZero = BitVec.ofNat w 0)
    (houtput : st.output = []) (hbd : CtrlBounded st) :
    ∃ (steps : ℕ) (y : RamState n w),
      steps ≤ 60 + 52 * Nat.clog 2 w ∧
      runStepsAt ramInstrAt2 steps st = y ∧ y.pc = 496 ∧
      y.st = RamStatus.running ∧
      y.ctrl rDiff = 2 ∧ y.ctrl rI = pivot.val ∧ y.ctrl rRowEnd = jj.val ∧
      y.ctrl rLo = s ∧ y.ctrl rM = w - e ∧ y.ctrl rE = e ∧ y.ctrl rW = w ∧
      y.ctrl rN = n ∧ y.ctrl rOne = 1 ∧
      y.data dAcc = inv1 ∧
      y.data dOne = enc w (newtonOddSquareInverse ((w - e) - (s + s))
        (exactDivPowTwo hsle
          (squareTarget (activeFormAt Q e he.le) pivot s(jj, jj)))) ∧
      y.data dZero = BitVec.ofNat w 0 ∧
      (∀ c : Fin 16, c ≠ rCond → c ≠ rRowEnd → c ≠ rI → c ≠ rLo →
        c ≠ rHi → c ≠ rDiff → c ≠ rTmp → c ≠ rTmp2 → c ≠ rMid →
        c ≠ rAddr → c ≠ rE → c ≠ rCursor → c ≠ rM → y.ctrl c = st.ctrl c) ∧
      loadAddrsAt ramInstrAt2 steps st = [] ∧
      storeAddrsAt ramInstrAt2 steps st = [] ∧
      y.input = st.input ∧ y.output = [] ∧ CtrlBounded y ∧
      (∀ qq, qq < steps →
        (runStepsAt ramInstrAt2 qq st).st = RamStatus.running) ∧
      newtonEntriesAt ramInstrAt2 steps st = (if w-e-(s+s) < 3 then 0 else 1) := by
  let v := squareTarget (activeFormAt Q e he.le) pivot s(jj, jj)
  let u := exactDivPowTwo hsle v
  obtain ⟨k,x,hk,run,pc,r,m,z,a,q,c,l,t,o,count⟩ :=
    normalizeRun (Nat.sub_le w e) hsle v st hrun hpc (hd.trans hsd) hM hOne hCell
  have bx : CtrlBounded x := run ▸ runStepsAt_ctrlBounded hbd
  have ix : x.input = st.input := run ▸ runStepsAt_input ramInstrAt2 k st
  have ex := (c rE (by decide) (by decide) (by decide)).trans hE
  have wx := (c rW (by decide) (by decide) (by decide)).trans hW
  have nx := (c rN (by decide) (by decide) (by decide)).trans hN
  have ox := (c rOne (by decide) (by decide) (by decide)).trans hOne
  have jx := (c rI (by decide) (by decide) (by decide)).trans hI
  have px := (c rCursor (by decide) (by decide) (by decide)).trans hCursor
  have le : w-e-(s+s) ≤ w := by omega
  have clog := Nat.clog_mono_right 2 le
  by_cases small : w-e-(s+s) < 3
  · rw [ite_eq_left small] at pc
    obtain ⟨y,ry,py,sy,dY,iY,rY,lo,my,ey,wy,ny,oy,acc,inv,zy,cy,ly,ty,iy,out,bd,_,cnt⟩ :=
      ramFound2bSmall_correct (U := u) (pivot := pivot) (jj := jj)
        (by omega) (by omega) le (Nat.sub_le _ _) (by omega) hsd he.le
        x r pc m ex wx nx ox jx px (a.trans hinv1) z (o.trans houtput) bx
    have eq := (runStepsAt_add ramInstrAt2 k 10 st).trans (by rw [run,ry])
    refine ⟨_,y,by omega,eq,py,sy,dY,iY,rY,lo,my,ey,wy,ny,oy,acc,inv,zy,?_,?_,?_,
      iy.trans ix,out,bd,runningBeforeReadExit (by rw [eq]; exact sy),?_⟩
    · intro b b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13
      exact (cy b b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13).trans (c b b13 b8 b1)
    · rw [loadAddrsAt_add,run,l,ly]; rfl
    · rw [storeAddrsAt_add,run,t,ty]; rfl
    · rw [newtonEntriesAt_add,run,count,cnt,ite_eq_left small]
  · rw [ite_eq_right small] at pc
    obtain ⟨j,y,hj,ry,py,sy,dY,iY,rY,lo,my,ey,wy,ny,oy,acc,inv,zy,cy,ly,ty,iy,out,bd,_,cnt⟩ :=
      ramFound2bNewton_correct (U := u) (pivot := pivot) (jj := jj)
        (by omega) (by omega) le (Nat.sub_le _ _) (by omega) hsd he.le rfl
        x r pc m ex wx nx ox jx px (a.trans hinv1) z (q (by omega)) (o.trans houtput) bx
    have eq := (runStepsAt_add ramInstrAt2 k j st).trans (by rw [run,ry])
    refine ⟨_,y,by omega,eq,py,sy,dY,iY,rY,lo,my,ey,wy,ny,oy,acc,inv,zy,?_,?_,?_,
      iy.trans ix,out,bd,runningBeforeReadExit (by rw [eq]; exact sy),?_⟩
    · intro b b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13
      exact (cy b b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13).trans (c b b13 b8 b1)
    · rw [loadAddrsAt_add,run,l,ly]; rfl
    · rw [storeAddrsAt_add,run,t,ty]; rfl
    · rw [newtonEntriesAt_add,run,count,cnt,ite_eq_right small]

theorem ramFound2bSmallTop_correct {n w e : ℕ} (he : e < w)
    (Q : FormalQuadraticForm n w) {pivot jj : Fin n}
    {inv1 : BitVec w} {d s : ℕ}
    (hdlt : d < w - e) (hsd : d = s + s) (hsle : s + s ≤ w - e) (hk3 : (w - e) - (s + s) < 3)
    (st : RamState n w)
    (hrun : st.st = RamStatus.running) (hpc : st.pc = 531)
    (hd : st.ctrl rRowEnd = d) (hM : st.ctrl rM = w - e) (hE : st.ctrl rE = e)
    (hW : st.ctrl rW = w) (hN : st.ctrl rN = n) (hOne : st.ctrl rOne = 1)
    (hI : st.ctrl rI = jj.val) (hCursor : st.ctrl rCursor = pivot.val)
    (_hAddr : st.ctrl rAddr = 1)
    (_hCell : st.data dCell =
      enc w (squareTarget (activeFormAt Q e he.le) pivot s(jj, jj)))
    (hinv1 : st.data dOne = inv1) (_hZero : st.data dZero = BitVec.ofNat w 0)
    (houtput : st.output = []) (hbd : CtrlBounded st) :
    ∃ (steps : ℕ) (y : RamState n w),
      steps ≤ 60 + 52 * Nat.clog 2 w ∧
      runStepsAt ramInstrAt2 steps st = y ∧ y.pc = 496 ∧
      y.st = RamStatus.running ∧
      y.ctrl rDiff = 2 ∧ y.ctrl rI = pivot.val ∧ y.ctrl rRowEnd = jj.val ∧
      y.ctrl rLo = s ∧ y.ctrl rM = w - e ∧ y.ctrl rE = e ∧ y.ctrl rW = w ∧
      y.ctrl rN = n ∧ y.ctrl rOne = 1 ∧
      y.data dAcc = inv1 ∧
      y.data dOne = enc w (newtonOddSquareInverse ((w - e) - (s + s))
        (exactDivPowTwo hsle
          (squareTarget (activeFormAt Q e he.le) pivot s(jj, jj)))) ∧
      y.data dZero = BitVec.ofNat w 0 ∧
      (∀ c : Fin 16, c ≠ rCond → c ≠ rRowEnd → c ≠ rI → c ≠ rLo →
        c ≠ rHi → c ≠ rDiff → c ≠ rTmp → c ≠ rTmp2 → c ≠ rMid →
        c ≠ rAddr → c ≠ rE → c ≠ rCursor → c ≠ rM → y.ctrl c = st.ctrl c) ∧
      loadAddrsAt ramInstrAt2 steps st = [] ∧
      storeAddrsAt ramInstrAt2 steps st = [] ∧
      y.input = st.input ∧ y.output = [] ∧ CtrlBounded y ∧
      (∀ qq, qq < steps →
        (runStepsAt ramInstrAt2 qq st).st = RamStatus.running) ∧
      newtonEntriesAt ramInstrAt2 steps st = 0 := by
  simpa only [ite_eq_left hk3] using
    normalizedResult he Q (pivot := pivot) (jj := jj) hdlt hsd hsle st hrun hpc hd hM hE hW
      hN hOne hI hCursor _hAddr (by intro; omega) hinv1 _hZero houtput hbd



theorem ramFound2bNormA_correct {n w e : ℕ} (he : e < w)
    (Q : FormalQuadraticForm n w) {pivot jj : Fin n}
    {inv1 : BitVec w} {d s : ℕ}
    (hdlt : d < w - e) (hsd : d = s + s) (hsle : s + s ≤ w - e) (_hk3 : ¬ (w - e) - (s + s) < 3) (hkeq : (w - e) - (s + s) = 3)
    (st : RamState n w)
    (hrun : st.st = RamStatus.running) (hpc : st.pc = 531)
    (hd : st.ctrl rRowEnd = d) (hM : st.ctrl rM = w - e) (hE : st.ctrl rE = e)
    (hW : st.ctrl rW = w) (hN : st.ctrl rN = n) (hOne : st.ctrl rOne = 1)
    (hI : st.ctrl rI = jj.val) (hCursor : st.ctrl rCursor = pivot.val)
    (_hAddr : st.ctrl rAddr = 1)
    (_hCell : st.data dCell =
      enc w (squareTarget (activeFormAt Q e he.le) pivot s(jj, jj)))
    (hinv1 : st.data dOne = inv1) (_hZero : st.data dZero = BitVec.ofNat w 0)
    (houtput : st.output = []) (hbd : CtrlBounded st) :
    ∃ (steps : ℕ) (y : RamState n w),
      steps ≤ 60 + 52 * Nat.clog 2 w ∧
      runStepsAt ramInstrAt2 steps st = y ∧ y.pc = 496 ∧
      y.st = RamStatus.running ∧
      y.ctrl rDiff = 2 ∧ y.ctrl rI = pivot.val ∧ y.ctrl rRowEnd = jj.val ∧
      y.ctrl rLo = s ∧ y.ctrl rM = w - e ∧ y.ctrl rE = e ∧ y.ctrl rW = w ∧
      y.ctrl rN = n ∧ y.ctrl rOne = 1 ∧
      y.data dAcc = inv1 ∧
      y.data dOne = enc w (newtonOddSquareInverse ((w - e) - (s + s))
        (exactDivPowTwo hsle
          (squareTarget (activeFormAt Q e he.le) pivot s(jj, jj)))) ∧
      y.data dZero = BitVec.ofNat w 0 ∧
      (∀ c : Fin 16, c ≠ rCond → c ≠ rRowEnd → c ≠ rI → c ≠ rLo →
        c ≠ rHi → c ≠ rDiff → c ≠ rTmp → c ≠ rTmp2 → c ≠ rMid →
        c ≠ rAddr → c ≠ rE → c ≠ rCursor → c ≠ rM → y.ctrl c = st.ctrl c) ∧
      loadAddrsAt ramInstrAt2 steps st = [] ∧
      storeAddrsAt ramInstrAt2 steps st = [] ∧
      y.input = st.input ∧ y.output = [] ∧ CtrlBounded y ∧
      (∀ qq, qq < steps →
        (runStepsAt ramInstrAt2 qq st).st = RamStatus.running) ∧
      newtonEntriesAt ramInstrAt2 steps st = 1 := by
  -- The shared dispatch handles both residual widths internally.
  have narrow : ¬ 3 < w-e-(s+s) := by omega
  simpa only [ite_eq_right _hk3] using
    normalizedResult he Q (pivot := pivot) (jj := jj) hdlt hsd hsle st hrun hpc hd hM hE hW
      hN hOne hI hCursor _hAddr (fun h => (narrow h).elim) hinv1 _hZero houtput hbd



theorem ramFound2bNormB_correct {n w e : ℕ} (he : e < w)
    (Q : FormalQuadraticForm n w) {pivot jj : Fin n}
    {inv1 : BitVec w} {d s : ℕ}
    (hdlt : d < w - e) (hsd : d = s + s) (hsle : s + s ≤ w - e) (hk3 : ¬ (w - e) - (s + s) < 3) (hkeq : ¬ (w - e) - (s + s) = 3)
    (st : RamState n w)
    (hrun : st.st = RamStatus.running) (hpc : st.pc = 531)
    (hd : st.ctrl rRowEnd = d) (hM : st.ctrl rM = w - e) (hE : st.ctrl rE = e)
    (hW : st.ctrl rW = w) (hN : st.ctrl rN = n) (hOne : st.ctrl rOne = 1)
    (hI : st.ctrl rI = jj.val) (hCursor : st.ctrl rCursor = pivot.val)
    (_hAddr : st.ctrl rAddr = 1)
    (hCell : st.data dCell =
      enc w (squareTarget (activeFormAt Q e he.le) pivot s(jj, jj)))
    (hinv1 : st.data dOne = inv1) (_hZero : st.data dZero = BitVec.ofNat w 0)
    (houtput : st.output = []) (hbd : CtrlBounded st) :
    ∃ (steps : ℕ) (y : RamState n w),
      steps ≤ 60 + 52 * Nat.clog 2 w ∧
      runStepsAt ramInstrAt2 steps st = y ∧ y.pc = 496 ∧
      y.st = RamStatus.running ∧
      y.ctrl rDiff = 2 ∧ y.ctrl rI = pivot.val ∧ y.ctrl rRowEnd = jj.val ∧
      y.ctrl rLo = s ∧ y.ctrl rM = w - e ∧ y.ctrl rE = e ∧ y.ctrl rW = w ∧
      y.ctrl rN = n ∧ y.ctrl rOne = 1 ∧
      y.data dAcc = inv1 ∧
      y.data dOne = enc w (newtonOddSquareInverse ((w - e) - (s + s))
        (exactDivPowTwo hsle
          (squareTarget (activeFormAt Q e he.le) pivot s(jj, jj)))) ∧
      y.data dZero = BitVec.ofNat w 0 ∧
      (∀ c : Fin 16, c ≠ rCond → c ≠ rRowEnd → c ≠ rI → c ≠ rLo →
        c ≠ rHi → c ≠ rDiff → c ≠ rTmp → c ≠ rTmp2 → c ≠ rMid →
        c ≠ rAddr → c ≠ rE → c ≠ rCursor → c ≠ rM → y.ctrl c = st.ctrl c) ∧
      loadAddrsAt ramInstrAt2 steps st = [] ∧
      storeAddrsAt ramInstrAt2 steps st = [] ∧
      y.input = st.input ∧ y.output = [] ∧ CtrlBounded y ∧
      (∀ qq, qq < steps →
        (runStepsAt ramInstrAt2 qq st).st = RamStatus.running) ∧
      newtonEntriesAt ramInstrAt2 steps st = 1 := by
  -- The shared dispatch handles both residual widths internally.
  have wide : 3 < w-e-(s+s) := by omega
  simpa only [ite_eq_right (not_lt_of_ge wide.le)] using
    normalizedResult he Q (pivot := pivot) (jj := jj) hdlt hsd hsle st hrun hpc hd hM hE hW
      hN hOne hI hCursor _hAddr (fun _ => hCell) hinv1 _hZero houtput hbd





theorem ramFound2bNormalizeTop_correct {n w e : ℕ} (he : e < w)
    (Q : FormalQuadraticForm n w) {pivot jj : Fin n}
    {inv1 : BitVec w} {d s : ℕ}
    (hdlt : d < w - e) (hsd : d = s + s) (hsle : s + s ≤ w - e) (hk3 : ¬ (w - e) - (s + s) < 3)
    (st : RamState n w)
    (hrun : st.st = RamStatus.running) (hpc : st.pc = 531)
    (hd : st.ctrl rRowEnd = d) (hM : st.ctrl rM = w - e) (hE : st.ctrl rE = e)
    (hW : st.ctrl rW = w) (hN : st.ctrl rN = n) (hOne : st.ctrl rOne = 1)
    (hI : st.ctrl rI = jj.val) (hCursor : st.ctrl rCursor = pivot.val)
    (hAddr : st.ctrl rAddr = 1)
    (hCell : st.data dCell =
      enc w (squareTarget (activeFormAt Q e he.le) pivot s(jj, jj)))
    (hinv1 : st.data dOne = inv1) (hZero : st.data dZero = BitVec.ofNat w 0)
    (houtput : st.output = []) (hbd : CtrlBounded st) :
    ∃ (steps : ℕ) (y : RamState n w),
      steps ≤ 60 + 52 * Nat.clog 2 w ∧
      runStepsAt ramInstrAt2 steps st = y ∧ y.pc = 496 ∧
      y.st = RamStatus.running ∧
      y.ctrl rDiff = 2 ∧ y.ctrl rI = pivot.val ∧ y.ctrl rRowEnd = jj.val ∧
      y.ctrl rLo = s ∧ y.ctrl rM = w - e ∧ y.ctrl rE = e ∧ y.ctrl rW = w ∧
      y.ctrl rN = n ∧ y.ctrl rOne = 1 ∧
      y.data dAcc = inv1 ∧
      y.data dOne = enc w (newtonOddSquareInverse ((w - e) - (s + s))
        (exactDivPowTwo hsle
          (squareTarget (activeFormAt Q e he.le) pivot s(jj, jj)))) ∧
      y.data dZero = BitVec.ofNat w 0 ∧
      (∀ c : Fin 16, c ≠ rCond → c ≠ rRowEnd → c ≠ rI → c ≠ rLo →
        c ≠ rHi → c ≠ rDiff → c ≠ rTmp → c ≠ rTmp2 → c ≠ rMid →
        c ≠ rAddr → c ≠ rE → c ≠ rCursor → c ≠ rM → y.ctrl c = st.ctrl c) ∧
      loadAddrsAt ramInstrAt2 steps st = [] ∧
      storeAddrsAt ramInstrAt2 steps st = [] ∧
      y.input = st.input ∧ y.output = [] ∧ CtrlBounded y ∧
      (∀ qq, qq < steps →
        (runStepsAt ramInstrAt2 qq st).st = RamStatus.running) ∧
      newtonEntriesAt ramInstrAt2 steps st = 1 := by
  by_cases hkeq : (w - e) - (s + s) = 3
  · exact ramFound2bNormA_correct he Q hdlt hsd hsle hk3 hkeq st hrun hpc hd hM
      hE hW hN hOne hI hCursor hAddr hCell hinv1 hZero houtput hbd
  · exact ramFound2bNormB_correct he Q hdlt hsd hsle hk3 hkeq st hrun hpc hd hM
      hE hW hN hOne hI hCursor hAddr hCell hinv1 hZero houtput hbd
theorem ramFound2b_correct {n w e : ℕ} (he : e < w)
    (Q : FormalQuadraticForm n w) {pivot jj : Fin n}
    {inv1 : BitVec w} {d s : ℕ}
    (hdlt : d < w - e) (hsd : d = s + s) (hsle : s + s ≤ w - e)
    (st : RamState n w)
    (hrun : st.st = RamStatus.running) (hpc : st.pc = 531)
    (hd : st.ctrl rRowEnd = d) (hM : st.ctrl rM = w - e) (hE : st.ctrl rE = e)
    (hW : st.ctrl rW = w) (hN : st.ctrl rN = n) (hOne : st.ctrl rOne = 1)
    (hI : st.ctrl rI = jj.val) (hCursor : st.ctrl rCursor = pivot.val)
    (hAddr : st.ctrl rAddr = 1)
    (hCell : st.data dCell =
      enc w (squareTarget (activeFormAt Q e he.le) pivot s(jj, jj)))
    (hinv1 : st.data dOne = inv1) (hZero : st.data dZero = BitVec.ofNat w 0)
    (houtput : st.output = []) (hbd : CtrlBounded st) :
    ∃ (steps : ℕ) (y : RamState n w),
      steps ≤ 60 + 52 * Nat.clog 2 w ∧
      runStepsAt ramInstrAt2 steps st = y ∧ y.pc = 496 ∧
      y.st = RamStatus.running ∧
      y.ctrl rDiff = 2 ∧ y.ctrl rI = pivot.val ∧ y.ctrl rRowEnd = jj.val ∧
      y.ctrl rLo = s ∧ y.ctrl rM = w - e ∧ y.ctrl rE = e ∧ y.ctrl rW = w ∧
      y.ctrl rN = n ∧ y.ctrl rOne = 1 ∧
      y.data dAcc = inv1 ∧
      y.data dOne = enc w (newtonOddSquareInverse ((w - e) - (s + s))
        (exactDivPowTwo hsle
          (squareTarget (activeFormAt Q e he.le) pivot s(jj, jj)))) ∧
      y.data dZero = BitVec.ofNat w 0 ∧
      (∀ c : Fin 16, c ≠ rCond → c ≠ rRowEnd → c ≠ rI → c ≠ rLo →
        c ≠ rHi → c ≠ rDiff → c ≠ rTmp → c ≠ rTmp2 → c ≠ rMid →
        c ≠ rAddr → c ≠ rE → c ≠ rCursor → c ≠ rM → y.ctrl c = st.ctrl c) ∧
      loadAddrsAt ramInstrAt2 steps st = [] ∧
      storeAddrsAt ramInstrAt2 steps st = [] ∧
      y.input = st.input ∧ y.output = [] ∧ CtrlBounded y ∧
      (∀ qq, qq < steps →
        (runStepsAt ramInstrAt2 qq st).st = RamStatus.running) ∧
      newtonEntriesAt ramInstrAt2 steps st =
        (if (w - e) - (s + s) < 3 then 0 else 1) := by
  by_cases hk3 : (w - e) - (s + s) < 3
  · rw [ite_eq_left hk3]
    exact ramFound2bSmallTop_correct he Q hdlt hsd hsle hk3 st hrun hpc hd hM
      hE hW hN hOne hI hCursor hAddr hCell hinv1 hZero houtput hbd
  · rw [ite_eq_right hk3]
    exact ramFound2bNormalizeTop_correct he Q hdlt hsd hsle hk3 st hrun hpc hd hM
      hE hW hN hOne hI hCursor hAddr hCell hinv1 hZero houtput hbd


/-! ## Odd-cross Newton, diagonal parameter composition, decoder

The cross hit at 412 masks `-b` into `dOut` (412–418), loads `a` and `c`
through the shared diagonal-copy block at 440, sets Newton tag 0 and
continuations at 458–462, then returns through RET0 at 710–714. The
decoder equalities identify the RAM exits with `computeParamsAt` branch
by branch, using the finder characterizations below. -/

theorem triangleFind?_eq_some_of {n : ℕ} (q : Fin n → Fin n → Bool)
    {i' j' : Fin n}
    (hvalid : i'.val ≤ j'.val ∧ q i' j' = true)
    (hmin : ∀ a b : Fin n, a.val ≤ b.val →
      (a.val < i'.val ∨ (a.val = i'.val ∧ b.val < j'.val)) → q a b = false) :
    triangleFind? q = some (i', j') := by
  cases hscan : triangleFind? q with
  | none =>
      have hfalse := (triangleFind?_eq_none_iff q).mp hscan i' j' hvalid.1
      rw [hvalid.2] at hfalse
      cases hfalse
  | some ij =>
      obtain ⟨hle, hq, hminij⟩ := triangleFind?_minimal q hscan
      by_contra hne
      rcases lt_trichotomy ij.1.val i'.val with h1 | h1 | h1
      · have hfalse := hmin ij.1 ij.2 hle (Or.inl h1)
        rw [hq] at hfalse
        cases hfalse
      · rcases lt_trichotomy ij.2.val j'.val with h2 | h2 | h2
        · have hfalse := hmin ij.1 ij.2 hle (Or.inr ⟨h1, h2⟩)
          rw [hq] at hfalse
          cases hfalse
        · exact hne (congrArg some
            (show ij = (i', j') from Prod.ext (Fin.ext h1) (Fin.ext h2)))
        · have hfalse := hminij i' j' hvalid.1 (Or.inr ⟨h1.symm, h2⟩)
          rw [hvalid.2] at hfalse
          cases hfalse
      · have hfalse := hminij i' j' hvalid.1 (Or.inl (by omega))
        rw [hvalid.2] at hfalse
        cases hfalse

theorem firstOddCrossExec?_eq_some_of {n m : ℕ} (hm : 1 ≤ m)
    (P : FormalQuadraticForm n m) {i' j' : Fin n}
    (hle : i'.val ≤ j'.val) (hne : j' ≠ i')
    (hodd : (P s(i', j')).val % 2 = 1)
    (hmin : ∀ a b : Fin n,
      (a.val < i'.val ∨ (a.val = i'.val ∧ b.val < j'.val)) →
      a.val ≤ b.val → b ≠ a → (P s(a, b)).val % 2 ≠ 1) :
    firstOddCrossExec? P = some (i', j') := by
  rw [firstOddCrossExec_eq, ← firstOddCrossFast_eq hm]
  show triangleFind? (fun a b => decide (a ≠ b ∧ (P s(a, b)).val % 2 = 1)) =
    some (i', j')
  apply triangleFind?_eq_some_of
  · exact ⟨hle, decide_eq_true ⟨fun hh => hne hh.symm, hodd⟩⟩
  · intro a b hab hor
    exact decide_eq_false_iff_not.mpr
      (fun hh => hmin a b hor hab hh.1.symm hh.2)

theorem firstOddCrossExec?_eq_none_of {n m : ℕ} (hm : 1 ≤ m)
    (P : FormalQuadraticForm n m)
    (h : ∀ i' j' : Fin n, i'.val ≤ j'.val → j'.val ≠ i'.val →
      (P s(i', j')).val % 2 ≠ 1) :
    firstOddCrossExec? P = none := by
  rw [firstOddCrossExec_eq, ← firstOddCrossFast_eq hm]
  show triangleFind? (fun a b => decide (a ≠ b ∧ (P s(a, b)).val % 2 = 1)) =
    none
  rw [triangleFind?_eq_none_iff]
  intro a b hab
  exact decide_eq_false_iff_not.mpr
    (fun hh => h a b hab (fun hv => hh.1 (Fin.ext hv).symm) hh.2)

theorem firstMinDiagonalExec?_eq_some_of {n m : ℕ} (hm : 1 ≤ m)
    (S : FormalQuadraticForm n m) {d : ℕ} {jj : Fin n}
    (hval : dyadicVal (S s(jj, jj)) = d)
    (hmin : ∀ a : Fin n, a.val < jj.val → dyadicVal (S s(a, a)) ≠ d) :
    firstMinDiagonalExec? S d = some jj := by
  rw [firstMinDiagonalExec_eq, ← firstMinDiagonalFast_eq hm]
  show triangleFindDiagonal? (fun i => valuationMatchFast (S s(i, i)) d) =
    some jj
  apply triangleFindDiagonal?_eq_some_of
  · exact (valuationMatchFast_eq_true hm _ d).mpr hval
  · intro a ha
    cases hh : valuationMatchFast (S s(a, a)) d with
    | false => rfl
    | true => exact absurd ((valuationMatchFast_eq_true hm _ d).mp hh) (hmin a ha)

theorem exists_dyadicVal_eq_diagonalContent {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (S : FormalQuadraticForm n m) :
    ∃ jj : Fin n, dyadicVal (S s(jj, jj)) = diagonalContent S := by
  obtain ⟨jj, _, hjj⟩ := Finset.exists_min_image Finset.univ
    (fun i : Fin n => dyadicVal (S s(i, i))) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  refine ⟨jj, le_antisymm ?_ ?_⟩
  · exact (le_boundedMin_iff (fun i : Fin n => dyadicVal (S s(i, i)))).mpr
      ⟨dyadicVal_le_width hm _, fun i => hjj i (Finset.mem_univ i)⟩
  · show boundedMin m (fun i : Fin n => dyadicVal (S s(i, i))) ≤
      dyadicVal (S s(jj, jj))
    rw [boundedMin, Finset.fold_min_le]
    exact Or.inr ⟨jj, Finset.mem_univ jj, le_rfl⟩

theorem ramInstrAt2_412 : ramInstrAt2 412 = .subD dTmp dZero dCell := by decide
theorem ramInstrAt2_413 : ramInstrAt2 413 = .shlD dTmp dTmp rE := by decide
theorem ramInstrAt2_414 : ramInstrAt2 414 = .shrD dTmp dTmp rE := by decide
theorem ramInstrAt2_415 : ramInstrAt2 415 = .movD dOut dTmp := by decide
theorem ramInstrAt2_416 : ramInstrAt2 416 = .movC rCursor rRowEnd := by decide
theorem ramInstrAt2_417 : ramInstrAt2 417 = .movC rRowEnd rI := by decide
theorem ramInstrAt2_418 : ramInstrAt2 418 = .jump 440 := by decide
theorem ramInstrAt2_451 : ramInstrAt2 451 = .cmpEQC rCond rI rCursor := by decide
theorem ramInstrAt2_452 : ramInstrAt2 452 = .jumpIfC rCond 458 := by decide
theorem ramInstrAt2_453 : ramInstrAt2 453 = .movD dAcc dCell := by decide
theorem ramInstrAt2_454 : ramInstrAt2 454 = .movC rI rCursor := by decide
theorem ramInstrAt2_455 : ramInstrAt2 455 = .jump 440 := by decide
theorem ramInstrAt2_458 : ramInstrAt2 458 = .movD dX dCell := by decide
theorem ramInstrAt2_459 : ramInstrAt2 459 = .movD dCell dOut := by decide
theorem ramInstrAt2_460 : ramInstrAt2 460 = .constC rDiff 0 := by decide
theorem ramInstrAt2_461 : ramInstrAt2 461 = .movC rMid rE := by decide
theorem ramInstrAt2_462 : ramInstrAt2 462 = .jump 71 := by decide
theorem ramInstrAt2_372 : ramInstrAt2 372 = .jump 710 := by decide
theorem ramInstrAt2_710 : ramInstrAt2 710 = .movC rTmp rRowEnd := by decide
theorem ramInstrAt2_711 : ramInstrAt2 711 = .movC rRowEnd rI := by decide
theorem ramInstrAt2_712 : ramInstrAt2 712 = .movC rI rTmp := by decide
theorem ramInstrAt2_713 : ramInstrAt2 713 = .constD dZero 0 := by decide
theorem ramInstrAt2_714 : ramInstrAt2 714 = .jump 496 := by decide

theorem ramCrossNewton_correct {n w e : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (he : e < w) (Q : FormalQuadraticForm n w) {i' j' : Fin n}
    (hne : i'.val ≠ j'.val)
    (s : RamState n w)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 412)
    (hi : s.ctrl rI = i'.val) (hR : s.ctrl rRowEnd = j'.val)
    (hN : s.ctrl rN = n) (hOne : s.ctrl rOne = 1) (hE : s.ctrl rE = e)
    (hM : s.ctrl rM = w - e) (hW : s.ctrl rW = w)
    (hZero : s.data dZero = BitVec.ofNat w 0)
    (hinput : s.input = packedInput Q) (houtput : s.output = [])
    (hbd : CtrlBounded s)
    (hcell : s.data dCell = enc w (activeFormAt Q e he.le s(i', j'))) :
    ∃ (steps : ℕ) (y : RamState n w),
      steps ≤ 200 + 52 * Nat.clog 2 (w - e) ∧
      runStepsAt ramInstrAt2 steps s = y ∧ y.pc = 496 ∧
      y.st = RamStatus.running ∧
      y.ctrl rDiff = 0 ∧ y.ctrl rI = i'.val ∧ y.ctrl rRowEnd = j'.val ∧
      y.ctrl rM = w - e ∧ y.ctrl rE = e ∧ y.ctrl rW = w ∧
      y.ctrl rN = n ∧ y.ctrl rOne = 1 ∧
      y.data dSh1 = enc w (CoupledNewton.execute (w - e)
        (activeFormAt Q e he.le s(i', i'))
        (-(activeFormAt Q e he.le s(i', j')))
        (activeFormAt Q e he.le s(j', j'))).output.1 ∧
      y.data dOne = enc w (CoupledNewton.execute (w - e)
        (activeFormAt Q e he.le s(i', i'))
        (-(activeFormAt Q e he.le s(i', j')))
        (activeFormAt Q e he.le s(j', j'))).output.2 ∧
      y.data dZero = BitVec.ofNat w 0 ∧
      (∀ c : Fin 16, c ≠ rCond → c ≠ rRowEnd → c ≠ rI → c ≠ rLo →
        c ≠ rHi → c ≠ rDiff → c ≠ rTmp → c ≠ rTmp2 → c ≠ rMid →
        c ≠ rAddr → c ≠ rCursor → y.ctrl c = s.ctrl c) ∧
      loadAddrsAt ramInstrAt2 steps s =
        [triAddr n i'.val i'.val, triAddr n j'.val j'.val] ∧
      storeAddrsAt ramInstrAt2 steps s = [] ∧
      y.input = s.input ∧ y.output = [] ∧ CtrlBounded y ∧
      (∀ qq, qq < steps →
        (runStepsAt ramInstrAt2 qq s).st = RamStatus.running) ∧
      newtonEntriesAt ramInstrAt2 steps s = 1 := by
  have hmle : w - e ≤ w := Nat.sub_le w e
  have hm1 : 1 ≤ w - e := by omega
  have neg (q : Rw (w-e)) : ((BitVec.ofNat w 0 - enc w q) <<< e) >>> e = enc w (-q) := by
    apply BitVec.eq_of_toNat_eq
    rw [shr_toNat,BitVec.toNat_shiftLeft,BitVec.toNat_sub,enc_toNat hmle,
      BitVec.toNat_ofNat,enc_toNat hmle,zmod_neg_val]
    simp only [Nat.zero_mod,add_zero]
    have mask := mask_neg_val (w := w) (k := w-e) hm1 hmle (ZMod.val_lt q)
    rwa [Nat.sub_sub_self he.le] at mask
  let v7 := runStepsAt ramInstrAt2 7 s
  have setup : v7.pc = 440 ∧ v7.st = .running ∧ v7.ctrl rI = i'.val ∧
      v7.ctrl rRowEnd = i'.val ∧ v7.ctrl rCursor = j'.val ∧ v7.ctrl rN = n ∧
      v7.ctrl rOne = 1 ∧ v7.ctrl rE = e ∧ v7.ctrl rW = w ∧ v7.ctrl rM = w-e ∧
      v7.data dOut = enc w (-(activeFormAt Q e he.le s(i',j'))) ∧
      v7.input = packedInput Q ∧ v7.output = [] ∧ loadAddrsAt ramInstrAt2 7 s = [] ∧
      storeAddrsAt ramInstrAt2 7 s = [] ∧ newtonEntriesAt ramInstrAt2 7 s = 0 := by
    simp +decide only [runStepsAt,stepAt,ramNextPc,loadAddrsAt,storeAddrsAt,newtonEntriesAt,
      Function.update_apply,↓reduceIte,Nat.reduceAdd,List.nil_append,true_and,
      ramInstrAt2_412,ramInstrAt2_413,ramInstrAt2_414,ramInstrAt2_415,ramInstrAt2_416,
      ramInstrAt2_417,ramInstrAt2_418,v7,hrun,hpc,hcell,hZero,hi,hR,hN,hOne,hE,hM,hW,hinput,houtput,he,neg]
  obtain ⟨pa,sa,a0,a1,a2,a3,a4,a5,a6,a7,va,ia,oa,la,ta,na⟩ := setup
  have start : NewtonFreePath s v7 7 [] := ⟨rfl,la,ta,na⟩
  obtain ⟨yA, hfinA, hpcA, hstA, hcellA, haddrA, hloadsA, hdataA, hctrlA,
    hstoresA, hinputA, houtputA, hbA, hminA, hpcA71⟩ :=
    ramDiagCopy440_correct hn hw he Q (i := i') v7 sa pa a0 a3 a4 a5 ia (runStepsAt_ctrlBounded hbd)
  have A0 := (hctrlA rI (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans a0
  have A1 := (hctrlA rRowEnd (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans a1
  have A2 := (hctrlA rCursor (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans a2
  have A3 := (hctrlA rN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans a3
  have A4 := (hctrlA rOne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans a4
  have A5 := (hctrlA rE (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans a5
  have A6 := (hctrlA rW (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans a6
  have A7 := (hctrlA rM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans a7
  have Aout := (hdataA dOut (by decide)).trans va
  have Ain := hinputA.trans ia
  have Ao := houtputA.trans oa
  have readA : NewtonFreePath v7 yA 11 [triAddr n i'.val i'.val] :=
    ⟨hfinA,hloadsA,hstoresA,newtonEntriesAt_eq_zero_of_pc_ne _ _ _ hpcA71⟩
  let w5 := runStepsAt ramInstrAt2 5 yA
  have middle : w5.pc = 440 ∧ w5.st = .running ∧ w5.ctrl rI = j'.val ∧
      w5.ctrl rRowEnd = i'.val ∧ w5.ctrl rCursor = j'.val ∧ w5.ctrl rN = n ∧
      w5.ctrl rOne = 1 ∧ w5.ctrl rE = e ∧ w5.ctrl rW = w ∧ w5.ctrl rM = w-e ∧
      w5.data dOut = yA.data dOut ∧ w5.data dAcc = yA.data dCell ∧
      w5.input = packedInput Q ∧ w5.output = [] ∧ loadAddrsAt ramInstrAt2 5 yA = [] ∧
      storeAddrsAt ramInstrAt2 5 yA = [] ∧ newtonEntriesAt ramInstrAt2 5 yA = 0 := by
    simp +decide only [runStepsAt,stepAt,ramNextPc,loadAddrsAt,storeAddrsAt,newtonEntriesAt,
      Function.update_apply,↓reduceIte,Nat.reduceAdd,List.nil_append,true_and,
      ramInstrAt2_451,ramInstrAt2_452,ramInstrAt2_453,ramInstrAt2_454,
      ramInstrAt2_455,w5,hpcA,hstA,A0,A1,A2,A3,A4,A5,A6,A7,hne,Ain,Ao]
  obtain ⟨pb,sb,b0,b1,b2,b3,b4,b5,b6,b7,vb,ab,ib,ob,lb,tb,nb⟩ := middle
  have mid : NewtonFreePath yA w5 5 [] := ⟨rfl,lb,tb,nb⟩
  obtain ⟨yB, hfinB, hpcB, hstB, hcellB, haddrB, hloadsB, hdataB, hctrlB,
    hstoresB, hinputB, houtputB, hbB, hminB, hpcB71⟩ :=
    ramDiagCopy440_correct hn hw he Q (i := j') w5 sb pb b0 b3 b4 b5 ib (runStepsAt_ctrlBounded hbA)
  have B0 := (hctrlB rI (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans b0
  have B1 := (hctrlB rRowEnd (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans b1
  have B2 := (hctrlB rCursor (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans b2
  have B3 := (hctrlB rN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans b3
  have B4 := (hctrlB rOne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans b4
  have B5 := (hctrlB rE (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans b5
  have B6 := (hctrlB rW (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans b6
  have B7 := (hctrlB rM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans b7
  have Bout := (hdataB dOut (by decide)).trans (vb.trans Aout)
  have Bacc := (hdataB dAcc (by decide)).trans (ab.trans hcellA)
  have Bo := houtputB.trans ob
  have readB : NewtonFreePath w5 yB 11 [triAddr n j'.val j'.val] :=
    ⟨hfinB,hloadsB,hstoresB,newtonEntriesAt_eq_zero_of_pc_ne _ _ _ hpcB71⟩
  let x7 := runStepsAt ramInstrAt2 7 yB
  have bound : 0 < ctrlBound n w := lt_of_lt_of_le (by decide) (le_512_ctrlBound n w)
  have sub : w-(w-e) = e := by omega
  have ready : x7.pc = 71 ∧ x7.st = .running ∧ x7.ctrl rM = w-e ∧ x7.ctrl rOne = 1 ∧
      x7.ctrl rMid = w-(w-e) ∧ x7.data dAcc = yB.data dAcc ∧ x7.data dCell = yB.data dOut ∧
      x7.data dX = yB.data dCell ∧ x7.ctrl rDiff = 0 ∧ x7.ctrl rW = w ∧ x7.ctrl rE = e ∧
      x7.ctrl rN = n ∧ x7.ctrl rI = j'.val ∧ x7.ctrl rRowEnd = i'.val ∧ x7.output = [] ∧
      loadAddrsAt ramInstrAt2 7 yB = [] ∧ storeAddrsAt ramInstrAt2 7 yB = [] ∧
      newtonEntriesAt ramInstrAt2 7 yB = 0 := by
    simp +decide only [runStepsAt,stepAt,ramNextPc,loadAddrsAt,storeAddrsAt,newtonEntriesAt,
      Function.update_apply,↓reduceIte,Nat.reduceAdd,List.nil_append,true_and,
      ramInstrAt2_451,ramInstrAt2_452,ramInstrAt2_458,ramInstrAt2_459,ramInstrAt2_460,
      ramInstrAt2_461,ramInstrAt2_462,x7,hpcB,hstB,B0,B1,B2,B3,B4,B5,B6,B7,Bo,bound,sub]
  obtain ⟨entry,hrunx7,hx7M,hx7One,hx7Mid,acc,cell,coef,hx7Diff,hx7W,hx7E,hx7N,hx7I,hx7R,
    ox,lx,tx,nx⟩ := ready
  have prep : NewtonFreePath yB x7 7 [] := ⟨rfl,lx,tx,nx⟩
  have pre := (((start.join readA).join mid).join readB).join prep
  obtain ⟨stepsN, yN, hstepsN, hfinN, hpcN, hstN, hdSh1N1, hdOneN1, hdSh1N2,
    hdOneN2, hdAccN, hdCellN, hdXN, hrMN, hrNN, hrWN, hrEN, hrIN, hrRN, hrDiffN,
    hdZeroN, hrOneN, hrMidN, hbN, hpcNlt, hloadsN, hstoresN, houtputN, hinputN,
    hminN, hpcN71⟩ :=
    ramNewton_correct hm1 hmle _ _ _ x7 hrunx7 entry hx7M hx7One hx7Mid
      (acc.trans Bacc) (cell.trans Bout) (coef.trans hcellB) (runStepsAt_ctrlBounded hbB)
  have htag : yN.ctrl rDiff < 3 := by
    have h2 : yN.ctrl rDiff = 0 := hrDiffN.trans hx7Diff
    omega
  obtain ⟨stepsD, yD, hstepsD, hfinD, hstD, hpcD, hdataD, hctrlD, hbD, hloadsD,
    hstoresD, houtputD, hminD, hpcD71⟩ :=
    ramNewtonDispatch_correct yN hstN hpcN htag hbN
  have htag0 : yN.ctrl rDiff = 0 := hrDiffN.trans hx7Diff
  have hpcD372 : yD.pc = 372 := by
    rw [htag0] at hpcD
    rw [ite_eq_left rfl] at hpcD
    exact hpcD
  have hyDW : yD.ctrl rW = w :=
    (hctrlD rW (by decide) (by decide)).trans (hrWN.trans hx7W)
  have hyDE : yD.ctrl rE = e :=
    (hctrlD rE (by decide) (by decide)).trans (hrEN.trans hx7E)
  have hyDN : yD.ctrl rN = n :=
    (hctrlD rN (by decide) (by decide)).trans (hrNN.trans hx7N)
  have hyDOne : yD.ctrl rOne = 1 :=
    (hctrlD rOne (by decide) (by decide)).trans hrOneN
  have hyDM : yD.ctrl rM = w - e :=
    (hctrlD rM (by decide) (by decide)).trans (hrMN.trans hx7M)
  have hyDI : yD.ctrl rI = j'.val :=
    (hctrlD rI (by decide) (by decide)).trans (hrIN.trans hx7I)
  have hyDR : yD.ctrl rRowEnd = i'.val :=
    (hctrlD rRowEnd (by decide) (by decide)).trans (hrRN.trans hx7R)
  have hyDDiff : yD.ctrl rDiff = 0 :=
    (hctrlD rDiff (by decide) (by decide)).trans htag0
  let y := runStepsAt ramInstrAt2 6 yD
  have out := houtputD.trans (houtputN.trans ox)
  have ret : y.pc = 496 ∧ y.st = .running ∧ y.ctrl rDiff = 0 ∧ y.ctrl rI = i'.val ∧
      y.ctrl rRowEnd = j'.val ∧ y.ctrl rM = w-e ∧ y.ctrl rE = e ∧ y.ctrl rW = w ∧
      y.ctrl rN = n ∧ y.ctrl rOne = 1 ∧ y.data dSh1 = yD.data dSh1 ∧
      y.data dOne = yD.data dOne ∧ y.data dZero = BitVec.ofNat w 0 ∧ y.output = [] ∧
      loadAddrsAt ramInstrAt2 6 yD = [] ∧ storeAddrsAt ramInstrAt2 6 yD = [] ∧
      newtonEntriesAt ramInstrAt2 6 yD = 0 := by
    simp +decide only [runStepsAt,stepAt,ramNextPc,loadAddrsAt,storeAddrsAt,newtonEntriesAt,
      Function.update_apply,↓reduceIte,Nat.reduceAdd,List.nil_append,true_and,
      ramInstrAt2_372,ramInstrAt2_710,ramInstrAt2_711,ramInstrAt2_712,ramInstrAt2_713,
      ramInstrAt2_714,y,hpcD372,hstD,hyDDiff,hyDI,hyDR,hyDM,hyDE,hyDW,hyDN,hyDOne,out]
  obtain ⟨py,sy,dy,iy,ry,my,ey,wy,ny,oy,sh,inv,zero,output,lr,tr,cr⟩ := ret
  have nw := DPath.ofNewton hfinN hloadsN hstoresN (by omega) entry hrunx7 hpcN71
  have dispatch : DPath yN yD stepsD [] 0 :=
    ⟨hfinD,hloadsD,hstoresD,newtonEntriesAt_eq_zero_of_pc_ne _ _ _ hpcD71⟩
  have retPath : DPath yD y 6 [] 0 := ⟨rfl,lr,tr,cr⟩
  have path := ((pre.join nw).join dispatch).join retPath
  refine ⟨_,y,?_,path.run,py,sy,dy,iy,ry,my,ey,wy,ny,oy,sh.trans ((hdataD _).trans hdSh1N2),
    inv.trans ((hdataD _).trans hdOneN2),zero,?_,path.loads,path.stores,path.input,output,
    runStepsAt_ctrlBounded hbD,path.running sy,path.count⟩
  · omega
  · intro c hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10 hc11
    have hdisj : c = rN ∨ c = rOne ∨ c = rW ∨ c = rE ∨ c = rM := by
      fin_cases c <;> first
        | decide
        | exact absurd rfl hc1
        | exact absurd rfl hc2
        | exact absurd rfl hc3
        | exact absurd rfl hc4
        | exact absurd rfl hc5
        | exact absurd rfl hc6
        | exact absurd rfl hc7
        | exact absurd rfl hc8
        | exact absurd rfl hc9
        | exact absurd rfl hc10
        | exact absurd rfl hc11
    rcases hdisj with rfl | rfl | rfl | rfl | rfl
    · exact ny.trans hN.symm
    · exact oy.trans hOne.symm
    · exact wy.trans hW.symm
    · exact ey.trans hE.symm
    · exact my.trans hM.symm


theorem ramDiagParam534_correct {n w e : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (he : e < w) (Q : FormalQuadraticForm n w) {pivot : Fin n}
    {a : ZMod (2 ^ (w - e))}
    (s : RamState n w)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 534)
    (hd : s.ctrl rRowEnd =
      diagonalContent (squareTarget (activeFormAt Q e he.le) pivot))
    (hi : s.ctrl rI = pivot.val) (hcursor : s.ctrl rCursor = pivot.val)
    (hE : s.ctrl rE = e) (hM : s.ctrl rM = w - e) (hW : s.ctrl rW = w)
    (hN : s.ctrl rN = n) (hOne : s.ctrl rOne = 1)
    (hinv1 : s.data dOne = enc w (newtonInverse (w - e) a))
    (hZero : s.data dZero = BitVec.ofNat w 0)
    (hinput : s.input = packedInput Q) (houtput : s.output = [])
    (hbd : CtrlBounded s) :
    ∃ (steps : ℕ) (y : RamState n w),
      steps ≤ 400 + 200 * n + 200 * Nat.clog 2 w ∧
      runStepsAt ramInstrAt2 steps s = y ∧
      ((y.pc = 496 ∧
        diagonalContent (squareTarget (activeFormAt Q e he.le) pivot) = w - e ∧
        y.ctrl rDiff = 1 ∧ y.ctrl rRowEnd = w - e ∧
        y.ctrl rI = pivot.val ∧
        y.data dAcc = enc w (newtonInverse (w - e) a) ∧
        y.data dOne = enc w (newtonInverse (w - e) a) ∧
        y.ctrl rM = w - e ∧ y.ctrl rE = e ∧ y.ctrl rW = w ∧
        y.ctrl rN = n ∧ y.ctrl rOne = 1 ∧ y.data dZero = BitVec.ofNat w 0) ∨
      (y.pc = 498 ∧
        diagonalContent (squareTarget (activeFormAt Q e he.le) pivot) ≠ w - e ∧
        diagonalContent (squareTarget (activeFormAt Q e he.le) pivot) % 2 = 1 ∧
        y.ctrl rRowEnd =
          diagonalContent (squareTarget (activeFormAt Q e he.le) pivot) ∧
        y.ctrl rI = pivot.val ∧
        y.data dOne = enc w (newtonInverse (w - e) a) ∧
        y.ctrl rM = w - e ∧ y.ctrl rE = e ∧ y.ctrl rW = w ∧
        y.ctrl rN = n ∧ y.ctrl rOne = 1 ∧ y.data dZero = BitVec.ofNat w 0) ∨
      (∃ (jj : Fin n) (hsle : diagonalContent
            (squareTarget (activeFormAt Q e he.le) pivot) / 2 +
          diagonalContent (squareTarget (activeFormAt Q e he.le) pivot) / 2 ≤
          w - e),
        diagonalContent (squareTarget (activeFormAt Q e he.le) pivot) ≠
          w - e ∧
        diagonalContent (squareTarget (activeFormAt Q e he.le) pivot) % 2 ≠ 1 ∧
        dyadicVal (squareTarget (activeFormAt Q e he.le) pivot s(jj, jj)) =
          diagonalContent (squareTarget (activeFormAt Q e he.le) pivot) ∧
        (∀ i : Fin n, i.val < jj.val →
          dyadicVal (squareTarget (activeFormAt Q e he.le) pivot s(i, i)) ≠
            diagonalContent (squareTarget (activeFormAt Q e he.le) pivot)) ∧
        y.pc = 496 ∧ y.ctrl rDiff = 2 ∧ y.ctrl rI = pivot.val ∧
        y.ctrl rRowEnd = jj.val ∧
        y.ctrl rLo =
          diagonalContent (squareTarget (activeFormAt Q e he.le) pivot) / 2 ∧
        y.data dAcc = enc w (newtonInverse (w - e) a) ∧
        y.data dOne = enc w (newtonOddSquareInverse
          ((w - e) - (diagonalContent
              (squareTarget (activeFormAt Q e he.le) pivot) / 2 +
            diagonalContent (squareTarget (activeFormAt Q e he.le) pivot) / 2))
          (exactDivPowTwo hsle
            (squareTarget (activeFormAt Q e he.le) pivot s(jj, jj)))) ∧
        y.ctrl rM = w - e ∧ y.ctrl rE = e ∧ y.ctrl rW = w ∧
        y.ctrl rN = n ∧ y.ctrl rOne = 1 ∧ y.data dZero = BitVec.ofNat w 0)) ∧
      y.st = RamStatus.running ∧
      (∃ L, loadAddrsAt ramInstrAt2 steps s = L ∧ L.length ≤ 4 * n ∧
        ∀ x ∈ L, ∃ i' j' : Fin n, x = triAddr n i'.val j'.val) ∧
      storeAddrsAt ramInstrAt2 steps s = [] ∧
      y.input = s.input ∧ y.output = [] ∧ CtrlBounded y ∧
      (∀ qq, qq < steps →
        (runStepsAt ramInstrAt2 qq s).st = RamStatus.running)
      ∧ ((y.pc = 496 ∧ y.ctrl rDiff = 1 ∧ newtonEntriesAt ramInstrAt2 steps s = 0) ∨
        (y.pc = 498 ∧ newtonEntriesAt ramInstrAt2 steps s = 0) ∨
        (y.pc = 496 ∧ y.ctrl rDiff = 2 ∧ newtonEntriesAt ramInstrAt2 steps s =
          (if (w - e) - (diagonalContent (squareTarget (activeFormAt Q e he.le) pivot) / 2 +
              diagonalContent (squareTarget (activeFormAt Q e he.le) pivot) / 2) < 3
            then 0 else 1))) := by
  have hmle : w - e ≤ w := Nat.sub_le w e
  have hm1 : 1 ≤ w - e := by omega
  have hdle : diagonalContent (squareTarget (activeFormAt Q e he.le) pivot) ≤
      w - e := diagonalContent_le_width _
  by_cases hdm : diagonalContent (squareTarget (activeFormAt Q e he.le) pivot) =
      w - e
  · obtain ⟨y0, hfin0, hpc0, hst0, hDiff0, hAcc0, hOneD0, hR0, hI0, hCursor0,
      hE0, hM0, hW0, hN0, hOne0, hZero0, hdata0, hctrl0, hloads0, hstores0,
      hinput0, houtput0, hb0, hmin0, hent0⟩ :=
      ramDiagDispatchZero_correct s hrun hpc hd hdm hi hcursor hE hM hW hN hOne
        hinv1 hZero houtput hbd
    refine ⟨5, y0, by omega, hfin0, Or.inl ⟨hpc0, hdm, hDiff0, hR0.trans hdm, hI0,
      hAcc0, hOneD0, hM0, hE0, hW0, hN0, hOne0, hZero0⟩, hst0, ⟨[], hloads0,
      by simp, fun x hx => by simp at hx⟩, hstores0, hinput0,
      houtput0, hb0, hmin0, Or.inl ⟨hpc0, hDiff0, hent0⟩⟩
  · by_cases hodd : diagonalContent
        (squareTarget (activeFormAt Q e he.le) pivot) % 2 = 1
    · obtain ⟨y0, hfin0, hpc0, hst0, hR0, hI0, hCursor0, hE0, hM0, hW0, hN0,
        hOne0, hOneD0, hZero0, hdata0, hctrl0, hloads0, hstores0, hinput0,
        houtput0, hb0, hmin0, hent0⟩ :=
        ramDiagDispatchOdd_correct s hrun hpc hd hdm hodd hdle hmle hi hcursor
          hE hM hW hN hOne hinv1 hZero houtput hbd
      refine ⟨8, y0, by omega, hfin0, Or.inr (Or.inl ⟨hpc0, hdm, hodd, hR0, hI0, hOneD0,
        hM0, hE0, hW0, hN0, hOne0, hZero0⟩), hst0, ⟨[], hloads0,
        by simp, fun x hx => by simp at hx⟩, hstores0, hinput0,
        houtput0, hb0, hmin0, Or.inr (Or.inl ⟨hpc0, hent0⟩)⟩
    · have heven : diagonalContent
          (squareTarget (activeFormAt Q e he.le) pivot) % 2 = 0 := by
        have h2 := Nat.mod_two_eq_zero_or_one
          (diagonalContent (squareTarget (activeFormAt Q e he.le) pivot))
        rcases h2 with h | h
        · exact h
        · exact absurd h hodd
      have hdlt : diagonalContent
          (squareTarget (activeFormAt Q e he.le) pivot) < w - e :=
        lt_of_le_of_ne hdle hdm
      have hdltw : diagonalContent
          (squareTarget (activeFormAt Q e he.le) pivot) < w :=
        lt_of_lt_of_le hdlt hmle
      obtain ⟨yE, hfinE, hpcE, hstE, hIE, hRE, hTmpE, hSh1E, hTmpDE, hZeroE,
        hInvE, hCursorE, hEE, hME, hWE, hNE, hOneE, hdataE, hctrlE, hloadsE,
        hstoresE, hinputE, houtputE, hbE, hminE, hentE⟩ :=
        ramDiagDispatchEven_correct s hrun hpc hd hdm heven hdle hmle hdltw hi
          hcursor hE hM hW hN hOne hinv1 hZero houtput hbd
      obtain ⟨jj0, hjj0⟩ := exists_dyadicVal_eq_diagonalContent hn hm1
        (squareTarget (activeFormAt Q e he.le) pivot)
      have hyEinput : yE.input = packedInput Q := hinputE.trans hinput
      obtain ⟨steps2, jj, y2, hsteps2, hfin2, hpc2, hst2, hval2, hmin2, hI2,
        hR2, hCursor2, hE2, hM2, hW2, hN2, hOne2, hAddr2, hCell2, hInv2, hZero2,
        hloads2, hdata2, hctrl2, hstores2, hinput2, houtput2, hb2, hmin2', hent2⟩ :=
        ramMinScan_correct hn hw he Q hdlt n 0 (by omega) yE hpcE hstE hIE hNE
          hOneE hEE hME hWE hCursorE hZeroE hSh1E hInvE hyEinput houtputE hbE
          (fun i hi => absurd hi (Nat.not_lt_zero _))
          ⟨jj0, Nat.zero_le _, hjj0⟩
      have hsle' : diagonalContent (squareTarget (activeFormAt Q e he.le) pivot) / 2 +
          diagonalContent (squareTarget (activeFormAt Q e he.le) pivot) / 2 ≤
          w - e := by omega
      have hsd' : diagonalContent (squareTarget (activeFormAt Q e he.le) pivot) =
          diagonalContent (squareTarget (activeFormAt Q e he.le) pivot) / 2 +
            diagonalContent (squareTarget (activeFormAt Q e he.le) pivot) / 2 := by
        omega
      obtain ⟨steps3, y3, hsteps3, hfin3, hpc3, hst3, hDiff3, hI3, hR3, hLo3,
        hM3, hE3, hW3, hN3, hOne3, hAcc3, hOneD3, hZero3, hctrl3, hloads3,
        hstores3, hinput3, houtput3, hb3, hmin3, hent3⟩ :=
        ramFound2b_correct he Q hdlt hsd' hsle' y2 hst2 hpc2 hR2 hM2 hE2 hW2 hN2
          hOne2 hI2 hCursor2 hAddr2 hCell2 hInv2 hZero2 houtput2 hb2
      have hfinTot : runStepsAt ramInstrAt2 (13 + steps2 + steps3) s = y3 := by
        rw [runStepsAt_add, runStepsAt_add, hfinE, hfin2]
        exact hfin3
      have hL2len : ((List.range' 0 (jj.val + 1 - 0)).flatMap
          (fun t => [triAddr n t t, triAddr n pivot.val t,
            triAddr n pivot.val t, triAddr n pivot.val pivot.val])).length ≤
          4 * n := by
        have hlen : ((List.range' 0 (jj.val + 1 - 0)).flatMap
            (fun t => [triAddr n t t, triAddr n pivot.val t,
              triAddr n pivot.val t, triAddr n pivot.val pivot.val])).length =
            4 * (jj.val + 1) := by
          simp [List.length_flatMap, List.length_range', Nat.mul_comm]
        rw [hlen]
        have := jj.isLt
        omega
      have hL2mem : ∀ x ∈ (List.range' 0 (jj.val + 1 - 0)).flatMap
          (fun t => [triAddr n t t, triAddr n pivot.val t,
            triAddr n pivot.val t, triAddr n pivot.val pivot.val]),
          ∃ i' j' : Fin n, x = triAddr n i'.val j'.val := by
        intro x hx
        rw [List.mem_flatMap] at hx
        obtain ⟨t, htmem, hxt⟩ := hx
        rw [List.mem_range'] at htmem
        obtain ⟨u, hu, htu⟩ := htmem
        have htu' : t = u := by omega
        have htlt : u < n := by
          have h1 := jj.isLt
          omega
        rw [htu'] at hxt
        simp only [List.mem_cons] at hxt
        rcases hxt with h | h | h | h | h
        · rw [h]
          exact ⟨⟨u, htlt⟩, ⟨u, htlt⟩, rfl⟩
        · rw [h]
          exact ⟨pivot, ⟨u, htlt⟩, rfl⟩
        · rw [h]
          exact ⟨pivot, ⟨u, htlt⟩, rfl⟩
        · rw [h]
          exact ⟨pivot, pivot, rfl⟩
        · simp at h
      have hloadsTot : ∃ L, loadAddrsAt ramInstrAt2 (13 + steps2 + steps3) s = L ∧
          L.length ≤ 4 * n ∧
          ∀ x ∈ L, ∃ i' j' : Fin n, x = triAddr n i'.val j'.val := by
        refine ⟨(List.range' 0 (jj.val + 1 - 0)).flatMap
          (fun t => [triAddr n t t, triAddr n pivot.val t,
            triAddr n pivot.val t, triAddr n pivot.val pivot.val]), ?_, hL2len,
          hL2mem⟩
        rw [loadAddrsAt_add, loadAddrsAt_add,
          runStepsAt_add ramInstrAt2 13 steps2 s, hfinE, hfin2, hloadsE, hloads2,
          hloads3]
        simp only [List.nil_append, List.append_nil]
      have hstoresTot : storeAddrsAt ramInstrAt2 (13 + steps2 + steps3) s = [] := by
        rw [storeAddrsAt_add, storeAddrsAt_add,
          runStepsAt_add ramInstrAt2 13 steps2 s, hfinE, hfin2, hstoresE, hstores2,
          hstores3]
        rfl
      refine ⟨13 + steps2 + steps3, y3, by omega, hfinTot,
        Or.inr (Or.inr ⟨jj, hsle', hdm, hodd, hval2, hmin2, hpc3, hDiff3, hI3, hR3, hLo3,
          hAcc3, hOneD3, hM3, hE3, hW3, hN3, hOne3, hZero3⟩), hst3, hloadsTot,
        hstoresTot, ?_, houtput3, hb3, ?_, ?_⟩
      · exact hinput3.trans (hinput2.trans (hinputE))
      · intro qq hqq
        by_cases hqE : qq < 13
        · exact hminE qq hqE
        · by_cases hq2 : qq < 13 + steps2
          · rw [show qq = 13 + (qq - 13) by omega, runStepsAt_add, hfinE]
            exact hmin2' (qq - 13) (by omega)
          · rw [show qq = (13 + steps2) + (qq - (13 + steps2)) by omega,
              runStepsAt_add, runStepsAt_add, hfinE, hfin2]
            exact hmin3 (qq - (13 + steps2)) (by omega)
      · exact Or.inr (Or.inr ⟨hpc3, hDiff3, by rw [newtonEntriesAt_add, newtonEntriesAt_add, hfinE, (show runStepsAt ramInstrAt2 (13 + steps2) s = y2 from by rw [runStepsAt_add, hfinE]; exact hfin2), hentE, hent2, hent3]; omega⟩)

theorem ramDiagParam_correct {n w e : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (he : e < w) (Q : FormalQuadraticForm n w) {pivot : Fin n}
    {a : ZMod (2 ^ (w - e))}
    (s : RamState n w)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 419)
    (hi : s.ctrl rI = pivot.val) (hN : s.ctrl rN = n) (hOne : s.ctrl rOne = 1)
    (hE : s.ctrl rE = e) (hM : s.ctrl rM = w - e) (hW : s.ctrl rW = w)
    (hZero : s.data dZero = BitVec.ofNat w 0)
    (hinput : s.input = packedInput Q) (houtput : s.output = [])
    (hbd : CtrlBounded s)
    (hcell : s.data dCell = enc w a) :
    ∃ (steps : ℕ) (y : RamState n w),
      steps ≤ 1000 + 400 * n + 300 * Nat.clog 2 w ∧
      runStepsAt ramInstrAt2 steps s = y ∧
      ((y.pc = 496 ∧
        diagonalContent (squareTarget (activeFormAt Q e he.le) pivot) = w - e ∧
        y.ctrl rDiff = 1 ∧ y.ctrl rRowEnd = w - e ∧
        y.ctrl rI = pivot.val ∧
        y.data dAcc = enc w (newtonInverse (w - e) a) ∧
        y.data dOne = enc w (newtonInverse (w - e) a) ∧
        y.ctrl rM = w - e ∧ y.ctrl rE = e ∧ y.ctrl rW = w ∧
        y.ctrl rN = n ∧ y.ctrl rOne = 1 ∧ y.data dZero = BitVec.ofNat w 0) ∨
      (y.pc = 498 ∧
        diagonalContent (squareTarget (activeFormAt Q e he.le) pivot) ≠ w - e ∧
        diagonalContent (squareTarget (activeFormAt Q e he.le) pivot) % 2 = 1 ∧
        y.ctrl rRowEnd =
          diagonalContent (squareTarget (activeFormAt Q e he.le) pivot) ∧
        y.ctrl rI = pivot.val ∧
        y.data dOne = enc w (newtonInverse (w - e) a) ∧
        y.ctrl rM = w - e ∧ y.ctrl rE = e ∧ y.ctrl rW = w ∧
        y.ctrl rN = n ∧ y.ctrl rOne = 1 ∧ y.data dZero = BitVec.ofNat w 0) ∨
      (∃ (jj : Fin n) (hsle : diagonalContent
            (squareTarget (activeFormAt Q e he.le) pivot) / 2 +
          diagonalContent (squareTarget (activeFormAt Q e he.le) pivot) / 2 ≤
          w - e),
        diagonalContent (squareTarget (activeFormAt Q e he.le) pivot) ≠
          w - e ∧
        diagonalContent (squareTarget (activeFormAt Q e he.le) pivot) % 2 ≠ 1 ∧
        dyadicVal (squareTarget (activeFormAt Q e he.le) pivot s(jj, jj)) =
          diagonalContent (squareTarget (activeFormAt Q e he.le) pivot) ∧
        (∀ i : Fin n, i.val < jj.val →
          dyadicVal (squareTarget (activeFormAt Q e he.le) pivot s(i, i)) ≠
            diagonalContent (squareTarget (activeFormAt Q e he.le) pivot)) ∧
        y.pc = 496 ∧ y.ctrl rDiff = 2 ∧ y.ctrl rI = pivot.val ∧
        y.ctrl rRowEnd = jj.val ∧
        y.ctrl rLo =
          diagonalContent (squareTarget (activeFormAt Q e he.le) pivot) / 2 ∧
        y.data dAcc = enc w (newtonInverse (w - e) a) ∧
        y.data dOne = enc w (newtonOddSquareInverse
          ((w - e) - (diagonalContent
              (squareTarget (activeFormAt Q e he.le) pivot) / 2 +
            diagonalContent (squareTarget (activeFormAt Q e he.le) pivot) / 2))
          (exactDivPowTwo hsle
            (squareTarget (activeFormAt Q e he.le) pivot s(jj, jj)))) ∧
        y.ctrl rM = w - e ∧ y.ctrl rE = e ∧ y.ctrl rW = w ∧
        y.ctrl rN = n ∧ y.ctrl rOne = 1 ∧ y.data dZero = BitVec.ofNat w 0)) ∧
      y.st = RamStatus.running ∧
      (∃ L, loadAddrsAt ramInstrAt2 steps s = L ∧ L.length ≤ 8 * n ∧
        ∀ x ∈ L, ∃ i' j' : Fin n, x = triAddr n i'.val j'.val) ∧
      storeAddrsAt ramInstrAt2 steps s = [] ∧
      y.input = s.input ∧ y.output = [] ∧ CtrlBounded y ∧
      (∀ qq, qq < steps →
        (runStepsAt ramInstrAt2 qq s).st = RamStatus.running)
      ∧ ((y.ctrl rDiff = 1 ∧ newtonEntriesAt ramInstrAt2 steps s = 1) ∨
        (y.pc = 498 ∧ newtonEntriesAt ramInstrAt2 steps s = 1) ∨
        (y.ctrl rDiff = 2 ∧ newtonEntriesAt ramInstrAt2 steps s =
          (if (w - e) - (diagonalContent (squareTarget (activeFormAt Q e he.le) pivot) / 2 +
              diagonalContent (squareTarget (activeFormAt Q e he.le) pivot) / 2) < 3
            then 1 else 2))) := by
  obtain ⟨steps1, y1, hsteps1, hfin1, hpc1, hst1, hdOne1, hdZero1, hi1, hm1,
    hn1, he1, hone1, hw1, hloads1, hstores1, hinput1, houtput1, hb1, hmin1, hent1⟩ :=
    ramDiagNewton1_correct hn hw he Q s hrun hpc hi hN hOne hE hM hW
      hZero hinput hbd houtput hcell
  obtain ⟨y2, hfin2, hpc2, hst2, hi2, hcursor2, hdSh12, hdOne2, hdZero2, hn2,
    hone2, he2, hm2, hw2, hloads2, hstores2, hinput2, houtput2, hb2, hmin2, hent2⟩ :=
    ramDiagContentSetup_correct hn hw he Q y1 hst1 hpc1 hi1 hn1 hone1 he1 hm1
      hw1 hdZero1 hdOne1 hb1 houtput1
  obtain ⟨steps3, y3, hsteps3, hfin3, hpc3, hst3, hi3, hcursor3, hdSh13,
    hdOne3, hdZero3, hn3, he3, hm3, hw3, hone3, hloads3, hdata3, hctrl3,
    hstores3, hinput3, houtput3, hb3, hmin3, hpc3pc⟩ :=
    ramDiagContentLoop_correct hn hw he Q n 0 (by omega) y2 hpc2 hst2 hi2 hn2
      hone2 he2 hm2 hw2 hcursor2 hdZero2 hdOne2 hdSh12
      ((hinput2.trans hinput1).trans hinput) houtput2 hb2
  obtain ⟨steps4, y4, hsteps4, hfin4, hpc4, hst4, hR4, hI4, hE4, hM4, hW4,
    hCursor4, hN4, hOne4, hdOne4, hdZero4, hdata4, hctrl4, hloads4,
    hstores4, hinput4, houtput4, hb4, hmin4, hpc4pc⟩ :=
    ramDiagContentEval_correct hn hw he Q y3 hst3 hpc3 hdSh13 hm3 hw3
      hcursor3 hdOne3 hdZero3 hn3 hone3
      (((hinput3.trans hinput2).trans hinput1).trans hinput) houtput3 hb3
  obtain ⟨steps5, y5, hsteps5, hfin5, hdisj5, hst5, hloads5, hstores5, hinput5,
    houtput5, hb5, hmin5, hent5⟩ :=
    ramDiagParam534_correct hn hw he Q y4 hst4 hpc4 hR4 hI4 hCursor4 hE4 hM4
      hW4 hN4 hOne4 hdOne4 hdZero4
      ((((hinput4.trans hinput3).trans hinput2).trans hinput1).trans hinput)
      houtput4 hb4
  obtain ⟨L5, hL5eq, hL5len, hL5mem⟩ := hloads5
  have hfinTot : runStepsAt ramInstrAt2 (steps1 + 4 + steps3 + steps4 + steps5) s = y5 := by
    rw [runStepsAt_add, runStepsAt_add, runStepsAt_add, runStepsAt_add, hfin1,
      hfin2, hfin3, hfin4]
    exact hfin5
  have hstoresTot : storeAddrsAt ramInstrAt2
      (steps1 + 4 + steps3 + steps4 + steps5) s = [] := by
    rw [storeAddrsAt_add, storeAddrsAt_add, storeAddrsAt_add, storeAddrsAt_add,
      runStepsAt_add ramInstrAt2 (steps1 + 4 + steps3) steps4 s,
      runStepsAt_add ramInstrAt2 (steps1 + 4) steps3 s,
      runStepsAt_add ramInstrAt2 steps1 4 s,
      hfin1, hfin2, hfin3, hfin4, hstores1, hstores2, hstores3, hstores4, hstores5]
    rfl
  have hlen1 : ((List.range' 0 n).flatMap
      (fun t => [triAddr n t t, triAddr n pivot.val t,
        triAddr n pivot.val t, triAddr n pivot.val pivot.val])).length ≤ 4 * n := by
    have h : ((List.range' 0 n).flatMap
        (fun t => [triAddr n t t, triAddr n pivot.val t,
          triAddr n pivot.val t, triAddr n pivot.val pivot.val])).length =
        4 * n := by
      simp [List.length_flatMap, List.length_range', Nat.mul_comm n 4]
    omega
  have hloadsTot : ∃ L, loadAddrsAt ramInstrAt2
      (steps1 + 4 + steps3 + steps4 + steps5) s = L ∧ L.length ≤ 8 * n ∧
      ∀ x ∈ L, ∃ i' j' : Fin n, x = triAddr n i'.val j'.val := by
    refine ⟨(List.range' 0 n).flatMap
      (fun t => [triAddr n t t, triAddr n pivot.val t,
        triAddr n pivot.val t, triAddr n pivot.val pivot.val]) ++ L5, ?_, ?_, ?_⟩
    · rw [loadAddrsAt_add, loadAddrsAt_add, loadAddrsAt_add, loadAddrsAt_add,
        runStepsAt_add ramInstrAt2 (steps1 + 4 + steps3) steps4 s,
        runStepsAt_add ramInstrAt2 (steps1 + 4) steps3 s,
        runStepsAt_add ramInstrAt2 steps1 4 s,
        hfin1, hfin2, hfin3, hfin4, hloads1, hloads2, hloads3, hloads4, hL5eq]
      simp only [List.nil_append, List.append_nil]
    · rw [List.length_append]
      omega
    · intro x hx
      rw [List.mem_append] at hx
      rcases hx with hx | hx
      · rw [List.mem_flatMap] at hx
        obtain ⟨t, htmem, hxt⟩ := hx
        rw [List.mem_range'] at htmem
        obtain ⟨u, hu, htu⟩ := htmem
        have htu' : t = u := by omega
        rw [htu'] at hxt
        simp only [List.mem_cons] at hxt
        rcases hxt with h | h | h | h | h
        · rw [h]
          exact ⟨⟨u, hu⟩, ⟨u, hu⟩, rfl⟩
        · rw [h]
          exact ⟨pivot, ⟨u, hu⟩, rfl⟩
        · rw [h]
          exact ⟨pivot, ⟨u, hu⟩, rfl⟩
        · rw [h]
          exact ⟨pivot, pivot, rfl⟩
        · simp at h
      · exact hL5mem x hx
  have hclogm : Nat.clog 2 (w - e) ≤ Nat.clog 2 w :=
    Nat.clog_mono_right 2 (Nat.sub_le w e)
  have hcum2 : runStepsAt ramInstrAt2 (steps1 + 4) s = y2 := by
    rw [runStepsAt_add, hfin1]
    exact hfin2
  have hcum3 : runStepsAt ramInstrAt2 (steps1 + 4 + steps3) s = y3 := by
    rw [runStepsAt_add, hcum2]
    exact hfin3
  have hcum4 : runStepsAt ramInstrAt2 (steps1 + 4 + steps3 + steps4) s = y4 := by
    rw [runStepsAt_add, hcum3]
    exact hfin4
  have hentPre : newtonEntriesAt ramInstrAt2 (steps1 + 4 + steps3 + steps4) s = 1 := by
    rw [newtonEntriesAt_add, newtonEntriesAt_add, newtonEntriesAt_add, hcum3,
      newtonEntriesAt_eq_zero_of_pc_ne ramInstrAt2 steps4 y3 hpc4pc, hcum2,
      newtonEntriesAt_eq_zero_of_pc_ne ramInstrAt2 steps3 y2 hpc3pc, hfin1, hent2,
      hent1]
  refine ⟨steps1 + 4 + steps3 + steps4 + steps5, y5, by omega, hfinTot, hdisj5,
    hst5, hloadsTot, hstoresTot, ?_, houtput5, hb5, ?_, ?_⟩
  · exact hinput5.trans (hinput4.trans (hinput3.trans (hinput2.trans
      hinput1)) )
  · intro qq hqq
    by_cases hq1 : qq < steps1
    · exact hmin1 qq hq1
    · by_cases hq2 : qq < steps1 + 4
      · rw [show qq = steps1 + (qq - steps1) by omega, runStepsAt_add, hfin1]
        exact hmin2 (qq - steps1) (by omega)
      · by_cases hq3 : qq < steps1 + 4 + steps3
        · rw [show qq = (steps1 + 4) + (qq - (steps1 + 4)) by omega,
            runStepsAt_add, runStepsAt_add, hfin1, hfin2]
          exact hmin3 (qq - (steps1 + 4)) (by omega)
        · by_cases hq4 : qq < steps1 + 4 + steps3 + steps4
          · rw [show qq = (steps1 + 4 + steps3) + (qq - (steps1 + 4 + steps3)) by omega,
              runStepsAt_add, runStepsAt_add, runStepsAt_add, hfin1, hfin2, hfin3]
            exact hmin4 (qq - (steps1 + 4 + steps3)) (by omega)
          · rw [show qq = (steps1 + 4 + steps3 + steps4) +
                (qq - (steps1 + 4 + steps3 + steps4)) by omega,
              runStepsAt_add, runStepsAt_add, runStepsAt_add, runStepsAt_add,
              hfin1, hfin2, hfin3, hfin4]
            exact hmin5 (qq - (steps1 + 4 + steps3 + steps4)) (by omega)
  · rcases hent5 with ⟨-, h1, h2⟩ | ⟨h1, h2⟩ | ⟨-, h1, h2⟩
    · exact Or.inl ⟨h1, by rw [newtonEntriesAt_add, hcum4, hentPre, h2]⟩
    · exact Or.inr (Or.inl ⟨h1, by rw [newtonEntriesAt_add, hcum4, hentPre, h2]⟩)
    · exact Or.inr (Or.inr ⟨h1, by
        rw [newtonEntriesAt_add, hcum4, hentPre, h2]
        by_cases hk : (w - e) - (diagonalContent (squareTarget (activeFormAt Q e he.le) pivot) / 2 +
            diagonalContent (squareTarget (activeFormAt Q e he.le) pivot) / 2) < 3 <;> simp [hk]⟩)


theorem ramInstrAt2_375 : ramInstrAt2 375 = .constC rI 0 := by decide
theorem ramInstrAt2_376 : ramInstrAt2 376 = .constC rRowEnd 0 := by decide

theorem ramD_correct {n w e : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w) (he : e < w)
    (Q : FormalQuadraticForm n w)
    (s : RamState n w)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 375)
    (hN : s.ctrl rN = n) (hOne : s.ctrl rOne = 1) (hE : s.ctrl rE = e)
    (hM : s.ctrl rM = w - e) (hW : s.ctrl rW = w)
    (hZero : s.data dZero = BitVec.ofNat w 0)
    (hinput : s.input = packedInput Q) (houtput : s.output = [])
    (hbd : CtrlBounded s) :
    ∃ (steps : ℕ) (y : RamState n w),
      steps ≤ 2000 + 1000 * n + 500 * triangular n + 500 * Nat.clog 2 w ∧
      runStepsAt ramInstrAt2 steps s = y ∧
      ((∃ (i' j' : Fin n) (t u : ZMod (2 ^ (w - e))),
        computeParamsAt Q e he.le = some (.oddCross i' j' t u) ∧
        y.pc = 496 ∧ y.ctrl rDiff = 0 ∧ y.ctrl rI = i'.val ∧
        y.ctrl rRowEnd = j'.val ∧
        y.data dSh1 = enc w t ∧ y.data dOne = enc w u ∧
        y.ctrl rM = w - e ∧ y.ctrl rE = e ∧ y.ctrl rW = w ∧
        y.ctrl rN = n ∧ y.ctrl rOne = 1 ∧ y.data dZero = BitVec.ofNat w 0) ∨
      (∃ (i' : Fin n) (aInv : ZMod (2 ^ (w - e))),
        computeParamsAt Q e he.le = some (.diagonalZero i' aInv) ∧
        y.pc = 496 ∧ y.ctrl rDiff = 1 ∧ y.ctrl rI = i'.val ∧
        y.ctrl rRowEnd = w - e ∧
        y.data dAcc = enc w aInv ∧ y.data dOne = enc w aInv ∧
        y.ctrl rM = w - e ∧ y.ctrl rE = e ∧ y.ctrl rW = w ∧
        y.ctrl rN = n ∧ y.ctrl rOne = 1 ∧ y.data dZero = BitVec.ofNat w 0) ∨
      (∃ (i' j' : Fin n) (aInv : ZMod (2 ^ (w - e))) (s0 : ℕ)
          (hsle : s0 + s0 ≤ w - e) (rootInv : ZMod (2 ^ ((w - e) - (s0 + s0)))),
        computeParamsAt Q e he.le =
          some (.diagonalSquare i' j' aInv s0 hsle rootInv) ∧
        y.pc = 496 ∧ y.ctrl rDiff = 2 ∧ y.ctrl rI = i'.val ∧
        y.ctrl rRowEnd = j'.val ∧ y.ctrl rLo = s0 ∧
        y.data dAcc = enc w aInv ∧ y.data dOne = enc w rootInv ∧
        y.ctrl rM = w - e ∧ y.ctrl rE = e ∧ y.ctrl rW = w ∧
        y.ctrl rN = n ∧ y.ctrl rOne = 1 ∧ y.data dZero = BitVec.ofNat w 0) ∨
      (computeParamsAt Q e he.le = none ∧ y.pc = 498 ∧
        y.ctrl rM = w - e ∧ y.ctrl rE = e ∧ y.ctrl rW = w ∧
        y.ctrl rN = n ∧ y.ctrl rOne = 1 ∧ y.data dZero = BitVec.ofNat w 0)) ∧
      y.st = RamStatus.running ∧
      (∃ L, loadAddrsAt ramInstrAt2 steps s = L ∧
        L.length ≤ triangular n + 100 * n ∧
        ∀ x ∈ L, ∃ i' j' : Fin n, x = triAddr n i'.val j'.val) ∧
      storeAddrsAt ramInstrAt2 steps s = [] ∧
      y.input = s.input ∧ y.output = [] ∧ CtrlBounded y ∧
      (∀ qq, qq < steps →
        (runStepsAt ramInstrAt2 qq s).st = RamStatus.running)
      ∧ ((y.ctrl rDiff = 0 ∧ y.pc = 496 ∧ newtonEntriesAt ramInstrAt2 steps s = 1) ∨
        (y.ctrl rDiff = 1 ∧ y.pc = 496 ∧ newtonEntriesAt ramInstrAt2 steps s = 1) ∨
        (y.ctrl rDiff = 2 ∧ y.pc = 496 ∧ newtonEntriesAt ramInstrAt2 steps s =
          (if (w - e) - (y.ctrl rLo + y.ctrl rLo) < 3 then 1 else 2)) ∨
        (y.pc = 498 ∧ newtonEntriesAt ramInstrAt2 steps s ≤ 1)) ∧
      newtonEntriesAt ramInstrAt2 steps s ≤ 2 := by
  have hmle : w - e ≤ w := Nat.sub_le w e
  have hm1 : 1 ≤ w - e := by omega
  have hclogm : Nat.clog 2 (w - e) ≤ Nat.clog 2 w :=
    Nat.clog_mono_right 2 hmle
  set t1 : RamState n w := { s with pc := 376, ctrl := Function.update s.ctrl rI 0 } with ht1
  have hrunt1 : t1.st = RamStatus.running := hrun
  have et1 : stepAt ramInstrAt2 s = t1 := by
    rw [ht1, stepAt_constC hrun (by rw [hpc]; exact ramInstrAt2_375)
      (ctrlBound_pos n w), hpc]
  set t2 : RamState n w := { t1 with pc := 377, ctrl := Function.update t1.ctrl rRowEnd 0 } with ht2
  have hrunt2 : t2.st = RamStatus.running := hrun
  have et2 : stepAt ramInstrAt2 t1 = t2 := by
    rw [ht2, stepAt_constC hrunt1 (by rw [ht1]; exact ramInstrAt2_376)
      (ctrlBound_pos n w)]
  have ht2I : t2.ctrl rI = 0 := by
    have e1 : t2.ctrl rI = t1.ctrl rI := by
      simp only [ht2, Function.update_of_ne (show rI ≠ rRowEnd by decide)]
    rw [e1, ht1]
    simp only [Function.update_self]
  have ht2ctrl : ∀ c : Fin 16, c ≠ rI → c ≠ rRowEnd → t2.ctrl c = s.ctrl c := by
    intro c hc1 hc2
    simp only [ht2, ht1, Function.update_of_ne hc1, Function.update_of_ne hc2]
  have ht2N : t2.ctrl rN = n := (ht2ctrl rN (by decide) (by decide)).trans hN
  have ht2One : t2.ctrl rOne = 1 :=
    (ht2ctrl rOne (by decide) (by decide)).trans hOne
  have ht2E : t2.ctrl rE = e := (ht2ctrl rE (by decide) (by decide)).trans hE
  have ht2M : t2.ctrl rM = w - e := (ht2ctrl rM (by decide) (by decide)).trans hM
  have ht2W : t2.ctrl rW = w := (ht2ctrl rW (by decide) (by decide)).trans hW
  have ht2Zero : t2.data dZero = BitVec.ofNat w 0 := by
    have e1 : t2.data dZero = s.data dZero := by
      simp only [ht2, ht1]
    exact e1.trans hZero
  have ht2input : t2.input = packedInput Q := by
    have e1 : t2.input = s.input := by
      simp only [ht2, ht1]
    exact e1.trans hinput
  have ht2output : t2.output = [] := by
    have e1 : t2.output = s.output := by
      simp only [ht2, ht1]
    exact e1.trans houtput
  have hbT1 : CtrlBounded t1 := by
    rw [← et1]
    exact stepAt_ctrlBounded hbd hrun
  have hbT2 : CtrlBounded t2 := by
    rw [← et2]
    exact stepAt_ctrlBounded hbT1 hrunt1
  have hfin2 : runStepsAt ramInstrAt2 2 s = t2 := by
    rw [runStepsAt_succ, et1, runStepsAt_succ, et2, runStepsAt_zero]
  have hloads2 : loadAddrsAt ramInstrAt2 2 s = [] := by
    apply loadAddrsAt_eq_nil
    intro t ht dd ca
    interval_cases t
    · show ramInstrAt2 s.pc ≠ .loadD dd ca
      rw [hpc, ramInstrAt2_375]
      intro hh; cases hh
    · rw [show runStepsAt ramInstrAt2 1 s = t1 from et1]
      show ramInstrAt2 376 ≠ .loadD dd ca
      rw [ramInstrAt2_376]
      intro hh; cases hh
  have hstores2 : storeAddrsAt ramInstrAt2 2 s = [] := by
    apply storeAddrsAt_eq_nil
    intro t ht ca ds
    interval_cases t
    · show ramInstrAt2 s.pc ≠ .storeD ca ds
      rw [hpc, ramInstrAt2_375]
      intro hh; cases hh
    · rw [show runStepsAt ramInstrAt2 1 s = t1 from et1]
      show ramInstrAt2 376 ≠ .storeD ca ds
      rw [ramInstrAt2_376]
      intro hh; cases hh
  have hminPre2 : ∀ qq, qq < 2 →
      (runStepsAt ramInstrAt2 qq s).st = RamStatus.running := by
    intro qq hqq
    interval_cases qq
    · exact hrun
    · rw [show runStepsAt ramInstrAt2 1 s = t1 from et1]
      exact hrun
  have hpcPre2 : ∀ q, q < 2 → (runStepsAt ramInstrAt2 q s).pc ≠ 71 := by
    intro q hq
    interval_cases q
    · show s.pc ≠ 71
      rw [hpc]; decide
    · rw [show runStepsAt ramInstrAt2 1 s = t1 from et1]; simp only [ht1]; decide
  obtain ⟨steps1, y1, hsteps1, hfin1, hdisj1, hst1, hW1, hE1, hloads1, hZero1,
    hctrl1, hb1, hstores1, houtput1, hinput1, hmin1, hent1disj⟩ :=
    ramCrossDiagContent_correct hn hw he Q n 0 (by omega) t2 rfl hrunt2 ht2I
      ht2N ht2One ht2E ht2M ht2W ht2Zero ht2input ht2output hbT2
      (fun i' j' hlt => absurd hlt (Nat.not_lt_zero _))
  obtain ⟨L1, hL1eq, hL1len, hL1mem⟩ := hloads1
  have hy1M : y1.ctrl rM = w - e :=
    (hctrl1 rM (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans ht2M
  have hy1N : y1.ctrl rN = n :=
    (hctrl1 rN (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans ht2N
  have hy1One : y1.ctrl rOne = 1 :=
    (hctrl1 rOne (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans ht2One
  have hy1input : y1.input = packedInput Q := hinput1.trans ht2input
  have hcompEq : computeParamsAt Q e he.le =
      computeBranch (activeFormAt Q e he.le) := by
    unfold computeParamsAt
    rw [dite_eq_right (by omega : ¬ e = w)]
  cases hdisj1 with
  | inl hf =>
      obtain ⟨i', j', hge, hle, hjne, hodd, hminprev, hypc, hyI, hyR, hycell,
        hyE⟩ := hf
      have hne : i'.val ≠ j'.val := fun hh => hjne hh.symm
      obtain ⟨steps2, y2, hsteps2, hfin2', hpc2, hst2, hDiff2, hI2, hR2, hM2,
        hE2, hW2, hN2, hOne2, hSh12, hOneD2, hZero2, hctrl2, hloads2',
        hstores2', hinput2, houtput2, hb2, hmin2', hent2⟩ :=
        ramCrossNewton_correct hn hw he Q hne y1 hst1 hypc hyI hyR hy1N hy1One
          hyE hy1M hW1 hZero1 hy1input houtput1 hb1 hycell
      have hfind : firstOddCrossExec? (activeFormAt Q e he.le) = some (i', j') :=
        firstOddCrossExec?_eq_some_of hm1 _ hle
          (fun hh => hjne (congrArg Fin.val hh)) hodd
          (fun a b hor hab hbne => hminprev a b hor hab
            (fun hv => hbne (Fin.ext hv)))
      have hP : computeParamsAt Q e he.le =
          some (.oddCross i' j'
            (CoupledNewton.execute (w - e) (activeFormAt Q e he.le s(i', i'))
              (-(activeFormAt Q e he.le s(i', j')))
              (activeFormAt Q e he.le s(j', j'))).output.1
            (CoupledNewton.execute (w - e) (activeFormAt Q e he.le s(i', i'))
              (-(activeFormAt Q e he.le s(i', j')))
              (activeFormAt Q e he.le s(j', j'))).output.2) := by
        rw [hcompEq]
        unfold computeBranch
        rw [hfind]
      have hfinTot : runStepsAt ramInstrAt2 (2 + steps1 + steps2) s = y2 := by
        rw [runStepsAt_add, runStepsAt_add, hfin2, hfin1]
        exact hfin2'
      have hloadsFin : loadAddrsAt ramInstrAt2 (2 + steps1 + steps2) s =
          L1 ++ [triAddr n i'.val i'.val, triAddr n j'.val j'.val] := by
        rw [loadAddrsAt_add, loadAddrsAt_add,
          runStepsAt_add ramInstrAt2 2 steps1 s, hfin2, hfin1, hloads2, hL1eq, hloads2']
        simp only [List.nil_append]
      have hstoresTot : storeAddrsAt ramInstrAt2 (2 + steps1 + steps2) s = [] := by
        rw [storeAddrsAt_add, storeAddrsAt_add,
          runStepsAt_add ramInstrAt2 2 steps1 s, hfin2, hfin1, hstores2, hstores1,
          hstores2']
        rfl
      have hent1eq : newtonEntriesAt ramInstrAt2 steps1 t2 = 0 := by
        rcases hent1disj with ⟨hpc534, -⟩ | ⟨-, hent⟩
        · rw [hypc] at hpc534; omega
        · exact hent
      have hcum1 : runStepsAt ramInstrAt2 (2 + steps1) s = y1 := by
        rw [runStepsAt_add, hfin2]
        exact hfin1
      have hentTot : newtonEntriesAt ramInstrAt2 (2 + steps1 + steps2) s = 1 := by
        rw [newtonEntriesAt_add, newtonEntriesAt_add, hcum1, hent2, hfin2, hent1eq,
          newtonEntriesAt_eq_zero_of_pc_ne ramInstrAt2 2 s hpcPre2]
      refine ⟨2 + steps1 + steps2, y2, by omega, hfinTot,
        Or.inl ⟨i', j', _, _, hP, hpc2, hDiff2, hI2, hR2, hSh12, hOneD2, hM2,
          hE2, hW2, hN2, hOne2, hZero2⟩, hst2,
        ⟨L1 ++ [triAddr n i'.val i'.val, triAddr n j'.val j'.val], hloadsFin,
          by rw [List.length_append]; simp; omega, ?_⟩,
        hstoresTot, ?_, houtput2, hb2, ?_, Or.inl ⟨hDiff2, hpc2, hentTot⟩, by omega⟩
      · intro x hx
        rw [List.mem_append] at hx
        rcases hx with hx | hx
        · exact hL1mem x hx
        · simp only [List.mem_cons] at hx
          rcases hx with h | h | h
          · rw [h]
            exact ⟨i', i', rfl⟩
          · rw [h]
            exact ⟨j', j', rfl⟩
          · simp at h
      · exact hinput2.trans (hinput1.trans (by simp only [ht2, ht1]))
      · intro qq hqq
        by_cases hq2 : qq < 2
        · exact hminPre2 qq hq2
        · by_cases hq1 : qq < 2 + steps1
          · rw [show qq = 2 + (qq - 2) by omega, runStepsAt_add, hfin2]
            exact hmin1 (qq - 2) (by omega)
          · rw [show qq = (2 + steps1) + (qq - (2 + steps1)) by omega,
              runStepsAt_add, runStepsAt_add, hfin2, hfin1]
            exact hmin2' (qq - (2 + steps1)) (by omega)
  | inr hf =>
      obtain ⟨hcrossEven, hdiagDisj⟩ := hf
      have hcrossNone : firstOddCrossExec? (activeFormAt Q e he.le) = none :=
        firstOddCrossExec?_eq_none_of hm1 _ hcrossEven
      cases hdiagDisj with
      | inr hf2 =>
          obtain ⟨hypc, hyI, hdiagEven⟩ := hf2
          have hdiagNone : firstOddDiagonalExec? (activeFormAt Q e he.le) =
              none :=
            firstOddDiagonalExec?_eq_none_of hm1 _ hdiagEven
          have hP : computeParamsAt Q e he.le = none := by
            rw [hcompEq]
            unfold computeBranch
            rw [hcrossNone, hdiagNone]
          have hfinTot : runStepsAt ramInstrAt2 (2 + steps1) s = y1 := by
            rw [runStepsAt_add, hfin2]
            exact hfin1
          have hloadsFin : loadAddrsAt ramInstrAt2 (2 + steps1) s = L1 := by
            rw [loadAddrsAt_add, hfin2, hloads2, hL1eq]
            simp only [List.nil_append]
          have hstoresTot : storeAddrsAt ramInstrAt2 (2 + steps1) s = [] := by
            rw [storeAddrsAt_add, hfin2, hstores2, hstores1]
            rfl
          have hent1eq : newtonEntriesAt ramInstrAt2 steps1 t2 = 0 := by
            rcases hent1disj with ⟨hpc534, -⟩ | ⟨-, hent⟩
            · rw [hypc] at hpc534; omega
            · exact hent
          have hentTot : newtonEntriesAt ramInstrAt2 (2 + steps1) s = 0 := by
            rw [newtonEntriesAt_add, hfin2, hent1eq,
              newtonEntriesAt_eq_zero_of_pc_ne ramInstrAt2 2 s hpcPre2]
          refine ⟨2 + steps1, y1, by omega, hfinTot,
            Or.inr (Or.inr (Or.inr ⟨hP, hypc, hy1M, hE1, hW1, hy1N, hy1One,
              hZero1⟩)), hst1,
            ⟨L1, hloadsFin, by omega, hL1mem⟩, hstoresTot, ?_, houtput1, hb1, ?_, Or.inr (Or.inr (Or.inr ⟨hypc, by omega⟩)), by omega⟩
          · exact hinput1.trans (by simp only [ht2, ht1])
          · intro qq hqq
            by_cases hq2 : qq < 2
            · exact hminPre2 qq hq2
            · rw [show qq = 2 + (qq - 2) by omega, runStepsAt_add, hfin2]
              exact hmin1 (qq - 2) (by omega)
      | inl hf2 =>
          obtain ⟨i', hodd2, hmin2, hypc2, hyI2, hR2, hdOne2, hE2, hCursor2⟩ := hf2
          obtain ⟨steps2, y2, hsteps2, hfin2', hdisj2, hst2, hloads2', hstores2',
            hinput2, houtput2, hb2, hmin2', hent2⟩ :=
            ramDiagParam534_correct hn hw he Q y1 hst1 hypc2 hR2 hyI2 hCursor2
              hE2 hy1M hW1 hy1N hy1One hdOne2 hZero1 hy1input houtput1 hb1
          obtain ⟨L2, hL2eq, hL2len, hL2mem⟩ := hloads2'
          have hfinTot : runStepsAt ramInstrAt2 (2 + steps1 + steps2) s = y2 := by
            rw [runStepsAt_add, runStepsAt_add, hfin2, hfin1]
            exact hfin2'
          have hloadsFin : loadAddrsAt ramInstrAt2 (2 + steps1 + steps2) s =
              L1 ++ L2 := by
            rw [loadAddrsAt_add, loadAddrsAt_add,
              runStepsAt_add ramInstrAt2 2 steps1 s, hfin2, hfin1, hloads2, hL1eq,
              hL2eq]
            simp only [List.nil_append]
          have hstoresTot : storeAddrsAt ramInstrAt2 (2 + steps1 + steps2) s = [] := by
            rw [storeAddrsAt_add, storeAddrsAt_add,
              runStepsAt_add ramInstrAt2 2 steps1 s, hfin2, hfin1, hstores2, hstores1,
              hstores2']
            rfl
          have hloadsFin' : ∃ L, loadAddrsAt ramInstrAt2 (2 + steps1 + steps2) s = L ∧
              L.length ≤ triangular n + 100 * n ∧
              ∀ x ∈ L, ∃ i' j' : Fin n, x = triAddr n i'.val j'.val := by
            refine ⟨L1 ++ L2, hloadsFin, by
              rw [List.length_append]
              omega, ?_⟩
            intro x hx
            rw [List.mem_append] at hx
            rcases hx with hx | hx
            · exact hL1mem x hx
            · exact hL2mem x hx
          have hminFin : ∀ qq, qq < 2 + steps1 + steps2 →
              (runStepsAt ramInstrAt2 qq s).st = RamStatus.running := by
            intro qq hqq
            by_cases hq2 : qq < 2
            · exact hminPre2 qq hq2
            · by_cases hq1 : qq < 2 + steps1
              · rw [show qq = 2 + (qq - 2) by omega, runStepsAt_add, hfin2]
                exact hmin1 (qq - 2) (by omega)
              · rw [show qq = (2 + steps1) + (qq - (2 + steps1)) by omega,
                  runStepsAt_add, runStepsAt_add, hfin2, hfin1]
                exact hmin2' (qq - (2 + steps1)) (by omega)
          have hinputFin : y2.input = s.input :=
            hinput2.trans (hinput1.trans (by simp only [ht2, ht1]))
          have hdiagSome : firstOddDiagonalExec? (activeFormAt Q e he.le) =
              some i' :=
            firstOddDiagonalExec?_eq_some_of hm1 _ hodd2 hmin2
          have hent1eq : newtonEntriesAt ramInstrAt2 steps1 t2 = 1 := by
            rcases hent1disj with ⟨-, hent⟩ | ⟨hpcne, -⟩
            · exact hent
            · exact absurd hypc2 hpcne
          have hcum1 : runStepsAt ramInstrAt2 (2 + steps1) s = y1 := by
            rw [runStepsAt_add, hfin2]
            exact hfin1
          have hentPre1 : newtonEntriesAt ramInstrAt2 (2 + steps1) s = 1 := by
            rw [newtonEntriesAt_add, hfin2, hent1eq,
              newtonEntriesAt_eq_zero_of_pc_ne ramInstrAt2 2 s hpcPre2]
          cases hdisj2 with
          | inl hz =>
              obtain ⟨hpc2, hdm2, hDiff2, hR2', hI2', hAcc2, hOneD2', hM2, hE2',
                hW2', hN2', hOne2', hZero2'⟩ := hz
              have hP : computeParamsAt Q e he.le =
                  some (.diagonalZero i'
                    (newtonInverse (w - e) (activeFormAt Q e he.le s(i', i')))) := by
                rw [hcompEq]
                unfold computeBranch
                simp only [hcrossNone, hdiagSome, hdm2, ↓reduceDIte]
              have hent2eq : newtonEntriesAt ramInstrAt2 steps2 y1 = 0 := by
                rcases hent2 with ⟨-, -, h⟩ | ⟨hpc498, -⟩ | ⟨-, hDiff2'', -⟩
                · exact h
                · rw [hpc2] at hpc498; omega
                · rw [hDiff2] at hDiff2''; omega
              have hentTot : newtonEntriesAt ramInstrAt2 (2 + steps1 + steps2) s = 1 := by
                rw [newtonEntriesAt_add, hcum1, hent2eq, hentPre1]
              refine ⟨2 + steps1 + steps2, y2, by omega, hfinTot,
                Or.inr (Or.inl ⟨i', _, hP, hpc2, hDiff2, hI2', hR2', hAcc2,
                  hOneD2', hM2, hE2', hW2', hN2', hOne2', hZero2'⟩), hst2,
                hloadsFin', hstoresTot, hinputFin, houtput2, hb2, hminFin, Or.inr (Or.inl ⟨hDiff2, hpc2, hentTot⟩), by omega⟩
          | inr hr =>
              cases hr with
              | inl hr2 =>
                  obtain ⟨hpc2, hdm2, hodd2', hR2', hI2', hOneD2', hM2, hE2',
                    hW2', hN2', hOne2', hZero2'⟩ := hr2
                  have hP : computeParamsAt Q e he.le = none := by
                    rw [hcompEq]
                    unfold computeBranch
                    simp only [hcrossNone, hdiagSome, hdm2, hodd2', ↓reduceDIte]
                  have hent2eq : newtonEntriesAt ramInstrAt2 steps2 y1 = 0 := by
                    rcases hent2 with ⟨hpc496, -, -⟩ | ⟨-, h⟩ | ⟨hpc496, -, -⟩
                    · rw [hpc2] at hpc496; omega
                    · exact h
                    · rw [hpc2] at hpc496; omega
                  have hentTot : newtonEntriesAt ramInstrAt2 (2 + steps1 + steps2) s = 1 := by
                    rw [newtonEntriesAt_add, hcum1, hent2eq, hentPre1]
                  refine ⟨2 + steps1 + steps2, y2, by omega, hfinTot,
                    Or.inr (Or.inr (Or.inr ⟨hP, hpc2, hM2, hE2', hW2', hN2',
                      hOne2', hZero2'⟩)), hst2, hloadsFin', hstoresTot,
                    hinputFin, houtput2, hb2, hminFin, Or.inr (Or.inr (Or.inr ⟨hpc2, by omega⟩)), by omega⟩
              | inr hr2 =>
                  obtain ⟨jj, hsle2, hdm2, hodd2', hval2, hminJj, hpc2, hDiff2,
                    hI2', hR2', hLo2', hAcc2, hOneD2', hM2, hE2', hW2', hN2',
                    hOne2', hZero2'⟩ := hr2
                  have hP : computeParamsAt Q e he.le =
                      some (.diagonalSquare i' jj
                        (newtonInverse (w - e) (activeFormAt Q e he.le s(i', i')))
                        (diagonalContent
                          (squareTarget (activeFormAt Q e he.le) i') / 2) hsle2
                        (newtonOddSquareInverse
                          ((w - e) - (diagonalContent
                              (squareTarget (activeFormAt Q e he.le) i') / 2 +
                            diagonalContent
                              (squareTarget (activeFormAt Q e he.le) i') / 2))
                          (exactDivPowTwo hsle2
                            (squareTarget (activeFormAt Q e he.le) i' s(jj, jj))))) := by
                    rw [hcompEq]
                    unfold computeBranch
                    simp only [hcrossNone, hdiagSome, hdm2, hodd2',
                      firstMinDiagonalExec?_eq_some_of hm1 _ hval2 hminJj,
                      ↓reduceDIte]
                  have hent2eq : newtonEntriesAt ramInstrAt2 steps2 y1 =
                      (if (w - e) - (diagonalContent (squareTarget (activeFormAt Q e he.le) i') / 2 +
                          diagonalContent (squareTarget (activeFormAt Q e he.le) i') / 2) < 3
                        then 0 else 1) := by
                    rcases hent2 with ⟨-, hDiff1'', -⟩ | ⟨hpc498, -⟩ | ⟨-, -, h⟩
                    · rw [hDiff2] at hDiff1''; omega
                    · rw [hpc2] at hpc498; omega
                    · exact h
                  have hentTot : newtonEntriesAt ramInstrAt2 (2 + steps1 + steps2) s =
                      (if (w - e) - (y2.ctrl rLo + y2.ctrl rLo) < 3 then 1 else 2) := by
                    rw [newtonEntriesAt_add, hcum1, hent2eq, hentPre1, hLo2']
                    by_cases hk : (w - e) - (diagonalContent (squareTarget (activeFormAt Q e he.le) i') / 2 +
                        diagonalContent (squareTarget (activeFormAt Q e he.le) i') / 2) < 3 <;> simp [hk]
                  refine ⟨2 + steps1 + steps2, y2, by omega, hfinTot,
                    Or.inr (Or.inr (Or.inl ⟨i', jj, _, _, hsle2, _, hP, hpc2,
                      hDiff2, hI2', hR2', hLo2', hAcc2, hOneD2', hM2, hE2', hW2',
                      hN2', hOne2', hZero2'⟩)), hst2, hloadsFin', hstoresTot,
                    hinputFin, houtput2, hb2, hminFin, Or.inr (Or.inr (Or.inl ⟨hDiff2, hpc2, hentTot⟩)), by rw [hentTot]; split <;> omega⟩

/-- Content-to-parameter linkage: from an `ActiveEntry` state (the absorbing
`exitActive` halt of the content program), restart at the parameter selection entry label 375 in
the running status (all registers preserved; the zero-form exit of
`ramContent_correct` is untouched) and run the full parameter phase.
The decoded result equals `computeParamsAt` at the form content. -/
theorem ramActive_to_D_correct {n w : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (Q : FormalQuadraticForm n w) (y : RamState n w)
    (h : Dyadic.RamSolverContent.ActiveEntry Q y) :
    ∃ (steps : ℕ) (z : RamState n w),
      steps ≤ 2001 + 1000 * n + 500 * triangular n + 500 * Nat.clog 2 w ∧
      runStepsAt ramInstrAt2 steps ({ y with pc := 375, st := RamStatus.running } : RamState n w) = z ∧
      ((∃ (i' j' : Fin n) (t u : ZMod (2 ^ (w - formContent Q))),
        computeParamsAt Q (formContent Q) (formContent_le_width Q) =
          some (.oddCross i' j' t u) ∧
        z.pc = 496 ∧ z.ctrl rDiff = 0 ∧ z.ctrl rI = i'.val ∧
        z.ctrl rRowEnd = j'.val ∧
        z.data dSh1 = enc w t ∧ z.data dOne = enc w u ∧
        z.ctrl rM = w - formContent Q ∧ z.ctrl rE = formContent Q ∧
        z.ctrl rW = w ∧ z.ctrl rN = n ∧ z.ctrl rOne = 1 ∧
        z.data dZero = BitVec.ofNat w 0) ∨
      (∃ (i' : Fin n) (aInv : ZMod (2 ^ (w - formContent Q))),
        computeParamsAt Q (formContent Q) (formContent_le_width Q) =
          some (.diagonalZero i' aInv) ∧
        z.pc = 496 ∧ z.ctrl rDiff = 1 ∧ z.ctrl rI = i'.val ∧
        z.ctrl rRowEnd = w - formContent Q ∧
        z.data dAcc = enc w aInv ∧ z.data dOne = enc w aInv ∧
        z.ctrl rM = w - formContent Q ∧ z.ctrl rE = formContent Q ∧
        z.ctrl rW = w ∧ z.ctrl rN = n ∧ z.ctrl rOne = 1 ∧
        z.data dZero = BitVec.ofNat w 0) ∨
      (∃ (i' j' : Fin n) (aInv : ZMod (2 ^ (w - formContent Q))) (s0 : ℕ)
          (hsle : s0 + s0 ≤ w - formContent Q)
          (rootInv : ZMod (2 ^ ((w - formContent Q) - (s0 + s0)))),
        computeParamsAt Q (formContent Q) (formContent_le_width Q) =
          some (.diagonalSquare i' j' aInv s0 hsle rootInv) ∧
        z.pc = 496 ∧ z.ctrl rDiff = 2 ∧ z.ctrl rI = i'.val ∧
        z.ctrl rRowEnd = j'.val ∧ z.ctrl rLo = s0 ∧
        z.data dAcc = enc w aInv ∧ z.data dOne = enc w rootInv ∧
        z.ctrl rM = w - formContent Q ∧ z.ctrl rE = formContent Q ∧
        z.ctrl rW = w ∧ z.ctrl rN = n ∧ z.ctrl rOne = 1 ∧
        z.data dZero = BitVec.ofNat w 0) ∨
      (computeParamsAt Q (formContent Q) (formContent_le_width Q) = none ∧
        z.pc = 498 ∧
        z.ctrl rM = w - formContent Q ∧ z.ctrl rE = formContent Q ∧
        z.ctrl rW = w ∧ z.ctrl rN = n ∧ z.ctrl rOne = 1 ∧
        z.data dZero = BitVec.ofNat w 0)) ∧
      z.st = RamStatus.running ∧
      (∃ L, loadAddrsAt ramInstrAt2 steps
          ({ y with pc := 375, st := RamStatus.running } : RamState n w) = L ∧
        L.length ≤ triangular n + 100 * n ∧
        ∀ x ∈ L, ∃ i' j' : Fin n, x = triAddr n i'.val j'.val) ∧
      storeAddrsAt ramInstrAt2 steps
        ({ y with pc := 375, st := RamStatus.running } : RamState n w) = [] ∧
      z.input = y.input ∧ z.output = [] ∧ CtrlBounded z ∧
      (∀ qq, qq < steps →
        (runStepsAt ramInstrAt2 qq
          ({ y with pc := 375, st := RamStatus.running } : RamState n w)).st =
          RamStatus.running)
      ∧ ((z.ctrl rDiff = 0 ∧ z.pc = 496 ∧ newtonEntriesAt ramInstrAt2 steps
          ({ y with pc := 375, st := RamStatus.running } : RamState n w) = 1) ∨
        (z.ctrl rDiff = 1 ∧ z.pc = 496 ∧ newtonEntriesAt ramInstrAt2 steps
          ({ y with pc := 375, st := RamStatus.running } : RamState n w) = 1) ∨
        (z.ctrl rDiff = 2 ∧ z.pc = 496 ∧ newtonEntriesAt ramInstrAt2 steps
          ({ y with pc := 375, st := RamStatus.running } : RamState n w) =
          (if (w - formContent Q) - (z.ctrl rLo + z.ctrl rLo) < 3 then 1 else 2)) ∨
        (z.pc = 498 ∧ newtonEntriesAt ramInstrAt2 steps
          ({ y with pc := 375, st := RamStatus.running } : RamState n w) ≤ 1)) ∧
      newtonEntriesAt ramInstrAt2 steps
        ({ y with pc := 375, st := RamStatus.running } : RamState n w) ≤ 2 := by
  have he : formContent Q < w := by
    rw [← h.hrE]
    exact h.hrE_lt
  obtain ⟨steps, z, hsteps, hfin, hdisj, hst, hloads, hstores, hinput, houtput,
    hb, hmin, hdisjEnt, hle2⟩ :=
    ramD_correct hn hw he Q ({ y with pc := 375, st := RamStatus.running } : RamState n w) rfl rfl
      h.hrN h.hrOne h.hrE (by show y.ctrl rM = w - formContent Q; rw [h.hrM, h.hrE])
      h.hrW h.hdZero h.hinput h.houtput h.hbounded
  exact ⟨steps, z, by omega, hfin, hdisj, hst, hloads, hstores, hinput,
    houtput, hb, hmin, hdisjEnt, hle2⟩



end Dyadic.RankOne
