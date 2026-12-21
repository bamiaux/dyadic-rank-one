module

public import Dyadic.RankOne.RamProgramEF
public import Dyadic.RankOne.RamActiveReads
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

namespace Dyadic.RankOne

/-! ## Candidate evaluation on the final program

The 13 inline active reads share one proof of the address suffix and
one proof of the complete read. Each site certifies its own continuation.
Copies preserve every control register except
`{rCond, rHi, rTmp, rTmp2, rMid, rAddr}` and every data register except
`dCell`; in particular `rLo` and `rDiff` survive load calls. -/

/- A site certificate describes 17 consecutive fetches. The two paths
   through the ordering test rejoin before the address calculation. -/
private structure LoadSiteEF (prg : ℕ → Instr) (p ret : ℕ) : Prop where
  f0 : prg p = .cmpLTC rCond rI rRowEnd
  f1 : prg (p+1) = .jumpIfC rCond (p+5)
  f2 : prg (p+2) = .movC rHi rRowEnd
  f3 : prg (p+3) = .movC rAddr rI
  f4 : prg (p+4) = .jump (p+7)
  f5 : prg (p+5) = .movC rHi rI
  f6 : prg (p+6) = .movC rAddr rRowEnd
  f7 : prg (p+7) = .subC rTmp2 rAddr rHi
  f8 : prg (p+8) = .addC rMid rN rN
  f9 : prg (p+9) = .addC rMid rMid rOne
  f10 : prg (p+10) = .subC rTmp rMid rHi
  f11 : prg (p+11) = .mulC rMid rHi rTmp
  f12 : prg (p+12) = .shrC rMid rMid rOne
  f13 : prg (p+13) = .addC rAddr rMid rTmp2
  f14 : prg (p+14) = .loadD dCell rAddr
  f15 : prg (p+15) = .shrD dCell dCell rE
  f16 : prg (p+16) = .jump ret

private theorem sharedSuffix {prg : ℕ → Instr} {base ret : ℕ} (site : LoadSiteEF prg base ret) {n w e : ℕ} (hn : 1 ≤ n) (_hw : 1 ≤ w)
    (he : e < w) (Q : FormalQuadraticForm n w) {a b : Fin n}
    (z : RamState n w)
    (hrun : z.st = RamStatus.running) (hpc : z.pc = (base + 7))
    (hlo : z.ctrl rHi = a.val) (hhi : z.ctrl rAddr = b.val)
    (hle : a.val ≤ b.val)
    (hN : z.ctrl rN = n) (hOne : z.ctrl rOne = 1) (hE : z.ctrl rE = e)
    (hinput : z.input = packedInput Q) (hbd : CtrlBounded z) :
    ∃ y : RamState n w, runStepsAt prg 9 z = y ∧ y.pc = (base + 16) ∧
      y.st = RamStatus.running ∧
      y.data dCell = enc w (activeFormAt Q e he.le s(a, b)) ∧
      y.ctrl rAddr = triAddr n a.val b.val ∧
      loadAddrsAt prg 9 z = [triAddr n a.val b.val] ∧
      (∀ d : Fin 8, d ≠ dCell → y.data d = z.data d) ∧
      (∀ c : Fin 16, c ≠ rHi → c ≠ rTmp → c ≠ rTmp2 → c ≠ rMid →
        c ≠ rAddr → c ≠ rCond → y.ctrl c = z.ctrl c) ∧
      storeAddrsAt prg 9 z = [] ∧ y.input = z.input ∧
      y.output = z.output ∧ CtrlBounded y ∧
      (∀ q, q < 9 → (runStepsAt prg q z).st = RamStatus.running) ∧
      (∀ q, q < 9 → (runStepsAt prg q z).pc = (base + 7) + q) := by
  have b1 : n + n < ctrlBound n w := lt_ctrlBound_of_le_two_mul (by omega)
  have b2 : n + n + 1 < ctrlBound n w := lt_ctrlBound_of_le_two_mul (by omega)
  have b3 : a.val ≤ n+n+1 := by omega
  have b4 : a.val * (n+n+1-a.val) < ctrlBound n w :=
    mul_lt_ctrlBound_aux hn a.isLt.le (by omega)
  have addr : (a.val * (n+n+1-a.val)) >>> 1 = baseAddr n a.val := by
    rw [baseAddr_eq_div a.isLt.le,Nat.shiftRight_eq_div_pow,two_mul]
    rw [show n+n+1-a.val = n+n-a.val+1 by omega]
  have lt := triAddrOfLe_lt hle b.isLt
  have b6 : baseAddr n a.val + (b.val-a.val) < ctrlBound n w :=
    lt_ctrlBound_of_le_sq (le_trans lt.le (le_trans (triangular_le_sq n)
      (by rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega))))
  have b7 : triAddrOfLe n a.val b.val < z.input.length := by rw [hinput,packedInput_length]; exact lt
  have val : z.input[triAddrOfLe n a.val b.val]'b7 = coeffData Q s(a,b) := by
    simpa only [hinput] using packedInput_get Q hle b.isLt
  have add : baseAddr n a.val + (b.val-a.val) = triAddrOfLe n a.val b.val := rfl
  change triAddrOfLe n a.val b.val < ctrlBound n w at b6
  have h : let y := runStepsAt prg 9 z
           y.pc = base + 16 ∧ y.st = .running ∧
           y.data dCell = enc w (activeFormAt Q e he.le s(a,b)) ∧
           y.ctrl rAddr = triAddr n a.val b.val ∧
           loadAddrsAt prg 9 z = [triAddr n a.val b.val] ∧
           (∀ d, d ≠ dCell → y.data d = z.data d) ∧
           (∀ c, c ≠ rHi → c ≠ rTmp → c ≠ rTmp2 → c ≠ rMid →
             c ≠ rAddr → c ≠ rCond → y.ctrl c = z.ctrl c) ∧
           storeAddrsAt prg 9 z = [] ∧ y.output = z.output ∧
           ReadPrefix prg (fun k pc => pc = base + 7 + (8-k)) 9 z := by
    simp only [Nat.add_assoc] at b2 b3 b4 addr
    simp +decide only [runStepsAt,loadAddrsAt,storeAddrsAt,ReadPrefix,dite_true,stepAt,ramNextPc,
      hpc,hrun,site.f7,site.f8,site.f9,site.f10,site.f11,site.f12,site.f13,site.f14,site.f15,
      Function.update_apply,Nat.add_assoc,Nat.reduceAdd,Nat.reduceSub,↓reduceIte,
      hN,hOne,hE,hlo,hhi,hle,b1,b2,b3,b4,addr,add,b6,b7,val,he,
      enc_activeFormAt he.le,(triAddr_eq_of_le hle).1,List.nil_append,List.append_nil,
      true_and,and_true]
    exact ⟨fun d hd => by simp [hd],fun c _ ht hu hm ha _ => by simp [ht,hu,hm,ha]⟩
  obtain ⟨pc,st,v,a',l,fd,fc,s',out,trace⟩ := h
  refine ⟨_,rfl,pc,st,v,a',l,fd,fc,s',runStepsAt_input _ _ _,out,runStepsAt_ctrlBounded hbd,
    runningBeforeReadExit st,?_⟩
  intro q hq
  simpa only [show 8-(9-1-q) = q by omega] using trace.atStep q hq

private theorem sharedLoad {prg : ℕ → Instr} {base ret : ℕ} (site : LoadSiteEF prg base ret) {n w e : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (he : e < w) (Q : FormalQuadraticForm n w) {a b : Fin n}
    (s : RamState n w)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = base)
    (ha : s.ctrl rI = a.val) (hb : s.ctrl rRowEnd = b.val)
    (hN : s.ctrl rN = n) (hOne : s.ctrl rOne = 1) (hE : s.ctrl rE = e)
    (hinput : s.input = packedInput Q) (hbd : CtrlBounded s) :
    ∃ (steps : ℕ) (y : RamState n w), steps ≤ 15 ∧
      runStepsAt prg steps s = y ∧ y.pc = ret ∧
      y.st = RamStatus.running ∧
      y.data dCell = enc w (activeFormAt Q e he.le s(a, b)) ∧
      y.ctrl rAddr = triAddr n a.val b.val ∧
      loadAddrsAt prg steps s = [triAddr n a.val b.val] ∧
      (∀ d : Fin 8, d ≠ dCell → y.data d = s.data d) ∧
      (∀ c : Fin 16, c ≠ rCond → c ≠ rHi → c ≠ rTmp → c ≠ rTmp2 →
        c ≠ rMid → c ≠ rAddr → y.ctrl c = s.ctrl c) ∧
      storeAddrsAt prg steps s = [] ∧ y.input = s.input ∧
      y.output = s.output ∧ CtrlBounded y ∧
      (∀ q, q < steps →
        (runStepsAt prg q s).st = RamStatus.running) ∧
      (∀ q, q < steps → (runStepsAt prg q s).pc ≥ base) ∧
      (∀ q, q < steps → (runStepsAt prg q s).pc < base + 17) := by
  let i := min a b
  let j := max a b
  have hle : i.val ≤ j.val := le_trans (min_le_left a b) (le_max_left a b)
  have sym : s(i,j) = s(a,b) ∧ triAddr n a.val b.val = triAddrOfLe n i.val j.val := by
    rcases le_total a b with h | h
    · rw [show i = a from min_eq_left h,show j = b from max_eq_right h]
      exact ⟨rfl,(triAddr_eq_of_le h).1⟩
    · rw [show i = b from min_eq_right h,show j = a from max_eq_left h]
      exact ⟨Sym2.eq_swap,(triAddr_eq_of_le h).2⟩
  let k := if a.val < b.val then 4 else 5
  have sort : let z := runStepsAt prg k s
              z.pc = base + 7 ∧ z.st = .running ∧ z.input = s.input ∧ z.output = s.output ∧
              z.data = s.data ∧ z.ctrl rHi = i.val ∧ z.ctrl rAddr = j.val ∧
              (∀ c, c ≠ rCond → c ≠ rHi → c ≠ rAddr → z.ctrl c = s.ctrl c) ∧
              loadAddrsAt prg k s = [] ∧ storeAddrsAt prg k s = [] ∧
              ReadPrefix prg (fun _ pc => base ≤ pc ∧ pc < base+17) k s := by
    by_cases h : a.val < b.val
    · have h1 : i = a := min_eq_left (le_of_lt (show a < b from h))
      have h2 : j = b := max_eq_right (le_of_lt (show a < b from h))
      simp +decide only [k,runStepsAt,loadAddrsAt,storeAddrsAt,ReadPrefix,stepAt,ramNextPc,
        hpc,hrun,site.f0,site.f1,site.f5,site.f6,
        Function.update_apply,ha,hb,h,h1,h2,Nat.add_assoc,Nat.reduceAdd,↓reduceIte,
        List.nil_append,true_and,and_true,Nat.le_add_right,Nat.add_lt_add_iff_left]
      exact ⟨fun c hc hu hv => by simp [hc,hu,hv], le_rfl, by omega⟩
    · have h1 : i = b := min_eq_right (le_of_not_gt (show ¬ a < b from h))
      have h2 : j = a := max_eq_left (le_of_not_gt (show ¬ a < b from h))
      simp +decide only [k,runStepsAt,loadAddrsAt,storeAddrsAt,ReadPrefix,stepAt,ramNextPc,
        hpc,hrun,site.f0,site.f1,site.f2,site.f3,site.f4,
        Function.update_apply,ha,hb,h,h1,h2,Nat.add_assoc,Nat.reduceAdd,↓reduceIte,
        List.nil_append,true_and,and_true,Nat.le_add_right,Nat.add_lt_add_iff_left]
      exact ⟨fun c hc hu hv => by simp [hc,hu,hv], le_rfl, by omega⟩
  obtain ⟨pc,st,inp,out,data,hlo,hhi,frame,ls,ss,pre⟩ := sort
  let z := runStepsAt prg k s
  have nz : z.ctrl rN = n := (frame rN (by decide) (by decide) (by decide)).trans hN
  have oz : z.ctrl rOne = 1 := (frame rOne (by decide) (by decide) (by decide)).trans hOne
  have ez : z.ctrl rE = e := (frame rE (by decide) (by decide) (by decide)).trans hE
  obtain ⟨u,run,pu,ru,v,addr,loads,fd,fc,stores,_,ou,_,_,window⟩ :=
    sharedSuffix site hn hw he Q z st pc hlo hhi hle nz oz ez (inp.trans hinput)
      (runStepsAt_ctrlBounded hbd)
  have last : prg u.pc = .jump ret := by rw [pu]; exact site.f16
  have step := stepAt_jump ru last
  have eq : runStepsAt prg (k+9) s = u := (runStepsAt_add prg k 9 s).trans run
  have fin : runStepsAt prg (k+9+1) s = {u with pc := ret} := by
    rw [runStepsAt_succ',eq,step]
  have span : ∀ q < k+9+1, base ≤ (runStepsAt prg q s).pc ∧ (runStepsAt prg q s).pc < base+17 := by
    intro q hq
    by_cases small : q < k
    · exact pre.atStep q small
    by_cases big : q = k+9
    · rw [big,eq,pu]; omega
    rw [show q = k+(q-k) by omega,runStepsAt_add,window (q-k) (by omega)]
    constructor <;> omega
  rw [sym.1] at v
  have aa := (triAddr_eq_of_le hle).1.trans sym.2.symm
  refine ⟨k+9+1,_,by unfold k; split <;> decide,fin,rfl,ru,v,addr.trans aa,?_,?_,?_,?_,
    fin ▸ runStepsAt_input prg (k+9+1) s,ou.trans out,?_,?_,
    fun q hq => (span q hq).1,fun q hq => (span q hq).2⟩
  · rw [loadAddrsAt_add,eq,loadAddrsAt_add,ls,List.nil_append,loads,aa]
    simp [loadAddrsAt,ru,last]
  · intro d hd; exact (fd d hd).trans (congrFun data d)
  · intro c hc hh ht hu hm ha'
    exact (fc c hh ht hu hm ha' hc).trans (frame c hc hh ha')
  · rw [storeAddrsAt_add,eq,storeAddrsAt_add,ss,List.nil_append,stores]
    simp [storeAddrsAt,ru,last]
  · rw [← fin]; exact runStepsAt_ctrlBounded hbd
  · exact runningBeforeReadExit (by rw [fin]; exact ru)

private theorem site803 : LoadSiteEF solverInstrAt 803 820 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
private theorem site826 : LoadSiteEF solverInstrAt 826 843 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
private theorem site853 : LoadSiteEF solverInstrAt 853 894 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
private theorem site877 : LoadSiteEF solverInstrAt 877 894 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
private theorem site936 : LoadSiteEF solverInstrAt 936 953 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
private theorem site962 : LoadSiteEF solverInstrAt 962 979 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
private theorem site993 : LoadSiteEF solverInstrAt 993 1010 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
private theorem site1014 : LoadSiteEF solverInstrAt 1014 1031 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
private theorem site1042 : LoadSiteEF solverInstrAt 1042 1059 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
private theorem site1062 : LoadSiteEF solverInstrAt 1062 1079 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
private theorem site1111 : LoadSiteEF solverInstrAt 1111 1128 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
private theorem site1131 : LoadSiteEF solverInstrAt 1131 1148 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
private theorem site1207 : LoadSiteEF solverInstrAt 1207 1224 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem ramLoadActSuffixMiD_correct {n w e : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (he : e < w) (Q : FormalQuadraticForm n w) {a b : Fin n}
    (z : RamState n w)
    (hrun : z.st = RamStatus.running) (hpc : z.pc = 810)
    (hlo : z.ctrl rHi = a.val) (hhi : z.ctrl rAddr = b.val)
    (hle : a.val ≤ b.val)
    (hN : z.ctrl rN = n) (hOne : z.ctrl rOne = 1) (hE : z.ctrl rE = e)
    (hinput : z.input = packedInput Q) (hbd : CtrlBounded z) :
    ∃ y : RamState n w, runStepsAt solverInstrAt 9 z = y ∧ y.pc = 819 ∧
      y.st = RamStatus.running ∧
      y.data dCell = enc w (activeFormAt Q e he.le s(a, b)) ∧
      y.ctrl rAddr = triAddr n a.val b.val ∧
      loadAddrsAt solverInstrAt 9 z = [triAddr n a.val b.val] ∧
      (∀ d : Fin 8, d ≠ dCell → y.data d = z.data d) ∧
      (∀ c : Fin 16, c ≠ rHi → c ≠ rTmp → c ≠ rTmp2 → c ≠ rMid →
        c ≠ rAddr → c ≠ rCond → y.ctrl c = z.ctrl c) ∧
      storeAddrsAt solverInstrAt 9 z = [] ∧ y.input = z.input ∧
      y.output = z.output ∧ CtrlBounded y ∧
      (∀ q, q < 9 → (runStepsAt solverInstrAt q z).st = RamStatus.running) ∧
      (∀ q, q < 9 → (runStepsAt solverInstrAt q z).pc = 810 + q) := by
  exact sharedSuffix site803 hn hw he Q z hrun hpc hlo hhi hle hN hOne hE hinput hbd

theorem ramLoadActMiD_correct {n w e : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (he : e < w) (Q : FormalQuadraticForm n w) {a b : Fin n}
    (s : RamState n w)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 803)
    (ha : s.ctrl rI = a.val) (hb : s.ctrl rRowEnd = b.val)
    (hN : s.ctrl rN = n) (hOne : s.ctrl rOne = 1) (hE : s.ctrl rE = e)
    (hinput : s.input = packedInput Q) (hbd : CtrlBounded s) :
    ∃ (steps : ℕ) (y : RamState n w), steps ≤ 15 ∧
      runStepsAt solverInstrAt steps s = y ∧ y.pc = 820 ∧
      y.st = RamStatus.running ∧
      y.data dCell = enc w (activeFormAt Q e he.le s(a, b)) ∧
      y.ctrl rAddr = triAddr n a.val b.val ∧
      loadAddrsAt solverInstrAt steps s = [triAddr n a.val b.val] ∧
      (∀ d : Fin 8, d ≠ dCell → y.data d = s.data d) ∧
      (∀ c : Fin 16, c ≠ rCond → c ≠ rHi → c ≠ rTmp → c ≠ rTmp2 →
        c ≠ rMid → c ≠ rAddr → y.ctrl c = s.ctrl c) ∧
      storeAddrsAt solverInstrAt steps s = [] ∧ y.input = s.input ∧
      y.output = s.output ∧ CtrlBounded y ∧
      (∀ q, q < steps →
        (runStepsAt solverInstrAt q s).st = RamStatus.running) ∧
      (∀ q, q < steps → (runStepsAt solverInstrAt q s).pc ≠ 71) ∧
      (∀ q, q < steps → (runStepsAt solverInstrAt q s).pc < 2048) ∧
      newtonEntriesAt solverInstrAt steps s = 0 := by
  obtain ⟨t,y,b,r,pc,st,v,a',l,fd,fc,s',i,o,c,h,lo,hi⟩ :=
    sharedLoad site803 hn hw he Q s hrun hpc ha hb hN hOne hE hinput hbd
  have ne : ∀ q, q < t → (runStepsAt solverInstrAt q s).pc ≠ 71 :=
    fun q hq => by have := lo q hq; omega
  exact ⟨t,y,b,r,pc,st,v,a',l,fd,fc,s',i,o,c,h,ne,fun q hq => by have := hi q hq; omega,
    newtonEntriesAt_eq_zero_of_pc_ne solverInstrAt t s ne⟩

theorem ramLoadActSuffixMiA_correct {n w e : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (he : e < w) (Q : FormalQuadraticForm n w) {a b : Fin n}
    (z : RamState n w)
    (hrun : z.st = RamStatus.running) (hpc : z.pc = 833)
    (hlo : z.ctrl rHi = a.val) (hhi : z.ctrl rAddr = b.val)
    (hle : a.val ≤ b.val)
    (hN : z.ctrl rN = n) (hOne : z.ctrl rOne = 1) (hE : z.ctrl rE = e)
    (hinput : z.input = packedInput Q) (hbd : CtrlBounded z) :
    ∃ y : RamState n w, runStepsAt solverInstrAt 9 z = y ∧ y.pc = 842 ∧
      y.st = RamStatus.running ∧
      y.data dCell = enc w (activeFormAt Q e he.le s(a, b)) ∧
      y.ctrl rAddr = triAddr n a.val b.val ∧
      loadAddrsAt solverInstrAt 9 z = [triAddr n a.val b.val] ∧
      (∀ d : Fin 8, d ≠ dCell → y.data d = z.data d) ∧
      (∀ c : Fin 16, c ≠ rHi → c ≠ rTmp → c ≠ rTmp2 → c ≠ rMid →
        c ≠ rAddr → c ≠ rCond → y.ctrl c = z.ctrl c) ∧
      storeAddrsAt solverInstrAt 9 z = [] ∧ y.input = z.input ∧
      y.output = z.output ∧ CtrlBounded y ∧
      (∀ q, q < 9 → (runStepsAt solverInstrAt q z).st = RamStatus.running) ∧
      (∀ q, q < 9 → (runStepsAt solverInstrAt q z).pc = 833 + q) := by
  exact sharedSuffix site826 hn hw he Q z hrun hpc hlo hhi hle hN hOne hE hinput hbd

theorem ramLoadActMiA_correct {n w e : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (he : e < w) (Q : FormalQuadraticForm n w) {a b : Fin n}
    (s : RamState n w)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 826)
    (ha : s.ctrl rI = a.val) (hb : s.ctrl rRowEnd = b.val)
    (hN : s.ctrl rN = n) (hOne : s.ctrl rOne = 1) (hE : s.ctrl rE = e)
    (hinput : s.input = packedInput Q) (hbd : CtrlBounded s) :
    ∃ (steps : ℕ) (y : RamState n w), steps ≤ 15 ∧
      runStepsAt solverInstrAt steps s = y ∧ y.pc = 843 ∧
      y.st = RamStatus.running ∧
      y.data dCell = enc w (activeFormAt Q e he.le s(a, b)) ∧
      y.ctrl rAddr = triAddr n a.val b.val ∧
      loadAddrsAt solverInstrAt steps s = [triAddr n a.val b.val] ∧
      (∀ d : Fin 8, d ≠ dCell → y.data d = s.data d) ∧
      (∀ c : Fin 16, c ≠ rCond → c ≠ rHi → c ≠ rTmp → c ≠ rTmp2 →
        c ≠ rMid → c ≠ rAddr → y.ctrl c = s.ctrl c) ∧
      storeAddrsAt solverInstrAt steps s = [] ∧ y.input = s.input ∧
      y.output = s.output ∧ CtrlBounded y ∧
      (∀ q, q < steps →
        (runStepsAt solverInstrAt q s).st = RamStatus.running) ∧
      (∀ q, q < steps → (runStepsAt solverInstrAt q s).pc ≠ 71) ∧
      (∀ q, q < steps → (runStepsAt solverInstrAt q s).pc < 2048) ∧
      newtonEntriesAt solverInstrAt steps s = 0 := by
  obtain ⟨t,y,b,r,pc,st,v,a',l,fd,fc,s',i,o,c,h,lo,hi⟩ :=
    sharedLoad site826 hn hw he Q s hrun hpc ha hb hN hOne hE hinput hbd
  have ne : ∀ q, q < t → (runStepsAt solverInstrAt q s).pc ≠ 71 :=
    fun q hq => by have := lo q hq; omega
  exact ⟨t,y,b,r,pc,st,v,a',l,fd,fc,s',i,o,c,h,ne,fun q hq => by have := hi q hq; omega,
    newtonEntriesAt_eq_zero_of_pc_ne solverInstrAt t s ne⟩

theorem ramLoadActSuffixTargCross_correct {n w e : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (he : e < w) (Q : FormalQuadraticForm n w) {a b : Fin n}
    (z : RamState n w)
    (hrun : z.st = RamStatus.running) (hpc : z.pc = 860)
    (hlo : z.ctrl rHi = a.val) (hhi : z.ctrl rAddr = b.val)
    (hle : a.val ≤ b.val)
    (hN : z.ctrl rN = n) (hOne : z.ctrl rOne = 1) (hE : z.ctrl rE = e)
    (hinput : z.input = packedInput Q) (hbd : CtrlBounded z) :
    ∃ y : RamState n w, runStepsAt solverInstrAt 9 z = y ∧ y.pc = 869 ∧
      y.st = RamStatus.running ∧
      y.data dCell = enc w (activeFormAt Q e he.le s(a, b)) ∧
      y.ctrl rAddr = triAddr n a.val b.val ∧
      loadAddrsAt solverInstrAt 9 z = [triAddr n a.val b.val] ∧
      (∀ d : Fin 8, d ≠ dCell → y.data d = z.data d) ∧
      (∀ c : Fin 16, c ≠ rHi → c ≠ rTmp → c ≠ rTmp2 → c ≠ rMid →
        c ≠ rAddr → c ≠ rCond → y.ctrl c = z.ctrl c) ∧
      storeAddrsAt solverInstrAt 9 z = [] ∧ y.input = z.input ∧
      y.output = z.output ∧ CtrlBounded y ∧
      (∀ q, q < 9 → (runStepsAt solverInstrAt q z).st = RamStatus.running) ∧
      (∀ q, q < 9 → (runStepsAt solverInstrAt q z).pc = 860 + q) := by
  exact sharedSuffix site853 hn hw he Q z hrun hpc hlo hhi hle hN hOne hE hinput hbd

theorem ramLoadActTargCross_correct {n w e : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (he : e < w) (Q : FormalQuadraticForm n w) {a b : Fin n}
    (s : RamState n w)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 853)
    (ha : s.ctrl rI = a.val) (hb : s.ctrl rRowEnd = b.val)
    (hN : s.ctrl rN = n) (hOne : s.ctrl rOne = 1) (hE : s.ctrl rE = e)
    (hinput : s.input = packedInput Q) (hbd : CtrlBounded s) :
    ∃ (steps : ℕ) (y : RamState n w), steps ≤ 15 ∧
      runStepsAt solverInstrAt steps s = y ∧ y.pc = 894 ∧
      y.st = RamStatus.running ∧
      y.data dCell = enc w (activeFormAt Q e he.le s(a, b)) ∧
      y.ctrl rAddr = triAddr n a.val b.val ∧
      loadAddrsAt solverInstrAt steps s = [triAddr n a.val b.val] ∧
      (∀ d : Fin 8, d ≠ dCell → y.data d = s.data d) ∧
      (∀ c : Fin 16, c ≠ rCond → c ≠ rHi → c ≠ rTmp → c ≠ rTmp2 →
        c ≠ rMid → c ≠ rAddr → y.ctrl c = s.ctrl c) ∧
      storeAddrsAt solverInstrAt steps s = [] ∧ y.input = s.input ∧
      y.output = s.output ∧ CtrlBounded y ∧
      (∀ q, q < steps →
        (runStepsAt solverInstrAt q s).st = RamStatus.running) ∧
      (∀ q, q < steps → (runStepsAt solverInstrAt q s).pc ≠ 71) ∧
      (∀ q, q < steps → (runStepsAt solverInstrAt q s).pc < 2048) ∧
      (∀ q, q < steps → (runStepsAt solverInstrAt q s).pc < 896) ∧
      newtonEntriesAt solverInstrAt steps s = 0 := by
  obtain ⟨t,y,b,r,pc,st,v,a',l,fd,fc,s',i,o,c,h,lo,hi⟩ :=
    sharedLoad site853 hn hw he Q s hrun hpc ha hb hN hOne hE hinput hbd
  have ne : ∀ q, q < t → (runStepsAt solverInstrAt q s).pc ≠ 71 :=
    fun q hq => by have := lo q hq; omega
  exact ⟨t,y,b,r,pc,st,v,a',l,fd,fc,s',i,o,c,h,ne,fun q hq => by have := hi q hq; omega,
    fun q hq => by have := hi q hq; omega, newtonEntriesAt_eq_zero_of_pc_ne solverInstrAt t s ne⟩

theorem ramLoadActSuffixTargDiag_correct {n w e : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (he : e < w) (Q : FormalQuadraticForm n w) {a b : Fin n}
    (z : RamState n w)
    (hrun : z.st = RamStatus.running) (hpc : z.pc = 884)
    (hlo : z.ctrl rHi = a.val) (hhi : z.ctrl rAddr = b.val)
    (hle : a.val ≤ b.val)
    (hN : z.ctrl rN = n) (hOne : z.ctrl rOne = 1) (hE : z.ctrl rE = e)
    (hinput : z.input = packedInput Q) (hbd : CtrlBounded z) :
    ∃ y : RamState n w, runStepsAt solverInstrAt 9 z = y ∧ y.pc = 893 ∧
      y.st = RamStatus.running ∧
      y.data dCell = enc w (activeFormAt Q e he.le s(a, b)) ∧
      y.ctrl rAddr = triAddr n a.val b.val ∧
      loadAddrsAt solverInstrAt 9 z = [triAddr n a.val b.val] ∧
      (∀ d : Fin 8, d ≠ dCell → y.data d = z.data d) ∧
      (∀ c : Fin 16, c ≠ rHi → c ≠ rTmp → c ≠ rTmp2 → c ≠ rMid →
        c ≠ rAddr → c ≠ rCond → y.ctrl c = z.ctrl c) ∧
      storeAddrsAt solverInstrAt 9 z = [] ∧ y.input = z.input ∧
      y.output = z.output ∧ CtrlBounded y ∧
      (∀ q, q < 9 → (runStepsAt solverInstrAt q z).st = RamStatus.running) ∧
      (∀ q, q < 9 → (runStepsAt solverInstrAt q z).pc = 884 + q) := by
  exact sharedSuffix site877 hn hw he Q z hrun hpc hlo hhi hle hN hOne hE hinput hbd

theorem ramLoadActTargDiag_correct {n w e : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (he : e < w) (Q : FormalQuadraticForm n w) {a b : Fin n}
    (s : RamState n w)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 877)
    (ha : s.ctrl rI = a.val) (hb : s.ctrl rRowEnd = b.val)
    (hN : s.ctrl rN = n) (hOne : s.ctrl rOne = 1) (hE : s.ctrl rE = e)
    (hinput : s.input = packedInput Q) (hbd : CtrlBounded s) :
    ∃ (steps : ℕ) (y : RamState n w), steps ≤ 15 ∧
      runStepsAt solverInstrAt steps s = y ∧ y.pc = 894 ∧
      y.st = RamStatus.running ∧
      y.data dCell = enc w (activeFormAt Q e he.le s(a, b)) ∧
      y.ctrl rAddr = triAddr n a.val b.val ∧
      loadAddrsAt solverInstrAt steps s = [triAddr n a.val b.val] ∧
      (∀ d : Fin 8, d ≠ dCell → y.data d = s.data d) ∧
      (∀ c : Fin 16, c ≠ rCond → c ≠ rHi → c ≠ rTmp → c ≠ rTmp2 →
        c ≠ rMid → c ≠ rAddr → y.ctrl c = s.ctrl c) ∧
      storeAddrsAt solverInstrAt steps s = [] ∧ y.input = s.input ∧
      y.output = s.output ∧ CtrlBounded y ∧
      (∀ q, q < steps →
        (runStepsAt solverInstrAt q s).st = RamStatus.running) ∧
      (∀ q, q < steps → (runStepsAt solverInstrAt q s).pc ≠ 71) ∧
      (∀ q, q < steps → (runStepsAt solverInstrAt q s).pc < 2048) ∧
      (∀ q, q < steps → (runStepsAt solverInstrAt q s).pc < 896) ∧
      newtonEntriesAt solverInstrAt steps s = 0 := by
  obtain ⟨t,y,b,r,pc,st,v,a',l,fd,fc,s',i,o,c,h,lo,hi⟩ :=
    sharedLoad site877 hn hw he Q s hrun hpc ha hb hN hOne hE hinput hbd
  have ne : ∀ q, q < t → (runStepsAt solverInstrAt q s).pc ≠ 71 :=
    fun q hq => by have := lo q hq; omega
  exact ⟨t,y,b,r,pc,st,v,a',l,fd,fc,s',i,o,c,h,ne,fun q hq => by have := hi q hq; omega,
    fun q hq => by have := hi q hq; omega, newtonEntriesAt_eq_zero_of_pc_ne solverInstrAt t s ne⟩

theorem ramLoadActSuffixDik_correct {n w e : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (he : e < w) (Q : FormalQuadraticForm n w) {a b : Fin n}
    (z : RamState n w)
    (hrun : z.st = RamStatus.running) (hpc : z.pc = 943)
    (hlo : z.ctrl rHi = a.val) (hhi : z.ctrl rAddr = b.val)
    (hle : a.val ≤ b.val)
    (hN : z.ctrl rN = n) (hOne : z.ctrl rOne = 1) (hE : z.ctrl rE = e)
    (hinput : z.input = packedInput Q) (hbd : CtrlBounded z) :
    ∃ y : RamState n w, runStepsAt solverInstrAt 9 z = y ∧ y.pc = 952 ∧
      y.st = RamStatus.running ∧
      y.data dCell = enc w (activeFormAt Q e he.le s(a, b)) ∧
      y.ctrl rAddr = triAddr n a.val b.val ∧
      loadAddrsAt solverInstrAt 9 z = [triAddr n a.val b.val] ∧
      (∀ d : Fin 8, d ≠ dCell → y.data d = z.data d) ∧
      (∀ c : Fin 16, c ≠ rHi → c ≠ rTmp → c ≠ rTmp2 → c ≠ rMid →
        c ≠ rAddr → c ≠ rCond → y.ctrl c = z.ctrl c) ∧
      storeAddrsAt solverInstrAt 9 z = [] ∧ y.input = z.input ∧
      y.output = z.output ∧ CtrlBounded y ∧
      (∀ q, q < 9 → (runStepsAt solverInstrAt q z).st = RamStatus.running) ∧
      (∀ q, q < 9 → (runStepsAt solverInstrAt q z).pc = 943 + q) := by
  exact sharedSuffix site936 hn hw he Q z hrun hpc hlo hhi hle hN hOne hE hinput hbd

theorem ramLoadActDik_correct {n w e : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (he : e < w) (Q : FormalQuadraticForm n w) {a b : Fin n}
    (s : RamState n w)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 936)
    (ha : s.ctrl rI = a.val) (hb : s.ctrl rRowEnd = b.val)
    (hN : s.ctrl rN = n) (hOne : s.ctrl rOne = 1) (hE : s.ctrl rE = e)
    (hinput : s.input = packedInput Q) (hbd : CtrlBounded s) :
    ∃ (steps : ℕ) (y : RamState n w), steps ≤ 15 ∧
      runStepsAt solverInstrAt steps s = y ∧ y.pc = 953 ∧
      y.st = RamStatus.running ∧
      y.data dCell = enc w (activeFormAt Q e he.le s(a, b)) ∧
      y.ctrl rAddr = triAddr n a.val b.val ∧
      loadAddrsAt solverInstrAt steps s = [triAddr n a.val b.val] ∧
      (∀ d : Fin 8, d ≠ dCell → y.data d = s.data d) ∧
      (∀ c : Fin 16, c ≠ rCond → c ≠ rHi → c ≠ rTmp → c ≠ rTmp2 →
        c ≠ rMid → c ≠ rAddr → y.ctrl c = s.ctrl c) ∧
      storeAddrsAt solverInstrAt steps s = [] ∧ y.input = s.input ∧
      y.output = s.output ∧ CtrlBounded y ∧
      (∀ q, q < steps →
        (runStepsAt solverInstrAt q s).st = RamStatus.running) ∧
      (∀ q, q < steps → (runStepsAt solverInstrAt q s).pc ≠ 71) ∧
      (∀ q, q < steps → (runStepsAt solverInstrAt q s).pc < 2048) ∧
      newtonEntriesAt solverInstrAt steps s = 0 := by
  obtain ⟨t,y,b,r,pc,st,v,a',l,fd,fc,s',i,o,c,h,lo,hi⟩ :=
    sharedLoad site936 hn hw he Q s hrun hpc ha hb hN hOne hE hinput hbd
  have ne : ∀ q, q < t → (runStepsAt solverInstrAt q s).pc ≠ 71 :=
    fun q hq => by have := lo q hq; omega
  exact ⟨t,y,b,r,pc,st,v,a',l,fd,fc,s',i,o,c,h,ne,fun q hq => by have := hi q hq; omega,
    newtonEntriesAt_eq_zero_of_pc_ne solverInstrAt t s ne⟩

theorem ramLoadActSuffixDjk_correct {n w e : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (he : e < w) (Q : FormalQuadraticForm n w) {a b : Fin n}
    (z : RamState n w)
    (hrun : z.st = RamStatus.running) (hpc : z.pc = 969)
    (hlo : z.ctrl rHi = a.val) (hhi : z.ctrl rAddr = b.val)
    (hle : a.val ≤ b.val)
    (hN : z.ctrl rN = n) (hOne : z.ctrl rOne = 1) (hE : z.ctrl rE = e)
    (hinput : z.input = packedInput Q) (hbd : CtrlBounded z) :
    ∃ y : RamState n w, runStepsAt solverInstrAt 9 z = y ∧ y.pc = 978 ∧
      y.st = RamStatus.running ∧
      y.data dCell = enc w (activeFormAt Q e he.le s(a, b)) ∧
      y.ctrl rAddr = triAddr n a.val b.val ∧
      loadAddrsAt solverInstrAt 9 z = [triAddr n a.val b.val] ∧
      (∀ d : Fin 8, d ≠ dCell → y.data d = z.data d) ∧
      (∀ c : Fin 16, c ≠ rHi → c ≠ rTmp → c ≠ rTmp2 → c ≠ rMid →
        c ≠ rAddr → c ≠ rCond → y.ctrl c = z.ctrl c) ∧
      storeAddrsAt solverInstrAt 9 z = [] ∧ y.input = z.input ∧
      y.output = z.output ∧ CtrlBounded y ∧
      (∀ q, q < 9 → (runStepsAt solverInstrAt q z).st = RamStatus.running) ∧
      (∀ q, q < 9 → (runStepsAt solverInstrAt q z).pc = 969 + q) := by
  exact sharedSuffix site962 hn hw he Q z hrun hpc hlo hhi hle hN hOne hE hinput hbd

theorem ramLoadActDjk_correct {n w e : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (he : e < w) (Q : FormalQuadraticForm n w) {a b : Fin n}
    (s : RamState n w)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 962)
    (ha : s.ctrl rI = a.val) (hb : s.ctrl rRowEnd = b.val)
    (hN : s.ctrl rN = n) (hOne : s.ctrl rOne = 1) (hE : s.ctrl rE = e)
    (hinput : s.input = packedInput Q) (hbd : CtrlBounded s) :
    ∃ (steps : ℕ) (y : RamState n w), steps ≤ 15 ∧
      runStepsAt solverInstrAt steps s = y ∧ y.pc = 979 ∧
      y.st = RamStatus.running ∧
      y.data dCell = enc w (activeFormAt Q e he.le s(a, b)) ∧
      y.ctrl rAddr = triAddr n a.val b.val ∧
      loadAddrsAt solverInstrAt steps s = [triAddr n a.val b.val] ∧
      (∀ d : Fin 8, d ≠ dCell → y.data d = s.data d) ∧
      (∀ c : Fin 16, c ≠ rCond → c ≠ rHi → c ≠ rTmp → c ≠ rTmp2 →
        c ≠ rMid → c ≠ rAddr → y.ctrl c = s.ctrl c) ∧
      storeAddrsAt solverInstrAt steps s = [] ∧ y.input = s.input ∧
      y.output = s.output ∧ CtrlBounded y ∧
      (∀ q, q < steps →
        (runStepsAt solverInstrAt q s).st = RamStatus.running) ∧
      (∀ q, q < steps → (runStepsAt solverInstrAt q s).pc ≠ 71) ∧
      (∀ q, q < steps → (runStepsAt solverInstrAt q s).pc < 2048) ∧
      newtonEntriesAt solverInstrAt steps s = 0 := by
  obtain ⟨t,y,b,r,pc,st,v,a',l,fd,fc,s',i,o,c,h,lo,hi⟩ :=
    sharedLoad site962 hn hw he Q s hrun hpc ha hb hN hOne hE hinput hbd
  have ne : ∀ q, q < t → (runStepsAt solverInstrAt q s).pc ≠ 71 :=
    fun q hq => by have := lo q hq; omega
  exact ⟨t,y,b,r,pc,st,v,a',l,fd,fc,s',i,o,c,h,ne,fun q hq => by have := hi q hq; omega,
    newtonEntriesAt_eq_zero_of_pc_ne solverInstrAt t s ne⟩

theorem ramLoadActSuffixPpOdd_correct {n w e : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (he : e < w) (Q : FormalQuadraticForm n w) {a b : Fin n}
    (z : RamState n w)
    (hrun : z.st = RamStatus.running) (hpc : z.pc = 1000)
    (hlo : z.ctrl rHi = a.val) (hhi : z.ctrl rAddr = b.val)
    (hle : a.val ≤ b.val)
    (hN : z.ctrl rN = n) (hOne : z.ctrl rOne = 1) (hE : z.ctrl rE = e)
    (hinput : z.input = packedInput Q) (hbd : CtrlBounded z) :
    ∃ y : RamState n w, runStepsAt solverInstrAt 9 z = y ∧ y.pc = 1009 ∧
      y.st = RamStatus.running ∧
      y.data dCell = enc w (activeFormAt Q e he.le s(a, b)) ∧
      y.ctrl rAddr = triAddr n a.val b.val ∧
      loadAddrsAt solverInstrAt 9 z = [triAddr n a.val b.val] ∧
      (∀ d : Fin 8, d ≠ dCell → y.data d = z.data d) ∧
      (∀ c : Fin 16, c ≠ rHi → c ≠ rTmp → c ≠ rTmp2 → c ≠ rMid →
        c ≠ rAddr → c ≠ rCond → y.ctrl c = z.ctrl c) ∧
      storeAddrsAt solverInstrAt 9 z = [] ∧ y.input = z.input ∧
      y.output = z.output ∧ CtrlBounded y ∧
      (∀ q, q < 9 → (runStepsAt solverInstrAt q z).st = RamStatus.running) ∧
      (∀ q, q < 9 → (runStepsAt solverInstrAt q z).pc = 1000 + q) := by
  exact sharedSuffix site993 hn hw he Q z hrun hpc hlo hhi hle hN hOne hE hinput hbd

theorem ramLoadActPpOdd_correct {n w e : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (he : e < w) (Q : FormalQuadraticForm n w) {a b : Fin n}
    (s : RamState n w)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 993)
    (ha : s.ctrl rI = a.val) (hb : s.ctrl rRowEnd = b.val)
    (hN : s.ctrl rN = n) (hOne : s.ctrl rOne = 1) (hE : s.ctrl rE = e)
    (hinput : s.input = packedInput Q) (hbd : CtrlBounded s) :
    ∃ (steps : ℕ) (y : RamState n w), steps ≤ 15 ∧
      runStepsAt solverInstrAt steps s = y ∧ y.pc = 1010 ∧
      y.st = RamStatus.running ∧
      y.data dCell = enc w (activeFormAt Q e he.le s(a, b)) ∧
      y.ctrl rAddr = triAddr n a.val b.val ∧
      loadAddrsAt solverInstrAt steps s = [triAddr n a.val b.val] ∧
      (∀ d : Fin 8, d ≠ dCell → y.data d = s.data d) ∧
      (∀ c : Fin 16, c ≠ rCond → c ≠ rHi → c ≠ rTmp → c ≠ rTmp2 →
        c ≠ rMid → c ≠ rAddr → y.ctrl c = s.ctrl c) ∧
      storeAddrsAt solverInstrAt steps s = [] ∧ y.input = s.input ∧
      y.output = s.output ∧ CtrlBounded y ∧
      (∀ q, q < steps →
        (runStepsAt solverInstrAt q s).st = RamStatus.running) ∧
      (∀ q, q < steps → (runStepsAt solverInstrAt q s).pc ≠ 71) ∧
      (∀ q, q < steps → (runStepsAt solverInstrAt q s).pc < 2048) ∧
      newtonEntriesAt solverInstrAt steps s = 0 := by
  obtain ⟨t,y,b,r,pc,st,v,a',l,fd,fc,s',i,o,c,h,lo,hi⟩ :=
    sharedLoad site993 hn hw he Q s hrun hpc ha hb hN hOne hE hinput hbd
  have ne : ∀ q, q < t → (runStepsAt solverInstrAt q s).pc ≠ 71 :=
    fun q hq => by have := lo q hq; omega
  exact ⟨t,y,b,r,pc,st,v,a',l,fd,fc,s',i,o,c,h,ne,fun q hq => by have := hi q hq; omega,
    newtonEntriesAt_eq_zero_of_pc_ne solverInstrAt t s ne⟩

theorem ramLoadActSuffixDikRe_correct {n w e : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (he : e < w) (Q : FormalQuadraticForm n w) {a b : Fin n}
    (z : RamState n w)
    (hrun : z.st = RamStatus.running) (hpc : z.pc = 1021)
    (hlo : z.ctrl rHi = a.val) (hhi : z.ctrl rAddr = b.val)
    (hle : a.val ≤ b.val)
    (hN : z.ctrl rN = n) (hOne : z.ctrl rOne = 1) (hE : z.ctrl rE = e)
    (hinput : z.input = packedInput Q) (hbd : CtrlBounded z) :
    ∃ y : RamState n w, runStepsAt solverInstrAt 9 z = y ∧ y.pc = 1030 ∧
      y.st = RamStatus.running ∧
      y.data dCell = enc w (activeFormAt Q e he.le s(a, b)) ∧
      y.ctrl rAddr = triAddr n a.val b.val ∧
      loadAddrsAt solverInstrAt 9 z = [triAddr n a.val b.val] ∧
      (∀ d : Fin 8, d ≠ dCell → y.data d = z.data d) ∧
      (∀ c : Fin 16, c ≠ rHi → c ≠ rTmp → c ≠ rTmp2 → c ≠ rMid →
        c ≠ rAddr → c ≠ rCond → y.ctrl c = z.ctrl c) ∧
      storeAddrsAt solverInstrAt 9 z = [] ∧ y.input = z.input ∧
      y.output = z.output ∧ CtrlBounded y ∧
      (∀ q, q < 9 → (runStepsAt solverInstrAt q z).st = RamStatus.running) ∧
      (∀ q, q < 9 → (runStepsAt solverInstrAt q z).pc = 1021 + q) := by
  exact sharedSuffix site1014 hn hw he Q z hrun hpc hlo hhi hle hN hOne hE hinput hbd

theorem ramLoadActDikRe_correct {n w e : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (he : e < w) (Q : FormalQuadraticForm n w) {a b : Fin n}
    (s : RamState n w)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 1014)
    (ha : s.ctrl rI = a.val) (hb : s.ctrl rRowEnd = b.val)
    (hN : s.ctrl rN = n) (hOne : s.ctrl rOne = 1) (hE : s.ctrl rE = e)
    (hinput : s.input = packedInput Q) (hbd : CtrlBounded s) :
    ∃ (steps : ℕ) (y : RamState n w), steps ≤ 15 ∧
      runStepsAt solverInstrAt steps s = y ∧ y.pc = 1031 ∧
      y.st = RamStatus.running ∧
      y.data dCell = enc w (activeFormAt Q e he.le s(a, b)) ∧
      y.ctrl rAddr = triAddr n a.val b.val ∧
      loadAddrsAt solverInstrAt steps s = [triAddr n a.val b.val] ∧
      (∀ d : Fin 8, d ≠ dCell → y.data d = s.data d) ∧
      (∀ c : Fin 16, c ≠ rCond → c ≠ rHi → c ≠ rTmp → c ≠ rTmp2 →
        c ≠ rMid → c ≠ rAddr → y.ctrl c = s.ctrl c) ∧
      storeAddrsAt solverInstrAt steps s = [] ∧ y.input = s.input ∧
      y.output = s.output ∧ CtrlBounded y ∧
      (∀ q, q < steps →
        (runStepsAt solverInstrAt q s).st = RamStatus.running) ∧
      (∀ q, q < steps → (runStepsAt solverInstrAt q s).pc ≠ 71) ∧
      (∀ q, q < steps → (runStepsAt solverInstrAt q s).pc < 2048) ∧
      newtonEntriesAt solverInstrAt steps s = 0 := by
  obtain ⟨t,y,b,r,pc,st,v,a',l,fd,fc,s',i,o,c,h,lo,hi⟩ :=
    sharedLoad site1014 hn hw he Q s hrun hpc ha hb hN hOne hE hinput hbd
  have ne : ∀ q, q < t → (runStepsAt solverInstrAt q s).pc ≠ 71 :=
    fun q hq => by have := lo q hq; omega
  exact ⟨t,y,b,r,pc,st,v,a',l,fd,fc,s',i,o,c,h,ne,fun q hq => by have := hi q hq; omega,
    newtonEntriesAt_eq_zero_of_pc_ne solverInstrAt t s ne⟩

theorem ramLoadActSuffixPpRes1_correct {n w e : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (he : e < w) (Q : FormalQuadraticForm n w) {a b : Fin n}
    (z : RamState n w)
    (hrun : z.st = RamStatus.running) (hpc : z.pc = 1049)
    (hlo : z.ctrl rHi = a.val) (hhi : z.ctrl rAddr = b.val)
    (hle : a.val ≤ b.val)
    (hN : z.ctrl rN = n) (hOne : z.ctrl rOne = 1) (hE : z.ctrl rE = e)
    (hinput : z.input = packedInput Q) (hbd : CtrlBounded z) :
    ∃ y : RamState n w, runStepsAt solverInstrAt 9 z = y ∧ y.pc = 1058 ∧
      y.st = RamStatus.running ∧
      y.data dCell = enc w (activeFormAt Q e he.le s(a, b)) ∧
      y.ctrl rAddr = triAddr n a.val b.val ∧
      loadAddrsAt solverInstrAt 9 z = [triAddr n a.val b.val] ∧
      (∀ d : Fin 8, d ≠ dCell → y.data d = z.data d) ∧
      (∀ c : Fin 16, c ≠ rHi → c ≠ rTmp → c ≠ rTmp2 → c ≠ rMid →
        c ≠ rAddr → c ≠ rCond → y.ctrl c = z.ctrl c) ∧
      storeAddrsAt solverInstrAt 9 z = [] ∧ y.input = z.input ∧
      y.output = z.output ∧ CtrlBounded y ∧
      (∀ q, q < 9 → (runStepsAt solverInstrAt q z).st = RamStatus.running) ∧
      (∀ q, q < 9 → (runStepsAt solverInstrAt q z).pc = 1049 + q) := by
  exact sharedSuffix site1042 hn hw he Q z hrun hpc hlo hhi hle hN hOne hE hinput hbd

theorem ramLoadActPpRes1_correct {n w e : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (he : e < w) (Q : FormalQuadraticForm n w) {a b : Fin n}
    (s : RamState n w)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 1042)
    (ha : s.ctrl rI = a.val) (hb : s.ctrl rRowEnd = b.val)
    (hN : s.ctrl rN = n) (hOne : s.ctrl rOne = 1) (hE : s.ctrl rE = e)
    (hinput : s.input = packedInput Q) (hbd : CtrlBounded s) :
    ∃ (steps : ℕ) (y : RamState n w), steps ≤ 15 ∧
      runStepsAt solverInstrAt steps s = y ∧ y.pc = 1059 ∧
      y.st = RamStatus.running ∧
      y.data dCell = enc w (activeFormAt Q e he.le s(a, b)) ∧
      y.ctrl rAddr = triAddr n a.val b.val ∧
      loadAddrsAt solverInstrAt steps s = [triAddr n a.val b.val] ∧
      (∀ d : Fin 8, d ≠ dCell → y.data d = s.data d) ∧
      (∀ c : Fin 16, c ≠ rCond → c ≠ rHi → c ≠ rTmp → c ≠ rTmp2 →
        c ≠ rMid → c ≠ rAddr → y.ctrl c = s.ctrl c) ∧
      storeAddrsAt solverInstrAt steps s = [] ∧ y.input = s.input ∧
      y.output = s.output ∧ CtrlBounded y ∧
      (∀ q, q < steps →
        (runStepsAt solverInstrAt q s).st = RamStatus.running) ∧
      (∀ q, q < steps → (runStepsAt solverInstrAt q s).pc ≠ 71) ∧
      (∀ q, q < steps → (runStepsAt solverInstrAt q s).pc < 2048) ∧
      newtonEntriesAt solverInstrAt steps s = 0 := by
  obtain ⟨t,y,b,r,pc,st,v,a',l,fd,fc,s',i,o,c,h,lo,hi⟩ :=
    sharedLoad site1042 hn hw he Q s hrun hpc ha hb hN hOne hE hinput hbd
  have ne : ∀ q, q < t → (runStepsAt solverInstrAt q s).pc ≠ 71 :=
    fun q hq => by have := lo q hq; omega
  exact ⟨t,y,b,r,pc,st,v,a',l,fd,fc,s',i,o,c,h,ne,fun q hq => by have := hi q hq; omega,
    newtonEntriesAt_eq_zero_of_pc_ne solverInstrAt t s ne⟩

theorem ramLoadActSuffixPaa_correct {n w e : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (he : e < w) (Q : FormalQuadraticForm n w) {a b : Fin n}
    (z : RamState n w)
    (hrun : z.st = RamStatus.running) (hpc : z.pc = 1069)
    (hlo : z.ctrl rHi = a.val) (hhi : z.ctrl rAddr = b.val)
    (hle : a.val ≤ b.val)
    (hN : z.ctrl rN = n) (hOne : z.ctrl rOne = 1) (hE : z.ctrl rE = e)
    (hinput : z.input = packedInput Q) (hbd : CtrlBounded z) :
    ∃ y : RamState n w, runStepsAt solverInstrAt 9 z = y ∧ y.pc = 1078 ∧
      y.st = RamStatus.running ∧
      y.data dCell = enc w (activeFormAt Q e he.le s(a, b)) ∧
      y.ctrl rAddr = triAddr n a.val b.val ∧
      loadAddrsAt solverInstrAt 9 z = [triAddr n a.val b.val] ∧
      (∀ d : Fin 8, d ≠ dCell → y.data d = z.data d) ∧
      (∀ c : Fin 16, c ≠ rHi → c ≠ rTmp → c ≠ rTmp2 → c ≠ rMid →
        c ≠ rAddr → c ≠ rCond → y.ctrl c = z.ctrl c) ∧
      storeAddrsAt solverInstrAt 9 z = [] ∧ y.input = z.input ∧
      y.output = z.output ∧ CtrlBounded y ∧
      (∀ q, q < 9 → (runStepsAt solverInstrAt q z).st = RamStatus.running) ∧
      (∀ q, q < 9 → (runStepsAt solverInstrAt q z).pc = 1069 + q) := by
  exact sharedSuffix site1062 hn hw he Q z hrun hpc hlo hhi hle hN hOne hE hinput hbd

theorem ramLoadActPaa_correct {n w e : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (he : e < w) (Q : FormalQuadraticForm n w) {a b : Fin n}
    (s : RamState n w)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 1062)
    (ha : s.ctrl rI = a.val) (hb : s.ctrl rRowEnd = b.val)
    (hN : s.ctrl rN = n) (hOne : s.ctrl rOne = 1) (hE : s.ctrl rE = e)
    (hinput : s.input = packedInput Q) (hbd : CtrlBounded s) :
    ∃ (steps : ℕ) (y : RamState n w), steps ≤ 15 ∧
      runStepsAt solverInstrAt steps s = y ∧ y.pc = 1079 ∧
      y.st = RamStatus.running ∧
      y.data dCell = enc w (activeFormAt Q e he.le s(a, b)) ∧
      y.ctrl rAddr = triAddr n a.val b.val ∧
      loadAddrsAt solverInstrAt steps s = [triAddr n a.val b.val] ∧
      (∀ d : Fin 8, d ≠ dCell → y.data d = s.data d) ∧
      (∀ c : Fin 16, c ≠ rCond → c ≠ rHi → c ≠ rTmp → c ≠ rTmp2 →
        c ≠ rMid → c ≠ rAddr → y.ctrl c = s.ctrl c) ∧
      storeAddrsAt solverInstrAt steps s = [] ∧ y.input = s.input ∧
      y.output = s.output ∧ CtrlBounded y ∧
      (∀ q, q < steps →
        (runStepsAt solverInstrAt q s).st = RamStatus.running) ∧
      (∀ q, q < steps → (runStepsAt solverInstrAt q s).pc ≠ 71) ∧
      (∀ q, q < steps → (runStepsAt solverInstrAt q s).pc < 2048) ∧
      newtonEntriesAt solverInstrAt steps s = 0 := by
  obtain ⟨t,y,b,r,pc,st,v,a',l,fd,fc,s',i,o,c,h,lo,hi⟩ :=
    sharedLoad site1062 hn hw he Q s hrun hpc ha hb hN hOne hE hinput hbd
  have ne : ∀ q, q < t → (runStepsAt solverInstrAt q s).pc ≠ 71 :=
    fun q hq => by have := lo q hq; omega
  exact ⟨t,y,b,r,pc,st,v,a',l,fd,fc,s',i,o,c,h,ne,fun q hq => by have := hi q hq; omega,
    newtonEntriesAt_eq_zero_of_pc_ne solverInstrAt t s ne⟩

theorem ramLoadActSuffixPpGen_correct {n w e : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (he : e < w) (Q : FormalQuadraticForm n w) {a b : Fin n}
    (z : RamState n w)
    (hrun : z.st = RamStatus.running) (hpc : z.pc = 1118)
    (hlo : z.ctrl rHi = a.val) (hhi : z.ctrl rAddr = b.val)
    (hle : a.val ≤ b.val)
    (hN : z.ctrl rN = n) (hOne : z.ctrl rOne = 1) (hE : z.ctrl rE = e)
    (hinput : z.input = packedInput Q) (hbd : CtrlBounded z) :
    ∃ y : RamState n w, runStepsAt solverInstrAt 9 z = y ∧ y.pc = 1127 ∧
      y.st = RamStatus.running ∧
      y.data dCell = enc w (activeFormAt Q e he.le s(a, b)) ∧
      y.ctrl rAddr = triAddr n a.val b.val ∧
      loadAddrsAt solverInstrAt 9 z = [triAddr n a.val b.val] ∧
      (∀ d : Fin 8, d ≠ dCell → y.data d = z.data d) ∧
      (∀ c : Fin 16, c ≠ rHi → c ≠ rTmp → c ≠ rTmp2 → c ≠ rMid →
        c ≠ rAddr → c ≠ rCond → y.ctrl c = z.ctrl c) ∧
      storeAddrsAt solverInstrAt 9 z = [] ∧ y.input = z.input ∧
      y.output = z.output ∧ CtrlBounded y ∧
      (∀ q, q < 9 → (runStepsAt solverInstrAt q z).st = RamStatus.running) ∧
      (∀ q, q < 9 → (runStepsAt solverInstrAt q z).pc = 1118 + q) := by
  exact sharedSuffix site1111 hn hw he Q z hrun hpc hlo hhi hle hN hOne hE hinput hbd

theorem ramLoadActPpGen_correct {n w e : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (he : e < w) (Q : FormalQuadraticForm n w) {a b : Fin n}
    (s : RamState n w)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 1111)
    (ha : s.ctrl rI = a.val) (hb : s.ctrl rRowEnd = b.val)
    (hN : s.ctrl rN = n) (hOne : s.ctrl rOne = 1) (hE : s.ctrl rE = e)
    (hinput : s.input = packedInput Q) (hbd : CtrlBounded s) :
    ∃ (steps : ℕ) (y : RamState n w), steps ≤ 15 ∧
      runStepsAt solverInstrAt steps s = y ∧ y.pc = 1128 ∧
      y.st = RamStatus.running ∧
      y.data dCell = enc w (activeFormAt Q e he.le s(a, b)) ∧
      y.ctrl rAddr = triAddr n a.val b.val ∧
      loadAddrsAt solverInstrAt steps s = [triAddr n a.val b.val] ∧
      (∀ d : Fin 8, d ≠ dCell → y.data d = s.data d) ∧
      (∀ c : Fin 16, c ≠ rCond → c ≠ rHi → c ≠ rTmp → c ≠ rTmp2 →
        c ≠ rMid → c ≠ rAddr → y.ctrl c = s.ctrl c) ∧
      storeAddrsAt solverInstrAt steps s = [] ∧ y.input = s.input ∧
      y.output = s.output ∧ CtrlBounded y ∧
      (∀ q, q < steps →
        (runStepsAt solverInstrAt q s).st = RamStatus.running) ∧
      (∀ q, q < steps → (runStepsAt solverInstrAt q s).pc ≠ 71) ∧
      (∀ q, q < steps → (runStepsAt solverInstrAt q s).pc < 2048) ∧
      newtonEntriesAt solverInstrAt steps s = 0 := by
  obtain ⟨t,y,b,r,pc,st,v,a',l,fd,fc,s',i,o,c,h,lo,hi⟩ :=
    sharedLoad site1111 hn hw he Q s hrun hpc ha hb hN hOne hE hinput hbd
  have ne : ∀ q, q < t → (runStepsAt solverInstrAt q s).pc ≠ 71 :=
    fun q hq => by have := lo q hq; omega
  exact ⟨t,y,b,r,pc,st,v,a',l,fd,fc,s',i,o,c,h,ne,fun q hq => by have := hi q hq; omega,
    newtonEntriesAt_eq_zero_of_pc_ne solverInstrAt t s ne⟩

theorem ramLoadActSuffixPab_correct {n w e : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (he : e < w) (Q : FormalQuadraticForm n w) {a b : Fin n}
    (z : RamState n w)
    (hrun : z.st = RamStatus.running) (hpc : z.pc = 1138)
    (hlo : z.ctrl rHi = a.val) (hhi : z.ctrl rAddr = b.val)
    (hle : a.val ≤ b.val)
    (hN : z.ctrl rN = n) (hOne : z.ctrl rOne = 1) (hE : z.ctrl rE = e)
    (hinput : z.input = packedInput Q) (hbd : CtrlBounded z) :
    ∃ y : RamState n w, runStepsAt solverInstrAt 9 z = y ∧ y.pc = 1147 ∧
      y.st = RamStatus.running ∧
      y.data dCell = enc w (activeFormAt Q e he.le s(a, b)) ∧
      y.ctrl rAddr = triAddr n a.val b.val ∧
      loadAddrsAt solverInstrAt 9 z = [triAddr n a.val b.val] ∧
      (∀ d : Fin 8, d ≠ dCell → y.data d = z.data d) ∧
      (∀ c : Fin 16, c ≠ rHi → c ≠ rTmp → c ≠ rTmp2 → c ≠ rMid →
        c ≠ rAddr → c ≠ rCond → y.ctrl c = z.ctrl c) ∧
      storeAddrsAt solverInstrAt 9 z = [] ∧ y.input = z.input ∧
      y.output = z.output ∧ CtrlBounded y ∧
      (∀ q, q < 9 → (runStepsAt solverInstrAt q z).st = RamStatus.running) ∧
      (∀ q, q < 9 → (runStepsAt solverInstrAt q z).pc = 1138 + q) := by
  exact sharedSuffix site1131 hn hw he Q z hrun hpc hlo hhi hle hN hOne hE hinput hbd

theorem ramLoadActPab_correct {n w e : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (he : e < w) (Q : FormalQuadraticForm n w) {a b : Fin n}
    (s : RamState n w)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 1131)
    (ha : s.ctrl rI = a.val) (hb : s.ctrl rRowEnd = b.val)
    (hN : s.ctrl rN = n) (hOne : s.ctrl rOne = 1) (hE : s.ctrl rE = e)
    (hinput : s.input = packedInput Q) (hbd : CtrlBounded s) :
    ∃ (steps : ℕ) (y : RamState n w), steps ≤ 15 ∧
      runStepsAt solverInstrAt steps s = y ∧ y.pc = 1148 ∧
      y.st = RamStatus.running ∧
      y.data dCell = enc w (activeFormAt Q e he.le s(a, b)) ∧
      y.ctrl rAddr = triAddr n a.val b.val ∧
      loadAddrsAt solverInstrAt steps s = [triAddr n a.val b.val] ∧
      (∀ d : Fin 8, d ≠ dCell → y.data d = s.data d) ∧
      (∀ c : Fin 16, c ≠ rCond → c ≠ rHi → c ≠ rTmp → c ≠ rTmp2 →
        c ≠ rMid → c ≠ rAddr → y.ctrl c = s.ctrl c) ∧
      storeAddrsAt solverInstrAt steps s = [] ∧ y.input = s.input ∧
      y.output = s.output ∧ CtrlBounded y ∧
      (∀ q, q < steps →
        (runStepsAt solverInstrAt q s).st = RamStatus.running) ∧
      (∀ q, q < steps → (runStepsAt solverInstrAt q s).pc ≠ 71) ∧
      (∀ q, q < steps → (runStepsAt solverInstrAt q s).pc < 2048) ∧
      newtonEntriesAt solverInstrAt steps s = 0 := by
  obtain ⟨t,y,b,r,pc,st,v,a',l,fd,fc,s',i,o,c,h,lo,hi⟩ :=
    sharedLoad site1131 hn hw he Q s hrun hpc ha hb hN hOne hE hinput hbd
  have ne : ∀ q, q < t → (runStepsAt solverInstrAt q s).pc ≠ 71 :=
    fun q hq => by have := lo q hq; omega
  exact ⟨t,y,b,r,pc,st,v,a',l,fd,fc,s',i,o,c,h,ne,fun q hq => by have := hi q hq; omega,
    newtonEntriesAt_eq_zero_of_pc_ne solverInstrAt t s ne⟩

theorem ramLoadActSuffixCtr_correct {n w e : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (he : e < w) (Q : FormalQuadraticForm n w) {a b : Fin n}
    (z : RamState n w)
    (hrun : z.st = RamStatus.running) (hpc : z.pc = 1214)
    (hlo : z.ctrl rHi = a.val) (hhi : z.ctrl rAddr = b.val)
    (hle : a.val ≤ b.val)
    (hN : z.ctrl rN = n) (hOne : z.ctrl rOne = 1) (hE : z.ctrl rE = e)
    (hinput : z.input = packedInput Q) (hbd : CtrlBounded z) :
    ∃ y : RamState n w, runStepsAt solverInstrAt 9 z = y ∧ y.pc = 1223 ∧
      y.st = RamStatus.running ∧
      y.data dCell = enc w (activeFormAt Q e he.le s(a, b)) ∧
      y.ctrl rAddr = triAddr n a.val b.val ∧
      loadAddrsAt solverInstrAt 9 z = [triAddr n a.val b.val] ∧
      (∀ d : Fin 8, d ≠ dCell → y.data d = z.data d) ∧
      (∀ c : Fin 16, c ≠ rHi → c ≠ rTmp → c ≠ rTmp2 → c ≠ rMid →
        c ≠ rAddr → c ≠ rCond → y.ctrl c = z.ctrl c) ∧
      storeAddrsAt solverInstrAt 9 z = [] ∧ y.input = z.input ∧
      y.output = z.output ∧ CtrlBounded y ∧
      (∀ q, q < 9 → (runStepsAt solverInstrAt q z).st = RamStatus.running) ∧
      (∀ q, q < 9 → (runStepsAt solverInstrAt q z).pc = 1214 + q) := by
  exact sharedSuffix site1207 hn hw he Q z hrun hpc hlo hhi hle hN hOne hE hinput hbd

theorem ramLoadActCtr_correct_withPc {n w e : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (he : e < w) (Q : FormalQuadraticForm n w) {a b : Fin n}
    (s : RamState n w)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 1207)
    (ha : s.ctrl rI = a.val) (hb : s.ctrl rRowEnd = b.val)
    (hN : s.ctrl rN = n) (hOne : s.ctrl rOne = 1) (hE : s.ctrl rE = e)
    (hinput : s.input = packedInput Q) (hbd : CtrlBounded s) :
    ∃ (steps : ℕ) (y : RamState n w), steps ≤ 15 ∧
      runStepsAt solverInstrAt steps s = y ∧ y.pc = 1224 ∧
      y.st = RamStatus.running ∧
      y.data dCell = enc w (activeFormAt Q e he.le s(a, b)) ∧
      y.ctrl rAddr = triAddr n a.val b.val ∧
      loadAddrsAt solverInstrAt steps s = [triAddr n a.val b.val] ∧
      (∀ d : Fin 8, d ≠ dCell → y.data d = s.data d) ∧
      (∀ c : Fin 16, c ≠ rCond → c ≠ rHi → c ≠ rTmp → c ≠ rTmp2 →
        c ≠ rMid → c ≠ rAddr → y.ctrl c = s.ctrl c) ∧
      storeAddrsAt solverInstrAt steps s = [] ∧ y.input = s.input ∧
      y.output = s.output ∧ CtrlBounded y ∧
      (∀ q, q < steps →
        (runStepsAt solverInstrAt q s).st = RamStatus.running) ∧
      (∀ q, q < steps → (runStepsAt solverInstrAt q s).pc ≠ 71) ∧
      (∀ q, q < steps → (runStepsAt solverInstrAt q s).pc < 2048) ∧
      newtonEntriesAt solverInstrAt steps s = 0 ∧
      (∀ q, q < steps → (runStepsAt solverInstrAt q s).pc ≠ 896) ∧
      (∀ q, q < steps → (runStepsAt solverInstrAt q s).pc ≠ 918) := by
  obtain ⟨t,y,b,r,pc,st,v,a',l,fd,fc,s',i,o,c,h,lo,hi⟩ :=
    sharedLoad site1207 hn hw he Q s hrun hpc ha hb hN hOne hE hinput hbd
  have ne : ∀ q, q < t → (runStepsAt solverInstrAt q s).pc ≠ 71 :=
    fun q hq => by have := lo q hq; omega
  exact ⟨t,y,b,r,pc,st,v,a',l,fd,fc,s',i,o,c,h,ne,fun q hq => by have := hi q hq; omega,
    newtonEntriesAt_eq_zero_of_pc_ne solverInstrAt t s ne,
    fun q hq => by have := lo q hq; omega, fun q hq => by have := lo q hq; omega⟩

theorem ramLoadActCtr_correct {n w e : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (he : e < w) (Q : FormalQuadraticForm n w) {a b : Fin n}
    (s : RamState n w)
    (hrun : s.st = RamStatus.running) (hpc : s.pc = 1207)
    (ha : s.ctrl rI = a.val) (hb : s.ctrl rRowEnd = b.val)
    (hN : s.ctrl rN = n) (hOne : s.ctrl rOne = 1) (hE : s.ctrl rE = e)
    (hinput : s.input = packedInput Q) (hbd : CtrlBounded s) :
    ∃ (steps : ℕ) (y : RamState n w), steps ≤ 15 ∧
      runStepsAt solverInstrAt steps s = y ∧ y.pc = 1224 ∧
      y.st = RamStatus.running ∧
      y.data dCell = enc w (activeFormAt Q e he.le s(a, b)) ∧
      y.ctrl rAddr = triAddr n a.val b.val ∧
      loadAddrsAt solverInstrAt steps s = [triAddr n a.val b.val] ∧
      (∀ d : Fin 8, d ≠ dCell → y.data d = s.data d) ∧
      (∀ c : Fin 16, c ≠ rCond → c ≠ rHi → c ≠ rTmp → c ≠ rTmp2 →
        c ≠ rMid → c ≠ rAddr → y.ctrl c = s.ctrl c) ∧
      storeAddrsAt solverInstrAt steps s = [] ∧ y.input = s.input ∧
      y.output = s.output ∧ CtrlBounded y ∧
      (∀ q, q < steps →
        (runStepsAt solverInstrAt q s).st = RamStatus.running) ∧
      (∀ q, q < steps → (runStepsAt solverInstrAt q s).pc ≠ 71) ∧
      (∀ q, q < steps → (runStepsAt solverInstrAt q s).pc < 2048) ∧
      newtonEntriesAt solverInstrAt steps s = 0 := by
  obtain ⟨t,y,b,r,pc,st,v,a',l,fd,fc,s',i,o,c,h,lo,hi⟩ :=
    sharedLoad site1207 hn hw he Q s hrun hpc ha hb hN hOne hE hinput hbd
  have ne : ∀ q, q < t → (runStepsAt solverInstrAt q s).pc ≠ 71 :=
    fun q hq => by have := lo q hq; omega
  exact ⟨t,y,b,r,pc,st,v,a',l,fd,fc,s',i,o,c,h,ne,fun q hq => by have := hi q hq; omega,
    newtonEntriesAt_eq_zero_of_pc_ne solverInstrAt t s ne⟩

end Dyadic.RankOne
