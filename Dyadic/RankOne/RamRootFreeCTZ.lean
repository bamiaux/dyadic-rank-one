module

public import Dyadic.RankOne.RamRootFreeLoops

@[expose] public section

namespace Dyadic.RamRootFree
open Dyadic.RankOne
variable {n w : ℕ}


/-- The scan pivot, two widths, original shift, scalar and OR are live. -/
def Frame (x y : RamState n w) : Prop :=
  y.ctrl 0 = x.ctrl 0 ∧ y.ctrl 1 = x.ctrl 1 ∧ y.ctrl 2 = x.ctrl 2 ∧
  y.ctrl 5 = x.ctrl 5 ∧ y.ctrl 13 = x.ctrl 13 ∧ y.ctrl 14 = x.ctrl 14 ∧
  y.data 3 = x.data 3 ∧ y.data 7 = x.data 7

theorem Frame.trans {x y z : RamState n w} (a : Frame x y) (bc : Frame y z) : Frame x z := by
  obtain ⟨a,b,c,d,e,f,g,h⟩ := a
  obtain ⟨i,j,k,l,m,o,p,q⟩ := bc
  exact ⟨i.trans a,j.trans b,k.trans c,l.trans d,m.trans e,o.trans f,p.trans g,q.trans h⟩

set_option maxRecDepth 4096 in
private theorem block348 :
    prog 348 = .subC 9 8 7 ∧
    prog 349 = .cmpLTC 12 2 9 ∧
    prog 350 = .jumpIfC 12 359 := by decide
set_option maxRecDepth 4096 in
private theorem block359 :
    prog 359 = .shrC 9 9 2 ∧
    prog 360 = .addC 10 7 9 ∧
    prog 361 = .shrD 0 7 10 ∧
    prog 362 = .shlD 0 0 10 ∧
    prog 363 = .eqD 12 0 7 ∧
    prog 364 = .jumpIfC 12 367 ∧
    prog 365 = .movC 8 10 ∧
    prog 366 = .jump 348 ∧
    prog 367 = .movC 7 10 ∧
    prog 368 = .jump 348 := by decide

theorem bisect (x : RamState n w) (hp : x.pc = 348) (hs : x.st = .running)
    (ho : x.ctrl 2 = 1) (lo hi : ℕ) (hl : x.ctrl 7 = lo) (hh : x.ctrl 8 = hi)
    (hw : hi ≤ w) (gap : lo+2 ≤ hi) :
    let mid := lo + (hi-lo)/2
    let y := runStepsAt prog 11 x
    Segment x y 11 0 ∧ y.pc = 348 ∧ y.st = .running ∧ Frame x y ∧
      (if lowBitsZero (x.data 7).toNat mid then y.ctrl 7 = mid ∧ y.ctrl 8 = hi
       else y.ctrl 7 = lo ∧ y.ctrl 8 = mid) := by
  have hm := (ctz_midpoint_bounds lo hi gap).2.1
  have mb : lo+(hi-lo)/2 < ctrlBound n w := lt_trans (hm.trans_le hw) (w_lt_ctrlBound n w)
  have mw := hm.trans_le hw
  have gt : 1 < hi-lo := by omega
  have le : lo ≤ hi := by omega
  obtain ⟨a,b,c⟩ := block348
  obtain ⟨d,e,f,g,h,i,j,k,l,m⟩ := block359
  suffices q : let mid := lo + (hi-lo)/2
               let y := runStepsAt prog 11 x
               loadAddrsAt prog 11 x = [] ∧ y.pc = 348 ∧ y.st = .running ∧ Frame x y ∧
                 (if lowBitsZero (x.data 7).toNat mid then y.ctrl 7 = mid ∧ y.ctrl 8 = hi
                  else y.ctrl 7 = lo ∧ y.ctrl 8 = mid) by
    exact ⟨Segment.of_running _ _ _ q.2.2.1 (by rw [q.1]; exact le_rfl),q.2⟩
  by_cases test : lowBitsZero (x.data 7).toNat (lo+(hi-lo)/2) = true <;>
    simp +decide only [runStepsAt, loadAddrsAt, stepAt, ramNextPc, hp, hs, Nat.reduceAdd,
      Function.update_apply, ↓reduceIte, a,b,c,d,e,f,g,h,i,j,k,l,m,ho,hl,hh,le,gt,
      Nat.shiftRight_eq_div_pow, Nat.reducePow,mb,mw,RamCTZ.bitVec_lowBits_eq,
      test,Frame,true_and,List.nil_append]

def Search (x : RamState n w) (k : ℕ) (y : RamState n w) : Prop :=
  y.pc = 348 ∧ y.st = .running ∧ Frame x y ∧
  y.ctrl 7 ≤ (x.data 7).toNat.factorization 2 ∧
  (x.data 7).toNat.factorization 2 < y.ctrl 8 ∧
  y.ctrl 8 ≤ w ∧ y.ctrl 8 - y.ctrl 7 ≤ 2^k

theorem search_correct (x : RamState n w) (ho : x.ctrl 2 = 1)
    (hne : (x.data 7).toNat ≠ 0) (k : ℕ) (start : RamState n w)
    (init : Search x k start) :
    ∃ t y, Segment start y t 0 ∧ t ≤ k*11+3 ∧ y.pc = 351 ∧ y.st = .running ∧
      Frame x y ∧ y.ctrl 7 = (x.data 7).toNat.factorization 2 := by
  let done := fun y : RamState n w => y.pc = 351 ∧ y.st = .running ∧
    Frame x y ∧ y.ctrl 7 = (x.data 7).toNat.factorization 2
  suffices body : ∀ i z, Search x i z →
      (∃ t y, Segment z y t 0 ∧ t ≤ 3 ∧ done y) ∨
      (∃ j t y, j < i ∧ Segment z y t 0 ∧ t ≤ 11 ∧ Search x j y) by
    simpa only [Nat.mul_zero,zero_add] using boundedLoop (Search x) done 11 0 3 0 body k start init
  rintro i z ⟨hp,hs,fr,hl,hh,hw,hlen⟩
  have one := fr.2.2.1.trans ho
  by_cases gap : z.ctrl 7 + 2 ≤ z.ctrl 8
  · right
    cases i with
    | zero => simp only [pow_zero] at hlen; omega
    | succ i =>
      rw [pow_succ] at hlen
      obtain ⟨seg,p,s,f,test⟩ := bisect z hp hs one _ _ rfl rfl hw gap
      refine ⟨i,11,_,Nat.lt_succ_self _,seg,le_rfl,p,s,fr.trans f,?_⟩
      have inv := ctz_midpoint_invariant _ _ _ hne hl hh gap
      obtain ⟨_,lt,lo,hi⟩ := ctz_midpoint_bounds _ _ gap
      have data := fr.2.2.2.2.2.2.2
      rw [data] at test
      generalize runStepsAt prog 11 z = y at *
      dsimp only at inv
      split at test <;> rename_i h <;> simp [h] at inv <;>
        rw [test.1,test.2] <;> omega
  · left
    have le : z.ctrl 7 ≤ z.ctrl 8 := by omega
    have notgt : ¬ 1 < z.ctrl 8 - z.ctrl 7 := by omega
    obtain ⟨a,b,c⟩ := block348
    have q : let y := runStepsAt prog 3 z
             loadAddrsAt prog 3 z = [] ∧ y.pc = 351 ∧ y.st = .running ∧
               Frame z y ∧ y.ctrl 7 = z.ctrl 7 := by
      simp +decide only [runStepsAt, loadAddrsAt, stepAt, ramNextPc, hp, hs, Nat.reduceAdd,
        Function.update_apply, ↓reduceIte, a,b,c,one,le,notgt,Frame,true_and,List.nil_append]
    obtain ⟨load,p,s,f,v⟩ := q
    exact ⟨3,_,Segment.of_running _ _ _ s (by rw [load]; exact le_rfl),le_rfl,
      p,s,fr.trans f,v.trans (by omega)⟩
set_option maxRecDepth 4096 in
private theorem block343 :
    prog 343 = .constD 0 0 ∧
    prog 344 = .eqD 12 7 0 ∧
    prog 345 = .jumpIfC 12 41 ∧
    prog 346 = .constC 7 0 ∧
    prog 347 = .movC 8 14 := by decide
set_option maxRecDepth 4096 in
private theorem block351 :
    prog 351 = .movC 15 7 ∧
    prog 352 = .shrC 9 7 2 ∧
    prog 353 = .addC 9 9 9 ∧
    prog 354 = .cmpLTC 12 9 7 ∧
    prog 355 = .jumpIfC 12 42 ∧
    prog 356 = .subC 14 14 15 ∧
    prog 357 = .addC 11 13 15 ∧
    prog 358 = .jump 369 := by decide

theorem startSearch (x : RamState n w) (hp : x.pc = 343) (hs : x.st = .running) :
    let zero := x.data 7 = BitVec.ofNat w 0
    let t := if zero then 3 else 5
    let y := runStepsAt prog t x
    Segment x y t 0 ∧ y.st = .running ∧ Frame x y ∧
      (if zero then y.pc = 41 else y.pc = 348 ∧ y.ctrl 7 = 0 ∧ y.ctrl 8 = x.ctrl 14) := by
  obtain ⟨a,b,c,d,e⟩ := block343
  have pos := ctrlBound_pos n w
  by_cases z : x.data 7 = BitVec.ofNat w 0
  · simp only [z, ↓reduceIte]
    refine ⟨Segment.of_running _ _ _ ?_ ?_,?_⟩ <;>
      simp +decide [stepAt,runStepsAt,loadAddrsAt,hp,hs,a,b,c,ramNextPc,
        z,Frame]
  · simp only [z, ↓reduceIte]
    refine ⟨Segment.of_running _ _ _ ?_ ?_,?_⟩ <;>
      simp +decide [stepAt,runStepsAt,loadAddrsAt,hp,hs,a,b,c,d,e,ramNextPc,
        z,Frame,pos]

theorem endSearch (x : RamState n w) (hp : x.pc = 351) (hs : x.st = .running)
    (ho : x.ctrl 2 = 1) (hm : x.ctrl 13 + x.ctrl 14 ≤ w) (hd : x.ctrl 7 < x.ctrl 14) :
    let odd := x.ctrl 7 % 2 = 1
    let t := if odd then 5 else 8
    let y := runStepsAt prog t x
    Segment x y t 0 ∧ y.st = .running ∧ y.ctrl 15 = x.ctrl 7 ∧
    y.ctrl 0 = x.ctrl 0 ∧ y.ctrl 1 = x.ctrl 1 ∧ y.ctrl 2 = 1 ∧
    y.ctrl 5 = x.ctrl 5 ∧ y.ctrl 13 = x.ctrl 13 ∧ y.data 3 = x.data 3 ∧
    (if odd then y.pc = 42 else y.pc = 369 ∧ y.ctrl 14 = x.ctrl 14 - x.ctrl 7 ∧
      y.ctrl 11 = x.ctrl 13 + x.ctrl 7) := by
  obtain ⟨a,b,c,d,e,f,g,h⟩ := block351
  have bound := w_lt_ctrlBound n w
  have b1 : x.ctrl 7 / 2 + x.ctrl 7 / 2 < ctrlBound n w := by omega
  have b2 : x.ctrl 13 + x.ctrl 7 < ctrlBound n w := by omega
  have parity : x.ctrl 7 / 2 + x.ctrl 7 / 2 < x.ctrl 7 ↔ x.ctrl 7 % 2 = 1 := by omega
  by_cases z : x.ctrl 7 % 2 = 1 <;> simp only [z, ↓reduceIte] <;>
    refine ⟨Segment.of_running _ _ _ ?_ ?_,?_⟩ <;>
    simp +decide [stepAt,runStepsAt,loadAddrsAt,hp,hs,a,b,c,d,e,f,g,h,ramNextPc,
      ho,Nat.shiftRight_eq_div_pow,b1,b2,parity,z,hd.le]

theorem diagonalCTZ (x : RamState n w) (hp : x.pc = 343) (hs : x.st = .running)
    (ho : x.ctrl 2 = 1) (hm : x.ctrl 13 + x.ctrl 14 ≤ w)
    (ha : (x.data 7).toNat < 2 ^ x.ctrl 14) :
    let d := ctzBounded (x.ctrl 14) (x.data 7).toNat
    ∃ t y, Segment x y t 0 ∧ t ≤ 16 + 11 * Nat.clog 2 (x.ctrl 14) ∧
      y.st = .running ∧ (if d = x.ctrl 14 then y.pc = 41
      else y.ctrl 15 = d ∧ y.ctrl 0 = x.ctrl 0 ∧ y.ctrl 1 = x.ctrl 1 ∧ y.ctrl 2 = 1 ∧
        y.ctrl 5 = x.ctrl 5 ∧ y.ctrl 13 = x.ctrl 13 ∧ y.data 3 = x.data 3 ∧
        (if d % 2 = 1 then y.pc = 42 else y.pc = 369 ∧
          y.ctrl 14 = x.ctrl 14 - d ∧ y.ctrl 11 = x.ctrl 13 + d)) := by
  have start := startSearch x hp hs
  dsimp only
  rw [ctzBounded_eq_truncatedFactorization]
  by_cases z : x.data 7 = BitVec.ofNat w 0
  · have eq : (x.data 7).toNat = 0 := by rw [z]; rfl
    simp only [z, ↓reduceIte] at start
    simp only [eq, ↓reduceIte, min_self]
    exact ⟨3,_,start.1,by omega,start.2.1,start.2.2.2⟩
  have nz : (x.data 7).toNat ≠ 0 := fun h => z (BitVec.eq_of_toNat_eq (by simpa using h))
  have lt : (x.data 7).toNat.factorization 2 < x.ctrl 14 := by
    by_contra! h
    exact (not_le_of_gt ha) (Nat.le_of_dvd (by omega)
      ((Nat.prime_two.pow_dvd_iff_le_factorization nz).mpr h))
  simp only [nz, ↓reduceIte,min_eq_right lt.le, ne_of_lt lt]
  simp only [z, ↓reduceIte] at start
  generalize runStepsAt prog 5 x = y at start
  obtain ⟨a,b,c,p,l,u⟩ := start
  obtain ⟨t,q,r,hq,pq,sq,fq,vq⟩ := search_correct x ho nz (Nat.clog 2 (x.ctrl 14)) y
    ⟨p,b,c,by rw [l]; omega,by rw [u]; exact lt,by rw [u]; omega,
      by rw [u,l,Nat.sub_zero]; exact Nat.le_pow_clog (by decide) _⟩
  obtain ⟨n0,n1,n2,n5,n13,n14,n3,_⟩ := fq
  have last := endSearch q pq sq (n2.trans ho) (by omega) (by omega)
  dsimp only at last
  generalize hstep : (if q.ctrl 7 % 2 = 1 then 5 else 8) = s at last
  have sb : (if q.ctrl 7 % 2 = 1 then 5 else 8) ≤ 8 := by split <;> omega
  generalize runStepsAt prog s q = final at last
  obtain ⟨g,st,g15,g0,g1,g2,g5,g13,g3,out⟩ := last
  rw [n14,n13,vq] at out
  refine ⟨_,_,(a.thenRun r).thenRun g,?_,st,g15.trans vq,g0.trans n0,g1.trans n1,
    g2,g5.trans n5,g13.trans n13,g3.trans n3,out⟩
  omega

end Dyadic.RamRootFree
