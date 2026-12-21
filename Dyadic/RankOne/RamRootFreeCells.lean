module

public import Dyadic.RankOne.RamRootFree
import Mathlib.Tactic.Ring

@[expose] public section

namespace Dyadic.RamRootFree
open Dyadic.RankOne
variable {n w : ℕ}

structure ReadCode (p : ℕ) (d : Fin 8) : Prop where
  f0 : prog (p + 0) = .addC 9 0 0
  f1 : prog (p + 1) = .subC 9 9 7
  f2 : prog (p + 2) = .addC 9 9 2
  f3 : prog (p + 3) = .mulC 9 9 7
  f4 : prog (p + 4) = .shrC 9 9 2
  f5 : prog (p + 5) = .subC 8 8 7
  f6 : prog (p + 6) = .addC 9 9 8
  f7 : prog (p + 7) = .loadD d 9
  f8 : prog (p + 8) = .shrD d d 13

/-- All inlined packed reads share this checked suffix. -/
theorem read_correct (x : RamState n w) (Q : FormalQuadraticForm n w)
    (i j : Fin n) (hij : i.val ≤ j.val) (d : Fin 8) (hc : ReadCode x.pc d)
    (hs : x.st = .running) (hi : x.input = packedInput Q)
    (hn : x.ctrl 0 = n) (ho : x.ctrl 2 = 1)
    (ha : x.ctrl 7 = i.val) (hb : x.ctrl 8 = j.val) (he : x.ctrl 13 < w) :
    let y := runStepsAt prog 9 x
    y.pc = x.pc + 9 ∧ y.st = .running ∧
    y.data = Function.update x.data d (coeffData Q s(i,j) >>> x.ctrl 13) ∧
    y.ctrl 9 = triAddrOfLe n i.val j.val ∧
    (∀ r, r ≠ 8 → r ≠ 9 → y.ctrl r = x.ctrl r) ∧
    loadAddrsAt prog 9 x = [triAddrOfLe n i.val j.val] := by
  have b0 : n + n < ctrlBound n w := lt_ctrlBound_of_le_two_mul (by omega)
  have b2 : n + n - i.val + 1 < ctrlBound n w := lt_ctrlBound_of_le_two_mul (by omega)
  have b3 : (n + n - i.val + 1) * i.val < ctrlBound n w :=
    by rw [Nat.mul_comm]; exact mul_lt_ctrlBound_aux (by omega) i.isLt.le (by omega)
  have base : ((n + n - i.val + 1) * i.val) >>> 1 = baseAddr n i.val := by
    rw [Nat.mul_comm, baseAddr_eq_div i.isLt.le, Nat.shiftRight_eq_div_pow, two_mul]
  have lt := triAddrOfLe_lt hij j.isLt
  have b6 : baseAddr n i.val + (j.val - i.val) < ctrlBound n w := by
    apply lt_ctrlBound_of_le_sq
    exact le_trans lt.le (le_trans (triangular_le_sq n)
      (by rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)))
  have b7 : triAddrOfLe n i.val j.val < x.input.length := by
    rw [hi, packedInput_length]; exact lt
  have val : x.input[triAddrOfLe n i.val j.val]'b7 = coeffData Q s(i,j) := by
    simpa only [hi] using (packedInput_get Q hij j.isLt)
  have b1 : i.val ≤ n + n := by omega
  have b5 := hij
  have addr : baseAddr n i.val + (j.val - i.val) = triAddrOfLe n i.val j.val := rfl
  change triAddrOfLe n i.val j.val < ctrlBound n w at b6
  obtain ⟨f0,f1,f2,f3,f4,f5,f6,f7,f8⟩ := hc
  change prog x.pc = _ at f0
  simp only [runStepsAt, loadAddrsAt, stepAt, dite_true, hs, ↓reduceIte, ramNextPc,
    f0,f1,f2,f3,f4,f5,f6,f7,f8, Nat.add_assoc, Nat.reduceAdd,
    Function.update_self, Function.update_of_ne (by decide : (7 : Fin 16) ≠ 9), Function.update_of_ne (by decide : (2 : Fin 16) ≠ 9), Function.update_of_ne (by decide : (8 : Fin 16) ≠ 9), Function.update_of_ne (by decide : (9 : Fin 16) ≠ 8), Function.update_of_ne (by decide : (13 : Fin 16) ≠ 9), Function.update_of_ne (by decide : (13 : Fin 16) ≠ 8), hn, ho, ha, hb, b0,b1,b2,b3,base,b5,addr,b6,b7,val,he,
    List.nil_append, List.append_nil]
  simp only [Function.update_idem, true_and, and_true]
  intro r h8 h9
  simp [h8, h9]

set_option maxRecDepth 4096 in
theorem readSites :
    ReadCode 57 5 ∧
    ReadCode 79 4 ∧
    ReadCode 94 6 ∧
    ReadCode 125 0 ∧
    ReadCode 144 1 ∧
    ReadCode 163 2 ∧
    ReadCode 182 3 ∧
    ReadCode 220 1 ∧
    ReadCode 252 3 ∧
    ReadCode 286 0 ∧
    ReadCode 305 1 ∧
    ReadCode 325 1 ∧
    ReadCode 381 0 ∧
    ReadCode 400 1 ∧
    ReadCode 420 1 ∧
    ReadCode 468 0 ∧
    ReadCode 487 1 ∧
    ReadCode 507 1 ∧
    ReadCode 532 0 ∧
    ReadCode 551 1 ∧
    ReadCode 571 1 ∧
    ReadCode 599 0 ∧
    ReadCode 618 1 ∧
    ReadCode 638 1 ∧
    ReadCode 663 0 ∧
    ReadCode 682 1 ∧
    ReadCode 702 1 ∧
    ReadCode 726 0 ∧
    ReadCode 745 1 ∧
    ReadCode 765 1 := by
  repeat' constructor

end Dyadic.RamRootFree
