import FictionetEngineDhcp.Groups.server_setup_codes_loop
import DhcpEngine.Effect.Client.CodesAdd
import DhcpEngine.Effect.Client.CodesHas
import DhcpEngine.Lemmas.Server.Lib

/-! # `setup::codes`, the one place proofs read it

`codes list` is the set of the codes of `list`: it has a code when the list does
(`codes_ok`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerView (oct codesHas)

set_option autoImplicit false

namespace DhcpServerSetup

private theorem codesHas_testBit (c : Codes) (code : UInt8) :
    codesHas c code = (c.val.getD (code.toNat / 64) 0#u64).val.testBit (code.toNat % 64) := by
  rw [Nat.testBit_eq_decide_div_mod_eq, codesHas, Nat.shiftRight_eq_div_pow]
  rfl

/-- `Codes::add` adds the one code. -/
theorem codes_add_has {r r' : Codes} {code : U8} (run : Codes.add r code = ok r') (c : UInt8) :
    codesHas r' c = (codesHas r c || oct code == c) := by
  cases (DhcpEffect.codes_add_effect r code r').1 run with
  | @run word bit mask current _ div rem shift read write =>
  obtain ⟨_, div', word_⟩ :=
    UScalar.div_spec code (y := 64#u8) (by simp)
  cases DhcpServerEffect.ok_inj (div.symm.trans div')
  obtain ⟨_, rem', bit_⟩ := DhcpServerEffect.ok_of_spec
    (UScalar.rem_spec code (y := 64#u8) (by simp))
  cases DhcpServerEffect.ok_inj (rem.symm.trans rem')
  have few : code.val < 256 := by have := code.hBounds; simpa using this
  simp only [UScalar.ofNatCore_val_eq] at word_ bit_
  have at_ : (UScalar.cast .Usize word).val = code.val / 64 := by
    rw [U8.cast_Usize_val_eq, word_]
  have by_ : (UScalar.cast .U32 bit).val = code.val % 64 := by
    rw [U8.cast_U32_val_eq, bit_]
  obtain ⟨_, shift', mask_, -⟩ := DhcpServerEffect.ok_of_spec
    (U64.ShiftLeft_spec 1#u64 (UScalar.cast .U32 bit) (by rw [by_]; omega))
  cases DhcpServerEffect.ok_inj (shift.symm.trans shift')
  have mask_ : mask.val = 2 ^ (code.val % 64) := by
    rw [mask_, by_]
    simp only [UScalar.ofNatCore_val_eq, Nat.shiftLeft_eq, Nat.one_mul]
    rw [show U64.size = 2 ^ 64 by simp [U64.size, U64.numBits]]
    refine Nat.mod_eq_of_lt ?_
    exact Nat.pow_lt_pow_right (by decide) (Nat.mod_lt _ (by decide))
  have size : r.val.length = 4 := by simp
  have in_ : (UScalar.cast .Usize word).val < r.val.length := by omega
  rw [DhcpEncode.array_idx r _ (by simpa using in_)] at read
  have read := DhcpServerEffect.ok_inj read
  have write : r'.val = r.val.set (code.val / 64) (current ||| mask) := by
    unfold Array.update at write
    rw [Array.getElem?_Usize_eq, List.getElem?_eq_getElem in_] at write
    rw [← DhcpServerEffect.ok_inj write, ← at_]
    exact Array.from_val _ _
  rw [codesHas_testBit, codesHas_testBit, write]
  by_cases same : c.toNat / 64 = code.val / 64
  · rw [same, List.getD_eq_getElem _ _ (by rw [List.length_set]; omega), List.getElem_set_self,
      List.getD_eq_getElem _ _ (by omega), UScalar.val_or, Nat.testBit_or, mask_,
      Nat.testBit_two_pow, ← read]
    simp only [at_]
    congr 1
    rw [Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq, ← UInt8.toNat_inj]
    change _ ↔ code.val = c.toNat
    omega
  · have other : (oct code == c) = false := by
      rw [beq_eq_false_iff_ne, ne_eq, ← UInt8.toNat_inj]
      change ¬ code.val = c.toNat
      omega
    rw [other, Bool.or_false, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm same),
      ← List.getD_eq_getElem?_getD]

private theorem codes_loop_ok (list : Slice U8) (c : UInt8) (n : Nat) :
    ∀ {codes r : Codes} {i : Usize}, list.val.length - i.val = n →
      server.setup.codes_loop list codes i = ok r →
      codesHas r c = (codesHas codes c || (list.val.drop i.val).any (fun x => oct x == c)) := by
  induction n with
  | zero =>
    intro codes r i size run
    rw [server.setup.codes_loop, ite_eq_right (by rw [DhcpServerEffect.len_lt]; omega)] at run
    rw [← DhcpServerEffect.ok_inj run, List.drop_eq_nil_of_le (by omega)]
    simp
  | succ n ih =>
    intro codes r i size run
    have hi : i.val < list.val.length := by omega
    rw [server.setup.codes_loop, ite_eq_left ((DhcpServerEffect.len_lt list i).2 hi),
      DhcpServerEffect.index_ok list i hi, bind_ok] at run
    obtain ⟨more, add, run⟩ := DhcpServerEffect.bind_ok_iff.1 run
    obtain ⟨j, step, run⟩ := DhcpServerEffect.bind_ok_iff.1 run
    obtain ⟨_, step', next_⟩ := DhcpServerEffect.next i (by have := list.property; omega)
    cases DhcpServerEffect.ok_inj (step.symm.trans step')
    rw [ih (by omega) run, codes_add_has add, next_, List.drop_eq_getElem_cons hi, List.any_cons,
      Bool.or_assoc]

/-- The effect lemma of `setup::codes`. -/
theorem codes_ok {list : Slice U8} {r : Codes} (run : server.setup.codes list = ok r)
    (c : UInt8) : codesHas r c = list.val.any (fun x => oct x == c) := by
  rw [codes_loop_ok list c _ rfl run]
  have none_ : codesHas Codes.NONE c = false := by
    have word : ∀ i, (Codes.NONE.val.getD i 0#u64) = 0#u64 := by
      intro i
      simp only [Codes.NONE, Array.repeat, Array.from_val, List.getD_eq_getElem?_getD,
        List.getElem?_replicate]
      split <;> rfl
    rw [codesHas_testBit, word]
    simp
  rw [none_]
  simp

end DhcpServerSetup
