import FictionetEngineDns
import Library
import DnsEngine.Effect.Lib.Scalar
import DnsEngine.Effect.Names.NameBytes
import DnsEngine.Effect.Names.Root

/-! # `names::Name::copied`, the one place proofs read it

`copied x at len` is the name whose wire form is the `len` octets of `x` from
`at` on. `copied_eq` is the only proof that unfolds `names.Name.copied` or
its loop. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib

set_option autoImplicit false

namespace DnsEffect.Names

private theorem copied_loop_eq (x : Slice U8) (at_ len : Usize) (inside : at_.val + len.val ≤ x.length)
    (short : len.val ≤ 255) :
    ∀ (left : Nat) (nm : names.Name) (i : Usize), i.val + left = len.val →
      nm.wire.val.take i.val = (x.val.drop at_.val).take i.val →
      ∃ nm', names.Name.copied_loop x at_ len nm i = ok nm' ∧
        nm'.wire.val.take len.val = (x.val.drop at_.val).take len.val := by
  intro left
  induction left with
  | zero =>
    intro nm i done same
    have eq : i.val = len.val := by omega
    unfold names.Name.copied_loop
    simp only [show ¬ i < len by scalar_tac, ↓reduceIte]
    exact ⟨nm, rfl, eq ▸ same⟩
  | succ left ih =>
    intro nm i more same
    have inWire : i.val < nm.wire.val.length := by rw [nm.wire.property]; scalar_tac
    have inX : at_.val + i.val < x.val.length := by have : x.length = x.val.length := rfl; omega
    obtain ⟨j, hj, hjv⟩ := Library.usize_add_ok at_ i (by scalar_tac)
    obtain ⟨o, ho, hov⟩ := Library.ok_of_spec (Slice.index_usize_spec x j (by rw [hjv]; exact inX))
    obtain ⟨a, ha, hav⟩ := array_update_ok nm.wire i o inWire
    obtain ⟨i1, hi1, hi1v⟩ := Library.usize_add_ok i 1#usize (by scalar_tac)
    unfold names.Name.copied_loop
    simp only [show i < len by scalar_tac, ↓reduceIte, hj, ho, ha, hi1, bind_ok]
    have next : i1.val = i.val + 1 := by simpa using hi1v
    refine ih _ i1 (by omega) ?_
    rw [next, List.take_add_one, List.take_add_one, hav,
      List.take_set_of_le (le_refl _), same, List.getElem?_set_self inWire, List.getElem?_drop,
      List.getElem?_eq_getElem inX, hov]
    simp [hjv]

/-- The effect lemma of `names::Name::copied`. -/
theorem copied_eq (x : Slice U8) (at_ len : Usize) (inside : at_.val + len.val ≤ x.length)
    (short : len.val ≤ 255) :
    ∃ nm, names.Name.copied x at_ len = ok nm ∧
      (nameBytes nm).val = (x.val.drop at_.val).take len.val := by
  obtain ⟨nm, run, wire⟩ := copied_loop_eq x at_ len inside short len.val names.Name.ROOT 0#usize
    (by simp) (by simp)
  have octets : (UScalar.cast .U8 len).val = len.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega)
  refine ⟨{ nm with len := UScalar.cast .U8 len }, ?_, ?_⟩
  · unfold names.Name.copied
    rw [run, bind_ok, lift, bind_ok]
  · rw [nameBytes_val]; simpa only [octets] using wire

end DnsEffect.Names
