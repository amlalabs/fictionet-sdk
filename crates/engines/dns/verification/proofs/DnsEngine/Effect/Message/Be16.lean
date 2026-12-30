import FictionetEngineDns
import Library
import DnsEngine.Effect.Message.Octet
import DnsEngine.Effect.Lib.Bind

/-! # `message::be16`, the one place proofs read it

`be16` reads the big-endian 16-bit value of the octets at `at` and `at + 1`,
each `0` past the end. It fails only when `at + 1` overflows. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib

set_option autoImplicit false

namespace DnsEffect.Message

private theorem usize_add_val {a b r : Std.Usize} (e : a + b = ok r) : r.val = a.val + b.val := by
  have h := UScalar.add_equiv a b
  rw [e] at h
  simp at h
  exact h.2.1

/-- Two octets, the high one first, are a 16-bit number. -/
theorem hi_lo (a b : Std.U8) :
    (a.val <<< 8 % U16.size ||| b.val) = a.val * 256 + b.val := by
  have ha := a.hBounds
  have hb := b.hBounds
  have hsize : U16.size = 65536 := by simp [U16.size, U16.numBits]
  simp only [UScalarTy.numBits] at ha hb
  rw [hsize, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  rw [← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt (by omega : b.val < 2 ^ 8),
    Nat.shiftLeft_eq]

/-- The effect lemma of `message::be16`: it answers when `at + 1` does not
overflow, and then the big-endian value of the two octets. -/
theorem be16_effect (bytes : Slice Std.U8) (at_ : Std.Usize) (v : Std.U16) :
    message.be16 bytes at_ = ok v ↔ at_.val < Usize.max ∧
      v.val = (bytes.val[at_.val]?.getD 0#u8).val * 256 +
        (bytes.val[at_.val + 1]?.getD 0#u8).val := by
  have value : at_.val < Usize.max → message.be16 bytes at_ ⦃ v =>
      v.val = (bytes.val[at_.val]?.getD 0#u8).val * 256 +
        (bytes.val[at_.val + 1]?.getD 0#u8).val ⦄ := by
    intro h
    unfold message.be16
    simp only [octet_eq]
    step*
    rw [UScalar.val_or, i2_post, i1_post, i5_post, i3_post]
    have hc0 : (UScalar.cast .U16 (bytes.val[at_.val]?.getD 0#u8)).val =
        (bytes.val[at_.val]?.getD 0#u8).val := by scalar_tac
    have hc1 : (UScalar.cast .U16 (bytes.val[at_.val + 1]?.getD 0#u8)).val =
        (bytes.val[at_.val + 1]?.getD 0#u8).val := by scalar_tac
    rw [hc0, hc1]
    exact hi_lo _ _
  constructor
  · intro e
    by_cases h : at_.val < Usize.max
    · obtain ⟨w, hw, hwv⟩ := ok_of_spec (value h)
      rw [hw, ok.injEq] at e
      subst e
      exact ⟨h, hwv⟩
    · exfalso
      unfold message.be16 at e
      obtain ⟨_, -, e⟩ := Library.bind_eq_ok.mp e
      obtain ⟨_, -, e⟩ := Library.bind_eq_ok.mp e
      obtain ⟨_, -, e⟩ := Library.bind_eq_ok.mp e
      obtain ⟨i3, hi3, -⟩ := Library.bind_eq_ok.mp e
      have := usize_add_val hi3
      have := i3.hBounds
      scalar_tac
  · rintro ⟨h, hv⟩
    obtain ⟨w, hw, hwv⟩ := ok_of_spec (value h)
    rw [hw, UScalar.eq_of_val_eq (hwv.trans hv.symm)]

end DnsEffect.Message
