import FictionetEngineDns
import DnsEngine.Effect.Message.Octet

/-! # `message::be16`, the one place proofs read it

`be16` reads the big-endian 16-bit value of the octets at `at` and `at + 1`,
each `0` past the end. It fails only when `at + 1` overflows. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Message

private theorem ok_of_spec {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

private theorem bind_eq_ok {α β : Type} {m : Result α} {f : α → Result β} {y : β} :
    Aeneas.Std.bind m f = ok y ↔ ∃ x, m = ok x ∧ f x = ok y := by
  constructor
  · intro h
    cases hm : m with
    | ret x => rw [hm, bind_ok] at h; exact ⟨x, rfl, h⟩
    | vis e k =>
      rw [hm, bind_vis] at h
      have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
      rw [← h] at h1; simp at h1
    | div =>
      rw [hm, bind_div] at h
      have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
      rw [← h] at h1; simp at h1
  · rintro ⟨x, hm, hf⟩
    rw [hm, bind_ok, hf]

private theorem usize_add_val {a b r : Std.Usize} (e : a + b = ok r) : r.val = a.val + b.val := by
  have h := UScalar.add_equiv a b
  rw [e] at h
  simp at h
  exact h.2.1

private theorem hi_lo (a b : Std.U8) :
    (a.val <<< 8 % U16.size ||| b.val) = a.val * 256 + b.val := by
  have ha := a.hBounds
  have hb := b.hBounds
  have hsize : U16.size = 65536 := by simp [U16.size, U16.numBits]
  simp only [UScalarTy.numBits] at ha hb
  rw [hsize, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  rw [← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt (by omega : b.val < 2 ^ 8),
    Nat.shiftLeft_eq]

/-- The value `be16` reads at `at`: the octet there times 256 plus the next one,
each `0` past the end. -/
@[step] theorem be16_spec (bytes : Slice Std.U8) (at_ : Std.Usize) (h : at_.val < Usize.max) :
    message.be16 bytes at_ ⦃ v => v.val = (bytes.val[at_.val]?.getD 0#u8).val * 256 +
      (bytes.val[at_.val + 1]?.getD 0#u8).val ⦄ := by
  unfold message.be16
  step*
  rw [UScalar.val_or, i2_post, i1_post, i5_post, i4_post, i3_post, i_post]
  have hc0 : (UScalar.cast .U16 (bytes.val[at_.val]?.getD 0#u8)).val =
      (bytes.val[at_.val]?.getD 0#u8).val := by scalar_tac
  have hc1 : (UScalar.cast .U16 (bytes.val[at_.val + 1]?.getD 0#u8)).val =
      (bytes.val[at_.val + 1]?.getD 0#u8).val := by scalar_tac
  rw [hc0, hc1]
  exact hi_lo _ _

/-- The effect lemma of `message::be16`: it answers when `at + 1` does not
overflow, and then the big-endian value of the two octets. -/
theorem be16_effect (bytes : Slice Std.U8) (at_ : Std.Usize) (v : Std.U16) :
    message.be16 bytes at_ = ok v ↔ at_.val < Usize.max ∧
      v.val = (bytes.val[at_.val]?.getD 0#u8).val * 256 +
        (bytes.val[at_.val + 1]?.getD 0#u8).val := by
  constructor
  · intro e
    by_cases h : at_.val < Usize.max
    · obtain ⟨w, hw, hwv⟩ := ok_of_spec (be16_spec bytes at_ h)
      rw [hw, ok.injEq] at e
      subst e
      exact ⟨h, hwv⟩
    · exfalso
      unfold message.be16 at e
      obtain ⟨_, -, e⟩ := bind_eq_ok.mp e
      obtain ⟨_, -, e⟩ := bind_eq_ok.mp e
      obtain ⟨_, -, e⟩ := bind_eq_ok.mp e
      obtain ⟨i3, hi3, -⟩ := bind_eq_ok.mp e
      have := usize_add_val hi3
      have := i3.hBounds
      scalar_tac
  · rintro ⟨h, hv⟩
    obtain ⟨w, hw, hwv⟩ := ok_of_spec (be16_spec bytes at_ h)
    rw [hw, UScalar.eq_of_val_eq (hwv.trans hv.symm)]

end DnsEffect.Message
