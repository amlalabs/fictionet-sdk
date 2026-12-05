import FictionetEngineDns
import DnsEngine.Effect.Message.Octet

/-! # `Message::id`, the one place proofs read it

`id` reads the message's octets and answers the big-endian value of octets
0 and 1 (each `0` past the end), the header ID (RFC 1035 section 4.1.1). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Message

variable {B : Type} {R : Std.Usize}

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

private theorem hi_lo (a b : Std.U8) :
    (a.val <<< 8 % U16.size ||| b.val) = a.val * 256 + b.val := by
  have ha := a.hBounds
  have hb := b.hBounds
  have hsize : U16.size = 65536 := by simp [U16.size, U16.numBits]
  simp only [UScalarTy.numBits] at ha hb
  rw [hsize, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  rw [← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt (by omega : b.val < 2 ^ 8),
    Nat.shiftLeft_eq]

/-- `id` on a message whose octets are `bytes`. -/
@[step] theorem id_spec (inst : message.Octets B) (self : message.Message B R)
    {bytes : Slice Std.U8} (h : inst.octets self.octets = ok bytes) :
    message.Message.id inst self ⦃ v => v.val = (bytes.val[0]?.getD 0#u8).val * 256 +
      (bytes.val[1]?.getD 0#u8).val ⦄ := by
  unfold message.Message.id
  rw [h, bind_ok, octet_eq, octet_eq]
  step*
  have hc0 : (UScalar.cast .U16 (bytes.val[0]?.getD 0#u8)).val =
      (bytes.val[0]?.getD 0#u8).val := by scalar_tac
  have hc1 : (UScalar.cast .U16 (bytes.val[1]?.getD 0#u8)).val =
      (bytes.val[1]?.getD 0#u8).val := by scalar_tac
  rw [UScalar.val_or, i2_post, i1_post, i4_post, hc0, hc1]
  exact hi_lo _ _

/-- The effect lemma of `Message::id`: it answers when the octets do, and
then the big-endian value of octets 0 and 1. -/
theorem id_effect (inst : message.Octets B) (self : message.Message B R) (v : Std.U16) :
    message.Message.id inst self = ok v ↔ ∃ bytes, inst.octets self.octets = ok bytes ∧
      v.val = (bytes.val[0]?.getD 0#u8).val * 256 + (bytes.val[1]?.getD 0#u8).val := by
  constructor
  · intro e
    have e' := e
    unfold message.Message.id at e'
    obtain ⟨bytes, hb, -⟩ := bind_eq_ok.mp e'
    obtain ⟨w, hw, hwv⟩ := ok_of_spec (id_spec inst self hb)
    rw [hw, ok.injEq] at e
    subst e
    exact ⟨bytes, hb, hwv⟩
  · rintro ⟨bytes, hb, hv⟩
    obtain ⟨w, hw, hwv⟩ := ok_of_spec (id_spec inst self hb)
    rw [hw, UScalar.eq_of_val_eq (hwv.trans hv.symm)]

end DnsEffect.Message
