import FictionetEngineDns
import DnsEngine.Effect.Message.Octet

/-! # `Message::opcode`, the one place proofs read it

`opcode` reads the message's octets and answers bits 3 to 6 of octet 2
(`0` past the end), the header OPCODE (RFC 1035 section 4.1.1). -/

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

/-- `opcode` on a message whose octets are `bytes`. -/
@[step] theorem opcode_spec (inst : message.Octets B) (self : message.Message B R)
    {bytes : Slice Std.U8} (h : inst.octets self.octets = ok bytes) :
    message.Message.opcode inst self ⦃ v => v.val = (bytes.val[2]?.getD 0#u8).val / 8 % 16 ⦄ := by
  unfold message.Message.opcode
  rw [h, bind_ok, octet_eq]
  step*

/-- The effect lemma of `Message::opcode`: it answers when the octets do, and
then octet 2 divided by 8, modulo 16. -/
theorem opcode_effect (inst : message.Octets B) (self : message.Message B R) (v : Std.U8) :
    message.Message.opcode inst self = ok v ↔ ∃ bytes, inst.octets self.octets = ok bytes ∧
      v.val = (bytes.val[2]?.getD 0#u8).val / 8 % 16 := by
  constructor
  · intro e
    have e' := e
    unfold message.Message.opcode at e'
    obtain ⟨bytes, hb, -⟩ := bind_eq_ok.mp e'
    obtain ⟨w, hw, hwv⟩ := ok_of_spec (opcode_spec inst self hb)
    rw [hw, ok.injEq] at e
    subst e
    exact ⟨bytes, hb, hwv⟩
  · rintro ⟨bytes, hb, hv⟩
    obtain ⟨w, hw, hwv⟩ := ok_of_spec (opcode_spec inst self hb)
    rw [hw, UScalar.eq_of_val_eq (hwv.trans hv.symm)]

end DnsEffect.Message
