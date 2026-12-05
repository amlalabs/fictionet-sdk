import FictionetEngineDns
import DnsEngine.Effect.Message.Octet

/-! # `Message::truncated`, the one place proofs read it

`truncated` reads the message's octets and answers whether the TC bit (bit
1 of octet 2, `0` past the end) is set (RFC 1035 section 4.1.1). -/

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

/-- `truncated` on a message whose octets are `bytes`. -/
@[step] theorem truncated_spec (inst : message.Octets B) (self : message.Message B R)
    {bytes : Slice Std.U8} (h : inst.octets self.octets = ok bytes) :
    message.Message.truncated inst self ⦃ b => b = decide ((bytes.val[2]?.getD 0#u8).val / 2 % 2 = 1) ⦄ := by
  unfold message.Message.truncated
  rw [h, bind_ok, octet_eq]
  step*

theorem truncated_eq (inst : message.Octets B) (self : message.Message B R)
    {bytes : Slice Std.U8} (h : inst.octets self.octets = ok bytes) :
    message.Message.truncated inst self = ok (decide ((bytes.val[2]?.getD 0#u8).val / 2 % 2 = 1)) := by
  obtain ⟨w, hw, hwv⟩ := ok_of_spec (truncated_spec inst self h)
  rw [hw, hwv]

/-- The effect lemma of `Message::truncated`: it answers when the octets do,
and then whether bit 1 of octet 2 is set. -/
theorem truncated_effect (inst : message.Octets B) (self : message.Message B R) (b : Bool) :
    message.Message.truncated inst self = ok b ↔ ∃ bytes, inst.octets self.octets = ok bytes ∧
      b = decide ((bytes.val[2]?.getD 0#u8).val / 2 % 2 = 1) := by
  constructor
  · intro e
    have e' := e
    unfold message.Message.truncated at e'
    obtain ⟨bytes, hb, -⟩ := bind_eq_ok.mp e'
    rw [truncated_eq inst self hb, ok.injEq] at e
    exact ⟨bytes, hb, e.symm⟩
  · rintro ⟨bytes, hb, hv⟩
    rw [truncated_eq inst self hb, hv]

end DnsEffect.Message
