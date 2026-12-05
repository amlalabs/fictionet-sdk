import FictionetEngineDns
import DnsEngine.Effect.Message.Octet

/-! # `Message::response`, the one place proofs read it

`response` reads the message's octets and answers whether the QR bit (the
top bit of octet 2, `0` past the end) is set (RFC 1035 section 4.1.1). -/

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

/-- `response` on a message whose octets are `bytes`. -/
theorem response_eq (inst : message.Octets B) (self : message.Message B R)
    {bytes : Slice Std.U8} (h : inst.octets self.octets = ok bytes) :
    message.Message.response inst self = ok (decide (128 ≤ (bytes.val[2]?.getD 0#u8).val)) := by
  unfold message.Message.response
  rw [h, bind_ok, octet_eq, bind_ok]
  simp only [ok.injEq, decide_eq_decide]
  scalar_tac

@[step] theorem response_spec (inst : message.Octets B) (self : message.Message B R)
    {bytes : Slice Std.U8} (h : inst.octets self.octets = ok bytes) :
    message.Message.response inst self ⦃ b => b = decide (128 ≤ (bytes.val[2]?.getD 0#u8).val) ⦄ := by
  rw [response_eq inst self h]; simp

/-- The effect lemma of `Message::response`: it answers when the octets do,
and then whether octet 2 is at least 128. -/
theorem response_effect (inst : message.Octets B) (self : message.Message B R) (b : Bool) :
    message.Message.response inst self = ok b ↔ ∃ bytes, inst.octets self.octets = ok bytes ∧
      b = decide (128 ≤ (bytes.val[2]?.getD 0#u8).val) := by
  constructor
  · intro e
    have e' := e
    unfold message.Message.response at e'
    obtain ⟨bytes, hb, -⟩ := bind_eq_ok.mp e'
    rw [response_eq inst self hb, ok.injEq] at e
    exact ⟨bytes, hb, e.symm⟩
  · rintro ⟨bytes, hb, hv⟩
    rw [response_eq inst self hb, hv]

end DnsEffect.Message
