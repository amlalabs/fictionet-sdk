import FictionetEngineDns
import DnsEngine.Effect.Message.Be16

/-! # `Message::question_count`, the one place proofs read it

`question_count` reads the message's octets and answers `be16` at 4, the
header QDCOUNT (RFC 1035 section 4.1.1). -/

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

/-- The effect lemma of `Message::question_count`: it answers when the octets
do, and then what `be16` reads at 4. -/
theorem question_count_effect (inst : message.Octets B) (self : message.Message B R)
    (v : Std.U16) :
    message.Message.question_count inst self = ok v ↔ ∃ bytes,
      inst.octets self.octets = ok bytes ∧ message.be16 bytes 4#usize = ok v := by
  unfold message.Message.question_count
  exact bind_eq_ok

/-- `question_count` on a message whose octets are `bytes`: octets 4 and 5. -/
@[step] theorem question_count_spec (inst : message.Octets B) (self : message.Message B R)
    {bytes : Slice Std.U8} (h : inst.octets self.octets = ok bytes) :
    message.Message.question_count inst self ⦃ v => v.val =
      (bytes.val[4]?.getD 0#u8).val * 256 + (bytes.val[5]?.getD 0#u8).val ⦄ := by
  unfold message.Message.question_count
  rw [h, bind_ok]
  have := be16_spec bytes 4#usize (by scalar_tac)
  simpa using this

end DnsEffect.Message
