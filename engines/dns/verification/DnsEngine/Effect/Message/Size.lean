import FictionetEngineDns

/-! # `Message::size`, the one place proofs read it

`size` reads the message's octets and answers how many there are. -/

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

/-- `size` on a message whose octets are `bytes`. -/
theorem size_eq (inst : message.Octets B) (self : message.Message B R)
    {bytes : Slice Std.U8} (h : inst.octets self.octets = ok bytes) :
    message.Message.size inst self = ok (Slice.len bytes) := by
  unfold message.Message.size
  rw [h, bind_ok]

@[step] theorem size_spec (inst : message.Octets B) (self : message.Message B R)
    {bytes : Slice Std.U8} (h : inst.octets self.octets = ok bytes) :
    message.Message.size inst self ⦃ n => n = Slice.len bytes ⦄ := by
  rw [size_eq inst self h]; simp

/-- The effect lemma of `Message::size`: it answers when the octets do, and
then their count. -/
theorem size_effect (inst : message.Octets B) (self : message.Message B R) (n : Std.Usize) :
    message.Message.size inst self = ok n ↔ ∃ bytes, inst.octets self.octets = ok bytes ∧
      n = Slice.len bytes := by
  constructor
  · intro e
    have e' := e
    unfold message.Message.size at e'
    obtain ⟨bytes, hb, -⟩ := bind_eq_ok.mp e'
    rw [size_eq inst self hb, ok.injEq] at e
    exact ⟨bytes, hb, e.symm⟩
  · rintro ⟨bytes, hb, hv⟩
    rw [size_eq inst self hb, hv]

end DnsEffect.Message
