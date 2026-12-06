import FictionetEngineDns
import Library
import DnsEngine.Effect.Lib.Bind

/-! # `Message::size`, the one place proofs read it

`size` reads the message's octets and answers how many there are. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib

set_option autoImplicit false

namespace DnsEffect.Message

variable {B : Type} {R : Std.Usize}

/-- The effect lemma of `Message::size`: it answers when the octets do, and
then their count. -/
theorem size_effect (inst : message.Octets B) (self : message.Message B R) (n : Std.Usize) :
    message.Message.size inst self = ok n ↔ ∃ bytes, inst.octets self.octets = ok bytes ∧
      n = Slice.len bytes := by
  have value : ∀ {bytes : Slice Std.U8}, inst.octets self.octets = ok bytes →
      message.Message.size inst self = ok (Slice.len bytes) := by
    intro bytes h
    unfold message.Message.size
    rw [h, bind_ok]
  constructor
  · intro e
    have e' := e
    unfold message.Message.size at e'
    obtain ⟨bytes, hb, -⟩ := Library.bind_eq_ok.mp e'
    rw [value hb, ok.injEq] at e
    exact ⟨bytes, hb, e.symm⟩
  · rintro ⟨bytes, hb, hv⟩
    rw [value hb, hv]

end DnsEffect.Message
