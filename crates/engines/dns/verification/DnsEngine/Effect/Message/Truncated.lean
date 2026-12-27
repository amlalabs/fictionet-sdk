import FictionetEngineDns
import Library
import DnsEngine.Effect.Message.Octet
import DnsEngine.Effect.Lib.Bind

/-! # `Message::truncated`, the one place proofs read it

`truncated` reads the message's octets and answers whether the TC bit (bit
1 of octet 2, `0` past the end) is set (RFC 1035 section 4.1.1). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib

set_option autoImplicit false

namespace DnsEffect.Message

variable {B : Type} {R : Std.Usize}

/-- The effect lemma of `Message::truncated`: it answers when the octets do,
and then whether bit 1 of octet 2 is set. -/
theorem truncated_effect (inst : message.Octets B) (self : message.Message B R) (b : Bool) :
    message.Message.truncated inst self = ok b ↔ ∃ bytes, inst.octets self.octets = ok bytes ∧
      b = decide ((bytes.val[2]?.getD 0#u8).val / 2 % 2 = 1) := by
  have value : ∀ {bytes : Slice Std.U8}, inst.octets self.octets = ok bytes →
      message.Message.truncated inst self = ok (decide ((bytes.val[2]?.getD 0#u8).val / 2 % 2 = 1)) := by
    intro bytes h
    have post : message.Message.truncated inst self ⦃ b =>
        b = decide ((bytes.val[2]?.getD 0#u8).val / 2 % 2 = 1) ⦄ := by
      unfold message.Message.truncated
      rw [h, bind_ok, octet_eq]
      step*
    obtain ⟨w, hw, hwv⟩ := ok_of_spec post
    rw [hw, hwv]
  constructor
  · intro e
    have e' := e
    unfold message.Message.truncated at e'
    obtain ⟨bytes, hb, -⟩ := Library.bind_eq_ok.mp e'
    rw [value hb, ok.injEq] at e
    exact ⟨bytes, hb, e.symm⟩
  · rintro ⟨bytes, hb, hv⟩
    rw [value hb, hv]

end DnsEffect.Message
