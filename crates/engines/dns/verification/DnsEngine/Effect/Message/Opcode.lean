import FictionetEngineDns
import Library
import DnsEngine.Effect.Message.Octet
import DnsEngine.Effect.Lib.Bind

/-! # `Message::opcode`, the one place proofs read it

`opcode` reads the message's octets and answers bits 3 to 6 of octet 2
(`0` past the end), the header OPCODE (RFC 1035 section 4.1.1). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib

set_option autoImplicit false

namespace DnsEffect.Message

variable {B : Type} {R : Std.Usize}

/-- The effect lemma of `Message::opcode`: it answers when the octets do, and
then octet 2 divided by 8, modulo 16. -/
theorem opcode_effect (inst : message.Octets B) (self : message.Message B R) (v : Std.U8) :
    message.Message.opcode inst self = ok v ↔ ∃ bytes, inst.octets self.octets = ok bytes ∧
      v.val = (bytes.val[2]?.getD 0#u8).val / 8 % 16 := by
  have value : ∀ {bytes : Slice Std.U8}, inst.octets self.octets = ok bytes →
      message.Message.opcode inst self ⦃ v => v.val = (bytes.val[2]?.getD 0#u8).val / 8 % 16 ⦄ := by
    intro bytes h
    unfold message.Message.opcode
    rw [h, bind_ok, octet_eq]
    step*
  constructor
  · intro e
    have e' := e
    unfold message.Message.opcode at e'
    obtain ⟨bytes, hb, -⟩ := Library.bind_eq_ok.mp e'
    obtain ⟨w, hw, hwv⟩ := ok_of_spec (value hb)
    rw [hw, ok.injEq] at e
    subst e
    exact ⟨bytes, hb, hwv⟩
  · rintro ⟨bytes, hb, hv⟩
    obtain ⟨w, hw, hwv⟩ := ok_of_spec (value hb)
    rw [hw, UScalar.eq_of_val_eq (hwv.trans hv.symm)]

end DnsEffect.Message
