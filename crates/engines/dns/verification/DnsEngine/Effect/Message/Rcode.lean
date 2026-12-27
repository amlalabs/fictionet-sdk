import FictionetEngineDns
import Library
import DnsEngine.Effect.Message.Octet
import DnsEngine.Effect.Lib.Bind

/-! # `Message::rcode`, the one place proofs read it

`rcode` reads the message's octets and answers the low four bits of octet 3
(`0` past the end), the header RCODE (RFC 1035 section 4.1.1). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib

set_option autoImplicit false

namespace DnsEffect.Message

variable {B : Type} {R : Std.Usize}

/-- The effect lemma of `Message::rcode`: it answers when the octets do, and
then octet 3 modulo 16. -/
theorem rcode_effect (inst : message.Octets B) (self : message.Message B R) (v : Std.U8) :
    message.Message.rcode inst self = ok v ↔ ∃ bytes, inst.octets self.octets = ok bytes ∧
      v.val = (bytes.val[3]?.getD 0#u8).val % 16 := by
  have value : ∀ {bytes : Slice Std.U8}, inst.octets self.octets = ok bytes →
      message.Message.rcode inst self ⦃ v => v.val = (bytes.val[3]?.getD 0#u8).val % 16 ⦄ := by
    intro bytes h
    unfold message.Message.rcode
    rw [h, bind_ok, octet_eq, bind_ok]
    simp only [WP.spec_ok, UScalar.val_and]
    exact Nat.and_two_pow_sub_one_eq_mod _ 4
  constructor
  · intro e
    have e' := e
    unfold message.Message.rcode at e'
    obtain ⟨bytes, hb, -⟩ := Library.bind_eq_ok.mp e'
    obtain ⟨w, hw, hwv⟩ := ok_of_spec (value hb)
    rw [hw, ok.injEq] at e
    subst e
    exact ⟨bytes, hb, hwv⟩
  · rintro ⟨bytes, hb, hv⟩
    obtain ⟨w, hw, hwv⟩ := ok_of_spec (value hb)
    rw [hw, UScalar.eq_of_val_eq (hwv.trans hv.symm)]

end DnsEffect.Message
