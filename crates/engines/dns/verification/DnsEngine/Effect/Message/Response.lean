import FictionetEngineDns
import Library
import DnsEngine.Effect.Message.Octet
import DnsEngine.Effect.Lib.Bind

/-! # `Message::response`, the one place proofs read it

`response` reads the message's octets and answers whether the QR bit (the
top bit of octet 2, `0` past the end) is set (RFC 1035 section 4.1.1). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib

set_option autoImplicit false

namespace DnsEffect.Message

variable {B : Type} {R : Std.Usize}

/-- The effect lemma of `Message::response`: it answers when the octets do,
and then whether octet 2 is at least 128. -/
theorem response_effect (inst : message.Octets B) (self : message.Message B R) (b : Bool) :
    message.Message.response inst self = ok b ↔ ∃ bytes, inst.octets self.octets = ok bytes ∧
      b = decide (128 ≤ (bytes.val[2]?.getD 0#u8).val) := by
  have value : ∀ {bytes : Slice Std.U8}, inst.octets self.octets = ok bytes →
      message.Message.response inst self = ok (decide (128 ≤ (bytes.val[2]?.getD 0#u8).val)) := by
    intro bytes h
    unfold message.Message.response
    rw [h, bind_ok, octet_eq, bind_ok]
    simp only [ok.injEq, decide_eq_decide]
    scalar_tac
  constructor
  · intro e
    have e' := e
    unfold message.Message.response at e'
    obtain ⟨bytes, hb, -⟩ := Library.bind_eq_ok.mp e'
    rw [value hb, ok.injEq] at e
    exact ⟨bytes, hb, e.symm⟩
  · rintro ⟨bytes, hb, hv⟩
    rw [value hb, hv]

end DnsEffect.Message
