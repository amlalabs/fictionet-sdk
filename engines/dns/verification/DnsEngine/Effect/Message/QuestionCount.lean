import FictionetEngineDns
import Library
import DnsEngine.Effect.Message.Be16
import DnsEngine.Effect.Lib.Bind

/-! # `Message::question_count`, the one place proofs read it

`question_count` reads the message's octets and answers `be16` at 4, the
header QDCOUNT (RFC 1035 section 4.1.1). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib

set_option autoImplicit false

namespace DnsEffect.Message

variable {B : Type} {R : Std.Usize}

/-- The effect lemma of `Message::question_count`: it answers when the octets
do, and then what `be16` reads at 4. -/
theorem question_count_effect (inst : message.Octets B) (self : message.Message B R)
    (v : Std.U16) :
    message.Message.question_count inst self = ok v ↔ ∃ bytes,
      inst.octets self.octets = ok bytes ∧ message.be16 bytes 4#usize = ok v := by
  unfold message.Message.question_count
  exact Library.bind_eq_ok

end DnsEffect.Message
