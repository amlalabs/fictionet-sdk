import FictionetProtoDnsCounted.dns_framing_StreamMessage_parse
import FictionetProtoDnsCounted.dns_framing_StreamMessage_write_to_prefix
import ProtoDnsWork.Gives

/-! # The work to frame a message for a TCP stream

Its octets are copied once, after the two octets of its length. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_proto_dns.Counted

theorem dns_framing.StreamMessage.parse.work (source : Slice U8) : Bounded (dns_framing.StreamMessage.parse source) 50 :=
  (dns_framing.StreamMessage.parse.bounded source).mono (by decide)

theorem dns_framing.StreamMessage.write_to_prefix.work (self : dns_framing.StreamMessage) (out : Slice U8) :
    Bounded (dns_framing.StreamMessage.write_to_prefix self out) (self.message.length + 50) := by
  have two : ∀ (length : Std.Array U8 2#usize) octets, Std.lift length.to_slice = ok octets → octets.length = 2 := by
    intro _ _ is
    simp only [Std.lift, ok.injEq] at is
    simp [← is]
  have costs : dns_framing.StreamMessage.length.cost + dns_framing.StreamLength.pz_write.cost ≤ 40 := by decide
  unfold dns_framing.StreamMessage.write_to_prefix
  bound_walk
  all_goals grind

end fictionet_proto_dns.Counted
