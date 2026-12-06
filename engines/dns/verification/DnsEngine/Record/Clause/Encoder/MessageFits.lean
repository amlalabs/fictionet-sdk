import Dns.Facts.Wire
import DnsEncAccept

/-! # `Dns.Wire.MessageFits`, by name

`Dns.Wire.MessageFits m` says a message is within the wire format's limits:
valid question names, every record within its field sizes, at most one OPT,
and counts that fit their header fields. `MsgFitsFields` names each fact;
`messageFits_iff` is the one proof that reads the conjunction. -/

namespace DnsEncoderFields

/-- The facts of `Dns.Wire.MessageFits m`, by name. -/
@[mk_iff msgFitsFields_iff]
structure MsgFitsFields (m : Dns.Message) : Prop where
  questions : ∀ q ∈ m.question, q.qname.Valid
  answers : ∀ r ∈ m.answer, Dns.Wire.RRFits r
  authorities : ∀ r ∈ m.authority, Dns.Wire.RRFits r
  additionals : ∀ a ∈ m.additional, Dns.Wire.AddFits a
  opt_count : Dns.optCount m.additional ≤ 1
  counts : Dns.CountsFit m

theorem messageFits_iff {m : Dns.Message} : Dns.Wire.MessageFits m ↔ MsgFitsFields m :=
  (msgFitsFields_iff m).symm

end DnsEncoderFields
