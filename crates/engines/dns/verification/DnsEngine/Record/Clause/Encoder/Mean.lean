import DnsEncAccept

/-! # `DnsEncAccept.Mean`, by name

`DnsEncAccept.Mean msg bytes m` says the codec's message view `msg` over the
octets `bytes` stands for the spec's message `m`: the header from the ID and
flag word, and each section record by record. `MeanFields` names each part;
`mean_iff` is the one proof that reads the conjunction. -/

open Aeneas Aeneas.Std

namespace DnsEncoderFields

/-- The facts of `DnsEncAccept.Mean msg bytes m`, by name. -/
@[mk_iff meanFields_iff]
structure MeanFields (msg : fictionet_proto_dns.dns_message.Message) (bytes : Slice Std.U8)
    (m : Dns.Message) : Prop where
  header : m.header = Dns.decodeHeader (Dns.beBytes 2 msg.id.val ++ Dns.beBytes 2 msg.flags.val)
  questions : List.Forall₂ (DnsEncAccept.QMean bytes) msg.questions.val m.question
  answers : List.Forall₂ (DnsEncAccept.RMean bytes) msg.answers.val m.answer
  authorities : List.Forall₂ (DnsEncAccept.RMean bytes) msg.authorities.val m.authority
  additionals : List.Forall₂ (DnsEncAccept.AMean bytes) msg.additionals.val m.additional

theorem mean_iff {msg : fictionet_proto_dns.dns_message.Message} {bytes : Slice Std.U8}
    {m : Dns.Message} : DnsEncAccept.Mean msg bytes m ↔ MeanFields msg bytes m :=
  (meanFields_iff msg bytes m).symm

end DnsEncoderFields
