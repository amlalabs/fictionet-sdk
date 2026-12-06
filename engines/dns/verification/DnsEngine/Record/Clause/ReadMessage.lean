import FictionetEngineDns
import DnsMessage

/-! # The codec reader's OPT clauses, by name

`DnsMessage.OptRecMatches msg rec o` (a record of the reader's events is the
OPT `o`) and `DnsMessage.FirstOptRec msg evs o` (the first OPT record of the
additional section among `evs` is `o`) are conjunctions in
`DnsMessage`. `OptRecFields` and `FirstOptAt` name their parts;
`optRecMatches_iff` and `firstOptRec_iff` are the one proofs that read them. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsResponderRead

/-- Translated octets as the spec's octets. -/
local macro "wire(" l:term ")" : term =>
  `(List.map (fun b : U8 => UInt8.ofBitVec b.bv) $l)

/-- The facts of `DnsMessage.OptRecMatches msg rec o`, by name. -/
@[mk_iff optRecFields_iff]
structure OptRecFields (msg : Slice U8) (rec : fictionet_proto_dns.dns_message.Record) (o : Dns.Opt) :
    Prop where
  kind : rec.kind = 41#u16
  payload : rec.class.val = o.udpPayloadSize.val
  rcode : rec.ttl.val / 2 ^ 24 % 256 = o.extendedRcode.val
  version : rec.ttl.val / 2 ^ 16 % 256 = o.version.val
  dnssec_ok : (rec.ttl.val / 2 ^ 15 % 2 == 1) = o.dnssecOk
  z : rec.ttl.val % 2 ^ 15 = o.z.val
  options : Dns.decodeOptions wire(msg.val) rec.data.end.val rec.data.start.val = .ok o.options

theorem optRecMatches_iff {msg : Slice U8} {rec : fictionet_proto_dns.dns_message.Record} {o : Dns.Opt} :
    DnsMessage.OptRecMatches msg rec o ↔ OptRecFields msg rec o :=
  (optRecFields_iff msg rec o).symm

/-- `DnsMessage.FirstOptRec msg evs o`, its parts named: the events before the
first OPT record of the additional section, that record, and the rest. -/
@[mk_iff firstOptAt_iff]
inductive FirstOptAt (msg : Slice U8) (evs : List fictionet_proto_dns.dns_message.Event) (o : Dns.Opt) :
    Prop
  | intro (pre : List fictionet_proto_dns.dns_message.Event) (rec : fictionet_proto_dns.dns_message.Record)
      (post : List fictionet_proto_dns.dns_message.Event)
      (split : evs = pre ++ .Record .Additional rec :: post)
      (before : ∀ e ∈ pre, DnsMessage.NotAdditionalOpt e)
      (rec_ok : DnsMessage.OptRecMatches msg rec o)

theorem firstOptRec_iff {msg : Slice U8} {evs : List fictionet_proto_dns.dns_message.Event} {o : Dns.Opt} :
    DnsMessage.FirstOptRec msg evs o ↔ FirstOptAt msg evs o :=
  (firstOptAt_iff msg evs o).symm

end DnsResponderRead
