import FictionetEngineDns
import Dns.Facts.ProtoSpec

/-! # The rows `DnsEncoder.emitter_rfc` reads, by name

`DnsEncoder.emitter_rfc` takes, for each question and each OPT record of the
message it emits, a conjunction of facts about the row the encoder reads.
`QuestionRow` and `OptRow` name those facts; `question_row_iff` and
`opt_row_iff` say they are the conjunctions. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsQueryWire

/-- The question row the encoder reads (`DnsEncoder.emitter_rfc`'s `hq`): in
the octets `bytes`, the name at `q.name` decodes as `x.qname`, and the type
and class are `x`'s. -/
structure QuestionRow (bytes : Slice Std.U8) (q : fictionet_proto_dns.dns_message.Question)
    (x : Dns.Question) : Prop where
  /-- The name ends within the octets. -/
  name_end : q.name.wire.end.val ≤ bytes.length
  /-- The name decodes as `x.qname`. -/
  qname : ∃ t, Dns.decodeName (List.map (fun b : Std.U8 => UInt8.ofBitVec b.bv) bytes.val) []
    q.name.wire.end.val q.name.wire.start.val = .ok (x.qname, q.name.wire.end.val, t)
  /-- The type. -/
  qtype : x.qtype.val = q.kind.val
  /-- The class. -/
  qclass : x.qclass.val = q.class.val

theorem question_row_iff {bytes : Slice Std.U8} {q : fictionet_proto_dns.dns_message.Question}
    {x : Dns.Question} :
    (q.name.wire.end.val ≤ bytes.length ∧
      (∃ t, Dns.decodeName (List.map (fun b : Std.U8 => UInt8.ofBitVec b.bv) bytes.val) []
        q.name.wire.end.val q.name.wire.start.val = .ok (x.qname, q.name.wire.end.val, t)) ∧
      x.qtype.val = q.kind.val ∧ x.qclass.val = q.class.val) ↔ QuestionRow bytes q x := by
  constructor
  · rintro ⟨name_end, qname, qtype, qclass⟩
    exact { name_end, qname, qtype, qclass }
  · intro h
    exact ⟨h.name_end, h.qname, h.qtype, h.qclass⟩

/-- The OPT row the encoder reads (`DnsEncoder.emitter_rfc`'s `har` for an OPT
record `o`). -/
structure OptRow (bytes : Slice Std.U8) (r : fictionet_proto_dns.dns_message.Record) (o : Dns.Opt) :
    Prop where
  /-- TYPE 41. -/
  kind : r.kind.val = 41
  /-- The owner name ends within the octets. -/
  name_end : r.name.wire.end.val ≤ bytes.length
  /-- The owner name is the root. -/
  root : ∃ t, Dns.decodeName (List.map (fun b : Std.U8 => UInt8.ofBitVec b.bv) bytes.val) []
    r.name.wire.end.val r.name.wire.start.val = .ok ([], r.name.wire.end.val, t)
  /-- CLASS is the UDP payload size. -/
  payload : o.udpPayloadSize.val = r.class.val
  /-- The extended RCODE. -/
  rcode : o.extendedRcode.val = r.ttl.val / 2 ^ 24
  /-- VERSION. -/
  version : o.version.val = r.ttl.val / 2 ^ 16 % 2 ^ 8
  /-- The DO bit. -/
  dnssec_ok : o.dnssecOk = (r.ttl.val / 2 ^ 15 % 2 == 1)
  /-- Z. -/
  z : o.z.val = r.ttl.val % 2 ^ 15
  /-- The data span is ordered. -/
  data_le : r.data.start.val ≤ r.data.end.val
  /-- The data ends within the octets. -/
  data_end : r.data.end.val ≤ bytes.length
  /-- The data decodes as the options. -/
  options : Dns.decodeOptions (List.map (fun b : Std.U8 => UInt8.ofBitVec b.bv) bytes.val)
    r.data.end.val r.data.start.val = .ok o.options

theorem opt_row_iff {bytes : Slice Std.U8} {r : fictionet_proto_dns.dns_message.Record}
    {o : Dns.Opt} :
    (r.kind.val = 41 ∧ r.name.wire.end.val ≤ bytes.length ∧
      (∃ t, Dns.decodeName (List.map (fun b : Std.U8 => UInt8.ofBitVec b.bv) bytes.val) []
        r.name.wire.end.val r.name.wire.start.val = .ok ([], r.name.wire.end.val, t)) ∧
      o.udpPayloadSize.val = r.class.val ∧ o.extendedRcode.val = r.ttl.val / 2 ^ 24 ∧
      o.version.val = r.ttl.val / 2 ^ 16 % 2 ^ 8 ∧ o.dnssecOk = (r.ttl.val / 2 ^ 15 % 2 == 1) ∧
      o.z.val = r.ttl.val % 2 ^ 15 ∧
      r.data.start.val ≤ r.data.end.val ∧ r.data.end.val ≤ bytes.length ∧
      Dns.decodeOptions (List.map (fun b : Std.U8 => UInt8.ofBitVec b.bv) bytes.val)
        r.data.end.val r.data.start.val = .ok o.options) ↔ OptRow bytes r o := by
  constructor
  · rintro ⟨kind, name_end, root, payload, rcode, version, dnssec_ok, z, data_le, data_end, options⟩
    exact { kind, name_end, root, payload, rcode, version, dnssec_ok, z, data_le, data_end, options }
  · intro h
    exact ⟨h.kind, h.name_end, h.root, h.payload, h.rcode, h.version, h.dnssec_ok, h.z,
      h.data_le, h.data_end, h.options⟩

end DnsQueryWire
