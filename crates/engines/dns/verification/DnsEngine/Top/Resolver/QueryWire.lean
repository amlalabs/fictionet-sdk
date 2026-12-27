import FictionetEngineDns
import Dns.Facts.ProtoSpec
import DnsEngine.Lemmas.Resolver.QueryMessage
import DnsEngine.Lemmas.Resolver.QueryWire
import DnsEngine.Record.Clause.QueryWire
import DnsEngine.Record.Notation

/-! # The client's query octets against `rfc/dns`

* `query_wire_rfc`: `query::query_wire`, given a buffer of at least 512
  octets, writes a query exactly when the question's name is a valid domain
  name; the octets are the uncompressed encoding of the standard query for
  the question, which `Dns.Encodes` allows, and they fit a UDP request
  (`Dns.UdpRequestFits none`, RFC 1035 4.1, 4.1.1, 4.2.1, RFC 6891 6.1.2).
* `query_wire_fits_rfc`: every query the client writes fits a UDP request
  and is a standard query the spec's encoder allows (RFC 1035 4.2.1,
  RFC 6891 6.2.4). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEngineNotation

namespace DnsQueryWire

/-- RFC 1035 4.1, 4.1.1, 4.2.1 and RFC 6891 6.1.2: given a buffer of at least
512 octets, `query_wire` writes a query exactly when the question's name is a
valid domain name. The octets it writes are the uncompressed encoding of the
standard query for the question (`queryMessage`), which `Dns.Encodes` allows,
and they fit a UDP request (`Dns.UdpRequestFits none`: at most 512 octets). -/
theorem query_wire_rfc (id : Std.U16) (question : Question) (opt : Option Std.U16)
    (scratch : fictionet_proto_dns.dns_message.Scratch) (out : Slice Std.U8)
    (hout : 512 ≤ out.length) (hmax : out.length + 65600 ≤ Usize.max) :
    ∃ res scratch' out', query.query_wire id question opt scratch out = ok (res, scratch', out') ∧
      match res with
      | some len => ∃ n, Dns.Name.Valid n ∧ nameOf question = Dns.Name.flat n ∧
          (wire(out'.val)).take len.val =
            Dns.Encode.message (queryMessage id n question.qtype question.qclass opt) ∧
          Dns.Encodes (queryMessage id n question.qtype question.qclass opt)
            ((wire(out'.val)).take len.val) ∧
          Dns.UdpRequestFits none ((wire(out'.val)).take len.val)
      | none => ¬ ∃ n, Dns.Name.Valid n ∧ nameOf question = Dns.Name.flat n := by
  obtain ⟨res, scratch', out', hq⟩ := query_wire_named id question opt scratch out hout hmax
  refine ⟨res, scratch', out', wire_answer_iff.mpr
    { run := hq.run, answer := ?_ }⟩
  cases res with
  | some len =>
    obtain ⟨n, hw⟩ := hq.written len rfl
    exact ⟨n, wire_written_iff.mpr hw⟩
  | none => exact hq.refused rfl

/-- RFC 1035 4.2.1, RFC 6891 6.2.4: every query the client writes for UDP fits
a UDP request with no responder payload size learned (`Dns.UdpRequestFits
none`: at most 512 octets), and is a standard query the spec's encoder allows
(`Dns.Encodes`): QR clear, OPCODE 0, RD set, one question, no answer or
authority records, at most one additional record (its OPT). It writes nothing
only for a name that is not a valid domain name. The statement names only the
RFC spec and the translation, as the acceptance test asks. -/
theorem query_wire_fits_rfc (id : Std.U16) (question : Question) (opt : Option Std.U16)
    (scratch : fictionet_proto_dns.dns_message.Scratch) (out : Slice Std.U8)
    (hout : 512 ≤ out.length) (hmax : out.length + 65600 ≤ Usize.max) :
    ∃ res scratch' out', query.query_wire id question opt scratch out = ok (res, scratch', out') ∧
      (∀ len, res = some len →
        Dns.UdpRequestFits none ((wire(out'.val)).take len.val) ∧
        ∃ m : Dns.Message, Dns.Encodes m ((wire(out'.val)).take len.val) ∧
          m.header.qr = false ∧ m.header.opcode.val = 0 ∧ m.header.rd = true ∧
          m.question.length = 1 ∧ m.answer = [] ∧ m.authority = [] ∧ m.additional.length ≤ 1) ∧
      (res = none → ¬ ∃ n, Dns.Name.Valid n ∧
        wire(question.name.wire.val.take question.name.len.val) = Dns.Name.flat n) := by
  obtain ⟨res, scratch', out', hq⟩ := query_wire_named id question opt scratch out hout hmax
  refine ⟨res, scratch', out', fits_answer_iff.mpr
    { run := hq.run, written := fun len hlen => ?_, refused := hq.refused }⟩
  obtain ⟨n, hw⟩ := hq.written len hlen
  have _hqh := queryMessage_header id n question.qtype question.qclass opt
  refine ⟨hw.fits, queryMessage id n question.qtype question.qclass opt,
    standard_query_iff.mpr
    { encodes := hw.encodes, qr := _hqh.qr, opcode := _hqh.opcode, rd := _hqh.rd
      one_question := by simp [queryMessage], no_answer := by simp [queryMessage]
      no_authority := by simp [queryMessage], additional := ?_ }⟩
  cases opt <;> simp [queryMessage, queryOpt]

end DnsQueryWire
