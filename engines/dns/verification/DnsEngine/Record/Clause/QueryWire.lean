import FictionetEngineDns
import Dns.Facts.ProtoSpec
import DnsEngine.Lemmas.Resolver.QueryMessage
import DnsEngine.Record.Notation

/-! # What the `query_wire` theorems state, by name

`DnsQueryWire.query_wire_rfc` and `query_wire_fits_rfc` state what
`query::query_wire` wrote as conjunctions. `WireWritten` and `WireAnswer`
name the parts of `query_wire_rfc`, `StandardQuery` and `FitsAnswer` those of
`query_wire_fits_rfc`; each `_iff` says the structure is the conjunction. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEngineNotation

namespace DnsQueryWire

/-- What `query_wire` wrote into `out'` as `len` octets: the encoding of the
standard query for a valid name `n` of the question, which `Dns.Encodes`
allows and which fits a UDP request with no learned responder size. -/
structure WireWritten (id : Std.U16) (question : Question) (opt : Option Std.U16) (out' : Slice Std.U8)
    (len : Std.Usize) (n : Dns.Name) : Prop where
  /-- The name is valid. -/
  valid : Dns.Name.Valid n
  /-- It is the question's name. -/
  name_eq : nameOf question = Dns.Name.flat n
  /-- The octets are the query's encoding. -/
  encoded : (wire(out'.val)).take len.val =
    Dns.Encode.message (queryMessage id n question.qtype question.qclass opt)
  /-- The spec's encoder allows them. -/
  encodes : Dns.Encodes (queryMessage id n question.qtype question.qclass opt)
    ((wire(out'.val)).take len.val)
  /-- They fit a UDP request. -/
  fits : Dns.UdpRequestFits none ((wire(out'.val)).take len.val)

theorem wire_written_iff {id : Std.U16} {question : Question} {opt : Option Std.U16}
    {out' : Slice Std.U8} {len : Std.Usize} {n : Dns.Name} :
    (Dns.Name.Valid n ∧ nameOf question = Dns.Name.flat n ∧
      (wire(out'.val)).take len.val =
        Dns.Encode.message (queryMessage id n question.qtype question.qclass opt) ∧
      Dns.Encodes (queryMessage id n question.qtype question.qclass opt)
        ((wire(out'.val)).take len.val) ∧
      Dns.UdpRequestFits none ((wire(out'.val)).take len.val)) ↔
      WireWritten id question opt out' len n := by
  constructor
  · rintro ⟨valid, name_eq, encoded, encodes, fits⟩
    exact { valid, name_eq, encoded, encodes, fits }
  · intro h
    exact ⟨h.valid, h.name_eq, h.encoded, h.encodes, h.fits⟩

/-- What `query_wire_rfc` states of the call, by name: it ran, and what it
answered. -/
structure WireAnswer (id : Std.U16) (question : Question) (opt : Option Std.U16)
    (scratch : fictionet_proto_dns.dns_message.Scratch) (out : Slice Std.U8) (res : Option Std.Usize)
    (scratch' : fictionet_proto_dns.dns_message.Scratch) (out' : Slice Std.U8) : Prop where
  /-- The call and its answer. -/
  run : query.query_wire id question opt scratch out = ok (res, scratch', out')
  /-- A query written exactly for a valid name. -/
  answer : match (generalizing := false) res with
    | some len => ∃ n, Dns.Name.Valid n ∧ nameOf question = Dns.Name.flat n ∧
        (wire(out'.val)).take len.val =
          Dns.Encode.message (queryMessage id n question.qtype question.qclass opt) ∧
        Dns.Encodes (queryMessage id n question.qtype question.qclass opt)
          ((wire(out'.val)).take len.val) ∧
        Dns.UdpRequestFits none ((wire(out'.val)).take len.val)
    | none => ¬ ∃ n, Dns.Name.Valid n ∧ nameOf question = Dns.Name.flat n

theorem wire_answer_iff {id : Std.U16} {question : Question} {opt : Option Std.U16}
    {scratch : fictionet_proto_dns.dns_message.Scratch} {out : Slice Std.U8} {res : Option Std.Usize}
    {scratch' : fictionet_proto_dns.dns_message.Scratch} {out' : Slice Std.U8} :
    (query.query_wire id question opt scratch out = ok (res, scratch', out') ∧
      match (generalizing := false) res with
      | some len => ∃ n, Dns.Name.Valid n ∧ nameOf question = Dns.Name.flat n ∧
          (wire(out'.val)).take len.val =
            Dns.Encode.message (queryMessage id n question.qtype question.qclass opt) ∧
          Dns.Encodes (queryMessage id n question.qtype question.qclass opt)
            ((wire(out'.val)).take len.val) ∧
          Dns.UdpRequestFits none ((wire(out'.val)).take len.val)
      | none => ¬ ∃ n, Dns.Name.Valid n ∧ nameOf question = Dns.Name.flat n) ↔
      WireAnswer id question opt scratch out res scratch' out' := by
  constructor
  · rintro ⟨run, answer⟩
    exact { run, answer }
  · intro h
    exact ⟨h.run, h.answer⟩

/-- What `query_wire_fits_rfc` states of a written query, by name: the
message `m` the octets encode is a standard query (QR clear, OPCODE 0, RD
set, one question, no answer or authority records, at most one additional
record). -/
structure StandardQuery (b : Dns.Bytes) (m : Dns.Message) : Prop where
  /-- The spec's encoder allows the octets for `m`. -/
  encodes : Dns.Encodes m b
  /-- QR is clear. -/
  qr : m.header.qr = false
  /-- OPCODE is 0. -/
  opcode : m.header.opcode.val = 0
  /-- RD is set. -/
  rd : m.header.rd = true
  /-- One question. -/
  one_question : m.question.length = 1
  /-- No answer records. -/
  no_answer : m.answer = []
  /-- No authority records. -/
  no_authority : m.authority = []
  /-- At most one additional record. -/
  additional : m.additional.length ≤ 1

theorem standard_query_iff {b : Dns.Bytes} {m : Dns.Message} :
    (Dns.Encodes m b ∧
      m.header.qr = false ∧ m.header.opcode.val = 0 ∧ m.header.rd = true ∧
      m.question.length = 1 ∧ m.answer = [] ∧ m.authority = [] ∧ m.additional.length ≤ 1) ↔
      StandardQuery b m := by
  constructor
  · rintro ⟨encodes, qr, opcode, rd, one_question, no_answer, no_authority, additional⟩
    exact { encodes, qr, opcode, rd, one_question, no_answer, no_authority, additional }
  · intro h
    exact ⟨h.encodes, h.qr, h.opcode, h.rd, h.one_question, h.no_answer, h.no_authority,
      h.additional⟩

/-- What `query_wire_fits_rfc` states of the call, by name. -/
structure FitsAnswer (id : Std.U16) (question : Question) (opt : Option Std.U16)
    (scratch : fictionet_proto_dns.dns_message.Scratch) (out : Slice Std.U8) (res : Option Std.Usize)
    (scratch' : fictionet_proto_dns.dns_message.Scratch) (out' : Slice Std.U8) : Prop where
  /-- The call and its answer. -/
  run : query.query_wire id question opt scratch out = ok (res, scratch', out')
  /-- A written query fits UDP and is a standard query. -/
  written : ∀ len, res = some len →
    Dns.UdpRequestFits none ((wire(out'.val)).take len.val) ∧
    ∃ m : Dns.Message, Dns.Encodes m ((wire(out'.val)).take len.val) ∧
      m.header.qr = false ∧ m.header.opcode.val = 0 ∧ m.header.rd = true ∧
      m.question.length = 1 ∧ m.answer = [] ∧ m.authority = [] ∧ m.additional.length ≤ 1
  /-- Nothing is written only for a name that is not valid. -/
  refused : res = none → ¬ ∃ n, Dns.Name.Valid n ∧
    wire(question.name.wire.val.take question.name.len.val) = Dns.Name.flat n

theorem fits_answer_iff {id : Std.U16} {question : Question} {opt : Option Std.U16}
    {scratch : fictionet_proto_dns.dns_message.Scratch} {out : Slice Std.U8} {res : Option Std.Usize}
    {scratch' : fictionet_proto_dns.dns_message.Scratch} {out' : Slice Std.U8} :
    (query.query_wire id question opt scratch out = ok (res, scratch', out') ∧
      (∀ len, res = some len →
        Dns.UdpRequestFits none ((wire(out'.val)).take len.val) ∧
        ∃ m : Dns.Message, Dns.Encodes m ((wire(out'.val)).take len.val) ∧
          m.header.qr = false ∧ m.header.opcode.val = 0 ∧ m.header.rd = true ∧
          m.question.length = 1 ∧ m.answer = [] ∧ m.authority = [] ∧ m.additional.length ≤ 1) ∧
      (res = none → ¬ ∃ n, Dns.Name.Valid n ∧
        wire(question.name.wire.val.take question.name.len.val) = Dns.Name.flat n)) ↔
      FitsAnswer id question opt scratch out res scratch' out' := by
  constructor
  · rintro ⟨run, written, refused⟩
    exact { run, written, refused }
  · intro h
    exact ⟨h.run, h.written, h.refused⟩

end DnsQueryWire
