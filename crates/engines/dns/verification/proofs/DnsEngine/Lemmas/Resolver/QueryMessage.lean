import FictionetEngineDns
import Dns.Facts.ProtoSpec
import Dns.Facts.Wire
import DnsEngine.Inv.Responder.Run
import DnsEngine.Record.Clause.Encoder.Emitted
import DnsEngine.Record.Clause.Encoder.Mean
import DnsEngine.Record.Clause.Encoder.MessageFits
import DnsEngine.Record.Notation

/-! # The standard query the client sends, as `rfc/dns` reads it

`queryMessage` is the standard query for a question: the ID, the flag word
0x0100 (RD), the one question, and an OPT record offering the given size
when EDNS is on (`queryOpt`). `queryMessage_header` says its header is a
standard query with RD set (RFC 1035 4.1.1); `queryMessage_fits` that it fits
the wire and meets the sender rules; `encode_length` gives the length of its
encoding. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEngineNotation

namespace DnsQueryWire

/-- A sixteen-bit value as the spec's field. -/
def u16Fin (x : Std.U16) : Fin (2 ^ 16) := ⟨x.val, by scalar_tac⟩

/-- The OPT record of a query offering `size` octets (RFC 6891 6.1.2,
6.2.3): VERSION 0, DO clear, no extended RCODE, no options. -/
def queryOpt (opt : Option Std.U16) : List Dns.AdditionalRecord :=
  match opt with
  | some size => [.opt {
    udpPayloadSize := u16Fin size,
    extendedRcode := 0,
    version := 0,
    dnssecOk := false,
    z := 0,
    options := [] }]
  | none => []

/-- The standard query `id` for the question (`n`, `qtype`, `qclass`): the
header the flag word 0x0100 (RD) gives, the one question, and the OPT record
when `opt` is some. -/
def queryMessage (id : Std.U16) (n : Dns.Name) (qtype qclass : Std.U16) (opt : Option Std.U16) :
    Dns.Message :=
  { header := Dns.decodeHeader (Dns.beBytes 2 id.val ++ Dns.beBytes 2 256)
    question := [⟨n, u16Fin qtype, u16Fin qclass⟩]
    answer := []
    authority := []
    additional := queryOpt opt }

/-- The query's octets name as the spec reads them. -/
def nameOf (q : Question) : Dns.Bytes :=
  wire(q.name.wire.val.take q.name.len.val)

theorem nameOf_eq {q : Question} {n : Dns.Name} (is_ : DnsResponderRun.IsName q.name n) :
    nameOf q = n.flat := by
  have := is_.flat
  rwa [DnsEffect.Names.nameBytes_val] at this

/-- RFC 1035 4.1.1: the query's header is a query (QR clear), OPCODE 0,
RD set, RCODE 0, with the ID given. -/
structure QueryHeaderOk (id : Std.U16) (n : Dns.Name) (qtype qclass : Std.U16)
    (opt : Option Std.U16) : Prop where
  qr : (queryMessage id n qtype qclass opt).header.qr = false
  opcode : (queryMessage id n qtype qclass opt).header.opcode.val = 0
  rd : (queryMessage id n qtype qclass opt).header.rd = true
  rcode : (queryMessage id n qtype qclass opt).header.rcode.val = 0
  z : (queryMessage id n qtype qclass opt).header.z.val = 0

theorem queryMessage_header (id : Std.U16) (n : Dns.Name) (qtype qclass : Std.U16)
    (opt : Option Std.U16) :
    QueryHeaderOk id n qtype qclass opt := by
  refine {
    qr := by simp [queryMessage, Dns.decodeHeader, Dns.beBytes, Dns.octet, Dns.bits],
    opcode := by simp [queryMessage, Dns.decodeHeader, Dns.beBytes, Dns.octet, Dns.bits],
    rd := by simp [queryMessage, Dns.decodeHeader, Dns.beBytes, Dns.octet, Dns.bits],
    rcode := by simp [queryMessage, Dns.decodeHeader, Dns.beBytes, Dns.octet, Dns.bits],
    z := by simp [queryMessage, Dns.decodeHeader, Dns.beBytes, Dns.octet, Dns.bits] }

theorem flat_ne_nil (n : Dns.Name) : 1 ≤ (Dns.Name.flat n).length := by
  simp [Dns.Name.flat]

theorem flat_drop_last (n : Dns.Name) :
    (Dns.Name.flat n).drop ((Dns.Name.flat n).length - 1) = [0] := by
  simp [Dns.Name.flat]

theorem decodeOptions_empty (M : Dns.Bytes) : Dns.decodeOptions M 0 0 = .ok [] := by
  unfold Dns.decodeOptions; simp

theorem queryMessage_fits (id : Std.U16) (n : Dns.Name) (hv : Dns.Name.Valid n)
    (qtype qclass : Std.U16) (opt : Option Std.U16) :
    Dns.Wire.MessageFits (queryMessage id n qtype qclass opt) ∧
      Dns.SenderRules (queryMessage id n qtype qclass opt) := by
  have _hqh := queryMessage_header id n qtype qclass opt
  have hrc := _hqh.rcode; have hz := _hqh.z
  constructor
  · refine DnsEncoderFields.messageFits_iff.mpr
      { questions := ?_, answers := ?_, authorities := ?_, additionals := ?_, opt_count := ?_,
        counts := ?_ }
    · intro q hq; simp [queryMessage] at hq; subst hq; exact hv
    · intro r hr; simp [queryMessage] at hr
    · intro r hr; simp [queryMessage] at hr
    · intro a ha
      cases opt with
      | none => simp [queryMessage, queryOpt] at ha
      | some s =>
        simp [queryMessage, queryOpt] at ha; subst ha
        simp [Dns.Wire.AddFits, Dns.Wire.OptFits]
    · cases opt <;> simp [queryMessage, queryOpt, Dns.optCount]
    · cases opt <;> simp [Dns.CountsFit, queryMessage, queryOpt]
  · cases opt
    all_goals (refine ⟨by omega, ?_⟩; and_intros)
    all_goals simp_all [queryMessage, queryOpt, Dns.Message.rcode, Dns.Message.opt?,
      Dns.Message.records, Dns.Message.additionalRRs, Dns.Rcode.baseLimit, Dns.isTsigOrSig0]
    intro pre x post h hx
    rcases pre with _ | ⟨a, rest⟩
    · simp only [List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, -⟩ := h
      simp at hx
    · simp at h

theorem encode_length (id : Std.U16) (n : Dns.Name) (qtype qclass : Std.U16)
    (opt : Option Std.U16) :
    (Dns.Encode.message (queryMessage id n qtype qclass opt)).length =
      12 + (Dns.Name.flat n).length + 4 + (match opt with | some _ => 11 | none => 0) := by
  cases opt <;>
    simp [Dns.Encode.message, Dns.Encode.header, Dns.Encode.question, Dns.Encode.additional,
      Dns.Encode.opt, queryMessage, queryOpt] <;> omega

theorem root_valid : Dns.Name.Valid ([] : Dns.Name) := by
  simp [Dns.Name.Valid, Dns.Name.wireLength]

end DnsQueryWire
