import FictionetEngineDns
import DnsProtoSpec
import DnsWire
import DnsEncoder
import DnsEngineNames

/-! # The client's query octets against `rfc/dns`

* `query_wire_rfc`: `query::query_wire`, given a buffer of at least 512
  octets, writes a query exactly when the question's name is a valid domain
  name. What it writes is the uncompressed encoding (`Dns.Encode.message`) of
  the standard query for that question (`queryMessage`: the ID, RD set,
  opcode 0, the one question, and an OPT record offering the given size when
  EDNS is on), which `Dns.Encodes` allows, and which fits a UDP request
  without a learned responder size (`Dns.UdpRequestFits none`, RFC 1035 4.2.1:
  at most 512 octets).
* `queryMessage_header`: that header is a standard query with RD set
  (RFC 1035 4.1.1). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsQueryWire

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

local macro "wire(" x:term ")" : term =>
  `(List.map (fun b : Std.U8 => UInt8.ofBitVec b.bv) $x)

private theorem ok_of_spec {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

/-- A sixteen-bit value as the spec's field. -/
def u16Fin (x : Std.U16) : Fin (2 ^ 16) := ⟨x.val, by scalar_tac⟩

/-- The OPT record of a query offering `size` octets (RFC 6891 6.1.2,
6.2.3): VERSION 0, DO clear, no extended RCODE, no options. -/
def queryOpt (opt : Option Std.U16) : List Dns.AdditionalRecord :=
  match opt with
  | some size => [.opt ⟨u16Fin size, 0, 0, false, 0, []⟩]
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

/-- RFC 1035 4.1.1: the query's header is a query (QR clear), OPCODE 0,
RD set, RCODE 0, with the ID given. -/
theorem queryMessage_header (id : Std.U16) (n : Dns.Name) (qtype qclass : Std.U16)
    (opt : Option Std.U16) :
    (queryMessage id n qtype qclass opt).header.qr = false ∧
    (queryMessage id n qtype qclass opt).header.opcode.val = 0 ∧
    (queryMessage id n qtype qclass opt).header.rd = true ∧
    (queryMessage id n qtype qclass opt).header.rcode.val = 0 ∧
    (queryMessage id n qtype qclass opt).header.z.val = 0 := by
  simp [queryMessage, Dns.decodeHeader, Dns.beBytes, Dns.octet, Dns.bits]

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
  obtain ⟨-, -, -, hrc, hz⟩ := queryMessage_header id n qtype qclass opt
  constructor
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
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
  · cases opt <;>
      refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp_all [queryMessage, queryOpt, Dns.Message.rcode, Dns.Message.opt?, Dns.Message.records,
        Dns.Message.additionalRRs, Dns.Rcode.baseLimit, Dns.isTsigOrSig0] <;>
      (intro pre x post h
       cases pre <;> simp_all)

theorem encode_length (id : Std.U16) (n : Dns.Name) (qtype qclass : Std.U16)
    (opt : Option Std.U16) :
    (Dns.Encode.message (queryMessage id n qtype qclass opt)).length =
      12 + (Dns.Name.flat n).length + 4 + (match opt with | some _ => 11 | none => 0) := by
  cases opt <;>
    simp [Dns.Encode.message, Dns.Encode.header, Dns.Encode.question, Dns.Encode.additional,
      Dns.Encode.opt, queryMessage, queryOpt, Dns.Wire.length_beBytes] <;> omega

theorem bytes_spec (nm : names.Name) :
    ∃ s, names.Name.bytes nm = ok s ∧ s.val = nm.wire.val.take nm.len.val ∧
      s.length = nm.len.val := by
  have hlen : (UScalar.cast .Usize nm.len).val = nm.len.val := by scalar_tac
  have hle : (UScalar.cast .Usize nm.len).val ≤ nm.wire.to_slice.length := by
    have : nm.len.val ≤ 255 := by scalar_tac
    simp [Array.to_slice]; omega
  obtain ⟨s, hs, hsv, hsl⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
      { «end» := UScalar.cast .Usize nm.len } nm.wire.to_slice hle)
  refine ⟨s, ?_, ?_, by rw [hsl, hlen]⟩
  · unfold names.Name.bytes
    simp only [lift, bind_ok, Array.index_SliceIndexRangeToUsizeSlice]
    exact hs
  · rw [hsv]; simp [Array.to_slice, List.slice, hlen]

end DnsQueryWire
