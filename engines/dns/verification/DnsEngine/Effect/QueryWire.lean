import FictionetEngineDns
import Dns.Facts.ProtoSpec
import Dns.Facts.Wire
import DnsEncoder
import DnsEngine.Effect.Names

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
  · refine ⟨?_, ?_, ?_, ⟨?_, ?_, ?_⟩⟩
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
    all_goals refine ⟨by omega, ?_, ?_, ⟨?_, ?_, ?_, ⟨?_, ?_, ?_, ⟨?_, ?_, ?_⟩⟩⟩⟩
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

theorem index_to {T : Type} (a : Array T 1#usize) (k : Std.Usize) (hk : k.val ≤ 1) :
    ∃ s, core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice T)) a { «end» := k } =
        ok s ∧ s.val = a.val.take k.val := by
  obtain ⟨s, hs, hsv, -⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := k }
      a.to_slice (by simp [Array.to_slice]; omega))
  refine ⟨s, by rw [Array.index_SliceIndexRangeToUsizeSlice]; exact hs, ?_⟩
  rw [hsv]; simp [Array.to_slice, List.slice]

/-- `Scratch::new` ends: the encoder's scratch area with no chains. -/
theorem scratch_new_ok : ∃ sc, fictionet_proto_dns.dns_message.Scratch.new = ok sc := by
  unfold fictionet_proto_dns.dns_message.Scratch.new fictionet_proto_dns.dns_message.Chains.empty
  simp

/-- One step of a `do` block on a value with a pair inside: when the value is
`ok (a, c)` with `P a c`, and the rest of the block ends for every such
pair, the block ends. -/
private theorem emit_step {α γ δ ε : Type} {x : Result (α × γ)}
    {k : α × γ → Result (δ × γ × ε)} {P : α → γ → Prop} {Q : δ → γ → ε → Prop}
    (hx : ∃ a c, x = ok (a, c) ∧ P a c)
    (hk : ∀ a c, P a c → ∃ d c' e, k (a, c) = ok (d, c', e) ∧ Q d c' e) :
    ∃ d c' e, (x >>= k) = ok (d, c', e) ∧ Q d c' e := by
  obtain ⟨a, c, hx, hp⟩ := hx
  rw [hx]
  simp only [bind_tc_ok]
  exact hk a c hp

theorem flags_val : query.FLAGS_RD.val = 256 := by unfold query.FLAGS_RD; rfl

theorem opt_val : query.OPT.val = 41 := by unfold query.OPT; rfl

theorem empty_start : fictionet_codec.parse.Span.EMPTY.start.val = 0 := by
  unfold fictionet_codec.parse.Span.EMPTY; rfl

theorem empty_end : fictionet_codec.parse.Span.EMPTY.end.val = 0 := by
  unfold fictionet_codec.parse.Span.EMPTY; rfl

theorem root_valid : Dns.Name.Valid ([] : Dns.Name) := by
  simp [Dns.Name.Valid, Dns.Name.wireLength]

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
  obtain ⟨b, hb, hbiff⟩ := DnsEngineNames.name_valid_rfc question.name
  cases b with
  | false =>
    refine ⟨none, scratch, out, ⟨by simp [query.query_wire, hb], ?_⟩⟩
    intro h; exact absurd (hbiff.mpr h) (by decide)
  | true =>
    obtain ⟨n, hv, hflat⟩ := hbiff.mp rfl
    obtain ⟨qb, hqb, hqbv, hqbl⟩ := bytes_spec question.name
    have hqw : wire(qb.val) = Dns.Name.flat n := by rw [hqbv]; exact hflat
    have hqlen : qb.length = (Dns.Name.flat n).length := by
      rw [← hqw, List.length_map]
    have h1 : 1 ≤ qb.length := by rw [hqlen]; exact flat_ne_nil n
    have h255 : qb.length ≤ 255 := by rw [hqbl]; scalar_tac
    obtain ⟨i, hi, hiv⟩ := ok_of_spec (Usize.sub_spec (x := Slice.len qb) (y := 1#usize)
      (by simp; omega))
    have hiv' : i.val = qb.length - 1 := by simp at hiv; exact hiv.1
    obtain ⟨o1, hoff, ho1⟩ : ∃ o1, query.offered opt = ok o1 ∧
        o1 = (match opt with | some s => s | none => 512#u16) := by
      cases opt <;> exact ⟨_, rfl, rfl⟩
    obtain ⟨c, hcnt, hc⟩ : ∃ c, query.opt_count opt = ok c ∧
        c.val = (match opt with | some _ => 1 | none => 0) := by
      cases opt <;> exact ⟨_, rfl, rfl⟩
    let m := queryMessage id n question.qtype question.qclass opt
    have hspec : List.map (fun b : Std.U8 => UInt8.ofBitVec b.bv) qb.val = Dns.Name.flat n := hqw
    have hqdec : ∃ t, Dns.decodeName (List.map (fun b : Std.U8 => UInt8.ofBitVec b.bv) qb.val) []
        (Slice.len qb).val (0#usize).val = .ok (n, (Slice.len qb).val, t) := by
      obtain ⟨t, ht⟩ := Dns.Wire.decodeName_flat (Dns.Name.flat n) [] hv (p := 0)
        (limit := (Dns.Name.flat n).length) ⟨[], by simp⟩ (by simp)
      refine ⟨t, ?_⟩
      rw [hspec, Slice.len_val, hqlen]; simpa using ht
    have hodec : ∃ t, Dns.decodeName (List.map (fun b : Std.U8 => UInt8.ofBitVec b.bv) qb.val) []
        (Slice.len qb).val i.val = .ok ([], (Slice.len qb).val, t) := by
      have hat : Dns.Wire.At (Dns.Name.flat n) ((Dns.Name.flat n).length - 1)
          (Dns.Name.flat ([] : Dns.Name)) :=
        ⟨[], by rw [flat_drop_last]; simp [Dns.Name.flat]⟩
      obtain ⟨t, ht⟩ := Dns.Wire.decodeName_flat (Dns.Name.flat n) [] root_valid
        (p := (Dns.Name.flat n).length - 1) (limit := (Dns.Name.flat n).length) hat
        (by simp [Dns.Name.flat])
      refine ⟨t, ?_⟩
      rw [hspec, Slice.len_val, hqlen, hiv', hqlen]
      have hl : (Dns.Name.flat n).length - 1 + (Dns.Name.flat ([] : Dns.Name)).length =
          (Dns.Name.flat n).length := by
        simp [Dns.Name.flat]
      rw [ht, hl]
    have hfs := queryMessage_fits id n hv question.qtype question.qclass opt
    -- The code's own question, OPT record and message: named from the translation.
    unfold query.query_wire
    simp only [hb, ↓reduceIte, hqb, bind_ok, hi, hoff, hcnt, lift]
    generalize hra : Array.make 1#usize [(_ : fictionet_proto_dns.dns_message.Record)] _ = ra
    have hrv := congrArg (fun a : Array fictionet_proto_dns.dns_message.Record 1#usize => a.val) hra
    simp only [Array.make_val] at hrv
    obtain ⟨s1, hs1, hs1v⟩ := index_to ra 0#usize (by simp)
    obtain ⟨s2, hs2, hs2v⟩ := index_to ra c (by rw [hc]; cases opt <;> simp)
    rw [hs1, hs2]
    simp only [bind_ok]
    refine emit_step (DnsEncoder.emitter_rfc _ qb scratch m ?_ ?_ ?_ ?_ ?_ ?_) ?_
    · have := qb.property; scalar_tac
    · simp only [m, queryMessage]; rw [flags_val]
    · refine List.forall₂_cons.mpr ⟨?_, List.Forall₂.nil⟩
      exact ⟨by simp, hqdec, rfl, rfl⟩
    · rw [hs1v]; exact List.Forall₂.nil
    · rw [hs1v]; exact List.Forall₂.nil
    · rw [hs2v, hc, ← hrv]
      cases opt with
      | none => exact List.Forall₂.nil
      | some sz =>
        refine List.forall₂_cons.mpr ⟨?_, List.Forall₂.nil⟩
        refine ⟨opt_val, by simp, hodec, ⟨by simp [ho1, u16Fin], ?_, ?_, ⟨?_, ?_, ?_, ⟨?_, ?_⟩⟩⟩⟩ <;>
          simp [empty_start, empty_end, decodeOptions_empty]
    · intro res sc' hres
      cases res with
      | Err e => exact absurd hfs hres
      | Ok w =>
        obtain ⟨-, -, hwrite⟩ := hres
        have hlenm : (Dns.Encode.message m).length ≤ 282 := by
          simp only [m]; rw [encode_length]; cases opt <;> simp <;> omega
        obtain ⟨k, w', out', _hr3⟩ := hwrite out (by omega) hmax
        obtain ⟨hemit, hk, htake, _hr4⟩ := _hr3
        obtain ⟨henc, -⟩ := _hr4
        refine ⟨some k, sc', out', ⟨?_, n, hv, ⟨hflat, htake, henc, ?_⟩⟩⟩
        · simp [hemit]
        · left
          rw [htake]; omega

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
  obtain ⟨res, scratch', out', _hr2⟩ := query_wire_rfc id question opt scratch out hout hmax
  obtain ⟨hq, hres⟩ := _hr2
  refine ⟨res, scratch', out', ⟨hq, ?_, ?_⟩⟩
  · intro len hlen
    subst hlen
    obtain ⟨n, _, _, _hr1⟩ := hres; obtain ⟨-, henc, hfits⟩ := _hr1
    have _hqh := queryMessage_header id n question.qtype question.qclass opt
    have hqr := _hqh.qr; have hop := _hqh.opcode; have hrd := _hqh.rd
    refine ⟨hfits, queryMessage id n question.qtype question.qclass opt, henc, ⟨hqr, hop, hrd, ⟨by simp [queryMessage], by simp [queryMessage], by simp [queryMessage], ?_⟩⟩⟩
    cases opt <;> simp [queryMessage, queryOpt]
  · intro hnone
    subst hnone
    exact hres

end DnsQueryWire
