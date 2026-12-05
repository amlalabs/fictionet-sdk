import FictionetEngineDns
import Dns.Facts.ProtoSpec
import Dns.Facts.Wire
import DnsEncoder
import DnsEngine.Effect.Names
import DnsEngine.Effect.Names.NameBytes
import DnsEngine.Effect.Query.Constants
import DnsEngine.Effect.Query.QueryWire
import DnsEngine.Effect.Codec.Span
import DnsEngine.Effect.Lib.Bind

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
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro q hq; simp [queryMessage] at hq; subst hq; exact hv
    · intro r hr; simp [queryMessage] at hr
    · intro r hr; simp [queryMessage] at hr
    · refine ⟨?_, ?_, ?_⟩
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
      Dns.Encode.opt, queryMessage, queryOpt, Dns.Wire.length_beBytes] <;> omega

theorem bytes_spec (nm : names.Name) :
    ∃ s, names.Name.bytes nm = ok s ∧ s.val = nm.wire.val.take nm.len.val ∧
      s.length = nm.len.val :=
  ⟨_, DnsEffect.Names.name_bytes_eq nm, DnsEffect.Names.nameBytes_val nm,
    DnsEffect.Names.nameBytes_length nm⟩

/-- `Scratch::new` ends: the encoder's scratch area with no chains. -/
theorem scratch_new_ok : ∃ sc, fictionet_proto_dns.dns_message.Scratch.new = ok sc := by
  unfold fictionet_proto_dns.dns_message.Scratch.new fictionet_proto_dns.dns_message.Chains.empty
  simp

theorem flags_val : query.FLAGS_RD.val = 256 := DnsEffect.Query.flags_rd_val

theorem opt_val : query.OPT.val = 41 := DnsEffect.Query.opt_val

theorem empty_start : fictionet_codec.parse.Span.EMPTY.start.val = 0 := by
  rw [DnsEffect.Codec.span_empty_start]; rfl

theorem empty_end : fictionet_codec.parse.Span.EMPTY.end.val = 0 := by
  rw [DnsEffect.Codec.span_empty_end]; rfl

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
    refine ⟨none, scratch, out, ?_⟩
    refine ⟨(DnsEffect.Query.query_wire_effect id question opt scratch out _).mpr (.invalid hb), ?_⟩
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
    -- The encoder on every message `query_wire` can build (`QueryWireMessage`).
    have hemits : ∀ msg, DnsEffect.Query.QueryWireMessage id question qb i o1 c msg →
        ∃ res sc', fictionet_proto_dns.dns_message.Message.emitter msg qb scratch =
            ok (res, sc') ∧
          match res with
          | .Ok w => Dns.Wire.MessageFits m ∧ Dns.SenderRules m ∧
            ∀ out : Slice Std.U8, (Dns.Encode.message m).length ≤ out.length →
              out.length + 65600 ≤ Usize.max →
              ∃ (k : Std.Usize) (w' : fictionet_proto_dns.dns_message.WriteMessage)
                (out' : Slice Std.U8),
                fictionet_proto_dns.dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit
                  w out = ok ((k, true), w', out') ∧
                k.val = (Dns.Encode.message m).length ∧
                (wire(out'.val)).take k.val = Dns.Encode.message m ∧
                Dns.Encodes m ((wire(out'.val)).take k.val) ∧
                out'.length = out.length
          | .Err _ => ¬ (Dns.Wire.MessageFits m ∧ Dns.SenderRules m) := by
      intro msg hm
      obtain ⟨q, hq, hqf⟩ := hm.questions
      obtain ⟨r, hr, hrf⟩ := hm.additionals
      refine DnsEncoder.emitter_rfc msg qb scratch m ?_ ?_ ?_ ?_ ?_ ?_
      · have := qb.property; scalar_tac
      · simp only [m, queryMessage]; rw [hm.id, hm.flags, flags_val]
      · rw [hq]
        refine List.forall₂_cons.mpr ⟨?_, List.Forall₂.nil⟩
        refine ⟨by rw [hqf.stop]; simp, by rw [hqf.stop, hqf.start]; exact hqdec, ?_, ?_⟩
        · rw [hqf.kind]; rfl
        · rw [hqf.cls]; rfl
      · rw [hm.answers]; exact List.Forall₂.nil
      · rw [hm.authorities]; exact List.Forall₂.nil
      · rw [hr, hc]
        cases opt with
        | none => exact List.Forall₂.nil
        | some sz =>
          refine List.forall₂_cons.mpr ⟨?_, List.Forall₂.nil⟩
          refine ⟨by rw [hrf.kind]; exact opt_val, by rw [hrf.stop]; simp,
            by rw [hrf.stop, hrf.start]; exact hodec, ?_⟩
          and_intros <;> simp [hrf.cls, hrf.ttl, hrf.data, ho1, u16Fin, empty_start, empty_end,
            decodeOptions_empty]
    obtain ⟨res, hres⟩ := DnsEffect.Query.query_wire_ends (scratch := scratch) (out := out)
      hb hqb hi hoff hcnt (fun msg hm => by
        obtain ⟨r, sc', hem, hr⟩ := hemits msg hm
        refine ⟨r, sc', hem, fun w hw => ?_⟩
        subst hw
        have hlenm : (Dns.Encode.message m).length ≤ 282 := by
          simp only [m]; rw [encode_length]; cases opt <;> simp <;> omega
        obtain ⟨k, w', out', hwr⟩ := hr.2.2 out (by omega) hmax
        exact ⟨_, hwr.1⟩)
    have hlenm : (Dns.Encode.message m).length ≤ 282 := by
      simp only [m]; rw [encode_length]; cases opt <;> simp <;> omega
    -- What `query_wire` built: the message `msg` from the octets `qb`.
    have hsame : ∀ {qb' : Slice Std.U8} {last : Std.Usize} {size : Std.U16} {count : Std.Usize}
        {msg : fictionet_proto_dns.dns_message.Message},
        DnsEffect.Query.QueryWireBuilt id question opt qb' last size count msg →
        DnsEffect.Query.QueryWireMessage id question qb i o1 c msg := by
      intro qb' last size count msg built
      have e1 : qb' = qb := DnsEffect.Lib.ok_inj (built.bytes.symm.trans hqb)
      subst e1
      have e2 : last = i := DnsEffect.Lib.ok_inj (built.sub.symm.trans hi)
      have e3 : size = o1 := DnsEffect.Lib.ok_inj (built.offered.symm.trans hoff)
      have e4 : count = c := DnsEffect.Lib.ok_inj (built.opts.symm.trans hcnt)
      subst e2 e3 e4
      exact built.message
    cases (DnsEffect.Query.query_wire_effect id question opt scratch out res).mp hres with
    | invalid valid => exact absurd (DnsEffect.Lib.ok_inj (hb.symm.trans valid)) (by decide)
    | refused built emitter =>
      have e0 := DnsEffect.Lib.ok_inj (built.bytes.symm.trans hqb)
      subst e0
      obtain ⟨r, sc', hem, hr⟩ := hemits _ (hsame built)
      rw [emitter, ok.injEq, Prod.mk.injEq] at hem
      obtain ⟨rfl, rfl⟩ := hem
      exact absurd hfs hr
    | written built emitter emit =>
      have e0 := DnsEffect.Lib.ok_inj (built.bytes.symm.trans hqb)
      subst e0
      obtain ⟨r, sc', hem, hr⟩ := hemits _ (hsame built)
      rw [emitter, ok.injEq, Prod.mk.injEq] at hem
      obtain ⟨rfl, rfl⟩ := hem
      obtain ⟨k, w', out', hwr⟩ := hr.2.2 out (by omega) hmax
      obtain ⟨hemit, hk, htake, hrest⟩ := hwr
      obtain ⟨henc, -⟩ := hrest
      have h2 := emit.symm.trans hemit
      simp only [ok.injEq, Prod.mk.injEq] at h2
      obtain ⟨⟨rfl, -⟩, -, rfl⟩ := h2
      refine ⟨_, _, _, And.intro hres ?_⟩
      refine ⟨n, hv, hflat, ?_⟩
      refine ⟨htake, henc, ?_⟩
      left
      rw [htake]; omega
    | cut built emitter emit =>
      have e0 := DnsEffect.Lib.ok_inj (built.bytes.symm.trans hqb)
      subst e0
      obtain ⟨r, sc', hem, hr⟩ := hemits _ (hsame built)
      rw [emitter, ok.injEq, Prod.mk.injEq] at hem
      obtain ⟨rfl, rfl⟩ := hem
      obtain ⟨k, w', out', hwr⟩ := hr.2.2 out (by omega) hmax
      have h2 := emit.symm.trans hwr.1
      simp at h2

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
  refine ⟨res, scratch', out', ?_⟩
  refine ⟨hq, ?_, ?_⟩
  · intro len hlen
    subst hlen
    obtain ⟨n, _, _, _hr1⟩ := hres; obtain ⟨-, henc, hfits⟩ := _hr1
    have _hqh := queryMessage_header id n question.qtype question.qclass opt
    have hqr := _hqh.qr; have hop := _hqh.opcode; have hrd := _hqh.rd
    refine ⟨hfits, queryMessage id n question.qtype question.qclass opt, henc, ?_⟩
    refine ⟨hqr, hop, hrd, ?_⟩
    refine ⟨by simp [queryMessage], by simp [queryMessage], by simp [queryMessage], ?_⟩
    cases opt <;> simp [queryMessage, queryOpt]
  · intro hnone
    subst hnone
    exact hres

end DnsQueryWire
