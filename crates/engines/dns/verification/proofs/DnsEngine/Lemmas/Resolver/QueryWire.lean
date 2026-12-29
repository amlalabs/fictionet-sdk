import FictionetEngineDns
import Dns.Facts.ProtoSpec
import Dns.Facts.Wire
import DnsEncoder
import DnsEngine.Effect.Lib.Bind
import DnsEngine.Record.Clause.Encoder.Emitted
import DnsEngine.Record.Clause.Encoder.Mean
import DnsEngine.Record.Clause.Encoder.MessageFits
import DnsEngine.Effect.Names.NameBytes
import DnsEngine.Effect.Query.Constants
import DnsEngine.Effect.Query.Offered
import DnsEngine.Effect.Query.OptCount
import DnsEngine.Effect.Query.QueryWire
import DnsEngine.Effect.Codec.Span
import DnsEngine.Lemmas.Names.NameValid
import DnsEngine.Lemmas.Resolver.QueryMessage
import DnsEngine.Record.Clause.EmitterRows
import DnsEngine.Record.Clause.QueryWire
import DnsEngine.Record.Notation

/-! # The client's query octets, by name

`query_wire_named`: `query::query_wire`, given a buffer of at least 512
octets, writes a query exactly when the question's name is a valid domain
name (`QueryWireOut`). What it writes is the uncompressed encoding of the
standard query for that question (`queryMessage`), which `Dns.Encodes`
allows, and which fits a UDP request without a learned responder size
(`WireWritten`). The encoder is read through `DnsEncoder.emitter_rfc`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEngineNotation

namespace DnsQueryWire

/-- What `query_wire` answered (`res`, `scratch'`, `out'`): a query written
exactly for a question whose name is a valid domain name. -/
structure QueryWireOut (id : Std.U16) (question : Question) (opt : Option Std.U16)
    (scratch : fictionet_proto_dns.dns_message.Scratch) (out : Slice Std.U8) (res : Option Std.Usize)
    (scratch' : fictionet_proto_dns.dns_message.Scratch) (out' : Slice Std.U8) : Prop where
  run : query.query_wire id question opt scratch out = ok (res, scratch', out')
  written : ∀ len, res = some len → ∃ n, WireWritten id question opt out' len n
  refused : res = none → ¬ ∃ n, Dns.Name.Valid n ∧ nameOf question = Dns.Name.flat n

/-- `query_wire` on a buffer of at least 512 octets, by name: see
`query_wire_rfc`. -/
theorem query_wire_named (id : Std.U16) (question : Question) (opt : Option Std.U16)
    (scratch : fictionet_proto_dns.dns_message.Scratch) (out : Slice Std.U8)
    (hout : 512 ≤ out.length) (hmax : out.length + 65600 ≤ Usize.max) :
    ∃ res scratch' out', QueryWireOut id question opt scratch out res scratch' out' := by
  obtain ⟨b, hb, hbiff⟩ := DnsEngineNames.name_valid_rfc question.name
  cases b with
  | false =>
    exact ⟨none, scratch, out, {
      run := (DnsEffect.Query.query_wire_effect id question opt scratch out _).mpr (.invalid hb)
      written := fun _ h => by cases h
      refused := fun _ h => absurd (hbiff.mpr h) (by decide) }⟩
  | true =>
    obtain ⟨n, hv, hflat⟩ := hbiff.mp rfl
    obtain ⟨qb, hqb, hqbv, hqbl⟩ : ∃ s, names.Name.impl.wire question.name = ok s ∧
        s.val = question.name.wire.val.take question.name.len.val ∧
        s.length = question.name.len.val :=
      ⟨_, DnsEffect.Names.name_bytes_eq _, DnsEffect.Names.nameBytes_val _,
        DnsEffect.Names.nameBytes_length _⟩
    have hqw : wire(qb.val) = Dns.Name.flat n := by rw [hqbv]; exact hflat
    have hqlen : qb.length = (Dns.Name.flat n).length := by
      rw [← hqw, List.length_map]
    have h1 : 1 ≤ qb.length := by rw [hqlen]; exact flat_ne_nil n
    have h255 : qb.length ≤ 255 := by rw [hqbl]; scalar_tac
    obtain ⟨i, hi, hiv⟩ := DnsEffect.Lib.ok_of_spec
        (Usize.sub_spec (x := Slice.len qb) (y := 1#usize)
      (by simp; omega))
    have hiv' : i.val = qb.length - 1 := by simp at hiv; exact hiv.1
    obtain ⟨o1, hoff, ho1⟩ : ∃ o1, query.offered opt = ok o1 ∧
        o1 = (match opt with | some s => s | none => 512#u16) :=
      ⟨_, DnsEffect.Query.offered_eq opt, by cases opt <;> rfl⟩
    obtain ⟨c, hcnt, hc⟩ : ∃ c, query.opt_count opt = ok c ∧
        c.val = (match opt with | some _ => 1 | none => 0) :=
      ⟨_, DnsEffect.Query.opt_count_eq opt, by cases opt <;> rfl⟩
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
            ok (res, sc') ∧ DnsEncoderFields.Emitted m res := by
      intro msg hm
      obtain ⟨q, hq, hqf⟩ := hm.questions
      obtain ⟨r, hr, hrf⟩ := hm.additionals
      have hqrow : QuestionRow qb q ⟨n, u16Fin question.qtype, u16Fin question.qclass⟩ :=
        { name_end := by rw [hqf.stop]; simp
          qname := by rw [hqf.stop, hqf.start]; exact hqdec
          qtype := by rw [hqf.kind]; rfl
          qclass := by rw [hqf.cls]; rfl }
      refine (DnsEncoder.emitter_rfc msg qb scratch m ?_ ?_ ?_ ?_ ?_ ?_).imp fun res =>
        Exists.imp fun sc' he => ⟨he.1, DnsEncoderFields.emitted_of he.2⟩
      · have := qb.property; scalar_tac
      · simp only [m, queryMessage]; rw [hm.id, hm.flags, DnsEffect.Query.flags_rd_val]
      · rw [hq]
        exact List.forall₂_cons.mpr ⟨question_row_iff.mpr hqrow, List.Forall₂.nil⟩
      · rw [hm.answers]; exact List.Forall₂.nil
      · rw [hm.authorities]; exact List.Forall₂.nil
      · rw [hr, hc]
        cases opt with
        | none => exact List.Forall₂.nil
        | some sz =>
          have horow : OptRow qb r
              { udpPayloadSize := u16Fin sz, extendedRcode := 0, version := 0, dnssecOk := false, z := 0, options := [] } :=
            { kind := by rw [hrf.kind]; exact DnsEffect.Query.opt_val
              name_end := by rw [hrf.stop]; simp
              root := by rw [hrf.stop, hrf.start]; exact hodec
              payload := by simp [hrf.cls, ho1, u16Fin]
              rcode := by simp [hrf.ttl]
              version := by simp [hrf.ttl]
              dnssec_ok := by simp [hrf.ttl]
              z := by simp [hrf.ttl]
              data_le := by simp [hrf.data, DnsEffect.Codec.span_empty_start, DnsEffect.Codec.span_empty_end]
              data_end := by simp [hrf.data, DnsEffect.Codec.span_empty_end]
              options := by simp [hrf.data, DnsEffect.Codec.span_empty_start, DnsEffect.Codec.span_empty_end,
                decodeOptions_empty] }
          exact List.forall₂_cons.mpr ⟨opt_row_iff.mpr horow, List.Forall₂.nil⟩
    have hlenm : (Dns.Encode.message m).length ≤ 282 := by
      simp only [m]; rw [encode_length]; cases opt <;> simp <;> omega
    obtain ⟨res, hres⟩ := DnsEffect.Query.query_wire_ends (scratch := scratch) (out := out)
      hb hqb hi hoff hcnt (fun msg hm => by
        obtain ⟨r, sc', hem, hr⟩ := hemits msg hm
        refine ⟨r, sc', hem, fun w hw => ?_⟩
        subst hw
        cases hr with
        | wrote _ _ writes =>
          obtain ⟨k, w', out', hwr⟩ := writes out (by omega) hmax
          exact ⟨_, hwr.run⟩)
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
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (DnsEffect.Lib.ok_inj (hem.symm.trans emitter))
      cases hr with
      | refused no => exact absurd hfs no
    | written built emitter emit =>
      have e0 := DnsEffect.Lib.ok_inj (built.bytes.symm.trans hqb)
      subst e0
      obtain ⟨r, sc', hem, hr⟩ := hemits _ (hsame built)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (DnsEffect.Lib.ok_inj (hem.symm.trans emitter))
      cases hr with
      | wrote _ _ writes =>
        obtain ⟨k, w', out', hwr⟩ := writes out (by omega) hmax
        have hw := hwr
        have h2 := emit.symm.trans hw.run
        simp only [ok.injEq, Prod.mk.injEq] at h2
        obtain ⟨⟨rfl, -⟩, -, rfl⟩ := h2
        exact ⟨_, _, _, {
          run := hres
          written := fun len hlen => by
            cases hlen
            exact ⟨n, {
              valid := hv, name_eq := hflat, encoded := hw.take, encodes := hw.encodes
              fits := Or.inl (by rw [hw.take]; omega) }⟩
          refused := fun h => by cases h }⟩
    | cut built emitter emit =>
      have e0 := DnsEffect.Lib.ok_inj (built.bytes.symm.trans hqb)
      subst e0
      obtain ⟨r, sc', hem, hr⟩ := hemits _ (hsame built)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (DnsEffect.Lib.ok_inj (hem.symm.trans emitter))
      cases hr with
      | wrote _ _ writes =>
        obtain ⟨k, w', out', hwr⟩ := writes out (by omega) hmax
        have h2 := emit.symm.trans hwr.run
        simp at h2

end DnsQueryWire
