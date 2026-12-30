import FictionetEngineDns
import Dns.Facts.ProtoSpec
import DnsEngine.Lemmas.Responder.Decode
import DnsEngine.Lemmas.Responder.Read.Events
import DnsEngine.Effect.Lib.Bind
import DnsEngine.Effect.Responder.Read.Opcode
import DnsEngine.Effect.Responder.Read.Version
import DnsEngine.Effect.Responder.Names.Octet
import DnsEngine.Effect.Responder.Write.Empty
import DnsEngine.Effect.Responder.Resolve.ReplyTo
import DnsEngine.Effect.Responder.Resolve.ErrorReply

/-! # A standard query with more than one question: what the responder does

The two halves of `answer_overflow_rfc` (`Top/Responder/Overflow.lean`):

* `overflow_query_reads`: what the responder reads of a query that decodes as
  a standard query with more than one question: a whole header, QR clear,
  OPCODE 0, QDCOUNT above 1 and the query's ID.
* `answer_overflow_finish`: `responder::resolve::Server::answer` hands such a
  query, read whole or not, to `finish` with a header-only FORMERR reply,
  before it looks at the EDNS version or the question. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsResponderOverflow

variable {M Z R B O S X : Type}

/-- RFC 9619 4: a query of at least a header's octets with QR clear, read as
`Q`, with OPCODE 0 and QDCOUNT above 1, is answered by `finish` with a FORMERR
reply that has no question and no records (OPT when the query had one), whether
the reader took the whole query or refused it, and before the EDNS version or
the question is looked at (`Resolve.ReplyTo.Run.count`, `Resolve.ReplyTo.Run.malformed`). -/
theorem answer_overflow_finish (MI : responder.Memory M Z R B O S X)
    (self : responder.Server M Z R B O S X) (on : responder.Transport) (query out : Slice U8)
    (ask : responder.Ask) (Q : responder.read.Query)
    (hlen : 12 ≤ query.val.length) (hqr : (query.val[2]'(by omega)).val < 128)
    (hread : responder.read.read query = ok Q) (hop : Q.flags.val / 2048 % 16 = 0)
    (hqd : 1 < Q.qdcount.val) :
    ∃ b r0, responder.write.Reply.empty b = ok r0 ∧
      ∀ res, responder.write.Server.finish MI self Q
          { r0 with rcode := responder.write.FORMERR } on .AsNeeded out = ok res →
        responder.resolve.Server.answer MI self on query out ask = ok res := by
  have hlt2 : 2 < query.length := by change 2 < query.val.length; omega
  have hoct : responder.names.octet query 2#usize = ok (query.val[2]'hlt2) :=
    DnsEffect.Responder.Names.octet_of_lt (x := query) (at_ := 2#usize) hlt2
  have hkept : DnsEffect.Responder.Resolve.shortB query (query.val[2]'hlt2) = false := by
    have h1 : ¬ (Slice.len query < 12#usize) := by scalar_tac
    have hqr2 : (query.val[2]'hlt2).val < 128 := hqr
    have h2 : ¬ ((query.val[2]'hlt2) >= 128#u8) := by scalar_tac
    unfold DnsEffect.Responder.Resolve.shortB
    rw [Bool.or_eq_false_iff]
    exact ⟨decide_eq_false h1, decide_eq_false h2⟩
  have head : DnsEffect.Responder.Resolve.ReplyTo.Head query (query.val[2]'hlt2) Q :=
    { octet := hoct, kept := hkept, read := hread }
  have hopc : responder.read.Query.opcode Q = ok 0#u16 :=
    (DnsEffect.Responder.Read.opcode_effect Q 0#u16).mpr (by rw [hop]; rfl)
  have hq0 : Q.qdcount ≠ 0#u16 := by intro h; rw [h] at hqd; scalar_tac
  have hq1 : Q.qdcount ≠ 1#u16 := by intro h; rw [h] at hqd; scalar_tac
  cases hQ : Q.whole with
  | true =>
    obtain ⟨r0, hr0, -⟩ := DnsEffect.Lib.ok_of_spec
      (DnsEffect.Responder.Write.empty_spec (core.option.Option.is_some Q.opt))
    refine ⟨_, r0, hr0, fun res hfin => ?_⟩
    have hcount : ∀ vok, DnsEffect.Responder.Resolve.countRcode Q.qdcount vok =
        responder.write.FORMERR := fun vok => by
      unfold DnsEffect.Responder.Resolve.countRcode
      split
      · contradiction
      · rfl
    apply DnsEffect.Responder.Resolve.ReplyTo.of_run
    cases hopt : Q.opt with
    | none =>
      have hQo : { Q with opt := none } = Q := by cases Q; simp_all
      exact .count { head, opcode := hopc, isQuery := rfl, whole := hQ, version := .none hopt }
        hq1 hr0 (by rw [hQo, hcount]; exact hfin)
    | some op =>
      obtain ⟨v, hv, -⟩ := DnsEffect.Responder.Read.version_answers op
      have hQo : { Q with opt := Q.opt } = Q := rfl
      exact .count { head, opcode := hopc, isQuery := rfl, whole := hQ, version := .some hopt hv }
        hq1 hr0 (by rw [hQo, hcount]; exact hfin)
  | false =>
    obtain ⟨r0, hr0, -⟩ := DnsEffect.Lib.ok_of_spec (DnsEffect.Responder.Write.empty_spec Q.opt_present)
    refine ⟨_, r0, hr0, fun res hfin => ?_⟩
    have hecho : DnsEffect.Responder.Resolve.echoB Q 0#u16 = false := by
      unfold DnsEffect.Responder.Resolve.echoB; simp [hq1]
    exact DnsEffect.Responder.Resolve.ReplyTo.of_run (.malformed head hopc rfl hQ
      (DnsEffect.Responder.Resolve.ErrorReply.of_run (.plain hr0 hopc hecho hfin)))

/-- What the responder reads of a query that decodes as a standard query (QR
clear) with more than one question: a whole header, QR clear in octet 2,
OPCODE 0 and QDCOUNT above 1 in the flag word and count it keeps, and the
query's ID. -/
theorem overflow_query_reads (query : Slice U8) (hmax : query.val.length + 65600 ≤ Usize.max)
    (qm : Dns.Message)
    (hdec : Dns.decode (query.val.map (fun b : U8 => UInt8.ofBitVec b.bv)) = .ok qm)
    (hqr : qm.header.qr = false) (hov : Dns.StandardQuestionOverflow qm) :
    ∃ (h12 : 12 ≤ query.val.length), (query.val[2]'(by omega)).val < 128 ∧
      ∃ Q, responder.read.read query = ok Q ∧ Q.flags.val / 2048 % 16 = 0 ∧
        1 < Q.qdcount.val ∧ Q.id.val = qm.header.id.val := by
  obtain ⟨h12, hhdr, hqlen⟩ := decode_header _ qm hdec
  rw [List.length_map] at h12
  obtain ⟨Q, hrr⟩ := DnsResponderRead.read_rfc query hmax h12
  have hread := hrr.ok_eq; have hid := hrr.id_val; have hflags := hrr.flags_val; have hqd := hrr.qdcount_val
  have hb2 : (query.val[2]'(by omega)).val < 256 := by scalar_tac
  have hb3 : (query.val[2 + 1]'(by omega)).val < 256 := by scalar_tac
  have ho2 := octet_of query.val 2 (by omega)
  have hqr' : (query.val[2]'(by omega)).val < 128 := by
    have h := congrArg Dns.Header.qr hhdr
    rw [hqr] at h
    simp only [Dns.decodeHeader, ho2] at h
    have : ¬ ((query.val[2]'(by omega)).val / 128 % 2 = 1) := by
      intro h1; simp [h1] at h
    omega
  refine ⟨h12, hqr', Q, ?_⟩
  refine ⟨hread, ?_, ?_, ?_⟩
  · have h : qm.header.opcode.val = (query.val[2]'(by omega)).val / 8 % 16 := by
      rw [hhdr]; simp [Dns.decodeHeader, Dns.bits, ho2]
    have hop : qm.header.opcode.val = 0 := hov.1
    rw [hflags, be16_octets query.val 2 (by omega)]
    omega
  · rw [hqd, ← hqlen]; exact hov.2
  · have h := congrArg (fun hd => hd.id.val) hhdr
    simp only [Dns.decodeHeader, Dns.bits] at h
    rw [hid, h]
    have hlt : Dns.be16 (query.val.map (fun b : U8 => UInt8.ofBitVec b.bv)) 0 < 2 ^ 16 := by
      rw [be16_octets query.val 0 (by omega)]
      have hb0 : (query.val[0]'(by omega)).val < 256 := by scalar_tac
      have hb1 : (query.val[0 + 1]'(by omega)).val < 256 := by scalar_tac
      omega
    exact (Nat.mod_eq_of_lt hlt).symm

end DnsResponderOverflow
