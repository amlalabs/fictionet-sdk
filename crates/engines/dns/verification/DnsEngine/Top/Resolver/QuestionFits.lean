import FictionetEngineDns
import Dns.Facts.ProtoSpec
import DnsEngine.Effect.Lib.Bind
import DnsEngine.Effect.Message.Be16
import DnsEngine.Effect.Message.QuestionCount
import DnsEngine.Effect.Message.NameAs
import DnsEngine.Effect.Message.NameIs
import DnsEngine.Effect.Message.QuestionIs
import DnsEngine.Effect.Reply.QuestionFits
import DnsEngine.Lemmas.Resolver.Be16
import DnsEngine.Lemmas.Resolver.NameWalk
import DnsEngine.Record.Clause.Reply
import DnsEngine.Record.Notation

/-! # Whether a reply asks our question, against `rfc/dns`

* `question_fits_empty_rfc`: `reply::question_fits` takes a reply with no
  question only over TCP (RFC 7766 7) and refuses it over UDP (RFC 5452 9.1).
* `question_fits_one_rfc`: on a reply with one uncompressed question,
  `reply::question_fits` holds exactly when that question matches the
  lookup's (`Dns.QuestionMatches`: QTYPE, QCLASS, and the name case folded;
  RFC 1035 2.3.3, RFC 5452 9.1, RFC 7766 7). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsNameWire
open DnsEngineNotation

namespace DnsEngineReply

variable {B : Type} {S A R : Std.Usize}

/-- RFC 7766 7 and RFC 5452 9.1: a response with an empty question section
(`QDCOUNT = 0`) is accepted by `reply::question_fits` over TCP (where RFC 7766
7 requires question matching only "If the response contains a question section")
and refused over UDP (where RFC 5452 9.1 requires matching the question section). -/
theorem question_fits_empty_rfc
    (octInst : message.Octets B) (msg : message.Message B R)
    (route : Route) (p : Pending S A)
    (bytes : Slice Std.U8) (q r : Dns.Message)
    (hoct : octInst.octets msg.octets = ok bytes)
    (hlen : 12 ≤ bytes.length)
    (hqd0 : Dns.be16 (bytes.val.map (fun b : Std.U8 => UInt8.ofBitVec b.bv)) 4 = 0)
    (hq1 : q.question.length = 1)
    (hr0 : r.question = [])
    (hrid : r.header.id = q.header.id)
    (hrqr : r.header.qr = true) :
    ∃ fits, reply.question_fits octInst msg route p = ok fits ∧
      (match route with
       | .Tcp _ => fits = true ∧ Dns.ResponseMatches q r
       | .Udp local_ remote_ =>
           fits = false ∧ ¬ Dns.ResolverResponseMatches epOf(local_) epOf(remote_)
             epOf(remote_) epOf(local_) q r) := by
  have h4lt : 4 < bytes.val.length := by change 4 < bytes.length; omega
  have h5lt : 4 + 1 < bytes.val.length := by change 5 < bytes.length; omega
  have hbe := be16_wire bytes 4 h5lt
  have hfn : u8ToByte = (fun b : Std.U8 => UInt8.ofBitVec b.bv) := rfl
  rw [hfn, hqd0] at hbe
  have hqc : message.Message.question_count octInst msg = ok 0#u16 := by
    rw [DnsEffect.Message.question_count_effect]
    refine ⟨bytes, hoct, ?_⟩
    rw [DnsEffect.Message.be16_effect]
    have h4v : (4#usize : Std.Usize).val = 4 := rfl
    refine ⟨by scalar_tac, ?_⟩
    rw [h4v, List.getElem?_eq_getElem h4lt, List.getElem?_eq_getElem h5lt, Option.getD_some,
      Option.getD_some]
    have h0 : (0#u16 : Std.U16).val = 0 := rfl
    omega
  cases route with
  | Tcp key =>
    refine ⟨true, (DnsEffect.Reply.question_fits_effect octInst msg (.Tcp key) p _).mpr
      (.empty hqc), ?_⟩
    have hrm : Dns.ResponseMatches q r := ⟨hrqr, hrid, fun hne => absurd hr0 hne⟩
    exact ⟨rfl, hrm⟩
  | Udp local_ remote_ =>
    refine ⟨false, (DnsEffect.Reply.question_fits_effect octInst msg (.Udp local_ remote_) p _).mpr
      (.empty hqc), rfl, ?_⟩
    intro hmatch
    have hp := (DnsReplyFields.resolverResponseMatches_iff.mp hmatch).questions
    rw [hr0] at hp
    cases hqq : q.question with
    | nil => simp [hqq] at hq1
    | cons _ _ => rw [hqq] at hp; exact hp

/-- RFC 1035 2.3.3, RFC 5452 9.1, RFC 7766 7: on a 1-question response (`QDCOUNT = 1`)
with an uncompressed question name, `reply::question_fits` accepts the response iff
the response's question matches the pending lookup's question (`Dns.QuestionMatches`,
hence `Dns.Pairwise₂ Dns.QuestionMatches [qq] [rq]`), checking QTYPE, QCLASS, and
case-insensitive QNAME equivalence. -/
theorem question_fits_one_rfc
    (octInst : message.Octets B) (msg : message.Message B R)
    (route : Route) (p : Pending S A)
    (bytes : Slice Std.U8) (qq rq : Dns.Question)
    (hoct : octInst.octets msg.octets = ok bytes)
    (hlen : 12 ≤ bytes.length)
    (hqd1 : Dns.be16 (bytes.val.map (fun b : Std.U8 => UInt8.ofBitVec b.bv)) 4 = 1)
    (hAtEnd : msg.question_at.val + (Dns.Name.flat rq.qname).length + 4 = msg.question_end.val)
    (hEndLen : msg.question_end.val ≤ bytes.length)
    (hValidQ : Dns.Name.Valid qq.qname)
    (hValidR : Dns.Name.Valid rq.qname)
    (hNmLen : p.current.len.val ≤ 255)
    (hQName : (p.current.wire.val.take p.current.len.val).map (fun b : Std.U8 => UInt8.ofBitVec b.bv) = Dns.Name.flat qq.qname)
    (hRName : ((bytes.val.drop msg.question_at.val).take (Dns.Name.flat rq.qname).length).map (fun b : Std.U8 => UInt8.ofBitVec b.bv) =
      Dns.Name.flat rq.qname)
    (hRType : Dns.be16 (bytes.val.map (fun b : Std.U8 => UInt8.ofBitVec b.bv)) (msg.question_end.val - 4) = rq.qtype.val)
    (hRClass : Dns.be16 (bytes.val.map (fun b : Std.U8 => UInt8.ofBitVec b.bv)) (msg.question_end.val - 2) = rq.qclass.val)
    (hQType : p.request.question.qtype.val = qq.qtype.val)
    (hQClass : p.request.question.qclass.val = qq.qclass.val) :
    ∃ fits, reply.question_fits octInst msg route p = ok fits ∧
      (fits = true ↔ Dns.QuestionMatches qq rq) ∧
      (fits = true ↔ Dns.Pairwise₂ Dns.QuestionMatches [qq] [rq]) := by
  have hfn : (fun b : Std.U8 => UInt8.ofBitVec b.bv) = u8ToByte := rfl
  rw [hfn] at hqd1 hQName hRName hRType hRClass
  obtain ⟨qc, hqc_be, hqcv⟩ := message_be16_eq bytes 4#usize (by scalar_tac)
  have hqc1 : qc = 1#u16 := UScalar.eq_of_val_eq (by rw [hqcv, show (4#usize).val = 4 from rfl, hqd1]; rfl)
  have hqc : message.Message.question_count octInst msg = ok 1#u16 :=
    (DnsEffect.Message.question_count_effect octInst msg 1#u16).mpr ⟨bytes, hoct, hqc1 ▸ hqc_be⟩
  obtain ⟨atT, -, hatTv, -⟩ := DnsEffect.Lib.ok_of_spec
      (UScalar.sub_spec (x := (UScalar.cast .Usize msg.question_end)) (y := 4#usize) (by scalar_tac))
  obtain ⟨atC, -, hatCv, -⟩ := DnsEffect.Lib.ok_of_spec
      (UScalar.sub_spec (x := (UScalar.cast .Usize msg.question_end)) (y := 2#usize) (by scalar_tac))
  have hatT_eq : atT.val = msg.question_end.val - 4 := by
    have : (UScalar.cast .Usize msg.question_end).val = msg.question_end.val := by scalar_tac
    simp at hatTv; omega
  have hatC_eq : atC.val = msg.question_end.val - 2 := by
    have : (UScalar.cast .Usize msg.question_end).val = msg.question_end.val := by scalar_tac
    simp at hatCv; omega
  obtain ⟨wt, hwt, hwtv⟩ := message_be16_eq bytes atT (by omega)
  obtain ⟨wc, hwc, hwcv⟩ := message_be16_eq bytes atC (by omega)
  have hwt_val : wt.val = rq.qtype.val := by rw [hwtv, hatT_eq, hRType]
  have hwc_val : wc.val = rq.qclass.val := by rw [hwcv, hatC_eq, hRClass]
  have hPair : ∀ b : Bool, (b = true ↔ Dns.QuestionMatches qq rq) →
      (b = true ↔ Dns.Pairwise₂ Dns.QuestionMatches [qq] [rq]) := by
    intro b h; simpa [Dns.Pairwise₂] using h
  by_cases ht : wt = p.request.question.qtype
  · have hqtEq : qq.qtype = rq.qtype := Fin.ext (by have := congrArg UScalar.val ht; omega)
    by_cases hc : wc = p.request.question.qclass
    · have hqcEq : qq.qclass = rq.qclass := Fin.ext (by have := congrArg UScalar.val hc; omega)
      have hFlatGe : rq.qname.length + 1 ≤ (Dns.Name.flat rq.qname).length := by
        induction rq.qname with
        | nil => decide
        | cons l ls ih => rw [name_flat_cons]; simp; omega
      have hFuel : rq.qname.length + 1 ≤ (Slice.len bytes).val := by
        have : (Slice.len bytes).val = bytes.length := by scalar_tac
        omega
      have hAtCast : (UScalar.cast .Usize msg.question_at).val = msg.question_at.val := by scalar_tac
      obtain ⟨b, hb, hb_iff⟩ := name_walk_canon octInst msg bytes p.current hoct hNmLen
        rq.qname qq.qname (UScalar.cast .Usize msg.question_at) 0#usize (Slice.len bytes)
        hValidR.1 hValidQ.1
        (by rw [hAtCast]; exact hRName)
        (by rw [hAtCast]; omega)
        (by simpa using hQName) hFuel
      have hname : message.Message.name_is octInst msg (UScalar.cast .Usize msg.question_at)
          p.current = ok b := by
        rw [DnsEffect.Message.name_is_eq]
        exact (DnsEffect.Message.name_as_effect octInst msg _ p.current .Folded b).mpr (.run hoct hb)
      rw [ht] at hwt
      rw [hc] at hwc
      have his : message.Message.question_is octInst msg p.current p.request.question.qtype
          p.request.question.qclass = ok b :=
        (DnsEffect.Message.question_is_effect octInst msg p.current _ _ b).mpr
          (.asked hoct (by omega) hwt (by omega) hwc hAtCast hname)
      have hres : reply.question_fits octInst msg route p = ok b :=
        (DnsEffect.Reply.question_fits_effect octInst msg route p b).mpr (.one hqc his)
      have hiff : b = true ↔ Dns.QuestionMatches qq rq := by
        rw [hb_iff]
        unfold Dns.QuestionMatches Dns.Name.Equiv
        exact ⟨fun h => ⟨h.symm, hqtEq, hqcEq⟩, fun h => h.1.symm⟩
      exact ⟨b, hres, hiff, hPair b hiff⟩
    · rw [ht] at hwt
      have his : message.Message.question_is octInst msg p.current p.request.question.qtype
          p.request.question.qclass = ok false :=
        (DnsEffect.Message.question_is_effect octInst msg p.current _ _ false).mpr
          (.otherClass hoct (by omega) hwt (by omega) hwc hc)
      have hres : reply.question_fits octInst msg route p = ok false :=
        (DnsEffect.Reply.question_fits_effect octInst msg route p false).mpr (.one hqc his)
      have hiff : false = true ↔ Dns.QuestionMatches qq rq := by
        constructor
        · intro h; cases h
        · rintro ⟨-, -, hclass⟩
          exact False.elim (hc (UScalar.eq_of_val_eq (by have := congrArg Fin.val hclass; omega)))
      exact ⟨false, hres, hiff, hPair false hiff⟩
  · have his : message.Message.question_is octInst msg p.current p.request.question.qtype
        p.request.question.qclass = ok false :=
      (DnsEffect.Message.question_is_effect octInst msg p.current _ _ false).mpr
        (.otherType hoct (by omega) hwt ht)
    have hres : reply.question_fits octInst msg route p = ok false :=
      (DnsEffect.Reply.question_fits_effect octInst msg route p false).mpr (.one hqc his)
    have hiff : false = true ↔ Dns.QuestionMatches qq rq := by
      constructor
      · intro h; cases h
      · rintro ⟨-, htype, -⟩
        exact False.elim (ht (UScalar.eq_of_val_eq (by have := congrArg Fin.val htype; omega)))
    exact ⟨false, hres, hiff, hPair false hiff⟩

end DnsEngineReply
