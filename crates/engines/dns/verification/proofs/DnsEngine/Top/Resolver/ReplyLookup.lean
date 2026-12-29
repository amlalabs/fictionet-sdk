import FictionetEngineDns
import Dns.Facts.ProtoSpec
import DnsEngine.Effect.Route.Same
import DnsEngine.Effect.Reply.AnswersTest
import DnsEngine.Lemmas.Resolver.ReplyLookup
import DnsEngine.Record.Clause.Reply
import DnsEngine.Record.Clause.ReplyLookup
import DnsEngine.Top.Resolver.Answers
import DnsEngine.Top.Resolver.QuestionFits
import DnsEngine.Record.Notation

/-! # A UDP reply against the query it answers

`reply_lookup_udp_rfc`: over UDP, a reply `reply::Dns::reply_lookup`
matches meets `Dns.ResolverResponseMatches` (RFC 5452 9.1) and
`Dns.ResponseMatches` (RFC 1035 4.1.1, RFC 7766 7) with the query the matched
transmission sent. The proof reads `reply_lookup_rfc` through
`LookupMatched` and builds the statement through `UdpRowMatched`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open fictionet_core.addresses
open DnsEngineNotation

namespace DnsEngineReplyLookup

variable {B : Type} {L S A C Q P X R : Std.Usize}

/-- RFC 1035 7.3 and RFC 5452 9.1 over UDP. `reply::Dns::reply_lookup` takes
no lookup for a message with QR clear ("Discard datagrams which are queries
when responses are expected"). A one-question reply it matches to a lookup
answers one of that lookup's UDP transmissions, and with the query `q` that
transmission sent (QR clear, its ID, the lookup's question `qq`) it meets
`Dns.ResolverResponseMatches` (source against the query's destination,
destination against the query's source, ID, QR, question) and
`Dns.ResponseMatches`. -/
theorem reply_lookup_udp_rfc
    (octInst : message.Octets B) (self : Dns L S A C Q P X) (rLocal rRemote : Endpoint)
    (msg : message.Message B R) (bytes : Slice Std.U8) (r : Dns.Message) (rq : Dns.Question)
    (hoct : octInst.octets msg.octets = ok bytes)
    (hlen : 12 ≤ bytes.length)
    (hdec : r.header = Dns.decodeHeader (wire(bytes.val)))
    (hqd1 : Dns.be16 (wire(bytes.val)) 4 = 1)
    (hAtEnd : msg.question_at.val + (Dns.Name.flat rq.qname).length + 4 = msg.question_end.val)
    (hEndLen : msg.question_end.val ≤ bytes.length)
    (hValidR : Dns.Name.Valid rq.qname)
    (hRName : wire((bytes.val.drop msg.question_at.val).take (Dns.Name.flat rq.qname).length) =
      Dns.Name.flat rq.qname)
    (hRType : Dns.be16 (wire(bytes.val)) (msg.question_end.val - 4) = rq.qtype.val)
    (hRClass : Dns.be16 (wire(bytes.val)) (msg.question_end.val - 2) = rq.qclass.val)
    (hrQ : r.question = [rq]) :
    (r.header.qr = false →
      reply.Dns.reply_lookup octInst self (.Udp rLocal rRemote) msg = ok self.lookups.count) ∧
    ∀ at_, reply.Dns.reply_lookup octInst self (.Udp rLocal rRemote) msg = ok at_ →
      at_.val < self.lookups.count.val →
      ∃ slot p, slots.Slots.slot (Pending.Insts.CoreMarkerCopy S A) self.lookups at_ = ok slot ∧
        self.lookups.rows.val[slot.val]? = some p ∧
        ∃ (i : Nat) (a : Attempt) (qLocal qRemote : Endpoint),
          i < p.attempt_count.val ∧ p.attempts.val[i]? = some a ∧
          a.route = .Udp qLocal qRemote ∧
          ∀ (q : Dns.Message) (qq : Dns.Question),
            q.header.qr = false → q.header.id.val = a.id.val → q.question = [qq] →
            Dns.Name.Valid qq.qname → p.current.len.val ≤ 255 →
            wire(p.current.wire.val.take p.current.len.val) = Dns.Name.flat qq.qname →
            p.request.question.qtype.val = qq.qtype.val →
            p.request.question.qclass.val = qq.qclass.val →
            Dns.ResolverResponseMatches epOf(qLocal) epOf(qRemote) epOf(rRemote) epOf(rLocal) q r ∧
            Dns.ResponseMatches q r := by
  obtain ⟨hq0, -, hmatch⟩ := reply_lookup_rfc octInst self (.Udp rLocal rRemote) msg bytes r
    hoct hlen hdec
  refine ⟨hq0, fun at_ h hat => ?_⟩
  have hm := lookup_matched_iff.mp (hmatch at_ h hat)
  obtain ⟨slot, p, hrow0⟩ := hm.row
  have hra := row_answered_iff.mp hrow0
  obtain ⟨i, a, hat0⟩ := hra.attempt
  have haa := attempt_answered_iff.mp hat0
  have hqr := hm.qr
  have hfits := hra.fits
  have hid := haa.id_eq
  have htest := haa.answers
  beta_reduce at htest
  refine ⟨slot, p, udp_row_matched_iff.mpr
    { slot_eq := hra.slot_eq, row := hra.row, sent := ?_ }⟩
  cases hroute : a.route with
  | Tcp key =>
    exfalso
    obtain ⟨b, hbt, run⟩ : ∃ b, b = true ∧ DnsEffect.Reply.AnswersTestRun _ _ b :=
      ⟨_, rfl, (DnsEffect.Reply.answers_test_effect _ _ true).mp htest⟩
    cases run with
    | other_id _ => cases hbt
    | other_route _ _ => cases hbt
    | matched _ same =>
      rw [DnsEffect.Lib.route_same_eq] at same
      simp [DnsEffect.Lib.routeSame, DnsEffect.Lib.routeIsTcp, hroute] at same
  | Udp qLocal qRemote =>
    have hLit : ({ a with route := .Udp qLocal qRemote } : Attempt) = a := by rw [← hroute]
    refine udp_sent_matched_iff.mpr (.intro (i := i) (a := a) (qLocal := qLocal) (qRemote := qRemote)
      (lt := haa.lt) (at_i := haa.at_i) (route := hroute) (answers_q := ?_))
    intro q qq hqqr hqid hqQ hValidQ hNmLen hQName hQType hQClass
    obtain ⟨b1, hb1, hb1_iff⟩ := DnsEngineReply.answers_udp_rfc qLocal qRemote rLocal rRemote
      a.id a.id a.opt a.sent a.case (Slice.len bytes)
    rw [hLit, htest, ok.injEq] at hb1
    subst hb1
    obtain ⟨-, hl, hr, -⟩ := hb1_iff.mp rfl
    obtain ⟨b2, hb2, -, hb2_pw⟩ := DnsEngineReply.question_fits_one_rfc octInst msg
      (.Udp rLocal rRemote) p bytes qq rq hoct hlen hqd1 hAtEnd hEndLen hValidQ hValidR hNmLen
      hQName hRName hRType hRClass hQType hQClass
    rw [hfits, ok.injEq] at hb2
    subst hb2
    have hpw := hb2_pw.mp rfl
    have hIdEq : r.header.id = q.header.id := Fin.ext (by
      rw [hqid]; exact hid.symm)
    have hrAddr : (epOf(rRemote)).addr = (epOf(qRemote)).addr := congrArg Dns.Endpoint.addr hr.symm
    have hlAddr : (epOf(rLocal)).addr = (epOf(qLocal)).addr := congrArg Dns.Endpoint.addr hl.symm
    have hlPort : (epOf(rLocal)).port = (epOf(qLocal)).port := congrArg Dns.Endpoint.port hl.symm
    have hqs : Dns.Pairwise₂ Dns.QuestionMatches q.question r.question := by
      rw [hqQ, hrQ]; exact hpw
    exact ⟨DnsReplyFields.resolverResponseMatches_iff.mpr
      { query_qr := hqqr, reply_qr := hqr, src_addr := hrAddr, dst_addr := hlAddr, dst_port := hlPort
        id_eq := hIdEq, questions := hqs },
      ⟨hqr, hIdEq, fun _ => hqs⟩⟩

end DnsEngineReplyLookup
