import FictionetEngineDns
import Dns.Facts.ProtoSpec
import DnsEngine.Effect.Message.Truncated
import DnsEngine.Effect.Reply.ClassifyHeader
import DnsEngine.Effect.Reply.EdnsRefused
import DnsEngine.Record.Clause.Reply

/-! # What a reply's header decides, against `rfc/dns`

* `classify_header_tc_rfc`: on a truncated reply (`TC = 1`),
  `reply::classify_header` never uses the reply: over UDP it asks for a TCP
  retry, over TCP it fails as `Truncated` (`Dns.TcReplyHandling`, RFC 2181 9).
* `edns_fallback_rfc`: when EDNS is required, `reply::edns_refused` flags a
  reply without OPT, so the engine never falls back silently
  (`Dns.EdnsFallbackRecommended`, RFC 6891 6.2.2). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEngineReply

variable {B : Type} {S A R : Std.Usize}

/-- RFC 2181 9 (and RFC 2181 3): on a truncated reply (`TC = 1`),
`reply::classify_header` never uses the reply as an answer; on a reply that came
over UDP it returns `HeaderAction.Tcp` (requerying over TCP, whose limit 65535
exceeds every UDP limit < 65535), and on one that came over TCP it returns
`HeaderAction.Truncated`, satisfying `Dns.TcReplyHandling` for the limit of the
channel the reply came on. -/
theorem classify_header_tc_rfc
    (octInst : message.Octets B) (p : Pending S A) (route : Route) (msg : message.Message B R)
    (bytes : Slice Std.U8) (r : Dns.Message) (replyLimit : Nat)
    (hoct : octInst.octets msg.octets = ok bytes)
    (hlen : 12 ≤ bytes.length)
    (hdec : r.header = Dns.decodeHeader (bytes.val.map (fun b : Std.U8 => UInt8.ofBitVec b.bv)))
    (htc : r.header.tc = true)
    (hlim : replyLimit ≤ Dns.tcpMessageLimit)
    (htcp : ∀ key, route = .Tcp key → replyLimit = Dns.tcpMessageLimit) :
    ∃ act, reply.classify_header octInst p route msg = ok act ∧
      Dns.TcReplyHandling r replyLimit
        (match act with | .Answer => true | _ => false)
        (match act with | .Tcp => some Dns.tcpMessageLimit | _ => none) := by
  have h2lt : 2 < bytes.val.length := by change 2 < bytes.length; omega
  have htc_val : r.header.tc = ((((bytes.val[2]'h2lt).val / 2) % 2) == 1) := by
    rw [hdec]
    simp [Dns.decodeHeader, Dns.octet, List.getD,
      List.getElem?_map, List.getElem?_eq_getElem h2lt]
  have hmod1 : ((bytes.val[2]'h2lt).val / 2) % 2 = 1 := by
    rw [htc] at htc_val; simpa using htc_val.symm
  have htrunc_ok : message.Message.truncated octInst msg = ok true := by
    rw [(DnsEffect.Message.truncated_effect octInst msg _).mpr ⟨bytes, hoct, rfl⟩,
      List.getElem?_eq_getElem h2lt, Option.getD_some]
    simp [hmod1]
  cases route with
  | Tcp key =>
    refine ⟨.Truncated,
      (DnsEffect.Reply.classify_header_effect octInst p (.Tcp key) msg _).mpr
        (.truncated htrunc_ok), DnsReplyFields.tcReplyHandling_iff.mpr
        { limit := hlim, requery_le := fun _ h => (by cases h), truncated := fun _ => ⟨rfl, fun hlt => ?_⟩ }⟩
    have heq := htcp key rfl
    unfold Dns.tcpMessageLimit at heq
    omega
  | Udp loc rem =>
    refine ⟨.Tcp,
      (DnsEffect.Reply.classify_header_effect octInst p (.Udp loc rem) msg _).mpr
        (.truncated htrunc_ok), DnsReplyFields.tcReplyHandling_iff.mpr
        { limit := hlim, requery_le := fun n hn => (by cases hn; exact le_refl _),
          truncated := fun _ => ⟨rfl, fun hlt => ⟨Dns.tcpMessageLimit, rfl, hlt⟩⟩ }⟩

/-- RFC 6891 6.2.2 (`EdnsFallbackRecommended`): when EDNS is required
(`EdnsMode.Required`), `reply::edns_refused` flags a reply without OPT as an
EDNS failure, so the engine refuses silent fallback without OPT. -/
theorem edns_fallback_rfc
    (octInst : message.Octets B) (p : Pending S A) (msg : message.Message B R)
    (rcode : Std.U16)
    (hedns : p.edns = true)
    (hnoopt : message.Message.has_opt octInst msg = ok false) :
    ∃ refused, reply.edns_refused octInst p msg rcode = ok refused ∧
      Dns.EdnsFallbackRecommended
        (match p.request.edns with | .Required => true | _ => false)
        (!refused) := by
  refine ⟨_, (DnsEffect.Reply.edns_refused_effect octInst p msg rcode _).mpr
    (.bare hedns hnoopt), ?_⟩
  unfold Dns.EdnsFallbackRecommended
  cases hm : p.request.edns with
  | Off => intro h; cases h
  | Optional => intro h; cases h
  | Required =>
    intro _
    simp [DnsEffect.Reply.ednsRefusal, DnsEffect.Reply.ednsRequired]

end DnsEngineReply
