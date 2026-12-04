import DnsEngine.Lemmas.Responder.Lift
import DnsEngine.Effect.Responder.Error
import Dns.Facts.Spelling

/-! # What a reply must show to serve its query, against `rfc/dns`

`Dns.Run.ServedOk` asks a reply to a query that decodes for a `Truncation`
of a full response, `AdResponseRule` and `ResponderFullOk`. These lemmas
take what the responder's replies show and give `ServedOk`.

* `truncation_whole`: a response sent whole (it fits the channel) is its
  own full response: `Truncation` with TC clear and nothing left out.
* `servedOk_decoded`: a reply to a query that decodes meets `ServedOk` when
  it is a `Truncation` of a full response that meets `ResponderFullOk`, and
  it is addressed as the transport asks.
* `servedOk_bare`: a reply with no answer, authority or additional RR
  (OPT aside), sent whole, with the query's header fields copied (RFC 1035
  4.1.1, RFC 4035 3.2.2), AA, TC, RA and AD clear and an error RCODE, meets
  `ServedOk` when it meets the rules on its question, OPT and RCODE
  (`ResponseTo`), and the zone rules where they apply. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderLift

namespace DnsResponderServed

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- RFC 1035 4.2.1 ("Longer messages are truncated"), RFC 2181 9: a response
whose encoding fits the channel goes out whole, with TC clear: it is its own
full response. -/
theorem truncation_whole {limit : Nat} {q r : Dns.Message} {rb : Dns.Bytes}
    (hresp : Dns.ResponseTo q r) (htc : r.header.tc = false) (henc : Dns.Encodes r rb)
    (hlen : rb.length ≤ limit) : Dns.Truncation limit q r (some rb) r rb := by
  refine ⟨hresp, htc, henc, ⟨hresp, henc, hlen, ⟨fun _ _ _ => rfl, ?_, ?_, ⟨?_, ?_⟩⟩⟩⟩
  · intro h; rw [htc] at h; cases h
  · refine ⟨?_, List.Sublist.refl _, List.Sublist.refl _, ⟨List.Sublist.refl _, List.Sublist.refl _, ?_⟩⟩
    · rfl
    · intro o ho
      exact ⟨o, ho, rfl, ⟨rfl, rfl, rfl, ⟨rfl, List.Sublist.refl _⟩⟩⟩
  · rw [htc]
    simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    intro x hx _ hn
    exact hn hx
  · intro x hx hn
    exact absurd hx hn

/-- `ServedOk` of a query that decodes and gets a reply: the reply is a
`Truncation` of a full response meeting `ResponderFullOk` and
`AdResponseRule`, and is addressed as the transport asks (RFC 2181 4.1,
4.2 over UDP; the same connection back over TCP, RFC 7766 5). The
must-reply rules hold since there is a reply. -/
theorem servedOk_decoded (p : Dns.Run.Responder) (on : Dns.Transport)
    (src dst rs rd : Dns.Endpoint) (b rb : Dns.Bytes) (q : Dns.Message)
    (hq : Dns.decodeWith p.opq b = .ok q)
    (haddr : on = .udp → Dns.UdpReplyAddressing p.permitted p.addresses src dst rs rd)
    (htcp : ∀ c, on = .tcp c → rs = dst ∧ rd = src)
    (hok : ∃ full fb r, Dns.Truncation (Dns.Run.responderLimit p on q) q full fb r rb ∧
      Dns.AdResponseRule p.authentic r ∧ Dns.Run.ResponderFullOk p q full) :
    Dns.Run.ServedOk p {
      on := on,
      src := src,
      dst := dst,
      query := b,
      reply := some (rs, rd, rb),
      sessionUnavailable := false } := by
  refine ⟨fun _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, ?_⟩
  intro rs' rd' rb' hr
  simp only [Option.some.injEq, Prod.mk.injEq] at hr
  obtain ⟨rfl, rfl, rfl⟩ := hr
  refine ⟨⟨rfl, fun _ _ => rfl⟩, haddr, htcp, ⟨?_, ?_⟩⟩
  · intro err he
    rw [hq] at he
    cases he
  · intro q' hq'
    rw [hq, Except.ok.injEq] at hq'
    subst hq'
    exact hok

/-- RFC 1035 4.2.1, RFC 6891 6.2.3: every channel takes at least 512 octets. -/
theorem responderLimit_ge (p : Dns.Run.Responder) (on : Dns.Transport) (q : Dns.Message) :
    512 ≤ Dns.Run.responderLimit p on q := by
  unfold Dns.Run.responderLimit
  have hudp : Dns.udpMaxPayload = 65527 := by unfold Dns.udpMaxPayload; norm_num
  have htcp : Dns.tcpMessageLimit = 65535 := by unfold Dns.tcpMessageLimit; norm_num
  cases on with
  | udp =>
    unfold Dns.udpResponseLimit
    cases q.opt? with
    | none => simp
    | some o =>
      simp only [Dns.Opt.payloadSize, hudp]
      omega
  | tcp c => simp [htcp]

/-- A reply with no RR outside OPT, sent whole: `ServedOk` from its header,
its question and OPT rules (`ResponseTo`), its RCODE (an error: no zone
data, so no AXFR start, RFC 1034 4.3.5), the NOTIMP rule for an OPCODE the
responder does not implement (RFC 8906 3.1.4), and the zone rules where
`ResponderFullOk` applies them. -/
theorem servedOk_bare (p : Dns.Run.Responder) (on : Dns.Transport)
    (src dst rs rd : Dns.Endpoint) (b rb : Dns.Bytes) (q r : Dns.Message)
    (hq : Dns.decodeWith p.opq b = .ok q) (hqr : q.header.qr = false)
    (haddr : on = .udp → Dns.UdpReplyAddressing p.permitted p.addresses src dst rs rd)
    (htcp : ∀ c, on = .tcp c → rs = dst ∧ rd = src)
    (henc : Dns.Encodes r rb) (hlen : rb.length ≤ 512)
    (hra_p : p.recursionAvailable = false)
    (hqr' : r.header.qr = true) (hid : r.header.id = q.header.id)
    (hop : r.header.opcode = q.header.opcode) (hrd : r.header.rd = q.header.rd)
    (hcd : r.header.cd = q.header.cd) (had : r.header.ad = false) (haa : r.header.aa = false)
    (htc : r.header.tc = false) (hra : r.header.ra = false)
    (han : r.answer = []) (hns : r.authority = []) (har : r.additionalRRs = [])
    (hrc : r.rcode ≠ Dns.Rcode.noError)
    (hques : Dns.ResponseQuestions q.header.opcode r.rcode q.question r.question)
    (hover : Dns.StandardQuestionOverflow q → r.rcode = Dns.Rcode.formErr)
    (hnone : q.opt? = none → r.opt? = none)
    (hsome : ∀ o, q.opt? = some o →
      (∃ o', r.opt? = some o' ∧ o'.version.val = 0 ∧ o'.dnssecOk = o.dnssecOk) ∧
      (¬ Dns.StandardQuestionOverflow q → (o.version.val ≠ 0 ↔ r.rcode = Dns.Rcode.badVers)))
    (hsend : Dns.SenderRules r)
    (hni : p.supportedOpcode q.header.opcode = false → ¬ Dns.StandardQuestionOverflow q →
      ((∃ o, q.opt? = some o ∧ o.version.val ≠ 0) → r.rcode = Dns.Rcode.badVers) ∧
      ((¬ ∃ o, q.opt? = some o ∧ o.version.val ≠ 0) → r.rcode = Dns.Rcode.notImp))
    (hzone : q.header.opcode.val = Dns.Opcode.query → ¬ Dns.StandardQuestionOverflow q →
      (∀ o, q.opt? = some o → o.version.val = 0) →
      ¬ Dns.Run.TransferRefusal q r → ¬ Dns.Run.ServerFailure r →
      ∀ z ∈ p.zones, Dns.Run.ServedZoneRules p.zones q r z) :
    Dns.Run.ServedOk p {
      on := on,
      src := src,
      dst := dst,
      query := b,
      reply := some (rs, rd, rb),
      sessionUnavailable := false } := by
  have hrecs : r.records = [] := by
    simp [Dns.Message.records, han, hns, har]
  have hrules : Dns.ResponseRRSetRules r := by
    refine ⟨?_, ?_, ?_, ⟨?_, ?_⟩⟩
    · intro a ha; rw [hrecs] at ha; cases ha
    · rw [hrecs]; exact List.Pairwise.nil
    · intro a ha; rw [han] at ha; cases ha
    · intro a ha; rw [hns] at ha; cases ha
    · intro a ha; rw [har] at ha; cases ha
  have hresp : Dns.ResponseTo q r :=
    ⟨hqr, hqr', hid, ⟨hop, hrd, hques, ⟨hover, hnone, hsome, ⟨hrules, hsend⟩⟩⟩⟩
  refine servedOk_decoded p on src dst rs rd b rb q hq haddr htcp
    ⟨r, some rb, r, ⟨truncation_whole hresp htc henc
      (le_trans hlen (responderLimit_ge p on q)), ?_, ?_⟩⟩
  · intro _ h; rw [had] at h; cases h
  · refine ⟨hcd, ⟨false, hra.trans hra_p.symm, ?_⟩, ?_, ⟨⟨?_, ?_⟩, ?_, ?_, ⟨hzone, Dns.Run.cnameLoopSignalled_of_no_cname fun x hx => by rw [han] at hx; cases hx⟩⟩⟩
    · intro _ _ h; rw [hra_p] at h; cases h
    · intro h; rw [haa] at h; cases h
    · refine ⟨?_, ?_⟩
      · intro a ha; rw [han] at ha; cases ha
      · intro _ _ _ a ha; rw [han] at ha; cases ha
    · intro _
      exact Or.inl hrc
    · intro x hx; rw [han, hns] at hx; cases hx
    · intro hsup hov
      obtain ⟨h1, h2⟩ := hni hsup hov
      exact ⟨hresp, h1, h2⟩

end DnsResponderServed
