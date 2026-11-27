import DnsSatisfiable

/-!
# Endpoints that do nothing break the rules

Where an RFC requires an endpoint to act, the endpoint that does nothing
fails the spec:

* a responder that does not reply to a query with two OPT records (RFC 6891
  6.1.1: "a FORMERR (RCODE=1) MUST be returned"), or to a query for an EDNS
  version it does not implement (RFC 6891 6.1.3: "it MUST respond with
  RCODE=BADVERS");
* a responder that takes up none of the queries pipelined on a TCP
  connection (RFC 7766 6.2.1.1);
* a resolver that sent a query, used no reply and returned nothing (RFC
  1123 6.1.3.3: "MUST give up and return a soft error");
* a resolver that, given a reply with TC set, does not ask again on a larger
  channel (RFC 2181 9);
* a caching resolver that does not cache an authoritative name error
  (RFC 2308 8: "if a resolver caches anything it must also cache negative
  answers");
* a middlebox that passes nothing (RFC 6891 6.2.6: "MUST NOT limit DNS
  messages over UDP to 512 bytes").

Each statement is shown on the world of `DnsSatisfiable`, where the same
endpoint that acts meets every rule (`satisfiable`).
-/

namespace Dns.DoNothing

open Dns.Run Dns.Resolver Dns.Satisfiable

/-- A responder that sends nothing back for a query the RFC requires it to
answer with FORMERR fails `ServedOk`, whatever else it is. -/
theorem served_needs_formErr {p : Responder} {s : Served}
    (hsess : ∀ c, s.on = .tcp c → s.sessionUnavailable = false)
    (h : MustReplyFormErr p.opq s.query)
    (hn : s.reply = none) : ¬ ServedOk p s := by
  intro hs
  have := hs.1 hsess (Or.inl h)
  rw [hn] at this
  cases this

/-- A responder that sends nothing back for a query with an EDNS version it
does not implement fails `ServedOk`. -/
theorem served_needs_badVers {p : Responder} {s : Served} {q : Message}
    (hsess : ∀ c, s.on = .tcp c → s.sessionUnavailable = false)
    (hd : decodeWith p.opq s.query = .ok q) (hq : q.header.qr = false) {o : Opt}
    (ho : q.opt? = some o) (hv : o.version.val ≠ 0) (hn : s.reply = none) : ¬ ServedOk p s := by
  intro hs
  have := hs.2.1 hsess q hd hq ⟨o, ho, hv⟩
  rw [hn] at this
  cases this

/-- The world's server, silent for the query with two OPT records. -/
theorem silent_formErr : ¬ ServedOk responder { s3 with reply := none } :=
  served_needs_formErr (fun _ h => by cases h) mustReply_q3 rfl

/-- The world's server, silent for the query with EDNS version 1. -/
theorem silent_badVers : ¬ ServedOk responder { s4 with reply := none } :=
  served_needs_badVers (fun _ h => by cases h) decT_q4 rfl (o := ⟨1232, 0, 1, false, 0, []⟩)
    rfl (by decide) rfl

/-- The world's run with every reply withheld fails `ResponderRunOk`. -/
theorem silent_run :
    ¬ ResponderRunOk responder
      ⟨responderRun.served.map fun s => { s with reply := none }, responderRun.streams⟩ := by
  intro h
  exact silent_formErr (h.1 _ (List.mem_map.mpr ⟨s3, by simp [responderRun], rfl⟩))

/-- A responder that took up none of the two pipelined queries on its TCP
connection fails `ResponderRunOk` (RFC 7766 6.2.1.1). -/
theorem untaken_pipeline (p : Responder) : ¬ ResponderRunOk p ⟨[], [(1, stream)]⟩ := by
  intro h
  have h1 := h.2.1 1 stream (List.mem_singleton_self _)
  have h2 := pipelined
  unfold PipelinedQueriesHandled at h1 h2
  have h3 : ResponderRun.onConnection ⟨[], [(1, stream)]⟩ 1 = [] := rfl
  rw [h3, ← h2] at h1
  cases h1

/-- A lookup that sent a query, used no reply and returned nothing fails
`LookupOk` (RFC 1123 6.1.3.3). -/
theorem silent_lookup {p : Requestor} {l : Lookup} (hs : 0 < l.transmissions)
    (hu : l.used = none) (hr : l.result = none) : ¬ LookupOk p l := by
  intro h
  have := (h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hs hu).1
  rw [hr] at this
  cases this

/-- The world's lookup to the dead server, returning nothing. -/
theorem silent_l5 : ¬ LookupOk requestor { l5 with result := none } :=
  silent_lookup (by decide) rfl rfl

/-- The `big.ex.` lookup that, given the truncated UDP reply, stops there
with a soft error instead of asking again over TCP. -/
def tcIgnored : Lookup :=
  ⟨bigQ, [.sent 1020 .udp (client 40002) server (b q5),
      .received 1020 .udp server (client 40002) (b r5)],
    none, some .temporaryFailure, 1020, ([e1], [e1]), ([n1], [n1]), 0, [server, server2], none, 0, false⟩

theorem tcIgnored_fails : ¬ LookupOk requestor tcIgnored := by
  intro h
  have ha : tcIgnored.Answers true 1 0 q5 r5 :=
    answers_of (by decide +kernel)
  obtain ⟨on, ⟨qs, qd, hq⟩, ht | ⟨-, -, hw⟩⟩ := h.2.2.2.2.2.2.2.2.2.1 1 0 q5 r5 ha rfl
  swap
  · exact softError_none (by decide +kernel) (by decide +kernel) rfl
      (Or.inr ⟨server2, by simp [tcIgnored], replyAt_none_of (by simp [tcIgnored])⟩) rfl rfl
      (fun t c src dst b hm => by simp [tcIgnored] at hm) hw
  have hq0 : tcIgnored.queryAt 0 = some (.udp, client 40002, server, q5) := by decide +kernel
  rw [hq0] at hq
  cases hq
  have hrq : tcIgnored.requeryLimit 1 = none := by decide +kernel
  rw [hrq] at ht
  obtain ⟨n, hn, _⟩ := (ht.2.2 rfl).2 (by decide)
  cases hn

/-- The NXDOMAIN lookup of a caching resolver that keeps its negative cache
empty. -/
def noNegativeCache : Lookup := { l2 with negative := ([], []) }

theorem noNegativeCache_fails : ¬ LookupOk requestor noNegativeCache := by
  intro h
  have ha : noNegativeCache.Answers true 1 0 q2 r2 := answers_of (by decide +kernel)
  have hn := (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 1 rfl 0 q2 r2 ha).2
  obtain ⟨e, he, _⟩ := hn.2.2 rfl rfl rfl nxN 1 .nameError
    ⟨by decide, nxQ, by simp, rfl, .question _ rfl, fun ⟨c, hc, _⟩ => by simp at hc⟩
    ⟨soaSent, by simp, rfl, rfl, by decide⟩ (fun _ h => by cases h)
  cases he

/-- A middlebox that passes nothing limits DNS over UDP below every size. -/
theorem blocking_middlebox (limit : Nat) : ¬ MiddleboxUdpLimit (fun _ => False) limit := by
  rintro ⟨hl, h⟩
  exact h (b q1) ⟨q1, dec_q1⟩ (Nat.le_trans (by decide +kernel) (Nat.le_of_lt hl))

#print axioms silent_run
#print axioms untaken_pipeline
#print axioms silent_l5
#print axioms tcIgnored_fails
#print axioms noNegativeCache_fails
#print axioms blocking_middlebox

end Dns.DoNothing
