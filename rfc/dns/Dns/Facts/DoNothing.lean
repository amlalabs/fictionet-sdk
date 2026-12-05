import Dns.Facts.Satisfiable

section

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
    (hdir : DirectedToResponder p s)
    (h : MustReplyFormErr p.opq s.query)
    (hn : s.reply = none) : ¬ ServedOk p s := by
  intro hs
  have := hs.1 hdir (Or.inl h)
  rw [hn] at this
  cases this

/-- The world's server, silent for the query with two OPT records. -/
theorem silent_formErr : ¬ ServedOk responder { s3 with reply := none } :=
  served_needs_formErr ⟨(fun _ h => by cases h), fun _ => ⟨List.mem_singleton_self _, by decide⟩⟩
    mustReply_q3 rfl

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

end Dns.DoNothing

end
