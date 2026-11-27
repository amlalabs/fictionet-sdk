import DnsSatisfiable

/-!
# Witnesses for the retransmission backoff clause of `LookupOk`

RFC 1035 4.2.1 and RFC 1123 6.1.3.3 (5) bound the interval of a
retransmission: a query sent again to a server that has not replied. RFC 6891
6.2.2 lets a requestor that learns the server lacks EDNS "issue queries
without an OPT record"; that query follows the server's reply and retries
nothing. The clause of `LookupOk` (and of `Liveness.PrefixOk`) applies the
backoff to consecutive UDP transmissions to one server with no reply from that
server between them (`Lookup.RepliedBetween`).

* `fallback`: an EDNS query, the server's FORMERR without OPT 40 ms later, and
  the query without OPT at once. The clause accepts it; the clause as it was
  before (every pair of consecutive UDP sends to one server) rejects it.
* `resend`: the same query sent again to the same server 40 ms later with no
  reply between. The clause rejects it.
-/

namespace Dns.BackoffWitnesses

open Dns.Run Dns.Resolver Dns.Satisfiable

set_option maxRecDepth 100000

/-- The backoff clause of `LookupOk` and `Liveness.PrefixOk`. -/
def BackoffClause (p : Requestor) (l : Lookup) : Prop :=
  ∀ dst k t1 t2, (l.udpSendTimes dst)[k]? = some t1 →
    (l.udpSendTimes dst)[k + 1]? = some t2 →
    (∀ i1 i2, (l.udpSendsAt dst)[k]? = some i1 → (l.udpSendsAt dst)[k + 1]? = some i2 →
      ¬ l.RepliedBetween p.opq dst i1 i2) →
    p.backoff k ≤ t2 - t1

/-- The clause as it was: every pair of consecutive UDP sends to one server. -/
def OldBackoffClause (p : Requestor) (l : Lookup) : Prop :=
  ∀ dst k t1 t2, (l.udpSendTimes dst)[k]? = some t1 →
    (l.udpSendTimes dst)[k + 1]? = some t2 → p.backoff k ≤ t2 - t1

/-- `BackoffClause` is the clause `LookupOk` states. -/
theorem lookupOk_backoff {p : Requestor} {l : Lookup} (h : LookupOk p l) : BackoffClause p l :=
  h.2.2.2.2.2.1

/-- An EDNS query for `www.ex. A`. -/
@[simp] def qE : Message := ⟨hdr 20 false 0 false false 0, [wwwQ], [], [], [edns 1232]⟩
/-- FORMERR without OPT: the server lacks EDNS (RFC 6891 7). -/
@[simp] def rF : Message := ⟨hdr 20 true 0 false false 1, [wwwQ], [], [], []⟩
/-- The query again without OPT (RFC 6891 6.2.2). -/
@[simp] def qC : Message := ⟨hdr 21 false 0 false false 0, [wwwQ], [], [], []⟩

/-- The EDNS query, its FORMERR 40 ms later, and the query without OPT at the
reply's time. -/
def fallback : Lookup :=
  ⟨wwwQ, [.sent 1000 .udp (client 40004) server (b qE),
      .received 1040 .udp server (client 40004) (b rF),
      .sent 1040 .udp (client 40005) server (b qC)],
    none, none, 1040, ([], []), ([], []), 0, [server, server2], none, 0, false⟩

/-- The query sent again 40 ms later with no reply between. -/
def resend : Lookup :=
  ⟨wwwQ, [.sent 1000 .udp (client 40003) server (b q9),
      .sent 1040 .udp (client 40003) server (b q9)],
    none, none, 1040, ([], []), ([], []), 0, [server, server2], none, 0, false⟩

theorem fallback_times : fallback.udpSendTimes server = [1000, 1040] := by decide +kernel
theorem fallback_at : fallback.udpSendsAt server = [0, 2] := by decide +kernel

/-- The FORMERR at position 1 came from the server and answers the EDNS query
at position 0 (RFC 5452 9.1). -/
theorem fallback_replied : fallback.RepliedBetween true server 0 2 :=
  ⟨1, by decide, by decide, ⟨1040, .udp, client 40004, b rF, rfl⟩, 0, qE, rF,
    answers_of (by decide +kernel)⟩

theorem fallback_other {dst : Endpoint} (hd : server ≠ dst) : fallback.udpSendTimes dst = [] := by
  simp only [server] at hd
  simp [fallback, Lookup.udpSendTimes, List.filterMap, hd]

/-- Positive: the query without OPT right after the FORMERR keeps the clause. -/
theorem fallback_ok : BackoffClause requestor fallback := by
  intro dst k t1 t2 h1 h2 hno
  by_cases hd : server = dst
  · subst hd
    rw [fallback_times] at h1 h2
    match k, h2 with
    | 0, _ =>
      exact absurd fallback_replied
        (hno 0 2 (by rw [fallback_at]; rfl) (by rw [fallback_at]; rfl))
    | k + 1, h2 => simp at h2
  · rw [fallback_other hd] at h1
    simp at h1

/-- The clause as it was rejects it: 40 ms is below the first backoff. -/
theorem fallback_old_rejected : ¬ OldBackoffClause requestor fallback := by
  intro h
  have := h server 0 1000 1040 (by rw [fallback_times]; rfl) (by rw [fallback_times]; rfl)
  exact absurd this (by decide)

theorem resend_times : resend.udpSendTimes server = [1000, 1040] := by decide +kernel
theorem resend_at : resend.udpSendsAt server = [0, 1] := by decide +kernel

/-- Negative: sending again 40 ms later with no reply between breaks the
clause. -/
theorem resend_rejected : ¬ BackoffClause requestor resend := by
  intro h
  have := h server 0 1000 1040 (by rw [resend_times]; rfl) (by rw [resend_times]; rfl)
    (fun _ _ _ _ ⟨_, _, _, ⟨_, _, _, _, hi⟩, _⟩ => by
      have := List.mem_of_getElem? hi
      simp [resend] at this)
  exact absurd this (by decide)

/-- And no lookup with that log meets `LookupOk`. -/
theorem resend_not_lookupOk : ¬ LookupOk requestor resend :=
  fun h => resend_rejected (lookupOk_backoff h)

#print axioms fallback_ok
#print axioms fallback_old_rejected
#print axioms resend_rejected

end Dns.BackoffWitnesses
