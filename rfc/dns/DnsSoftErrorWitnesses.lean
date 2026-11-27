import DnsLiveness
import DnsBackoffWitnesses

/-!
# Witnesses for the soft-error clause of `LookupOk`

A lookup that sent a query and used no reply ends with a temporary failure,
and only for a reason `Lookup.SoftErrorAllowed` gives (RFC 1035 7.1, RFC 1123
6.1.3.3 (2), RFC 6891 6.2.2, RFC 2181 9). One lookup per reason meets the
clause:

* `workUsed`: one transmission and 127 units of other work, of 128;
* `l5`: four transmissions of one query to one server, the most allowed;
* `pastDeadline`: one transmission, then the client's deadline passed;
* `allFailed`: the one server the client gave answered SERVFAIL;
* `ednsRefused`: EDNS required, and the server answered the OPT query with
  FORMERR without OPT;
* `tcOverTcp`: a reply with TC set came over TCP.

`oneShot`, which sent one query and gave up with none of these, breaks the
clause (and `AuditClaudeWitnesses.one_shot_lookup_ok`: it is not `LookupOk`).
-/

namespace Dns.SoftErrorWitnesses

open Dns.Run Dns.Resolver Dns.Satisfiable

set_option maxRecDepth 100000

/-- The soft-error clause of `LookupOk`. -/
def SoftErrorClause (p : Requestor) (l : Lookup) : Prop :=
  0 < l.transmissions → l.used = none →
    l.result = some .temporaryFailure ∧ l.SoftErrorAllowed p

/-- `SoftErrorClause` is the clause `LookupOk` states. -/
theorem lookupOk_softError {p : Requestor} {l : Lookup} (h : LookupOk p l) :
    SoftErrorClause p l :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- One query to the second server and a soft error, with no reason given. -/
def oneShot : Lookup := Liveness.finish Liveness.deadPrefix

/-- Work: one transmission and 127 other units use up all 128. -/
def workUsed : Lookup := { oneShot with otherWork := 127 }

theorem workUsed_ok : SoftErrorClause requestor workUsed :=
  fun _ _ => ⟨rfl, Or.inl (by decide)⟩

/-- Retry limit: `l5` sent its query to the second server `1 + 3` times. -/
theorem l5_ok : SoftErrorClause requestor l5 :=
  lookupOk_softError lookup_l5

/-- Deadline: the client's deadline of 1020 passed; the lookup ended at 1030. -/
def pastDeadline : Lookup := { oneShot with deadline := some 1020, ended := 1030 }

theorem pastDeadline_ok : SoftErrorClause requestor pastDeadline := by
  refine fun _ _ => ⟨rfl, Or.inr (Or.inr (Or.inl ⟨1020, rfl, by decide, fun e he => ?_⟩))⟩
  simp [pastDeadline, oneShot, Liveness.finish, Liveness.deadPrefix] at he
  subst he
  decide

/-- SERVFAIL from the second server to the query `q9`. -/
@[simp] def rS : Message := ⟨hdr 9 true 0 false false 2, [wwwQ], [], [], []⟩

/-- Every server failed: the one server the client gave answered SERVFAIL. -/
def allFailed : Lookup :=
  { oneShot with
    log := [.sent 1000 .udp (client 40003) server2 (b q9),
      .received 1010 .udp server2 (client 40003) (b rS)],
    servers := [server2] }

theorem allFailed_ok : SoftErrorClause requestor allFailed := by
  refine fun _ _ => ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp [allFailed], ?_⟩)))⟩
  intro dst hd
  simp only [allFailed, List.mem_singleton] at hd
  subst hd
  exact ⟨1, 0, q9, rS, .udp, client 40003, answers_of (by decide +kernel), by decide +kernel,
    by decide, by decide⟩

/-- EDNS required and refused: the server answered the OPT query `qE` with
FORMERR without OPT. -/
def ednsRefused : Lookup :=
  { oneShot with
    log := [.sent 1000 .udp (client 40004) server (b BackoffWitnesses.qE),
      .received 1040 .udp server (client 40004) (b BackoffWitnesses.rF)],
    ednsRequired := true }

theorem ednsRefused_ok : SoftErrorClause requestor ednsRefused :=
  fun _ _ => ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, 1, 0, BackoffWitnesses.qE,
    BackoffWitnesses.rF, answers_of (by decide +kernel), by decide, Or.inr rfl⟩))))⟩

/-- A truncated reply to the query `q9` over the TCP connection. -/
@[simp] def rT : Message := ⟨hdr 9 true 0 false true 0, [wwwQ], [], [], []⟩

/-- A truncated reply over TCP: no larger channel is left. -/
def tcOverTcp : Lookup :=
  { oneShot with
    log := [.sent 1000 (.tcp 1) (client 40100) server (b q9),
      .received 1010 (.tcp 1) server (client 40100) (b rT)] }

theorem tcOverTcp_ok : SoftErrorClause requestor tcOverTcp :=
  fun _ _ => ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨1, 0, q9, rT, 1, client 40100,
    server, answers_of (by decide +kernel), rfl, by decide +kernel⟩))))⟩

/-- None of the reasons: one query, then a soft error, breaks the clause. -/
theorem oneShot_rejected : ¬ SoftErrorClause requestor oneShot := by
  intro h
  exact softError_none (by decide) (by decide) rfl rfl rfl
    (fun t c src dst b hm => by simp [oneShot, Liveness.finish, Liveness.deadPrefix] at hm)
    (h (by decide) rfl).2

#print axioms workUsed_ok
#print axioms l5_ok
#print axioms pastDeadline_ok
#print axioms allFailed_ok
#print axioms ednsRefused_ok
#print axioms tcOverTcp_ok
#print axioms oneShot_rejected

end Dns.SoftErrorWitnesses
