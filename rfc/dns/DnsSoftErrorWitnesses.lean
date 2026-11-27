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
* `tcOverTcp`: a reply with TC set came over TCP;
* `unreachable` on `requestor4`: server A answered SERVFAIL and server B is
  IPv6 on a host with only an IPv4 source (`unreachable_rejected`: on a host
  with an IPv6 source too, no reason holds).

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
  fun _ _ => ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨1, 0, q9, rT, 1,
    client 40100, server, answers_of (by decide +kernel), rfl, by decide +kernel⟩)))))⟩

/-- None of the reasons: one query, then a soft error, breaks the clause. -/
theorem oneShot_rejected : ¬ SoftErrorClause requestor oneShot := by
  intro h
  exact softError_none (by decide) (by decide) rfl
    (Or.inr ⟨server, by simp [oneShot, Liveness.finish, Liveness.deadPrefix],
      replyAt_none_of (by simp [oneShot, Liveness.finish, Liveness.deadPrefix])⟩) rfl rfl
    (fun t c src dst b hm => by simp [oneShot, Liveness.finish, Liveness.deadPrefix] at hm)
    (h (by decide) rfl).2

/-- An IPv6 server, and an IPv6 source of the host. -/
@[simp] def server6 : Endpoint := ⟨[0x20, 1, 0xd, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x35], 53⟩
@[simp] def client6 : Endpoint := ⟨[0x20, 1, 0xd, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9], 40003⟩

/-- A host with only an IPv4 source. -/
def requestor4 : Requestor := { requestor with sources := some [client 40003] }

/-- A host with an IPv4 and an IPv6 source. -/
def requestor46 : Requestor := { requestor with sources := some [client 40003, client6] }

/-- Servers A (IPv4), which answered SERVFAIL, and B (IPv6). -/
def unreachable : Lookup := { allFailed with servers := [server2, server6] }

theorem unreachable_no_reply (opq : Bool) (i : Nat) (on : Transport) (rd : Endpoint) (r : Message) :
    unreachable.replyAt opq i ≠ some (on, server6, rd, r) := by
  unfold Lookup.replyAt
  match i with
  | 0 => simp [unreachable, allFailed]
  | 1 =>
    simp only [unreachable, allFailed, oneShot, Liveness.finish, Liveness.deadPrefix,
      List.getElem?_cons_succ, List.getElem?_cons_zero]
    split <;> simp
  | i + 2 => simp [unreachable, allFailed]

/-- On the IPv4-only host the IPv6 server cannot be reached: the new reason
(every server removed, at its limit or unreachable) allows the soft error. -/
theorem unreachable_ok : SoftErrorClause requestor4 unreachable := by
  refine fun _ _ => ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    ⟨by simp [unreachable], ?_⟩)))))⟩
  intro dst hd
  simp only [unreachable, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · exact Or.inl ⟨1, 0, q9, rS, .udp, client 40003, answers_of (by decide +kernel),
      by decide +kernel, by decide, by decide⟩
  · refine Or.inr (Or.inr (Or.inr ⟨[client 40003], rfl, ?_⟩))
    intro src hs
    simp only [List.mem_singleton] at hs
    subst hs
    simp [Endpoint.SameFamily]

/-- The same lookup on a host with an IPv6 source too breaks the clause: none
of the reasons holds. The first six do not read the host's sources, so they
fail on `requestor4` as well, and `unreachable_ok` rests on the seventh. -/
theorem unreachable_rejected : ¬ SoftErrorClause requestor46 unreachable := by
  intro h
  have hu : unreachable.transmissions = 1 := by decide
  rcases (h (by decide) rfl).2 with h | ⟨dst, h | h⟩ | ⟨t, h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩ |
      ⟨i, j, q, r, c, qs, qd, -, -, h⟩ | ⟨-, h⟩
  · revert h; decide
  · have := sendsTo_le unreachable .udp dst unreachable.question
    simp only [requestor46, requestor, limits] at h; omega
  · have := sendsTcp_le unreachable dst unreachable.question
    simp only [requestor46, requestor, limits] at h; omega
  · cases h
  · obtain ⟨i, j, q, r, on, rd, -, hr, -⟩ := h server6 (by simp [unreachable])
    exact unreachable_no_reply _ _ _ _ _ hr
  · cases h
  · obtain ⟨t, b, hm⟩ := queryAt_mem h
    simp [unreachable, allFailed] at hm
  · rcases h server6 (by simp [unreachable]) with ⟨i, j, q, r, on, rd, -, hr, -⟩ | h | h |
        ⟨srcs, hs, hno⟩
    · exact unreachable_no_reply _ _ _ _ _ hr
    · revert h; decide
    · revert h; decide
    · simp only [requestor46, Option.some.injEq] at hs
      subst hs
      exact hno client6 (by simp) (by simp [Endpoint.SameFamily])

#print axioms workUsed_ok
#print axioms l5_ok
#print axioms pastDeadline_ok
#print axioms allFailed_ok
#print axioms ednsRefused_ok
#print axioms tcOverTcp_ok
#print axioms oneShot_rejected
#print axioms unreachable_ok
#print axioms unreachable_rejected

end Dns.SoftErrorWitnesses
