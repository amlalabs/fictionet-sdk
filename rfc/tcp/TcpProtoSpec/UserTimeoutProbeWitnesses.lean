import TcpProtoSpec.UserTimeoutPutOffWitnesses

/-!
# The user timeout while the peer's window is closed

RFC 9293 §3.8.6.1: "As long as the receiving TCP peer continues to send acknowledgments in
response to the probe segments, the sending TCP peer MUST allow the connection to stay open
(MUST-37)." The user timeout is 500 ms. The peer answers the probe of 1,015 ms, and the next one
goes two seconds later: the connection ends at 3,515 ms, if that probe goes unanswered, and not
before. That holds for an octet sent into the closed window and for the empty probe.
-/

namespace TcpProtoSpec.UserTimeoutProbeWitnesses

open TcpProtoSpec TcpProtoSpec.TcpAuditR3Witnesses

/-- The octet at SND.UNA, sent into the closed window. -/
def octet (t : Nat) : Entry Unit := .sent (mkTx t 1001 5001 fAck (data := [65])) sMore

/-- The empty segment at SND.UNA - 1. -/
def empty (t : Nat) : Entry Unit := .sent (mkTx t 1000 5001 fAck) sMore

/-- An ACK that takes nothing and keeps the window closed. -/
def closed (t : Nat) : Entry Unit := .received (mkRx t 5001 1001 fAck 5001 (window := 0)) rMore

/-- Text waits for a closed window; the peer answers the first probe and not the second. -/
def probed (probe : Nat → Entry Unit) : List (Entry Unit) :=
  [.user 0 (.setUserTimeout (some 500)), .sent openSyn sMore, .received peerSynAck rMore, .sent synAckAck sMore,
    .user 14 (.send [65] false false), closed 15, probe 1015, closed 1020, probe 3015]

theorem expires_after_the_unanswered_probe : ∀ probe ∈ [octet, empty],
    userTimeoutExpiredAt agreed (probed probe) 3514 = false ∧
      userTimeoutExpiredAt agreed (probed probe) 3515 = true := by
  decide +kernel

theorem end_accepted : ∀ probe ∈ [octet, empty],
    TimeoutCloseOk ecfg agreed (probed probe ++ [.wire (.closed 3515 .timeout)]) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  constructor
  all_goals
    intro i t _ _ at_
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => cases at_
    | 9 =>
      cases at_
      first
      | exact .inr (.inr (.inl ⟨rfl, by decide +kernel, 500, 1001, 3015, by decide +kernel, by decide +kernel,
          .inl (by decide +kernel), by decide +kernel, by decide⟩))
      | exact .inr (.inr (.inr (.inl ⟨rfl, by decide +kernel, by decide +kernel, 500, 3015, by decide +kernel,
          by decide +kernel, by decide⟩)))
    | _ + 10 => cases at_

/-- What the user timeout's clause for a segment outstanding asks makes the timeout expired. -/
private theorem expired_of_segment {a : Agreed} {pre : List (Entry Unit)} {t ms f : Nat} {y : UInt32}
    (unanswered : probesAnswered a (proj pre) = false) (set_ : userTimeoutNow pre = some ms)
    (oldest : earliestRtoPosition a pre = some y)
    (resent : relistens a (proj pre) = false ∨ 0 < retransmissionTimeouts a pre y)
    (since : rtoStallSince a pre y = some f) (over : f + ms ≤ t) : userTimeoutExpiredAt a pre t = true := by
  simp [userTimeoutExpiredAt, unanswered, set_, oldest, resent, since, over]

/-- So does its clause for the probes of a closed window. -/
private theorem expired_of_probes {a : Agreed} {pre : List (Entry Unit)} {t ms f : Nat}
    (waits : windowWaits a pre = true) (unanswered : windowProbesAnswered a pre = false)
    (set_ : userTimeoutNow pre = some ms) (since : (windowProbes a pre).2.2 = some f) (over : f + ms ≤ t) :
    userTimeoutExpiredAt a pre t = true := by
  simp [userTimeoutExpiredAt, waits, unanswered, set_, since, over]

/-- A host that ends the connection as soon as it has sent the probe. -/
theorem early_end_refused : ∀ probe ∈ [octet, empty],
    ¬ TimeoutCloseOk ecfg agreed (probed probe ++ [.wire (.closed 3015 .timeout)]) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  constructor
  all_goals
    intro ok
    rcases ok 9 3015 .timeout (.inl rfl) rfl with
      ⟨j, _, _, _, response, at_, _⟩ | ⟨_, _, _, _, _, expired, _⟩ |
      ⟨_, unanswered, _, _, _, set_, oldest, resent, since, over⟩ |
      ⟨_, waits, unanswered, _, _, set_, since, over⟩ | ⟨_, _, _, on, _⟩
    · have before := lt_of_inResponse response
      match j with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => cases at_
      | _ + 9 => omega
    · exact noProbeTimeouts_absurd (by decide +kernel) expired
    · exact absurd (expired_of_segment unanswered set_ oldest resent since over) (by decide +kernel)
    · exact absurd (expired_of_probes waits unanswered set_ since over) (by decide +kernel)
    · exact absurd on (by decide +kernel)

end TcpProtoSpec.UserTimeoutProbeWitnesses
