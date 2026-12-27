import TcpProtoSpec.UserTimeoutPutOffWitnesses

/-!
# The user timeout while the peer's window is closed

RFC 9293 §3.8.6.1: "As long as the receiving TCP peer continues to send acknowledgments in
response to the probe segments, the sending TCP peer MUST allow the connection to stay open
(MUST-37)." The user timeout is 500 ms. The peer answers the probe of 1,015 ms, and the next one
goes two seconds later: the connection ends at 3,515 ms, if that probe goes unanswered, and not
before.
-/

namespace TcpProtoSpec.UserTimeoutProbeWitnesses

open TcpProtoSpec TcpProtoSpec.TcpAuditR3Witnesses

def probe (t : Nat) : Entry Unit := .sent (mkTx t 1001 5001 fAck (data := [1])) sMore

/-- An ACK that takes nothing and keeps the window closed. -/
def closed (t : Nat) : Entry Unit := .received (mkRx t 5001 1001 fAck 5001 (window := 0)) rMore

def probed : List (Entry Unit) :=
  [.user 0 (.setUserTimeout (some 500)), .sent openSyn sMore, .received peerSynAck rMore, .sent synAckAck sMore,
    closed 15, probe 1015, closed 1020, probe 3015]

theorem expires_after_the_unanswered_probe :
    userTimeoutExpiredAt agreed probed 3514 = false ∧ userTimeoutExpiredAt agreed probed 3515 = true := by
  decide +kernel

theorem end_accepted : TimeoutCloseOk ecfg agreed (probed ++ [.wire (.closed 3515 .timeout)]) := by
  intro i t _ _ at_
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => cases at_
  | 8 =>
    cases at_
    exact .inr (.inl ⟨rfl, by decide +kernel, 500, 1001, 3015, by decide +kernel, by decide +kernel,
      .inl (by decide +kernel), by decide +kernel, by decide⟩)
  | _ + 9 => cases at_

/-- A host that ends the connection as soon as it has sent the probe. -/
theorem early_end_refused : ¬ TimeoutCloseOk ecfg agreed (probed ++ [.wire (.closed 3015 .timeout)]) := by
  intro ok
  rcases ok 8 3015 .timeout (.inl rfl) rfl with
    ⟨j, _, _, _, response, at_, _⟩ | ⟨_, _, ms, y, f, set_, oldest, _, since, over⟩ | ⟨_, _, on, _⟩
  · have before := lt_of_inResponse response
    match j with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => cases at_
    | _ + 8 => omega
  · obtain rfl : ms = 500 := Option.some.inj (set_.symm.trans (by decide +kernel))
    obtain rfl : y = 1001 := Option.some.inj (oldest.symm.trans (by decide +kernel))
    obtain rfl : f = 3015 := Option.some.inj (since.symm.trans (by decide +kernel))
    omega
  · exact absurd on (by decide +kernel)

end TcpProtoSpec.UserTimeoutProbeWitnesses
