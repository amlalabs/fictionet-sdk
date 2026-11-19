import QuicConnWireSettle
import QuicConnInitialAck
import QuicConnBound

/-!
# The refusals of Decision 12, arm by arm

`RefusedAt` (QuicConnWire) names why the engine did not process an arriving
ACK: `¬ Routable`, `¬ Fresh`, `PeerFault` or `ReceiveFull`. Two arms narrow
here.

* `¬ Fresh` because the number was received before (`duplicate_arm`): the
  first packet with that number was processed by `Step.receive`, so its ACK
  frames already left what they cover acknowledged, or the connection ended.
  A duplicate with the same frames therefore discharges the outcome. What
  remains is a peer that sent two different packets under one number, which
  RFC 9000 section 12.3 forbids ("A QUIC endpoint MUST NOT reuse a packet
  number within the same packet number space in one connection"). A number
  below the receive floor that was never received stays as it is: that is the
  receive window (`receiveWindow`, RFC 9000 section 12.3), a stated limit.
* `ReceiveFull` for a packet with no STREAM and no PATH_CHALLENGE frame
  (`ack_packet_full`): `pendingLimit` needs stream frames and `responseLimit`
  cannot be passed by a packet with no PATH_CHALLENGE on a reachable state, so
  what remains is the ECN field limit, the receive floor blocked by an owed
  acknowledgment, a server's first flight before the version is known, and a
  new address past `pathLimit`.
-/

namespace QuicConnSpec

open QuicSpec

theorem credit_new_received (s : Machine) (p : Packet) (t : Machine) :
    (creditNew s p t).received = t.received := rfl

theorem observe_received (y : Machine) (p : Packet) (m : Bool) :
    (observePath y p m).received = y.received := rfl

/-- `recordReceive` records the packet's own number and no other. -/
theorem record_receive_received_at (y : Machine) (p : Packet) (v : Bool) {sp : Space} {j : Nat}
    (got : (recordReceive y p v).received sp j = true) (before : y.received sp j = false) :
    sp = p.space ∧ j = p.number := by
  by_cases e : sp = p.space
  · subst e
    by_cases f : j = p.number
    · exact ⟨rfl, f⟩
    · have same : (recordReceive y p v).received p.space j = y.received p.space j := by
        show setAt y.received p.space (setAt (y.received p.space) p.number true) p.space j = _
        rw [setAt_same, setAt_other _ _ _ _ f]
      rw [same, before] at got
      cases got
  · have same : (recordReceive y p v).received sp j = y.received sp j := by
      show setAt y.received p.space (setAt (y.received p.space) p.number true) sp j = _
      rw [setAt_other _ _ _ _ e]
    rw [same, before] at got
    cases got

/-- A packet step that records a number as received for the first time is
`Step.receive` of a packet with that number, and the packet's ACK frames leave
what they cover acknowledged, or the connection is no longer live. -/
theorem packet_newly_received {s t : Machine} {p : Packet} {out : List Effect}
    (step : Step s (.packet p) out t) {sp : Space} {j : Nat}
    (got : t.received sp j = true) (before : s.received sp j = false) :
    sp = p.space ∧ j = p.number ∧ ∀ f ∈ p.frames, ∀ n, f.ackCovers n = true →
      t.peerAcked p.space n = true ∨ ¬ Live t.phase := by
  cases step
  case receive framesStep _ _ =>
    have gen := apply_generation_owed s p
    have facts := frames_owed_facts framesStep
    rw [credit_new_received, observe_received] at got
    have kept : ∀ x : Machine,
        (if s.role = .server ∧ p.space = .handshake then discard x .initial else x).received =
          x.received := by
      intro x
      split <;> rfl
    rw [kept] at got
    obtain ⟨e1, e2⟩ := record_receive_received_at _ p _ got (by rw [facts.received, gen.2.1]; exact before)
    refine ⟨e1, e2, fun f mem n cov => ?_⟩
    rcases frames_ack_acks framesStep mem cov with acked | retiring
    · left
      rw [credit_new_peer, observe_peer]
      split
      · rw [discard_peer, record_receive_peer]; exact acked
      · rw [record_receive_peer]; exact acked
    · right
      split
      · exact retiring_not_live retiring
      · exact retiring_not_live retiring
  all_goals
    exfalso
    revert got
    simp [closing, draining, recordFailure, before]

/-- Every number recorded as received was recorded by `Step.receive` of a
packet with that number at an earlier step, whose ACK frames left what they
cover acknowledged, or the connection ended at that step. -/
theorem received_history (tr : Trace) {sp : Space} {j : Nat} :
    ∀ i, i ≤ tr.steps → (tr.state i).received sp j = true →
      ∃ k q, k < i ∧ tr.event k = .packet q ∧ q.space = sp ∧ q.number = j ∧
        ∀ f ∈ q.frames, ∀ n, f.ackCovers n = true →
          (tr.state (k + 1)).peerAcked sp n = true ∨ ¬ Live (tr.state (k + 1)).phase
  | 0, _, got => by
    obtain ⟨role, aead, config, localId, original, peer, token, address, vt, -, first⟩ := tr.start
    rw [first] at got
    simp [initial] at got
  | i + 1, le, got => by
    by_cases had : (tr.state i).received sp j = true
    · obtain ⟨k, q, ki, rest⟩ := received_history tr i (by omega) had
      exact ⟨k, q, by omega, rest⟩
    · have step := tr.valid i (by omega)
      by_cases pk : ∃ q, tr.event i = .packet q
      · obtain ⟨q, eq⟩ := pk
        rw [eq] at step
        obtain ⟨e1, e2, acks⟩ := packet_newly_received step got (by simpa using had)
        subst e1
        subst e2
        exact ⟨i, q, by omega, eq, rfl, rfl, acks⟩
      · exact absurd (step_received_back step (fun q e => pk ⟨q, e⟩) got) had

/-- RFC 9000 section 12.3, the `¬ Fresh` arm of `Refused` with the number
received before: the ACK frames of the first packet with that number already
left what they cover acknowledged at step `i`, or the connection is no longer
live, or the peer sent a different packet under the same number (RFC 9000
section 12.3: "A QUIC endpoint MUST NOT reuse a packet number within the same
packet number space in one connection"). -/
theorem duplicate_arm (tr : Trace) {space : Space} {i n : Nat} {p : Packet}
    (lt : i < tr.steps) (ev : tr.event i = .packet p) (sp : p.space = space)
    (cov : ∃ f ∈ p.frames, f.ackCovers n = true)
    (dup : (tr.state i).received p.space p.number = true) :
    (tr.state i).peerAcked space n = true ∨ ¬ Live (tr.state i).phase ∨
      ∃ k q, k < i ∧ tr.event k = .packet q ∧ q.space = space ∧ q.number = p.number ∧
        q.frames ≠ p.frames := by
  obtain ⟨k, q, ki, evk, qs, qn, acks⟩ := received_history tr i (Nat.le_of_lt lt) dup
  by_cases same : q.frames = p.frames
  · obtain ⟨f, mem, c⟩ := cov
    rcases acks f (same ▸ mem) n c with acked | dead
    · exact .inl (sp ▸ trace_peer_acked (show k + 1 ≤ i by omega) (Nat.le_of_lt lt) acked)
    · exact .inr (.inl (trace_not_live tr (show k + 1 ≤ i by omega) (Nat.le_of_lt lt) dead))
  · exact .inr (.inr ⟨k, q, ki, evk, qs.trans sp, qn, same⟩)

/-- Decision 12, the `ReceiveFull` arm for a packet with no STREAM and no
PATH_CHALLENGE frame on a bounded state (every reachable state,
`reachable_bounded`): `pendingLimit` needs stream frames, and the queued
PATH_RESPONSE data never exceeds `responseLimit` (`RecvBounded.responses`).
What remains: the ECN count at 2^62 (RFC 9000 section 19.3.2), the receive
floor blocked by an owed acknowledgment (sections 13.2.1 and 21.9), a server's
retained first flight before the version is known (RFC 9001 section 4.3), and
a new address past `pathLimit` (sections 8.2 and 9). -/
theorem ack_packet_full {s : Machine} {p : Packet} (bounded : Bounded s)
    (noStream : CarriesStreamFrame p.frames = false) (noChallenge : ChallengeFrames p.frames = 0)
    (full : ReceiveFull s p) :
    EcnFull s p ∨ WindowBlocked s p ∨
      (s.role = .server ∧ s.versionKnown = false ∧ s.config.firstFlightLimit ≤ s.firstFlight.length) ∨
      (¬ Known s p.source ∧ ¬ AtMost (Known s) (s.config.pathLimit - 1)) := by
  rcases full with e | w | f | ⟨c, -⟩ | r | k
  · exact .inl e
  · exact .inr (.inl w)
  · exact .inr (.inr (.inl f))
  · rw [noStream] at c
    cases c
  · have := bounded.receive.responses
    rw [noChallenge] at r
    omega
  · exact .inr (.inr (.inr k))

#print axioms packet_newly_received
#print axioms received_history
#print axioms duplicate_arm
#print axioms ack_packet_full

end QuicConnSpec
