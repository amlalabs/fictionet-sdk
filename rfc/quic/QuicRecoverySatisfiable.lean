import QuicSatisfiable

/-!
# The PTO timer, persistent congestion, bursts and the spin bit

Rules of `rfc/quic` that `QuicSatisfiable` does not reach, each met by a
concrete endpoint that does the work, and, where the RFC says the endpoint
MUST act, broken by doing nothing:

* RFC 9002 6.2.1, 6.2.2.1: a client in the handshake with an Initial in
  flight arms its PTO timer for the Initial space at the time the RFC gives
  (`pto_satisfiable`); a client that leaves the timer unset breaks the rule
  (`pto_unset_fails`, 6.2.2.1: the client MUST set the timer if it has not
  received an acknowledgment for any of its Handshake packets and the
  handshake is not confirmed).
* RFC 9002 7.6.2: two ack-eliciting packets lost 1 s apart with nothing
  acknowledged between them, after a first RTT sample, establish persistent
  congestion with a 300 ms duration (`persistent_satisfiable`); the
  controller then drops to the minimum window (`persistent_step`), and has
  no such step when persistent congestion is not established
  (`persistent_needs_establishing`). The response rule is met by that
  controller (`persistent_response_satisfiable`) and broken by keeping the
  window (`persistent_unreduced_fails`).
* RFC 9002 7 and RFC 9000 13.3: the controller of RFC 9002 meets the
  controller choice rule (`newreno_choice`); a controller that ignores a loss
  does not (`ignoring_choice_fails`).
* RFC 9002 7.7: an unpaced burst within the initial window
  (`burst_satisfiable`), and an unpaced burst above it breaks the rule
  (`burst_fails`).
* RFC 9000 17.4: a client with the spin bit enabled sends the inverse of the
  spin bit of the server's latest packet (`spin_satisfiable`); sending the
  other value breaks the rule (`spin_wrong_fails`).
-/

namespace QuicSpec.RecoverySatisfiable

open QuicSpec QuicSpec.Recovery

/-! ## The PTO timer -/

/-- A client during the handshake: an ack-eliciting Initial sent at 100 ms is
in flight, no Handshake packet is acknowledged, nothing is confirmed, no loss
timer is set. -/
def handshakeClient : PtoState where
  lastAckElicitingSent := fun sp => if sp = .initial then some 100 else none
  ackElicitingInFlight := fun sp => decide (sp = .initial)
  confirmed := false
  lossTimerSet := false
  amplificationBlocked := false
  handshakeAcked := false
  role := .client

/-- The PTO period of each space: 300 ms. -/
def period (_ : Space) : Rat := 300

/-- RFC 9002 6.2.1: the timer is set for the Initial space, one PTO after the
last ack-eliciting Initial was sent. -/
theorem pto_satisfiable :
    PtoTimerOk handshakeClient period (some (.initial, 400)) ∧
      PtoTimerValue handshakeClient period 150 (some (.initial, 400)) := by
  refine ⟨⟨fun h => by simp [handshakeClient] at h, fun t h => by simp at h,
    fun h => by simp [handshakeClient] at h, fun _ _ _ _ => rfl, ?_⟩, ?_⟩
  · intro sp t h _ sp' _ _ last hl
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [handshakeClient] at hl
    split at hl
    · simp only [Option.some.injEq] at hl
      subst hl
      simp [period]; norm_num
    · cases hl
  · intro sp t h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .inl ⟨by simp [handshakeClient], 100, by simp [handshakeClient], by simp [period]; norm_num⟩

/-- RFC 9002 6.2.2.1: such a client must arm its PTO timer; leaving it unset
breaks the rule. -/
theorem pto_unset_fails : ¬ PtoTimerOk handshakeClient period none :=
  fun h => by simpa using h.2.2.2.1 rfl rfl rfl rfl

/-! ## Persistent congestion -/

/-- RFC 9002 7.6.2: the first and last lost packets, sent at 1000 ms and
2000 ms, both ack-eliciting. -/
def firstLost : SentRecord := ⟨10, 1000, true, true, 1200⟩
def lastLost : SentRecord := ⟨20, 2000, true, true, 1200⟩

/-- RFC 9002 7.6.2: with a persistent congestion duration of 300 ms, a first
RTT sample at 50 ms, and only packets sent before 1000 ms or after 2000 ms
acknowledged, the sender establishes persistent congestion. -/
theorem persistent_satisfiable : PersistentCongestion 300 (some 50) [900, 2100] firstLost lastLost := by
  refine ⟨rfl, rfl, ?_, by simp [firstLost, lastLost]; norm_num, 50, rfl, by simp [firstLost]; norm_num⟩
  intro t m ⟨lo, hi⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl
  · simp [firstLost] at lo; norm_num at lo
  · simp [lastLost] at hi; norm_num at hi

/-- The acknowledgment of 7.6.2 declared both packets lost. -/
def lostPackets : List SentRecord := [firstLost, lastLost]

/-- RFC 9002 7.6.2: "When persistent congestion is declared, the sender's
congestion window MUST be reduced to the minimum congestion window": the
declaration above takes a 30000-byte window to the 2400-byte minimum, and the
step leaves no other window. -/
theorem persistent_step :
    ControllerStep 1200 2400 2100 ⟨30000, some 15000, none⟩
        (.persistentCongestion 300 (some 50) [900, 2100] lostPackets) ⟨2400, some 15000, none⟩ ∧
      ∀ d, ControllerStep 1200 2400 2100 ⟨30000, some 15000, none⟩
          (.persistentCongestion 300 (some 50) [900, 2100] lostPackets) d →
        d.congestionWindow = 2400 := by
  refine ⟨.persistent ⟨firstLost, by simp [lostPackets], lastLost, by simp [lostPackets],
    persistent_satisfiable⟩, fun d h => ?_⟩
  cases h
  rfl

/-- RFC 9002 7.6.2: persistent congestion is declared only when it is
established: when the acknowledgment declared only the later packet lost,
no pair of lost packets spans the duration, and the controller has no
persistent congestion step. -/
theorem persistent_needs_establishing (d : Controller) :
    ¬ ControllerStep 1200 2400 2100 ⟨30000, some 15000, none⟩
        (.persistentCongestion 300 (some 50) [900, 2100] [lastLost]) d := by
  intro h
  cases h with
  | persistent established =>
    obtain ⟨f, hf, l, hl, pc⟩ := established
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf hl
    subst hf hl
    have := pc.2.2.2.1
    simp [lastLost] at this
    norm_num at this

/-- An RTT estimator whose 7.6.1 persistent congestion duration, with
kGranularity 1 ms, max_ack_delay 10 ms and the RECOMMENDED
kPersistentCongestionThreshold of 3, is the 300 ms above:
(50 + max(4*10, 1) + 10) * 3. -/
def estimator : RttEstimator := ⟨10, 50, 10⟩

theorem estimator_duration : persistentCongestionDuration 1 10 estimator 3 = 300 := by
  simp [persistentCongestionDuration, estimator]
  norm_num

/-- RFC 9002 7.6.2: the controller that took the step above meets the
response rule. -/
theorem persistent_response_satisfiable :
    PersistentCongestionResponseOk 2400 1 10 estimator 3 (some 50) [900, 2100] lostPackets
      ⟨2400, some 15000, none⟩ :=
  fun _ => rfl

/-- RFC 9002 7.6.2: "the sender's congestion window MUST be reduced to the
minimum congestion window": a sender that keeps its 30000-byte window after
the declaration breaks the rule. -/
theorem persistent_unreduced_fails :
    ¬ PersistentCongestionResponseOk 2400 1 10 estimator 3 (some 50) [900, 2100] lostPackets
      ⟨30000, some 15000, none⟩ := by
  intro h
  have := h (by
    rw [estimator_duration]
    exact ⟨firstLost, by simp [lostPackets], lastLost, by simp [lostPackets],
      persistent_satisfiable⟩)
  simp at this

/-! ## The choice of controller -/

/-- RFC 9002 7: a sender whose controller is the one of this document meets
the rule. -/
theorem newreno_choice : ControllerChoiceOk 1200 2400 (ControllerStep 1200 2400) id False :=
  .inl fun _ _ _ _ h => h

/-- A controller that ignores every event: its window never moves. -/
def ignoring (_ : Rat) (c : Controller) (_ : CongestionEvent) (d : Controller) : Prop := d = c

/-- RFC 9000 13.3: "Upon detecting losses, a sender MUST take appropriate
congestion control action": a controller that ignores a loss is not the
controller of RFC 9002 (7.3.1: "The sender MUST exit slow start and enter a
recovery period when a packet is lost"), so without another conforming
controller the sender breaks the rule. -/
theorem ignoring_choice_fails :
    ¬ ControllerChoiceOk 1200 2400 ignoring id False := by
  rintro (h | h)
  · have step := h 5 (Controller.initial 12000) (.lost 4) (Controller.initial 12000) rfl
    cases step with
    | lossInRecovery inRecovery =>
      obtain ⟨s, hs, _⟩ := inRecovery
      simp [Controller.initial] at hs
  · exact h
/-! ## Bursts -/

/-- RFC 9002 7.7: an unpaced burst of ten 1200-byte packets fits the initial
window of 12000 bytes. -/
theorem burst_satisfiable : BurstOk false 12000 12000 := .inr (le_refl _)

/-- RFC 9002 7.7: "Senders MUST either use pacing or limit such bursts": an
unpaced burst above the initial window breaks the rule. -/
theorem burst_fails : ¬ BurstOk false 12000 13200 := by
  rintro (h | h)
  · cases h
  · omega

/-! ## The spin bit -/

/-- 17.4: a client that has seen server packet 7 with the spin bit 1. -/
def spinEvents : List SpinEvent := [.recv 7 true]

def policy : SpinPolicy := ⟨15, 1, true, false, True⟩

/-- RFC 9000 17.4: a client with the spin bit enabled (selector 3, in the
enabled 15 of 16) sends the inverse of the value it last received: 0. -/
theorem spin_satisfiable : SpinBitOk .client true policy 3 spinEvents false :=
  ⟨⟨⟨by decide, by decide, trivial⟩, by decide, fun _ => ⟨rfl, rfl, by decide⟩⟩, fun _ => by decide⟩

/-- RFC 9000 17.4: "If the spin bit is enabled for the connection, the
endpoint ... sets the spin bit in the packet header to the currently stored
value when a 1-RTT packet is sent on that path": sending the other value
breaks the rule. -/
theorem spin_wrong_fails : ¬ SpinBitOk .client true policy 3 spinEvents true := by
  rintro ⟨-, h⟩
  have := h rfl
  revert this
  decide

#print axioms pto_satisfiable
#print axioms pto_unset_fails
#print axioms persistent_satisfiable
#print axioms persistent_step
#print axioms persistent_needs_establishing
#print axioms estimator_duration
#print axioms persistent_response_satisfiable
#print axioms persistent_unreduced_fails
#print axioms burst_satisfiable
#print axioms burst_fails
#print axioms spin_satisfiable
#print axioms spin_wrong_fails
#print axioms newreno_choice
#print axioms ignoring_choice_fails

end QuicSpec.RecoverySatisfiable
