import QuicConnRetry

/-!
RFC 9002 sections 6.3 and 6.2.2.1 and Appendix A.8: `retry_pto_anchor`
restarts the PTO from the reset timer for a client with no packets in flight.
Sending again before that expiry moves the PTO to the last ack-eliciting
send, as shown by `retry_pto_after_send` and `retry_pto_moves`.
-/

namespace QuicConnSpec

open QuicSpec
open TrackedWitness RetryRun

namespace RetryTimerWitness

def waiting : Machine := clocked f7 1500
def sending : Machine := recordSend waiting .initial 2 1200 (retryHdr 2) againFrames
def sent : Machine := flushed sending 1200 addr
def row : Sent := ⟨1200, 1500, 0, 0, againFrames, false, false, addr⟩

macro "rtsimp" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic|
  (try simp only [waiting, sending, sent, row] $[$loc]?
   rrsimp $[$loc]?))

theorem reset_rows (sp : Space) (n : Nat) : f7.sent sp n = none := by
  cases sp <;> rrsimp

theorem reset_ineligible (sp : Space) : ¬ PtoEligible f7 sp := by
  rintro ⟨_, ⟨n, r, at_, _⟩, _⟩
  rw [reset_rows] at at_
  cases at_

theorem reset_period :
    2002 = 1001 + PtoPeriod f7.rtt .initial false 0 f7.ptoCount := by
  rrsimp
  decide

theorem reset_pto : PtoAt f7 .initial 2002 := by
  refine ⟨by rrsimp, ?_, ?_, .inr ⟨?_, reset_ineligible, by rrsimp, ?_⟩⟩
  · unfold AmplificationBlocked
    rrsimp
  · rintro ⟨sp, n, r, _, _, at_, _⟩
    rw [reset_rows] at at_
    cases at_
  · unfold PeerValidated
    rrsimp
  · rw [show f7.timerSet = 1001 by rrsimp]
    exact reset_period

theorem reset_unique (sp : Space) (d : Nat) (at_ : PtoAt f7 sp d) :
    sp = .initial ∧ d = 2002 := by
  have h := at_
  obtain ⟨_, _, _, own | anti⟩ := h
  · exact False.elim (reset_ineligible sp own.1)
  · have space : sp = .initial := by
      have h := anti.2.2.1
      rrsimp at h
      exact h
    subst sp
    exact ⟨rfl, pto_at_unique at_ reset_pto⟩

theorem clock_reset : Step f7 (.clock 1500) [] waiting :=
  .clock (by rrsimp) (by rrsimp) (by rrsimp)

set_option maxHeartbeats 1000000 in
theorem send_waiting : Step waiting (.send .initial 2 1200 (retryHdr 2) againFrames)
    (sendOut waiting .initial 2 1200 (retryHdr 2) againFrames) sending := by
  refine Step.send (after := 3)
    { sending := ?_, keys := ?_, reserve := .next (by rtsimp) (by decide) (fun h => by rtsimp at h),
      skip := ?_, applicationReady := ?_, fresh := ?_, usable := ?_, nonempty := ?_, version := ?_,
      negotiated := ?_, framesValid := ?_, encoded := ?_, oldLevel := ?_, headerOk := ?_,
      path := ?_, preferredId := ?_, closingRate := ?_, noAckLoop := ?_, ackOnly := ?_,
      ackPiggyback := ?_, oneAck := ?_, closeContents := ?_, closeLevel := ?_, pathUsable := ?_,
      oneChallenge := ?_, challengeRate := ?_, challengeRoom := ?_,
      room := fun _ _ => atMost_empty _ (fun sp k => by cases sp <;> rtsimp), responseCount := ?_,
      doneFirst := ?_, firstCrypto := ?_, lastShort := ?_, onePerLevel := ?_, sameId := ?_,
      packetSize := ?_, permit := ?_, paced := ?_ }
    (.inl (by refine ⟨?_, ?_, ⟨addr, ?_, ?_⟩, ?_, ?_⟩ <;> rtsimp))
  all_goals rtsimp

theorem flush_sending : Step sending (.flush 1200) [.datagram 1200 addr] sent := by
  refine .flush ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals rtsimp

theorem reset_reachable : Reachable f7 := .step c6_reachable retry6

theorem waiting_reachable : Reachable waiting := .step reset_reachable clock_reset

theorem sending_reachable : Reachable sending := .step waiting_reachable send_waiting

theorem sent_reachable : Reachable sent := .step sending_reachable flush_sending

theorem sent_eligible : PtoEligible sent .initial :=
  ⟨by rtsimp, ⟨2, row, by rtsimp, rfl, rfl, by rtsimp⟩, fun h => by cases h⟩

theorem sent_only : ∀ sp, PtoEligible sent sp → sp = .initial :=
  only_initial fun sp n ne => by cases sp <;> first | exact False.elim (ne rfl) | rtsimp

theorem sent_period :
    2501 = 1500 + PtoPeriod sent.rtt .initial (decide (sent.phase = .confirmed))
      (peerMaxAckDelay sent) sent.ptoCount := by
  rtsimp
  exact congrArg (1500 + ·) period_values.1.symm

theorem sent_pto : PtoAt sent .initial 2501 := by
  rw [sent_period]
  exact pto_at_of (L := 1500) (by rtsimp) (by rtsimp)
    (fun sp n => by cases sp <;> rtsimp) sent_eligible (by rtsimp)

theorem sent_unique (sp : Space) (d : Nat) (at_ : PtoAt sent sp d) :
    sp = .initial ∧ d = 2501 := by
  have h := at_
  obtain ⟨_, _, _, own | anti⟩ := h
  · have space := sent_only sp own.1
    subst sp
    exact ⟨rfl, pto_at_unique at_ sent_pto⟩
  · exact False.elim (anti.2.1 .initial sent_eligible)

end RetryTimerWitness

open RetryTimerWitness

theorem retry_pto_anchor :
    Reachable f7 ∧ f7.timerSet = 1001 ∧ (∀ n, f7.sent .initial n = none) ∧
      PtoAt f7 .initial 2002 ∧
      2002 = 1001 + PtoPeriod f7.rtt .initial false 0 f7.ptoCount ∧
      (∀ sp d, PtoAt f7 sp d → sp = .initial ∧ d = 2002) :=
  ⟨reset_reachable, by rrsimp, reset_rows .initial, reset_pto, reset_period, reset_unique⟩

theorem retry_pto_after_send :
    Reachable sent ∧ f7.now < 1500 ∧ 1500 < 2002 ∧
      Step f7 (.clock 1500) [] waiting ∧
      Step waiting (.send .initial 2 1200 (retryHdr 2) againFrames)
        (sendOut waiting .initial 2 1200 (retryHdr 2) againFrames) sending ∧
      Step sending (.flush 1200) [.datagram 1200 addr] sent ∧
      sent.lastEliciting .initial = some 1500 ∧
      PtoEligible sent .initial ∧ PtoAt sent .initial 2501 ∧
      2501 = 1500 + PtoPeriod sent.rtt .initial (decide (sent.phase = .confirmed))
        (peerMaxAckDelay sent) sent.ptoCount ∧
      (∀ sp d, PtoAt sent sp d → sp = .initial ∧ d = 2501) :=
  ⟨sent_reachable, by rrsimp, by decide, clock_reset, send_waiting, flush_sending,
    by rtsimp, sent_eligible, sent_pto, sent_period, sent_unique⟩

theorem retry_pto_moves :
    2002 ≠ 1500 + PtoPeriod sent.rtt .initial (decide (sent.phase = .confirmed))
      (peerMaxAckDelay sent) sent.ptoCount := by
  rw [← sent_period]
  decide

end QuicConnSpec

#print axioms QuicConnSpec.RetryTimerWitness.reset_rows
#print axioms QuicConnSpec.RetryTimerWitness.reset_ineligible
#print axioms QuicConnSpec.RetryTimerWitness.reset_period
#print axioms QuicConnSpec.RetryTimerWitness.reset_pto
#print axioms QuicConnSpec.RetryTimerWitness.reset_unique
#print axioms QuicConnSpec.RetryTimerWitness.clock_reset
#print axioms QuicConnSpec.RetryTimerWitness.send_waiting
#print axioms QuicConnSpec.RetryTimerWitness.flush_sending
#print axioms QuicConnSpec.RetryTimerWitness.reset_reachable
#print axioms QuicConnSpec.RetryTimerWitness.waiting_reachable
#print axioms QuicConnSpec.RetryTimerWitness.sending_reachable
#print axioms QuicConnSpec.RetryTimerWitness.sent_reachable
#print axioms QuicConnSpec.RetryTimerWitness.sent_eligible
#print axioms QuicConnSpec.RetryTimerWitness.sent_only
#print axioms QuicConnSpec.RetryTimerWitness.sent_period
#print axioms QuicConnSpec.RetryTimerWitness.sent_pto
#print axioms QuicConnSpec.RetryTimerWitness.sent_unique
#print axioms QuicConnSpec.retry_pto_anchor
#print axioms QuicConnSpec.retry_pto_after_send
#print axioms QuicConnSpec.retry_pto_moves
