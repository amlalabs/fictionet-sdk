import TcpEngineSpec.Opened

/-!
RFC 9293 section 3.8.6.3: the delayed ACK full-sized segment count stays
at most two through every event and public step.
-/

namespace TcpSpec

theorem flush_segments (t : Tcb) (state : State) :
    (flush t state).unackedSegments ≤ 2 := by
  simp [flush]

theorem returnToListen_segments (t : Tcb) :
    (returnToListen t).unackedSegments ≤ 2 := by
  simp [returnToListen]

theorem enterTimeWait_segments (t : Tcb) (h : t.unackedSegments ≤ 2) :
    (enterTimeWait t).unackedSegments ≤ 2 := h

theorem startSyn_segments (t : Tcb) (iss : Int) (passive : Bool)
    (h : t.unackedSegments ≤ 2) : (startSyn t iss passive).1.unackedSegments ≤ 2 := h

theorem negotiate_segments (t : Tcb) (c : Choice) (p : Segment)
    (h : t.unackedSegments ≤ 2) : (negotiate t c p).unackedSegments ≤ 2 := h

theorem finishHandshake_segments (t : Tcb) (c : Choice) (h : t.unackedSegments ≤ 2) :
    (finishHandshake t c).unackedSegments ≤ 2 := by
  unfold finishHandshake
  split <;> exact h

theorem updateRecent_segments (t : Tcb) (p : Segment) (h : t.unackedSegments ≤ 2) :
    (updateRecent t p).unackedSegments ≤ 2 := by
  unfold updateRecent
  repeat' (first | exact h | split)

theorem receiveText_segments (t : Tcb) (p : Segment) (h : t.unackedSegments ≤ 2) :
    (receiveText t p).1.unackedSegments ≤ 2 := by
  have bound : t.unackedSegments +
      (if t.localMss ≤ p.data.length ∧ t.unackedSegments < 2 then 1 else 0) ≤ 2 := by
    split <;> omega
  unfold receiveText
  split
  · exact h
  split
  · exact h
  · exact bound

theorem settleFin_segments (t : Tcb) (h : t.unackedSegments ≤ 2) :
    (settleFin t).unackedSegments ≤ 2 := by
  unfold settleFin
  split <;> exact h

theorem takeFin_segments (t : Tcb) (h : t.unackedSegments ≤ 2) :
    (takeFin t).unackedSegments ≤ 2 := settleFin_segments _ h

theorem receiveFin_segments (t : Tcb) (p : Segment) (h : t.unackedSegments ≤ 2) :
    (receiveFin t p).1.unackedSegments ≤ 2 := by
  unfold receiveFin
  dsimp only
  repeat' (first | exact h | exact takeFin_segments t h | split)

theorem receiveUrgent_segments (t : Tcb) (p : Segment) (h : t.unackedSegments ≤ 2) :
    (receiveUrgent t p).1.unackedSegments ≤ 2 := by
  obtain ⟨up, hu⟩ := receiveUrgent_shape t p
  rw [hu]
  exact h

theorem receiveData_segments (t : Tcb) (p : Segment) (h : t.unackedSegments ≤ 2) :
    (receiveData t p).1.unackedSegments ≤ 2 := by
  unfold receiveData
  dsimp only
  apply receiveFin_segments
  apply receiveText_segments
  repeat' (first | exact receiveUrgent_segments t p h | split)

theorem acknowledge_segments (t : Tcb) (c : Choice) (need : AckNeed)
    (h : t.unackedSegments ≤ 2) : (acknowledge t c need).1.unackedSegments ≤ 2 := by
  unfold acknowledge
  repeat' (first | exact h | split)

theorem challenge_segments (t : Tcb) (h : t.unackedSegments ≤ 2) :
    (challenge t).1.unackedSegments ≤ 2 := by
  unfold challenge
  dsimp only
  repeat' (first | exact h | split)

theorem holdAcks_segments (more : Bool) (r : Tcb × List Effect × Bool)
    (h : r.1.unackedSegments ≤ 2) : (holdAcks more r).1.unackedSegments ≤ 2 := by
  unfold holdAcks
  split <;> exact h

theorem updatePath_segments (t : Tcb) (mtu : Nat) (h : t.unackedSegments ≤ 2) :
    (updatePath t mtu).unackedSegments ≤ 2 := h

theorem reactEcn_segments (before after : Tcb) (p : Segment)
    (h : after.unackedSegments ≤ 2) : (reactEcn before after p).unackedSegments ≤ 2 := by
  unfold reactEcn
  repeat' (first | exact h | split)

theorem ackWindow_segments (t : Tcb) (p : Segment) (ack : Int) (u : Tcb)
    (h : u.unackedSegments ≤ 2) : (ackWindow t p ack u).unackedSegments ≤ 2 := by
  unfold ackWindow
  split <;> exact h

theorem ackFin_segments (t : Tcb) (ack : Int) (u : Tcb) (h : u.unackedSegments ≤ 2) :
    (ackFin t ack u).unackedSegments ≤ 2 := by
  unfold ackFin
  repeat' (first | exact h | exact flush_segments u .closed | split)

theorem retransmitHead_segments (t : Tcb) (h : t.unackedSegments ≤ 2) :
    (retransmitHead t).1.unackedSegments ≤ 2 := by
  rcases retransmitHead_cases t with same | ⟨s, rest, kept, tail, timing, last, _, same, _⟩
  · rw [same]; exact h
  · rw [same]; exact h

theorem takeTimestampSample_segments (t : Tcb) (p : Segment) (ack : Int)
    (h : t.unackedSegments ≤ 2) : (takeTimestampSample t p ack).unackedSegments ≤ 2 := by
  rw [(takeTimestampSample_shape t p ack).choose_spec.choose_spec]
  exact h

theorem ackAdvance_segments (t : Tcb) (c : Choice) (p : Segment) (ack : Int)
    (h : t.unackedSegments ≤ 2) : (ackAdvance t c p ack).unackedSegments ≤ 2 := by
  unfold ackAdvance
  dsimp only
  split
  · exact takeTimestampSample_segments t p ack h
  · exact h

theorem sendFin_segments (t : Tcb) (h : t.unackedSegments ≤ 2) :
    (sendFin t).1.unackedSegments ≤ 2 := by
  unfold sendFin
  split <;> exact h

theorem dispatch_segments (t : Tcb) (c : Choice) (count : Nat)
    (h : t.unackedSegments ≤ 2) : (dispatch t c count).1.unackedSegments ≤ 2 := by
  unfold dispatch
  dsimp only
  split <;> exact sendFin_segments _ h

theorem receiveAck_segments (t : Tcb) (c : Choice) (p : Segment) (ack : Int)
    (h : t.unackedSegments ≤ 2) : (receiveAck t c p ack).1.unackedSegments ≤ 2 := by
  have hu := ackFin_segments t ack _
    (ackWindow_segments t p ack _ (reactEcn_segments t _ p (ackAdvance_segments t c p ack h)))
  unfold receiveAck
  dsimp only
  repeat' (first | exact hu | exact retransmitHead_segments _ hu |
    exact dispatch_segments _ _ _ hu |
    exact dispatch_segments _ _ _ (retransmitHead_segments _ hu) | split)

theorem retainedData_segments (t : Tcb) (ack : Int) (u : Tcb)
    (h : u.unackedSegments ≤ 2) : (retainedData t ack u).1.unackedSegments ≤ 2 := by
  unfold retainedData
  repeat' (first | exact h | exact receiveData_segments _ _ h | split)

theorem ackStart_segments (t : Tcb) (c : Choice) (ack : Int)
    (h : t.unackedSegments ≤ 2) : (ackStart t c ack).unackedSegments ≤ 2 := by
  unfold ackStart
  dsimp only
  repeat' (first | exact h | apply finishHandshake_segments | split)

theorem completeAck_segments (t : Tcb) (c : Choice) (p : Segment) (ack : Int)
    (h : t.unackedSegments ≤ 2) : (completeAck t c p ack).1.unackedSegments ≤ 2 := by
  unfold completeAck
  dsimp only
  apply acknowledge_segments
  apply receiveData_segments
  apply retainedData_segments
  apply receiveAck_segments
  split <;> exact ackStart_segments t c ack h

theorem receiveAccepted_segments (t : Tcb) (c : Choice) (p : Segment)
    (h : t.unackedSegments ≤ 2) : (receiveAccepted t c p).1.unackedSegments ≤ 2 := by
  unfold receiveAccepted
  repeat' (first | exact h | exact completeAck_segments t c p _ h | split)

theorem receiveReset_segments (t : Tcb) : (receiveReset t).1.unackedSegments ≤ 2 := by
  unfold receiveReset
  repeat' (first | exact returnToListen_segments t | split)

theorem receiveSynchronized_segments (t : Tcb) (c : Choice) (p : Segment) (ce : Bool)
    (h : t.unackedSegments ≤ 2) : (receiveSynchronized t c p ce).1.unackedSegments ≤ 2 := by
  unfold receiveSynchronized
  dsimp only [quiet]
  repeat' (first
    | exact h
    | exact receiveReset_segments t
    | exact challenge_segments t h
    | exact returnToListen_segments t
    | exact enterTimeWait_segments _ (updateRecent_segments t p h)
    | exact receiveAccepted_segments _ c _ (updateRecent_segments t p h)
    | split)

theorem receiveSegment_segments (t : Tcb) (c : Choice) (p : Segment) (iss : Int) (ce : Bool)
    (h : t.unackedSegments ≤ 2) : (receiveSegment t c p iss ce).1.unackedSegments ≤ 2 := by
  unfold receiveSegment
  split
  · split
    · exact startSyn_segments _ iss true (negotiate_segments _ c p (flush_segments t .listen))
    · exact h
  split
  · exact h
  · exact h
  · dsimp only
    repeat' (first | exact h | split)
  · dsimp only
    split
    · exact h
    split
    · split
      · exact flush_segments t .closed
      · exact h
    split
    · split
      · exact retransmitHead_segments _ (negotiate_segments t c p h)
      · split
        · apply receiveData_segments
          apply finishHandshake_segments
          exact takeTimestampSample_segments _ p _ (negotiate_segments t c p h)
        · exact h
    · exact h
  · exact receiveSynchronized_segments t c p ce h

theorem reject_segments (t : Tcb) : (reject t).1.unackedSegments ≤ 2 :=
  flush_segments t .closed

theorem abort_segments (t : Tcb) (h : t.unackedSegments ≤ 2) :
    (abort t).1.unackedSegments ≤ 2 := by
  unfold abort
  split <;> first | exact h | exact reject_segments t

theorem consume_segments (t : Tcb) (count : Nat) (h : t.unackedSegments ≤ 2) :
    (consume t count).1.unackedSegments ≤ 2 := by
  unfold consume
  dsimp only
  repeat' (first | exact h | split)

theorem deliver_segments (t : Tcb) (h : t.unackedSegments ≤ 2) :
    (deliver t).1.unackedSegments ≤ 2 := by
  unfold deliver
  repeat' (first | exact h | split)

theorem zeroWindowProbe_segments (t : Tcb) (h : t.unackedSegments ≤ 2) :
    (zeroWindowProbe t).1.unackedSegments ≤ 2 := by
  unfold zeroWindowProbe
  split <;> exact h

theorem sendKeepAlive_segments (t : Tcb) (c : Choice) (h : t.unackedSegments ≤ 2) :
    (sendKeepAlive t c).1.unackedSegments ≤ 2 := by
  unfold sendKeepAlive
  split
  · exact flush_segments t .closed
  · exact h

theorem poll_segments (t : Tcb) (c : Choice) (h : t.unackedSegments ≤ 2) :
    (poll t c).1.unackedSegments ≤ 2 := by
  unfold poll
  by_cases h0 : t.state = .pending ∧ due t.now t.pendingUntil = true
  · simp only [h0, and_self, ↓reduceIte]
    exact flush_segments t .closed
  simp only [h0, ↓reduceIte]
  by_cases h1 : due t.now t.applicationDeadline = true
  · simp only [h1, ↓reduceIte]
    exact flush_segments t .closed
  simp only [h1, Bool.false_eq_true, ↓reduceIte]
  by_cases h2 : failureReady t = true ∧ due t.now t.userDeadline = true
  · simp only [h2, and_self, ↓reduceIte]
    exact flush_segments t .closed
  simp only [h2, ↓reduceIte]
  by_cases h3 : t.state = .timeWait ∧ due t.now t.timeWaitUntil = true
  · simp only [h3, and_self, ↓reduceIte]
    exact flush_segments t .closed
  simp only [h3, ↓reduceIte]
  by_cases h4 : due t.now t.retransmitAt = true ∧ t.sndUna < t.sndNext
  · simp only [h4, and_self, ↓reduceIte]
    exact retransmitHead_segments _ h
  simp only [h4, ↓reduceIte]
  repeat' (first
    | exact h
    | exact zeroWindowProbe_segments t h
    | exact sendKeepAlive_segments t c h
    | exact dispatch_segments _ c _ h
    | split)

theorem receiveIcmp_segments (t : Tcb) (e : IcmpError) (h : t.unackedSegments ≤ 2) :
    (receiveIcmp t e).1.unackedSegments ≤ 2 := by
  unfold receiveIcmp
  dsimp only
  repeat' (first | exact h | exact flush_segments t .closed | split)

theorem finishEffects_segments (before t : Tcb) (effects : List Effect)
    (h : t.unackedSegments ≤ 2) : (finishEffects before t effects).1.unackedSegments ≤ 2 := by
  unfold finishEffects
  dsimp only
  apply foldl_keeps (fun acc : Tcb × List Effect => acc.1.unackedSegments ≤ 2)
  · intro acc effect kept
    cases effect <;> exact kept
  · exact h

theorem finalize_segments (before : Tcb) (c : Choice) (refresh : Bool) (after : Tcb)
    (effects : List Effect) (h : after.unackedSegments ≤ 2) :
    (finalize before c refresh after effects).1.unackedSegments ≤ 2 := by
  have count_le (acked : Bool) (count : Nat) : (if acked then 0 else count) ≤ count := by
    cases acked <;> simp
  unfold finalize
  dsimp only
  exact le_trans (count_le _ _) (finishEffects_segments before _ _ h)

theorem stepCore_segments (t : Tcb) (c : Choice) (e : Event) (h : t.unackedSegments ≤ 2) :
    (stepCore t c e).1.unackedSegments ≤ 2 := by
  cases e <;> dsimp only [stepCore, quiet]
  all_goals repeat' (first
    | exact h
    | exact flush_segments t .closed
    | with_reducible apply receiveSegment_segments
    | with_reducible apply sendFin_segments
    | with_reducible apply abort_segments
    | with_reducible apply consume_segments
    | with_reducible apply deliver_segments
    | with_reducible apply dispatch_segments
    | with_reducible apply poll_segments
    | with_reducible apply holdAcks_segments
    | with_reducible apply receiveIcmp_segments
    | with_reducible apply updatePath_segments
    | split)

theorem advance_segments (t : Tcb) (time : Tick) (h : t.unackedSegments ≤ 2) :
    (advance t time).unackedSegments ≤ 2 := h

/-- RFC 9293 section 3.8.6.3: the count of full-sized segments received
since the last ACK stays at most 2 (decision 4's `Counts`). -/
theorem step_segments (t : Tcb) (c : Choice) (time : Tick) (e : Event)
    (h : t.unackedSegments ≤ 2) : (step t c time e).1.unackedSegments ≤ 2 := by
  unfold step
  dsimp only
  apply finalize_segments
  split
  · exact advance_segments t time h
  · exact stepCore_segments _ c e (advance_segments t time h)

theorem initial_segments (config : Tcb) (recovery : Bool) :
    (initial config recovery).unackedSegments ≤ 2 := by
  simp [initial]

#print axioms stepCore_segments
#print axioms step_segments
#print axioms initial_segments

end TcpSpec
