import TcpEngineSpec.Invariant

/-!
Two spec invariants a receive core reads (the Fable audit of 2026-11-18,
decision D9), each kept by every event.

`Tcb.Opened`: once the peer's FIN is taken the connection is in CLOSE-WAIT,
CLOSING, LAST-ACK or TIME-WAIT until a flush clears it (RFC 9293 section
3.10.7.4, eighth step: `takeFin` is the only place `peerFin` is set, and it
leaves every readable state). So a readable state has not taken the FIN.

`Tcb.Unacked`: the octets received since the last ACK are at most RCV.NXT,
and none are counted outside the synchronized states. RCV.NXT moves with
every octet `receiveText` counts; every ACK sent and every flush resets the
count (RFC 9293 section 3.8.6.3). With the machine's margin it bounds
`unackedBytes` inside a word.
-/

namespace TcpSpec

set_option pp.structureInstances false

/-- RFC 9293 section 3.10.7.4, eighth step: the states a connection is in
once it has taken the peer's FIN. -/
def finTaken : State → Bool
  | .closeWait | .closing | .lastAck | .timeWait => true
  | _ => false

/-- The peer's FIN, once taken, leaves the connection in a state that reads
no more text, until a flush clears it. -/
def Tcb.Opened (t : Tcb) : Prop := t.peerFin = true → finTaken t.state = true

/-- A readable state has not taken the peer's FIN. -/
theorem Tcb.Opened.readable {t : Tcb} (h : t.Opened) : readable t.state = true → t.peerFin = false := by
  intro rd
  cases fin : t.peerFin
  · rfl
  · have taken := h fin
    generalize t.state = s at rd taken
    cases s <;> simp [TcpSpec.readable, finTaken] at rd taken

/-- The octets received since the last ACK are at most RCV.NXT, and none
are counted while the connection holds no sequence space. -/
def Tcb.Unacked (t : Tcb) : Prop :=
  (t.unackedBytes : Int) ≤ t.rcvNext ∧ (holdsSequence t.state = false → t.unackedBytes = 0)

/-! Preservation of the peer FIN state. -/

theorem Tcb.Opened.congr {t u : Tcb} (h : t.Opened)
    (state : u.state = t.state) (fin : u.peerFin = t.peerFin) : u.Opened := by
  unfold Tcb.Opened at *
  rw [state, fin]
  exact h

theorem Tcb.Opened.noFin {t : Tcb} (h : t.Opened) (state : finTaken t.state = false) :
    t.peerFin = false := by
  cases fin : t.peerFin
  · rfl
  · have := h fin
    simp [state] at this

theorem flush_opened (t : Tcb) (state : State) : (flush t state).Opened := by
  simp [Tcb.Opened, flush]

theorem returnToListen_opened (t : Tcb) (fin : t.peerFin = false) :
    (returnToListen t).Opened := by
  simp [Tcb.Opened, returnToListen, fin]

theorem enterTimeWait_opened (t : Tcb) : (enterTimeWait t).Opened := by
  simp [Tcb.Opened, enterTimeWait, finTaken]

theorem startSyn_opened (t : Tcb) (iss : Int) (passive : Bool) (fin : t.peerFin = false) :
    (startSyn t iss passive).1.Opened := by
  simp [Tcb.Opened, startSyn, fin]

theorem negotiate_opened (t : Tcb) (c : Choice) (p : Segment) (h : t.Opened) :
    (negotiate t c p).Opened := h

theorem finishHandshake_opened (t : Tcb) (c : Choice) (h : t.Opened) :
    (finishHandshake t c).Opened := by
  unfold finishHandshake
  split <;> exact h

theorem updateRecent_opened (t : Tcb) (p : Segment) (h : t.Opened) :
    (updateRecent t p).Opened := by
  unfold updateRecent
  repeat' (first | exact h | split)

theorem receiveText_opened (t : Tcb) (p : Segment) (h : t.Opened) :
    (receiveText t p).1.Opened := by
  unfold receiveText
  repeat' (first | exact h | split)

theorem settleFin_opened (t : Tcb) (h : t.Opened) : (settleFin t).Opened := by
  unfold settleFin
  split
  · exact enterTimeWait_opened t
  · exact h

/-- Taking the peer FIN leaves every readable state. -/
theorem takeFin_opened (t : Tcb) (rd : readable t.state = true) : (takeFin t).Opened := by
  apply settleFin_opened
  unfold Tcb.Opened
  dsimp only
  generalize t.state = s at rd ⊢
  cases s <;> simp_all [readable, finTaken]

theorem receiveFin_opened (t : Tcb) (p : Segment) (h : t.Opened) :
    (receiveFin t p).1.Opened := by
  unfold receiveFin
  dsimp only
  repeat' (first
    | exact h
    | exact enterTimeWait_opened t
    | (apply Tcb.Opened.congr (takeFin_opened t ?_) rfl rfl
       simp_all only [Bool.and_eq_true])
    | split)

theorem receiveData_opened (t : Tcb) (p : Segment) (h : t.Opened) :
    (receiveData t p).1.Opened := by
  obtain ⟨up, hu⟩ := receiveUrgent_shape t p
  unfold receiveData
  dsimp only
  apply receiveFin_opened
  apply receiveText_opened
  rw [hu]
  repeat' (first | exact h | split)

theorem acknowledge_opened (t : Tcb) (c : Choice) (need : AckNeed) (h : t.Opened) :
    (acknowledge t c need).1.Opened := by
  unfold acknowledge
  repeat' (first | exact h | split)

theorem challenge_opened (t : Tcb) (h : t.Opened) : (challenge t).1.Opened := by
  unfold challenge
  dsimp only
  repeat' (first | exact h | split)

theorem holdAcks_opened (more : Bool) (r : Tcb × List Effect × Bool) (h : r.1.Opened) :
    (holdAcks more r).1.Opened := by
  unfold holdAcks
  dsimp only
  split <;> exact h

theorem updatePath_opened (t : Tcb) (mtu : Nat) (h : t.Opened) :
    (updatePath t mtu).Opened := h

theorem reactEcn_opened (before after : Tcb) (p : Segment) (h : after.Opened) :
    (reactEcn before after p).Opened := by
  unfold reactEcn
  dsimp only
  repeat' (first | exact h | split)

theorem ackWindow_opened (t : Tcb) (p : Segment) (ack : Int) (u : Tcb) (h : u.Opened) :
    (ackWindow t p ack u).Opened := by
  unfold ackWindow
  split <;> exact h

theorem ackFin_opened (t : Tcb) (ack : Int) (u : Tcb) (h : u.Opened)
    (state : u.state = t.state) : (ackFin t ack u).Opened := by
  unfold ackFin
  split
  · split
    · rename_i st
      have fin := h.noFin (by simp [state, st, finTaken])
      simp [Tcb.Opened, fin]
    · exact enterTimeWait_opened u
    · exact flush_opened u .closed
    · exact h
  · exact h

theorem retransmitHead_opened (t : Tcb) (h : t.Opened) : (retransmitHead t).1.Opened := by
  rcases retransmitHead_cases t with same | ⟨s, rest, kept, tail, timing, last, _, same, _⟩
  · rw [same]; exact h
  · rw [same]; exact h

theorem ackAdvance_opened (t : Tcb) (c : Choice) (p : Segment) (ack : Int) (h : t.Opened) :
    (ackAdvance t c p ack).Opened := by
  unfold ackAdvance
  dsimp only
  split
  · rw [(takeTimestampSample_shape t p ack).choose_spec.choose_spec]
    exact h
  · exact h

theorem opened_ackAdvance_state (t : Tcb) (c : Choice) (p : Segment) (ack : Int) :
    (ackAdvance t c p ack).state = t.state := by
  unfold ackAdvance
  dsimp only
  split
  · rw [(takeTimestampSample_shape t p ack).choose_spec.choose_spec]
  · rfl

theorem sendFin_opened (t : Tcb) (h : t.Opened) : (sendFin t).1.Opened := by
  unfold sendFin
  split
  · rename_i ready
    unfold Tcb.Opened at *
    dsimp only
    intro fin
    have taken := h fin
    have states : t.state = .closeWait ∨ t.state = .closing ∨ t.state = .lastAck := by
      simp only [finReady, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
        decide_eq_true_eq] at ready
      generalize t.state = s at ready taken ⊢
      cases s <;> simp_all [finTaken]
    rcases states with st | st | st <;> simp [st, finTaken]
  · exact h

theorem dispatch_opened (t : Tcb) (c : Choice) (count : Nat) (h : t.Opened) :
    (dispatch t c count).1.Opened := by
  unfold dispatch
  dsimp only
  split <;> exact sendFin_opened _ h

theorem receiveAck_opened (t : Tcb) (c : Choice) (p : Segment) (ack : Int) (h : t.Opened) :
    (receiveAck t c p ack).1.Opened := by
  have state : (ackWindow t p ack (reactEcn t (ackAdvance t c p ack) p)).state = t.state := by
    unfold ackWindow reactEcn
    repeat' (first | exact opened_ackAdvance_state t c p ack | split)
  have hu := ackFin_opened t ack _
    (ackWindow_opened t p ack _ (reactEcn_opened t _ p (ackAdvance_opened t c p ack h))) state
  unfold receiveAck
  dsimp only
  repeat' (first | exact hu | exact retransmitHead_opened _ hu | exact dispatch_opened _ _ _ hu |
    exact dispatch_opened _ _ _ (retransmitHead_opened _ hu) | split)

theorem retainedData_opened (t : Tcb) (ack : Int) (u : Tcb) (h : u.Opened) :
    (retainedData t ack u).1.Opened := by
  unfold retainedData
  repeat' (first | exact h | exact receiveData_opened _ _ h | split)

theorem ackStart_opened (t : Tcb) (c : Choice) (ack : Int) (h : t.Opened) :
    (ackStart t c ack).Opened := by
  have initial : (if t.state = .synReceived then
      ({ t with state := if t.closeQueued then .finWaitOne else .established } : Tcb)
      else t).Opened := by
    split
    · rename_i st
      have fin := h.noFin (by simp [st, finTaken])
      simp [Tcb.Opened, fin]
    · exact h
  unfold ackStart
  dsimp only
  split
  · exact finishHandshake_opened _ c initial
  · exact initial

theorem completeAck_opened (t : Tcb) (c : Choice) (p : Segment) (ack : Int) (h : t.Opened) :
    (completeAck t c p ack).1.Opened := by
  unfold completeAck
  dsimp only
  apply acknowledge_opened
  apply receiveData_opened
  apply retainedData_opened
  apply receiveAck_opened
  split <;> exact ackStart_opened t c ack h

theorem receiveAccepted_opened (t : Tcb) (c : Choice) (p : Segment) (h : t.Opened) :
    (receiveAccepted t c p).1.Opened := by
  unfold receiveAccepted
  repeat' (first | exact h | exact completeAck_opened t c p _ h | split)

theorem receiveReset_opened (t : Tcb) (h : t.Opened) : (receiveReset t).1.Opened := by
  unfold receiveReset
  split
  · rename_i st
    exact returnToListen_opened t (h.noFin (by simp [st.1, finTaken]))
  · repeat' (first | exact flush_opened t .closed | split)

theorem receiveSynchronized_opened (t : Tcb) (c : Choice) (p : Segment) (ce : Bool)
    (h : t.Opened) : (receiveSynchronized t c p ce).1.Opened := by
  unfold receiveSynchronized
  split
  · exact h
  split
  · exact h
  split
  · split
    · exact receiveReset_opened t h
    · split
      · exact challenge_opened t h
      · exact h
  split
  · exact challenge_opened t h
  rename_i notChallenged
  split
  · exact enterTimeWait_opened _
  split
  · exact h
  split
  · rename_i inWin
    have st : t.state = .synReceived := by
      by_contra other
      exact notChallenged ⟨inWin.1, fun h => other h.1⟩
    exact returnToListen_opened t (h.noFin (by simp [st, finTaken]))
  · dsimp only
    split <;> exact receiveAccepted_opened _ c _ (updateRecent_opened t p h)

theorem receiveSegment_opened (t : Tcb) (c : Choice) (p : Segment) (iss : Int) (ce : Bool)
    (h : t.Opened) : (receiveSegment t c p iss ce).1.Opened := by
  unfold receiveSegment
  split
  · split
    · exact startSyn_opened _ iss true rfl
    · exact h
  split
  · exact h
  · exact h
  · rename_i state
    dsimp only
    repeat' (first
      | exact h
      | exact startSyn_opened _ iss true (h.noFin (by simp [state, finTaken]))
      | split)
  · rename_i state
    dsimp only
    have fin := h.noFin (by simp [state, finTaken])
    split
    · exact h
    split
    · split
      · exact flush_opened t .closed
      · exact h
    split
    · split
      · apply retransmitHead_opened
        simp [Tcb.Opened, negotiate, fin]
      · split
        · apply receiveData_opened
          apply finishHandshake_opened
          rw [(takeTimestampSample_shape _ p _).choose_spec.choose_spec]
          simp [Tcb.Opened, negotiate, fin]
        · exact h
    · exact h
  · exact receiveSynchronized_opened t c p ce h

theorem reject_opened (t : Tcb) : (reject t).1.Opened := flush_opened t .closed

theorem abort_opened (t : Tcb) (h : t.Opened) : (abort t).1.Opened := by
  unfold abort
  split <;> first | exact h | exact reject_opened t

theorem consume_opened (t : Tcb) (count : Nat) (h : t.Opened) : (consume t count).1.Opened := by
  unfold consume
  dsimp only
  repeat' (first | exact h | split)

theorem deliver_opened (t : Tcb) (h : t.Opened) : (deliver t).1.Opened := by
  unfold deliver
  repeat' (first | exact h | split)

theorem zeroWindowProbe_opened (t : Tcb) (h : t.Opened) : (zeroWindowProbe t).1.Opened := by
  unfold zeroWindowProbe
  split <;> exact h

theorem sendKeepAlive_opened (t : Tcb) (c : Choice) (h : t.Opened) :
    (sendKeepAlive t c).1.Opened := by
  unfold sendKeepAlive
  split
  · exact flush_opened t .closed
  · exact h

theorem poll_opened (t : Tcb) (c : Choice) (h : t.Opened) : (poll t c).1.Opened := by
  unfold poll
  by_cases h0 : t.state = .pending ∧ due t.now t.pendingUntil = true
  · simp only [h0, and_self, ↓reduceIte]
    exact flush_opened t .closed
  simp only [h0, ↓reduceIte]
  by_cases h1 : due t.now t.applicationDeadline = true
  · simp only [h1, ↓reduceIte]
    exact flush_opened t .closed
  simp only [h1, Bool.false_eq_true, ↓reduceIte]
  by_cases h2 : failureReady t = true ∧ due t.now t.userDeadline = true
  · simp only [h2, and_self, ↓reduceIte]
    exact flush_opened t .closed
  simp only [h2, ↓reduceIte]
  by_cases h3 : t.state = .timeWait ∧ due t.now t.timeWaitUntil = true
  · simp only [h3, and_self, ↓reduceIte]
    exact flush_opened t .closed
  simp only [h3, ↓reduceIte]
  by_cases h4 : due t.now t.retransmitAt = true ∧ t.sndUna < t.sndNext
  · simp only [h4, and_self, ↓reduceIte]
    apply Tcb.Opened.congr (t := (retransmitHead _).1) ?_ rfl rfl
    apply retransmitHead_opened
    exact h
  simp only [h4, ↓reduceIte]
  repeat' (first
    | exact h
    | exact zeroWindowProbe_opened t h
    | exact sendKeepAlive_opened t c h
    | (apply Tcb.Opened.congr (t := (dispatch _ c _).1) ?_ rfl rfl
       apply dispatch_opened
       exact h)
    | split)

theorem receiveIcmp_opened (t : Tcb) (e : IcmpError) (h : t.Opened) :
    (receiveIcmp t e).1.Opened := by
  unfold receiveIcmp
  dsimp only
  repeat' (first | exact h | exact flush_opened t .closed | split)

theorem finishEffects_opened (before t : Tcb) (effects : List Effect) (h : t.Opened) :
    (finishEffects before t effects).1.Opened := by
  unfold finishEffects
  dsimp only
  apply foldl_keeps (fun acc : Tcb × List Effect => acc.1.Opened)
  · intro acc effect kept
    cases effect <;> exact kept
  · exact h

theorem finalize_opened (before : Tcb) (c : Choice) (refresh : Bool) (after : Tcb)
    (effects : List Effect) (h : after.Opened) : (finalize before c refresh after effects).1.Opened := by
  unfold finalize
  dsimp only
  exact finishEffects_opened before _ _ h

/-- Every event preserves the states allowed after the peer FIN. -/
theorem stepCore_opened (t : Tcb) (c : Choice) (ev : Event) (h : t.Opened) :
    (stepCore t c ev).1.Opened := by
  cases ev with
  | activeOpen iss broadcastRemote =>
    dsimp only [stepCore]
    split
    · exact h
    split
    · rename_i st
      apply startSyn_opened
      apply h.noFin
      rcases st with st | st <;> simp [st, finTaken]
    · exact h
  | passiveOpen =>
    dsimp only [stepCore]
    split
    · rename_i st
      have fin := h.noFin (by simp [st, finTaken])
      simp [Tcb.Opened, fin]
    · exact h
  | request syn wait =>
    dsimp only [stepCore]
    split
    · rename_i st
      have fin := h.noFin (by simp [st.1, finTaken])
      simp [Tcb.Opened, fin]
    · exact h
  | accept iss =>
    dsimp only [stepCore]
    split
    · rename_i st
      split
      · apply receiveSegment_opened
        have fin := h.noFin (by simp [st, finTaken])
        simp [Tcb.Opened, fin]
      · exact flush_opened t .closed
    · exact h
  | close =>
    dsimp only [stepCore]
    split
    · exact h
    · exact reject_opened t
    · exact flush_opened t .closed
    · exact flush_opened t .closed
    · exact sendFin_opened _ h
    · rename_i st
      apply sendFin_opened
      have fin := h.noFin (by simp [st, finTaken])
      simp [Tcb.Opened, fin]
    · split
      · exact h
      · exact sendFin_opened _ h
    · exact h
    · exact h
    · exact h
  | segment a iss =>
    dsimp only [stepCore]
    split
    · apply holdAcks_opened
      apply Tcb.Opened.congr (receiveSegment_opened _ c a.segment iss a.ce
        (updatePath_opened _ _ ?_)) rfl rfl
      split <;> exact h
    · exact holdAcks_opened _ _ h
  | probePath mtu =>
    dsimp only [stepCore]
    repeat' (first
      | exact (dispatch_opened _ c _ (updatePath_opened t mtu h)).congr rfl rfl
      | exact h
      | split)
  | finishBatch => exact holdAcks_opened _ _ h
  | recover => exact (flush_opened t .closed).congr rfl rfl
  | reject =>
    dsimp only [stepCore]
    split
    · exact reject_opened t
    · exact h
  | reset => exact abort_opened t h
  | consumed count => exact consume_opened t count h
  | deliver => exact deliver_opened t h
  | dispatch count => exact dispatch_opened t c count h
  | poll => exact poll_opened t c h
  | icmp e => exact receiveIcmp_opened t e h
  | illegalOptions =>
    dsimp only [stepCore]
    split
    · exact abort_opened t h
    · exact h
  | _ =>
    dsimp only [stepCore]
    repeat' (first | exact h | split)

/-- A public step preserves the peer FIN invariant, including output and timers. -/
theorem step_opened (t : Tcb) (c : Choice) (time : Tick) (ev : Event) (h : t.Opened) :
    (step t c time ev).1.Opened := by
  have h0 : (advance t time).Opened := h
  unfold step
  dsimp only
  apply finalize_opened
  split
  · exact h0
  · exact stepCore_opened _ c ev h0

/-! Preservation of the delayed ACK byte count. -/

theorem Tcb.Unacked.congr {t u : Tcb} (h : t.Unacked) (state : u.state = t.state)
    (next : u.rcvNext = t.rcvNext) (count : u.unackedBytes = t.unackedBytes) : u.Unacked := by
  unfold Tcb.Unacked at *
  rw [state, next, count]
  exact h

theorem Tcb.Unacked.restate {t : Tcb} (h : t.Unacked) (s : State)
    (space : holdsSequence s = false → holdsSequence t.state = false) :
    ({ t with state := s } : Tcb).Unacked := ⟨h.1, fun hs => h.2 (space hs)⟩

theorem Tcb.Unacked.of_le {t u : Tcb} (h : t.Unacked) (state : u.state = t.state)
    (next : u.rcvNext = t.rcvNext) (count : u.unackedBytes ≤ t.unackedBytes) : u.Unacked := by
  refine ⟨?_, ?_⟩
  · rw [next]
    have := h.1
    omega
  · intro space
    rw [state] at space
    have := h.2 space
    omega

theorem flush_unacked (t : Tcb) (state : State) (h : t.Unacked) :
    (flush t state).Unacked := by
  refine ⟨?_, fun _ => rfl⟩
  have := h.1
  dsimp only [flush]
  omega

theorem returnToListen_unacked (t : Tcb) (h : t.Unacked) : (returnToListen t).Unacked := by
  refine ⟨?_, fun _ => rfl⟩
  have := h.1
  dsimp only [returnToListen]
  omega

theorem enterTimeWait_unacked (t : Tcb) (h : t.Unacked) : (enterTimeWait t).Unacked :=
  ⟨h.1, by simp [enterTimeWait, holdsSequence]⟩

theorem startSyn_unacked (t : Tcb) (iss : Int) (passive : Bool) (h : t.Unacked)
    (zero : t.unackedBytes = 0) : (startSyn t iss passive).1.Unacked := by
  unfold Tcb.Unacked startSyn
  dsimp only
  constructor
  · split
    · exact h.1
    · simp [zero]
  · split <;> simp [holdsSequence]

theorem negotiate_unacked (t : Tcb) (c : Choice) (p : Segment) (h : t.Unacked) :
    (negotiate t c p).Unacked := h

theorem finishHandshake_unacked (t : Tcb) (c : Choice) (h : t.Unacked) :
    (finishHandshake t c).Unacked := by
  unfold finishHandshake
  split <;> exact h

theorem updateRecent_unacked (t : Tcb) (p : Segment) (h : t.Unacked) :
    (updateRecent t p).Unacked := by
  unfold updateRecent
  repeat' (first | exact h | split)

/-- Every byte counted for the delayed ACK also advances the receive sequence. -/
theorem receiveText_unacked (t : Tcb) (p : Segment) (h : t.Unacked) :
    (receiveText t p).1.Unacked := by
  unfold receiveText
  split
  · exact h
  · rename_i reads
    have rd : readable t.state = true := by
      cases rd : readable t.state <;> simp_all
    split
    · exact h
    · have after := drain_after
        (min (retainText t p).length
          ((t.heldFin.getD (t.rcvNext + (retainText t p).length) - t.rcvNext).toNat))
        t.rcvNext (retainText t p)
      refine ⟨?_, ?_⟩
      · dsimp only
        have := h.1
        push_cast
        omega
      · dsimp only
        have space : holdsSequence t.state = true := by
          generalize t.state = s at rd ⊢
          cases s <;> simp_all [readable, holdsSequence]
        simp [space]

theorem settleFin_unacked (t : Tcb) (h : t.Unacked) : (settleFin t).Unacked := by
  unfold settleFin
  split
  · exact enterTimeWait_unacked t h
  · exact h

theorem takeFin_unacked (t : Tcb) (h : t.Unacked) : (takeFin t).Unacked := by
  apply settleFin_unacked
  refine ⟨?_, ?_⟩
  · dsimp only
    have := h.1
    omega
  · dsimp only
    generalize st : t.state = s
    cases s <;> simp_all [holdsSequence]
    all_goals exact h.2 (by simp [st, holdsSequence])

theorem receiveFin_unacked (t : Tcb) (p : Segment) (h : t.Unacked) :
    (receiveFin t p).1.Unacked := by
  unfold receiveFin
  dsimp only
  repeat' (first
    | exact h
    | exact takeFin_unacked t h
    | exact enterTimeWait_unacked t h
    | split)

theorem receiveData_unacked (t : Tcb) (p : Segment) (h : t.Unacked) :
    (receiveData t p).1.Unacked := by
  obtain ⟨up, hu⟩ := receiveUrgent_shape t p
  unfold receiveData
  dsimp only
  apply receiveFin_unacked
  apply receiveText_unacked
  rw [hu]
  repeat' (first | exact h | split)

theorem acknowledge_unacked (t : Tcb) (c : Choice) (need : AckNeed) (h : t.Unacked) :
    (acknowledge t c need).1.Unacked := by
  unfold acknowledge
  repeat' (first | exact h | split)

theorem challenge_unacked (t : Tcb) (h : t.Unacked) : (challenge t).1.Unacked := by
  unfold challenge
  dsimp only
  repeat' (first | exact h | split)

theorem holdAcks_unacked (more : Bool) (r : Tcb × List Effect × Bool) (h : r.1.Unacked) :
    (holdAcks more r).1.Unacked := by
  unfold holdAcks
  dsimp only
  split <;> exact h

theorem updatePath_unacked (t : Tcb) (mtu : Nat) (h : t.Unacked) :
    (updatePath t mtu).Unacked := h

theorem reactEcn_unacked (before after : Tcb) (p : Segment) (h : after.Unacked) :
    (reactEcn before after p).Unacked := by
  unfold reactEcn
  dsimp only
  repeat' (first | exact h | split)

theorem ackWindow_unacked (t : Tcb) (p : Segment) (ack : Int) (u : Tcb) (h : u.Unacked) :
    (ackWindow t p ack u).Unacked := by
  unfold ackWindow
  split <;> exact h

theorem ackFin_unacked (t : Tcb) (ack : Int) (u : Tcb) (h : u.Unacked) :
    (ackFin t ack u).Unacked := by
  unfold ackFin
  split
  · split
    · exact ⟨h.1, by simp [holdsSequence]⟩
    · exact enterTimeWait_unacked u h
    · exact flush_unacked u .closed h
    · exact h
  · exact h

theorem retransmitHead_unacked (t : Tcb) (h : t.Unacked) : (retransmitHead t).1.Unacked := by
  rcases retransmitHead_cases t with same | ⟨s, rest, kept, tail, timing, last, _, same, _⟩
  · rw [same]; exact h
  · rw [same]; exact h

theorem ackAdvance_unacked (t : Tcb) (c : Choice) (p : Segment) (ack : Int) (h : t.Unacked) :
    (ackAdvance t c p ack).Unacked := by
  unfold ackAdvance
  dsimp only
  split
  · rw [(takeTimestampSample_shape t p ack).choose_spec.choose_spec]
    exact h
  · exact h

theorem sendFin_unacked (t : Tcb) (h : t.Unacked) : (sendFin t).1.Unacked := by
  unfold sendFin
  split
  · refine ⟨h.1, ?_⟩
    dsimp only
    split
    · simp [holdsSequence]
    · split <;> simp [holdsSequence]
  · exact h

theorem dispatch_unacked (t : Tcb) (c : Choice) (count : Nat) (h : t.Unacked) :
    (dispatch t c count).1.Unacked := by
  unfold dispatch
  dsimp only
  split <;> exact sendFin_unacked _ h

theorem receiveAck_unacked (t : Tcb) (c : Choice) (p : Segment) (ack : Int) (h : t.Unacked) :
    (receiveAck t c p ack).1.Unacked := by
  have hu := ackFin_unacked t ack _ (ackWindow_unacked t p ack _
    (reactEcn_unacked t _ p (ackAdvance_unacked t c p ack h)))
  unfold receiveAck
  dsimp only
  repeat' (first | exact hu | exact retransmitHead_unacked _ hu | exact dispatch_unacked _ _ _ hu |
    exact dispatch_unacked _ _ _ (retransmitHead_unacked _ hu) | split)

theorem retainedData_unacked (t : Tcb) (ack : Int) (u : Tcb) (h : u.Unacked) :
    (retainedData t ack u).1.Unacked := by
  unfold retainedData
  repeat' (first | exact h | exact receiveData_unacked _ _ h | split)

theorem ackStart_unacked (t : Tcb) (c : Choice) (ack : Int) (h : t.Unacked) :
    (ackStart t c ack).Unacked := by
  have initial : (if t.state = .synReceived then
      ({ t with state := if t.closeQueued then .finWaitOne else .established } : Tcb)
      else t).Unacked := by
    split
    · refine ⟨h.1, ?_⟩
      dsimp only
      split <;> simp [holdsSequence]
    · exact h
  unfold ackStart
  dsimp only
  split
  · exact finishHandshake_unacked _ c initial
  · exact initial

theorem completeAck_unacked (t : Tcb) (c : Choice) (p : Segment) (ack : Int) (h : t.Unacked) :
    (completeAck t c p ack).1.Unacked := by
  unfold completeAck
  dsimp only
  apply acknowledge_unacked
  apply receiveData_unacked
  apply retainedData_unacked
  apply receiveAck_unacked
  split <;> exact ackStart_unacked t c ack h

theorem receiveAccepted_unacked (t : Tcb) (c : Choice) (p : Segment) (h : t.Unacked) :
    (receiveAccepted t c p).1.Unacked := by
  unfold receiveAccepted
  repeat' (first | exact h | exact completeAck_unacked t c p _ h | split)

theorem receiveReset_unacked (t : Tcb) (h : t.Unacked) : (receiveReset t).1.Unacked := by
  unfold receiveReset
  repeat' (first | exact returnToListen_unacked t h | split)

theorem receiveSynchronized_unacked (t : Tcb) (c : Choice) (p : Segment) (ce : Bool)
    (h : t.Unacked) : (receiveSynchronized t c p ce).1.Unacked := by
  unfold receiveSynchronized
  repeat' (first
    | exact h
    | exact receiveReset_unacked t h
    | exact challenge_unacked t h
    | exact enterTimeWait_unacked _ (updateRecent_unacked t p h)
    | exact returnToListen_unacked t h
    | exact receiveAccepted_unacked _ c _ (updateRecent_unacked t p h)
    | split)

/-- A fresh receive sequence starts with no delayed ACK bytes. In SYN-SENT
    the phase invariant gives a zero receive sequence, hence a zero count. -/
theorem receiveSegment_unacked (t : Tcb) (c : Choice) (p : Segment) (iss : Int) (ce : Bool)
    (syn : t.state = .synSent → t.rcvNext = 0) (h : t.Unacked) :
    (receiveSegment t c p iss ce).1.Unacked := by
  unfold receiveSegment
  split
  · split
    · apply startSyn_unacked
      · exact ⟨by dsimp only [negotiate, flush]; omega, fun _ => rfl⟩
      · rfl
    · exact h
  split
  · exact h
  · exact h
  · rename_i state
    have zero := h.2 (by simp [state, holdsSequence])
    dsimp only
    repeat' (first
      | exact h
      | (apply startSyn_unacked
         · refine ⟨?_, fun _ => zero⟩
           dsimp only [negotiate]
           rw [zero]
           omega
         · exact zero)
      | split)
  · rename_i state
    have zero : t.unackedBytes = 0 := by
      have := h.1
      have := syn state
      omega
    have fresh : ∀ s, holdsSequence s = true →
        ({ (negotiate t c p) with
          rcvNext := (p.seq.toNat : Int) + 1,
          sndWindow := p.window, maxWindow := p.window, sndWl1 := p.seq.toNat,
          retainedSyn := some p, state := s } : Tcb).Unacked := by
      intro s space
      refine ⟨?_, ?_⟩
      · dsimp only [negotiate]
        rw [zero]
        omega
      · simp [space]
    dsimp only
    split
    · exact h
    split
    · split
      · exact flush_unacked t .closed h
      · exact h
    split
    · split
      · exact retransmitHead_unacked _ (fresh .synReceived rfl)
      · split
        · apply receiveData_unacked
          apply finishHandshake_unacked
          rw [(takeTimestampSample_shape _ p _).choose_spec.choose_spec]
          exact (fresh _ (by split <;> rfl)).congr rfl rfl rfl
        · exact h
    · exact h
  · exact receiveSynchronized_unacked t c p ce h

theorem reject_unacked (t : Tcb) (h : t.Unacked) : (reject t).1.Unacked :=
  flush_unacked t .closed h

theorem abort_unacked (t : Tcb) (h : t.Unacked) : (abort t).1.Unacked := by
  unfold abort
  split <;> first | exact h | exact reject_unacked t h

theorem consume_unacked (t : Tcb) (count : Nat) (h : t.Unacked) : (consume t count).1.Unacked := by
  unfold consume
  dsimp only
  repeat' (first | exact h | split)

theorem deliver_unacked (t : Tcb) (h : t.Unacked) : (deliver t).1.Unacked := by
  unfold deliver
  repeat' (first | exact h | split)

theorem zeroWindowProbe_unacked (t : Tcb) (h : t.Unacked) : (zeroWindowProbe t).1.Unacked := by
  unfold zeroWindowProbe
  split <;> exact h

theorem sendKeepAlive_unacked (t : Tcb) (c : Choice) (h : t.Unacked) :
    (sendKeepAlive t c).1.Unacked := by
  unfold sendKeepAlive
  split
  · exact flush_unacked t .closed h
  · exact h

theorem poll_unacked (t : Tcb) (c : Choice) (h : t.Unacked) : (poll t c).1.Unacked := by
  unfold poll
  by_cases h0 : t.state = .pending ∧ due t.now t.pendingUntil = true
  · simp only [h0, and_self, ↓reduceIte]
    exact flush_unacked t .closed h
  simp only [h0, ↓reduceIte]
  by_cases h1 : due t.now t.applicationDeadline = true
  · simp only [h1, ↓reduceIte]
    exact flush_unacked t .closed h
  simp only [h1, Bool.false_eq_true, ↓reduceIte]
  by_cases h2 : failureReady t = true ∧ due t.now t.userDeadline = true
  · simp only [h2, and_self, ↓reduceIte]
    exact flush_unacked t .closed h
  simp only [h2, ↓reduceIte]
  by_cases h3 : t.state = .timeWait ∧ due t.now t.timeWaitUntil = true
  · simp only [h3, and_self, ↓reduceIte]
    exact flush_unacked t .closed h
  simp only [h3, ↓reduceIte]
  by_cases h4 : due t.now t.retransmitAt = true ∧ t.sndUna < t.sndNext
  · simp only [h4, and_self, ↓reduceIte]
    apply Tcb.Unacked.congr (t := (retransmitHead _).1) ?_ rfl rfl rfl
    apply retransmitHead_unacked
    exact h
  simp only [h4, ↓reduceIte]
  repeat' (first
    | exact h
    | exact zeroWindowProbe_unacked t h
    | exact sendKeepAlive_unacked t c h
    | (apply Tcb.Unacked.congr (t := (dispatch _ c _).1) ?_ rfl rfl rfl
       apply dispatch_unacked
       exact h)
    | split)

theorem receiveIcmp_unacked (t : Tcb) (e : IcmpError) (h : t.Unacked) :
    (receiveIcmp t e).1.Unacked := by
  unfold receiveIcmp
  dsimp only
  repeat' (first | exact h | exact flush_unacked t .closed h | split)

theorem finishEffects_unacked (before t : Tcb) (effects : List Effect) (h : t.Unacked) :
    (finishEffects before t effects).1.Unacked := by
  unfold finishEffects
  dsimp only
  apply foldl_keeps (fun acc : Tcb × List Effect => acc.1.Unacked)
  · intro acc effect kept
    cases effect <;> exact kept
  · exact h

/-- Output decoration keeps the receive sequence; an emitted ACK clears the count. -/
theorem finalize_unacked (before : Tcb) (c : Choice) (refresh : Bool) (after : Tcb)
    (effects : List Effect) (h : after.Unacked) : (finalize before c refresh after effects).1.Unacked := by
  unfold finalize
  dsimp only
  apply Tcb.Unacked.of_le (t := (finishEffects before _ _).1)
  case state => rfl
  case next => rfl
  case count =>
    dsimp only
    repeat' (first | exact Nat.zero_le _ | exact le_refl _ | split)
  case h =>
    apply finishEffects_unacked
    exact h

/-- Every event preserves the delayed ACK byte bound and the absence of
    counted bytes in states without sequence space. -/
theorem stepCore_unacked (t : Tcb) (c : Choice) (ev : Event) (wf : t.Wf) (h : t.Unacked) :
    (stepCore t c ev).1.Unacked := by
  cases ev with
  | activeOpen iss broadcastRemote =>
    dsimp only [stepCore]
    split
    · exact h
    split
    · rename_i st
      apply startSyn_unacked t iss false h
      apply h.2
      rcases st with st | st <;> simp [st, holdsSequence]
    · exact h
  | passiveOpen =>
    dsimp only [stepCore]
    split
    · rename_i st
      exact h.restate .listen (by simp [st, holdsSequence])
    · exact h
  | request syn wait =>
    dsimp only [stepCore]
    split
    · rename_i st
      exact h.restate .pending (by simp [st.1, holdsSequence])
    · exact h
  | accept iss =>
    dsimp only [stepCore]
    split
    · rename_i st
      split
      · apply receiveSegment_unacked
        · intro contra; cases contra
        · exact h.restate .listen (by simp [st, holdsSequence])
      · exact flush_unacked t .closed h
    · exact h
  | close =>
    dsimp only [stepCore]
    split
    · exact h
    · exact reject_unacked t h
    · exact flush_unacked t .closed h
    · exact flush_unacked t .closed h
    · exact sendFin_unacked _ h
    · apply sendFin_unacked
      exact h.restate .finWaitOne (by simp [holdsSequence])
    · split
      · exact h
      · exact sendFin_unacked _ h
    · exact h
    · exact h
    · exact h
  | segment a iss =>
    dsimp only [stepCore]
    split
    · apply holdAcks_unacked
      apply Tcb.Unacked.congr (t := (receiveSegment _ c a.segment iss a.ce).1) ?_ rfl rfl rfl
      apply receiveSegment_unacked
      · intro st
        dsimp only [updatePath] at st ⊢
        split at st <;> split <;> exact wf.2.2.2.2 st
      · apply updatePath_unacked
        split <;> exact h
    · exact holdAcks_unacked _ _ h
  | probePath mtu =>
    dsimp only [stepCore]
    repeat' (first
      | exact (dispatch_unacked _ c _ (updatePath_unacked t mtu h)).congr rfl rfl rfl
      | exact h
      | split)
  | finishBatch => exact holdAcks_unacked _ _ h
  | recover => exact (flush_unacked t .closed h).congr rfl rfl rfl
  | reject =>
    dsimp only [stepCore]
    split
    · exact reject_unacked t h
    · exact h
  | reset => exact abort_unacked t h
  | consumed count => exact consume_unacked t count h
  | deliver => exact deliver_unacked t h
  | dispatch count => exact dispatch_unacked t c count h
  | poll => exact poll_unacked t c h
  | icmp e => exact receiveIcmp_unacked t e h
  | illegalOptions =>
    dsimp only [stepCore]
    split
    · exact abort_unacked t h
    · exact h
  | _ =>
    dsimp only [stepCore]
    repeat' (first | exact h | split)

/-- A public step preserves the delayed ACK byte invariant, including output and timers. -/
theorem step_unacked (t : Tcb) (c : Choice) (time : Tick) (ev : Event) (wf : t.Wf)
    (h : t.Unacked) : (step t c time ev).1.Unacked := by
  have h0 : (advance t time).Unacked := h
  have wf0 : (advance t time).Wf :=
    wf.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  unfold step
  dsimp only
  apply finalize_unacked
  split
  · exact h0
  · exact stepCore_unacked _ c ev wf0 h0

#print axioms Tcb.Opened.readable
#print axioms Tcb.Opened.congr
#print axioms Tcb.Opened.noFin
#print axioms flush_opened
#print axioms returnToListen_opened
#print axioms enterTimeWait_opened
#print axioms startSyn_opened
#print axioms negotiate_opened
#print axioms finishHandshake_opened
#print axioms updateRecent_opened
#print axioms receiveText_opened
#print axioms settleFin_opened
#print axioms takeFin_opened
#print axioms receiveFin_opened
#print axioms receiveData_opened
#print axioms acknowledge_opened
#print axioms challenge_opened
#print axioms holdAcks_opened
#print axioms updatePath_opened
#print axioms reactEcn_opened
#print axioms ackWindow_opened
#print axioms ackFin_opened
#print axioms retransmitHead_opened
#print axioms ackAdvance_opened
#print axioms opened_ackAdvance_state
#print axioms sendFin_opened
#print axioms dispatch_opened
#print axioms receiveAck_opened
#print axioms retainedData_opened
#print axioms ackStart_opened
#print axioms completeAck_opened
#print axioms receiveAccepted_opened
#print axioms receiveReset_opened
#print axioms receiveSynchronized_opened
#print axioms receiveSegment_opened
#print axioms reject_opened
#print axioms abort_opened
#print axioms consume_opened
#print axioms deliver_opened
#print axioms zeroWindowProbe_opened
#print axioms sendKeepAlive_opened
#print axioms poll_opened
#print axioms receiveIcmp_opened
#print axioms finishEffects_opened
#print axioms finalize_opened
#print axioms stepCore_opened
#print axioms step_opened
#print axioms Tcb.Unacked.congr
#print axioms Tcb.Unacked.restate
#print axioms Tcb.Unacked.of_le
#print axioms flush_unacked
#print axioms returnToListen_unacked
#print axioms enterTimeWait_unacked
#print axioms startSyn_unacked
#print axioms negotiate_unacked
#print axioms finishHandshake_unacked
#print axioms updateRecent_unacked
#print axioms receiveText_unacked
#print axioms settleFin_unacked
#print axioms takeFin_unacked
#print axioms receiveFin_unacked
#print axioms receiveData_unacked
#print axioms acknowledge_unacked
#print axioms challenge_unacked
#print axioms holdAcks_unacked
#print axioms updatePath_unacked
#print axioms reactEcn_unacked
#print axioms ackWindow_unacked
#print axioms ackFin_unacked
#print axioms retransmitHead_unacked
#print axioms ackAdvance_unacked
#print axioms sendFin_unacked
#print axioms dispatch_unacked
#print axioms receiveAck_unacked
#print axioms retainedData_unacked
#print axioms ackStart_unacked
#print axioms completeAck_unacked
#print axioms receiveAccepted_unacked
#print axioms receiveReset_unacked
#print axioms receiveSynchronized_unacked
#print axioms receiveSegment_unacked
#print axioms reject_unacked
#print axioms abort_unacked
#print axioms consume_unacked
#print axioms deliver_unacked
#print axioms zeroWindowProbe_unacked
#print axioms sendKeepAlive_unacked
#print axioms poll_unacked
#print axioms receiveIcmp_unacked
#print axioms finishEffects_unacked
#print axioms finalize_unacked
#print axioms stepCore_unacked
#print axioms step_unacked

/-! Preservation of the configured local MSS. -/

theorem flush_localMss (t : Tcb) (state : State) :
    (flush t state).localMss = t.localMss := rfl

theorem returnToListen_localMss (t : Tcb) :
    (returnToListen t).localMss = t.localMss := rfl

theorem enterTimeWait_localMss (t : Tcb) :
    (enterTimeWait t).localMss = t.localMss := rfl

theorem startSyn_localMss (t : Tcb) (iss : Int) (passive : Bool) :
    (startSyn t iss passive).1.localMss = t.localMss := rfl

theorem negotiate_localMss (t : Tcb) (c : Choice) (p : Segment) :
    (negotiate t c p).localMss = t.localMss := rfl

theorem finishHandshake_localMss (t : Tcb) (c : Choice) :
    (finishHandshake t c).localMss = t.localMss := by
  unfold finishHandshake
  split <;> rfl

theorem updateRecent_localMss (t : Tcb) (p : Segment) :
    (updateRecent t p).localMss = t.localMss := by
  unfold updateRecent
  repeat' (first | rfl | split)

theorem receiveText_localMss (t : Tcb) (p : Segment) :
    (receiveText t p).1.localMss = t.localMss := by
  unfold receiveText
  repeat' (first | rfl | split)

theorem settleFin_localMss (t : Tcb) : (settleFin t).localMss = t.localMss := by
  unfold settleFin
  split <;> rfl

theorem takeFin_localMss (t : Tcb) : (takeFin t).localMss = t.localMss := by
  exact settleFin_localMss _

theorem receiveFin_localMss (t : Tcb) (p : Segment) :
    (receiveFin t p).1.localMss = t.localMss := by
  unfold receiveFin
  dsimp only
  repeat' (first | rfl | exact takeFin_localMss t | split)

theorem receiveUrgent_localMss (t : Tcb) (p : Segment) :
    (receiveUrgent t p).1.localMss = t.localMss := by
  obtain ⟨up, hu⟩ := receiveUrgent_shape t p
  rw [hu]

theorem receiveData_localMss (t : Tcb) (p : Segment) :
    (receiveData t p).1.localMss = t.localMss := by
  unfold receiveData
  dsimp only
  rw [receiveFin_localMss, receiveText_localMss]
  repeat' (first | exact receiveUrgent_localMss t p | split)

theorem acknowledge_localMss (t : Tcb) (c : Choice) (need : AckNeed) :
    (acknowledge t c need).1.localMss = t.localMss := by
  unfold acknowledge
  repeat' (first | rfl | split)

theorem challenge_localMss (t : Tcb) : (challenge t).1.localMss = t.localMss := by
  unfold challenge
  dsimp only
  repeat' (first | rfl | split)

theorem holdAcks_localMss (more : Bool) (r : Tcb × List Effect × Bool) :
    (holdAcks more r).1.localMss = r.1.localMss := by
  unfold holdAcks
  split <;> rfl

theorem updatePath_localMss (t : Tcb) (mtu : Nat) :
    (updatePath t mtu).localMss = t.localMss := rfl

theorem reactEcn_localMss (before after : Tcb) (p : Segment) :
    (reactEcn before after p).localMss = after.localMss := by
  unfold reactEcn
  repeat' (first | rfl | split)

theorem ackWindow_localMss (t : Tcb) (p : Segment) (ack : Int) (u : Tcb) :
    (ackWindow t p ack u).localMss = u.localMss := by
  unfold ackWindow
  split <;> rfl

theorem ackFin_localMss (t : Tcb) (ack : Int) (u : Tcb) :
    (ackFin t ack u).localMss = u.localMss := by
  unfold ackFin
  repeat' (first | rfl | split)

theorem retransmitHead_localMss (t : Tcb) :
    (retransmitHead t).1.localMss = t.localMss := by
  rcases retransmitHead_cases t with same | ⟨s, rest, kept, tail, timing, last, _, same, _⟩
  · rw [same]
  · rw [same]

theorem takeTimestampSample_localMss (t : Tcb) (p : Segment) (ack : Int) :
    (takeTimestampSample t p ack).localMss = t.localMss := by
  rw [(takeTimestampSample_shape t p ack).choose_spec.choose_spec]

theorem ackAdvance_localMss (t : Tcb) (c : Choice) (p : Segment) (ack : Int) :
    (ackAdvance t c p ack).localMss = t.localMss := by
  unfold ackAdvance
  dsimp only
  split
  · exact takeTimestampSample_localMss t p ack
  · rfl

theorem sendFin_localMss (t : Tcb) : (sendFin t).1.localMss = t.localMss := by
  unfold sendFin
  split <;> rfl

theorem dispatch_localMss (t : Tcb) (c : Choice) (count : Nat) :
    (dispatch t c count).1.localMss = t.localMss := by
  unfold dispatch
  dsimp only
  split <;> exact sendFin_localMss _

theorem receiveAck_localMss (t : Tcb) (c : Choice) (p : Segment) (ack : Int) :
    (receiveAck t c p ack).1.localMss = t.localMss := by
  unfold receiveAck
  dsimp only
  repeat' (first
    | rw [dispatch_localMss]
    | rw [retransmitHead_localMss]
    | rw [ackFin_localMss, ackWindow_localMss, reactEcn_localMss, ackAdvance_localMss]
    | split)

theorem retainedData_localMss (t : Tcb) (ack : Int) (u : Tcb) :
    (retainedData t ack u).1.localMss = u.localMss := by
  unfold retainedData
  repeat' (first | rfl | exact receiveData_localMss _ _ | split)

theorem ackStart_localMss (t : Tcb) (c : Choice) (ack : Int) :
    (ackStart t c ack).localMss = t.localMss := by
  unfold ackStart
  dsimp only
  repeat' (first | rfl | rw [finishHandshake_localMss] | split)

theorem completeAck_localMss (t : Tcb) (c : Choice) (p : Segment) (ack : Int) :
    (completeAck t c p ack).1.localMss = t.localMss := by
  unfold completeAck
  dsimp only
  rw [acknowledge_localMss, receiveData_localMss, retainedData_localMss, receiveAck_localMss]
  split <;> exact ackStart_localMss t c ack

theorem receiveAccepted_localMss (t : Tcb) (c : Choice) (p : Segment) :
    (receiveAccepted t c p).1.localMss = t.localMss := by
  unfold receiveAccepted
  repeat' (first | rfl | exact completeAck_localMss t c p _ | split)

theorem receiveReset_localMss (t : Tcb) :
    (receiveReset t).1.localMss = t.localMss := by
  unfold receiveReset
  repeat' (first | rfl | split)

theorem receiveSynchronized_localMss (t : Tcb) (c : Choice) (p : Segment) (ce : Bool) :
    (receiveSynchronized t c p ce).1.localMss = t.localMss := by
  unfold receiveSynchronized
  dsimp only [quiet]
  repeat' (first
    | rfl
    | exact receiveReset_localMss t
    | exact challenge_localMss t
    | exact updateRecent_localMss t p
    | rw [receiveAccepted_localMss]
    | split)

theorem receiveSegment_localMss (t : Tcb) (c : Choice) (p : Segment) (iss : Int) (ce : Bool) :
    (receiveSegment t c p iss ce).1.localMss = t.localMss := by
  unfold receiveSegment
  dsimp only [quiet]
  repeat' (first
    | rfl
    | exact receiveSynchronized_localMss t c p ce
    | rw [retransmitHead_localMss]
    | rw [receiveData_localMss, finishHandshake_localMss]
    | rw [takeTimestampSample_localMss]
    | split)

theorem reject_localMss (t : Tcb) : (reject t).1.localMss = t.localMss := rfl

theorem abort_localMss (t : Tcb) : (abort t).1.localMss = t.localMss := by
  unfold abort
  split <;> rfl

theorem consume_localMss (t : Tcb) (count : Nat) : (consume t count).1.localMss = t.localMss := by
  unfold consume
  dsimp only
  repeat' (first | rfl | split)

theorem deliver_localMss (t : Tcb) : (deliver t).1.localMss = t.localMss := by
  unfold deliver
  repeat' (first | rfl | split)

theorem zeroWindowProbe_localMss (t : Tcb) :
    (zeroWindowProbe t).1.localMss = t.localMss := by
  unfold zeroWindowProbe
  split <;> rfl

theorem sendKeepAlive_localMss (t : Tcb) (c : Choice) :
    (sendKeepAlive t c).1.localMss = t.localMss := by
  unfold sendKeepAlive
  split <;> rfl

theorem poll_localMss (t : Tcb) (c : Choice) : (poll t c).1.localMss = t.localMss := by
  unfold poll
  by_cases h0 : t.state = .pending ∧ due t.now t.pendingUntil = true
  · simp only [h0, and_self, ↓reduceIte]
    rfl
  simp only [h0, ↓reduceIte]
  by_cases h1 : due t.now t.applicationDeadline = true
  · simp only [h1, ↓reduceIte]
    rfl
  simp only [h1, Bool.false_eq_true, ↓reduceIte]
  by_cases h2 : failureReady t = true ∧ due t.now t.userDeadline = true
  · simp only [h2, and_self, ↓reduceIte]
    rfl
  simp only [h2, ↓reduceIte]
  by_cases h3 : t.state = .timeWait ∧ due t.now t.timeWaitUntil = true
  · simp only [h3, and_self, ↓reduceIte]
    rfl
  simp only [h3, ↓reduceIte]
  by_cases h4 : due t.now t.retransmitAt = true ∧ t.sndUna < t.sndNext
  · simp only [h4, and_self, ↓reduceIte]
    exact retransmitHead_localMss _
  simp only [h4, ↓reduceIte]
  repeat' (first
    | rfl
    | exact zeroWindowProbe_localMss t
    | exact sendKeepAlive_localMss t c
    | exact dispatch_localMss _ c _
    | split)

theorem receiveIcmp_localMss (t : Tcb) (e : IcmpError) :
    (receiveIcmp t e).1.localMss = t.localMss := by
  unfold receiveIcmp
  dsimp only
  repeat' (first | rfl | split)

theorem finishEffects_localMss (before t : Tcb) (effects : List Effect) :
    (finishEffects before t effects).1.localMss = t.localMss := by
  unfold finishEffects
  dsimp only
  apply foldl_keeps (fun acc : Tcb × List Effect => acc.1.localMss = t.localMss)
  · intro acc effect kept
    cases effect <;> exact kept
  · rfl

theorem finalize_localMss (before : Tcb) (c : Choice) (refresh : Bool) (after : Tcb)
    (effects : List Effect) : (finalize before c refresh after effects).1.localMss = after.localMss := by
  unfold finalize
  dsimp only
  exact finishEffects_localMss before _ _

theorem stepCore_localMss (t : Tcb) (c : Choice) (ev : Event) :
    (stepCore t c ev).1.localMss = t.localMss := by
  cases ev <;> dsimp only [stepCore, quiet]
  all_goals repeat' (first
    | rfl
    | rw [receiveSegment_localMss]
    | rw [sendFin_localMss]
    | rw [abort_localMss]
    | rw [consume_localMss]
    | rw [deliver_localMss]
    | rw [dispatch_localMss]
    | rw [poll_localMss]
    | rw [holdAcks_localMss]
    | rw [receiveIcmp_localMss]
    | rw [updatePath_localMss]
    | split)

theorem advance_localMss (t : Tcb) (time : Tick) :
    (advance t time).localMss = t.localMss := rfl

/-- Every event preserves the configured local MSS, including output and timers. -/
theorem step_localMss (t : Tcb) (c : Choice) (time : Tick) (ev : Event) :
    (step t c time ev).1.localMss = t.localMss := by
  unfold step
  dsimp only
  rw [finalize_localMss]
  split
  · exact advance_localMss t time
  · rw [stepCore_localMss, advance_localMss]

#print axioms step_localMss

end TcpSpec
