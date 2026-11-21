import TcpEngineSpec.Opened

/-! RFC 7323 section 2.3: the negotiated send scale is at most fourteen. -/

namespace TcpSpec

set_option pp.structureInstances false

def Tcb.ScaleWord (t : Tcb) : Prop := t.sendScale ≤ 14

theorem Tcb.ScaleWord.congr {t u : Tcb} (h : t.ScaleWord)
    (scale : u.sendScale = t.sendScale) : u.ScaleWord := by
  unfold Tcb.ScaleWord at *
  rw [scale]
  exact h

theorem flush_scaleWord (t : Tcb) (state : State) :
    (flush t state).ScaleWord := by
  simp [Tcb.ScaleWord, flush]

theorem returnToListen_scaleWord (t : Tcb) :
    (returnToListen t).ScaleWord := by
  simp [Tcb.ScaleWord, returnToListen]

theorem enterTimeWait_scaleWord (t : Tcb) (h : t.ScaleWord) :
    (enterTimeWait t).ScaleWord := h

theorem startSyn_scaleWord (t : Tcb) (iss : Int) (passive : Bool)
    (h : t.ScaleWord) : (startSyn t iss passive).1.ScaleWord := by
  cases passive <;> simp_all [Tcb.ScaleWord, startSyn]

theorem negotiate_scaleWord (t : Tcb) (c : Choice) (p : Segment) :
    (negotiate t c p).ScaleWord := by
  unfold Tcb.ScaleWord negotiate
  dsimp only
  split
  · exact Nat.min_le_left _ _
  · omega

theorem finishHandshake_scaleWord (t : Tcb) (c : Choice) (h : t.ScaleWord) :
    (finishHandshake t c).ScaleWord := by
  unfold finishHandshake
  split <;> exact h

theorem updateRecent_scaleWord (t : Tcb) (p : Segment) (h : t.ScaleWord) :
    (updateRecent t p).ScaleWord := by
  unfold updateRecent
  repeat' (first | exact h | split)

theorem receiveText_scaleWord (t : Tcb) (p : Segment) (h : t.ScaleWord) :
    (receiveText t p).1.ScaleWord := by
  unfold receiveText
  repeat' (first | exact h | split)

theorem settleFin_scaleWord (t : Tcb) (h : t.ScaleWord) :
    (settleFin t).ScaleWord := by
  unfold settleFin
  split <;> exact h

theorem takeFin_scaleWord (t : Tcb) (h : t.ScaleWord) :
    (takeFin t).ScaleWord := settleFin_scaleWord _ h

theorem receiveFin_scaleWord (t : Tcb) (p : Segment) (h : t.ScaleWord) :
    (receiveFin t p).1.ScaleWord := by
  unfold receiveFin
  dsimp only
  repeat' (first | exact h | exact takeFin_scaleWord t h | split)

theorem receiveUrgent_scaleWord (t : Tcb) (p : Segment) (h : t.ScaleWord) :
    (receiveUrgent t p).1.ScaleWord := by
  obtain ⟨up, hu⟩ := receiveUrgent_shape t p
  rw [hu]
  exact h

theorem receiveData_scaleWord (t : Tcb) (p : Segment) (h : t.ScaleWord) :
    (receiveData t p).1.ScaleWord := by
  unfold receiveData
  dsimp only
  apply receiveFin_scaleWord
  apply receiveText_scaleWord
  repeat' (first | exact receiveUrgent_scaleWord t p h | split)

theorem acknowledge_scaleWord (t : Tcb) (c : Choice) (need : AckNeed)
    (h : t.ScaleWord) : (acknowledge t c need).1.ScaleWord := by
  unfold acknowledge
  repeat' (first | exact h | split)

theorem challenge_scaleWord (t : Tcb) (h : t.ScaleWord) :
    (challenge t).1.ScaleWord := by
  unfold challenge
  dsimp only
  repeat' (first | exact h | split)

theorem holdAcks_scaleWord (more : Bool) (r : Tcb × List Effect × Bool)
    (h : r.1.ScaleWord) : (holdAcks more r).1.ScaleWord := by
  unfold holdAcks
  split <;> exact h

theorem updatePath_scaleWord (t : Tcb) (mtu : Nat) (h : t.ScaleWord) :
    (updatePath t mtu).ScaleWord := h

theorem reactEcn_scaleWord (before after : Tcb) (p : Segment)
    (h : after.ScaleWord) : (reactEcn before after p).ScaleWord := by
  unfold reactEcn
  repeat' (first | exact h | split)

theorem ackWindow_scaleWord (t : Tcb) (p : Segment) (ack : Int) (u : Tcb)
    (h : u.ScaleWord) : (ackWindow t p ack u).ScaleWord := by
  unfold ackWindow
  split <;> exact h

theorem ackFin_scaleWord (t : Tcb) (ack : Int) (u : Tcb) (h : u.ScaleWord) :
    (ackFin t ack u).ScaleWord := by
  unfold ackFin
  repeat' (first | exact h | exact flush_scaleWord u .closed | split)

theorem retransmitHead_scaleWord (t : Tcb) (h : t.ScaleWord) :
    (retransmitHead t).1.ScaleWord := by
  rcases retransmitHead_cases t with same | ⟨s, rest, kept, tail, timing, last, _, same, _⟩
  · rw [same]; exact h
  · rw [same]; exact h

theorem takeTimestampSample_scaleWord (t : Tcb) (p : Segment) (ack : Int)
    (h : t.ScaleWord) : (takeTimestampSample t p ack).ScaleWord := by
  rw [(takeTimestampSample_shape t p ack).choose_spec.choose_spec]
  exact h

theorem ackAdvance_scaleWord (t : Tcb) (c : Choice) (p : Segment) (ack : Int)
    (h : t.ScaleWord) : (ackAdvance t c p ack).ScaleWord := by
  unfold ackAdvance
  dsimp only
  split
  · exact takeTimestampSample_scaleWord t p ack h
  · exact h

theorem sendFin_scaleWord (t : Tcb) (h : t.ScaleWord) :
    (sendFin t).1.ScaleWord := by
  unfold sendFin
  split <;> exact h

theorem dispatch_scaleWord (t : Tcb) (c : Choice) (count : Nat)
    (h : t.ScaleWord) : (dispatch t c count).1.ScaleWord := by
  unfold dispatch
  dsimp only
  split <;> exact sendFin_scaleWord _ h

theorem receiveAck_scaleWord (t : Tcb) (c : Choice) (p : Segment) (ack : Int)
    (h : t.ScaleWord) : (receiveAck t c p ack).1.ScaleWord := by
  have hu := ackFin_scaleWord t ack _
    (ackWindow_scaleWord t p ack _ (reactEcn_scaleWord t _ p (ackAdvance_scaleWord t c p ack h)))
  unfold receiveAck
  dsimp only
  repeat' (first | exact hu | exact retransmitHead_scaleWord _ hu |
    exact dispatch_scaleWord _ _ _ hu |
    exact dispatch_scaleWord _ _ _ (retransmitHead_scaleWord _ hu) | split)

theorem retainedData_scaleWord (t : Tcb) (ack : Int) (u : Tcb)
    (h : u.ScaleWord) : (retainedData t ack u).1.ScaleWord := by
  unfold retainedData
  repeat' (first | exact h | exact receiveData_scaleWord _ _ h | split)

theorem ackStart_scaleWord (t : Tcb) (c : Choice) (ack : Int)
    (h : t.ScaleWord) : (ackStart t c ack).ScaleWord := by
  unfold ackStart
  dsimp only
  repeat' (first | exact h | apply finishHandshake_scaleWord | split)

theorem completeAck_scaleWord (t : Tcb) (c : Choice) (p : Segment) (ack : Int)
    (h : t.ScaleWord) : (completeAck t c p ack).1.ScaleWord := by
  unfold completeAck
  dsimp only
  apply acknowledge_scaleWord
  apply receiveData_scaleWord
  apply retainedData_scaleWord
  apply receiveAck_scaleWord
  split <;> exact ackStart_scaleWord t c ack h

theorem receiveAccepted_scaleWord (t : Tcb) (c : Choice) (p : Segment)
    (h : t.ScaleWord) : (receiveAccepted t c p).1.ScaleWord := by
  unfold receiveAccepted
  repeat' (first | exact h | exact completeAck_scaleWord t c p _ h | split)

theorem receiveReset_scaleWord (t : Tcb) : (receiveReset t).1.ScaleWord := by
  unfold receiveReset
  repeat' (first | exact returnToListen_scaleWord t | split)

theorem receiveSynchronized_scaleWord (t : Tcb) (c : Choice) (p : Segment) (ce : Bool)
    (h : t.ScaleWord) : (receiveSynchronized t c p ce).1.ScaleWord := by
  unfold receiveSynchronized
  dsimp only [quiet]
  repeat' (first
    | exact h
    | exact receiveReset_scaleWord t
    | exact challenge_scaleWord t h
    | exact returnToListen_scaleWord t
    | exact enterTimeWait_scaleWord _ (updateRecent_scaleWord t p h)
    | exact receiveAccepted_scaleWord _ c _ (updateRecent_scaleWord t p h)
    | split)

theorem receiveSegment_scaleWord (t : Tcb) (c : Choice) (p : Segment) (iss : Int) (ce : Bool)
    (h : t.ScaleWord) : (receiveSegment t c p iss ce).1.ScaleWord := by
  unfold receiveSegment
  split
  · split
    · exact startSyn_scaleWord _ iss true (negotiate_scaleWord _ c p)
    · exact h
  split
  · exact h
  · exact h
  · dsimp only
    repeat' (first
      | exact h
      | exact startSyn_scaleWord _ iss true (negotiate_scaleWord t c p)
      | split)
  · dsimp only
    split
    · exact h
    split
    · split
      · exact flush_scaleWord t .closed
      · exact h
    split
    · split
      · exact retransmitHead_scaleWord _ (negotiate_scaleWord t c p)
      · split
        · apply receiveData_scaleWord
          apply finishHandshake_scaleWord
          exact takeTimestampSample_scaleWord _ p _ (negotiate_scaleWord t c p)
        · exact h
    · exact h
  · exact receiveSynchronized_scaleWord t c p ce h

theorem reject_scaleWord (t : Tcb) : (reject t).1.ScaleWord :=
  flush_scaleWord t .closed

theorem abort_scaleWord (t : Tcb) (h : t.ScaleWord) :
    (abort t).1.ScaleWord := by
  unfold abort
  split <;> first | exact h | exact reject_scaleWord t

theorem consume_scaleWord (t : Tcb) (count : Nat) (h : t.ScaleWord) :
    (consume t count).1.ScaleWord := by
  unfold consume
  dsimp only
  repeat' (first | exact h | split)

theorem deliver_scaleWord (t : Tcb) (h : t.ScaleWord) :
    (deliver t).1.ScaleWord := by
  unfold deliver
  repeat' (first | exact h | split)

theorem zeroWindowProbe_scaleWord (t : Tcb) (h : t.ScaleWord) :
    (zeroWindowProbe t).1.ScaleWord := by
  unfold zeroWindowProbe
  split <;> exact h

theorem sendKeepAlive_scaleWord (t : Tcb) (c : Choice) (h : t.ScaleWord) :
    (sendKeepAlive t c).1.ScaleWord := by
  unfold sendKeepAlive
  split
  · exact flush_scaleWord t .closed
  · exact h

theorem poll_scaleWord (t : Tcb) (c : Choice) (h : t.ScaleWord) :
    (poll t c).1.ScaleWord := by
  unfold poll
  by_cases h0 : t.state = .pending ∧ due t.now t.pendingUntil = true
  · simp only [h0, and_self, ↓reduceIte]
    exact flush_scaleWord t .closed
  simp only [h0, ↓reduceIte]
  by_cases h1 : due t.now t.applicationDeadline = true
  · simp only [h1, ↓reduceIte]
    exact flush_scaleWord t .closed
  simp only [h1, Bool.false_eq_true, ↓reduceIte]
  by_cases h2 : failureReady t = true ∧ due t.now t.userDeadline = true
  · simp only [h2, and_self, ↓reduceIte]
    exact flush_scaleWord t .closed
  simp only [h2, ↓reduceIte]
  by_cases h3 : t.state = .timeWait ∧ due t.now t.timeWaitUntil = true
  · simp only [h3, and_self, ↓reduceIte]
    exact flush_scaleWord t .closed
  simp only [h3, ↓reduceIte]
  by_cases h4 : due t.now t.retransmitAt = true ∧ t.sndUna < t.sndNext
  · simp only [h4, and_self, ↓reduceIte]
    exact retransmitHead_scaleWord _ h
  simp only [h4, ↓reduceIte]
  repeat' (first
    | exact h
    | exact zeroWindowProbe_scaleWord t h
    | exact sendKeepAlive_scaleWord t c h
    | exact dispatch_scaleWord _ c _ h
    | split)

theorem receiveIcmp_scaleWord (t : Tcb) (e : IcmpError) (h : t.ScaleWord) :
    (receiveIcmp t e).1.ScaleWord := by
  unfold receiveIcmp
  dsimp only
  repeat' (first | exact h | exact flush_scaleWord t .closed | split)

theorem finishEffects_scaleWord (before t : Tcb) (effects : List Effect)
    (h : t.ScaleWord) : (finishEffects before t effects).1.ScaleWord := by
  unfold finishEffects
  dsimp only
  apply foldl_keeps (fun acc : Tcb × List Effect => acc.1.ScaleWord)
  · intro acc effect kept
    cases effect <;> exact kept
  · exact h

theorem finalize_scaleWord (before : Tcb) (c : Choice) (refresh : Bool) (after : Tcb)
    (effects : List Effect) (h : after.ScaleWord) :
    (finalize before c refresh after effects).1.ScaleWord := by
  unfold finalize
  dsimp only
  exact finishEffects_scaleWord before _ _ h

theorem stepCore_scaleWord (t : Tcb) (c : Choice) (e : Event) (h : t.ScaleWord) :
    (stepCore t c e).1.ScaleWord := by
  cases e with
  | segment a iss =>
    dsimp only [stepCore]
    split
    · apply holdAcks_scaleWord
      apply Tcb.ScaleWord.congr (t := (receiveSegment _ c a.segment iss a.ce).1) ?_ rfl
      apply receiveSegment_scaleWord
      apply updatePath_scaleWord
      split <;> exact h
    · exact holdAcks_scaleWord _ _ h
  | probePath mtu =>
    dsimp only [stepCore]
    by_cases allowed : (if t.ipv6 then 1280 else 68) ≤ mtu ∧
        mtu ≤ (if t.ipv6 then 65575 else 65535)
    · simp only [allowed]
      exact (dispatch_scaleWord _ c _ (updatePath_scaleWord t mtu h)).congr rfl
    · simp only [allowed, ↓reduceIte]
      exact h
  | _ =>
    dsimp only [stepCore, quiet]
    repeat' (first
      | exact h
      | exact flush_scaleWord t .closed
      | with_reducible apply receiveSegment_scaleWord
      | with_reducible apply sendFin_scaleWord
      | with_reducible apply abort_scaleWord
      | with_reducible apply consume_scaleWord
      | with_reducible apply deliver_scaleWord
      | with_reducible apply dispatch_scaleWord
      | with_reducible apply poll_scaleWord
      | with_reducible apply receiveIcmp_scaleWord
      | split)

theorem advance_scaleWord (t : Tcb) (time : Tick) (h : t.ScaleWord) :
    (advance t time).ScaleWord := h

theorem step_scaleWord (t : Tcb) (c : Choice) (time : Tick) (e : Event)
    (h : t.ScaleWord) : (step t c time e).1.ScaleWord := by
  unfold step
  dsimp only
  apply finalize_scaleWord
  split
  · exact advance_scaleWord t time h
  · exact stepCore_scaleWord _ c e (advance_scaleWord t time h)

theorem initial_scaleWord (config : Tcb) (recovery : Bool) :
    (initial config recovery).ScaleWord := by
  simp [Tcb.ScaleWord, initial]

#print axioms stepCore_scaleWord
#print axioms step_scaleWord
#print axioms initial_scaleWord

end TcpSpec
