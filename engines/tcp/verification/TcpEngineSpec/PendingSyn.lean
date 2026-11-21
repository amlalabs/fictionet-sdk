import TcpEngineSpec.Opened

/-! Application admission retains only a SYN without RST or ACK. -/

namespace TcpSpec

set_option pp.structureInstances false

def Tcb.PendingSyn (t : Tcb) : Prop :=
  t.state = .pending → ∀ p, t.retainedSyn = some p →
    p.syn = true ∧ p.rst = false ∧ p.ack = none

theorem Tcb.PendingSyn.congr {t u : Tcb} (h : t.PendingSyn)
    (state : u.state = t.state) (retained : u.retainedSyn = t.retainedSyn) : u.PendingSyn := by
  intro pending p syn
  rw [state] at pending
  rw [retained] at syn
  exact h pending p syn

theorem flush_pendingSyn (t : Tcb) (state : State) :
    (flush t state).PendingSyn := by
  simp [Tcb.PendingSyn, flush]

theorem returnToListen_pendingSyn (t : Tcb) :
    (returnToListen t).PendingSyn := by
  simp [Tcb.PendingSyn, returnToListen]

theorem enterTimeWait_pendingSyn (t : Tcb) :
    (enterTimeWait t).PendingSyn := by
  simp [Tcb.PendingSyn, enterTimeWait]

theorem startSyn_pendingSyn (t : Tcb) (iss : Int) (passive : Bool) : (startSyn t iss passive).1.PendingSyn := by
  cases passive <;> simp [Tcb.PendingSyn, startSyn]

theorem negotiate_pendingSyn (t : Tcb) (c : Choice) (p : Segment)
    (h : t.PendingSyn) : (negotiate t c p).PendingSyn := h

theorem finishHandshake_pendingSyn (t : Tcb) (c : Choice) (h : t.PendingSyn) :
    (finishHandshake t c).PendingSyn := by
  unfold finishHandshake
  split <;> exact h

theorem updateRecent_pendingSyn (t : Tcb) (p : Segment) (h : t.PendingSyn) :
    (updateRecent t p).PendingSyn := by
  unfold updateRecent
  repeat' (first | exact h | split)

theorem receiveText_pendingSyn (t : Tcb) (p : Segment) (h : t.PendingSyn) :
    (receiveText t p).1.PendingSyn := by
  unfold receiveText
  repeat' (first | exact h | split)

theorem settleFin_pendingSyn (t : Tcb) (h : t.PendingSyn) :
    (settleFin t).PendingSyn := by
  unfold settleFin
  split
  · exact enterTimeWait_pendingSyn t
  · exact h

theorem takeFin_pendingSyn (t : Tcb) (h : t.PendingSyn) :
    (takeFin t).PendingSyn := by
  apply settleFin_pendingSyn
  cases st : t.state <;> simp_all [Tcb.PendingSyn]

theorem receiveFin_pendingSyn (t : Tcb) (p : Segment) (h : t.PendingSyn) :
    (receiveFin t p).1.PendingSyn := by
  unfold receiveFin
  dsimp only
  repeat' (first
    | exact h
    | exact takeFin_pendingSyn t h
    | exact enterTimeWait_pendingSyn t
    | split)

theorem receiveUrgent_pendingSyn (t : Tcb) (p : Segment) (h : t.PendingSyn) :
    (receiveUrgent t p).1.PendingSyn := by
  obtain ⟨up, hu⟩ := receiveUrgent_shape t p
  rw [hu]
  exact h

theorem receiveData_pendingSyn (t : Tcb) (p : Segment) (h : t.PendingSyn) :
    (receiveData t p).1.PendingSyn := by
  unfold receiveData
  dsimp only
  apply receiveFin_pendingSyn
  apply receiveText_pendingSyn
  repeat' (first | exact receiveUrgent_pendingSyn t p h | split)

theorem acknowledge_pendingSyn (t : Tcb) (c : Choice) (need : AckNeed)
    (h : t.PendingSyn) : (acknowledge t c need).1.PendingSyn := by
  unfold acknowledge
  repeat' (first | exact h | split)

theorem challenge_pendingSyn (t : Tcb) (h : t.PendingSyn) :
    (challenge t).1.PendingSyn := by
  unfold challenge
  dsimp only
  repeat' (first | exact h | split)

theorem holdAcks_pendingSyn (more : Bool) (r : Tcb × List Effect × Bool)
    (h : r.1.PendingSyn) : (holdAcks more r).1.PendingSyn := by
  unfold holdAcks
  split <;> exact h

theorem updatePath_pendingSyn (t : Tcb) (mtu : Nat) (h : t.PendingSyn) :
    (updatePath t mtu).PendingSyn := h

theorem reactEcn_pendingSyn (before after : Tcb) (p : Segment)
    (h : after.PendingSyn) : (reactEcn before after p).PendingSyn := by
  unfold reactEcn
  repeat' (first | exact h | split)

theorem ackWindow_pendingSyn (t : Tcb) (p : Segment) (ack : Int) (u : Tcb)
    (h : u.PendingSyn) : (ackWindow t p ack u).PendingSyn := by
  unfold ackWindow
  split <;> exact h

theorem ackFin_pendingSyn (t : Tcb) (ack : Int) (u : Tcb) (h : u.PendingSyn) :
    (ackFin t ack u).PendingSyn := by
  unfold ackFin
  repeat' (first
    | exact h
    | exact enterTimeWait_pendingSyn u
    | exact flush_pendingSyn u .closed
    | solve | simp [Tcb.PendingSyn]
    | split)

theorem retransmitHead_pendingSyn (t : Tcb) (h : t.PendingSyn) :
    (retransmitHead t).1.PendingSyn := by
  rcases retransmitHead_cases t with same | ⟨s, rest, kept, tail, timing, last, _, same, _⟩
  · rw [same]; exact h
  · rw [same]; exact h

theorem takeTimestampSample_pendingSyn (t : Tcb) (p : Segment) (ack : Int)
    (h : t.PendingSyn) : (takeTimestampSample t p ack).PendingSyn := by
  rw [(takeTimestampSample_shape t p ack).choose_spec.choose_spec]
  exact h

theorem ackAdvance_pendingSyn (t : Tcb) (c : Choice) (p : Segment) (ack : Int)
    (h : t.PendingSyn) : (ackAdvance t c p ack).PendingSyn := by
  unfold ackAdvance
  dsimp only
  split
  · exact takeTimestampSample_pendingSyn t p ack h
  · exact h

theorem sendFin_pendingSyn (t : Tcb) (h : t.PendingSyn) :
    (sendFin t).1.PendingSyn := by
  unfold sendFin
  split
  · simp only [Tcb.PendingSyn]
    split_ifs <;> simp
  · exact h

theorem dispatch_pendingSyn (t : Tcb) (c : Choice) (count : Nat)
    (h : t.PendingSyn) : (dispatch t c count).1.PendingSyn := by
  unfold dispatch
  dsimp only
  split <;> exact sendFin_pendingSyn _ h

theorem receiveAck_pendingSyn (t : Tcb) (c : Choice) (p : Segment) (ack : Int)
    (h : t.PendingSyn) : (receiveAck t c p ack).1.PendingSyn := by
  have hu := ackFin_pendingSyn t ack _
    (ackWindow_pendingSyn t p ack _ (reactEcn_pendingSyn t _ p (ackAdvance_pendingSyn t c p ack h)))
  unfold receiveAck
  dsimp only
  repeat' (first | exact hu | exact retransmitHead_pendingSyn _ hu |
    exact dispatch_pendingSyn _ _ _ hu |
    exact dispatch_pendingSyn _ _ _ (retransmitHead_pendingSyn _ hu) | split)

theorem retainedData_pendingSyn (t : Tcb) (ack : Int) (u : Tcb)
    (h : u.PendingSyn) : (retainedData t ack u).1.PendingSyn := by
  unfold retainedData
  repeat' (first
    | exact h
    | (apply receiveData_pendingSyn; simp [Tcb.PendingSyn])
    | split)

theorem ackStart_pendingSyn (t : Tcb) (c : Choice) (ack : Int)
    (h : t.PendingSyn) : (ackStart t c ack).PendingSyn := by
  unfold ackStart
  dsimp only
  repeat' (first
    | apply finishHandshake_pendingSyn
    | exact h
    | solve | simp [Tcb.PendingSyn]
    | split)

theorem completeAck_pendingSyn (t : Tcb) (c : Choice) (p : Segment) (ack : Int)
    (h : t.PendingSyn) : (completeAck t c p ack).1.PendingSyn := by
  unfold completeAck
  dsimp only
  apply acknowledge_pendingSyn
  apply receiveData_pendingSyn
  apply retainedData_pendingSyn
  apply receiveAck_pendingSyn
  split <;> exact ackStart_pendingSyn t c ack h

theorem receiveAccepted_pendingSyn (t : Tcb) (c : Choice) (p : Segment)
    (h : t.PendingSyn) : (receiveAccepted t c p).1.PendingSyn := by
  unfold receiveAccepted
  repeat' (first | exact h | exact completeAck_pendingSyn t c p _ h | split)

theorem receiveReset_pendingSyn (t : Tcb) : (receiveReset t).1.PendingSyn := by
  unfold receiveReset
  repeat' (first | exact returnToListen_pendingSyn t | exact flush_pendingSyn t .closed | split)

theorem receiveSynchronized_pendingSyn (t : Tcb) (c : Choice) (p : Segment) (ce : Bool)
    (h : t.PendingSyn) : (receiveSynchronized t c p ce).1.PendingSyn := by
  unfold receiveSynchronized
  dsimp only [quiet]
  repeat' (first
    | exact h
    | exact receiveReset_pendingSyn t
    | exact challenge_pendingSyn t h
    | exact returnToListen_pendingSyn t
    | exact enterTimeWait_pendingSyn _
    | exact receiveAccepted_pendingSyn _ c _ (updateRecent_pendingSyn t p h)
    | split)

theorem receiveSegment_pendingSyn (t : Tcb) (c : Choice) (p : Segment) (iss : Int) (ce : Bool)
    (h : t.PendingSyn) : (receiveSegment t c p iss ce).1.PendingSyn := by
  unfold receiveSegment
  split
  · split
    · exact startSyn_pendingSyn _ iss true
    · exact h
  split
  · exact h
  · exact h
  · dsimp only
    repeat' (first | exact h | exact startSyn_pendingSyn _ iss true | split)
  · dsimp only
    repeat' (first
      | exact h
      | exact flush_pendingSyn t .closed
      | (apply retransmitHead_pendingSyn; simp [Tcb.PendingSyn])
      | (apply receiveData_pendingSyn
         apply finishHandshake_pendingSyn
         simp [Tcb.PendingSyn])
      | split)
  · exact receiveSynchronized_pendingSyn t c p ce h

theorem reject_pendingSyn (t : Tcb) : (reject t).1.PendingSyn :=
  flush_pendingSyn t .closed

theorem abort_pendingSyn (t : Tcb) (h : t.PendingSyn) :
    (abort t).1.PendingSyn := by
  unfold abort
  split <;> first | exact h | exact reject_pendingSyn t

theorem consume_pendingSyn (t : Tcb) (count : Nat) (h : t.PendingSyn) :
    (consume t count).1.PendingSyn := by
  unfold consume
  dsimp only
  repeat' (first | exact h | split)

theorem deliver_pendingSyn (t : Tcb) (h : t.PendingSyn) :
    (deliver t).1.PendingSyn := by
  unfold deliver
  repeat' (first | exact h | split)

theorem zeroWindowProbe_pendingSyn (t : Tcb) (h : t.PendingSyn) :
    (zeroWindowProbe t).1.PendingSyn := by
  unfold zeroWindowProbe
  split <;> exact h

theorem sendKeepAlive_pendingSyn (t : Tcb) (c : Choice) (h : t.PendingSyn) :
    (sendKeepAlive t c).1.PendingSyn := by
  unfold sendKeepAlive
  split
  · exact flush_pendingSyn t .closed
  · exact h

theorem poll_pendingSyn (t : Tcb) (c : Choice) (h : t.PendingSyn) :
    (poll t c).1.PendingSyn := by
  unfold poll
  by_cases h0 : t.state = .pending ∧ due t.now t.pendingUntil = true
  · simp only [h0, and_self, ↓reduceIte]
    exact flush_pendingSyn t .closed
  simp only [h0, ↓reduceIte]
  by_cases h1 : due t.now t.applicationDeadline = true
  · simp only [h1, ↓reduceIte]
    exact flush_pendingSyn t .closed
  simp only [h1, Bool.false_eq_true, ↓reduceIte]
  by_cases h2 : failureReady t = true ∧ due t.now t.userDeadline = true
  · simp only [h2, and_self, ↓reduceIte]
    exact flush_pendingSyn t .closed
  simp only [h2, ↓reduceIte]
  by_cases h3 : t.state = .timeWait ∧ due t.now t.timeWaitUntil = true
  · simp only [h3, and_self, ↓reduceIte]
    exact flush_pendingSyn t .closed
  simp only [h3, ↓reduceIte]
  by_cases h4 : due t.now t.retransmitAt = true ∧ t.sndUna < t.sndNext
  · simp only [h4, and_self, ↓reduceIte]
    exact retransmitHead_pendingSyn _ h
  simp only [h4, ↓reduceIte]
  repeat' (first
    | exact h
    | exact zeroWindowProbe_pendingSyn t h
    | exact sendKeepAlive_pendingSyn t c h
    | exact dispatch_pendingSyn _ c _ h
    | split)

theorem receiveIcmp_pendingSyn (t : Tcb) (e : IcmpError) (h : t.PendingSyn) :
    (receiveIcmp t e).1.PendingSyn := by
  unfold receiveIcmp
  dsimp only
  repeat' (first | exact h | exact flush_pendingSyn t .closed | split)

theorem finishEffects_pendingSyn (before t : Tcb) (effects : List Effect)
    (h : t.PendingSyn) : (finishEffects before t effects).1.PendingSyn := by
  unfold finishEffects
  dsimp only
  apply foldl_keeps (fun acc : Tcb × List Effect => acc.1.PendingSyn)
  · intro acc effect kept
    cases effect <;> exact kept
  · exact h

theorem finalize_pendingSyn (before : Tcb) (c : Choice) (refresh : Bool) (after : Tcb)
    (effects : List Effect) (h : after.PendingSyn) :
    (finalize before c refresh after effects).1.PendingSyn := by
  unfold finalize
  dsimp only
  exact finishEffects_pendingSyn before _ _ h

theorem stepCore_pendingSyn (t : Tcb) (c : Choice) (e : Event) (h : t.PendingSyn) :
    (stepCore t c e).1.PendingSyn := by
  cases e with
  | segment a iss =>
    dsimp only [stepCore]
    split
    · apply holdAcks_pendingSyn
      apply Tcb.PendingSyn.congr (t := (receiveSegment _ c a.segment iss a.ce).1) ?_ rfl rfl
      apply receiveSegment_pendingSyn
      apply updatePath_pendingSyn
      split <;> exact h
    · exact holdAcks_pendingSyn _ _ h
  | probePath mtu =>
    dsimp only [stepCore]
    by_cases allowed : (if t.ipv6 then 1280 else 68) ≤ mtu ∧
        mtu ≤ (if t.ipv6 then 65575 else 65535)
    · simp only [allowed]
      exact (dispatch_pendingSyn _ c _ (updatePath_pendingSyn t mtu h)).congr rfl rfl
    · simp only [allowed, ↓reduceIte]
      exact h
  | _ =>
    dsimp only [stepCore, quiet]
    repeat' (first
      | exact h
      | exact flush_pendingSyn t .closed
      | solve | simp_all [Tcb.PendingSyn]
      | with_reducible apply startSyn_pendingSyn
      | with_reducible apply receiveSegment_pendingSyn
      | with_reducible apply sendFin_pendingSyn
      | with_reducible apply abort_pendingSyn
      | with_reducible apply consume_pendingSyn
      | with_reducible apply deliver_pendingSyn
      | with_reducible apply dispatch_pendingSyn
      | with_reducible apply poll_pendingSyn
      | with_reducible apply receiveIcmp_pendingSyn
      | split)

theorem advance_pendingSyn (t : Tcb) (time : Tick) (h : t.PendingSyn) :
    (advance t time).PendingSyn := h

theorem step_pendingSyn (t : Tcb) (c : Choice) (time : Tick) (e : Event)
    (h : t.PendingSyn) : (step t c time e).1.PendingSyn := by
  unfold step
  dsimp only
  apply finalize_pendingSyn
  split
  · exact advance_pendingSyn t time h
  · exact stepCore_pendingSyn _ c e (advance_pendingSyn t time h)

theorem initial_pendingSyn (config : Tcb) (recovery : Bool) :
    (initial config recovery).PendingSyn := by
  simp [Tcb.PendingSyn, initial]

#print axioms stepCore_pendingSyn
#print axioms step_pendingSyn
#print axioms initial_pendingSyn

end TcpSpec
