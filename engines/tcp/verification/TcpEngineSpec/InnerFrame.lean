import TcpEngineSpec.Inner

namespace TcpSpec

namespace InnerFrame

set_option autoImplicit false
set_option pp.structureInstances false

private theorem frame_ite {t : Tcb} {p : Prop} [Decidable p] {u v : Tcb}
    (hu : t.Frame u) (hv : t.Frame v) : t.Frame (if p then u else v) := by
  split
  · exact hu
  · exact hv

private theorem frameIte {β : Type} {t : Tcb} {p : Prop} [Decidable p]
    {u v : Tcb × β} (hu : t.Frame u.1) (hv : t.Frame v.1) :
    t.Frame (if p then u else v).1 := by
  split
  · exact hu
  · exact hv

theorem updateRecent_frame (t : Tcb) (p : Segment) : t.Frame (updateRecent t p) := by
  unfold updateRecent
  repeat' (first | exact ⟨rfl, rfl⟩ | split)

theorem flush_frame (t : Tcb) (state : State) : t.Frame (flush t state) := ⟨rfl, rfl⟩

theorem returnToListen_frame (t : Tcb) : t.Frame (returnToListen t) := ⟨rfl, rfl⟩

theorem enterTimeWait_frame (t : Tcb) : t.Frame (enterTimeWait t) := ⟨rfl, rfl⟩

theorem startSyn_frame (t : Tcb) (iss : Int) (passive : Bool) :
    t.Frame (startSyn t iss passive).1 := ⟨rfl, rfl⟩

theorem negotiate_frame (t : Tcb) (c : Choice) (p : Segment) :
    t.Frame (negotiate t c p) := ⟨rfl, rfl⟩

theorem receiveText_frame (t : Tcb) (p : Segment) : t.Frame (receiveText t p).1 := by
  unfold receiveText
  dsimp only
  repeat' (first | exact ⟨rfl, rfl⟩ | split)

theorem settleFin_frame (t : Tcb) : t.Frame (settleFin t) := by
  unfold settleFin
  exact frame_ite (enterTimeWait_frame t) (Tcb.Frame.refl t)

theorem takeFin_frame (t : Tcb) : t.Frame (takeFin t) := by
  unfold takeFin
  exact settleFin_frame _

theorem receiveFin_frame (t : Tcb) (p : Segment) : t.Frame (receiveFin t p).1 := by
  unfold receiveFin
  dsimp only
  exact frameIte (frameIte (takeFin_frame t) (takeFin_frame t))
    (frameIte (Tcb.Frame.refl t) (frameIte (enterTimeWait_frame t)
      (frameIte (Tcb.Frame.refl t) (Tcb.Frame.refl t))))

theorem receiveUrgent_frame (t : Tcb) (p : Segment) : t.Frame (receiveUrgent t p).1 := by
  unfold receiveUrgent
  split
  · exact ⟨rfl, rfl⟩
  · dsimp only
    split
    · exact ⟨rfl, rfl⟩
    · split <;> exact ⟨rfl, rfl⟩

theorem receiveData_frame (t : Tcb) (p : Segment) : t.Frame (receiveData t p).1 := by
  unfold receiveData
  dsimp only
  refine Tcb.Frame.trans ?_ ((receiveText_frame _ p).trans (receiveFin_frame _ p))
  exact frame_ite (receiveUrgent_frame t p) (receiveUrgent_frame t p)

theorem acknowledge_frame (t : Tcb) (c : Choice) (need : AckNeed) :
    t.Frame (acknowledge t c need).1 := by
  unfold acknowledge
  repeat' (first | exact ⟨rfl, rfl⟩ | split)

theorem challenge_frame (t : Tcb) : t.Frame (challenge t).1 := by
  unfold challenge
  dsimp only
  exact frameIte ⟨rfl, rfl⟩ ⟨rfl, rfl⟩

theorem takeTimestampSample_frame (t : Tcb) (p : Segment) (ack : Int) :
    t.Frame (takeTimestampSample t p ack) := by
  unfold takeTimestampSample takeSample
  dsimp only
  repeat' (first | exact ⟨rfl, rfl⟩ | split)

theorem retransmitHead_frame (t : Tcb) : t.Frame (retransmitHead t).1 := by
  unfold retransmitHead
  dsimp only
  repeat' (first | exact ⟨rfl, rfl⟩ | split)

theorem ackAdvance_frame (t : Tcb) (c : Choice) (p : Segment) (ack : Int) :
    t.Frame (ackAdvance t c p ack) := by
  unfold ackAdvance
  dsimp only
  split
  · exact takeTimestampSample_frame t p ack
  · exact ⟨rfl, rfl⟩

theorem ackWindow_frame (t : Tcb) (p : Segment) (ack : Int) (u : Tcb) :
    u.Frame (ackWindow t p ack u) := by
  unfold ackWindow
  split <;> exact ⟨rfl, rfl⟩

theorem ackFin_frame (t : Tcb) (ack : Int) (u : Tcb) : u.Frame (ackFin t ack u) := by
  unfold ackFin
  split
  · split
    · exact ⟨rfl, rfl⟩
    · exact enterTimeWait_frame u
    · exact flush_frame u .closed
    · exact Tcb.Frame.refl u
  · exact Tcb.Frame.refl u

theorem reactEcn_frame (before after : Tcb) (p : Segment) :
    after.Frame (reactEcn before after p) := by
  unfold reactEcn
  dsimp only
  repeat' (first | exact ⟨rfl, rfl⟩ | split)

theorem sendFin_frame (t : Tcb) : t.Frame (sendFin t).1 := by
  unfold sendFin
  split <;> exact ⟨rfl, rfl⟩

theorem dispatch_frame (t : Tcb) (c : Choice) (count : Nat) :
    t.Frame (dispatch t c count).1 := by
  unfold dispatch
  dsimp only
  split <;> exact sendFin_frame _

theorem receiveAck_frame (t : Tcb) (c : Choice) (p : Segment) (ack : Int) :
    t.Frame (receiveAck t c p ack).1 := by
  have u : t.Frame (ackFin t ack (ackWindow t p ack (reactEcn t (ackAdvance t c p ack) p))) :=
    (((ackAdvance_frame t c p ack).trans (reactEcn_frame t _ p)).trans
      (ackWindow_frame t p ack _)).trans (ackFin_frame t ack _)
  unfold receiveAck
  dsimp only
  refine frameIte ?_ ?_
  · refine Tcb.Frame.trans ?_ (dispatch_frame _ c _)
    exact frameIte (u.trans (retransmitHead_frame _)) u
  · exact frameIte (u.trans (retransmitHead_frame _)) u

theorem finishHandshake_frame (t : Tcb) (c : Choice) : t.Frame (finishHandshake t c) := by
  unfold finishHandshake
  split <;> exact ⟨rfl, rfl⟩

theorem receiveReset_frame (t : Tcb) : t.Frame (receiveReset t).1 := by
  unfold receiveReset
  exact frameIte (returnToListen_frame t) (frameIte (flush_frame t .closed)
    (frameIte (flush_frame t .closed) (frameIte (flush_frame t .closed) (flush_frame t .closed))))

theorem ackStart_frame (t : Tcb) (c : Choice) (ack : Int) : t.Frame (ackStart t c ack) := by
  unfold ackStart
  dsimp only
  have initial : t.Frame (if t.state = .synReceived then
      { t with state := if t.closeQueued then .finWaitOne else .established } else t) :=
    frame_ite ⟨rfl, rfl⟩ (Tcb.Frame.refl t)
  exact frame_ite (initial.trans (finishHandshake_frame _ c)) initial

theorem retainedData_frame (t : Tcb) (ack : Int) (u : Tcb) :
    u.Frame (retainedData t ack u).1 := by
  unfold retainedData
  split
  · cases t.retainedSyn with
    | none => exact Tcb.Frame.refl u
    | some syn => exact receiveData_frame { u with retainedSyn := none } syn
  · exact Tcb.Frame.refl u

theorem completeAck_frame (t : Tcb) (c : Choice) (p : Segment) (ack : Int) :
    t.Frame (completeAck t c p ack).1 := by
  unfold completeAck
  dsimp only
  refine Tcb.Frame.trans ?_ (acknowledge_frame _ c _)
  refine Tcb.Frame.trans ?_ (receiveData_frame _ p)
  refine Tcb.Frame.trans ?_ (retainedData_frame t ack _)
  refine Tcb.Frame.trans ?_ (receiveAck_frame _ c p ack)
  exact frame_ite (ackStart_frame t c ack) (ackStart_frame t c ack)

theorem receiveAccepted_frame (t : Tcb) (c : Choice) (p : Segment) :
    t.Frame (receiveAccepted t c p).1 := by
  unfold receiveAccepted
  repeat' (first | exact Tcb.Frame.refl t | exact completeAck_frame t c p _ | split)

theorem receiveSynchronized_frame (t : Tcb) (c : Choice) (p : Segment) (ce : Bool) :
    t.Frame (receiveSynchronized t c p ce).1 := by
  have accepted : ∀ u : Tcb, t.Frame u → t.Frame (receiveAccepted u c (trimSyn t p)).1 :=
    fun u h => h.trans (receiveAccepted_frame u c _)
  unfold receiveSynchronized
  dsimp only
  refine frameIte (Tcb.Frame.refl t) (frameIte (Tcb.Frame.refl t) (frameIte ?_ (frameIte
    (challenge_frame t) (frameIte ((updateRecent_frame t p).trans (enterTimeWait_frame _))
    (frameIte (Tcb.Frame.refl t) (frameIte (returnToListen_frame t) ?_))))))
  · exact frameIte (receiveReset_frame t) (frameIte (challenge_frame t) (Tcb.Frame.refl t))
  · apply accepted
    exact frame_ite (updateRecent_frame t p) (updateRecent_frame t p)

theorem reject_frame (t : Tcb) : t.Frame (reject t).1 := flush_frame t .closed

theorem abort_frame (t : Tcb) : t.Frame (abort t).1 := by
  unfold abort
  split
  · exact Tcb.Frame.refl t
  · exact reject_frame t
  all_goals exact flush_frame t .closed

theorem receiveSegment_frame (t : Tcb) (c : Choice) (p : Segment) (iss : Int) (ce : Bool) :
    t.Frame (receiveSegment t c p iss ce).1 := by
  unfold receiveSegment
  dsimp only
  refine frameIte (frameIte ?_ (Tcb.Frame.refl t)) ?_
  · exact ((flush_frame t .listen).trans (negotiate_frame _ c p)).trans (startSyn_frame _ iss true)
  · split
    · exact Tcb.Frame.refl t
    · exact Tcb.Frame.refl t
    · refine frameIte (Tcb.Frame.refl t) (frameIte (Tcb.Frame.refl t) (frameIte ?_ (Tcb.Frame.refl t)))
      exact (negotiate_frame t c p).trans (startSyn_frame _ iss true)
    · refine frameIte (Tcb.Frame.refl t) (frameIte (frameIte (flush_frame t .closed) (Tcb.Frame.refl t))
        (frameIte ?_ (Tcb.Frame.refl t)))
      split
      · exact (negotiate_frame t c p).trans (retransmitHead_frame _)
      · refine frameIte ?_ (Tcb.Frame.refl t)
        refine Tcb.Frame.trans ?_ (receiveData_frame _ p)
        refine Tcb.Frame.trans ?_ (finishHandshake_frame _ c)
        exact (negotiate_frame t c p).trans (takeTimestampSample_frame _ p _)
    all_goals exact receiveSynchronized_frame t c p ce

theorem deliver_frame (t : Tcb) : t.Frame (deliver t).1 := by
  unfold deliver
  dsimp only
  repeat' (first | exact ⟨rfl, rfl⟩ | split)

theorem zeroWindowProbe_frame (t : Tcb) : t.Frame (zeroWindowProbe t).1 := by
  unfold zeroWindowProbe
  split <;> exact ⟨rfl, rfl⟩

theorem sendKeepAlive_frame (t : Tcb) (c : Choice) : t.Frame (sendKeepAlive t c).1 := by
  unfold sendKeepAlive
  split
  · exact flush_frame t .closed
  · exact ⟨rfl, rfl⟩

theorem poll_frame (t : Tcb) (c : Choice) : t.Frame (poll t c).1 := by
  unfold poll
  by_cases h0 : t.state = .pending ∧ due t.now t.pendingUntil = true
  · simp only [h0, and_self, ↓reduceIte]
    exact flush_frame t .closed
  simp only [h0, ↓reduceIte]
  by_cases h1 : due t.now t.applicationDeadline = true
  · simp only [h1, ↓reduceIte]
    exact flush_frame t .closed
  simp only [h1, Bool.false_eq_true, ↓reduceIte]
  by_cases h2 : failureReady t = true ∧ due t.now t.userDeadline = true
  · simp only [h2, and_self, ↓reduceIte]
    exact flush_frame t .closed
  simp only [h2, ↓reduceIte]
  by_cases h3 : t.state = .timeWait ∧ due t.now t.timeWaitUntil = true
  · simp only [h3, and_self, ↓reduceIte]
    exact flush_frame t .closed
  simp only [h3, ↓reduceIte]
  by_cases h4 : due t.now t.retransmitAt = true ∧ t.sndUna < t.sndNext
  · simp only [h4, and_self, ↓reduceIte]
    exact retransmitHead_frame _
  simp only [h4, ↓reduceIte]
  repeat' (first
    | exact Tcb.Frame.refl t
    | exact zeroWindowProbe_frame t
    | exact dispatch_frame _ c _
    | exact sendKeepAlive_frame t c
    | split)

theorem receiveIcmp_frame (t : Tcb) (e : IcmpError) : t.Frame (receiveIcmp t e).1 := by
  unfold receiveIcmp
  dsimp only
  exact frameIte (Tcb.Frame.refl t) (frameIte (Tcb.Frame.refl t)
    (frameIte (Tcb.Frame.refl t) (frameIte (flush_frame t .closed) (Tcb.Frame.refl t))))

theorem updatePath_frame (t : Tcb) (mtu : Nat) : t.Frame (updatePath t mtu) := ⟨rfl, rfl⟩

theorem holdAcks_frame (more : Bool) (r : Tcb × List Effect × Bool) :
    r.1.Frame (holdAcks more r).1 := by
  unfold holdAcks
  split <;> exact ⟨rfl, rfl⟩

theorem finishEffects_frame (before t : Tcb) (effects : List Effect) :
    t.Frame (finishEffects before t effects).1 := by
  unfold finishEffects
  dsimp only
  apply foldl_keeps (fun acc : Tcb × List Effect => t.Frame acc.1)
  · intro acc effect kept
    cases effect <;> exact kept
  · exact Tcb.Frame.refl t

theorem finalize_frame (before : Tcb) (c : Choice) (refresh : Bool) (after : Tcb)
    (effects : List Effect) : after.Frame (finalize before c refresh after effects).1 := by
  unfold finalize
  dsimp only
  exact finishEffects_frame before _ _

#print axioms updateRecent_frame
#print axioms flush_frame
#print axioms returnToListen_frame
#print axioms enterTimeWait_frame
#print axioms startSyn_frame
#print axioms negotiate_frame
#print axioms receiveText_frame
#print axioms settleFin_frame
#print axioms takeFin_frame
#print axioms receiveFin_frame
#print axioms receiveUrgent_frame
#print axioms receiveData_frame
#print axioms acknowledge_frame
#print axioms challenge_frame
#print axioms takeTimestampSample_frame
#print axioms retransmitHead_frame
#print axioms ackAdvance_frame
#print axioms ackWindow_frame
#print axioms ackFin_frame
#print axioms reactEcn_frame
#print axioms sendFin_frame
#print axioms dispatch_frame
#print axioms receiveAck_frame
#print axioms finishHandshake_frame
#print axioms receiveReset_frame
#print axioms ackStart_frame
#print axioms retainedData_frame
#print axioms completeAck_frame
#print axioms receiveAccepted_frame
#print axioms receiveSynchronized_frame
#print axioms reject_frame
#print axioms abort_frame
#print axioms receiveSegment_frame
#print axioms deliver_frame
#print axioms zeroWindowProbe_frame
#print axioms sendKeepAlive_frame
#print axioms poll_frame
#print axioms receiveIcmp_frame
#print axioms updatePath_frame
#print axioms holdAcks_frame
#print axioms finishEffects_frame
#print axioms finalize_frame

end InnerFrame

end TcpSpec
