import TcpEngineSpec.Capacity

namespace TcpSpec

set_option autoImplicit false
set_option pp.structureInstances false

theorem newAck_duplicateAcks (t : Congestion) (c : Choice) (counting : Bool) (bytes : Nat) :
    (newAck t c counting bytes).duplicateAcks ≤ t.duplicateAcks := by
  unfold newAck
  try dsimp only
  repeat' (first | exact Nat.zero_le _ | exact Nat.le_refl _ | split)

theorem duplicateAck_duplicateAcks (t : Congestion) (c : Choice) (flight : Nat) (limited : Bool) :
    (duplicateAck t c flight limited).duplicateAcks = t.duplicateAcks + 1 := by
  unfold duplicateAck
  try dsimp only
  repeat' (first | rfl | split)

theorem updateRecent_duplicateAcks (t : Tcb) (p : Segment) :
    (updateRecent t p).congestion.duplicateAcks = t.congestion.duplicateAcks := by
  unfold updateRecent
  repeat' (first | rfl | split)

theorem flush_duplicateAcks (t : Tcb) (state : State) :
    (flush t state).congestion.duplicateAcks = t.congestion.duplicateAcks := rfl

theorem returnToListen_duplicateAcks (t : Tcb) :
    (returnToListen t).congestion.duplicateAcks = t.congestion.duplicateAcks := rfl

theorem enterTimeWait_duplicateAcks (t : Tcb) :
    (enterTimeWait t).congestion.duplicateAcks = t.congestion.duplicateAcks := rfl

theorem startSyn_duplicateAcks (t : Tcb) (iss : Int) (passive : Bool) :
    (startSyn t iss passive).1.congestion.duplicateAcks = 0 := rfl

theorem negotiate_duplicateAcks (t : Tcb) (c : Choice) (p : Segment) :
    (negotiate t c p).congestion.duplicateAcks = t.congestion.duplicateAcks := rfl

theorem receiveText_duplicateAcks (t : Tcb) (p : Segment) :
    (receiveText t p).1.congestion.duplicateAcks = t.congestion.duplicateAcks := by
  unfold receiveText
  repeat' (first | rfl | split)

theorem settleFin_duplicateAcks (t : Tcb) :
    (settleFin t).congestion.duplicateAcks = t.congestion.duplicateAcks := by
  unfold settleFin
  split <;> rfl

theorem takeFin_duplicateAcks (t : Tcb) :
    (takeFin t).congestion.duplicateAcks = t.congestion.duplicateAcks := by
  unfold takeFin
  rw [settleFin_duplicateAcks]

theorem receiveFin_duplicateAcks (t : Tcb) (p : Segment) :
    (receiveFin t p).1.congestion.duplicateAcks = t.congestion.duplicateAcks := by
  unfold receiveFin
  try dsimp only
  repeat' (first | rfl | exact takeFin_duplicateAcks _ | split)

theorem receiveUrgent_duplicateAcks (t : Tcb) (p : Segment) :
    (receiveUrgent t p).1.congestion.duplicateAcks = t.congestion.duplicateAcks := by
  unfold receiveUrgent
  repeat' (first | rfl | dsimp only | split)

theorem receiveData_duplicateAcks (t : Tcb) (p : Segment) :
    (receiveData t p).1.congestion.duplicateAcks = t.congestion.duplicateAcks := by
  unfold receiveData
  try dsimp only
  rw [receiveFin_duplicateAcks, receiveText_duplicateAcks]
  repeat' (first | exact receiveUrgent_duplicateAcks t p | split)

theorem acknowledge_duplicateAcks (t : Tcb) (c : Choice) (need : AckNeed) :
    (acknowledge t c need).1.congestion.duplicateAcks = t.congestion.duplicateAcks := by
  cases need <;> unfold acknowledge
  all_goals repeat' (first | rfl | split)

theorem challenge_duplicateAcks (t : Tcb) :
    (challenge t).1.congestion.duplicateAcks = t.congestion.duplicateAcks := by
  unfold challenge
  dsimp only
  repeat' (first | rfl | split)

theorem takeTimestampSample_duplicateAcks (t : Tcb) (p : Segment) (ack : Int) :
    (takeTimestampSample t p ack).congestion.duplicateAcks = t.congestion.duplicateAcks := by
  unfold takeTimestampSample takeSample
  repeat' (first | rfl | dsimp only | split)

theorem retransmitHead_duplicateAcks (t : Tcb) :
    (retransmitHead t).1.congestion.duplicateAcks = t.congestion.duplicateAcks := by
  unfold retransmitHead
  try dsimp only
  repeat' (first | rfl | split)

theorem ackAdvance_duplicateAcks (t : Tcb) (c : Choice) (p : Segment) (ack : Int) :
    (ackAdvance t c p ack).congestion.duplicateAcks ≤ t.congestion.duplicateAcks + 1 := by
  unfold ackAdvance
  try dsimp only
  repeat' (first
    | exact (newAck_duplicateAcks t.congestion c t.byteCounting _).trans (Nat.le_succ _)
    | exact le_of_eq (duplicateAck_duplicateAcks t.congestion c _ _)
    | exact Nat.le_succ _
    | split)

theorem ackWindow_duplicateAcks (t : Tcb) (p : Segment) (ack : Int) (u : Tcb) :
    (ackWindow t p ack u).congestion.duplicateAcks = u.congestion.duplicateAcks := by
  unfold ackWindow
  split <;> rfl

theorem ackFin_duplicateAcks (t : Tcb) (ack : Int) (u : Tcb) :
    (ackFin t ack u).congestion.duplicateAcks = u.congestion.duplicateAcks := by
  unfold ackFin
  repeat' (first | rfl | split)

theorem reactEcn_duplicateAcks (t u : Tcb) (p : Segment) :
    (reactEcn t u p).congestion.duplicateAcks = u.congestion.duplicateAcks := by
  unfold reactEcn
  try dsimp only
  repeat' (first | rfl | split)

theorem sendFin_duplicateAcks (t : Tcb) :
    (sendFin t).1.congestion.duplicateAcks = t.congestion.duplicateAcks := by
  unfold sendFin
  split <;> rfl

theorem idleRestart_duplicateAcks (t : Congestion) (c : Choice) (idle rto : Tick) :
    (idleRestart t c idle rto).duplicateAcks = t.duplicateAcks := by
  unfold idleRestart
  split <;> rfl

theorem dispatch_duplicateAcks (t : Tcb) (c : Choice) (count : Nat) :
    (dispatch t c count).1.congestion.duplicateAcks = t.congestion.duplicateAcks := by
  unfold dispatch
  try dsimp only
  split
  · rw [sendFin_duplicateAcks]
    exact idleRestart_duplicateAcks t.congestion c _ _
  · exact sendFin_duplicateAcks t

theorem receiveAck_duplicateAcks (t : Tcb) (c : Choice) (p : Segment) (ack : Int) :
    (receiveAck t c p ack).1.congestion.duplicateAcks ≤ t.congestion.duplicateAcks + 1 := by
  have bound := ackAdvance_duplicateAcks t c p ack
  unfold receiveAck
  try dsimp only
  split
  · rw [dispatch_duplicateAcks]
    split <;> dsimp only
    · rw [retransmitHead_duplicateAcks, ackFin_duplicateAcks, ackWindow_duplicateAcks,
        reactEcn_duplicateAcks]
      exact bound
    · rw [ackFin_duplicateAcks, ackWindow_duplicateAcks, reactEcn_duplicateAcks]
      exact bound
  · split <;> dsimp only
    · rw [retransmitHead_duplicateAcks, ackFin_duplicateAcks, ackWindow_duplicateAcks,
        reactEcn_duplicateAcks]
      exact bound
    · rw [ackFin_duplicateAcks, ackWindow_duplicateAcks, reactEcn_duplicateAcks]
      exact bound

theorem finishHandshake_duplicateAcks (t : Tcb) (c : Choice) :
    (finishHandshake t c).congestion.duplicateAcks = t.congestion.duplicateAcks := by
  unfold finishHandshake
  split <;> rfl

theorem receiveReset_duplicateAcks (t : Tcb) :
    (receiveReset t).1.congestion.duplicateAcks = t.congestion.duplicateAcks := by
  unfold receiveReset
  repeat' (first | rfl | split)

theorem ackStart_duplicateAcks (t : Tcb) (c : Choice) (ack : Int) :
    (ackStart t c ack).congestion.duplicateAcks = t.congestion.duplicateAcks := by
  unfold ackStart
  try dsimp only
  split
  · rw [finishHandshake_duplicateAcks]
    split <;> rfl
  · split <;> rfl

theorem retainedData_duplicateAcks (t : Tcb) (ack : Int) (u : Tcb) :
    (retainedData t ack u).1.congestion.duplicateAcks = u.congestion.duplicateAcks := by
  unfold retainedData
  split
  · split
    · rfl
    · exact receiveData_duplicateAcks _ _
  · rfl

theorem completeAck_duplicateAcks (t : Tcb) (c : Choice) (p : Segment) (ack : Int) :
    (completeAck t c p ack).1.congestion.duplicateAcks ≤ t.congestion.duplicateAcks + 1 := by
  unfold completeAck
  try dsimp only
  rw [acknowledge_duplicateAcks, receiveData_duplicateAcks, retainedData_duplicateAcks]
  refine (receiveAck_duplicateAcks _ c p ack).trans ?_
  split <;> (try dsimp only) <;> rw [ackStart_duplicateAcks]

theorem receiveAccepted_duplicateAcks (t : Tcb) (c : Choice) (p : Segment) :
    (receiveAccepted t c p).1.congestion.duplicateAcks ≤ t.congestion.duplicateAcks + 1 := by
  unfold receiveAccepted
  repeat' (first | exact Nat.le_succ _ | exact completeAck_duplicateAcks t c p _ | split)

theorem receiveSynchronized_duplicateAcks (t : Tcb) (c : Choice) (p : Segment) (ce : Bool) :
    (receiveSynchronized t c p ce).1.congestion.duplicateAcks ≤ t.congestion.duplicateAcks + 1 := by
  have accepted : ∀ u : Tcb, u.congestion.duplicateAcks = t.congestion.duplicateAcks →
      (receiveAccepted u c (trimSyn t p)).1.congestion.duplicateAcks ≤
        t.congestion.duplicateAcks + 1 := by
    intro u same
    rw [← same]
    exact receiveAccepted_duplicateAcks u c _
  unfold receiveSynchronized quiet
  try dsimp only
  repeat' (first
    | exact Nat.le_succ _
    | exact (receiveReset_duplicateAcks t).le.trans (Nat.le_succ _)
    | exact (challenge_duplicateAcks t).le.trans (Nat.le_succ _)
    | exact (updateRecent_duplicateAcks t p).le.trans (Nat.le_succ _)
    | apply accepted; exact updateRecent_duplicateAcks t p
    | split)

theorem reject_duplicateAcks (t : Tcb) :
    (reject t).1.congestion.duplicateAcks = t.congestion.duplicateAcks := rfl

theorem abort_duplicateAcks (t : Tcb) :
    (abort t).1.congestion.duplicateAcks = t.congestion.duplicateAcks := by
  unfold abort
  split <;> rfl

theorem receiveSegment_duplicateAcks (t : Tcb) (c : Choice) (p : Segment) (iss : Int) (ce : Bool) :
    (receiveSegment t c p iss ce).1.congestion.duplicateAcks ≤ t.congestion.duplicateAcks + 1 := by
  unfold receiveSegment quiet
  try dsimp only
  repeat' (first
    | exact Nat.le_succ _
    | exact Nat.zero_le _
    | exact receiveSynchronized_duplicateAcks t c p ce
    | (rw [retransmitHead_duplicateAcks]; exact Nat.le_succ _)
    | (rw [receiveData_duplicateAcks, finishHandshake_duplicateAcks,
        takeTimestampSample_duplicateAcks]; exact Nat.le_succ _)
    | split)

theorem consume_duplicateAcks (t : Tcb) (count : Nat) :
    (consume t count).1.congestion.duplicateAcks = t.congestion.duplicateAcks := by
  unfold consume
  try dsimp only
  repeat' (first | rfl | split)

theorem deliver_duplicateAcks (t : Tcb) :
    (deliver t).1.congestion.duplicateAcks = t.congestion.duplicateAcks := by
  unfold deliver
  try dsimp only
  repeat' (first | rfl | split)

theorem zeroWindowProbe_duplicateAcks (t : Tcb) :
    (zeroWindowProbe t).1.congestion.duplicateAcks = t.congestion.duplicateAcks := by
  unfold zeroWindowProbe
  split <;> rfl

theorem sendKeepAlive_duplicateAcks (t : Tcb) (c : Choice) :
    (sendKeepAlive t c).1.congestion.duplicateAcks = t.congestion.duplicateAcks := by
  unfold sendKeepAlive
  split <;> rfl

theorem poll_duplicateAcks (t : Tcb) (c : Choice) :
    (poll t c).1.congestion.duplicateAcks ≤ t.congestion.duplicateAcks := by
  unfold poll
  by_cases h0 : t.state = .pending ∧ due t.now t.pendingUntil = true
  · simp only [h0, and_self, ↓reduceIte]
    exact Nat.le_refl _
  simp only [h0, ↓reduceIte]
  by_cases h1 : due t.now t.applicationDeadline = true
  · simp only [h1, ↓reduceIte]
    exact Nat.le_refl _
  simp only [h1, Bool.false_eq_true, ↓reduceIte]
  by_cases h2 : failureReady t = true ∧ due t.now t.userDeadline = true
  · simp only [h2, and_self, ↓reduceIte]
    exact Nat.le_refl _
  simp only [h2, ↓reduceIte]
  by_cases h3 : t.state = .timeWait ∧ due t.now t.timeWaitUntil = true
  · simp only [h3, and_self, ↓reduceIte]
    exact Nat.le_refl _
  simp only [h3, ↓reduceIte]
  by_cases h4 : due t.now t.retransmitAt = true ∧ t.sndUna < t.sndNext
  · simp only [h4, and_self, ↓reduceIte]
    rw [retransmitHead_duplicateAcks]
    exact Nat.zero_le _
  simp only [h4, ↓reduceIte]
  repeat' (first
    | exact Nat.le_refl _
    | exact (zeroWindowProbe_duplicateAcks t).le
    | exact (sendKeepAlive_duplicateAcks t c).le
    | (rw [dispatch_duplicateAcks]; exact (idleRestart_duplicateAcks t.congestion c _ _).le)
    | split)

theorem receiveIcmp_duplicateAcks (t : Tcb) (e : IcmpError) :
    (receiveIcmp t e).1.congestion.duplicateAcks = t.congestion.duplicateAcks := by
  unfold receiveIcmp
  try dsimp only
  repeat' (first | rfl | split)

theorem updatePath_duplicateAcks (t : Tcb) (mtu : Nat) :
    (updatePath t mtu).congestion.duplicateAcks = t.congestion.duplicateAcks := rfl

theorem holdAcks_duplicateAcks (more : Bool) (r : Tcb × List Effect × Bool) :
    (holdAcks more r).1.congestion.duplicateAcks = r.1.congestion.duplicateAcks := by
  unfold holdAcks
  split <;> rfl

theorem finishEffects_duplicateAcks (before t : Tcb) (effects : List Effect) :
    (finishEffects before t effects).1.congestion.duplicateAcks = t.congestion.duplicateAcks := by
  unfold finishEffects
  try dsimp only
  apply foldl_keeps (fun acc : Tcb × List Effect =>
    acc.1.congestion.duplicateAcks = t.congestion.duplicateAcks)
  · intro acc effect kept
    cases effect <;> exact kept
  · rfl

theorem finalize_duplicateAcks (before : Tcb) (c : Choice) (refresh : Bool) (after : Tcb)
    (effects : List Effect) :
    (finalize before c refresh after effects).1.congestion.duplicateAcks =
      after.congestion.duplicateAcks := by
  unfold finalize
  try dsimp only
  exact finishEffects_duplicateAcks before _ _

theorem stepCore_duplicateAcks (t : Tcb) (c : Choice) (ev : Event) :
    (stepCore t c ev).1.congestion.duplicateAcks ≤ t.congestion.duplicateAcks + 1 := by
  cases ev
  case accept iss =>
    simp only [stepCore]
    split
    · split
      · exact receiveSegment_duplicateAcks _ c _ iss false
      · exact Nat.le_succ _
    · exact Nat.le_succ _
  case segment a iss =>
    simp only [stepCore]
    split
    · rw [holdAcks_duplicateAcks]
      let routed : Tcb := if !t.routeFromUser && (a.returnRoute.isSome || t.state == .listen)
        then { t with sourceRoute := a.returnRoute } else t
      change (receiveSegment (updatePath routed routed.pathMtu) c a.segment iss a.ce).1.congestion.duplicateAcks ≤ _
      have bound := receiveSegment_duplicateAcks (updatePath routed routed.pathMtu)
        c a.segment iss a.ce
      rw [updatePath_duplicateAcks] at bound
      have same : routed.congestion.duplicateAcks = t.congestion.duplicateAcks := by
        unfold routed
        split <;> rfl
      rw [same] at bound
      exact bound
    · rw [holdAcks_duplicateAcks]
      exact Nat.le_succ _
  case poll =>
    exact (poll_duplicateAcks t c).trans (Nat.le_succ _)
  all_goals simp only [stepCore, quiet, holdAcks_duplicateAcks,
    dispatch_duplicateAcks, abort_duplicateAcks,
    consume_duplicateAcks, deliver_duplicateAcks, receiveIcmp_duplicateAcks,
    updatePath_duplicateAcks, flush_duplicateAcks]
  all_goals repeat' (first
    | exact Nat.le_succ _
    | exact Nat.zero_le _
    | exact (abort_duplicateAcks t).le.trans (Nat.le_succ _)
    | dsimp only
    | split
    | (rw [sendFin_duplicateAcks]; exact Nat.le_succ _))


end TcpSpec
