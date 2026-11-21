import TcpEngineSpec.Opened

/-! RFC 9293 sections 3.10.7.2 and 3.10.7.3: handshake queues carry no text. -/

namespace TcpSpec

set_option pp.structureInstances false

def Tcb.SynText (t : Tcb) : Prop :=
  (t.state = .synSent ∨ t.state = .synReceived) → ∀ s ∈ t.outstanding, s.data = []

theorem Tcb.SynText.congr {t u : Tcb} (h : t.SynText)
    (state : u.state = t.state) (queue : u.outstanding = t.outstanding) : u.SynText := by
  intro syn
  rw [state] at syn
  rw [queue]
  exact h syn

theorem Tcb.SynText.received {t : Tcb} (h : t.SynText) (s : t.state = .synReceived) :
    t.outstanding.flatMap (·.data) = [] := by
  exact List.flatMap_eq_nil_iff.mpr (h (Or.inr s))

theorem flush_synText (t : Tcb) (state : State) :
    (flush t state).SynText := by
  simp [Tcb.SynText, flush]

theorem returnToListen_synText (t : Tcb) :
    (returnToListen t).SynText := by
  simp [Tcb.SynText, returnToListen]

theorem enterTimeWait_synText (t : Tcb) :
    (enterTimeWait t).SynText := by
  simp [Tcb.SynText, enterTimeWait]

theorem startSyn_synText (t : Tcb) (iss : Int) (passive : Bool) : (startSyn t iss passive).1.SynText := by
  simp [Tcb.SynText, startSyn]

theorem negotiate_synText (t : Tcb) (c : Choice) (p : Segment)
    (h : t.SynText) : (negotiate t c p).SynText := h

theorem finishHandshake_synText (t : Tcb) (c : Choice) (h : t.SynText) :
    (finishHandshake t c).SynText := by
  unfold finishHandshake
  split <;> exact h

theorem updateRecent_synText (t : Tcb) (p : Segment) (h : t.SynText) :
    (updateRecent t p).SynText := by
  unfold updateRecent
  repeat' (first | exact h | split)

theorem receiveText_synText (t : Tcb) (p : Segment) (h : t.SynText) :
    (receiveText t p).1.SynText := by
  unfold receiveText
  repeat' (first | exact h | split)

theorem settleFin_synText (t : Tcb) (h : t.SynText) :
    (settleFin t).SynText := by
  unfold settleFin
  split
  · exact enterTimeWait_synText t
  · exact h

theorem takeFin_synText (t : Tcb) (h : t.SynText) :
    (takeFin t).SynText := by
  apply settleFin_synText
  cases st : t.state <;> simp_all [Tcb.SynText]

theorem receiveFin_synText (t : Tcb) (p : Segment) (h : t.SynText) :
    (receiveFin t p).1.SynText := by
  unfold receiveFin
  dsimp only
  repeat' (first
    | exact h
    | exact takeFin_synText t h
    | exact enterTimeWait_synText t
    | split)

theorem receiveUrgent_synText (t : Tcb) (p : Segment) (h : t.SynText) :
    (receiveUrgent t p).1.SynText := by
  obtain ⟨up, hu⟩ := receiveUrgent_shape t p
  rw [hu]
  exact h

theorem receiveData_synText (t : Tcb) (p : Segment) (h : t.SynText) :
    (receiveData t p).1.SynText := by
  unfold receiveData
  dsimp only
  apply receiveFin_synText
  apply receiveText_synText
  repeat' (first | exact receiveUrgent_synText t p h | split)

theorem acknowledge_synText (t : Tcb) (c : Choice) (need : AckNeed)
    (h : t.SynText) : (acknowledge t c need).1.SynText := by
  unfold acknowledge
  repeat' (first | exact h | split)

theorem challenge_synText (t : Tcb) (h : t.SynText) :
    (challenge t).1.SynText := by
  unfold challenge
  dsimp only
  repeat' (first | exact h | split)

theorem holdAcks_synText (more : Bool) (r : Tcb × List Effect × Bool)
    (h : r.1.SynText) : (holdAcks more r).1.SynText := by
  unfold holdAcks
  split <;> exact h

theorem updatePath_synText (t : Tcb) (mtu : Nat) (h : t.SynText) :
    (updatePath t mtu).SynText := h

theorem reactEcn_synText (before after : Tcb) (p : Segment)
    (h : after.SynText) : (reactEcn before after p).SynText := by
  unfold reactEcn
  repeat' (first | exact h | split)

theorem ackWindow_synText (t : Tcb) (p : Segment) (ack : Int) (u : Tcb)
    (h : u.SynText) : (ackWindow t p ack u).SynText := by
  unfold ackWindow
  split <;> exact h

theorem ackFin_synText (t : Tcb) (ack : Int) (u : Tcb) (h : u.SynText) :
    (ackFin t ack u).SynText := by
  unfold ackFin
  repeat' (first
    | exact h
    | exact enterTimeWait_synText u
    | exact flush_synText u .closed
    | solve | simp [Tcb.SynText]
    | split)

theorem retransmitHead_synText (t : Tcb) (h : t.SynText) :
    (retransmitHead t).1.SynText := by
  unfold retransmitHead
  split
  · exact h
  · rename_i s rest queue
    dsimp only
    split_ifs
    all_goals first
      | exact h
      | (intro state
         change t.state = .synSent ∨ t.state = .synReceived at state
         have empty := h state
         have head : s.data = [] := empty s (by simp [queue])
         have restEmpty : ∀ entry ∈ rest, entry.data = [] := by
           intro entry mem
           exact empty entry (by simp [queue, mem])
         simp_all [Sent.after])

theorem takeTimestampSample_synText (t : Tcb) (p : Segment) (ack : Int)
    (h : t.SynText) : (takeTimestampSample t p ack).SynText := by
  rw [(takeTimestampSample_shape t p ack).choose_spec.choose_spec]
  exact h

theorem ackAdvance_synText (t : Tcb) (c : Choice) (p : Segment) (ack : Int)
    (h : t.SynText) : (ackAdvance t c p ack).SynText := by
  unfold ackAdvance
  dsimp only
  split
  · intro state s mem
    simp only [List.mem_map] at mem
    obtain ⟨entry, mem, rfl⟩ := mem
    have empty := h (by
      obtain ⟨rtt, timing, shape⟩ := takeTimestampSample_shape t p ack
      simpa only [shape] using state) entry (List.mem_of_mem_filter mem)
    simp [Sent.after, empty]
  · exact h

theorem sendFin_synText (t : Tcb) (h : t.SynText) :
    (sendFin t).1.SynText := by
  unfold sendFin
  split
  · simp only [Tcb.SynText]
    split_ifs <;> simp
  · exact h

theorem dispatch_synText (t : Tcb) (c : Choice) (count : Nat)
    (h : t.SynText) : (dispatch t c count).1.SynText := by
  unfold dispatch
  dsimp only
  split
  · rename_i ready
    apply sendFin_synText
    intro state
    change t.state = .synSent ∨ t.state = .synReceived at state
    have active : sending t = true := ready.1
    rcases state with state | state <;> simp [sending, state] at active
  · exact sendFin_synText t h

theorem receiveAck_synText (t : Tcb) (c : Choice) (p : Segment) (ack : Int)
    (h : t.SynText) : (receiveAck t c p ack).1.SynText := by
  have hu := ackFin_synText t ack _
    (ackWindow_synText t p ack _ (reactEcn_synText t _ p (ackAdvance_synText t c p ack h)))
  unfold receiveAck
  dsimp only
  repeat' (first | exact hu | exact retransmitHead_synText _ hu |
    exact dispatch_synText _ _ _ hu |
    exact dispatch_synText _ _ _ (retransmitHead_synText _ hu) | split)

theorem retainedData_synText (t : Tcb) (ack : Int) (u : Tcb)
    (h : u.SynText) : (retainedData t ack u).1.SynText := by
  unfold retainedData
  repeat' (first | exact h | exact receiveData_synText _ _ h | split)

theorem ackStart_synText (t : Tcb) (c : Choice) (ack : Int)
    (h : t.SynText) : (ackStart t c ack).SynText := by
  unfold ackStart
  dsimp only
  repeat' (first
    | apply finishHandshake_synText
    | exact h
    | solve | simp [Tcb.SynText]
    | split)

theorem completeAck_synText (t : Tcb) (c : Choice) (p : Segment) (ack : Int)
    (h : t.SynText) : (completeAck t c p ack).1.SynText := by
  unfold completeAck
  dsimp only
  apply acknowledge_synText
  apply receiveData_synText
  apply retainedData_synText
  apply receiveAck_synText
  split <;> exact ackStart_synText t c ack h

theorem receiveAccepted_synText (t : Tcb) (c : Choice) (p : Segment)
    (h : t.SynText) : (receiveAccepted t c p).1.SynText := by
  unfold receiveAccepted
  repeat' (first | exact h | exact completeAck_synText t c p _ h | split)

theorem receiveReset_synText (t : Tcb) : (receiveReset t).1.SynText := by
  unfold receiveReset
  repeat' (first | exact returnToListen_synText t | exact flush_synText t .closed | split)

theorem receiveSynchronized_synText (t : Tcb) (c : Choice) (p : Segment) (ce : Bool)
    (h : t.SynText) : (receiveSynchronized t c p ce).1.SynText := by
  unfold receiveSynchronized
  dsimp only [quiet]
  repeat' (first
    | exact h
    | exact receiveReset_synText t
    | exact challenge_synText t h
    | exact returnToListen_synText t
    | exact enterTimeWait_synText _
    | exact receiveAccepted_synText _ c _ (updateRecent_synText t p h)
    | split)

theorem receiveSegment_synText (t : Tcb) (c : Choice) (p : Segment) (iss : Int) (ce : Bool)
    (h : t.SynText) : (receiveSegment t c p iss ce).1.SynText := by
  unfold receiveSegment
  split
  · split
    · exact startSyn_synText _ iss true
    · exact h
  split
  · exact h
  · exact h
  · dsimp only
    repeat' (first | exact h | exact startSyn_synText _ iss true | split)
  · rename_i state
    dsimp only
    split
    · exact h
    split
    · split
      · exact flush_synText t .closed
      · exact h
    split
    · split
      · apply retransmitHead_synText
        intro _
        exact h (Or.inl state)
      · split
        · apply receiveData_synText
          apply finishHandshake_synText
          simp only [Tcb.SynText]
          split_ifs <;> simp
        · exact h
    · exact h
  · exact receiveSynchronized_synText t c p ce h

theorem reject_synText (t : Tcb) : (reject t).1.SynText :=
  flush_synText t .closed

theorem abort_synText (t : Tcb) (h : t.SynText) :
    (abort t).1.SynText := by
  unfold abort
  split <;> first | exact h | exact reject_synText t

theorem consume_synText (t : Tcb) (count : Nat) (h : t.SynText) :
    (consume t count).1.SynText := by
  unfold consume
  dsimp only
  repeat' (first | exact h | split)

theorem deliver_synText (t : Tcb) (h : t.SynText) :
    (deliver t).1.SynText := by
  unfold deliver
  repeat' (first | exact h | split)

theorem zeroWindowProbe_synText (t : Tcb) (h : t.SynText) (active : sending t = true) :
    (zeroWindowProbe t).1.SynText := by
  unfold zeroWindowProbe
  split
  · exact h
  · intro state
    change t.state = .synSent ∨ t.state = .synReceived at state
    rcases state with state | state <;> simp [sending, state] at active

theorem sendKeepAlive_synText (t : Tcb) (c : Choice) (h : t.SynText) :
    (sendKeepAlive t c).1.SynText := by
  unfold sendKeepAlive
  split
  · exact flush_synText t .closed
  · exact h

theorem poll_synText (t : Tcb) (c : Choice) (h : t.SynText) :
    (poll t c).1.SynText := by
  have mark (u : Tcb) (hu : u.SynText) :
      ({ u with outstanding := match u.outstanding with
        | [] => []
        | s :: rest => { s with timeoutSent := true } :: rest } : Tcb).SynText := by
    intro state entry mem
    cases queue : u.outstanding with
    | nil => simp [queue] at mem
    | cons head rest =>
      simp only [queue, List.mem_cons] at mem
      rcases mem with rfl | mem
      · exact hu state head (by simp [queue])
      · exact hu state entry (by simp [queue, mem])
  unfold poll
  by_cases h0 : t.state = .pending ∧ due t.now t.pendingUntil = true
  · simp only [h0, and_self, ↓reduceIte]
    exact flush_synText t .closed
  simp only [h0, ↓reduceIte]
  by_cases h1 : due t.now t.applicationDeadline = true
  · simp only [h1, ↓reduceIte]
    exact flush_synText t .closed
  simp only [h1, Bool.false_eq_true, ↓reduceIte]
  by_cases h2 : failureReady t = true ∧ due t.now t.userDeadline = true
  · simp only [h2, and_self, ↓reduceIte]
    exact flush_synText t .closed
  simp only [h2, ↓reduceIte]
  by_cases h3 : t.state = .timeWait ∧ due t.now t.timeWaitUntil = true
  · simp only [h3, and_self, ↓reduceIte]
    exact flush_synText t .closed
  simp only [h3, ↓reduceIte]
  by_cases h4 : due t.now t.retransmitAt = true ∧ t.sndUna < t.sndNext
  · simp only [h4, and_self, ↓reduceIte]
    apply mark
    exact retransmitHead_synText _ h
  simp only [h4, ↓reduceIte]
  repeat' (first
    | exact h
    | (apply zeroWindowProbe_synText t h;
        rename_i active;
        have persist : persisting t = true := active.1;
        simp only [persisting, Bool.and_eq_true] at persist;
        exact persist.1.1.1)
    | exact sendKeepAlive_synText t c h
    | exact dispatch_synText _ c _ h
    | split)

theorem receiveIcmp_synText (t : Tcb) (e : IcmpError) (h : t.SynText) :
    (receiveIcmp t e).1.SynText := by
  unfold receiveIcmp
  dsimp only
  repeat' (first | exact h | exact flush_synText t .closed | split)

theorem finishEffects_synText (before t : Tcb) (effects : List Effect)
    (h : t.SynText) : (finishEffects before t effects).1.SynText := by
  unfold finishEffects
  dsimp only
  apply foldl_keeps (fun acc : Tcb × List Effect => acc.1.SynText)
  · intro acc effect kept
    cases effect <;> exact kept
  · exact h

theorem finalize_synText (before : Tcb) (c : Choice) (refresh : Bool) (after : Tcb)
    (effects : List Effect) (h : after.SynText) :
    (finalize before c refresh after effects).1.SynText := by
  unfold finalize
  dsimp only
  exact finishEffects_synText before _ _ h

theorem stepCore_synText (t : Tcb) (c : Choice) (e : Event) (h : t.SynText) :
    (stepCore t c e).1.SynText := by
  cases e with
  | segment a iss =>
    dsimp only [stepCore]
    split
    · apply holdAcks_synText
      apply Tcb.SynText.congr (t := (receiveSegment _ c a.segment iss a.ce).1) ?_ rfl rfl
      apply receiveSegment_synText
      apply updatePath_synText
      split <;> exact h
    · exact holdAcks_synText _ _ h
  | probePath mtu =>
    dsimp only [stepCore]
    by_cases allowed : (if t.ipv6 then 1280 else 68) ≤ mtu ∧
        mtu ≤ (if t.ipv6 then 65575 else 65535)
    · simp only [allowed]
      generalize sentEq : dispatch (updatePath t mtu) c (payloadLimit (updatePath t mtu)) = sent
      have kept : sent.1.SynText := by
        rw [← sentEq]
        exact dispatch_synText _ c _ (updatePath_synText t mtu h)
      intro state entry mem
      change sent.1.state = .synSent ∨ sent.1.state = .synReceived at state
      change entry ∈ sent.1.outstanding.map _ at mem
      obtain ⟨old, oldMem, same⟩ :=
        (List.mem_map (f := fun s : Sent =>
          if t.sndNext = s.start ∧ ¬s.data.isEmpty then { s with probeMtu := some mtu } else s)
          (l := sent.1.outstanding)).mp mem
      subst entry
      split <;> exact kept state old oldMem
    · simp only [allowed, ↓reduceIte]
      exact h
  | _ =>
    dsimp only [stepCore, quiet]
    repeat' (first
      | exact h
      | exact flush_synText t .closed
      | solve | simp_all [Tcb.SynText]
      | with_reducible apply startSyn_synText
      | with_reducible apply receiveSegment_synText
      | with_reducible apply sendFin_synText
      | with_reducible apply abort_synText
      | with_reducible apply consume_synText
      | with_reducible apply deliver_synText
      | with_reducible apply dispatch_synText
      | with_reducible apply poll_synText
      | with_reducible apply receiveIcmp_synText
      | split)

theorem advance_synText (t : Tcb) (time : Tick) (h : t.SynText) :
    (advance t time).SynText := h

theorem step_synText (t : Tcb) (c : Choice) (time : Tick) (e : Event)
    (h : t.SynText) : (step t c time e).1.SynText := by
  unfold step
  dsimp only
  apply finalize_synText
  split
  · exact advance_synText t time h
  · exact stepCore_synText _ c e (advance_synText t time h)

theorem initial_synText (config : Tcb) (recovery : Bool) :
    (initial config recovery).SynText := by
  simp [Tcb.SynText, initial]

#print axioms stepCore_synText
#print axioms step_synText
#print axioms initial_synText

end TcpSpec
