import TcpEngineSpec.Opened

/-!
The ISS of a connection that holds sequence space is in the engine's cycle
and at or below SND.UNA (the supervisor's decision 1 of 2026-11-19).

`Event.IssInCycle` puts the ISS an event carries in `[2^32, 2^33)`: the
engine's `draw_iss` is `CYCLE` plus the world's 32-bit ISS, and
`Event.freshIss` fixes only its wire value (RFC 9293 section 3.4.1).
`Tcb.IssBelow` says that while the connection holds sequence space the ISS
is at least `2^32` and at most SND.UNA. Every step keeps it
(`step_issBelow`), and a fresh TCB has it (`initial_issBelow`):

- only `startSyn` sets the ISS, and it sets SND.UNA to it (RFC 9293
  sections 3.10.1 and 3.10.7.2);
- SND.UNA only moves forward: `ackAdvance` and the SYN-SENT ACK move it to
  an ACK above it (section 3.10.7.4, fifth step; section 3.10.7.3);
- no other transition enters a state that holds sequence space from one
  that does not (`IssStable`): CLOSED, PENDING and LISTEN leave for such a
  state only through `startSyn`.

So SND.UNA, and SND.NXT above it, are at least `2^32` in every state that
holds sequence space, where the engine's 64-bit sending positions are.
-/

namespace TcpSpec

set_option pp.structureInstances false

/-- The ISS an event carries is the engine's representative, in the cycle
`[2^32, 2^33)`. Its wire value alone is fixed by `Event.freshIss`. -/
def Event.IssInCycle : Event → Prop
  | .activeOpen iss _ | .accept iss | .segment _ iss => 2 ^ 32 ≤ iss ∧ iss < 2 ^ 33
  | _ => True

/-- The events whose core moves no position. -/
def Event.Still : Event → Bool
  | .activeOpen .. | .accept _ | .segment .. | .dispatch _ | .poll | .probePath _ | .close => false
  | _ => true

/-- While the connection holds sequence space, its ISS is in the engine's
cycle and at or below SND.UNA. -/
def Tcb.IssBelow (t : Tcb) : Prop :=
  holdsSequence t.state = true → 2 ^ 32 ≤ t.iss ∧ t.iss ≤ t.sndUna

/-- `u` keeps `t`'s ISS, SND.UNA does not move back, and `u` holds sequence
space only if `t` did. -/
def IssStable (t u : Tcb) : Prop :=
  u.iss = t.iss ∧ t.sndUna ≤ u.sndUna ∧
    (holdsSequence u.state = true → holdsSequence t.state = true)

theorem IssStable.refl (t : Tcb) : IssStable t t := ⟨rfl, le_rfl, id⟩

theorem IssStable.trans {t u v : Tcb} (a : IssStable t u) (b : IssStable u v) :
    IssStable t v :=
  ⟨b.1.trans a.1, a.2.1.trans b.2.1, fun h => a.2.2 (b.2.2 h)⟩

theorem IssStable.below {t u : Tcb} (a : IssStable t u) (h : t.IssBelow) : u.IssBelow := by
  intro hu
  obtain ⟨lo, le⟩ := h (a.2.2 hu)
  rw [a.1]
  exact ⟨lo, le.trans a.2.1⟩

/-- An update that keeps the state, the ISS and SND.UNA. -/
theorem IssStable.same {t u : Tcb} (iss : u.iss = t.iss) (una : u.sndUna = t.sndUna)
    (st : u.state = t.state) : IssStable t u :=
  ⟨iss, by rw [una], by rw [st]; exact id⟩

/-- An update into a state that holds no sequence space. -/
theorem IssStable.idle {t u : Tcb} (iss : u.iss = t.iss) (una : t.sndUna ≤ u.sndUna)
    (st : holdsSequence u.state = false) : IssStable t u :=
  ⟨iss, una, fun h => by rw [st] at h; cases h⟩

/-- An update from a state that holds sequence space. -/
theorem IssStable.held {t u : Tcb} (iss : u.iss = t.iss) (una : t.sndUna ≤ u.sndUna)
    (st : holdsSequence t.state = true) : IssStable t u :=
  ⟨iss, una, fun _ => st⟩

/-- A record update that keeps the state, the ISS and SND.UNA. -/
theorem Tcb.IssBelow.congr {t u : Tcb} (h : t.IssBelow) (iss : u.iss = t.iss)
    (una : u.sndUna = t.sndUna) (st : u.state = t.state) : u.IssBelow :=
  (IssStable.same iss una st).below h

local macro "iss_same" : tactic =>
  `(tactic| first | exact IssStable.refl _ | exact IssStable.same rfl rfl rfl)

/-! ## The handlers

Each handler that runs on a TCB built earlier in the same event takes the
move so far, `IssStable t u`, and extends it (`h.trans`): its own head then
meets the goal's first. -/

theorem flush_stable (t : Tcb) : IssStable t (flush t) :=
  IssStable.idle rfl le_rfl rfl

theorem returnToListen_stable (t : Tcb) : IssStable t (returnToListen t) :=
  IssStable.idle rfl le_rfl rfl

theorem enterTimeWait_stable (t : Tcb) (h : holdsSequence t.state = true) :
    IssStable t (enterTimeWait t) :=
  IssStable.held rfl le_rfl h

/-- RFC 9293 sections 3.10.1 and 3.10.7.2: the SYN sets SND.UNA to the ISS. -/
theorem startSyn_issBelow (t : Tcb) (iss : Int) (passive : Bool) (cycle : 2 ^ 32 ≤ iss) :
    (startSyn t iss passive).1.IssBelow :=
  fun _ => ⟨cycle, le_rfl⟩

theorem finishHandshake_stable {t u : Tcb} (h : IssStable t u) (c : Choice) :
    IssStable t (finishHandshake u c) := by
  unfold finishHandshake
  split
  · exact h.trans (IssStable.same rfl rfl rfl)
  · exact h

theorem updateRecent_stable (t : Tcb) (p : Segment) : IssStable t (updateRecent t p) := by
  unfold updateRecent
  repeat' (first | iss_same | split)

theorem receiveText_stable {t u : Tcb} (h : IssStable t u) (p : Segment) :
    IssStable t (receiveText u p).1 := by
  unfold receiveText
  repeat' (first | exact h | split)

/-- TIME-WAIT is entered only from TIME-WAIT. -/
theorem settleFin_stable {t u : Tcb} (h : IssStable t u) : IssStable t (settleFin u) := by
  unfold settleFin
  split
  · rename_i st
    exact h.trans (enterTimeWait_stable u (by rw [st]; rfl))
  · exact h

/-- RFC 9293 section 3.10.7.4, eighth step: taking the FIN moves only
between states that hold sequence space, or stays. -/
theorem takeFin_stable {t u : Tcb} (h : IssStable t u) : IssStable t (takeFin u) := by
  unfold takeFin
  refine settleFin_stable (h.trans ⟨rfl, le_rfl, ?_⟩)
  dsimp only
  cases u.state <;> simp [holdsSequence]

theorem receiveFin_stable {t u : Tcb} (h : IssStable t u) (p : Segment) :
    IssStable t (receiveFin u p).1 := by
  unfold receiveFin
  dsimp only
  repeat' (first
    | exact takeFin_stable h
    | exact h
    | (exact h.trans (enterTimeWait_stable u (by
        rename_i tw
        simp only [Bool.and_eq_true, beq_iff_eq] at tw
        rw [tw.2]
        rfl)))
    | split)

theorem receiveUrgent_stable {t u : Tcb} (h : IssStable t u) (p : Segment) :
    IssStable t (receiveUrgent u p).1 := by
  obtain ⟨up, hu⟩ := receiveUrgent_shape u p
  rw [hu]
  exact h.trans (IssStable.same rfl rfl rfl)

theorem receiveData_stable {t u : Tcb} (h : IssStable t u) (p : Segment) :
    IssStable t (receiveData u p).1 := by
  have hu := receiveUrgent_stable h p
  unfold receiveData
  dsimp only
  refine receiveFin_stable (receiveText_stable ?_ p) p
  repeat' (first | exact hu | split)

theorem acknowledge_stable {t u : Tcb} (h : IssStable t u) (c : Choice) (need : AckNeed) :
    IssStable t (acknowledge u c need).1 := by
  unfold acknowledge
  repeat' (first | exact h | split)

theorem challenge_stable (t : Tcb) : IssStable t (challenge t).1 := by
  unfold challenge
  dsimp only
  repeat' (first | iss_same | split)

theorem holdAcks_stable (more : Bool) (r : Tcb × List Effect × Bool) :
    IssStable r.1 (holdAcks more r).1 := by
  unfold holdAcks
  dsimp only
  split <;> iss_same

theorem reactEcn_stable {t u : Tcb} (h : IssStable t u) (before : Tcb) (p : Segment) :
    IssStable t (reactEcn before u p) := by
  unfold reactEcn
  repeat' (first | exact h | split)

theorem ackWindow_stable {t u : Tcb} (h : IssStable t u) (w : Tcb) (p : Segment) (ack : Int) :
    IssStable t (ackWindow w p ack u) := by
  unfold ackWindow
  split
  · exact h.trans (IssStable.same rfl rfl rfl)
  · exact h

/-- RFC 9293 section 3.10.7.4, fifth step: FIN-WAIT-1 to FIN-WAIT-2, CLOSING
to TIME-WAIT, LAST-ACK to CLOSED. -/
theorem ackFin_stable {t u : Tcb} (h : IssStable t u) (w : Tcb) (ack : Int)
    (state : u.state = w.state) : IssStable t (ackFin w ack u) := by
  unfold ackFin
  split
  · split
    · rename_i st
      exact h.trans (IssStable.held rfl le_rfl (by rw [state, st]; rfl))
    · rename_i st
      exact h.trans (enterTimeWait_stable u (by rw [state, st]; rfl))
    · exact h.trans (flush_stable u)
    · exact h
  · exact h

theorem retransmitHead_stable {t u : Tcb} (h : IssStable t u) :
    IssStable t (retransmitHead u).1 := by
  rcases retransmitHead_cases u with same | ⟨s, rest, kept, tail, timing, last, _, same, _⟩
  · rw [same]; exact h
  · rw [same]; exact h.trans (IssStable.same rfl rfl rfl)

theorem takeTimestampSample_iss (t : Tcb) (p : Segment) (ack : Int) :
    (takeTimestampSample t p ack).iss = t.iss ∧ (takeTimestampSample t p ack).sndUna = t.sndUna := by
  obtain ⟨rtt, timing, h⟩ := takeTimestampSample_shape t p ack
  rw [h]
  exact ⟨rfl, rfl⟩

/-- RFC 9293 section 3.10.7.4, fifth step: SND.UNA moves only up, to an ACK
above it. -/
theorem ackAdvance_stable (t : Tcb) (c : Choice) (p : Segment) (ack : Int) :
    IssStable t (ackAdvance t c p ack) := by
  unfold ackAdvance
  dsimp only
  split
  · rename_i inside
    obtain ⟨rtt, timing, h⟩ := takeTimestampSample_shape t p ack
    rw [h]
    exact ⟨rfl, inside.1.le, id⟩
  · exact IssStable.same rfl rfl rfl

/-- RFC 9293 sections 3.6 and 3.10.4: the FIN goes out only from a state
that holds sequence space (`finReady`). -/
theorem sendFin_stable {t u : Tcb} (h : IssStable t u) : IssStable t (sendFin u).1 := by
  unfold sendFin
  split
  · rename_i ready
    refine h.trans (IssStable.held rfl le_rfl ?_)
    simp only [finReady, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
      decide_eq_true_eq] at ready
    obtain ⟨⟨-, st⟩, -⟩ := ready
    rcases st with ((((st | st) | st) | st) | st) | st <;> rw [st] <;> rfl
  · exact h

theorem dispatch_stable {t u : Tcb} (h : IssStable t u) (c : Choice) (count : Nat) :
    IssStable t (dispatch u c count).1 := by
  unfold dispatch
  dsimp only
  split
  · exact sendFin_stable (h.trans (IssStable.same rfl rfl rfl))
  · exact sendFin_stable h

theorem receiveAck_stable {t u : Tcb} (h : IssStable t u) (c : Choice) (p : Segment) (ack : Int) :
    IssStable t (receiveAck u c p ack).1 := by
  have state : (ackWindow u p ack (reactEcn u (ackAdvance u c p ack) p)).state = u.state := by
    unfold ackWindow reactEcn
    repeat' (first | exact opened_ackAdvance_state u c p ack | split)
  have hu : IssStable t (ackFin u ack (ackWindow u p ack (reactEcn u (ackAdvance u c p ack) p))) :=
    ackFin_stable (ackWindow_stable (reactEcn_stable (h.trans (ackAdvance_stable u c p ack)) u p)
      u p ack) u ack state
  unfold receiveAck
  dsimp only
  split
  · refine dispatch_stable ?_ c _
    split
    · exact retransmitHead_stable hu
    · exact hu
  · split
    · exact retransmitHead_stable hu
    · exact hu

theorem retainedData_stable {t u : Tcb} (h : IssStable t u) (w : Tcb) (ack : Int) :
    IssStable t (retainedData w ack u).1 := by
  unfold retainedData
  repeat' (first
    | exact h
    | (refine receiveData_stable ?_ _; exact h)
    | split)

/-- RFC 9293 section 3.10.7.4, fifth step: SYN-RECEIVED becomes ESTABLISHED
or FIN-WAIT-1. -/
theorem ackStart_stable (t : Tcb) (c : Choice) (ack : Int) : IssStable t (ackStart t c ack) := by
  have initial : IssStable t (if t.state = .synReceived then
      ({ t with state := if t.closeQueued then .finWaitOne else .established } : Tcb)
      else t) := by
    split
    · rename_i st
      exact IssStable.held rfl le_rfl (by rw [st]; rfl)
    · exact IssStable.refl t
  unfold ackStart
  dsimp only
  split
  · exact finishHandshake_stable initial c
  · exact initial

theorem completeAck_stable (t : Tcb) (c : Choice) (p : Segment) (ack : Int) :
    IssStable t (completeAck t c p ack).1 := by
  have started : IssStable t (if t.state = .synReceived then
      { ackStart t c ack with
        sndWindow := offeredWindow t p, maxWindow := max t.maxWindow (offeredWindow t p),
        sndWl1 := liftSeq t.rcvNext p.seq, sndWl2 := ack } else ackStart t c ack) := by
    split
    · exact (ackStart_stable t c ack).trans (IssStable.same rfl rfl rfl)
    · exact ackStart_stable t c ack
  unfold completeAck
  dsimp only
  exact acknowledge_stable (receiveData_stable (retainedData_stable
    (receiveAck_stable started c p ack) t ack) p) c _

theorem receiveAccepted_stable {t u : Tcb} (h : IssStable t u) (c : Choice) (p : Segment) :
    IssStable t (receiveAccepted u c p).1 := by
  unfold receiveAccepted
  repeat' (first | exact h.trans (completeAck_stable u c p _) | exact h | split)

theorem receiveReset_stable (t : Tcb) : IssStable t (receiveReset t).1 := by
  unfold receiveReset
  repeat' (first | exact returnToListen_stable t | split)

/-- RFC 9293 section 3.10.7.4 in a synchronized state: the moves are
TIME-WAIT again, LISTEN, CLOSED, or those of an acceptable ACK. -/
theorem receiveSynchronized_stable (t : Tcb) (c : Choice) (p : Segment) (ce : Bool)
    (st : holdsSequence t.state = true) : IssStable t (receiveSynchronized t c p ce).1 := by
  have recent := updateRecent_stable t p
  unfold receiveSynchronized
  dsimp only
  repeat' (first
    | exact receiveReset_stable t
    | exact challenge_stable t
    | exact returnToListen_stable t
    | exact IssStable.held recent.1 recent.2.1 st
    | (refine receiveAccepted_stable ?_ c _; exact recent)
    | exact IssStable.refl t
    | split)

/-- Every state but CLOSED, PENDING and LISTEN holds sequence space. -/
theorem holds_of_ne {s : State} (closed : s ≠ .closed) (pending : s ≠ .pending)
    (listen : s ≠ .listen) : holdsSequence s = true := by
  cases s <;> simp_all [holdsSequence]

/-- A segment keeps the range, or opens with the event's ISS. In SYN-SENT
an ACK above SND.UNA completes the handshake and moves SND.UNA to it, and a
SYN without an ACK enters SYN-RECEIVED (RFC 9293 section 3.10.7.3). -/
theorem receiveSegment_issBelow (t : Tcb) (c : Choice) (p : Segment) (iss : Int) (ce : Bool)
    (h : t.IssBelow) (cycle : 2 ^ 32 ≤ iss) : (receiveSegment t c p iss ce).1.IssBelow := by
  have keep : ∀ {u : Tcb}, IssStable t u → u.IssBelow := fun s => s.below h
  unfold receiveSegment
  split
  · split
    · exact startSyn_issBelow _ iss true cycle
    · exact h
  split
  · exact h
  · exact h
  · repeat' (first | exact h | exact startSyn_issBelow _ iss true cycle | split)
  · rename_i state
    have hs : holdsSequence t.state = true := by rw [state]; rfl
    simp only [quiet]
    repeat' (first
      | exact h
      | exact keep (flush_stable t)
      | (refine keep (retransmitHead_stable ?_); exact IssStable.held rfl le_rfl hs)
      | (refine keep (receiveData_stable (finishHandshake_stable ?_ c) p)
         exact IssStable.held (takeTimestampSample_iss _ _ _).1 (le_of_lt (by assumption)) hs)
      | split)
  · rename_i closed pending listen synSent
    exact (receiveSynchronized_stable t c p ce
      (holds_of_ne closed pending listen)).below h

theorem reject_stable (t : Tcb) : IssStable t (reject t).1 := flush_stable t

theorem abort_stable (t : Tcb) : IssStable t (abort t).1 := by
  unfold abort
  split <;> first | exact IssStable.refl t | exact flush_stable t

theorem deliver_stable (t : Tcb) : IssStable t (deliver t).1 := by
  unfold deliver
  dsimp only
  repeat' (first | iss_same | split)

theorem zeroWindowProbe_stable (t : Tcb) : IssStable t (zeroWindowProbe t).1 := by
  unfold zeroWindowProbe
  split <;> exact IssStable.same rfl rfl rfl

theorem sendKeepAlive_stable (t : Tcb) (c : Choice) : IssStable t (sendKeepAlive t c).1 := by
  unfold sendKeepAlive
  split
  · exact flush_stable t
  · exact IssStable.same rfl rfl rfl

theorem poll_stable (t : Tcb) (c : Choice) : IssStable t (poll t c).1 := by
  have keep : ∀ u : Tcb, u.iss = t.iss → u.sndUna = t.sndUna → u.state = t.state →
      IssStable t u := fun _ a b c => IssStable.same a b c
  unfold poll
  by_cases h0 : t.state = .pending ∧ due t.now t.pendingUntil = true
  · simp only [h0, and_self, ↓reduceIte]
    exact flush_stable t
  simp only [h0, ↓reduceIte]
  by_cases h1 : due t.now t.applicationDeadline = true
  · simp only [h1, ↓reduceIte]
    exact flush_stable t
  simp only [h1, Bool.false_eq_true, ↓reduceIte]
  by_cases h2 : failureReady t = true ∧ due t.now t.userDeadline = true
  · simp only [h2, and_self, ↓reduceIte]
    exact flush_stable t
  simp only [h2, ↓reduceIte]
  by_cases h3 : t.state = .timeWait ∧ due t.now t.timeWaitUntil = true
  · simp only [h3, and_self, ↓reduceIte]
    exact flush_stable t
  simp only [h3, ↓reduceIte]
  by_cases h4 : due t.now t.retransmitAt = true ∧ t.sndUna < t.sndNext
  · simp only [h4, and_self, ↓reduceIte]
    refine IssStable.trans (retransmitHead_stable ?_) (IssStable.same rfl rfl rfl)
    exact keep _ rfl rfl rfl
  simp only [h4, ↓reduceIte]
  repeat' (first
    | exact IssStable.refl t
    | exact zeroWindowProbe_stable t
    | exact sendKeepAlive_stable t c
    | (refine IssStable.trans (dispatch_stable ?_ c _) (IssStable.same rfl rfl rfl)
       exact keep _ rfl rfl rfl)
    | split)

theorem receiveIcmp_stable (t : Tcb) (e : IcmpError) : IssStable t (receiveIcmp t e).1 := by
  unfold receiveIcmp
  dsimp only
  repeat' (first | exact IssStable.refl t | exact flush_stable t | split)

/-- The finalizer records what the effects carry and sets timers: it keeps
the state, the ISS and SND.UNA. -/
theorem finishEffects_fields (before t : Tcb) (effects : List Effect) :
    (finishEffects before t effects).1.iss = t.iss ∧
      (finishEffects before t effects).1.sndUna = t.sndUna ∧
      (finishEffects before t effects).1.state = t.state := by
  unfold finishEffects
  dsimp only
  apply foldl_keeps (fun acc : Tcb × List Effect =>
    acc.1.iss = t.iss ∧ acc.1.sndUna = t.sndUna ∧ acc.1.state = t.state)
  · intro acc effect kept
    cases effect <;> exact kept
  · exact ⟨rfl, rfl, rfl⟩

theorem finalize_stable (before : Tcb) (c : Choice) (refresh : Bool) (after : Tcb)
    (effects : List Effect) : IssStable after (finalize before c refresh after effects).1 := by
  unfold finalize
  dsimp only
  have f := finishEffects_fields before
    { after with
      cwrPending := after.cwrPending || (after.ecnActive &&
        decide (after.congestion.cwnd < before.congestion.cwnd)),
      congestionEnd := if after.ecnActive &&
          decide (after.congestion.cwnd < before.congestion.cwnd) then
        max after.sndNext after.congestionEnd else after.congestionEnd }
    (effects ++ (if resent before after && decide (after.r1 ≤
        (after.outstanding.head?.map (fun s => s.transmissions - 1)).getD 0) then
        [.negativeAdvice] else []) ++
      (if resent before after && decide (after.r1 ≤
          (after.outstanding.head?.map (fun s => s.transmissions - 1)).getD 0) &&
          decide ((before.outstanding.head?.map (fun s => s.transmissions - 1)).getD 0 <
            after.r1) && after.reportDelivery then [.deliveryProblem] else []))
  exact IssStable.same f.1 f.2.1 f.2.2

/-! ## Every event -/

/-- Every event keeps the range: the events that carry an ISS draw it in the
cycle (`Event.IssInCycle`). -/
theorem stepCore_issBelow (t : Tcb) (c : Choice) (ev : Event) (h : t.IssBelow)
    (cycle : ev.IssInCycle) : (stepCore t c ev).1.IssBelow := by
  have keep : ∀ {u : Tcb}, IssStable t u → u.IssBelow := fun s => s.below h
  have closed : ∀ {u : Tcb}, u.iss = t.iss → u.sndUna = t.sndUna →
      holdsSequence u.state = false → u.IssBelow :=
    fun a b c => keep (IssStable.idle a (by rw [b]) c)
  have same : ∀ {u : Tcb}, u.iss = t.iss → u.sndUna = t.sndUna → u.state = t.state →
      IssStable t u := fun a b c => IssStable.same a b c
  cases ev with
  | activeOpen iss broadcastRemote =>
    dsimp only [stepCore]
    split
    · exact h
    split
    · exact startSyn_issBelow t iss false cycle.1
    · exact h
  | accept iss =>
    dsimp only [stepCore]
    split
    · split
      · exact receiveSegment_issBelow _ c _ iss false (closed rfl rfl rfl) cycle.1
      · exact keep (flush_stable t)
    · exact h
  | segment a iss =>
    dsimp only [stepCore]
    split
    · refine (holdAcks_stable _ _).below ?_
      generalize hr : (if !t.routeFromUser && (a.returnRoute.isSome || t.state == .listen) then
        { t with sourceRoute := a.returnRoute } else t) = routed
      have hrouted : IssStable t routed := by
        rw [← hr]
        split
        · exact IssStable.same rfl rfl rfl
        · exact IssStable.refl t
      exact (receiveSegment_issBelow (updatePath routed routed.pathMtu) c a.segment iss a.ce
        ((hrouted.trans (IssStable.same rfl rfl rfl)).below h) cycle.1).congr rfl rfl rfl
    · exact (holdAcks_stable _ _).below h
  | close =>
    dsimp only [stepCore]
    split
    · exact h
    · exact keep (reject_stable t)
    · exact keep (flush_stable t)
    · exact keep (flush_stable t)
    · exact keep (sendFin_stable (same rfl rfl rfl))
    · rename_i st
      exact keep (sendFin_stable (IssStable.held rfl le_rfl (by rw [st]; rfl)))
    · split
      · exact h
      · exact keep (sendFin_stable (same rfl rfl rfl))
    · exact h
    · exact h
    · exact h
  | probePath mtu =>
    dsimp only [stepCore]
    repeat' (first
      | exact h
      | (refine keep (IssStable.trans (dispatch_stable ?_ c _) (IssStable.same rfl rfl rfl))
         exact same rfl rfl rfl)
      | split)
  | finishBatch => exact keep (holdAcks_stable _ _)
  | recover => exact closed rfl rfl rfl
  | reset => exact keep (abort_stable t)
  | deliver => exact keep (deliver_stable t)
  | dispatch count => exact keep (dispatch_stable (IssStable.refl t) c count)
  | poll => exact keep (poll_stable t c)
  | icmp e => exact keep (receiveIcmp_stable t e)
  | _ =>
    simp only [stepCore, quiet]
    repeat' (first
      | exact h
      | exact closed rfl rfl rfl
      | exact keep (abort_stable t)
      | split)

/-- A public step keeps the range, the clock and the finalizer included. -/
theorem step_issBelow (t : Tcb) (c : Choice) (time : Tick) (ev : Event) (h : t.IssBelow)
    (cycle : ev.IssInCycle) : (step t c time ev).1.IssBelow := by
  have h0 : (advance t time).IssBelow := h.congr rfl rfl rfl
  unfold step
  dsimp only
  apply (finalize_stable _ c _ _ _).below
  split
  · exact h0
  · exact stepCore_issBelow _ c ev h0 cycle

/-- A fresh TCB is CLOSED: it holds no sequence space. -/
theorem initial_issBelow (c : Tcb) (recovery : Bool) : (initial c recovery).IssBelow := by
  intro h
  cases h

/-- An event that moves no position carries no ISS. -/
theorem Event.Still.issInCycle {ev : Event} (still : ev.Still = true) : ev.IssInCycle := by
  cases ev <;> simp_all [Event.Still, Event.IssInCycle]

/-! ## Readers -/

/-- SND.UNA is at least `2^32` while the connection holds sequence space. -/
theorem Tcb.IssBelow.una {t : Tcb} (h : t.IssBelow) (holds : holdsSequence t.state = true) :
    2 ^ 32 ≤ t.sndUna :=
  (h holds).1.trans (h holds).2

/-- SND.NXT is at least `2^32` while the connection holds sequence space. -/
theorem Tcb.IssBelow.nxt {t : Tcb} (h : t.IssBelow) (wf : t.Wf)
    (holds : holdsSequence t.state = true) : 2 ^ 32 ≤ t.sndNext :=
  (h.una holds).trans wf.2.1.1

#print axioms startSyn_issBelow
#print axioms receiveSegment_issBelow
#print axioms stepCore_issBelow
#print axioms step_issBelow
#print axioms initial_issBelow

end TcpSpec
