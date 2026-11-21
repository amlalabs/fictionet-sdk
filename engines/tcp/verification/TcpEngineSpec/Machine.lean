import TcpEngineSpec.Invariant

/-!
Facts about the engine that the relation to the Rust engine needs, stated
over the spec alone (no translation imported):

- an acknowledgment taken with a full retransmission queue moves SND.UNA to
  it and frees a place (`full_queue_ack_frees`, `receiveAck_sndUna`,
  `full_queue_takes_ack`), RFC 9293 sections 3.8.1 and 3.10.7.4;
- which functions keep a connection out of SYN-RECEIVED: only `startSyn`
  (from LISTEN or the TIME-WAIT reuse of section 3.6) and a SYN in SYN-SENT
  enter it.
-/

namespace TcpSpec

set_option pp.structureInstances false

/-! ## A full retransmission queue still takes acknowledgments -/

/-- RFC 9293 section 3.10.7.4, fifth step: an acceptable ACK that covers an
    entry sets SND.UNA to it and removes that entry, so the queue has a free
    place after `ackAdvance`. -/
theorem full_queue_ack_frees (t : Tcb) (c : Choice) (p : Segment) (ack : Int)
    (full : t.outstanding.length = t.sentCapacity)
    (covers : ∃ s ∈ t.outstanding, s.start + s.length ≤ ack)
    (inside : t.sndUna < ack ∧ ack ≤ t.sndNext) :
    (ackAdvance t c p ack).sndUna = ack ∧
      (ackAdvance t c p ack).outstanding.length < t.sentCapacity := by
  unfold ackAdvance
  dsimp only
  simp only [inside, and_self, ↓reduceIte]
  refine ⟨trivial, ?_⟩
  rw [List.length_map, ← full]
  obtain ⟨s, mem, le⟩ := covers
  apply List.length_filter_lt_length_iff_exists.mpr
  exact ⟨s, mem, by simp only [decide_eq_true_eq, not_lt]; exact le⟩

theorem sendFin_sndUna (t : Tcb) : (sendFin t).1.sndUna = t.sndUna := by
  unfold sendFin; split <;> rfl

theorem dispatch_sndUna (t : Tcb) (c : Choice) (n : Nat) : (dispatch t c n).1.sndUna = t.sndUna := by
  unfold dispatch; dsimp only; split <;> rw [sendFin_sndUna]

theorem retransmitHead_sndUna (t : Tcb) : (retransmitHead t).1.sndUna = t.sndUna := by
  unfold retransmitHead
  repeat' (first | rfl | (dsimp only) | split)

theorem reactEcn_sndUna (before after : Tcb) (p : Segment) :
    (reactEcn before after p).sndUna = after.sndUna := by
  unfold reactEcn; split
  · rfl
  · dsimp only; split <;> rfl

theorem ackWindow_sndUna (t : Tcb) (p : Segment) (ack : Int) (u : Tcb) :
    (ackWindow t p ack u).sndUna = u.sndUna := by
  unfold ackWindow; split <;> rfl

theorem ackFin_sndUna (t : Tcb) (ack : Int) (u : Tcb) : (ackFin t ack u).sndUna = u.sndUna := by
  unfold ackFin; split
  · split <;> rfl
  · rfl

/-- RFC 9293 section 3.10.7.4, fifth step: an ACK with SND.UNA < SEG.ACK =<
    SND.NXT is taken whatever the queue holds: afterwards SND.UNA is SEG.ACK.
    The window update, the FIN states and any send that follows leave it. -/
theorem receiveAck_sndUna (t : Tcb) (c : Choice) (p : Segment) (ack : Int)
    (inside : t.sndUna < ack ∧ ack ≤ t.sndNext) : (receiveAck t c p ack).1.sndUna = ack := by
  have notDup : isDuplicateAck t p ack = false := by
    unfold isDuplicateAck
    have : ¬ack = t.sndUna := by omega
    simp [this]
  have advanced : (ackAdvance t c p ack).sndUna = ack := by
    unfold ackAdvance; dsimp only
    simp only [inside, and_self, ↓reduceIte]
  have u : (ackFin t ack (ackWindow t p ack (reactEcn t (ackAdvance t c p ack) p))).sndUna = ack := by
    rw [ackFin_sndUna, ackWindow_sndUna, reactEcn_sndUna, advanced]
  unfold receiveAck
  dsimp only
  simp only [notDup, Bool.false_and, false_and, ↓reduceIte, Bool.false_or, Bool.false_eq_true]
  split
  · dsimp only; rw [dispatch_sndUna]; exact u
  · exact u

/-- RFC 9293 sections 3.8.1 and 3.10.7.4: with every place of the
    retransmission queue taken, an ACK that covers an entry is taken and
    leaves a free place, outside fast recovery. In fast recovery (RFC 5681
    section 3.2) the same ACK may send new data at once, which can take the
    freed place again; SND.UNA still reaches the ACK (`receiveAck_sndUna`). -/
theorem full_queue_takes_ack (t : Tcb) (c : Choice) (p : Segment) (ack : Int)
    (full : t.outstanding.length = t.sentCapacity)
    (covers : ∃ s ∈ t.outstanding, s.start + s.length ≤ ack)
    (inside : t.sndUna < ack ∧ ack ≤ t.sndNext)
    (calm : t.congestion.fastRecovery = false) :
    (receiveAck t c p ack).1.sndUna = ack ∧
      (receiveAck t c p ack).1.outstanding.length < t.sentCapacity := by
  refine ⟨receiveAck_sndUna t c p ack inside, ?_⟩
  have notDup : isDuplicateAck t p ack = false := by
    unfold isDuplicateAck
    have : ¬ack = t.sndUna := by omega
    simp [this]
  have frees := (full_queue_ack_frees t c p ack full covers inside).2
  have cap : 0 < t.sentCapacity := by
    obtain ⟨s, mem, _⟩ := covers
    rw [← full]; exact List.length_pos_of_mem mem
  unfold receiveAck
  dsimp only
  simp only [notDup, calm, Bool.false_and, false_and, ↓reduceIte,
    Bool.false_eq_true, Bool.or_false]
  -- reactEcn and ackWindow leave the queue; ackFin leaves it or flushes it.
  have ecn : (reactEcn t (ackAdvance t c p ack) p).outstanding =
      (ackAdvance t c p ack).outstanding := by
    unfold reactEcn; split
    · rfl
    · dsimp only; split <;> rfl
  have win : ∀ u, (ackWindow t p ack u).outstanding = u.outstanding := by
    intro u; unfold ackWindow; split <;> rfl
  unfold ackFin
  split
  · split
    · dsimp only; rw [win, ecn]; exact frees
    · unfold enterTimeWait; dsimp only; rw [win, ecn]; exact frees
    · unfold flush; dsimp only; simpa using cap
    · rw [win, ecn]; exact frees
  · rw [win, ecn]; exact frees

/-- The premises of `full_queue_takes_ack` hold together: a four-entry queue
    holding all four places, and an ACK covering its first entry. -/
example : ∃ (t : Tcb) (ack : Int), t.outstanding.length = t.sentCapacity ∧
    (∃ s ∈ t.outstanding, s.start + s.length ≤ ack) ∧ (t.sndUna < ack ∧ ack ≤ t.sndNext) ∧
    t.congestion.fastRecovery = false ∧ t.sentCapacity = 4 := by
  let e : Nat → Sent := fun i => { start := 1 + 100 * i, data := List.replicate 100 0 }
  let t : Tcb := {
    sentCapacity := 4
    outstanding := [e 0, e 1, e 2, e 3]
    sndUna := 1
    sndNext := 401 }
  refine ⟨t, 101, rfl, ⟨e 0, by simp [t], ?_⟩, ⟨by decide, by decide⟩, rfl, rfl⟩
  simp [e, Sent.length]

/-- If-then-else over results whose state is not SYN-RECEIVED. -/
theorem ite_ns2 {c : Prop} [Decidable c] {a b : Tcb × List Effect}
    (ha : a.1.state ≠ .synReceived) (hb : b.1.state ≠ .synReceived) :
    (if c then a else b).1.state ≠ .synReceived := by
  split <;> assumption

/-- RFC 9293 section 3.10.7.4 (MUST-59): the segments deferred to the end of
    a batch are output the engine holds, so they fit the IP capacity. The
    Rust keeps them in an array of `DEFER` places with `IPQ ≤ DEFER`
    (`valid`), so its push past `DEFER` cannot happen while `Fits` holds. -/
theorem deferred_fits (e : Engine) (fits : e.Fits) :
    e.tcb.deferredSegments.length ≤ e.ipCapacity := by
  have ip := fits.1
  split at ip <;> omega

/-! ## Every entry added to the retransmission queue has a place

RFC 9293 sections 3.8.1 and 3.10.7.4: each function that adds an entry
does so only while the queue has a free place, so the Rust ring of `SENT`
places (`sentCapacity = SENT`) never drops a push. -/

/-- `sendFin` adds at most one entry, and only into a free place. -/
theorem sendFin_push (t : Tcb) :
    (sendFin t).1.outstanding = t.outstanding ∨
      (t.outstanding.length < t.sentCapacity ∧
        ∃ s, (sendFin t).1.outstanding = t.outstanding ++ [s]) := by
  unfold sendFin
  split
  · rename_i ready
    right
    refine ⟨?_, _, rfl⟩
    simp only [finReady, Bool.and_eq_true, decide_eq_true_eq] at ready
    exact ready.2
  · exact Or.inl rfl

/-- `dispatch` adds a text entry only into a free place, then the FIN
    only into a further free place. -/
theorem dispatch_push (t : Tcb) (c : Choice) (n : Nat) :
    (dispatch t c n).1.outstanding = t.outstanding ∨
      (t.outstanding.length < t.sentCapacity ∧
        ∃ s, (dispatch t c n).1.outstanding = t.outstanding ++ [s]) ∨
      (t.outstanding.length + 1 < t.sentCapacity ∧
        ∃ s s', (dispatch t c n).1.outstanding = t.outstanding ++ [s, s']) := by
  unfold dispatch
  dsimp only
  split
  · rename_i may
    have free : t.outstanding.length < t.sentCapacity := may.2.2.2.2.2.2.2.2.2
    have key : ∀ (u : Tcb) (s0 : Sent), u.outstanding = t.outstanding ++ [s0] →
        u.sentCapacity = t.sentCapacity →
        (sendFin u).1.outstanding = t.outstanding ∨
          (t.outstanding.length < t.sentCapacity ∧
            ∃ s, (sendFin u).1.outstanding = t.outstanding ++ [s]) ∨
          (t.outstanding.length + 1 < t.sentCapacity ∧
            ∃ s s', (sendFin u).1.outstanding = t.outstanding ++ [s, s']) := by
      intro u s0 hu cap
      rcases sendFin_push u with same | ⟨room, s', hs'⟩
      · exact Or.inr (Or.inl ⟨free, s0, by rw [same, hu]⟩)
      · refine Or.inr (Or.inr ⟨?_, s0, s', ?_⟩)
        · rw [hu, cap] at room; simpa using room
        · rw [hs', hu]; simp
    exact key _ _ rfl rfl
  · rcases sendFin_push t with same | ⟨room, s', hs'⟩
    · exact Or.inl same
    · exact Or.inr (Or.inl ⟨room, s', hs'⟩)

/-- `retransmitHead` splits an entry, adding one, only into a free place. -/
theorem retransmitHead_push (t : Tcb) :
    (retransmitHead t).1.outstanding.length ≤ t.outstanding.length ∨
      (t.outstanding.length < t.sentCapacity ∧
        (retransmitHead t).1.outstanding.length = t.outstanding.length + 1) := by
  rcases retransmitHead_cases t with same | ⟨s, rest, kept, tail, timing, last, hs, hr, _, _, split⟩
  · exact Or.inl (by rw [same])
  · rw [hr, hs]
    rcases split with none | ⟨one, _, free⟩
    · left; subst none; simp
    · right
      refine ⟨by rw [hs] at free; exact free, ?_⟩
      subst one; simp

/-- A zero-window probe adds its entry only while nothing is outstanding
    (`persisting`), so a place is free. -/
theorem zeroWindowProbe_place (t : Tcb) (wf : t.Wf) (persist : persisting t = true) :
    t.outstanding.length < t.sentCapacity := by
  rw [persisting_empty t wf persist]
  exact wf.1.1

/-! ## What keeps a connection out of SYN-RECEIVED

Only `startSyn` (from LISTEN or the TIME-WAIT reuse of RFC 9293 section 3.6,
`canReopen`) and a SYN in SYN-SENT enter SYN-RECEIVED, so no function below
takes any other state there. -/

theorem flush_state (t : Tcb) (s : State) : (flush t s).state = s := rfl
theorem enterTimeWait_state (t : Tcb) : (enterTimeWait t).state = .timeWait := rfl
theorem returnToListen_state (t : Tcb) : (returnToListen t).state = .listen := rfl

/-- Case splits through a function whose result keeps the state, sets it to
    a constant, or flushes. -/
macro "keep_state" : tactic => `(tactic|
  repeat' (first | assumption | contradiction | decide | rfl | (dsimp only) |
    (simp only [flush_state, enterTimeWait_state, returnToListen_state, ne_eq, reduceCtorEq,
      not_false_eq_true]) | split))

theorem sendFin_ns (t : Tcb) (h : t.state ≠ .synReceived) : (sendFin t).1.state ≠ .synReceived := by
  unfold sendFin; keep_state

theorem dispatch_ns (t : Tcb) (c : Choice) (n : Nat) (h : t.state ≠ .synReceived) :
    (dispatch t c n).1.state ≠ .synReceived := by
  unfold dispatch; dsimp only; split
  · exact sendFin_ns _ h
  · exact sendFin_ns _ h

theorem retransmitHead_state (t : Tcb) : (retransmitHead t).1.state = t.state := by
  unfold retransmitHead
  repeat' (first | rfl | (dsimp only) | split)

theorem ackAdvance_state (t : Tcb) (c : Choice) (p : Segment) (ack : Int) :
    (ackAdvance t c p ack).state = t.state := by
  unfold ackAdvance; dsimp only; split
  · obtain ⟨_, _, hs⟩ := takeTimestampSample_shape t p ack
    rw [hs]
  · rfl

theorem receiveAck_ns (t : Tcb) (c : Choice) (p : Segment) (ack : Int)
    (h : t.state ≠ .synReceived) : (receiveAck t c p ack).1.state ≠ .synReceived := by
  have adv : (ackAdvance t c p ack).state ≠ .synReceived := by rw [ackAdvance_state]; exact h
  have ecn : (reactEcn t (ackAdvance t c p ack) p).state ≠ .synReceived := by
    unfold reactEcn; keep_state
  have win : ∀ u : Tcb, u.state ≠ .synReceived → (ackWindow t p ack u).state ≠ .synReceived := by
    intro u hu; unfold ackWindow; keep_state
  have fin : ∀ u : Tcb, u.state ≠ .synReceived → (ackFin t ack u).state ≠ .synReceived := by
    intro u hu; unfold ackFin; keep_state
  have u := fin _ (win _ ecn)
  have head : ∀ v : Tcb, v.state ≠ .synReceived → (retransmitHead v).1.state ≠ .synReceived := by
    intro v hv; rw [retransmitHead_state]; exact hv
  unfold receiveAck
  dsimp only
  split
  · apply dispatch_ns
    split
    · exact head _ u
    · exact u
  · split
    · exact head _ u
    · exact u

theorem settleFin_ns (v : Tcb) (h : v.state ≠ .synReceived) : (settleFin v).state ≠ .synReceived := by
  unfold settleFin; keep_state

theorem takeFin_ns (t : Tcb) (h : t.state ≠ .synReceived) : (takeFin t).state ≠ .synReceived := by
  unfold takeFin
  apply settleFin_ns
  show (match t.state with
      | .established => State.closeWait
      | .finWaitOne => .closing
      | .finWaitTwo => .timeWait
      | state => state) ≠ .synReceived
  split
  · decide
  · decide
  · decide
  · assumption

theorem receiveFin_ns (t : Tcb) (p : Segment) (h : t.state ≠ .synReceived) :
    (receiveFin t p).1.state ≠ .synReceived := by
  have taken := takeFin_ns t h
  unfold receiveFin
  keep_state

theorem receiveData_ns (t : Tcb) (p : Segment) (h : t.state ≠ .synReceived) :
    (receiveData t p).1.state ≠ .synReceived := by
  have urgent : (receiveUrgent t p).1.state = t.state := by
    unfold receiveUrgent
    repeat' (first | rfl | (dsimp only) | split)
  have text : ∀ u : Tcb, (receiveText u p).1.state = u.state := by
    intro u; unfold receiveText
    repeat' (first | rfl | (dsimp only) | split)
  have u1 : (receiveUrgent t p).1.state ≠ .synReceived := by rw [urgent]; exact h
  unfold receiveData
  dsimp only
  apply receiveFin_ns
  rw [text]
  keep_state

theorem acknowledge_state (t : Tcb) (c : Choice) (need : AckNeed) :
    (acknowledge t c need).1.state = t.state := by
  unfold acknowledge
  repeat' (first | rfl | split)

theorem completeAck_ns (t : Tcb) (c : Choice) (p : Segment) (ack : Int)
    (h : t.state ≠ .synReceived) : (completeAck t c p ack).1.state ≠ .synReceived := by
  have started : (ackStart t c ack).state ≠ .synReceived := by
    unfold ackStart
    simp only [h, ↓reduceIte]
    split
    · obtain ⟨_, _, _, hs⟩ := finishHandshake_shape t c
      rw [hs]; exact h
    · exact h
  have acked := receiveAck_ns _ c p ack started
  have retained : (retainedData t ack (receiveAck (ackStart t c ack) c p ack).1).1.state ≠
      .synReceived := by
    unfold retainedData; split
    · split
      · exact acked
      · exact receiveData_ns _ _ acked
    · exact acked
  unfold completeAck
  simp only [h, ↓reduceIte]
  rw [acknowledge_state]
  exact receiveData_ns _ _ retained

theorem receiveAccepted_ns (t : Tcb) (c : Choice) (p : Segment) (h : t.state ≠ .synReceived) :
    (receiveAccepted t c p).1.state ≠ .synReceived := by
  unfold receiveAccepted
  split
  · exact h
  · split
    · exact h
    · exact h
    · exact completeAck_ns _ _ _ _ h

theorem receiveSynchronized_ns (t : Tcb) (c : Choice) (p : Segment) (ce : Bool)
    (h : t.state ≠ .synReceived) : (receiveSynchronized t c p ce).1.state ≠ .synReceived := by
  have recent : (updateRecent t p).state = t.state := by
    unfold updateRecent
    repeat' (first | rfl | split)
  have accepted : ∀ u : Tcb, u.state = t.state → (receiveAccepted u c (trimSyn t p)).1.state ≠
      .synReceived := fun u hu => receiveAccepted_ns _ _ _ (by rw [hu]; exact h)
  unfold receiveSynchronized
  split
  · exact h
  split
  · exact h
  split
  · split
    · unfold quiet receiveReset; keep_state
    · split
      · unfold quiet challenge; keep_state
      · exact h
  split
  · unfold quiet challenge; keep_state
  split
  · simp only [enterTimeWait]; decide
  split
  · exact h
  split
  · simp only [returnToListen]; decide
  dsimp only
  apply accepted
  split
  · dsimp only; exact recent
  · exact recent

theorem poll_ns (t : Tcb) (c : Choice) (h : t.state ≠ .synReceived) :
    (poll t c).1.state ≠ .synReceived := by
  have head : ∀ v : Tcb, v.state = t.state → (retransmitHead v).1.state ≠ .synReceived := by
    intro v hv; rw [retransmitHead_state, hv]; exact h
  have flushed : ∀ s : State, s ≠ .synReceived → ∀ fx : List Effect,
      ((flush t s, fx) : Tcb × List Effect).1.state ≠ .synReceived := fun s hs _ => hs
  have probe : (zeroWindowProbe t).1.state ≠ .synReceived := by
    unfold zeroWindowProbe; keep_state
  have keep : (sendKeepAlive t c).1.state ≠ .synReceived := by
    unfold sendKeepAlive; keep_state
  unfold poll
  refine ite_ns2 (flushed _ (by decide) _) (ite_ns2 (flushed _ (by decide) _)
    (ite_ns2 (flushed _ (by decide) _) (ite_ns2 (flushed _ (by decide) _)
    (ite_ns2 ?_ (ite_ns2 h (ite_ns2 probe (ite_ns2 ?_ (ite_ns2 keep h))))))))
  · dsimp only
    split
    · exact head _ rfl
    · exact head _ rfl
  · dsimp only; exact dispatch_ns _ _ _ h

theorem abort_ns (t : Tcb) (h : t.state ≠ .synReceived) : (abort t).1.state ≠ .synReceived := by
  unfold abort reject; keep_state

theorem holdAcks_state (more : Bool) (r : Tcb × List Effect × Bool) :
    (holdAcks more r).1.state = r.1.state := by
  unfold holdAcks; split <;> rfl

/-! ## Only an arrival takes SYN-RECEIVED back to LISTEN

RFC 9293 section 3.10.7.4: a passive SYN-RECEIVED connection returns to
LISTEN only on a reset or a SYN (`returnToListen`, from `receiveSegment`).
Every other event keeps the state, flushes to CLOSED or sends a FIN, so
`enqueue` restores a saved TIME-WAIT TCB (section 3.6) only on an arrival. -/

theorem ite_nl2 {c : Prop} [Decidable c] {a b : Tcb × List Effect}
    (ha : a.1.state ≠ .listen) (hb : b.1.state ≠ .listen) :
    (if c then a else b).1.state ≠ .listen := by
  split <;> assumption

theorem sendFin_nl (t : Tcb) (h : t.state ≠ .listen) : (sendFin t).1.state ≠ .listen := by
  unfold sendFin; keep_state

theorem dispatch_nl (t : Tcb) (c : Choice) (n : Nat) (h : t.state ≠ .listen) :
    (dispatch t c n).1.state ≠ .listen := by
  unfold dispatch; dsimp only; split
  · exact sendFin_nl _ h
  · exact sendFin_nl _ h

theorem poll_nl (t : Tcb) (c : Choice) (h : t.state ≠ .listen) :
    (poll t c).1.state ≠ .listen := by
  have head : ∀ v : Tcb, v.state = t.state → (retransmitHead v).1.state ≠ .listen := by
    intro v hv; rw [retransmitHead_state, hv]; exact h
  have flushed : ∀ fx : List Effect, ((flush t, fx) : Tcb × List Effect).1.state ≠ .listen :=
    fun _ => by simp [flush_state]
  have probe : (zeroWindowProbe t).1.state ≠ .listen := by
    unfold zeroWindowProbe; keep_state
  have keep : (sendKeepAlive t c).1.state ≠ .listen := by
    unfold sendKeepAlive; keep_state
  unfold poll
  refine ite_nl2 (flushed _) (ite_nl2 (flushed _) (ite_nl2 (flushed _) (ite_nl2 (flushed _)
    (ite_nl2 ?_ (ite_nl2 h (ite_nl2 probe (ite_nl2 ?_ (ite_nl2 keep h))))))))
  · dsimp only
    split
    · exact head _ rfl
    · exact head _ rfl
  · dsimp only; exact dispatch_nl _ _ _ h

/-- From SYN-RECEIVED, no event but an arrival reaches LISTEN. -/
theorem step_synReceived_nl (t : Tcb) (c : Choice) (time : Tick) (e : Event)
    (notSeg : ∀ a iss, e ≠ .segment a iss) (h : t.state = .synReceived) :
    (step t c time e).1.state ≠ .listen := by
  unfold step
  dsimp only
  rw [finalize_state]
  have w : (advance t time).state = .synReceived := h
  generalize advance t time = u at w ⊢
  have nl : u.state ≠ .listen := by rw [w]; decide
  split
  · exact nl
  · cases e with
    | segment a iss => exact absurd rfl (notSeg a iss)
    | close =>
      simp only [stepCore, w, quiet]
      exact sendFin_nl _ (by simp)
    | reset =>
      simp only [stepCore, quiet, abort, w]
      simp [flush_state]
    | illegalOptions =>
      simp only [stepCore]
      split
      · simp only [quiet, abort, w]
        simp [flush_state]
      · exact nl
    | dispatch n => exact dispatch_nl _ _ _ nl
    | poll => exact poll_nl _ _ nl
    | finishBatch => simp only [stepCore]; rw [holdAcks_state]; exact nl
    | consumed n =>
      simp only [stepCore, quiet, consume]
      keep_state
    | deliver =>
      simp only [stepCore, quiet, deliver]
      keep_state
    | icmp er =>
      simp only [stepCore, quiet, receiveIcmp]
      keep_state
    | probePath mtu =>
      simp only [stepCore]
      by_cases hc : (if u.ipv6 then 1280 else 68) ≤ mtu ∧ mtu ≤ (if u.ipv6 then 65575 else 65535)
      · rw [ite_eq_left hc]
        show (dispatch (updatePath u mtu) c (payloadLimit (updatePath u mtu))).1.state ≠ .listen
        exact dispatch_nl _ _ _ nl
      · rw [ite_eq_right hc]
        exact nl
    | recover => simp [stepCore, flush_state]
    | _ => simp only [stepCore, w, updatePath]; keep_state

#print axioms full_queue_takes_ack
#print axioms deferred_fits
#print axioms dispatch_push
#print axioms retransmitHead_push

end TcpSpec
