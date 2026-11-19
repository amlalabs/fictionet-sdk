import Http1TcpAgreement.Receive

/-!
# One step of the connection

`step_flow`: every event, at any time, under any choice that does not
reuse a TIME-WAIT pair, moves the byte-stream history legally (`Flow`).

`step_still`: on a connection that is gone (`Dormant`), every event that
does not revive it gives no byte-stream event and leaves it gone.
-/

namespace Http1Tcp

open TcpSpec

set_option pp.structureInstances false

/-! ## Lists of results -/

/-- Dropping results that are no byte-stream event keeps the events. -/
theorem stream_filter (f : Effect → Bool) (keeps : ∀ e, eventOf e ≠ none → f e = true)
    (es : List Effect) : stream (es.filter f) = stream es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    by_cases hf : f e = true
    · rw [List.filter_cons_of_pos hf, stream_cons, stream_cons, ih]
    · have silent : eventOf e = none := by
        by_contra h
        exact hf (keeps e h)
      rw [List.filter_cons_of_neg hf, stream_cons, silent, ih]
      rfl

/-- Segments are no byte-stream events. -/
theorem stream_segments {α : Type} (g : α → Segment) (l : List α) :
    stream (l.map (fun s => Effect.segment (g s))) = [] := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    rw [List.map_cons, stream_cons, ih]
    rfl

theorem stream_snoc (l : List Effect) (x : Effect) :
    stream (l ++ [x]) = stream l ++ (eventOf x).toList := by
  rw [stream_append, stream_cons]
  simp

/-- A fold that appends each result, or a segment in its place, keeps the
byte-stream events. -/
theorem foldl_stream {β : Type} (f : β × List Effect → Effect → β × List Effect)
    (hf : ∀ acc e, stream (f acc e).2 = stream acc.2 ++ (eventOf e).toList) :
    ∀ (es : List Effect) (acc : β × List Effect),
      stream (es.foldl f acc).2 = stream acc.2 ++ stream es := by
  intro es
  induction es with
  | nil =>
    intro acc
    simp
  | cons e es ih =>
    intro acc
    rw [List.foldl_cons, ih, hf, stream_cons, List.append_assoc]

/-! ## The batch of arrivals and the timer bookkeeping -/

/-- RFC 9293 section 3.10.7.4: holding ACKs back holds segments back. What
the application is told is not delayed. -/
theorem holdAcks_stream (more : Bool) (r : Tcb × List Effect × Bool) :
    stream (holdAcks more r).2.1 = stream r.2.1 := by
  unfold holdAcks
  dsimp only
  split
  · dsimp only
    exact stream_filter _ (fun e h => by cases e <;> first | rfl | exact absurd rfl h) _
  · dsimp only
    rw [stream_append, stream_segments, List.nil_append]

theorem finishEffects_same (before t : Tcb) (effects : List Effect) :
    Same t (finishEffects before t effects).1 := by
  unfold finishEffects
  dsimp only
  apply foldl_keeps (fun acc : Tcb × List Effect => Same t acc.1)
  · intro acc effect kept
    cases effect <;> exact kept
  · exact Same.refl t

theorem finishEffects_stream (before t : Tcb) (effects : List Effect) :
    stream (finishEffects before t effects).2 = stream effects := by
  unfold finishEffects
  dsimp only
  rw [foldl_stream]
  · rw [stream_nil, List.nil_append]
    split
    · exact stream_filter _ (fun e h => by cases e <;> first | rfl | exact absurd rfl h) _
    · rfl
  · intro acc e
    cases e <;> exact stream_snoc _ _

theorem finalize_same (before : Tcb) (c : Choice) (refresh : Bool) (after : Tcb)
    (effects : List Effect) : Same after (finalize before c refresh after effects).1 := by
  unfold finalize
  dsimp only
  refine Same.trans (u := (finishEffects before _ _).1) ?_ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine Same.trans ?_ (finishEffects_same before _ _)
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- RFC 9293 section 3.8.3: the timer bookkeeping adds advice to IP and the
R1 report, and decorates segments. It adds no byte-stream event. -/
theorem finalize_stream (before : Tcb) (c : Choice) (refresh : Bool) (after : Tcb)
    (effects : List Effect) : stream (finalize before c refresh after effects).2 = stream effects := by
  have advice : ∀ b : Bool, stream (if b = true then [Effect.negativeAdvice] else []) = [] :=
    fun b => stream_optional _ _ rfl
  have problem : ∀ b : Bool, stream (if b = true then [Effect.deliveryProblem] else []) = [] :=
    fun b => stream_optional _ _ rfl
  unfold finalize
  dsimp only
  rw [finishEffects_stream, stream_append, stream_append, advice, problem, List.append_nil,
    List.append_nil]

/-! ## Every event moves the history legally -/

theorem receiveSegment_closed (t : Tcb) (c : Choice) (p : Segment) (iss : Int) (ce : Bool)
    (h : t.state = .closed) : receiveSegment t c p iss ce = (t, resetReply p, false) := by
  unfold receiveSegment quiet
  simp [h]

theorem stepCore_flow (t : Tcb) (c : Choice) (e : TcpSpec.Event)
    (off : c.reopenTimeWait = false) :
    Flow t (stream (stepCore t c e).2.1) (stepCore t c e).1 := by
  cases e with
  | activeOpen iss broadcastRemote =>
    simp only [stepCore, quiet]
    split
    · exact Flow.refl t
    · split
      · rename_i h
        exact startSyn_flow t iss false (by rcases h with h | h <;> rw [h] <;> rfl)
      · exact Flow.refl t
  | passiveOpen =>
    simp only [stepCore]
    split
    · rename_i h
      exact Flow.shift rfl rfl rfl (fun wf _ => wf.1 (by rw [h]; rfl)) (fun _ _ => rfl)
        (fun cl => by simp at cl)
    · exact Flow.refl t
  | request syn wait =>
    simp only [stepCore]
    split
    · rename_i h
      exact Flow.shift rfl rfl rfl (fun wf _ => wf.1 (by rw [h.1]; rfl)) (fun _ _ => rfl)
        (fun cl => by simp at cl)
    · exact Flow.refl t
  | accept iss =>
    simp only [stepCore]
    split
    · rename_i h
      split
      · refine Flow.first ?_ (receiveSegment_flow _ c _ iss false off)
          (fun d => absurd d.1 (by simp))
        exact Flow.shift rfl rfl rfl (fun wf _ => wf.1 (by rw [h]; rfl)) (fun _ _ => rfl)
          (fun cl => by simp at cl)
      · exact Flow.flushed t (e := .failed gone) rfl
    · exact Flow.refl t
  | reject =>
    simp only [stepCore, quiet]
    split
    · exact reject_flow t
    · exact Flow.refl t
  | write span urgent =>
    simp only [stepCore]
    repeat' split
    all_goals exact Flow.quiet rfl rfl rfl rfl
  | deliver => exact deliver_flow t
  | close =>
    simp only [stepCore, quiet]
    repeat' split
    all_goals first
      | exact Flow.refl t
      | exact reject_flow t
      | exact Flow.flushed t (e := .closed) rfl
      | (rw [sendFin_silent]
         refine Flow.past ?_ (sendFin_flow _)
         exact ⟨rfl, rfl, rfl, rfl, rfl⟩)
      | (rw [sendFin_silent]
         refine Flow.first ?_ (sendFin_flow _) (fun d => absurd d.1 (by simp))
         refine Flow.shift rfl rfl rfl (fun _ pr => by simp [pre] at pr) (fun wf f => ?_)
           (fun cl => by simp at cl)
         have gone := wf.2.1 f
         simp_all [readable])
  | reset => exact abort_flow t
  | segment a iss =>
    have log : ∀ (b : Bool) (n : Nat),
        stream (if b = true then [Effect.scaleClamped n] else []) = [] :=
      fun b n => stream_optional _ _ rfl
    simp only [stepCore]
    split
    · rw [holdAcks_stream]
      refine Flow.after ?_ (holdAcks_same _ _)
      dsimp only
      rw [stream_append, log, List.nil_append]
      refine Flow.after (u := (receiveSegment _ c a.segment iss a.ce).1) ?_
        ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      refine Flow.before ?_ (receiveSegment_flow _ c _ iss _ off)
      refine Same.trans ?_ (updatePath_same _ _)
      repeat' split
      all_goals exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rw [holdAcks_stream]
      exact Flow.after (Flow.refl t) (holdAcks_same _ _)
  | finishBatch =>
    simp only [stepCore]
    rw [holdAcks_stream]
    exact Flow.after (Flow.refl t) (holdAcks_same _ _)
  | dispatch count =>
    simp only [stepCore, quiet]
    rw [dispatch_silent]
    exact dispatch_flow t c count
  | poll => exact poll_flow t c
  | setNagle on =>
    simp only [stepCore]
    exact Flow.quiet rfl rfl rfl rfl
  | setThresholds r1 r2 =>
    simp only [stepCore]
    repeat' split
    all_goals exact Flow.quiet rfl rfl rfl rfl
  | setSynTimeout duration =>
    simp only [stepCore]
    repeat' split
    all_goals exact Flow.quiet rfl rfl rfl rfl
  | setUserTimeout duration =>
    simp only [stepCore]
    exact Flow.quiet rfl rfl rfl rfl
  | holdWindow on =>
    simp only [stepCore]
    repeat' split
    all_goals exact Flow.quiet rfl rfl rfl rfl
  | setKeepAlive on idle interval limit =>
    simp only [stepCore]
    repeat' split
    all_goals exact Flow.quiet rfl rfl rfl rfl
  | setReports on =>
    simp only [stepCore]
    exact Flow.quiet rfl rfl rfl rfl
  | setDiffserv value =>
    simp only [stepCore]
    repeat' split
    all_goals exact Flow.quiet rfl rfl rfl rfl
  | setTtl value =>
    simp only [stepCore]
    exact Flow.quiet rfl rfl rfl rfl
  | setSourceRoute route =>
    simp only [stepCore]
    repeat' split
    all_goals exact Flow.quiet rfl rfl rfl rfl
  | status =>
    simp only [stepCore]
    repeat' split
    all_goals exact Flow.quiet rfl rfl rfl rfl
  | urgentStatus =>
    simp only [stepCore]
    exact Flow.quiet rfl rfl rfl rfl
  | icmp error => exact receiveIcmp_flow t error
  | pathMtu mtu =>
    simp only [stepCore]
    repeat' split
    all_goals exact Flow.quiet rfl rfl rfl rfl
  | probePath mtu =>
    simp only [stepCore]
    repeat' split
    all_goals first
      | exact Flow.refl t
      | (rw [dispatch_silent]
         refine Flow.then (u := (dispatch (updatePath t mtu) c _).1) ?_
           (Keeps.flow ⟨rfl, rfl, rfl, rfl, rfl⟩) (fun d => ?_)
         · refine Flow.past ?_ (dispatch_flow _ c _)
           exact ⟨rfl, rfl, rfl, rfl, rfl⟩
         · exact ⟨d.1, d.2.1, d.2.2.1, by simp [d.2.2.2]⟩)
  | illegalOptions =>
    simp only [stepCore, quiet]
    split
    · exact abort_flow t
    · exact Flow.refl t
  | recover =>
    exact Flow.over (e := .failed gone) rfl ⟨rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl⟩

/-- One event at one time (`TcpSpec.step`). -/
theorem step_flow (t : Tcb) (c : Choice) (time : Tick) (e : TcpSpec.Event)
    (off : c.reopenTimeWait = false) :
    Flow t (stream (step t c time e).2) (step t c time e).1 := by
  unfold step
  dsimp only
  rw [finalize_stream]
  refine Flow.after ?_ (finalize_same _ c _ _ _)
  refine Flow.before (u := advance t time) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ?_
  split
  · exact Flow.refl _
  · exact stepCore_flow _ c e off

/-! ## A connection that is gone stays gone -/

theorem retransmitHead_idle (t : Tcb) (h : t.outstanding = []) :
    (retransmitHead t).1.outstanding = [] := by
  have same : retransmitHead t = (t, []) := by
    unfold retransmitHead
    simp only [h]
  rw [same]
  exact h

theorem poll_still (t : Tcb) (c : Choice) (d : Dormant t) :
    stream (poll t c).2 = [] ∧ Dormant (poll t c).1 := by
  delta poll
  by_cases h0 : t.state = .pending ∧ due t.now t.pendingUntil
  · have st := h0.1
    rw [d.1] at st
    cases st
  rw [ite_eq_right h0]
  by_cases h1 : due t.now t.applicationDeadline
  · rw [d.2.2.1] at h1
    simp [due] at h1
  rw [ite_eq_right h1]
  by_cases h2 : failureReady t ∧ due t.now t.userDeadline
  · have ready := h2.1
    simp [failureReady, d.2.2.2] at ready
  rw [ite_eq_right h2]
  by_cases h3 : t.state = .timeWait ∧ due t.now t.timeWaitUntil
  · have st := h3.1
    rw [d.1] at st
    cases st
  rw [ite_eq_right h3]
  by_cases h4 : due t.now t.retransmitAt ∧ t.sndUna < t.sndNext
  · rw [ite_eq_left h4]
    dsimp only
    refine ⟨retransmitHead_silent _, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · exact (retransmitHead_keeps _).1.trans d.1
    · exact (retransmitHead_keeps _).2.1.trans d.2.1.1
    · exact (retransmitHead_keeps _).2.2.1.trans d.2.1.2.1
    · exact (retransmitHead_keeps _).2.2.2.1.trans d.2.1.2.2
    · exact (retransmitHead_keeps _).2.2.2.2.trans d.2.2.1
    · dsimp only
      rw [retransmitHead_idle]
      exact d.2.2.2
  rw [ite_eq_right h4]
  by_cases h5 : due t.now t.ackDue
  · rw [ite_eq_left h5]
    exact ⟨rfl, d⟩
  rw [ite_eq_right h5]
  by_cases h6 : persisting t ∧ due t.now t.probeAt
  · have busy := h6.1
    simp [persisting, sending, d.1] at busy
  rw [ite_eq_right h6]
  by_cases h7 : due t.now t.overrideAt
  · rw [ite_eq_left h7]
    dsimp only
    rw [dispatch_closed]
    · exact ⟨rfl, Same.dormant ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ d⟩
    · exact d.1
  rw [ite_eq_right h7]
  by_cases h8 : keepAliveEligible t ∧ due t.now t.keepAt
  · have alive := h8.1
    simp [keepAliveEligible, d.1] at alive
  rw [ite_eq_right h8]
  exact ⟨rfl, d⟩

/-- Close a goal about a result that is the TCB itself or an update of
other fields, or sits in a branch a CLOSED connection does not take. -/
macro "still_leaf" d:ident : tactic => `(tactic| first
  | exact ⟨rfl, $d⟩
  | exact ⟨rfl, Same.dormant ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ $d⟩
  | (exfalso; simp_all [writable, synchronized]; done))

theorem stepCore_still (t : Tcb) (c : Choice) (e : TcpSpec.Event) (d : Dormant t)
    (live : revives e = false) :
    stream (stepCore t c e).2.1 = [] ∧ Dormant (stepCore t c e).1 := by
  have closed := d.1
  cases e with
  | activeOpen iss broadcastRemote => simp [revives] at live
  | passiveOpen => simp [revives] at live
  | request syn wait => simp [revives] at live
  | setUserTimeout duration => simp [revives] at live
  | recover => simp [revives] at live
  | accept iss =>
    simp only [stepCore]
    repeat' split
    all_goals still_leaf d
  | reject =>
    simp only [stepCore, quiet]
    repeat' split
    all_goals still_leaf d
  | write span urgent =>
    simp only [stepCore]
    repeat' split
    all_goals still_leaf d
  | deliver =>
    have same : deliver t = (t, []) := by
      unfold deliver
      simp [d.2.1.1, d.2.1.2.1]
    show stream (deliver t).2 = [] ∧ Dormant (deliver t).1
    rw [same]
    exact ⟨rfl, d⟩
  | close =>
    simp only [stepCore, quiet]
    repeat' split
    all_goals still_leaf d
  | reset =>
    have same : abort t = (t, [.error .nonexistent]) := by
      simp [abort, closed]
    show stream (abort t).2 = [] ∧ Dormant (abort t).1
    rw [same]
    exact ⟨rfl, d⟩
  | segment a iss =>
    have log : ∀ (b : Bool) (n : Nat),
        stream (if b = true then [Effect.scaleClamped n] else []) = [] :=
      fun b n => stream_optional _ _ rfl
    have routed : ∀ x : Tcb, Same t x → Dormant (updatePath x x.pathMtu) :=
      fun x s => Same.dormant (s.trans (updatePath_same _ _)) d
    simp only [stepCore]
    split
    · rw [holdAcks_stream]
      refine ⟨?_, Same.dormant (holdAcks_same _ _) ?_⟩
      · dsimp only
        rw [stream_append, log, List.nil_append, receiveSegment_closed]
        · exact resetReply_silent _
        · refine (routed _ ?_).1
          repeat' split
          all_goals exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      · dsimp only
        rw [receiveSegment_closed]
        · refine Same.dormant ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (routed _ ?_)
          repeat' split
          all_goals exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · refine (routed _ ?_).1
          repeat' split
          all_goals exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rw [holdAcks_stream]
      exact ⟨rfl, Same.dormant (holdAcks_same _ _) d⟩
  | finishBatch =>
    simp only [stepCore]
    rw [holdAcks_stream]
    exact ⟨rfl, Same.dormant (holdAcks_same _ _) d⟩
  | dispatch count =>
    simp only [stepCore, quiet]
    rw [dispatch_closed t c count closed]
    exact ⟨rfl, d⟩
  | poll => exact poll_still t c d
  | setNagle on =>
    simp only [stepCore]
    still_leaf d
  | setThresholds r1 r2 =>
    simp only [stepCore]
    repeat' split
    all_goals still_leaf d
  | setSynTimeout duration =>
    simp only [stepCore]
    repeat' split
    all_goals still_leaf d
  | holdWindow on =>
    simp only [stepCore]
    repeat' split
    all_goals still_leaf d
  | setKeepAlive on idle interval limit =>
    simp only [stepCore]
    repeat' split
    all_goals still_leaf d
  | setReports on =>
    simp only [stepCore]
    still_leaf d
  | setDiffserv value =>
    simp only [stepCore]
    repeat' split
    all_goals still_leaf d
  | setTtl value =>
    simp only [stepCore]
    still_leaf d
  | setSourceRoute route =>
    simp only [stepCore]
    repeat' split
    all_goals still_leaf d
  | status =>
    simp only [stepCore]
    repeat' split
    all_goals still_leaf d
  | urgentStatus =>
    simp only [stepCore]
    still_leaf d
  | icmp error =>
    have same : receiveIcmp t error = (t, []) := by
      unfold receiveIcmp
      simp [closed]
    show stream (receiveIcmp t error).2 = [] ∧ Dormant (receiveIcmp t error).1
    rw [same]
    exact ⟨rfl, d⟩
  | pathMtu mtu =>
    simp only [stepCore]
    repeat' split
    all_goals still_leaf d
  | probePath mtu =>
    simp only [stepCore]
    repeat' split
    all_goals first
      | exact ⟨rfl, d⟩
      | (rw [dispatch_closed (updatePath t mtu) c _ closed]
         exact ⟨rfl, d.1, d.2.1, d.2.2.1, by simp [updatePath, d.2.2.2]⟩)
  | illegalOptions =>
    simp only [stepCore, quiet]
    repeat' split
    all_goals still_leaf d

theorem step_still (t : Tcb) (c : Choice) (time : Tick) (e : TcpSpec.Event) (d : Dormant t)
    (live : revives e = false) :
    stream (step t c time e).2 = [] ∧ Dormant (step t c time e).1 := by
  have moved : Dormant (advance t time) := Same.dormant ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ d
  unfold step
  dsimp only
  rw [finalize_stream]
  refine ⟨?_, Same.dormant (finalize_same _ c _ _ _) ?_⟩
  · split
    · rfl
    · exact (stepCore_still _ c e moved live).1
  · split
    · exact moved
    · exact (stepCore_still _ c e moved live).2

#print axioms step_flow
#print axioms step_still

end Http1Tcp
