import Http1TcpAgreement.Flow

/-!
# The handlers that speak: text, the FIN, resets, timeouts and segments

`Flow` for every handler that gives a byte-stream event or moves the text
held: `deliver` (the only source of `.data`), `receiveFin` and `deliver`
(the two sources of `.endOfStream`), and each termination. Then the
segment path, down from `receiveSegment`.

`Still t w u`: on a connection that is gone the handler gives nothing and
leaves it gone. It is proved for the handlers that run after a termination
inside one step.
-/

namespace Http1Tcp

open TcpSpec

set_option pp.structureInstances false

/-- On a dormant TCB the handler gives no event and leaves it dormant. -/
def Still (t : Tcb) (w : List Ev) (u : Tcb) : Prop := Dormant t → w = [] ∧ Dormant u

theorem stream_ack (t : Tcb) : stream [acknowledgment t] = [] := rfl

theorem stream_established : stream [Effect.established] = [] := rfl

/-- An optional result that is no byte-stream event. -/
theorem stream_optional (c : Prop) [Decidable c] (x : Effect) (h : eventOf x = none) :
    stream (if c then [x] else []) = [] := by
  split
  · simp [stream, h]
  · rfl

/-! ## Text and the FIN -/

/-- A handler that changes only the text held, while the connection can
read. -/
theorem Flow.grow {t u : Tcb} (reading : readable t.state = true) (state : u.state = t.state)
    (fin : u.peerFin = t.peerFin) (ended : u.endSent = t.endSent) : Flow t [] u := by
  refine ⟨fun wf => ?_, fun _ => ⟨phaseOf t, rfl, fun o => absurd o (phaseOf_live t), fun _ => ?_⟩,
    fun c => Or.inl (by rw [state] at c; exact c)⟩
  · refine ⟨fun p => ?_, fun f => ?_, fun e => ?_⟩
    · rw [state, readable_not_pre reading] at p
      cases p
    · rw [state]
      rw [fin] at f
      exact wf.2.1 f
    · rw [ended] at e
      have gone := wf.2.1 (wf.2.2 e).1
      rw [reading] at gone
      cases gone
  · unfold phaseOf
    rw [ended]

theorem receiveText_flow (t : Tcb) (p : Segment) : Flow t [] (receiveText t p).1 := by
  unfold receiveText
  split
  · exact Flow.refl t
  · rename_i reading
    split
    · exact Flow.refl t
    · have rd : readable t.state = true := by
        cases h : readable t.state <;> simp_all
      exact Flow.grow rd rfl rfl rfl

theorem receiveText_closed (t : Tcb) (p : Segment) (h : readable t.state = false) :
    receiveText t p = (t, .none) := by
  unfold receiveText
  simp [h]

theorem takeFin_spec (t : Tcb) (rd : readable t.state = true) :
    (takeFin t).ready = t.ready ∧ (takeFin t).peerFin = true ∧
      (takeFin t).endSent = t.endSent ∧ readable (takeFin t).state = false ∧
      pre (takeFin t).state = false := by
  unfold takeFin settleFin enterTimeWait
  cases hs : t.state <;> simp_all [readable, pre]

/-- RFC 9293 section 3.10.7.4, eighth step: the FIN in sequence with no
text left to give tells the user the stream ended. -/
theorem takeFin_reported (t : Tcb) (rd : readable t.state = true)
    (empty : t.ready = []) (fresh : t.endSent = false) :
    Flow t [.ended .normal] { takeFin t with endSent := true } := by
  obtain ⟨ready, fin, -, reads, early⟩ := takeFin_spec t rd
  refine ⟨fun _ => ⟨fun pr => ?_, fun _ => reads, fun _ => ⟨fin, ?_⟩⟩,
    fun _ => ⟨.ended, ?_, fun o => Phase.noConfusion o, fun _ => rfl⟩, fun c => ?_⟩
  · change pre (takeFin t).state = true at pr
    rw [early] at pr
    cases pr
  · change (takeFin t).ready = []
    rw [ready]
    exact empty
  · have : phaseOf t = .open := by
      unfold phaseOf
      rw [fresh]
      rfl
    rw [this]
    rfl
  · change (takeFin t).state = .closed at c
    rw [c] at early
    cases early

/-- The FIN in sequence behind text not yet given: the end waits for the
text (`deliver` reports it). -/
theorem takeFin_flow (t : Tcb) (rd : readable t.state = true) (nf : t.peerFin = false) :
    Flow t [] (takeFin t) := by
  obtain ⟨-, fin, ended, reads, early⟩ := takeFin_spec t rd
  refine ⟨fun wf => ⟨fun pr => ?_, fun _ => reads, fun e => ?_⟩,
    fun _ => ⟨phaseOf t, rfl, fun o => absurd o (phaseOf_live t), fun _ => ?_⟩, fun c => ?_⟩
  · rw [early] at pr
    cases pr
  · rw [ended] at e
    have told := (wf.2.2 e).1
    rw [nf] at told
    cases told
  · unfold phaseOf
    rw [ended]
  · rw [c] at early
    cases early

theorem receiveFin_flow (t : Tcb) (p : Segment) :
    Flow t (stream (receiveFin t p).2.1) (receiveFin t p).1 := by
  unfold receiveFin
  dsimp only
  repeat' split
  all_goals first
    | exact Flow.refl t
    | exact Flow.quiet rfl rfl rfl rfl
    | exact enterTimeWait_flow t
    | exact takeFin_reported t (by cases h : readable t.state <;> simp_all)
        (by cases h : t.ready <;> simp_all) (by cases h : t.endSent <;> simp_all)
    | exact takeFin_flow t (by cases h : readable t.state <;> simp_all)
        (by cases h : t.peerFin <;> simp_all)

theorem receiveFin_closed (t : Tcb) (p : Segment) (h : t.state = .closed) :
    (receiveFin t p).1 = t ∧ (receiveFin t p).2.1 = [] := by
  unfold receiveFin
  dsimp only
  repeat' split
  all_goals simp_all [readable, synchronized]

theorem receiveUrgent_closed (t : Tcb) (p : Segment) (h : readable t.state = false) :
    receiveUrgent t p = (t, []) := by
  unfold receiveUrgent
  split
  · rfl
  · simp [h]

theorem receiveData_flow (t : Tcb) (p : Segment) :
    Flow t (stream (receiveData t p).2.1) (receiveData t p).1 := by
  unfold receiveData
  dsimp only
  rw [stream_append, receiveUrgent_silent, List.nil_append]
  refine Flow.before ?_ (Flow.first (receiveText_flow _ p) (receiveFin_flow _ p) ?_)
  · refine Same.trans (receiveUrgent_same t p) ?_
    repeat' split
    all_goals exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro d
    obtain ⟨same, silent⟩ := receiveFin_closed _ p d.1
    rw [silent, same]
    exact ⟨rfl, d⟩

theorem receiveData_closed (t : Tcb) (p : Segment) (h : t.state = .closed) :
    (receiveData t p).1 = t ∧ (receiveData t p).2.1 = [] := by
  have nr : readable t.state = false := by rw [h]; rfl
  obtain ⟨same, silent⟩ := receiveFin_closed t p h
  unfold receiveData
  simp [receiveUrgent_closed t p nr, receiveText_closed t p nr, nr, same, silent]

theorem receiveData_still (t : Tcb) (p : Segment) :
    Still t (stream (receiveData t p).2.1) (receiveData t p).1 := by
  intro d
  obtain ⟨same, silent⟩ := receiveData_closed t p d.1
  rw [silent, same]
  exact ⟨rfl, d⟩

/-- RFC 9293 sections 3.9.1.3 and 3.10.3: a delivery gives the next octets
held, in order, or the end once none are left. It is the only source of
`.data`. -/
theorem deliver_flow (t : Tcb) : Flow t (stream (deliver t).2) (deliver t).1 := by
  unfold deliver
  dsimp only
  split
  · rename_i none
    split
    · rename_i due
      have fin : t.peerFin = true := by
        cases h : t.peerFin <;> simp_all
      have empty : t.ready = [] := by
        cases h : t.ready <;> simp_all
      have fresh : t.endSent = false := by
        cases h : t.endSent <;> simp_all
      refine ⟨fun wf => ⟨fun pr => absurd (wf.1 pr).2.1 (by rw [fin]; simp), wf.2.1,
          fun _ => ⟨fin, empty⟩⟩,
        fun _ => ⟨.ended, ?_, fun o => Phase.noConfusion o, fun _ => rfl⟩, fun c => Or.inl c⟩
      have : phaseOf t = .open := by
        unfold phaseOf
        rw [fresh]
        rfl
      rw [this]
      rfl
    · exact Flow.refl t
  · rename_i some
    have held : t.ready ≠ [] := by
      intro e
      rw [e] at some
      simp at some
    have text : ∀ span : ByteStream.Service.Range, ∀ urgent ack : List Effect,
        stream urgent = [] → stream ack = [] →
        stream ([Effect.data span] ++ urgent ++ ack) = [.data span] := by
      intro span urgent ack hu ha
      rw [stream_append, stream_append, hu, ha]
      rfl
    rw [text]
    · refine ⟨fun wf => ⟨fun pr => ?_, wf.2.1, fun e => ?_⟩,
        fun wf => ⟨.open, ?_, fun o => Phase.noConfusion o, fun _ => ?_⟩, fun c => Or.inl c⟩
      · exact absurd (wf.1 pr).1 held
      · exact absurd (wf.2.2 e).2 held
      · have : phaseOf t = .open := by
          unfold phaseOf
          cases h : t.endSent with
          | false => rfl
          | true => exact absurd (wf.2.2 h).2 held
        rw [this]
        rfl
      · unfold phaseOf
        cases h : t.endSent with
        | false => simp
        | true => exact absurd (wf.2.2 h).2 held
    · cases t.rcvUp with
      | none => rfl
      | some up =>
        dsimp only
        repeat' split
        all_goals rfl
    · split <;> rfl

/-! ## Terminations -/

theorem receiveReset_flow (t : Tcb) : Flow t (stream (receiveReset t).2) (receiveReset t).1 := by
  unfold receiveReset
  split
  · rename_i h
    exact returnToListen_flow t (by rw [h.1]; rfl)
  · split
    · exact Flow.flushed t (e := .failed gone) rfl
    · split
      · exact Flow.flushed t (e := .failed gone) rfl
      · split
        · exact Flow.flushed t (e := .closed) rfl
        · exact Flow.flushed t (e := .failed gone) rfl

theorem reject_stream (t : Tcb) : stream (reject t).2 = [.failed gone] := by
  unfold reject
  cases t.retainedSyn with
  | none => rfl
  | some syn =>
    simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      stream_append, resetReply_silent, List.nil_append]
    rfl

theorem reject_flow (t : Tcb) : Flow t (stream (reject t).2) (reject t).1 := by
  rw [reject_stream]
  exact Flow.flushed t (e := .failed gone) rfl

theorem abort_flow (t : Tcb) : Flow t (stream (abort t).2) (abort t).1 := by
  unfold abort
  repeat' split
  all_goals first
    | exact Flow.refl t
    | exact reject_flow t
    | exact Flow.flushed t (e := .failed gone) rfl
    | exact Flow.flushed t (e := .closed) rfl

theorem receiveIcmp_flow (t : Tcb) (e : IcmpError) :
    Flow t (stream (receiveIcmp t e).2) (receiveIcmp t e).1 := by
  unfold receiveIcmp
  dsimp only
  repeat' split
  all_goals first
    | exact Flow.refl t
    | exact Flow.flushed t (e := .failed gone) rfl

theorem sendKeepAlive_flow (t : Tcb) (c : Choice) :
    Flow t (stream (sendKeepAlive t c).2) (sendKeepAlive t c).1 := by
  unfold sendKeepAlive
  split
  · exact Flow.flushed t (e := .failed gone) rfl
  · exact Flow.quiet rfl rfl rfl rfl

/-- RFC 9293 section 3.10.8: the timers. A timeout that ends the
connection says so; every other timer sends segments only. -/
theorem poll_flow (t : Tcb) (c : Choice) : Flow t (stream (poll t c).2) (poll t c).1 := by
  delta poll
  by_cases h0 : t.state = .pending ∧ due t.now t.pendingUntil
  · rw [ite_eq_left h0]
    exact Flow.flushed t (e := .failed gone) rfl
  rw [ite_eq_right h0]
  by_cases h1 : due t.now t.applicationDeadline
  · rw [ite_eq_left h1]
    exact Flow.flushed t (e := .failed gone) rfl
  rw [ite_eq_right h1]
  by_cases h2 : failureReady t ∧ due t.now t.userDeadline
  · rw [ite_eq_left h2]
    exact Flow.flushed t (e := .failed gone) rfl
  rw [ite_eq_right h2]
  by_cases h3 : t.state = .timeWait ∧ due t.now t.timeWaitUntil
  · rw [ite_eq_left h3]
    exact Flow.flushed t (e := .closed) rfl
  rw [ite_eq_right h3]
  by_cases h4 : due t.now t.retransmitAt ∧ t.sndUna < t.sndNext
  · rw [ite_eq_left h4]
    dsimp only
    rw [retransmitHead_silent]
    refine Keeps.flow (Keeps.post (u := (retransmitHead _).1) ?_ rfl rfl rfl rfl rfl)
    refine Keeps.trans ?_ (retransmitHead_keeps _)
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  rw [ite_eq_right h4]
  by_cases h5 : due t.now t.ackDue
  · rw [ite_eq_left h5]
    exact Flow.refl t
  rw [ite_eq_right h5]
  by_cases h6 : persisting t ∧ due t.now t.probeAt
  · rw [ite_eq_left h6]
    exact Keeps.silent (zeroWindowProbe_keeps t) (zeroWindowProbe_silent t)
  rw [ite_eq_right h6]
  by_cases h7 : due t.now t.overrideAt
  · rw [ite_eq_left h7]
    dsimp only
    rw [dispatch_silent]
    refine Flow.after (u := (dispatch _ c _).1) ?_ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    refine Flow.past ?_ (dispatch_flow _ c _)
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  rw [ite_eq_right h7]
  by_cases h8 : keepAliveEligible t ∧ due t.now t.keepAt
  · rw [ite_eq_left h8]
    exact sendKeepAlive_flow t c
  rw [ite_eq_right h8]
  exact Flow.refl t

/-! ## What runs after a termination inside one step -/

theorem retransmitHead_still (t : Tcb) (d : Dormant t) : Dormant (retransmitHead t).1 := by
  have same : retransmitHead t = (t, []) := by
    unfold retransmitHead
    simp only [d.2.2.2]
  rw [same]
  exact d

theorem sendFin_closed (t : Tcb) (h : t.state = .closed) : sendFin t = (t, []) := by
  unfold sendFin
  simp [finReady, h]

theorem dispatch_closed (t : Tcb) (c : Choice) (count : Nat) (h : t.state = .closed) :
    dispatch t c count = (t, []) := by
  have fin := sendFin_closed t h
  unfold dispatch
  simp [sending, h, fin]

theorem dispatch_still (t : Tcb) (c : Choice) (count : Nat) (d : Dormant t) :
    Dormant (dispatch t c count).1 := by
  rw [dispatch_closed t c count d.1]
  exact d

/-! ## Acknowledgments -/

theorem ackStart_flow (t : Tcb) (c : Choice) (ack : Int) : Flow t [] (ackStart t c ack) := by
  have base : Flow t [] (if t.state = .synReceived then
      { t with state := if t.closeQueued then .finWaitOne else .established } else t) := by
    split
    · rename_i h
      refine Flow.shift rfl rfl rfl (fun wf p => ?_) (fun wf f => ?_) (fun cl => ?_)
      · exact wf.1 (by rw [h]; rfl)
      · have clean := wf.1 (by rw [h]; rfl)
        rw [clean.2.1] at f
        cases f
      · dsimp only at cl
        split at cl <;> cases cl
    · exact Flow.refl t
  unfold ackStart
  dsimp only
  split
  · exact base.after (finishHandshake_same _ c)
  · exact base

theorem ackStart_alive (t : Tcb) (c : Choice) (ack : Int) (alive : t.state ≠ .closed) :
    (ackStart t c ack).state ≠ .closed := by
  have base : (if t.state = .synReceived then
      { t with state := if t.closeQueued then .finWaitOne else .established } else t).state ≠
        .closed := by
    split
    · dsimp only
      split <;> simp
    · exact alive
  unfold ackStart
  dsimp only
  split
  · rw [(finishHandshake_same _ c).1]
    exact base
  · exact base

/-- RFC 9293 section 3.10.7.4, fifth step: our FIN acknowledged. LAST-ACK
deletes the TCB; every other state stays open. -/
theorem ackFin_cases (t x : Tcb) (ack : Int) (k : Keeps t x) (alive : t.state ≠ .closed) :
    ackFin t ack x = flush x ∨
      ((ackFin t ack x).state ≠ .closed ∧ Flow t [] (ackFin t ack x)) := by
  have same : x.state ≠ .closed ∧ Flow t [] x := ⟨by rw [k.1]; exact alive, k.flow⟩
  unfold ackFin
  split
  · split
    · rename_i h
      refine Or.inr ⟨by simp, Flow.past k (Flow.shift rfl rfl rfl (fun _ p => ?_)
        (fun wf f => ?_) (fun cl => ?_))⟩
      · simp [pre] at p
      · have gone := wf.2.1 f
        rw [k.1, h] at gone
        cases gone
      · simp at cl
    · exact Or.inr ⟨by simp [enterTimeWait], Flow.past k (enterTimeWait_flow x)⟩
    · exact Or.inl rfl
    · exact Or.inr same
  · exact Or.inr same

theorem receiveAck_flow (t : Tcb) (c : Choice) (p : Segment) (ack : Int)
    (alive : t.state ≠ .closed) :
    Flow t (stream (receiveAck t c p ack).2) (receiveAck t c p ack).1 := by
  have kx : Keeps t (ackWindow t p ack (reactEcn t (ackAdvance t c p ack) p)) :=
    ((ackAdvance_keeps t c p ack).trans (reactEcn_same _ _ p).keeps).trans
      (ackWindow_same t p ack _).keeps
  have hu : Flow t
      (stream ([Effect.pathAck (wireSeq ack)] ++
        (if (ackFin t ack (ackWindow t p ack (reactEcn t (ackAdvance t c p ack) p))).state = .closed
          then [Effect.closed] else [])))
      (ackFin t ack (ackWindow t p ack (reactEcn t (ackAdvance t c p ack) p))) := by
    rcases ackFin_cases t _ ack kx alive with eq | ⟨live, flow⟩
    · rw [eq]
      exact Flow.over (e := .closed) rfl (flush_dormant _)
    · rw [ite_eq_right live]
      exact flow
  unfold receiveAck
  dsimp only
  split
  · rw [stream_append, dispatch_silent, List.append_nil]
    refine Flow.then ?_ (dispatch_flow _ c _) (dispatch_still _ c _)
    split
    · rw [stream_append, retransmitHead_silent, List.append_nil]
      exact hu.then (retransmitHead_keeps _).flow (retransmitHead_still _)
    · exact hu
  · split
    · rw [stream_append, retransmitHead_silent, List.append_nil]
      exact hu.then (retransmitHead_keeps _).flow (retransmitHead_still _)
    · exact hu

theorem retainedData_flow (t : Tcb) (ack : Int) (u : Tcb) :
    Flow u (stream (retainedData t ack u).2.1) (retainedData t ack u).1 := by
  unfold retainedData
  split
  · split
    · exact Flow.refl u
    · refine Flow.before ?_ (receiveData_flow _ _)
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact Flow.refl u

theorem retainedData_still (t : Tcb) (ack : Int) (u : Tcb) :
    Still u (stream (retainedData t ack u).2.1) (retainedData t ack u).1 := by
  intro d
  unfold retainedData
  split
  · split
    · exact ⟨rfl, d⟩
    · rename_i syn _
      have held : Dormant { u with retainedSyn := none } :=
        Same.dormant ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ d
      exact receiveData_still _ syn held
  · exact ⟨rfl, d⟩

/-- The part of `completeAck` after the handshake state is set. -/
theorem completeAck_core (t started : Tcb) (c : Choice) (p : Segment) (ack : Int)
    (hs : Flow t [] started) (alive : started.state ≠ .closed) :
    Flow t
      (stream (receiveAck started c p ack).2 ++
        stream (retainedData t ack (receiveAck started c p ack).1).2.1 ++
        stream (receiveData (retainedData t ack (receiveAck started c p ack).1).1 p).2.1)
      (receiveData (retainedData t ack (receiveAck started c p ack).1).1 p).1 :=
  ((hs.first (receiveAck_flow started c p ack alive) (fun d => absurd d.1 alive)).trans
    (retainedData_flow t ack _) (retainedData_still t ack _)).trans
    (receiveData_flow _ p) (receiveData_still _ p)

theorem completeAck_flow (t : Tcb) (c : Choice) (p : Segment) (ack : Int)
    (alive : t.state ≠ .closed) :
    Flow t (stream (completeAck t c p ack).2.1) (completeAck t c p ack).1 := by
  have e0 : stream (if completes t ack then [Effect.established] else []) = [] :=
    stream_optional _ _ rfl
  unfold completeAck
  dsimp only
  simp only [stream_append, acknowledge_silent, e0, List.append_nil, List.nil_append]
  refine Flow.after (u := (receiveData _ p).1) ?_ (acknowledge_same _ c _)
  refine completeAck_core t _ c p ack ?_ ?_
  · split
    · exact (ackStart_flow t c ack).after ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact ackStart_flow t c ack
  · split
    · exact ackStart_alive t c ack alive
    · exact ackStart_alive t c ack alive

theorem receiveAccepted_flow (t : Tcb) (c : Choice) (p : Segment) (alive : t.state ≠ .closed) :
    Flow t (stream (receiveAccepted t c p).2.1) (receiveAccepted t c p).1 := by
  unfold receiveAccepted
  repeat' split
  all_goals first
    | exact Flow.refl t
    | exact Same.silent (Same.refl t) (resetReply_silent p)
    | exact completeAck_flow t c p _ alive

/-- RFC 9293 section 3.10.7.4: a segment in a synchronized state. -/
theorem receiveSynchronized_flow (t : Tcb) (c : Choice) (p : Segment) (ce : Bool)
    (alive : t.state ≠ .closed) :
    Flow t (stream (receiveSynchronized t c p ce).2.1) (receiveSynchronized t c p ce).1 := by
  have accepted : ∀ u, Same t u →
      Flow t (stream (receiveAccepted u c (trimSyn t p)).2.1)
        (receiveAccepted u c (trimSyn t p)).1 :=
    fun u s => Flow.before s (receiveAccepted_flow u c _ (by rw [s.1]; exact alive))
  unfold receiveSynchronized quiet
  dsimp only
  repeat' (first
    | exact Flow.refl t
    | exact receiveReset_flow t
    | exact Same.silent (challenge_same t) (challenge_silent t)
    | exact Flow.past (updateRecent_same t p).keeps (enterTimeWait_flow _)
    | exact returnToListen_flow t (by simp_all [pre])
    | (with_reducible apply accepted
       split <;> exact updateRecent_same t p)
    | split)

/-- RFC 9293 sections 3.10.7.1 to 3.10.7.4: a segment, in any state,
without the optional reuse of a TIME-WAIT pair (RFC 9293 section 3.6). -/
theorem receiveSegment_flow (t : Tcb) (c : Choice) (p : Segment) (iss : Int) (ce : Bool)
    (off : c.reopenTimeWait = false) :
    Flow t (stream (receiveSegment t c p iss ce).2.1) (receiveSegment t c p iss ce).1 := by
  unfold receiveSegment quiet
  simp only [off, Bool.false_eq_true, and_false, ↓reduceIte]
  split
  · exact Same.silent (Same.refl t) (resetReply_silent p)
  · exact Flow.refl t
  · rename_i st
    split
    · exact Flow.refl t
    · split
      · exact Same.silent (Same.refl t) (resetReply_silent p)
      · split
        · refine Flow.past ?_ (startSyn_flow _ iss true ?_)
          · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
          · show pre t.state = true
            rw [st]
            rfl
        · exact Flow.refl t
  · rename_i st
    have early : pre t.state = true := by rw [st]; rfl
    split
    · exact Same.silent (Same.refl t) (resetReply_silent p)
    · split
      · split
        · exact Flow.flushed t (e := .failed gone) rfl
        · exact Flow.refl t
      · split
        · split
          · rw [retransmitHead_silent]
            refine Flow.then ?_ (retransmitHead_keeps _).flow (fun d => absurd d.1 (by simp))
            exact Flow.shift rfl rfl rfl (fun wf _ => wf.1 early) (fun _ _ => rfl)
              (fun cl => by simp at cl)
          · split
            · simp only [stream_append, stream_ack, stream_established, List.append_nil,
                List.nil_append]
              refine Flow.first ?_ (receiveData_flow _ p) (fun d => absurd d.1 ?_)
              · refine Flow.after (u := _) ?_ (finishHandshake_same _ c)
                refine Flow.shift (takeTimestampSample_same _ p _).2.1
                  (takeTimestampSample_same _ p _).2.2.1 (takeTimestampSample_same _ p _).2.2.2.1
                  (fun _ pr => ?_) (fun wf f => ?_) (fun cl => ?_)
                · dsimp only at pr
                  split at pr <;> simp [pre] at pr
                · have clean := wf.1 early
                  rw [clean.2.1] at f
                  cases f
                · dsimp only at cl
                  split at cl <;> cases cl
              · rw [(finishHandshake_same _ c).1]
                dsimp only
                split <;> simp
            · exact Flow.refl t
        · exact Flow.refl t
  · rename_i open1 open2 open3 open4
    exact receiveSynchronized_flow t c p ce open1

#print axioms deliver_flow
#print axioms receiveFin_flow
#print axioms poll_flow
#print axioms receiveSegment_flow

end Http1Tcp
