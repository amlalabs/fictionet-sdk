import Http3EngineSpec.ControlFrameSending
import Http3EngineSpec.PromiseGrantRun

/-! CANCEL_PUSH frames we queue on our control stream are accepted by the
peer: the push ID is within the current maximum push ID, and a client only
cancels a push the server promised (RFC 9114 section 7.2.3). -/

namespace Http3Engine.Refinement

/-- The facts the peer's CANCEL_PUSH rule reads through `peerControlView`,
and the control stream the frame goes to. -/
def cancelFacts (state : Connection) :
    (Option Nat × Option Nat) × Option Nat × (Nat → Option (List FieldLine)) :=
  ((state.sentMaximumPush, state.peerMaximumPush), state.localControl,
    fun push => (state.pushes push).bind Push.fields)

@[simp] theorem cancel_facts_put_stream (state : Connection) (id : Nat) (row : Stream) :
    cancelFacts (Http3Engine.putStream state id row) = cancelFacts state := rfl

@[simp] theorem cancel_facts_emit (state : Connection) (lower : List Lower) (upper : List Upper) :
    cancelFacts (Http3Engine.emit state lower upper) = cancelFacts state := rfl

theorem cancel_facts_emit_control (state : Connection) (frame : Frame) :
    cancelFacts (Http3Engine.emitControl state frame) = cancelFacts state := by
  unfold Http3Engine.emitControl
  split <;> rfl

theorem cancel_facts_abandon (c : Config) (state : Connection) (id : Nat) :
    cancelFacts (Http3Engine.abandon c state id) = cancelFacts state := by
  unfold Http3Engine.abandon
  repeat' split
  all_goals rfl

/-- Marking a push cancelled keeps its promise. -/
theorem cancel_facts_cancelled (state : Connection) {push : Nat} {p : Push}
    (found : state.pushes push = some p) :
    cancelFacts (Http3Engine.putPush state push { p with cancelled := true }) = cancelFacts state := by
  simp only [cancelFacts, Http3Engine.putPush, Prod.mk.injEq, true_and]
  funext other
  by_cases same : other = push
  · subst other
    simp [found]
  · simp [same]

theorem cancel_facts_cancel_stream (c : Config) (state : Connection) (id : Nat) (error : Error)
    (known : Bool) : cancelFacts (Http3Engine.cancelStream c state id error known) = cancelFacts state := by
  classical
  unfold Http3Engine.cancelStream
  split
  · rfl
  · dsimp only
    rw [cancel_facts_emit]
    split
    · split
      · rw [cancel_facts_abandon, cancel_facts_put_stream]
      · rename_i located
        rw [cancel_facts_cancelled _ located, cancel_facts_abandon, cancel_facts_put_stream]
    · rw [cancel_facts_abandon, cancel_facts_put_stream]

theorem cancel_facts_reject_push (c : Config) (state : Connection) (push : Nat) :
    cancelFacts (Http3Engine.rejectPush c state push) = cancelFacts state := by
  unfold Http3Engine.rejectPush
  split
  · rfl
  · rename_i p found
    split
    · rfl
    · have named := cancel_facts_cancelled state found
      dsimp only
      split
      · split
        · rw [cancel_facts_emit_control, named]
        · exact named
      · split
        · rw [cancel_facts_cancel_stream, cancel_facts_emit_control, named]
        · rw [cancel_facts_cancel_stream, named]

/-- From `state`, the step only appends, keeps `cancelFacts`, and every
CANCEL_PUSH it appends on our control stream is accepted in the peer view of
`base`. -/
def CancelStep (c : Config) (base state next : Connection) : Prop :=
  cancelFacts next = cancelFacts state ∧
  ∃ added, next.lower = state.lower ++ added ∧ ∀ id push, base.localControl = some id →
    .frame id (.cancelPush push) ∈ added →
      PeerControlAccepts (peerControlView c base) true (.cancelPush push)

theorem CancelStep.refl (c : Config) (base state : Connection) : CancelStep c base state state :=
  ⟨rfl, [], by simp, by simp⟩

theorem CancelStep.trans {c : Config} {base first middle last : Connection}
    (head : CancelStep c base first middle) (tail : CancelStep c base middle last) :
    CancelStep c base first last := by
  obtain ⟨same₁, added, lower₁, accepted₁⟩ := head
  obtain ⟨same₂, more, lower₂, accepted₂⟩ := tail
  refine ⟨same₂.trans same₁, added ++ more, by rw [lower₂, lower₁, List.append_assoc], ?_⟩
  intro id push control member
  rcases List.mem_append.mp member with early | late
  · exact accepted₁ id push control early
  · exact accepted₂ id push control late

/-- A step that appends no CANCEL_PUSH and keeps the facts. -/
theorem CancelStep.plain {c : Config} {base state next : Connection} (added : List Lower)
    (same : cancelFacts next = cancelFacts state) (lower : next.lower = state.lower ++ added)
    (plain : ∀ id push, .frame id (.cancelPush push) ∉ added) : CancelStep c base state next :=
  ⟨same, added, lower, fun id push _ member => absurd member (plain id push)⟩

theorem abandon_lower (c : Config) (state : Connection) (id : Nat) :
    (Http3Engine.abandon c state id).lower = state.lower := by
  unfold Http3Engine.abandon
  repeat' split
  all_goals rfl

theorem emit_lower_of {state next : Connection} {lower : List Lower} {upper : List Upper}
    (same : next.lower = state.lower) : (Http3Engine.emit next lower upper).lower = state.lower ++ lower := by
  simp [Http3Engine.emit, same]

/-- Cancellation appends only stream resets and stops. -/
theorem CancelStep.cancelStream (c : Config) (base state : Connection) (id : Nat) (error : Error)
    (known : Bool) : CancelStep c base state (Http3Engine.cancelStream c state id error known) := by
  classical
  refine ⟨cancel_facts_cancel_stream c state id error known, ?_⟩
  unfold Http3Engine.cancelStream
  split
  · exact ⟨[], by simp, by simp⟩
  · dsimp only
    split
    · split
      all_goals
        refine ⟨_, emit_lower_of (by simp [abandon_lower, Http3Engine.putPush, Http3Engine.putStream]), ?_⟩
        intro target push _ member
        split_ifs at member <;> simp at member
    · refine ⟨_, emit_lower_of (by simp [abandon_lower, Http3Engine.putStream]), ?_⟩
      intro target push _ member
      split_ifs at member <;> simp at member

theorem CancelStep.fold {c : Config} {base : Connection} (step : Connection → Nat → Connection)
    (each : ∀ state id, PromiseGrant c state → cancelFacts state = cancelFacts base →
      CancelStep c base state (step state id) ∧ PromiseGrant c (step state id))
    (ids : List Nat) (state : Connection) (grant : PromiseGrant c state)
    (same : cancelFacts state = cancelFacts base) :
    CancelStep c base state (ids.foldl step state) ∧ PromiseGrant c (ids.foldl step state) := by
  induction ids generalizing state with
  | nil => exact ⟨CancelStep.refl c base state, grant⟩
  | cons id rest ih =>
    obtain ⟨first, holds⟩ := each state id grant same
    obtain ⟨tail, final⟩ := ih (step state id) holds (first.1.trans same)
    exact ⟨first.trans tail, final⟩

theorem cancel_push_accepted {view : Http3Spec.ConnState} {push : Nat}
    (within : Http3Spec.beyondMaxPushId view.maxPushId push = false)
    (promised : view.role = .server → view.promised.any (fun entry => entry.1 == push) = true) :
    PeerControlAccepts view true (.cancelPush push) := by
  intro payload encoded
  have parsed := Http3Spec.varint_encoding_reads encoded []
  simp only [List.append_nil] at parsed
  cases role : view.role <;>
    simp_all [Http3Spec.Allowed, Http3Spec.controlFrame, Http3Spec.checkPayload, Http3Spec.Frame.type,
      Http3Spec.exactlyOneVarint, Http3Spec.errIf, Http3Spec.isReservedH2FrameType,
      Http3Spec.FrameType.maxPushId, Http3Spec.FrameType.settings, Http3Spec.FrameType.data,
      Http3Spec.FrameType.headers, Http3Spec.FrameType.pushPromise, Http3Spec.FrameType.cancelPush]

/-- An uncancelled push we may still cancel with a frame is accepted by the
peer in the view of any state with the same `cancelFacts`. -/
theorem grant_cancel_accepted {c : Config} {base state : Connection} (encoding : EncodingState base)
    (same : cancelFacts state = cancelFacts base) (grant : PromiseGrant c state) {push : Nat} {p : Push}
    (found : state.pushes push = some p) (live : p.cancelled = false)
    (unopened : c.role = .server ∨ p.stream = none) :
    PeerControlAccepts (peerControlView c base) true (.cancelPush push) := by
  have sentSame : state.sentMaximumPush = base.sentMaximumPush := congrArg (fun view => view.1.1) same
  have peerSame : state.peerMaximumPush = base.peerMaximumPush := congrArg (fun view => view.1.2) same
  have fieldsSame : (state.pushes push).bind Push.fields = (base.pushes push).bind Push.fields :=
    congrFun (congrArg (fun view => view.2.2) same) push
  have facts := grant push p found
  cases role : c.role with
  | server =>
    obtain ⟨_, maximum, present, bound⟩ := facts.1 role
    apply cancel_push_accepted
    · simp [peerControlView, role, ← peerSame, present, Http3Spec.beyondMaxPushId, Nat.not_lt.mpr bound]
    · simp [peerControlView, peerRole, role]
  | client =>
    have stream : p.stream = none := by
      rcases unopened with server | none
      · rw [role] at server; cases server
      · exact none
    have fields := (facts.2 role).1 stream live
    obtain ⟨maximum, present, bound⟩ := (facts.2 role).2 fields
    obtain ⟨raw, known⟩ := Option.ne_none_iff_exists'.mp fields
    obtain ⟨previous, baseFound, previousFields⟩ : ∃ previous, base.pushes push = some previous ∧
        previous.fields = some raw := by
      rw [found] at fieldsSame
      cases located : base.pushes push with
      | none => simp [located, known] at fieldsSame
      | some previous => exact ⟨previous, rfl, by simpa [located, known] using fieldsSame.symm⟩
    apply cancel_push_accepted
    · simp [peerControlView, role, ← sentSame, present, Http3Spec.beyondMaxPushId, Nat.not_lt.mpr bound]
    · intro _
      have lookup := live_promises_lookup encoding push
      rw [baseFound] at lookup
      simp only [Option.getD_some, previousFields, Option.map_some] at lookup
      cases entry : (livePromises base).find? (fun entry => entry.1 == push) with
      | none => simp [entry] at lookup
      | some chosen =>
        simp only [peerControlView, role, ite_true]
        have holds := List.find?_some entry
        exact List.any_eq_true.mpr ⟨chosen, List.mem_of_find?_eq_some entry, holds⟩

theorem CancelStep.rejectPush {c : Config} {base state : Connection} (encoding : EncodingState base)
    (same : cancelFacts state = cancelFacts base) (grant : PromiseGrant c state) (push : Nat) :
    CancelStep c base state (Http3Engine.rejectPush c state push) := by
  have control : state.localControl = base.localControl := congrArg (fun view => view.2.1) same
  unfold Http3Engine.rejectPush
  split
  · exact CancelStep.refl c base state
  · rename_i p found
    split
    · exact CancelStep.refl c base state
    · rename_i live
      have live : p.cancelled = false := by simpa using live
      have named : CancelStep c base state (Http3Engine.putPush state push { p with cancelled := true }) :=
        CancelStep.plain [] (cancel_facts_cancelled state found) (by simp [Http3Engine.putPush]) (by simp)
      have sent : CancelStep c base state (if c.role = .server ∨ p.stream = none then
          Http3Engine.emitControl (Http3Engine.putPush state push { p with cancelled := true }) (.cancelPush push)
          else Http3Engine.putPush state push { p with cancelled := true }) := by
        split
        · rename_i unopened
          refine named.trans ⟨cancel_facts_emit_control _ _, ?_⟩
          unfold Http3Engine.emitControl
          split
          · rename_i id opened
            refine ⟨[.frame id (.cancelPush push)], rfl, ?_⟩
            intro target chosen _ member
            simp only [List.mem_singleton, Lower.frame.injEq, Frame.cancelPush.injEq] at member
            obtain ⟨_, rfl⟩ := member
            exact grant_cancel_accepted encoding same grant found live unopened
          · exact ⟨[], by simp, by simp⟩
        · exact named
      dsimp only
      split
      · exact sent
      · exact sent.trans (CancelStep.cancelStream c base _ _ .requestCancelled false)

theorem CancelStep.cancelPush {c : Config} {state : Connection} (encoding : EncodingState state)
    (grant : PromiseGrant c state) {push : Nat} (admitted : CanCancelPush c state push) :
    CancelStep c state state (Http3Engine.cancelPush c state push) := by
  obtain ⟨_, p, found, _, live, unopened⟩ := admitted
  unfold Http3Engine.cancelPush
  simp only [found, Option.getD_some]
  have queued : CancelStep c state state (Http3Engine.emit
      (Http3Engine.putPush state push { p with cancelled := true })
      [.frame (state.localControl.getD 0) (.cancelPush push)] []) := by
    refine ⟨by rw [cancel_facts_emit, cancel_facts_cancelled state found], ?_⟩
    refine ⟨[.frame (state.localControl.getD 0) (.cancelPush push)], rfl, ?_⟩
    intro target chosen _ member
    simp only [List.mem_singleton, Lower.frame.injEq, Frame.cancelPush.injEq] at member
    obtain ⟨_, rfl⟩ := member
    exact grant_cancel_accepted encoding rfl grant found live unopened
  split
  · exact queued
  · exact queued.trans (CancelStep.cancelStream c state _ _ .requestCancelled false)

/-- CANCEL_PUSH frames a local event queues on our control stream, after
SETTINGS, are accepted by the peer in its state when they arrive: for
`.sendGoaway`, the state after our GOAWAY (RFC 9114 sections 5.2, 7.2.3). -/
def LocalCancelPushRefines (c : Config) (before : Connection) (event : Event) (after : Connection) : Prop :=
  let accepted (base : Connection) :=
    ∃ added, after.lower = before.lower ++ added ∧ ∀ id push, before.localControl = some id →
      .frame id (.cancelPush push) ∈ added →
      ∃ row, before.streams id = some row ∧ row.settingsSeen = true ∧
        PeerControlAccepts (peerControlView c base) row.settingsSeen (.cancelPush push)
  match event with
  | .cancelPush _ | .cancelReceivedPush _ | .originInvalid => accepted before
  | .sendGoaway bound => accepted { before with sentGoaway := some bound }
  | _ => True

theorem core_local_cancel_push_refines {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} (negotiation : NegotiatedValid c negotiated)
    {events : List Event} {before after : Connection} {event : Event}
    (execution : Run c (initial c negotiated) events before)
    (step : CoreStep c before event after) : LocalCancelPushRefines c before event after := by
  have sent := run_control_sent negotiation execution
  have grant := run_promise_grant execution
  have encoding := (initial_encoding_state c negotiated).run configuration execution
  have finish : ∀ {base : Connection}, base.localControl = before.localControl →
      CancelStep c base before after →
      ∃ added, after.lower = before.lower ++ added ∧ ∀ id push, before.localControl = some id →
        .frame id (.cancelPush push) ∈ added →
        ∃ row, before.streams id = some row ∧ row.settingsSeen = true ∧
          PeerControlAccepts (peerControlView c base) row.settingsSeen (.cancelPush push) := by
    intro base control ⟨_, added, lower, accepted⟩
    refine ⟨added, lower, fun id push opened member => ?_⟩
    obtain ⟨row, found, _, seen⟩ := sent.local opened
    refine ⟨row, found, seen, ?_⟩
    rw [seen]
    exact accepted id push (control.trans opened) member
  cases step <;> try trivial
  case cancelPush push admitted =>
    exact finish rfl (CancelStep.cancelPush encoding grant admitted)
  case cancelReceivedPush push _ =>
    exact finish rfl (CancelStep.rejectPush encoding rfl grant push)
  case originInvalid =>
    have cleared : CancelStep c before before { before with originUsable := false } :=
      CancelStep.plain [] rfl (by simp) (by simp)
    obtain ⟨folded, _⟩ := CancelStep.fold (base := before) (rejectPush c)
      (fun state push holds same => ⟨CancelStep.rejectPush encoding same holds push,
        holds.rejectPush push⟩)
      before.pushIds { before with originUsable := false } grant rfl
    exact finish rfl ((cleared.trans folded).trans (CancelStep.plain [] rfl (by simp [Http3Engine.emit]) (by simp)))
  case goaway bound _ =>
    let recorded : Connection := { before with sentGoaway := some bound }
    have recordedEncoding : EncodingState recorded := { encoding with }
    have recordedGrant : PromiseGrant c recorded := grant
    let queued := Http3Engine.emitControl recorded (.goaway bound)
    have queuedGrant : PromiseGrant c queued := recordedGrant.emitControl _
    have queuedSame : cancelFacts queued = cancelFacts recorded := cancel_facts_emit_control _ _
    have head : CancelStep c recorded before queued := by
      refine ⟨queuedSame, ?_⟩
      unfold queued Http3Engine.emitControl
      split
      · rename_i id opened
        refine ⟨[.frame id (.goaway bound)], rfl, ?_⟩
        intro target push _ member
        simp at member
      · exact ⟨[], by simp [recorded], by simp⟩
    by_cases client : c.role = .client
    · obtain ⟨folded, _⟩ := CancelStep.fold (base := recorded)
        (fun next push => if bound ≤ push then rejectPush c next push else next)
        (fun state push holds same => by
          split
          · exact ⟨CancelStep.rejectPush recordedEncoding same holds push, holds.rejectPush push⟩
          · exact ⟨CancelStep.refl c recorded state, holds⟩)
        before.pushIds queued queuedGrant queuedSame
      refine finish (base := recorded) rfl ?_
      simp only [sendGoaway, client, ite_true]
      exact head.trans folded
    · have folded : CancelStep c recorded queued (before.streamIds.foldl (fun next id =>
          match next.streams id with
          | some r => if r.kind = .request ∧ bound ≤ id ∧ r.processed = false then
              cancelStream c next id .requestRejected true else next
          | none => next) queued) := by
        apply (CancelStep.fold (base := recorded) _ (fun state id holds same => ?_)
          before.streamIds queued queuedGrant queuedSame).1
        split
        · split
          · exact ⟨CancelStep.cancelStream c recorded _ _ _ _, holds.cancelStream _ _ _⟩
          · exact ⟨CancelStep.refl c recorded state, holds⟩
        · exact ⟨CancelStep.refl c recorded state, holds⟩
      refine finish (base := recorded) rfl ?_
      simp only [sendGoaway, client, ite_false]
      exact head.trans folded

#print axioms grant_cancel_accepted
#print axioms core_local_cancel_push_refines

end Http3Engine.Refinement
