import Http3EngineSpec
import Http3EngineSpec.ProtocolState

/-! Every RESET_STREAM and STOP_SENDING code a local event queues is one
`Http3Spec.CanSendCode` permits at its site: H3_REQUEST_REJECTED only from a
server for a request it has not processed, and from a client only on a
request stream whose closure the server asked for with that code.
RFC 9114 sections 4.1.1, 4.6 and 8. -/

namespace Http3Engine.Refinement

/-- The stream kind an abort code refers to (RFC 9114 section 8.1). -/
def abortStream : Kind → Http3Spec.AbortStream
  | .request => .request
  | .push _ => .push
  | .control => .control
  | .encoder | .decoder => .qpack
  | .prefix | .pushPrefix | .ignored => .other

/-- The facts `CanSendCode` reads about a stream: its kind, whether the server
has processed it (section 4.1.1), and, for a client, whether the server asked
for closure with H3_REQUEST_REJECTED. A stream without a row carries no HTTP
message: a bidirectional one is an unused request stream, a unidirectional
one has no known type. -/
def abortContext (c : Config) (state : Connection) (id : Nat) : Http3Spec.AbortStream × Bool × Bool :=
  match state.streams id with
  | some row => (abortStream row.kind, row.processed, decide (c.role = .client) && row.peerAskedRejected)
  | none => (if id % 4 < 2 then .request else .other, false, false)

/-- The code's known HTTP/3 meaning, if any, may be sent at this site. -/
def CodeAllowed (c : Config) (site : Http3Spec.CodeSite) (processed asked : Bool) (error : Error) : Prop :=
  ∀ meaning, Http3Spec.knownErrorCode error.code = some meaning →
    Http3Spec.CanSendCode c.role site processed asked meaning

/-- A queued stream abort uses a code permitted for the stream it names, in
the state the event started from. Other outputs carry no stream code. -/
def AbortOutputAllowed (c : Config) (state : Connection) : Lower → Prop
  | .reset id error =>
    CodeAllowed c (.resetStream (abortContext c state id).1) (abortContext c state id).2.1
      (abortContext c state id).2.2 error
  | .stop id error =>
    CodeAllowed c (.stopSending (abortContext c state id).1) (abortContext c state id).2.1
      (abortContext c state id).2.2 error
  | _ => True

/-- The event only appends to the lower queue, and every stream code it
appends is permitted. -/
def LocalAbortsAllowed (c : Config) (before after : Connection) : Prop :=
  ∃ added, after.lower = before.lower ++ added ∧ ∀ out ∈ added, AbortOutputAllowed c before out

/-- Local events that reset or stop streams. -/
def LocalAbortRefines (c : Config) (before : Connection) (event : Event) (after : Connection) : Prop :=
  match event with
  | .cancelRequest _ _ | .stopReading _ | .cancelPush _ | .cancelReceivedPush _
  | .sendGoaway _ | .tunnelFailure _ | .expirePush _ | .originInvalid
  | .openUnknown _ _ _ _ | .abandonAllocation _ _ => LocalAbortsAllowed c before after
  | _ => True

/-- A composable form: the codes are permitted, and the facts they are
judged by are unchanged, so later appends in the same event are judged the
same way. -/
structure AbortStep (c : Config) (before after : Connection) : Prop where
  appended : LocalAbortsAllowed c before after
  stable : ∀ id, abortContext c after id = abortContext c before id

theorem AbortStep.refl (c : Config) (state : Connection) : AbortStep c state state :=
  ⟨⟨[], by simp, by simp⟩, fun _ => rfl⟩

theorem AbortStep.trans {c : Config} {first middle last : Connection}
    (head : AbortStep c first middle) (tail : AbortStep c middle last) : AbortStep c first last := by
  obtain ⟨⟨added, extends₁, allowed₁⟩, stable₁⟩ := head
  obtain ⟨⟨more, extends₂, allowed₂⟩, stable₂⟩ := tail
  refine ⟨⟨added ++ more, by rw [extends₂, extends₁, List.append_assoc], ?_⟩, fun id => by
    rw [stable₂, stable₁]⟩
  intro out member
  rcases List.mem_append.mp member with early | late
  · exact allowed₁ out early
  · have allowed := allowed₂ out late
    cases out with
    | reset id error => simpa only [AbortOutputAllowed, stable₁] using allowed
    | stop id error => simpa only [AbortOutputAllowed, stable₁] using allowed
    | _ => trivial

theorem AbortStep.fold {c : Config} (step : Connection → Nat → Connection)
    (each : ∀ state id, AbortStep c state (step state id)) (ids : List Nat) (state : Connection) :
    AbortStep c state (ids.foldl step state) := by
  induction ids generalizing state with
  | nil => exact AbortStep.refl c state
  | cons id rest ih => exact (each state id).trans (ih (step state id))

/-- H3_REQUEST_REJECTED is the only code `CanSendCode` restricts. -/
theorem code_allowed {c : Config} {site : Http3Spec.CodeSite} {processed asked : Bool} {error : Error}
    (rejected : error.code = Http3Spec.H3Error.requestRejected.code →
      (c.role = .server → processed = false) ∧ (c.role = .client → site.onRequest = true ∧ asked = true)) :
    CodeAllowed c site processed asked error := by
  intro meaning known same
  subst same
  have code : Http3Spec.H3Error.requestRejected.code = error.code := by
    have found := List.find?_some known
    simpa using found
  exact rejected code.symm

theorem code_allowed_plain {c : Config} {site : Http3Spec.CodeSite} {processed asked : Bool}
    {error : Error} (other : error.code ≠ Http3Spec.H3Error.requestRejected.code) :
    CodeAllowed c site processed asked error :=
  code_allowed fun same => absurd same other

/-- An output whose stream code, if any, is not H3_REQUEST_REJECTED. -/
def SafeOutput : Lower → Prop
  | .reset _ error | .stop _ error => error.code ≠ Http3Spec.H3Error.requestRejected.code
  | _ => True

theorem AbortStep.safe {c : Config} {before after : Connection} {added : List Lower}
    (lower : after.lower = before.lower ++ added) (safe : ∀ out ∈ added, SafeOutput out)
    (stable : ∀ id, abortContext c after id = abortContext c before id) : AbortStep c before after := by
  refine ⟨⟨added, lower, ?_⟩, stable⟩
  intro out member
  have checked := safe out member
  cases out with
  | reset id error => exact code_allowed_plain checked
  | stop id error => exact code_allowed_plain checked
  | _ => trivial

/-- Outputs without a restricted code, from a state with the same streams. -/
theorem AbortStep.plain {c : Config} {before after : Connection} {added : List Lower}
    (lower : after.lower = before.lower ++ added) (safe : ∀ out ∈ added, SafeOutput out)
    (streams : after.streams = before.streams) : AbortStep c before after :=
  AbortStep.safe lower safe fun id => by simp [abortContext, streams]

theorem AbortStep.emit (c : Config) (state : Connection) (lower : List Lower) (upper : List Upper)
    (safe : ∀ out ∈ lower, SafeOutput out) : AbortStep c state (Http3Engine.emit state lower upper) :=
  AbortStep.plain rfl safe rfl

theorem AbortStep.emitControl (c : Config) (state : Connection) (frame : Frame) :
    AbortStep c state (Http3Engine.emitControl state frame) := by
  unfold Http3Engine.emitControl
  split
  · exact AbortStep.plain (added := [.frame _ frame]) rfl (by simp [SafeOutput]) rfl
  · exact AbortStep.plain (added := []) (by simp) (by simp) rfl

theorem AbortStep.putPush (c : Config) (state : Connection) (push : Nat) (value : Push) :
    AbortStep c state (Http3Engine.putPush state push value) :=
  AbortStep.plain (added := []) (by simp [Http3Engine.putPush]) (by simp) rfl

/-- The stream's code facts survive cancellation. Cancellation records a
server's own H3_REQUEST_REJECTED, which `CanSendCode` reads only for a client. -/
theorem abort_context_cancelled (c : Config) (state : Connection) (id : Nat) (row next : Stream)
    (found : state.streams id = some row) (kind : next.kind = row.kind)
    (processed : next.processed = row.processed)
    (asked : c.role = .client → next.peerAskedRejected = row.peerAskedRejected) (other : Nat) :
    abortContext c (Http3Engine.putStream state id next) other = abortContext c state other := by
  unfold abortContext
  simp only [Http3Engine.putStream]
  by_cases same : other = id
  · subst other
    cases role : c.role <;> simp_all
  · simp [same]

theorem AbortStep.abandon (c : Config) (state : Connection) (id : Nat) :
    AbortStep c state (Http3Engine.abandon c state id) := by
  unfold Http3Engine.abandon
  split
  · exact AbortStep.refl c state
  · rename_i row found
    split
    · exact AbortStep.refl c state
    · refine ⟨⟨[], by simp [Http3Engine.putStream], by simp⟩, fun other => ?_⟩
      simpa only [Http3Engine.putStream, abortContext] using
        abort_context_cancelled c state id row { row with decodingAbandoned := true } found rfl rfl
          (fun _ => rfl) other

/-- The code `cancelStream` puts on the wire. A client only replaces an
unrequested H3_REQUEST_REJECTED with H3_REQUEST_CANCELLED. -/
theorem AbortStep.cancelStream (c : Config) (state : Connection) (id : Nat) (error : Error)
    (known : Bool)
    (wire : error.code = Http3Spec.H3Error.requestRejected.code → error = .requestRejected)
    (permitted : ∀ row, state.streams id = some row → error = .requestRejected →
      (c.role = .server → row.processed = false) ∧ (c.role = .client → row.kind = .request)) :
    AbortStep c state (Http3Engine.cancelStream c state id error known) := by
  classical
  unfold Http3Engine.cancelStream
  split
  · exact AbortStep.refl c state
  · rename_i row found
    let sent := if c.role = .client ∧ error = .requestRejected ∧ row.peerAskedRejected = false
      then Error.requestCancelled else error
    let next : Stream := { row with
      receivingOpen := false, sendingOpen := false, pending := [], cancellationNotified := true,
      peerAskedRejected := row.peerAskedRejected || (c.role == .server && sent == .requestRejected) }
    have stablePut : ∀ other, abortContext c (Http3Engine.putStream state id next) other =
        abortContext c state other :=
      abort_context_cancelled c state id row next found rfl rfl (by
        intro client; simp [next, client])
    have abandoned := AbortStep.abandon c (Http3Engine.putStream state id next) id
    have pushed : AbortStep c (Http3Engine.putStream state id next)
        (match row.kind with
         | .push push => match (Http3Engine.abandon c (Http3Engine.putStream state id next) id).pushes push with
           | none => Http3Engine.abandon c (Http3Engine.putStream state id next) id
           | some p => Http3Engine.putPush (Http3Engine.abandon c (Http3Engine.putStream state id next) id)
               push { p with cancelled := true }
         | _ => Http3Engine.abandon c (Http3Engine.putStream state id next) id) := by
      split
      · split
        · exact abandoned
        · exact abandoned.trans (AbortStep.putPush c _ _ _)
      · exact abandoned
    have code : CodeAllowed c (.resetStream (abortStream row.kind)) row.processed
          (decide (c.role = .client) && row.peerAskedRejected) sent ∧
        CodeAllowed c (.stopSending (abortStream row.kind)) row.processed
          (decide (c.role = .client) && row.peerAskedRejected) sent := by
      constructor <;> apply code_allowed <;> intro rejected
      all_goals
        have chosen : sent = error := by
          by_contra changed
          have replaced : sent = .requestCancelled := by
            simp only [sent] at changed ⊢
            split <;> simp_all
          rw [replaced] at rejected
          exact absurd rejected (by decide)
        rw [chosen] at rejected
        have exact := wire rejected
        have facts := permitted row found exact
        refine ⟨facts.1, fun client => ?_⟩
        have asked : row.peerAskedRejected = true := by
          by_contra unasked
          have : sent = .requestCancelled := by simp [sent, client, exact, unasked]
          rw [this] at chosen
          rw [← chosen] at exact
          cases exact
        simp [abortStream, facts.2 client, client, asked, Http3Spec.CodeSite.onRequest]
    have first : AbortStep c state (Http3Engine.putStream state id next) :=
      ⟨⟨[], by simp [Http3Engine.putStream], by simp⟩, stablePut⟩
    have mid := first.trans pushed
    refine mid.trans ⟨⟨_, rfl, ?_⟩, fun _ => rfl⟩
    intro out member
    have context := mid.stable id
    simp only [abortContext, found] at context
    simp only [List.mem_append] at member
    rcases member with reset | stop
    · split at reset
      · simp only [List.mem_singleton] at reset
        subst reset
        simp only [AbortOutputAllowed, abortContext] at context ⊢
        rw [context]
        exact code.1
      · simp at reset
    · split at stop
      · simp only [List.mem_singleton] at stop
        subst stop
        simp only [AbortOutputAllowed, abortContext] at context ⊢
        rw [context]
        exact code.2
      · simp at stop

/-- A cancellation with a code other than H3_REQUEST_REJECTED. -/
theorem AbortStep.cancelOther (c : Config) (state : Connection) (id : Nat) (error : Error)
    (known : Bool) (other : error.code ≠ Http3Spec.H3Error.requestRejected.code) :
    AbortStep c state (Http3Engine.cancelStream c state id error known) :=
  AbortStep.cancelStream c state id error known (fun same => absurd same other)
    (fun _ _ same => absurd (same ▸ rfl : error.code = Http3Spec.H3Error.requestRejected.code) other)

theorem AbortStep.rejectPush (c : Config) (state : Connection) (push : Nat) :
    AbortStep c state (Http3Engine.rejectPush c state push) := by
  unfold Http3Engine.rejectPush
  split
  · exact AbortStep.refl c state
  · rename_i row found
    split
    · exact AbortStep.refl c state
    · have named := AbortStep.putPush c state push { row with cancelled := true }
      have sent : AbortStep c state (if c.role = .server ∨ row.stream = none then
          Http3Engine.emitControl (Http3Engine.putPush state push { row with cancelled := true }) (.cancelPush push)
          else Http3Engine.putPush state push { row with cancelled := true }) := by
        split
        · exact named.trans (AbortStep.emitControl c _ _)
        · exact named
      dsimp only
      split
      · exact sent
      · exact sent.trans (AbortStep.cancelOther c _ _ .requestCancelled false (by decide))

theorem AbortStep.stopReading {c : Config} {state next : Connection} {id : Nat}
    (admitted : Http3Engine.stopReading c state id = some next) : AbortStep c state next := by
  unfold Http3Engine.stopReading at admitted
  cases found : state.streams id with
  | none => simp [found] at admitted
  | some row =>
    simp only [found, Option.bind_eq_bind, Option.bind_some] at admitted
    split at admitted
    · cases admitted
    · cases admitted
      have put : AbortStep c state (Http3Engine.putStream state id
          { row with receivingOpen := false, pending := [] }) :=
        ⟨⟨[], by simp [Http3Engine.putStream], by simp⟩,
          abort_context_cancelled c state id row _ found rfl rfl (fun _ => rfl)⟩
      exact (put.trans (AbortStep.abandon c _ id)).trans
        (AbortStep.emit c _ _ _ (by simp [SafeOutput]; decide))

theorem AbortStep.sendGoaway (c : Config) (state : Connection) (bound : Nat) :
    AbortStep c state (Http3Engine.sendGoaway c state bound) := by
  unfold Http3Engine.sendGoaway
  have recorded : AbortStep c state { state with sentGoaway := some bound } :=
    AbortStep.plain (added := []) (by simp) (by simp) rfl
  have queued := recorded.trans (AbortStep.emitControl c _ (.goaway bound))
  dsimp only
  split
  · refine queued.trans (AbortStep.fold _ (fun next push => ?_) _ _)
    split
    · exact AbortStep.rejectPush c next push
    · exact AbortStep.refl c next
  · refine queued.trans (AbortStep.fold _ (fun next id => ?_) _ _)
    split
    · rename_i row found
      split
      · rename_i unprocessed
        refine AbortStep.cancelStream c next id .requestRejected true (fun _ => rfl) ?_
        intro same present _
        rw [found] at present
        cases present
        exact ⟨fun _ => unprocessed.2.2, fun _ => unprocessed.1⟩
      · exact AbortStep.refl c next
    · exact AbortStep.refl c next

theorem AbortStep.cancelPush (c : Config) (state : Connection) (push : Nat) :
    AbortStep c state (Http3Engine.cancelPush c state push) := by
  unfold Http3Engine.cancelPush
  have queued := (AbortStep.putPush c state push { (state.pushes push).getD {} with cancelled := true }).trans
    (AbortStep.emit c _ [.frame (state.localControl.getD 0) (.cancelPush push)] [] (by simp [SafeOutput]))
  dsimp only
  split
  · exact queued
  · exact queued.trans (AbortStep.cancelOther c _ _ .requestCancelled false (by decide))

theorem AbortStep.openUnknown {c : Config} {state : Connection} {id kind : Nat} {bytes : Bytes}
    {error : Option Error} (admitted : CanOpenUnknown c state id kind error) :
    AbortStep c state (Http3Engine.openUnknown state id kind bytes error) := by
  obtain ⟨_, ⟨_, absent⟩, _, parity, _, _, codes⟩ := admitted
  unfold Http3Engine.openUnknown
  have uni : ¬ id % 4 < 2 := by
    rw [parity]
    split <;> omega
  have created : AbortStep c state (Http3Engine.putStream { state with availableUni := none } id
      { kind := .ignored, isLocal := true, receivingOpen := false, sendingOpen := false }) := by
    refine ⟨⟨[], by simp [Http3Engine.putStream], by simp⟩, fun other => ?_⟩
    unfold abortContext
    by_cases same : other = id
    · subst other
      simp [Http3Engine.putStream, absent, uni, abortStream]
    · simp [Http3Engine.putStream, same]
  refine created.trans (AbortStep.emit c _ _ _ ?_)
  intro out member
  simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at member
  rcases member with (same | same) | ending
  · subst same; trivial
  · subst same; trivial
  · cases error with
    | none =>
      simp only [List.mem_singleton] at ending
      subst ending; trivial
    | some chosen =>
      simp only [List.mem_singleton] at ending
      subst ending
      rcases codes chosen rfl with noError | ⟨n, rfl, _, grease⟩
      · subst noError; simp [SafeOutput, Error.code, Http3Spec.H3Error.code]
      · simp only [SafeOutput, Error.code]
        intro same
        rw [same] at grease
        exact absurd grease (by decide)

/-- Every local event that resets or stops a stream uses permitted codes. -/
theorem core_local_abort_refines {c : Config} {state next : Connection} {event : Event}
    (step : CoreStep c state event next) : LocalAbortRefines c state event next := by
  cases step <;> try trivial
  case abandonAllocation direction id _ =>
    unfold Http3Engine.abandonAllocation
    refine ((?_ : AbortStep c state _).trans
      (AbortStep.emit c _ [.reset id .noError] [] (by simp [SafeOutput, Error.code, Http3Spec.H3Error.code]))).appended
    split <;> exact AbortStep.plain (added := []) (by simp) (by simp) rfl
  case cancelRequest id error valid =>
    obtain ⟨row, found, request, choice⟩ := valid
    refine (AbortStep.cancelStream c state id error _ ?_ ?_).appended
    · intro rejected
      split at choice
      · split at choice <;> (subst choice; first | rfl | exact absurd rejected (by decide))
      · rcases choice with cancelled | ⟨_, rejectedCode⟩
        · subst cancelled; exact absurd rejected (by decide)
        · exact rejectedCode
    · intro present same exact
      rw [found] at same
      cases same
      refine ⟨fun server => ?_, fun _ => request⟩
      rw [ite_eq_left server] at choice
      cases processed : row.processed
      · rfl
      · rw [processed, ite_eq_left rfl, exact] at choice
        cases choice
  case stopReading admitted => exact (AbortStep.stopReading admitted).appended
  case cancelPush push _ => exact (AbortStep.cancelPush c state push).appended
  case cancelReceivedPush push _ => exact (AbortStep.rejectPush c state push).appended
  case goaway bound _ => exact (AbortStep.sendGoaway c state bound).appended
  case unknownStream id kind bytes error valid _ => exact (AbortStep.openUnknown valid).appended
  case expirePush push promise _ _ _ _ =>
    show LocalAbortsAllowed c state _
    split
    · exact (AbortStep.refl c state).appended
    · exact ((AbortStep.putPush c state push _).trans
        (AbortStep.cancelOther c _ _ .requestCancelled false (by decide))).appended
  case originInvalid =>
    refine (((AbortStep.plain (added := []) (by simp) (by simp) rfl :
        AbortStep c state { state with originUsable := false }).trans
      (AbortStep.fold _ (fun next push => AbortStep.rejectPush c next push) _ _)).trans
      (AbortStep.emit c _ [] _ (by simp))).appended
  case tunnelFailure id _ =>
    exact (AbortStep.cancelOther c state id .connect false (by decide)).appended

#print axioms AbortStep.cancelStream
#print axioms core_local_abort_refines

end Http3Engine.Refinement
