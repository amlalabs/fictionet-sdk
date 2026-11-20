import Http3EngineSpec
import Http3EngineSpec.SatisfiableCodec
import Http3Writing
import Http3Payload
import Http3EngineSpec.Streaming
import Http3EngineSpec.FieldDecode

/-!
# The HTTP/3 engine obligations hold together

This file is a plain Lean model of an HTTP/3 engine. It imports no
translation. It shows that the obligations of the engine specification can
all hold at the same time, with the specification's own definitions
unchanged. The model's step follows the specification's own transition
function for each input (`coreNext`): the core result of `CoreStep`, with no
optional escalation and no alternative error code. Where that result is not
a spec step (a refused local command, or an input with several core results
such as an encoder instruction with a chosen table), it takes any spec
successor. It previews an input exactly when the input has a spec successor,
with a plan that realizes that successor (`fullPlan`), and so commits only
when the successor fits its output storage. Its driver is the
specification's `dispatch`, filtered by that admission.

* `model_meets`: every field of `Interface.Obligations`, for every setup
  authority and every storage capacity, raised to the
  configuration's mandatory and advertised-delivery floor (`Output.Capacity.withFloor`).
* `conforming`, `model_runs`, `model_drives`: an infinite execution of the
  model on the specification's example client conforms (`Conforms`: valid
  setup, initial state, distinct provider identities, a spec step at every
  index, and `Progress`: the dispatch decision at every offered turn), and
  the model's step and driver produce it.
* `startup_serviced`, `push_expired`, `queues_drained`,
  `closed_by_transport`: in that execution the offered turns do the work:
  control startup with SETTINGS first, push expiry, lower and upper drains;
  then the transport closes it.
* `blocked_run`, `blocked_model_run`, `blocked_model_resumes`,
  `blocked_resumes`: a server's section blocked on the dynamic table
  becomes ready when the entry arrives; the resume turn dispatches the
  resume and the model processes the section (RFC 9204 section 2.2.1).
* `all_obligations`: these together with `StreamingObligations` (the
  model's transitions with the specification's incremental readers), the
  stream-service components, the HTTP/3 codec and writer, and the QPACK
  codec (`Qpack.Satisfiable.codec_meets`, in `SatisfiableCodec`) and writer,
  in one structure.
-/

noncomputable section

namespace Http3Engine
namespace Satisfiable

open Interface

/-! ## The model -/

/-- The critical stream a correlation ticket names (`Critical.ticket`). -/
def criticalOfTicket : Nat → Option Critical
  | 0 => some .control
  | 1 => some .encoder
  | 2 => some .decoder
  | _ => none

/-- The specification's transition function for each input: the result of
the `CoreStep` constructor for that input. -/
def coreNext (c : Config) (s : Connection) : Event → Connection
  | .sendOpportunity => flushFeedback (requestStartup s)
  | .openQpack kind => requestCritical s kind
  | .allocate dir => allocate s dir
  | .abandonAllocation dir id => abandonAllocation s dir id
  | .retireStream id => retireStream s id
  | .retirePush push => retirePush s push
  | .opened request id =>
    if s.opening = some request then
      match criticalOfTicket request.ticket with
      | some kind => flushFeedback (startup c s kind id)
      | none => s
    else allocationComplete s request id
  | .openFailed request reason =>
    if s.opening = some request then startupFailed s reason else allocationFailed s request reason
  | .peerOpen id => peerOpen c s id
  | .dataChunk id bytes => receiveFrame c s id (.data bytes) false false false
  | .prefix id kind stop => peerPrefix c s id kind stop
  | .pushId id push => peerPushId c s id push
  | .frame id f duplicates excess repair => receiveFrame c s id f duplicates excess repair
  | .sectionPrefix id push pfx => receiveSectionPrefix c s id push pfx
  | .sectionRequired id push encoded => receiveSectionRequired c s id push encoded
  | .sectionComplete id sec duplicates excess repair => receiveSectionComplete c s id sec duplicates excess repair
  | .sectionTooLarge id _ => receiveSectionTooLarge c s id
  | .encoder id i => receiveEncoder c s id i
  | .decoder id i => receiveDecoder s id i
  | .malformed id fault => faultResult c s id fault false
  | .finish id => receiveFinish c s id
  | .reset id error => receiveReset c s id error
  | .stop id error => receiveStop c s id error
  | .unknownData _ bytes => receiveUnknown c s bytes.length
  | .resume id duplicates excess repair => resume c s id duplicates excess repair
  | .request id target fields sec _ => sendRequest c s id target fields sec
  | .headers id fields sec overrideLimit => (sendHeaders c s id fields sec overrideLimit).getD s
  | .data id bytes => (sendData c s id bytes).getD s
  | .finishSending id expected => (finishSending c s id expected).getD s
  | .promise parent push fields sec _ => sendPromise c s parent push fields sec
  | .openPush id push => openPush s id push
  | .increasePush push => increasePush s push
  | .cancelPush push => cancelPush c s push
  | .cancelReceivedPush push => rejectPush c s push
  | .cancelRequest id error => cancelStream c s id error (error == .requestRejected)
  | .stopReading id => (stopReading c s id).getD s
  | .sendGoaway bound => sendGoaway c s bound
  | .encode _ _ => s
  | .feedback i => (feedbackOne s i).getD s
  | .sendUnknown id kind bytes => emit s [.frame id (.unknown kind bytes)] []
  | .openUnknown id kind bytes error => openUnknown s id kind bytes error
  | .tick now => { s with now := now }
  | .transportActivity => { s with lastActivity := s.now }
  | .earlyOutcome _ accepted => earlyOutcome c s accepted
  | .earlyRestarted _ newEpoch => earlyRestarted c s newEpoch
  | .expirePush push =>
    match s.pushes push with
    | some p =>
      match p.stream with
      | some id => cancelStream c (putPush s push { p with cancelled := true }) id .requestCancelled
      | none => s
    | none => s
  | .excessive => connectionError s .excessiveLoad
  | .keepalive => emit s [.keepalive] []
  | .idleClose =>
    emit { s with closed := true } []
      ([.closed .idleTimeout] ++ if c.role = .client then [.newConnection] else [])
  | .gracefulClose => connectionError s .noError
  | .abortConnection => connectionError s .noError
  | .transportClosed cause => providerClosed c s cause
  | .tunnelFailure id => cancelStream c s id .connect
  | .originInvalid =>
    emit (s.pushIds.foldl (rejectPush c) { s with originUsable := false }) [] [.newConnection]
  | .serviceUnavailable => emit s [] [.fallback]
  | .drain low up => { s with lower := s.lower.drop low, upper := s.upper.drop up }

/-- The model's preferred successor: the core result with closure
notifications applied, as `Step` applies them. -/
def candidate (c : Config) (s : Connection) (event : Event) : Connection :=
  closeNotifications c s (coreNext c s event)

/-- The successor the model commits: the core result when it is a spec
step, otherwise any spec successor (the state itself if there is none, which
`prepare` never admits). -/
def successor (c : Config) (s : Connection) (event : Event) : Connection := by
  classical
  exact if Step c s event (candidate c s event) then candidate c s event
    else if h : ∃ after, Step c s event after then Classical.choose h else s

theorem successor_step {c : Config} {s : Connection} {event : Event}
    (h : ∃ after, Step c s event after) : Step c s event (successor c s event) := by
  classical
  unfold successor
  by_cases hcand : Step c s event (candidate c s event)
  · rw [ite_eq_left hcand]
    exact hcand
  · rw [ite_eq_right hcand, dite_eq_left_of_eq_true (eq_true h)]
    exact Classical.choose_spec h

theorem successor_candidate {c : Config} {s : Connection} {event : Event}
    (h : Step c s event (candidate c s event)) : successor c s event = candidate c s event := by
  classical
  unfold successor
  rw [ite_eq_left h]

/-- The plan that moves the whole retained queue into the new one: every
retained output is taken and the successor's queues are added, with the
QPACK and deferred storage released and charged in full. It realizes any
transition (`fullPlan_realizes`). -/
def fullPlan (before after : Connection) : Output.Plan where
  lowerTaken := before.lower.length
  upperTaken := before.upper.length
  lowerAdded := after.lower
  upperAdded := after.upper
  sectionsReleased := outstandingStorage before.qpack.outstanding
  sectionsAdded := outstandingStorage after.qpack.outstanding
  deferredReleased := Output.deferred before
  deferredAdded := Output.deferred after

theorem fullPlan_realizes (before after : Connection) :
    (fullPlan before after).Realizes before after := by
  simp [Output.Plan.Realizes, fullPlan, Output.Plan.lowerQueue, Output.Plan.upperQueue]

/-- With the full plan, reservation is exactly the bound on the successor. -/
theorem reserve_fullPlan (capacity : Output.Capacity) (before after : Connection) :
    Output.reserve capacity before (fullPlan before after) = true ↔ Output.Bounded capacity after :=
  Output.reserve_iff_bounded (fullPlan_realizes before after)

/-- The model's state: its configuration, fixed at start, and the
specification's connection state. -/
abbrev State := Config × Connection

/-- The model's preview: a plan exactly when the input has a spec successor. -/
def prepareModel (st : State) (event : Event) : Option Output.Plan := by
  classical
  exact if ∃ after, Step st.1 st.2 event after then some (fullPlan st.2 (successor st.1 st.2 event))
    else none

/-- The model engine raises setup provision to the advertised-delivery and
mandatory floor. The concrete runs below retain their original smaller queue
bounds; monotonicity transports those proofs to this setup provision. -/
def model (capacity : Output.Capacity) : Engine State where
  start config n := (config, initial config n)
  supports _ := True
  capacity st := capacity.withFloor st.1
  prepare := prepareModel
  commit st event := (st.1, successor st.1 st.2 event)
  write st out := Classical.choose (writeAllowed_total st.2.peerSettings.table out)
  drive config st opportunity :=
    (dispatch config st.2 opportunity).filter fun event =>
      match prepareModel st event with
      | none => false
      | some plan => Output.reserve (capacity.withFloor st.1) st.2 plan
  view st := st.2

theorem model_step_some {capacity : Output.Capacity} {st next : State} {event : Event}
    (h : (model capacity).step st event = some next) :
    next.1 = st.1 ∧ Step st.1 st.2 event next.2 := by
  classical
  unfold Engine.step Engine.submit at h
  by_cases e : ∃ after, Step st.1 st.2 event after
  · have hp : (model capacity).prepare st event =
        some (fullPlan st.2 (successor st.1 st.2 event)) := by
      simp [model, prepareModel, e]
    rw [hp] at h
    by_cases r : Output.reserve (capacity.withFloor st.1) st.2 (fullPlan st.2 (successor st.1 st.2 event)) = true
    · simp only [model, r, ite_true] at h
      cases h
      exact ⟨rfl, successor_step e⟩
    · simp [model, r] at h
  · have hp : (model capacity).prepare st event = none := by
      simp [model, prepareModel, e]
    simp [hp] at h

/-- On an input whose core result is a spec step within the storage bound,
the model takes it. -/
theorem model_step_candidate {capacity : Output.Capacity} {c : Config} {s : Connection}
    {event : Event} (h : Step c s event (candidate c s event))
    (fits : Output.Bounded (capacity.withFloor c) (candidate c s event)) :
    (model capacity).step (c, s) event = some (c, candidate c s event) := by
  classical
  have e : ∃ after, Step c s event after := ⟨_, h⟩
  have r : Output.reserve (capacity.withFloor c) s (fullPlan s (candidate c s event)) = true :=
    (reserve_fullPlan _ s _).2 fits
  simp [Engine.step, Engine.submit, model, prepareModel, e, successor_candidate h, r]

/-- Every reachable state carries the configuration it started with. -/
theorem reachable_config {capacity : Output.Capacity} {trust : SetupTrust} {config : Config}
    {st : State} (h : (model capacity).Reachable trust config st) : st.1 = config := by
  induction h with
  | start => rfl
  | step _ _ hs ih => rw [(model_step_some hs).1, ih]

theorem initial_bounded (capacity : Output.Capacity) (c : Config) (n : Negotiated) :
    Output.Bounded capacity (initial c n) := by
  simp [Output.Bounded, initial, Output.deferred, outstandingStorage, Output.applicationCharge,
    Output.mandatoryCharge, Output.applicationItems, Admission.charge]

/-! ## Steps -/

theorem closeNotifications_open {c : Config} {before after : Connection}
    (stays : after.closed = false) : closeNotifications c before after = after := by
  simp [closeNotifications, stays]

theorem closeNotifications_closed {c : Config} {before after : Connection}
    (closed : before.closed = true) : closeNotifications c before after = after := by
  simp [closeNotifications, closed]

theorem emit_nil (s : Connection) : emit s [] [] = s := by
  cases s
  simp [emit, acceptedFloor]

/-- The state after draining `low` lower and `up` upper outputs. -/
def drained (s : Connection) (low up : Nat) : Connection :=
  { s with lower := s.lower.drop low, upper := s.upper.drop up }

/-- A live input whose core result stays open is a spec step. -/
theorem step_live {c : Config} {s next : Connection} {event : Event}
    (live : s.closed = false) (ready : InputReady c s event) (core : CoreStep c s event next)
    (stays : next.closed = false) : Step c s event next := by
  refine Or.inl ⟨live, ready, next, next, .core next core, Or.inl rfl, ?_⟩
  exact (closeNotifications_open stays).symm

/-- A live input whose core result closes is a spec step with closure
notifications. -/
theorem step_closing {c : Config} {s next : Connection} {event : Event}
    (live : s.closed = false) (ready : InputReady c s event) (core : CoreStep c s event next) :
    Step c s event (closeNotifications c s next) :=
  Or.inl ⟨live, ready, next, next, .core next core, Or.inl rfl, rfl⟩

/-- A drain of an available prefix is a spec step, open or closed. -/
theorem step_drain {c : Config} {s : Connection} {low up : Nat}
    (lowBound : low ≤ s.lower.length) (upBound : up ≤ s.upper.length)
    (started : s.closed = false → s.localControl = none →
      ∀ out ∈ s.lower.take low, StartupOutput out) :
    Step c s (.drain low up) (drained s low up) :=
  Or.inr ⟨low, up, rfl, lowBound, upBound, started, rfl⟩

theorem candidate_drain (c : Config) (s : Connection) (low up : Nat) :
    candidate c s (.drain low up) = drained s low up := by
  unfold candidate
  cases h : s.closed
  · exact closeNotifications_open (by simp [coreNext, h])
  · exact closeNotifications_closed h

theorem ready_of {c : Config} {s : Connection} {event : Event}
    (restart : s.restartPending = none) (early : s.earlyPending = false) :
    InputReady c s event := by
  unfold InputReady
  rw [restart]
  cases event <;> simp [early]

/-! ## A client execution

The example client of the specification (`Examples.config`), under the
simulation setup `Examples.negotiated`, admitted by `Examples.setupTrust`. -/

abbrev config : Config := Examples.config
abbrev negotiated : Negotiated := Examples.negotiated

theorem config_valid : ConfigValid config := by
  refine ⟨?_, rfl, by decide, by decide, ?_, ?_, by decide, by decide,
    by decide, by decide, by decide, by decide +kernel⟩
  · refine ⟨?_, by decide, ⟨⟨0x21, 0⟩, by simp [config, Examples.config], rfl⟩⟩
    intro setting member
    have same : setting = ⟨0x21, 0⟩ ∨ setting = ⟨6, 16384⟩ := by
      simpa [config, Examples.config] using member
    rcases same with same | same <;> subst setting <;> unfold VarInt <;> decide
  · intro server
    cases server
  · intro scheme h
    exact h

theorem negotiated_valid : NegotiatedValid config negotiated := by
  simp [NegotiatedValid, config, negotiated, Examples.config, Examples.negotiated,
    Http3Stream.counterBound]

theorem setup_evidence : SetupEvidence Examples.setupTrust config negotiated := by
  simp [SetupEvidence, Examples.setupTrust, config, negotiated, Examples.config,
    Examples.negotiated]

/-- The model meets every field of the engine's obligation structure, for
every setup authority and every storage capacity raised to the configuration's floor. -/
theorem model_meets (trust : SetupTrust) (capacity : Output.Capacity) :
    Obligations trust (model capacity) where
  supported := ⟨config, negotiated, config_valid, negotiated_valid, trivial⟩
  start _ _ _ _ _ := rfl
  prepareSound config st event plan _ reach h := by
    classical
    have hc := reachable_config reach
    simp only [model, prepareModel] at h ⊢
    split at h
    · rename_i e
      cases h
      exact ⟨by rw [← hc]; exact successor_step e, fullPlan_realizes _ _, trivial⟩
    · cases h
  prepareComplete config st event after _ reach _ h := by
    classical
    have hc := reachable_config reach
    have e : ∃ after, Step st.1 st.2 event after := ⟨after, by simpa [model, hc] using h⟩
    simp [model, prepareModel, e]
  startBounded config n := initial_bounded _ config n
  startFloor config _ _ := Output.Capacity.withFloor_floor capacity config
  write _ st out _ _ := Classical.choose_spec (writeAllowed_total st.2.peerSettings.table out)
  drive _ _ _ _ _ := rfl

/-- The server's push stream 3 once its push ID is read, before any promise. -/
def pushStream : Stream := { kind := .push 0, isLocal := false, sendingOpen := false }

/-- The push once its stream is known, and once it is cancelled. -/
def pushSeen : Push := { stream := some 3, firstSeen := 0 }
def pushCancelled : Push := { pushSeen with cancelled := true }

/-- The push stream after cancellation. -/
def pushStreamCancelled : Stream :=
  { pushStream with
    receivingOpen := false
    sendingOpen := false
    pending := []
    cancellationNotified := true }

def s0 : Connection := initial config negotiated
def s1 : Connection := flushFeedback (requestStartup s0)
def s2 : Connection := drained s1 1 0
def s3 : Connection := flushFeedback (startup config s2 .control 2)
def s4 : Connection := drained s3 2 0
def s5 : Connection := allocate s4 .bidi
def s6 : Connection := drained s5 1 0
def s7 : Connection := allocationComplete s6 ⟨0, 3, .bidi⟩ 0
def s8 : Connection := drained s7 0 1
def s9 : Connection := increasePush s8 0
def s10 : Connection := drained s9 1 0
def s11 : Connection := putStream s10 3
  { kind := .prefix, isLocal := false, sendingOpen := false }
def s12 : Connection := peerPrefix config s11 3 1 false
def s13 : Connection :=
  { putStream (putPush s12 0 pushSeen) 3 pushStream with pushCount := 1 }
def s14 : Connection := { s13 with now := 1 }
def s15 : Connection :=
  emit (putPush (putStream (putPush s14 0 pushCancelled) 3 pushStreamCancelled) 0 pushCancelled)
    [.stop 3 .requestCancelled] [.cancelled 3 .requestCancelled false]
def s15b : Connection := drained s15 1 0
def s16 : Connection := drained s15b 0 1
def s17 : Connection := providerClosed config s16 (.transport 0)
def s18 : Connection := drained s17 0 1

/-- The execution: startup, an allocation, a push that expires, closure. -/
def events : Nat → Event
  | 0 => .sendOpportunity
  | 1 => .drain 1 0
  | 2 => .opened ⟨0, 0, .uni⟩ 2
  | 3 => .drain 2 0
  | 4 => .allocate .bidi
  | 5 => .drain 1 0
  | 6 => .opened ⟨0, 3, .bidi⟩ 0
  | 7 => .drain 0 1
  | 8 => .increasePush 0
  | 9 => .drain 1 0
  | 10 => .peerOpen 3
  | 11 => .prefix 3 1 false
  | 12 => .pushId 3 0
  | 13 => .tick 1
  | 14 => .expirePush 0
  | 15 => .drain 1 0
  | 16 => .drain 0 1
  | 17 => .transportClosed (.transport 0)
  | 18 => .drain 0 1
  | _ => .drain 0 0

def states : Nat → Connection
  | 0 => s0 | 1 => s1 | 2 => s2 | 3 => s3 | 4 => s4 | 5 => s5 | 6 => s6
  | 7 => s7 | 8 => s8 | 9 => s9 | 10 => s10 | 11 => s11 | 12 => s12 | 13 => s13
  | 14 => s14 | 15 => s15 | 16 => s15b | 17 => s16 | 18 => s17 | _ => s18

/-- The service turns the driver offers; the other inputs come from the
network, the application or the clock. -/
def opportunities : Nat → Option Opportunity
  | 0 => some .service
  | 1 => some (.lower 1)
  | 3 => some (.lower 2)
  | 5 => some (.lower 1)
  | 7 => some (.upper 1)
  | 9 => some (.lower 1)
  | 14 => some (.expire 0)
  | 15 => some (.lower 1)
  | 16 => some (.upper 1)
  | 18 => some (.upper 1)
  | _ => none

/-- Output storage for the example: room for every queue in the run. -/
def capacity : Output.Capacity := ⟨512, 512, 8, 32, 512, 512⟩

/-! ### The classical transitions, computed -/

theorem peerOpen_s10 : peerOpen config s10 3 = s11 := by
  have used : s10.streams 3 = none := by decide
  have goaway : s10.sentGoaway = none := by decide
  have var : VarInt 3 := by unfold VarInt; decide
  unfold peerOpen
  simp only [used, var, goaway, config, Examples.config]
  simp
  rfl

theorem peerPushId_s12 : peerPushId config s12 3 0 = s13 := by
  have stream3 : s12.streams 3 = some { kind := .pushPrefix, isLocal := false, sendingOpen := false } := by
    decide
  have maximum : s12.sentMaximumPush = some 0 := by decide
  have push0 : s12.pushes 0 = none := by decide
  have var : VarInt 0 := by unfold VarInt; decide
  unfold peerPushId
  have discarded : ¬ DiscardedPush s12 0 := by unfold DiscardedPush; decide
  simp only [stream3, maximum, push0, var, discarded, config, Examples.config]
  simp
  rfl

theorem expire_s14 :
    cancelStream config (putPush s14 0 pushCancelled) 3 .requestCancelled = s15 := by
  have stream3 : (putPush s14 0 pushCancelled).streams 3 = some pushStream := by decide
  unfold cancelStream
  simp only [stream3]
  simp [abandon, config, Examples.config, settingsValues, pushStream, RetrySafe]
  rfl

theorem notify_s16 :
    closeNotifications config s16 (providerClosed config s16 (.transport 0)) = s17 := by
  have ids : (providerClosed config s16 (.transport 0)).streamIds = [2, 3] := by decide
  have stream2 : (providerClosed config s16 (.transport 0)).streams 2 =
      some { kind := .control, isLocal := true, receivingOpen := false, settingsSeen := true } := by
    decide
  have stream3 : (providerClosed config s16 (.transport 0)).streams 3 = some pushStreamCancelled := by
    decide
  have live : s16.closed = false := by decide
  unfold closeNotifications
  simp only [live, ids]
  simp [stream2, stream3, pushStreamCancelled, pushStream, emit_nil]
  rfl

/-! ### Every edge is a spec step, and the one the model takes -/

/-- A live edge whose core result stays open. -/
theorem edge_live {c : Config} {s next : Connection} {event : Event}
    (live : s.closed = false) (ready : InputReady c s event) (core : CoreStep c s event next)
    (stays : next.closed = false) (fn : coreNext c s event = next) :
    Step c s event next ∧ candidate c s event = next :=
  ⟨step_live live ready core stays, by unfold candidate; rw [fn]; exact closeNotifications_open stays⟩

/-- A drain edge. -/
theorem edge_drain {c : Config} {s next : Connection} {low up : Nat}
    (lowBound : low ≤ s.lower.length) (upBound : up ≤ s.upper.length)
    (started : s.closed = false → s.localControl = none →
      ∀ out ∈ s.lower.take low, StartupOutput out)
    (result : drained s low up = next) :
    Step c s (.drain low up) next ∧ candidate c s (.drain low up) = next := by
  subst result
  exact ⟨step_drain lowBound upBound started, candidate_drain c s low up⟩

theorem not_startup {s : Connection} {low : Nat} (control : s.localControl ≠ none) :
    s.closed = false → s.localControl = none → ∀ out ∈ s.lower.take low, StartupOutput out :=
  fun _ h => absurd h control

theorem fresh_control : FreshUni config s2 2 := by
  unfold FreshUni VarInt
  decide

theorem fresh_bidi : FreshLocal config s6 .bidi 0 := by
  unfold FreshLocal VarInt
  decide

theorem can_increase : CanIncreasePush config s8 0 := by
  refine ⟨rfl, by decide, by unfold VarInt; decide, ?_, ?_⟩
  · decide
  · intro old h
    simp [s8, drained, s7, allocationComplete, emit, s6, s5, allocate, s4, s3, startup, flushFeedback,
      putStream, s2, s1, requestStartup, requestCritical, nextCritical, s0, initial] at h

/-- An edge of the execution: a spec step, and the step the model takes. -/
def Edge (s : Connection) (event : Event) (next : Connection) : Prop :=
  Step config s event next ∧ candidate config s event = next

theorem edge0 : Edge s0 .sendOpportunity s1 :=
  edge_live rfl (ready_of rfl rfl) (.startup s0) (by decide) rfl

theorem edge1 : Edge s1 (.drain 1 0) s2 := by
  refine edge_drain (by decide) (by decide) ?_ rfl
  intro _ _
  have first : s1.lower.take 1 = [.requestOpen ⟨0, 0, .uni⟩] := by decide
  rw [first]
  intro out h
  simp only [List.mem_singleton] at h
  subst h
  trivial

theorem edge2 : Edge s2 (.opened ⟨0, 0, .uni⟩ 2) s3 :=
  edge_live (by decide) (ready_of (by decide) (by decide))
    (.opened s2 ⟨0, 0, .uni⟩ .control 2 (by decide) rfl (by decide) (by decide) fresh_control)
    (by decide) (by simp [coreNext, criticalOfTicket, show s2.opening = some ⟨0, 0, .uni⟩ by decide]; rfl)

theorem edge3 : Edge s3 (.drain 2 0) s4 := edge_drain (by decide) (by decide) (not_startup (by decide)) rfl

theorem edge4 : Edge s4 (.allocate .bidi) s5 :=
  edge_live (by decide) (ready_of (by decide) (by decide))
    (.allocate s4 .bidi (by unfold CanAllocate; decide)) (by decide) rfl

theorem edge5 : Edge s5 (.drain 1 0) s6 := edge_drain (by decide) (by decide) (not_startup (by decide)) rfl

theorem edge6 : Edge s6 (.opened ⟨0, 3, .bidi⟩ 0) s7 :=
  edge_live (by decide) (ready_of (by decide) (by decide))
    (.allocated s6 ⟨0, 3, .bidi⟩ 0 (by decide) rfl (by decide) (by decide) (by decide) fresh_bidi)
    (by decide) (by simp [coreNext, show s6.opening = none by decide]; rfl)

theorem edge7 : Edge s7 (.drain 0 1) s8 := edge_drain (by decide) (by decide) (not_startup (by decide)) rfl

theorem edge8 : Edge s8 (.increasePush 0) s9 :=
  edge_live (by decide) (ready_of (by decide) (by decide)) (.increasePush s8 0 can_increase)
    (by decide) rfl

theorem edge9 : Edge s9 (.drain 1 0) s10 := edge_drain (by decide) (by decide) (not_startup (by decide)) rfl

theorem edge10 : Edge s10 (.peerOpen 3) s11 := by
  have core := CoreStep.peerOpen (c := config) s10 3
    ⟨by unfold ProviderStreamId VarInt; decide, by decide⟩
    ⟨rfl, by intro push previous found; change (none : Option Push) = some previous at found; cases found⟩
      (by decide)
  rw [peerOpen_s10] at core
  exact edge_live (by decide) (ready_of (by decide) (by decide)) core (by decide) peerOpen_s10

theorem edge11 : Edge s11 (.prefix 3 1 false) s12 :=
  edge_live (by decide) (ready_of (by decide) (by decide))
    (.prefix s11 3 1 false (by unfold VarInt; decide) ⟨_, rfl, rfl, rfl⟩) (by decide) rfl

theorem edge12 : Edge s12 (.pushId 3 0) s13 := by
  have core := CoreStep.pushId (c := config) s12 3 0 (by unfold VarInt; decide) ⟨_, rfl, rfl, rfl⟩
  rw [peerPushId_s12] at core
  exact edge_live (by decide) (ready_of (by decide) (by decide)) core (by decide) peerPushId_s12

theorem edge13 : Edge s13 (.tick 1) s14 :=
  edge_live (by decide) (ready_of (by decide) (by decide)) (.tick s13 1 (by decide)) (by decide) rfl

theorem edge14 : Edge s14 (.expirePush 0) s15 := by
  have found : s14.pushes 0 = some pushSeen := by decide
  have core := CoreStep.expirePush (c := config) s14 0 pushSeen found rfl (by simp [pushSeen])
    (by decide)
  have core' : CoreStep config s14 (.expirePush 0) s15 := by
    rw [← expire_s14]
    exact core
  refine edge_live (by decide) (ready_of (by decide) (by decide)) core' (by decide) ?_
  simp only [coreNext, found]
  exact expire_s14

theorem edge15 : Edge s15 (.drain 1 0) s15b :=
  edge_drain (by decide) (by decide) (not_startup (by decide)) rfl

theorem edge15b : Edge s15b (.drain 0 1) s16 :=
  edge_drain (by decide) (by decide) (not_startup (by decide)) rfl

theorem edge16 : Edge s16 (.transportClosed (.transport 0)) s17 := by
  have step := step_closing (by decide) (ready_of (by decide) (by decide))
    (CoreStep.transportClosed (c := config) s16 (.transport 0)
      (by unfold Http3Stream.CloseCause.Valid; decide))
  rw [notify_s16] at step
  exact ⟨step, notify_s16⟩

theorem edge17 : Edge s17 (.drain 0 1) s18 := edge_drain (by decide) (by decide) (fun h => absurd h (by decide)) rfl

theorem edge18 : Edge s18 (.drain 0 0) s18 :=
  edge_drain (by decide) (by decide) (fun h => absurd h (by decide)) (by simp [drained])

theorem edge : ∀ n, Edge (states n) (events n) (states (n + 1))
  | 0 => edge0 | 1 => edge1 | 2 => edge2 | 3 => edge3 | 4 => edge4 | 5 => edge5
  | 6 => edge6 | 7 => edge7 | 8 => edge8 | 9 => edge9 | 10 => edge10 | 11 => edge11
  | 12 => edge12 | 13 => edge13 | 14 => edge14 | 15 => edge15 | 16 => edge15b | 17 => edge16
  | 18 => edge17 | _ + 19 => edge18

theorem states_tail (n : Nat) : states (n + 19) = s18 := rfl

/-- Every state of the run fits the example's output storage. -/
theorem bounded : ∀ n, Output.Bounded capacity (states n)
  | 0 => by unfold Output.Bounded; decide
  | 1 => by unfold Output.Bounded; decide
  | 2 => by unfold Output.Bounded; decide
  | 3 => by unfold Output.Bounded; decide
  | 4 => by unfold Output.Bounded; decide
  | 5 => by unfold Output.Bounded; decide
  | 6 => by unfold Output.Bounded; decide
  | 7 => by unfold Output.Bounded; decide
  | 8 => by unfold Output.Bounded; decide
  | 9 => by unfold Output.Bounded; decide
  | 10 => by unfold Output.Bounded; decide
  | 11 => by unfold Output.Bounded; decide
  | 12 => by unfold Output.Bounded; decide
  | 13 => by unfold Output.Bounded; decide
  | 14 => by unfold Output.Bounded; decide
  | 15 => by unfold Output.Bounded; decide
  | 16 => by unfold Output.Bounded; decide
  | 17 => by unfold Output.Bounded; decide
  | 18 => by unfold Output.Bounded; decide
  | n + 19 => by rw [states_tail]; unfold Output.Bounded; decide

/-- RFC 9000 sections 2.1 and 4.6: each stream identity is reported opened
once: the control stream 2, the bidirectional stream 0, the peer's push
stream 3. -/
theorem opened_identities (n id : Nat) (h : openedIdentity (events n) = some id) :
    (n = 2 ∧ id = 2) ∨ (n = 6 ∧ id = 0) ∨ (n = 10 ∧ id = 3) := by
  match n with
  | 0 | 1 | 3 | 4 | 5 | 7 | 8 | 9 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 =>
    simp [events, openedIdentity] at h
  | 2 => simp [events, openedIdentity] at h; omega
  | 6 => simp [events, openedIdentity] at h; omega
  | 10 => simp [events, openedIdentity] at h; omega
  | _ + 19 => simp [events, openedIdentity] at h

theorem provider_names : ProviderNames states events := by
  intro earlier later id before _ first second
  have a := opened_identities earlier id first
  have b := opened_identities later id second
  omega

/-- The dispatch decision at each offered turn is the run's input. -/
theorem dispatched : ∀ n opportunity, opportunities n = some opportunity →
    dispatch config (states n) opportunity = some (events n)
  | 0, _, h => by
    cases h
    simp [dispatch, states, s0, initial, InputReady, nextCritical, events, negotiated,
      Examples.negotiated, config, Examples.config]
  | 1, _, h => by
    cases h
    have lower : s1.lower = [.requestOpen ⟨0, 0, .uni⟩] := by decide
    simp [dispatch, states, events, lowerAllowance, lower, startupPrefix, StartupOutput,
      show s1.closed = false by decide, show s1.localControl = none by decide]
  | 3, _, h => by
    cases h
    simp [dispatch, states, events, lowerAllowance, show s3.lower.length = 2 by decide,
      show s3.localControl = some 2 by decide]
  | 5, _, h => by
    cases h
    simp [dispatch, states, events, lowerAllowance, show s5.lower.length = 1 by decide,
      show s5.localControl = some 2 by decide]
  | 7, _, h => by
    cases h
    simp [dispatch, states, events, show s7.upper.length = 1 by decide]
  | 9, _, h => by
    cases h
    simp [dispatch, states, events, lowerAllowance, show s9.lower.length = 1 by decide,
      show s9.localControl = some 2 by decide]
  | 14, _, h => by
    cases h
    have found : s14.pushes 0 = some pushSeen := by decide
    have ready : InputReady config s14 (.expirePush 0) := ready_of (by decide) (by decide)
    have due : s14.closed = false ∧ InputReady config s14 (.expirePush 0) ∧
        ∃ p, s14.pushes 0 = some p ∧ p.fields = none ∧ p.stream ≠ none ∧
          p.firstSeen + config.pushWaitMilliseconds ≤ s14.now :=
      ⟨by decide, ready, pushSeen, found, rfl, by simp [pushSeen], by decide⟩
    show dispatch config s14 (.expire 0) = some (.expirePush 0)
    simp only [dispatch]
    rw [ite_eq_left due]
  | 15, _, h => by
    cases h
    simp [dispatch, states, events, lowerAllowance, show s15.lower.length = 1 by decide,
      show s15.localControl = some 2 by decide]
  | 16, _, h => by
    cases h
    simp [dispatch, states, events, show s15b.upper.length = 1 by decide]
  | 18, _, h => by
    cases h
    simp [dispatch, states, events, show s17.upper.length = 1 by decide]
  | 2, _, h | 4, _, h | 6, _, h | 8, _, h | 10, _, h | 11, _, h | 12, _, h | 13, _, h
  | 17, _, h | _ + 19, _, h => by simp [opportunities] at h

theorem progress : Progress config states events opportunities := by
  intro n opportunity event offered chosen
  rw [dispatched n opportunity offered] at chosen
  exact Option.some.inj chosen

/-- RFC 9114 section 4.1: the run sends no field section, so it leaves no
trailer section without its FIN. -/
theorem closes_after_trailers : ClosesAfterTrailers states events := by
  intro n id fields sec overrideLimit _ sent
  exfalso
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 =>
    simp [events] at sent
  | _ + 19 => simp [events] at sent

/-- The execution conforms to the engine contract. -/
theorem conforming : Conforms Examples.setupTrust config states events opportunities :=
  ⟨config_valid, negotiated_valid, setup_evidence, rfl, provider_names, fun n => (edge n).1, progress,
    closes_after_trailers⟩

/-- The model itself produces this execution: it starts in `states 0` and,
on each input, moves to the next state. -/
theorem model_runs :
    (model capacity).start config negotiated = (config, states 0) ∧
    ∀ n, (model capacity).step (config, states n) (events n) = some (config, states (n + 1)) := by
  refine ⟨rfl, fun n => ?_⟩
  have h : Step config (states n) (events n) (candidate config (states n) (events n)) := by
    rw [(edge n).2]
    exact (edge n).1
  rw [model_step_candidate h (by rw [(edge n).2]; exact Output.Capacity.withFloor_bounded (bounded (n + 1)) config), (edge n).2]

/-- The model's driver makes the same decision at every offered turn: the
dispatched input is ready, its output fits, and it is the run's input. -/
theorem model_drives : ∀ n opportunity, opportunities n = some opportunity →
    (model capacity).drive config (config, states n) opportunity = some (events n) := by
  intro n opportunity offered
  have h : Step config (states n) (events n) (candidate config (states n) (events n)) := by
    rw [(edge n).2]
    exact (edge n).1
  have e : ∃ after, Step config (states n) (events n) after := ⟨_, h⟩
  have r : Output.reserve (capacity.withFloor config) (states n)
      (fullPlan (states n) (candidate config (states n) (events n))) = true :=
    (reserve_fullPlan (capacity.withFloor config) _ _).2
      (by rw [(edge n).2]; exact Output.Capacity.withFloor_bounded (bounded (n + 1)) config)
  simp [model, dispatched n opportunity offered, prepareModel, e, successor_candidate h, r]

/-! ## A server section blocked on the dynamic table

RFC 9204 section 2.2.1: a HEADERS section whose Required Insert Count is
above the decoder's insert count waits; the encoder instruction that inserts
the entry makes it ready, and the driver's resume hands it to frame
processing at an offered resume turn. The server allows a dynamic
table of 220 octets and one blocked stream. -/

/-- The server's own resource, `GET https://[::1]:443/p?q=%20`: the target
its sending policy supplies for a request it promises (RFC 9110 section 7.1). -/
def serverTarget : HttpSemantics.TargetControl :=
  ⟨HttpSemantics.ascii "GET", HttpSemantics.ascii "https", some (HttpSemantics.ascii "[::1]:443"),
    HttpSemantics.ascii "/p?q=%20", .direct⟩

def serverConfig : Config :=
  { Examples.config with
    role := .server
    http := { Examples.config.http with
      authoritative := fun fields => values fields ":authority" = [ascii "[::1]:443"]
      safe := fun fields => values fields ":method" = [ascii "GET"]
      cacheableRequest := fun fields => fields = normalize grammarGet
      idempotent := fun fields => values fields ":method" = [ascii "GET"]
      sending := fun _ => { Http3Spec.Message.Examples.context "GET" with target := serverTarget } }
    localSettings := [⟨0x21, 0⟩, ⟨1, 220⟩, ⟨7, 1⟩, ⟨6, 16384⟩]
    maxBidirectional := 100
    bidirectionalCredit := 1 }

def serverTrust : SetupTrust where
  network := fun _ _ _ _ _ => False
  simulation := fun config assumptions attempted accepted remembered =>
    config.role = .server ∧ assumptions = ⟨0, false⟩ ∧ attempted = false ∧ accepted = false ∧
      remembered = none
  replay := fun _ _ => False

theorem serverConfig_valid : ConfigValid serverConfig := by
  refine ⟨?_, rfl, by decide, by decide, ?_, ?_, by decide, by decide,
    by decide, by decide, by decide, by decide +kernel⟩
  · refine ⟨?_, by decide, ⟨⟨0x21, 0⟩, by simp [serverConfig], rfl⟩⟩
    intro setting member
    simp only [serverConfig, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl <;> (unfold VarInt; decide)
  · intro _
    exact ⟨by decide, by decide⟩
  · intro scheme h
    exact h

theorem server_negotiated_valid : NegotiatedValid serverConfig negotiated := by
  simp [NegotiatedValid, serverConfig, negotiated, Examples.config, Examples.negotiated,
    Http3Stream.counterBound]

theorem server_setup_evidence : SetupEvidence serverTrust serverConfig negotiated := by
  simp [SetupEvidence, serverTrust, serverConfig, negotiated, Examples.config, Examples.negotiated]

/-- The section: Required Insert Count 1 (encoded 2 for capacity 220),
Base 1, one indexed line with relative index 0 (absolute index 0). -/
def blockedSection : Section :=
  { required := 1, base := 1, encodedRequired := 2, sign := false, delta := 0,
    lines := [.indexed (.relative 0)] }

def requestStream : Stream := { kind := .request, isLocal := false }
def blockedStream : Stream := { requestStream with pending := [.frame (.headers blockedSection)] }
def encoderPrefix : Stream := { kind := .prefix, isLocal := false, sendingOpen := false }

def t0 : Connection := initial serverConfig negotiated
def t1 : Connection := putStream t0 0 requestStream

/-- The blocked section's actual HEADERS payload, including RIC and Base. -/
def blockedFrameWire : Http3Spec.RawFrame := ⟨1, [2, 0, 128]⟩

theorem blockedFrame_decoded :
    decodePeerFrame Qpack.floorLimits serverConfig t1 requestStream blockedFrameWire =
      .ok (.headers blockedSection) := by
  have parsed : Qpack.Interface.readSection Qpack.floorLimits [2, 0, 128] =
      .ok (⟨2, false, 0⟩, [.indexed (.relative 0)]) := by decide +kernel
  change decodePeerFields Qpack.floorLimits serverConfig t1 requestStream
    (.headers ⟨0, 0, 0, false, 0, []⟩) [2, 0, 128] = _
  simp only [decodePeerFields, requestStream, placementError, Bool.true_and,
    Bool.false_or, Bool.and_self, parsed, Frame.withSection]
  rfl

def t2 : Connection := putStream t1 0 blockedStream
def t3 : Connection := putStream t2 2 encoderPrefix
def t4 : Connection := peerPrefix serverConfig t3 2 2 false
def t5 : Connection := receiveEncoder serverConfig t4 2 (.setCapacity 220)
def t6 : Connection := receiveEncoder serverConfig t5 2 (.insertLiteral Examples.custom.«name» Examples.custom.value)

def blockedEvents : List Event :=
  [.peerOpen 0, .frame 0 (.headers blockedSection) false false false, .peerOpen 2,
    .prefix 2 2 false, .encoder 2 (.setCapacity 220),
    .encoder 2 (.insertLiteral Examples.custom.«name» Examples.custom.value),
    .resume 0 false false false]

theorem peerOpen_t0 : peerOpen serverConfig t0 0 = t1 := by
  have used : t0.streams 0 = none := by decide
  have goaway : t0.sentGoaway = none := by decide
  have var : VarInt 0 := by unfold VarInt; decide
  unfold peerOpen
  simp only [used, var, goaway, serverConfig]
  simp
  rfl

theorem peerOpen_t2 : peerOpen serverConfig t2 2 = t3 := by
  have used : t2.streams 2 = none := by decide
  have var : VarInt 2 := by unfold VarInt; decide
  unfold peerOpen
  simp only [used, var, serverConfig]
  simp
  rfl

/-- Only stream 0 can be blocked in `t2`: at most one blocked stream, within
the advertised limit of one (RFC 9204 section 2.1.2). -/
theorem t2_within_blocked : ¬ BlockedLimitExceeded 1 (Blocked t2) := by
  rintro ⟨ids, nodup, many, blocked⟩
  have zero : ∀ id ∈ ids, id = 0 := by
    intro id member
    obtain ⟨r, found, _⟩ := blocked id member
    by_contra other
    have : t2.streams id = none := by
      simp [t2, t1, putStream, other, t0, initial]
    rw [this] at found
    cases found
  rcases ids with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · simp at many
  · simp at many
  · have ha := zero a (by simp)
    have hb := zero b (by simp)
    subst ha hb
    simp at nodup

theorem receiveFrame_t1 :
    receiveFrame serverConfig t1 0 (.headers blockedSection) false false false = t2 := by
  have stream0 : t1.streams 0 = some requestStream := by decide
  have count : t1.qpack.decoding.insertCount = 0 := by decide
  have c1 : ¬ ¬ requestStream.receivingOpen = true := by decide
  have c2 : ¬ requestStream.kind = .ignored := by decide
  have c3 : ¬ ∃ error, placementError serverConfig t1 requestStream (.headers blockedSection) =
      some error := by
    simp [placementError, requestStream]
  have c4 : ¬ ∃ sec, (Frame.headers blockedSection).sec = some sec ∧
      ¬ PrefixValid (settingsValues serverConfig.localSettings).table t1.qpack.decoding.insertCount sec := by
    rintro ⟨sec, h, bad⟩
    cases h
    exact bad (by rw [count]; unfold PrefixValid; decide)
  have c5 : (Frame.headers blockedSection).unknownType = false ∧
      (requestStream.pending ≠ [] ∨ ¬ PushReady t1 requestStream ∨
      ∃ sec, (Frame.headers blockedSection).sec = some sec ∧
        t1.qpack.decoding.insertCount < sec.required) ∧
      (requestStream.kind = .request ∨ ∃ push, requestStream.kind = .push push) :=
    ⟨rfl, Or.inr (Or.inr ⟨_, rfl, by rw [count]; decide⟩), Or.inl rfl⟩
  have c6 : ¬ BlockedLimitExceeded (settingsValues serverConfig.localSettings).blocked
      (Blocked (putStream t1 0 { requestStream with pending :=
        requestStream.pending ++ [.frame (.headers blockedSection)] })) := t2_within_blocked
  have sizeReady : ¬ ∃ sec maximum, (Frame.headers blockedSection).sec = some sec ∧
      (settingsValues serverConfig.localSettings).fields = some maximum ∧ maximum < sec.minimumSize := by
    rintro ⟨sec, maximum, same, advertised, tooLarge⟩
    cases same
    have limit : maximum = 16384 := by simpa [serverConfig, settingsValues] using advertised.symm
    subst maximum
    have bounded : blockedSection.minimumSize ≤ 16384 := by decide +kernel
    omega
  unfold receiveFrame
  simp only [stream0]
  rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, ite_eq_right c4, ite_eq_right sizeReady,
    ite_eq_left c5]
  rw [ite_eq_right c6]
  rfl

theorem t6_table : t6.qpack.decoding.insertCount = 1 ∧ t6.streams 0 = some blockedStream ∧
    t6.closed = false := by
  decide +kernel

/-- Each step of the blocked run is a spec step, and the model takes it. -/
theorem blocked_edges :
    Step serverConfig t0 (.peerOpen 0) t1 ∧ candidate serverConfig t0 (.peerOpen 0) = t1 ∧
    Step serverConfig t1 (.frame 0 (.headers blockedSection) false false false) t2 ∧
      candidate serverConfig t1 (.frame 0 (.headers blockedSection) false false false) = t2 ∧
    Step serverConfig t2 (.peerOpen 2) t3 ∧ candidate serverConfig t2 (.peerOpen 2) = t3 ∧
    Step serverConfig t3 (.prefix 2 2 false) t4 ∧ candidate serverConfig t3 (.prefix 2 2 false) = t4 ∧
    Step serverConfig t4 (.encoder 2 (.setCapacity 220)) t5 ∧
      candidate serverConfig t4 (.encoder 2 (.setCapacity 220)) = t5 ∧
    Step serverConfig t5 (.encoder 2 (.insertLiteral Examples.custom.«name» Examples.custom.value)) t6 ∧
      candidate serverConfig t5
        (.encoder 2 (.insertLiteral Examples.custom.«name» Examples.custom.value)) = t6 := by
  have e0 := by
    have core := CoreStep.peerOpen (c := serverConfig) t0 0
      ⟨by unfold ProviderStreamId VarInt; decide, by decide⟩
      ⟨rfl, by intro push previous found; change (none : Option Push) = some previous at found; cases found⟩
      (by decide)
    rw [peerOpen_t0] at core
    exact edge_live (by decide) (ready_of (by decide) (by decide)) core (by decide) peerOpen_t0
  have e1 := by
    have core := CoreStep.frame (c := serverConfig) t1 0 blockedFrameWire Qpack.floorLimits requestStream
      false false false (by simp [t1, putStream])
      ⟨rfl, Or.inr (Or.inl rfl)⟩
      (by unfold VarInt blockedFrameWire; decide) (by unfold VarInt blockedFrameWire; decide)
      (by rw [blockedFrame_decoded]; rfl)
      (by
        simp only [decodedPeerFrame, blockedFrame_decoded, Except.toOption, Option.getD_some]
        intro row found
        simp [t1, putStream] at found
        cases found
        rfl)
    simp only [decodedPeerFrame, blockedFrame_decoded, Except.toOption, Option.getD_some] at core
    rw [receiveFrame_t1] at core
    exact edge_live (by decide) (ready_of (by decide) (by decide)) core (by decide) receiveFrame_t1
  have e2 := by
    have core := CoreStep.peerOpen (c := serverConfig) t2 2
      ⟨by unfold ProviderStreamId VarInt; decide, by decide⟩
      ⟨rfl, by intro push previous found; change (none : Option Push) = some previous at found; cases found⟩
      (by decide)
    rw [peerOpen_t2] at core
    exact edge_live (by decide) (ready_of (by decide) (by decide)) core (by decide) peerOpen_t2
  have e3 := edge_live (c := serverConfig) (s := t3) (by decide) (ready_of (by decide) (by decide))
    (.prefix t3 2 2 false (by unfold VarInt; decide) ⟨_, rfl, rfl, rfl⟩) (by decide) rfl
  have e4 := edge_live (c := serverConfig) (s := t4) (by decide) (ready_of (by decide) (by decide))
    (.encoder t4 2 (.setCapacity 220) ⟨_, rfl, rfl, rfl⟩) (by decide) rfl
  have e5 := edge_live (c := serverConfig) (s := t5) (by decide) (ready_of (by decide) (by decide))
    (.encoder t5 2 (.insertLiteral Examples.custom.«name» Examples.custom.value) ⟨_, rfl, rfl, rfl⟩) t6_table.2.2 rfl
  exact ⟨e0.1, e0.2, e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, e4.1, e4.2, e5.1, e5.2⟩

/-- RFC 9204 section 2.2.1: the section is blocked at `t2`, is ready at `t6`
(the resume turn's premise holds), and the resume hands exactly that frame to
frame processing, where it decodes against the inserted entry. -/
theorem blocked_resumes :
    t2.streams 0 = some blockedStream ∧ ¬ DependenciesPresent t2 blockedStream ∧
    t6.streams 0 = some blockedStream ∧ blockedStream.pending ≠ [] ∧
    DependenciesPresent t6 blockedStream ∧ PushReady t6 blockedStream ∧
    resume serverConfig t6 0 false false false =
      processFrame serverConfig (putStream t6 0 requestStream) 0 requestStream
        (.headers blockedSection) false false false ∧
    decodeSection serverConfig.staticTable (putStream t6 0 requestStream).qpack.decoding
      blockedSection = some ([Examples.custom], [0]) := by
  have present : DependenciesPresent t6 blockedStream := by
    intro p member f sec hp hf
    simp [blockedStream, requestStream] at member
    subst member
    cases hp
    cases hf
    rw [t6_table.1]
    decide
  have ready : PushReady t6 blockedStream := by
    intro id h
    cases h
  refine ⟨by decide, ?_, t6_table.2.1, by simp [blockedStream], present, ready, ?_, ?_⟩
  · intro h
    have := h (.frame (.headers blockedSection)) (by simp [blockedStream])
      (.headers blockedSection) blockedSection rfl rfl
    revert this
    decide
  · have both : ¬ (¬ DependenciesPresent t6 blockedStream ∨ ¬ PushReady t6 blockedStream) := by
      rintro (h | h)
      · exact h present
      · exact h ready
    unfold resume
    simp only [t6_table.2.1]
    rw [ite_eq_right both]
    rfl
  · decide +kernel

/-- After the section decodes, an acknowledgement is owed for it (RFC 9204
section 2.2.2.1). -/
def acked : Connection :=
  { putStream t6 0 requestStream with
    qpack := { (putStream t6 0 requestStream).qpack with
      feedback := (putStream t6 0 requestStream).qpack.feedback ++ [(.sectionAck 0, 1)] } }

/-- The decoded request has only `custom-key` and no pseudo-header fields,
so it is malformed (RFC 9114 sections 4.1.2 and 4.3.1) and the stream is
cancelled with H3_MESSAGE_ERROR. -/
def t7 : Connection := cancelStream serverConfig acked 0 .message

theorem not_request : ¬ RequestFields (normalize [Examples.custom]) serverConfig.http.mandatoryAuthority := by
  rintro ⟨_, pseudo⟩
  revert pseudo
  decide +kernel

/-- The resumed frame is decoded and judged: the engine owes its section
acknowledgement and cancels the malformed request. -/
theorem frame_judged : processFrame serverConfig (putStream t6 0 requestStream) 0 requestStream
    (.headers blockedSection) false false false = t7 := by
  have decoded := blocked_resumes.2.2.2.2.2.2.2
  have limited : decodeWithMaximum serverConfig.staticTable (putStream t6 0 requestStream).qpack.decoding
      blockedSection (settingsValues serverConfig.localSettings).fields =
      .complete [Examples.custom] [0] := by
    change decodeWithMaximum _ _ _ (some 16384) = _
    apply FieldDecode.limited_complete decoded
    decide +kernel
  have noLimit : ¬ ∃ maximum, (settingsValues serverConfig.localSettings).fields = some maximum ∧
      maximum < fieldSize [Examples.custom] := by
    simp [settingsValues, serverConfig]
    decide +kernel
  have notResponse : ¬ ReceivingResponse serverConfig requestStream := by
    simp [ReceivingResponse, serverConfig, requestStream]
  unfold processFrame decodeFrameSection
  simp only [show requestStream.kind = Kind.request from rfl]
  rw [limited]
  have ex : ¬ (false = true ∧ requiredCount [0] < blockedSection.required) := by simp
  have req : ¬ blockedSection.required = 0 := by decide
  dsimp only
  rw [ite_eq_right ex, ite_eq_right req]
  unfold messageHeaders
  simp only [Bool.false_eq_true, ite_false]
  have notRequest : ¬ ReceivingRequestFields (if false = true then repairFields (normalize [Examples.custom])
      else normalize [Examples.custom]) serverConfig.http.mandatoryAuthority := by
    intro accepted
    have pseudo := accepted.2.1
    revert pseudo
    decide +kernel
  rw [ite_eq_right noLimit, ite_eq_right (show ¬ requestStream.tunnel = true by decide),
    ite_eq_right notResponse, ite_eq_right notRequest]
  rfl

theorem resumed : candidate serverConfig t6 (.resume 0 false false false) = t7 := by
  have stays : t7.closed = false := by decide +kernel
  unfold candidate
  simp only [coreNext, blocked_resumes.2.2.2.2.2.2.1, frame_judged]
  exact closeNotifications_open stays

theorem t7_outputs : t7.lower = [.reset 0 .message, .stop 0 .message] ∧
    t7.upper.length = 1 ∧ t7.qpack.feedback = [(.sectionAck 0, 1), (.streamCancel 0, 0)] ∧
    t7.closed = false := by
  decide +kernel

theorem blocked_bounded : Output.Bounded capacity t0 ∧ Output.Bounded capacity t1 ∧
    Output.Bounded capacity t2 ∧ Output.Bounded capacity t3 ∧ Output.Bounded capacity t4 ∧
    Output.Bounded capacity t5 ∧ Output.Bounded capacity t6 ∧ Output.Bounded capacity t7 := by
  unfold Output.Bounded
  decide +kernel

/-- The driver's resume decision: once the entry has arrived, the offered
resume turn for stream 0 dispatches the resume. -/
theorem resume_dispatched :
    dispatch serverConfig t6 (.resume 0 false false false) = some (.resume 0 false false false) := by
  have ready : t6.closed = false ∧ InputReady serverConfig t6 (.resume 0 false false false) ∧
      ∃ r, t6.streams 0 = some r ∧ r.receivingOpen = true ∧ BatchPending r ∧
        DependenciesPresent t6 r ∧ PushReady t6 r :=
    ⟨t6_table.2.2, ready_of (by decide +kernel) (by decide +kernel), blockedStream, t6_table.2.1,
      rfl, by simp [BatchPending, blockedStream], blocked_resumes.2.2.2.2.1, blocked_resumes.2.2.2.2.2.1⟩
  simp only [dispatch]
  rw [ite_eq_left ready]

theorem resume_step : Step serverConfig t6 (.resume 0 false false false) t7 := by
  have step := step_closing t6_table.2.2 (ready_of (by decide +kernel) (by decide +kernel))
    (CoreStep.resume (c := serverConfig) t6 0 false false false)
  rwa [show closeNotifications serverConfig t6 (resume serverConfig t6 0 false false false) = t7 from
    resumed] at step

/-- The model's driver resumes the stream at that turn, and its step is the
cancellation of the malformed request with the acknowledgement owed. -/
theorem blocked_model_resumes :
    (model capacity).drive serverConfig (serverConfig, t6) (.resume 0 false false false) =
      some (.resume 0 false false false) ∧
    (model capacity).step (serverConfig, t6) (.resume 0 false false false) =
      some (serverConfig, t7) := by
  have h : Step serverConfig t6 (.resume 0 false false false)
      (candidate serverConfig t6 (.resume 0 false false false)) := by
    rw [resumed]
    exact resume_step
  have fits : Output.Bounded capacity (candidate serverConfig t6 (.resume 0 false false false)) := by
    rw [resumed]
    exact blocked_bounded.2.2.2.2.2.2.2
  have e : ∃ after, Step serverConfig t6 (.resume 0 false false false) after := ⟨_, h⟩
  have r : Output.reserve (capacity.withFloor serverConfig) t6
      (fullPlan t6 (candidate serverConfig t6 (.resume 0 false false false))) = true :=
    (reserve_fullPlan (capacity.withFloor serverConfig) _ _).2
      (Output.Capacity.withFloor_bounded fits serverConfig)
  refine ⟨?_, by rw [model_step_candidate h (Output.Capacity.withFloor_bounded fits serverConfig), resumed]⟩
  simp [model, resume_dispatched, prepareModel, e, successor_candidate h, r]

/-- The model runs the whole blocked sequence from its start. -/
theorem blocked_model_run :
    (model capacity).run ((model capacity).start serverConfig negotiated) blockedEvents =
      some (serverConfig, t7) := by
  obtain ⟨s0, c0, s1, c1, s2, c2, s3, c3, s4, c4, s5, c5⟩ := blocked_edges
  obtain ⟨_, b1, b2, b3, b4, b5, b6, _⟩ := blocked_bounded
  have step : ∀ {s next : Connection} {event : Event}, Step serverConfig s event next →
      candidate serverConfig s event = next → Output.Bounded capacity next →
      (model capacity).step (serverConfig, s) event = some (serverConfig, next) := by
    intro s next event h e fits
    rw [← e] at h fits ⊢
    exact model_step_candidate h (Output.Capacity.withFloor_bounded fits serverConfig)
  show (model capacity).run (serverConfig, t0) blockedEvents = _
  simp only [blockedEvents, Engine.run, step s0 c0 b1, step s1 c1 b2, step s2 c2 b3, step s3 c3 b4,
    step s4 c4 b5, step s5 c5 b6, blocked_model_resumes.2, Option.bind_some]

/-- The blocked sequence is a spec run from a valid start, with distinct
provider identities (streams 0 and 2). -/
theorem blocked_run :
    ConfigValid serverConfig ∧ NegotiatedValid serverConfig negotiated ∧
    SetupEvidence serverTrust serverConfig negotiated ∧ t0 = initial serverConfig negotiated ∧
    Run serverConfig t0 blockedEvents t7 := by
  obtain ⟨s0, _, s1, _, s2, _, s3, _, s4, _, s5, _⟩ := blocked_edges
  refine ⟨serverConfig_valid, server_negotiated_valid, server_setup_evidence, rfl, ?_⟩
  exact .cons _ _ _ _ _ s0 (.cons _ _ _ _ _ s1 (.cons _ _ _ _ _ s2 (.cons _ _ _ _ _ s3
    (.cons _ _ _ _ _ s4 (.cons _ _ _ _ _ s5 (.cons _ _ _ _ _ resume_step (.nil _)))))))

/-! ## The driver's decisions are exercised

`Progress` constrains the events at the turns the driver offers. These facts
show each kind of offered turn in the client execution producing the work:
control startup with SETTINGS first, lower and upper drains, push expiry;
the blocked run above shows a resume. -/

/-- RFC 9114 sections 6.2.1 and 7.2.4.2: at the start the control stream is
needed; the service turn requests it, and its open completion queues the
stream type and SETTINGS first, without any peer data. -/
theorem startup_serviced :
    opportunities 0 = some .service ∧ events 0 = .sendOpportunity ∧
    nextCritical (states 0) = some .control ∧
    (states 1).lower = [.requestOpen ⟨0, 0, .uni⟩] ∧
    (states 3).lower = [.prefix 2 0, .frame 2 (.settings config.localSettings)] := by
  and_intros <;> rfl

/-- RFC 9114 section 4.6: push 0 has a stream and no promise; after the
configured wait the expiry turn expires it, and the engine stops the push
stream with H3_REQUEST_CANCELLED and tells the upper layer. -/
theorem push_expired :
    opportunities 14 = some (.expire 0) ∧ events 14 = .expirePush 0 ∧
    (states 14).pushes 0 = some pushSeen ∧ pushSeen.fields = none ∧ pushSeen.stream ≠ none ∧
    (states 15).lower = [.stop 3 .requestCancelled] ∧
    (states 15).upper = [.cancelled 3 .requestCancelled false] ∧
    (states 15).pushes 0 = some pushCancelled := by
  and_intros <;> first | rfl | decide

/-- Lower and upper turns drain what is queued: the stream request, the
control stream's type and SETTINGS, the bidirectional request, MAX_PUSH_ID
and STOP_SENDING below; the allocation, the cancellation and the closure
above. -/
theorem queues_drained :
    opportunities 1 = some (.lower 1) ∧ (states 2).lower = [] ∧
    opportunities 3 = some (.lower 2) ∧ (states 3).lower.length = 2 ∧ (states 4).lower = [] ∧
    opportunities 5 = some (.lower 1) ∧ (states 6).lower = [] ∧
    opportunities 7 = some (.upper 1) ∧ (states 7).upper = [.allocated ⟨0, 3, .bidi⟩ 0] ∧
      (states 8).upper = [] ∧
    opportunities 9 = some (.lower 1) ∧ (states 9).lower = [.frame 2 (.maxPushId 0)] ∧
      (states 10).lower = [] ∧
    opportunities 15 = some (.lower 1) ∧ (states 16).lower = [] ∧
    opportunities 16 = some (.upper 1) ∧ (states 17).upper = [] ∧
    opportunities 18 = some (.upper 1) ∧ (states 18).upper = [.closed (.transport 0)] ∧
      (states 19).upper = [] := by
  and_intros <;> rfl

/-- Closure: the transport closes the connection, the engine reports the
transport cause, and the closed state only drains. -/
theorem closed_by_transport :
    (states 17).closed = false ∧ events 17 = .transportClosed (.transport 0) ∧
    (states 18).closed = true ∧ (states 18).upper = [.closed (.transport 0)] := by
  and_intros <;> rfl

/-! ## Every obligation at once -/

/-- The streaming engine: the model's transitions with the specification's
incremental frame, payload, QPACK element, section and DATA readers. -/
def streaming : StreamingEngine State (Nat × Http3Spec.Streaming.FrameReader)
    Http3Spec.Streaming.Payload.State Qpack.Streaming.State
    (Qpack.Limits × Qpack.Streaming.Section) DataIngress.Cursor where
  transitions := model capacity
  frames := Http3Spec.Streaming.FrameReader.reference
  payloads := Http3Spec.Streaming.Payload.reference
  elements := Qpack.Streaming.referenceReader
  sections := Qpack.Streaming.Section.reference
  data := referenceDataReader (model capacity)

/-- Every obligation of the HTTP/3 engine specification and of the HTTP/3
and QPACK protocol specifications, instantiated with their own
definitions, held by one model together. -/
structure AllObligations : Prop where
  /-- The engine's transition obligations, for every setup authority and
  every storage capacity raised to the configuration's floor. -/
  engine : ∀ trust storage, Interface.Obligations trust (model storage)
  /-- The byte-facing contract: transitions with the incremental readers. -/
  streaming : ∀ trust, StreamingObligations trust streaming
  /-- The model's own infinite execution conforms: valid configuration and
  setup, initial state, distinct provider identities, a spec step at every
  index, the driver's decision at every offered turn, and the FIN after every
  trailer section. -/
  conforms : Conforms Examples.setupTrust config (fun n => (model capacity).view (config, states n))
    events opportunities
  /-- That execution is the model's: it starts there, takes each step, and
  its driver makes each offered decision. -/
  runs : ((model capacity).start config negotiated = (config, states 0) ∧
    ∀ n, (model capacity).step (config, states n) (events n) = some (config, states (n + 1))) ∧
    ∀ n opportunity, opportunities n = some opportunity →
      (model capacity).drive config (config, states n) opportunity = some (events n)
  /-- The blocked-section run, from a valid server start, taken by the model,
  with the resume chosen by its driver. -/
  blocked : (model capacity).run ((model capacity).start serverConfig negotiated) blockedEvents =
      some (serverConfig, t7) ∧ Run serverConfig t0 blockedEvents t7 ∧
    (model capacity).drive serverConfig (serverConfig, t6) (.resume 0 false false false) =
      some (.resume 0 false false false)
  /-- Stream-service components: their reference implementations. -/
  streamService : Http3Stream.Obligations Http3Stream.reference
  opening : Http3Stream.Opening.Obligations Http3Stream.Opening.reference
  openingPair : Http3Stream.OpeningPair.Obligations Http3Stream.OpeningPair.reference
  receiving : Http3Stream.Receiving.Obligations Http3Stream.Receiving.reference
  sending : Http3Stream.Sending.Obligations Http3Stream.Sending.reference
  boundary : Http3Stream.Boundary.Obligations Http3Stream.Boundary.reference
  /-- HTTP/3 protocol codec, readers and writer. -/
  http3Codec : Http3Spec.Interface.CodecObligations Http3Spec.Writing.referenceCodec
  http3Writer : Http3Spec.Writing.StreamWriterObligations Http3Spec.Writing.referenceStreamWriter
  http3Varint : Http3Spec.Streaming.VarintObligations Http3Spec.Streaming.varintReference
  /-- QPACK protocol codec (witnessed here), readers and writer. -/
  qpackCodec : Qpack.Interface.CodecObligations Qpack.Satisfiable.codec
  qpackWriter : Qpack.Streaming.WriterObligations Qpack.Streaming.referenceWriter

theorem all_obligations : AllObligations where
  engine := model_meets
  streaming trust :=
    { transitions := model_meets trust capacity
      frames := Http3Spec.Streaming.FrameReader.reference_meets
      payloads := Http3Spec.Streaming.Payload.reference_meets
      elements := Qpack.Streaming.referenceReader_meets
      sections := Qpack.Streaming.Section.reference_meets
      data := referenceDataReader_meets (model capacity) }
  conforms := conforming
  runs := ⟨model_runs, model_drives⟩
  blocked := ⟨blocked_model_run, blocked_run.2.2.2.2, blocked_model_resumes.1⟩
  streamService := Http3Stream.reference_meets
  opening := Http3Stream.Opening.reference_meets
  openingPair := Http3Stream.OpeningPair.reference_meets
  receiving := Http3Stream.Receiving.reference_meets
  sending := Http3Stream.Sending.reference_meets
  boundary := Http3Stream.Boundary.reference_meets
  http3Codec := Http3Spec.Writing.referenceCodec_meets
  http3Writer := Http3Spec.Writing.referenceStreamWriter_meets
  http3Varint := Http3Spec.Streaming.varintReference_meets
  qpackCodec := Qpack.Satisfiable.codec_meets
  qpackWriter := Qpack.Streaming.referenceWriter_meets

#print axioms model_meets
#print axioms closes_after_trailers
#print axioms conforming
#print axioms model_runs
#print axioms model_drives
#print axioms blocked_model_run
#print axioms blocked_model_resumes
#print axioms blocked_run
#print axioms blocked_resumes
#print axioms startup_serviced
#print axioms push_expired
#print axioms queues_drained
#print axioms closed_by_transport
#print axioms all_obligations

end Satisfiable
end Http3Engine
