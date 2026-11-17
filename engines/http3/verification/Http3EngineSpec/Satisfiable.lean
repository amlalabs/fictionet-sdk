import Http3EngineSpec
import Http3EngineSpec.SatisfiableCodec
import Http3Writing
import Http3Payload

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
successor, and it refuses an input that has none.

* `model_meets`: every field of `Interface.Obligations`, for every setup
  authority and adapter configuration.
* `conforming`, `model_runs`: an infinite execution of the model on the
  specification's example client conforms (`Conforms`: valid setup, initial
  state, a spec step at every index, all five `Progress` clauses).
* `startup_serviced`, `push_expired`, `queues_drained`,
  `closed_by_transport`: in that execution, `Progress` clauses 1, 3, 4 and 5
  are discharged by the serviced work itself (control startup with SETTINGS
  first, push expiry, positive drains), and the transport closes it.
* `blocked_run`, `blocked_model_run`, `blocked_resumes`: a server's section
  blocked on the dynamic table becomes ready when the entry arrives and the
  model resumes it (`Progress` clause 2, RFC 9204 section 2.2.1).
* `all_obligations`: these together with the stream-service components,
  the HTTP/3 codec, readers and writer, and the QPACK codec
  (`Qpack.Satisfiable.codec_meets`, in `SatisfiableCodec`), readers and
  writer, in one structure.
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
  | .opened request id =>
    if s.opening = some request then
      match criticalOfTicket request.ticket with
      | some kind => flushFeedback (startup c s kind id)
      | none => s
    else allocationComplete s request id
  | .openFailed request reason =>
    if s.opening = some request then startupFailed s reason else allocationFailed s request reason
  | .peerOpen id => peerOpen c s id
  | .prefix id kind stop => peerPrefix c s id kind stop
  | .pushId id push => peerPushId c s id push
  | .frame id f duplicates excess repair => receiveFrame c s id f duplicates excess repair
  | .encoder id i => receiveEncoder c s id i
  | .decoder id i => receiveDecoder s id i
  | .malformed id fault => faultResult c s id fault false
  | .finish id => receiveFinish c s id
  | .reset id error => receiveReset c s id error
  | .stop id error => receiveStop c s id error
  | .unknownData _ _ => s
  | .resume id duplicates excess repair => resume c s id duplicates excess repair
  | .request id _ fields sec _ => sendRequest c s id fields sec
  | .headers id fields sec overrideLimit => (sendHeaders c s id fields sec overrideLimit).getD s
  | .data id bytes => (sendData c s id bytes).getD s
  | .finishSending id expected => (finishSending s id expected).getD s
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

/-- The model's state: its configuration, fixed at start, and the
specification's connection state. -/
abbrev State := Config × Connection

/-- The model engine for adapter configuration `a`. -/
def model (a : Adapter) : Engine State where
  start config n := (config, initial config n)
  step st event := by
    classical
    exact if Step st.1 st.2 event (candidate st.1 st.2 event) then
      some (st.1, candidate st.1 st.2 event)
    else if h : ∃ after, Step st.1 st.2 event after then some (st.1, Classical.choose h)
    else none
  read st id bytes := readNext a st.1 st.2 id bytes
  finish st id left := finishInput st.2 id left
  write st out := Classical.choose (writeAllowed_total st.2.peerSettings.table out)
  view st := st.2

theorem model_step_some {a : Adapter} {st next : State} {event : Event}
    (h : (model a).step st event = some next) :
    next.1 = st.1 ∧ Step st.1 st.2 event next.2 := by
  classical
  simp only [model] at h
  split at h
  · rename_i e
    cases h
    exact ⟨rfl, e⟩
  · split at h
    · rename_i e
      cases h
      exact ⟨rfl, Classical.choose_spec e⟩
    · cases h

/-- On an input whose core result is a spec step, the model takes it. -/
theorem model_step_candidate {a : Adapter} {c : Config} {s : Connection} {event : Event}
    (h : Step c s event (candidate c s event)) :
    (model a).step (c, s) event = some (c, candidate c s event) := by
  classical
  simp [model, h]

/-- Every reachable state carries the configuration it started with. -/
theorem reachable_config {a : Adapter} {trust : SetupTrust} {config : Config} {st : State}
    (h : (model a).Reachable trust config st) : st.1 = config := by
  induction h with
  | start => rfl
  | step _ _ hs ih => rw [(model_step_some hs).1, ih]

/-- The model meets every field of the engine's obligation structure, for
every setup authority and every adapter configuration. -/
theorem model_meets (trust : SetupTrust) (a : Adapter) : Obligations trust a (model a) where
  start _ _ _ _ _ := rfl
  stepSound config st event next _ reach h := by
    have hs := model_step_some h
    have hc := reachable_config reach
    simpa [model, hc] using hs.2
  stepComplete config st event after _ reach h := by
    classical
    have hc := reachable_config reach
    have e : ∃ after, Step st.1 st.2 event after := ⟨after, by simpa [model, hc] using h⟩
    by_cases hcand : Step st.1 st.2 event (candidate st.1 st.2 event)
    · exact ⟨(st.1, candidate st.1 st.2 event), by simp [model, hcand]⟩
    · refine ⟨(st.1, Classical.choose e), ?_⟩
      simp only [model, hcand, ite_false]
      rw [dite_eq_left_of_eq_true (eq_true e)]
  read config st id bytes _ reach := by
    simp [model, reachable_config reach]
  finish _ _ _ _ _ _ := rfl
  write _ st out _ _ := Classical.choose_spec (writeAllowed_total st.2.peerSettings.table out)

/-! ## Steps -/

theorem closeNotifications_open {c : Config} {before after : Connection}
    (stays : after.closed = false) : closeNotifications c before after = after := by
  simp [closeNotifications, stays]

theorem closeNotifications_closed {c : Config} {before after : Connection}
    (closed : before.closed = true) : closeNotifications c before after = after := by
  simp [closeNotifications, closed]

theorem emit_nil (s : Connection) : emit s [] [] = s := by
  cases s
  simp [emit]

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
    by decide, by decide, by decide⟩
  · refine ⟨?_, by decide, ⟨⟨0x21, 0⟩, by simp [config, Examples.config], rfl⟩⟩
    intro setting member
    have same : setting = ⟨0x21, 0⟩ := by simpa [config, Examples.config] using member
    subst setting
    unfold VarInt
    decide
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
def s11 : Connection := putStream { s10 with used := fun x => x = 3 || s10.used x } 3
  { kind := .prefix, isLocal := false, sendingOpen := false }
def s12 : Connection := peerPrefix config s11 3 1 false
def s13 : Connection :=
  { putStream (putPush s12 0 pushSeen) 3 pushStream with pushCount := 1 }
def s14 : Connection := { s13 with now := 1 }
def s15 : Connection :=
  emit (putPush (putStream (putPush s14 0 pushCancelled) 3 pushStreamCancelled) 0 pushCancelled)
    [.stop 3 .requestCancelled] [.cancelled 3 .requestCancelled false]
def s16 : Connection := drained s15 1 1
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
  | 15 => .drain 1 1
  | 16 => .transportClosed (.transport 0)
  | 17 => .drain 0 1
  | _ => .drain 0 0

def states : Nat → Connection
  | 0 => s0 | 1 => s1 | 2 => s2 | 3 => s3 | 4 => s4 | 5 => s5 | 6 => s6
  | 7 => s7 | 8 => s8 | 9 => s9 | 10 => s10 | 11 => s11 | 12 => s12 | 13 => s13
  | 14 => s14 | 15 => s15 | 16 => s16 | 17 => s17 | _ => s18

/-! ### The classical transitions, computed -/

theorem peerOpen_s10 : peerOpen config s10 3 = s11 := by
  have used : s10.used 3 = false := by decide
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
  simp only [stream3, maximum, push0, var, config, Examples.config]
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
  · simp [config, Examples.config]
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
  rw [peerOpen_s10] at core
  exact edge_live (by decide) (ready_of (by decide) (by decide)) core (by decide) peerOpen_s10

theorem edge11 : Edge s11 (.prefix 3 1 false) s12 :=
  edge_live (by decide) (ready_of (by decide) (by decide)) (.prefix s11 3 1 false) (by decide) rfl

theorem edge12 : Edge s12 (.pushId 3 0) s13 := by
  have core := CoreStep.pushId (c := config) s12 3 0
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

theorem edge15 : Edge s15 (.drain 1 1) s16 := edge_drain (by decide) (by decide) (not_startup (by decide)) rfl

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
  | 12 => edge12 | 13 => edge13 | 14 => edge14 | 15 => edge15 | 16 => edge16 | 17 => edge17
  | _ + 18 => edge18

theorem states_tail (n : Nat) : states (n + 18) = s18 := rfl

theorem closed_from : ∀ n, 17 ≤ n → (states n).closed = true
  | 17, _ => by decide
  | n + 18, _ => by rw [states_tail]; decide

theorem lower_empty_from : ∀ n, 16 ≤ n → (states n).lower = []
  | 16, _ => by decide
  | 17, _ => by decide
  | n + 18, _ => by rw [states_tail]; decide

theorem upper_empty_from : ∀ n, 18 ≤ n → (states n).upper = []
  | n + 18, _ => by rw [states_tail]; decide

theorem progress : Progress config states events := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n _ _ _
    exact ⟨max n 17, le_max_left _ _, Or.inl (closed_from _ (le_max_right _ _))⟩
  · intro n _ _ _ _ _ _
    exact ⟨max n 17, le_max_left _ _, Or.inl (closed_from _ (le_max_right _ _))⟩
  · intro n _ _ _ _ _
    exact ⟨max n 17, le_max_left _ _, Or.inl (closed_from _ (le_max_right _ _))⟩
  · intro n h
    by_cases small : n ≤ 15
    · exact ⟨15, 1, 1, small, rfl, by decide⟩
    · exact absurd (lower_empty_from n (by omega)) h
  · intro n h
    by_cases small : n ≤ 17
    · exact ⟨17, 0, 1, small, rfl, by decide⟩
    · exact absurd (upper_empty_from n (by omega)) h

/-- The execution conforms to the engine contract. -/
theorem conforming : Conforms Examples.setupTrust config states events :=
  ⟨config_valid, negotiated_valid, setup_evidence, rfl, fun n => (edge n).1, progress⟩

/-- The model itself produces this execution: it starts in `states 0` and,
on each input, moves to the next state. -/
theorem model_runs (a : Adapter) :
    (model a).start config negotiated = (config, states 0) ∧
    ∀ n, (model a).step (config, states n) (events n) = some (config, states (n + 1)) := by
  refine ⟨rfl, fun n => ?_⟩
  have h : Step config (states n) (events n) (candidate config (states n) (events n)) := by
    rw [(edge n).2]
    exact (edge n).1
  rw [model_step_candidate h, (edge n).2]

/-! ## A server section blocked on the dynamic table

RFC 9204 section 2.2.1: a HEADERS section whose Required Insert Count is
above the decoder's insert count waits; the encoder instruction that inserts
the entry makes it ready, and the driver's resume hands it to frame
processing. This covers `Progress` clause 2. The server allows a dynamic
table of 220 octets and one blocked stream. -/

def serverConfig : Config :=
  { Examples.config with
    role := .server
    localSettings := [⟨0x21, 0⟩, ⟨1, 220⟩, ⟨7, 1⟩]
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
    by decide, by decide, by decide⟩
  · refine ⟨?_, by decide, ⟨⟨0x21, 0⟩, by simp [serverConfig], rfl⟩⟩
    intro setting member
    simp only [serverConfig, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;> (unfold VarInt; decide)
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
def t1 : Connection := putStream { t0 with used := fun x => x = 0 || t0.used x } 0 requestStream
def t2 : Connection := putStream t1 0 blockedStream
def t3 : Connection := putStream { t2 with used := fun x => x = 2 || t2.used x } 2 encoderPrefix
def t4 : Connection := peerPrefix serverConfig t3 2 2 false
def t5 : Connection := receiveEncoder serverConfig t4 2 (.setCapacity 220)
def t6 : Connection := receiveEncoder serverConfig t5 2 (.insertLiteral Examples.custom.«name» Examples.custom.value)

def blockedEvents : List Event :=
  [.peerOpen 0, .frame 0 (.headers blockedSection) false false false, .peerOpen 2,
    .prefix 2 2 false, .encoder 2 (.setCapacity 220),
    .encoder 2 (.insertLiteral Examples.custom.«name» Examples.custom.value),
    .resume 0 false false false]

theorem peerOpen_t0 : peerOpen serverConfig t0 0 = t1 := by
  have used : t0.used 0 = false := by decide
  have goaway : t0.sentGoaway = none := by decide
  have var : VarInt 0 := by unfold VarInt; decide
  unfold peerOpen
  simp only [used, var, goaway, serverConfig]
  simp
  rfl

theorem peerOpen_t2 : peerOpen serverConfig t2 2 = t3 := by
  have used : t2.used 2 = false := by decide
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
  have c5 : (requestStream.pending ≠ [] ∨ ¬ PushReady t1 requestStream ∨
      ∃ sec, (Frame.headers blockedSection).sec = some sec ∧
        t1.qpack.decoding.insertCount < sec.required) ∧
      (requestStream.kind = .request ∨ ∃ push, requestStream.kind = .push push) :=
    ⟨Or.inr (Or.inr ⟨_, rfl, by rw [count]; decide⟩), Or.inl rfl⟩
  have c6 : ¬ BlockedLimitExceeded (settingsValues serverConfig.localSettings).blocked
      (Blocked (putStream t1 0 { requestStream with pending :=
        requestStream.pending ++ [.frame (.headers blockedSection)] })) := t2_within_blocked
  unfold receiveFrame
  simp only [stream0]
  rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, ite_eq_right c4, ite_eq_left c5]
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
    rw [peerOpen_t0] at core
    exact edge_live (by decide) (ready_of (by decide) (by decide)) core (by decide) peerOpen_t0
  have e1 := by
    have core := CoreStep.frame (c := serverConfig) t1 0 (.headers blockedSection) false false false
    rw [receiveFrame_t1] at core
    exact edge_live (by decide) (ready_of (by decide) (by decide)) core (by decide) receiveFrame_t1
  have e2 := by
    have core := CoreStep.peerOpen (c := serverConfig) t2 2
    rw [peerOpen_t2] at core
    exact edge_live (by decide) (ready_of (by decide) (by decide)) core (by decide) peerOpen_t2
  have e3 := edge_live (c := serverConfig) (s := t3) (by decide) (ready_of (by decide) (by decide))
    (.prefix t3 2 2 false) (by decide) rfl
  have e4 := edge_live (c := serverConfig) (s := t4) (by decide) (ready_of (by decide) (by decide))
    (.encoder t4 2 (.setCapacity 220)) (by decide) rfl
  have e5 := edge_live (c := serverConfig) (s := t5) (by decide) (ready_of (by decide) (by decide))
    (.encoder t5 2 (.insertLiteral Examples.custom.«name» Examples.custom.value)) t6_table.2.2 rfl
  exact ⟨e0.1, e0.2, e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, e4.1, e4.2, e5.1, e5.2⟩

/-- RFC 9204 section 2.2.1: the section is blocked at `t2`, is ready at `t6`
(the clause 2 premise holds), and the resume hands exactly that frame to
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

/-- The model takes the resume: its step on `t6` is the core result. -/
theorem blocked_model_resumes (a : Adapter) :
    (model a).step (serverConfig, t6) (.resume 0 false false false) =
      some (serverConfig, candidate serverConfig t6 (.resume 0 false false false)) :=
  model_step_candidate (step_closing t6_table.2.2 (ready_of (by decide +kernel) (by decide +kernel))
    (.resume t6 0 false false false))

/-- The model runs the whole blocked sequence from its start. -/
theorem blocked_model_run (a : Adapter) :
    (model a).run ((model a).start serverConfig negotiated) blockedEvents =
      some (serverConfig, candidate serverConfig t6 (.resume 0 false false false)) := by
  obtain ⟨s0, c0, s1, c1, s2, c2, s3, c3, s4, c4, s5, c5⟩ := blocked_edges
  have step : ∀ {s next : Connection} {event : Event}, Step serverConfig s event next →
      candidate serverConfig s event = next →
      (model a).step (serverConfig, s) event = some (serverConfig, next) := by
    intro s next event h e
    rw [← e] at h ⊢
    exact model_step_candidate h
  show (model a).run (serverConfig, t0) blockedEvents = _
  simp only [blockedEvents, Engine.run, step s0 c0, step s1 c1, step s2 c2, step s3 c3, step s4 c4,
    step s5 c5, blocked_model_resumes, Option.bind_some]

/-- The blocked sequence is a spec run from a valid start. -/
theorem blocked_run :
    ConfigValid serverConfig ∧ NegotiatedValid serverConfig negotiated ∧
    SetupEvidence serverTrust serverConfig negotiated ∧ t0 = initial serverConfig negotiated ∧
    Run serverConfig t0 blockedEvents (candidate serverConfig t6 (.resume 0 false false false)) := by
  obtain ⟨s0, _, s1, _, s2, _, s3, _, s4, _, s5, _⟩ := blocked_edges
  refine ⟨serverConfig_valid, server_negotiated_valid, server_setup_evidence, rfl, ?_⟩
  exact .cons _ _ _ _ _ s0 (.cons _ _ _ _ _ s1 (.cons _ _ _ _ _ s2 (.cons _ _ _ _ _ s3
    (.cons _ _ _ _ _ s4 (.cons _ _ _ _ _ s5 (.cons _ _ _ _ _
      (step_closing t6_table.2.2 (ready_of (by decide +kernel) (by decide +kernel))
        (.resume t6 0 false false false)) (.nil _)))))))

/-! ## The progress and delivery obligations are exercised

`Progress` holds for the client execution partly because the connection
closes at its end. These facts show each obligation's premise holding and
the obligation discharged by the thing itself, not by closure. -/

/-- Clause 1 (RFC 9114 sections 6.2.1 and 7.2.4.2): at the start the
control stream is needed and no allocation is pending; the send opportunity
requests it, and its open completion queues the stream type and SETTINGS
first, without any peer data. -/
theorem startup_serviced :
    (states 0).closed = false ∧ (states 0).opening = none ∧
    nextCritical (states 0) = some .control ∧ events 0 = .sendOpportunity ∧
    (states 1).lower = [.requestOpen ⟨0, 0, .uni⟩] ∧
    (states 3).lower = [.prefix 2 0, .frame 2 (.settings config.localSettings)] := by
  and_intros <;> rfl

/-- Clause 3 (RFC 9114 section 4.6): push 0 has a stream and no promise;
after the configured wait the driver expires it, and the engine stops the
push stream with H3_REQUEST_CANCELLED and tells the upper layer. -/
theorem push_expired :
    (states 14).pushes 0 = some pushSeen ∧ pushSeen.fields = none ∧ pushSeen.stream ≠ none ∧
    events 14 = .expirePush 0 ∧
    (states 15).lower = [.stop 3 .requestCancelled] ∧
    (states 15).upper = [.cancelled 3 .requestCancelled false] ∧
    (states 15).pushes 0 = some pushCancelled := by
  and_intros <;> first | rfl | decide

/-- Clauses 4 and 5: queued lower commands (the stream request, the control
stream's type and SETTINGS, the bidirectional request, MAX_PUSH_ID, the
STOP_SENDING) and upper events (the allocation, the cancellation, the
closure) are drained by positive drains. -/
theorem queues_drained :
    (states 1).lower ≠ [] ∧ events 1 = .drain 1 0 ∧ (states 2).lower = [] ∧
    (states 3).lower.length = 2 ∧ events 3 = .drain 2 0 ∧ (states 4).lower = [] ∧
    (states 5).lower.length = 1 ∧ events 5 = .drain 1 0 ∧ (states 6).lower = [] ∧
    (states 7).upper = [.allocated ⟨0, 3, .bidi⟩ 0] ∧ events 7 = .drain 0 1 ∧
      (states 8).upper = [] ∧
    (states 9).lower = [.frame 2 (.maxPushId 0)] ∧ events 9 = .drain 1 0 ∧
      (states 10).lower = [] ∧
    events 15 = .drain 1 1 ∧ (states 16).lower = [] ∧ (states 16).upper = [] ∧
    (states 17).upper = [.closed (.transport 0)] ∧ events 17 = .drain 0 1 ∧
      (states 18).upper = [] := by
  and_intros <;> first | rfl | decide

/-- Closure: the transport closes the connection, the engine reports the
transport cause, and the closed state only drains. -/
theorem closed_by_transport :
    (states 16).closed = false ∧ events 16 = .transportClosed (.transport 0) ∧
    (states 17).closed = true ∧ (states 17).upper = [.closed (.transport 0)] := by
  and_intros <;> rfl

/-! ## Every obligation at once -/

/-- Every obligation of the HTTP/3 engine specification and of the HTTP/3
and QPACK protocol specifications, instantiated with their own
definitions, held by one model together. -/
structure AllObligations : Prop where
  /-- The engine's obligation structure, for every setup authority and adapter. -/
  engine : ∀ trust a, Interface.Obligations trust a (model a)
  /-- The model's own infinite execution conforms: valid configuration and
  setup, initial state, a spec step at every index, all five `Progress` clauses. -/
  conforms : ∀ a, Conforms Examples.setupTrust config (fun n => (model a).view (config, states n)) events
  /-- That execution is the model's: it starts there and takes each step. -/
  runs : ∀ a, (model a).start config negotiated = (config, states 0) ∧
    ∀ n, (model a).step (config, states n) (events n) = some (config, states (n + 1))
  /-- The blocked-section run, from a valid server start, taken by the model. -/
  blocked : (∀ a, (model a).run ((model a).start serverConfig negotiated) blockedEvents =
      some (serverConfig, candidate serverConfig t6 (.resume 0 false false false))) ∧
    Run serverConfig t0 blockedEvents (candidate serverConfig t6 (.resume 0 false false false))
  /-- Stream-service components: their reference implementations. -/
  streamService : Http3Stream.Obligations Http3Stream.reference
  opening : Http3Stream.Opening.Obligations Http3Stream.Opening.reference
  openingPair : Http3Stream.OpeningPair.Obligations Http3Stream.OpeningPair.reference
  receiving : Http3Stream.Receiving.Obligations Http3Stream.Receiving.reference
  sending : Http3Stream.Sending.Obligations Http3Stream.Sending.reference
  boundary : Http3Stream.Boundary.Obligations Http3Stream.Boundary.reference
  /-- HTTP/3 protocol codec, incremental readers and writer. -/
  http3Codec : Http3Spec.Interface.CodecObligations Http3Spec.Writing.referenceCodec
  http3Writer : Http3Spec.Writing.StreamWriterObligations Http3Spec.Writing.referenceStreamWriter
  http3Frames : Http3Spec.Streaming.FrameReader.Obligations Http3Spec.Streaming.FrameReader.reference
  http3Payload : Http3Spec.Streaming.Payload.Obligations Http3Spec.Streaming.Payload.reference
  http3Varint : Http3Spec.Streaming.VarintObligations Http3Spec.Streaming.varintReference
  /-- QPACK protocol codec (witnessed here), incremental readers and writer. -/
  qpackCodec : Qpack.Interface.CodecObligations Qpack.Satisfiable.codec
  qpackReader : Qpack.Streaming.ReaderObligations Qpack.Streaming.referenceReader
  qpackSection : Qpack.Streaming.Section.Obligations Qpack.Streaming.Section.reference
  qpackWriter : Qpack.Streaming.WriterObligations Qpack.Streaming.referenceWriter

theorem all_obligations : AllObligations where
  engine := model_meets
  conforms _ := conforming
  runs := model_runs
  blocked := ⟨blocked_model_run, blocked_run.2.2.2.2⟩
  streamService := Http3Stream.reference_meets
  opening := Http3Stream.Opening.reference_meets
  openingPair := Http3Stream.OpeningPair.reference_meets
  receiving := Http3Stream.Receiving.reference_meets
  sending := Http3Stream.Sending.reference_meets
  boundary := Http3Stream.Boundary.reference_meets
  http3Codec := Http3Spec.Writing.referenceCodec_meets
  http3Writer := Http3Spec.Writing.referenceStreamWriter_meets
  http3Frames := Http3Spec.Streaming.FrameReader.reference_meets
  http3Payload := Http3Spec.Streaming.Payload.reference_meets
  http3Varint := Http3Spec.Streaming.varintReference_meets
  qpackCodec := Qpack.Satisfiable.codec_meets
  qpackReader := Qpack.Streaming.referenceReader_meets
  qpackSection := Qpack.Streaming.Section.reference_meets
  qpackWriter := Qpack.Streaming.referenceWriter_meets

#print axioms model_meets
#print axioms conforming
#print axioms model_runs
#print axioms blocked_model_run
#print axioms blocked_run
#print axioms blocked_resumes
#print axioms startup_serviced
#print axioms push_expired
#print axioms queues_drained
#print axioms closed_by_transport
#print axioms all_obligations

end Satisfiable
end Http3Engine
