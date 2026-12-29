import Http1Engine.Effect.Http1.RetryRequestSend
import Http1Engine.Effect.Http1.RetryCountedFields
import Http1Engine.Effect.Rules.RequestAllowed
import Http1Engine.Effect.Rules.EmptyBody

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineRuns Http1EngineRules
open Http1EngineLengthBody (bind_eq_ok)

set_option autoImplicit false

namespace Http1EnginePorts

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE

variable {s : Http1 B H K C HEAD LINES PENDING USER WIRE}

structure RetryRequestReady (s : Engine) (h : H) (kind : fictionet_proto_http1.http1.head.BodyKind)
    (wait : Bool) : Prop where
  client : s.server = false
  ready : s.write = .Ready
  read : clientRequestReadOk s.read = true
  allowed : connection.Rules.request_allowed s.rules = ok true
  good : clientRequestBadKind kind = false
  send : ∃ facts, fields.facts_of hH h = ok facts ∧
    clientRequestCanSend s facts (emptyBodyVal kind) wait = true

/-- The remaining handlers after the preflight and the early refusals.
A request has passed the checks before encoding. A response has an
exchange to answer and the field facts needed to select its branch. -/
def ActiveRetryHead (s : Engine) : Command B H → Prop
  | .Request h _ _ _ _ _ kind wait =>
    RetryRequestReady hH s h kind wait
  | .Response h _ _ _ _ _ _ _ =>
    s.server = true ∧ s.write = .Ready ∧
      (∃ exchange, connection.Rules.oldest s.rules = ok (some exchange)) ∧
      (∃ facts, fields.facts_of hH h = ok facts)
  | _ => False

private theorem request_cases {now h ctx method target version room kind wait returned needed next}
    (refused : Http1.take_above aR aM cB hH kK cC s now
      (.Request h ctx method target version room kind wait) = ok (.Err (.Room returned needed), next))
    (timed : Engine) (buffer : B) :
    let cmd : Command B H := .Request h ctx method target version buffer kind wait
    ActiveRetryHead hH timed cmd ∨ CommandStepRun aR aM cB hH kK cC timed timed cmd false := by
  let line := rules.RequestLine.mk (method := method) (target := target) (version := version)
  have reject (run : ClientRequestRun aR aM cB hH kK cC timed h line buffer kind wait ctx
      (false, timed)) :
      CommandStepRun aR aM cB hH kK cC timed timed
        (.Request h ctx method target version buffer kind wait) false :=
    .request h ctx method target version buffer kind wait line
      { method_eq := rfl, target_eq := rfl, version_eq := rfl } rfl
      ((client_request_iff aR aM cB hH kK cC _ _ _ _ _ _ _ _).mpr run)
  by_cases client : timed.server = false
  case neg => exact .inr (reject (.notReady (.inl (by simpa using client)) rfl))
  by_cases ready : timed.write = .Ready
  case neg => exact .inr (reject (.notReady (.inr ready) rfl))
  cases read : clientRequestReadOk timed.read with
  | false => exact .inr (reject (.badRead client ready read rfl))
  | true =>
    have allowed := request_allowed_eq timed.rules
    generalize requestAllowedVal timed.rules = can at allowed
    cases can with
    | false => exact .inr (reject (.notAllowed client ready read allowed rfl))
    | true =>
      cases bad : clientRequestBadKind kind with
      | true => exact .inr (reject (.badKind client ready read allowed bad rfl))
      | false =>
        obtain ⟨_, counted, bound⟩ := request_section_of_room aR aM cB hH kK cC refused
        obtain ⟨facts, found⟩ := CountedFields.facts_of counted bound
        cases guard : clientRequestCanSend timed facts (emptyBodyVal kind) wait with
        | false => exact .inr (reject (.guardRefused client ready read allowed bad facts _
            found (empty_body_eq kind) guard rfl))
        | true =>
          left
          exact {
            client := client
            ready := ready
            read := read
            allowed := allowed
            good := bad
            send := ⟨facts, found, guard⟩ }

private theorem response_cases {now h ctx version status reason room kind drain returned needed next}
    (refused : Http1.take_above aR aM cB hH kK cC s now
      (.Response h ctx version status reason room kind drain) = ok (.Err (.Room returned needed), next))
    {timed : Engine} (time : rules.Http1.time aR aM cB hH kK cC s now = ok timed) (buffer : B) :
    let cmd : Command B H := .Response h ctx version status reason buffer kind drain
    ActiveRetryHead hH timed cmd ∨ CommandStepRun aR aM cB hH kK cC timed timed cmd false := by
  let message := rules.ResponseMessage.mk (version := version) (status := status) (reason := reason)
    (kind := kind) (context := ctx)
  have reject (run : RespondRun aR aM cB hH kK cC timed h message buffer drain (false, timed)) :
      CommandStepRun aR aM cB hH kK cC timed timed
        (.Response h ctx version status reason buffer kind drain) false :=
    .response h ctx version status reason buffer kind drain message
      { version_eq := rfl, status_eq := rfl, reason_eq := rfl, kind_eq := rfl, context_eq := rfl }
      rfl ((respond_iff aR aM cB hH kK cC _ _ _ _ _ _).mpr run)
  by_cases server : timed.server = true
  case neg => exact .inr (reject (.notReady (.inl (by simpa using server)) rfl))
  by_cases ready : timed.write = .Ready
  case neg => exact .inr (reject (.notReady (.inr ready) rfl))
  have same : timed.rules = s.rules := by
    rw [http1_time_eq, ok.injEq] at time
    subst timed
    split <;> rfl
  obtain ⟨reads, oldest⟩ := response_reads_of_room aR aM cB hH kK cC refused
  obtain ⟨info, first⟩ := oldest
  rw [← same] at first
  cases info with
  | none => exact .inr (reject (.noOldest server ready first rfl))
  | some exchange =>
    left
    simp only [ActiveRetryHead, server, ready, true_and]
    exact ⟨⟨exchange, first⟩, reads⟩


/-- The two obligations left after applying the queue and field proofs. -/
def RetryHeadResult (s : Engine) : Command B H → Prop
  | .Request h ctx method target version room kind wait =>
    RequestEncodingReturns aR aM cB hH kK cC s h
      (rules.RequestLine.mk (method := method) (target := target) (version := version))
      room kind wait ctx
  | .Response h ctx version status reason room kind drain =>
    ∃ done next, rules.Http1.respond aR aM cB hH kK cC s h
      (rules.ResponseMessage.mk (version := version) (status := status) (reason := reason)
        (kind := kind) (context := ctx)) room drain = ok (done, next)
  | _ => False

private theorem active_dispatch_iff {cmd : Command B H} (held : RetryQueues s)
    (active : ActiveRetryHead hH s cmd) :
    (∃ next done, CommandStepRun aR aM cB hH kK cC s next cmd done) ↔
      RetryHeadResult aR aM cB hH kK cC s cmd := by
  cases cmd with
  | Request h ctx method target version room kind wait =>
    let line := rules.RequestLine.mk (method := method) (target := target) (version := version)
    change RetryRequestReady hH s h kind wait at active
    obtain ⟨facts, found, can⟩ := active.send
    have encode := request_iff_encoded aR aM cB hH kK cC (line := line) (room := room) (ctx := ctx)
      held active.client active.ready active.read active.allowed active.good found can
    refine Iff.trans ?_ encode
    constructor
    · rintro ⟨_, _, step⟩
      cases step with
      | request _ _ _ _ _ _ _ _ actual post eq run =>
        cases eq
        have same : actual = line := by
          cases actual
          cases post
          simp_all [line]
        rw [same] at run
        exact ⟨_, _, run⟩
      | _ => contradiction
    · rintro ⟨_, _, run⟩
      exact ⟨_, _, .request h ctx method target version room kind wait line
        { method_eq := rfl, target_eq := rfl, version_eq := rfl } rfl run⟩
  | Response h ctx version status reason room kind drain =>
    let message := rules.ResponseMessage.mk (version := version) (status := status) (reason := reason)
      (kind := kind) (context := ctx)
    constructor
    · rintro ⟨_, _, step⟩
      cases step with
      | response _ _ _ _ _ _ _ _ actual post eq run =>
        cases eq
        have same : actual = message := by
          cases actual
          cases post
          simp_all [message]
        rw [same] at run
        exact ⟨_, _, run⟩
      | _ => contradiction
    · rintro ⟨_, _, run⟩
      exact ⟨_, _, .response h ctx version status reason room kind drain message
        { version_eq := rfl, status_eq := rfl, reason_eq := rfl, kind_eq := rfl, context_eq := rfl }
        rfl run⟩
  | _ => cases active

private theorem timed_queues {now} {timed : Engine} (held : RetryQueues s)
    (time : rules.Http1.time aR aM cB hH kK cC s now = ok timed) : RetryQueues timed := by
  rw [http1_time_eq, ok.injEq] at time
  subst timed
  split <;> exact held

/-- What remains of the public retry statement for a request or response.
Only a live, timed handler past the early refusals needs a return proof. -/
def RetryHeadDispatch : Prop :=
  ∀ (s next : Engine) (now : fictionet_core.Time) (cmd returned : Command B H)
    (needed : Usize) (old : B) (replace : B → Command B H),
    RetryReached aR aM cB hH kK cC s →
    Http1.take_above aR aM cB hH kK cC s now cmd = ok (.Err (.Room returned needed), next) →
    commandBuffer cmd = some (old, replace) →
      let returns := fun {A : Type} (call : Result A) => ∃ value, call = ok value
      ∀ buffer bytes, aR.as_ref buffer = ok bytes → needed.val ≤ bytes.length →
        (∀ b, returns (aR.as_ref b)) →
        returns (aM.as_mut buffer) →
        (∀ b, returns (cB.clone b)) →
        (∀ head, returns (hH.octets head) ∧ returns (hH.fields head) ∧
          ∀ i, returns (hH.field head i)) →
        (∀ clock time, returns (cC.date clock time)) →
        (∀ knowledge,
          (∀ fieldName, returns (kK.list_based knowledge fieldName) ∧
            returns (kK.connection_specific knowledge fieldName) ∧
            returns (kK.end_to_end knowledge fieldName) ∧
            returns (kK.trailer_allowed knowledge fieldName)) ∧
          (∀ fieldName value, returns (kK.sensitive_field knowledge fieldName value)) ∧
          (∀ proto, returns (kK.other_default_port knowledge proto) ∧
            returns (kK.honors_request knowledge proto)) ∧
          (∀ below above, returns (kK.layer_below knowledge below above)) ∧
          (∀ actual offered, returns (kK.prefers knowledge actual offered))) →
        ∀ timed, rules.Http1.time aR aM cB hH kK cC s now = ok timed →
          timed.connection.live = true → ActiveRetryHead hH timed (replace buffer) →
          RetryHeadResult aR aM cB hH kK cC timed (replace buffer)

private theorem dispatch_of_retry {now cmd returned needed next old replace buffer bytes answer after}
    (refused : Http1.take_above aR aM cB hH kK cC s now cmd = ok (.Err (.Room returned needed), next))
    (eq : commandBuffer cmd = some (old, replace))
    (readable : aR.as_ref buffer = ok bytes) (enough : needed.val ≤ bytes.length)
    (result : Http1.take_above aR aM cB hH kK cC s now (replace buffer) = ok (answer, after))
    {timed : Engine} (time : rules.Http1.time aR aM cB hH kK cC s now = ok timed)
    (live : timed.connection.live = true) :
    ∃ updated done, CommandStepRun aR aM cB hH kK cC timed updated (replace buffer) done := by
  obtain ⟨count, _, _, retry⟩ :=
    Http1EnginePortIntake.intake_room_retry_branch aR aM cB hH kK cC refused
  have same := (Prod.mk.inj (Option.some.inj (eq.symm.trans count.buffer))).2
  subst replace
  rw [retry buffer bytes readable enough, time, bind_ok] at result
  obtain ⟨_, command, _⟩ := bind_eq_ok.mp result
  cases (command_iff aR aM cB hH kK cC _ _ _).mp command with
  | dead closed _ => simp [live] at closed
  | accepted _ step | refused _ _ _ step _ _ => exact ⟨_, _, step⟩

/-- This equivalence keeps the original public histories, callbacks and
room refusal. It covers trailers, requests refused before encoding,
and responses refused before selecting a server branch. -/
theorem intake_room_retry_iff_heads :
    IntakeRoomRetryReturns (HEAD := HEAD) (LINES := LINES) (PENDING := PENDING)
      (USER := USER) (WIRE := WIRE) aR aM cB hH kK cC ↔
    RetryHeadDispatch (HEAD := HEAD) (LINES := LINES) (PENDING := PENDING)
      (USER := USER) (WIRE := WIRE) aR aM cB hH kK cC := by
  constructor
  · intro returns s next now cmd returned needed old replace reached refused eq
      ret buffer bytes readable enough refs writable clones heads clocks knows timed time live active
    obtain ⟨_, other, bufferEq, retry⟩ := returns s next now cmd returned needed reached refused
    have same := (Prod.mk.inj (Option.some.inj (bufferEq.symm.trans eq))).2
    subst other
    obtain ⟨_, _, result, _⟩ := retry buffer bytes readable enough refs writable clones heads clocks knows
    have held := retry_queues_of_reached aR aM cB hH kK cC reached
    have queued := timed_queues aR aM cB hH kK cC held time
    apply (active_dispatch_iff aR aM cB hH kK cC queued active).mp
    exact dispatch_of_retry aR aM cB hH kK cC refused eq readable enough result time live
  · intro dispatch s next now cmd returned needed reached refused
    have held := retry_queues_of_reached aR aM cB hH kK cC reached
    obtain ⟨old, replace, eq, retry⟩ := retry_return_of_dispatch aR aM cB hH kK cC held refused
    refine ⟨old, replace, eq, ?_⟩
    intro ret buffer bytes readable enough refs writable clones heads clocks knows
    suffices ran : ∀ timed, rules.Http1.time aR aM cB hH kK cC s now = ok timed →
        timed.connection.live = true →
        ∃ after done, CommandStepRun aR aM cB hH kK cC timed after (replace buffer) done by
      obtain ⟨after, taken⟩ := retry buffer bytes readable enough ran
      exact ⟨_, after, taken, fun _ _ h => by cases h⟩
    intro timed time live
    have queued := timed_queues aR aM cB hH kK cC held time
    have active := dispatch s next now cmd returned needed old replace reached refused eq
      buffer bytes readable enough refs writable clones heads clocks knows timed time live
    cases cmd with
    | Request h ctx method target version room kind wait =>
      have same := (Prod.mk.inj (Option.some.inj eq)).2
      subst replace
      rcases request_cases aR aM cB hH kK cC refused timed buffer with send | early
      · exact (active_dispatch_iff aR aM cB hH kK cC queued send).mpr (active send)
      · exact ⟨_, _, early⟩
    | Response h ctx version status reason room kind drain =>
      have same := (Prod.mk.inj (Option.some.inj eq)).2
      subst replace
      rcases response_cases aR aM cB hH kK cC refused time buffer with send | early
      · exact (active_dispatch_iff aR aM cB hH kK cC queued send).mpr (active send)
      · exact ⟨_, _, early⟩
    | FinishWith trailers room =>
      have same := (Prod.mk.inj (Option.some.inj eq)).2
      subst replace
      have calls : TrailerCalls kK := {
        list := fun k nm => ((knows k).1 nm).1
        specific := fun k nm => ((knows k).1 nm).2.1
        allowed := fun k nm => ((knows k).1 nm).2.2.2
        sensitive := fun k => (knows k).2.1 }
      have reads : HeadCalls hH := {
        octets := fun h => (heads h).1
        count := fun h => (heads h).2.1
        field := fun h => (heads h).2.2 }
      exact finish_with_dispatch aR aM cB hH kK cC trailers buffer refs writable reads calls reached time
    | _ => cases eq

end Http1EnginePorts
