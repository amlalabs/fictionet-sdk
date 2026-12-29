import Http1Engine.Top.RetryHeads
import Http1Engine.Effect.Http1.RetryResponseCases
import Http1Engine.Effect.Http1.RetryPendingCapacity

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineRuns Http1EngineRules

set_option autoImplicit false

namespace Http1EnginePorts

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE

variable {s : Http1 B H K C HEAD LINES PENDING USER WIRE}

/-- Only an encoding that produces bytes needs a slot. The public
invariant allows just one sum outside the machine range. -/
def RequestChecks (s : Engine) (h : H) (line : rules.RequestLine) (room : B)
    (kind : fictionet_proto_http1.http1.head.BodyKind) (wait : Bool) (ctx : RequestContext) : Prop :=
  RequestValidation aM hH kK s h line room kind wait ctx ∧
  (Usize.max < 2 * (PENDING.val - 1) →
    s.rules.start.val + s.rules.pending.val = Usize.max + 1 →
    ∀ payload next, rules.Http1.encode_request aR aM cB hH kK cC s h line room kind wait ctx =
      ok (payload, next) → payload = none)

theorem request_encoding_iff_checks {now} {timed : Engine} {h line room kind wait ctx}
    (reached : RetryReached aR aM cB hH kK cC s)
    (time : rules.Http1.time aR aM cB hH kK cC s now = ok timed)
    (allowed : connection.Rules.request_allowed timed.rules = ok true)
    (refs : ∀ b, ∃ bytes, aR.as_ref b = ok bytes)
    (writable : ∃ view, aM.as_mut room = ok view) (heads : HeadCalls hH) :
    RequestEncodingReturns aR aM cB hH kK cC timed h line room kind wait ctx ↔
      RequestChecks aR aM cB hH kK cC timed h line room kind wait ctx := by
  obtain ⟨width, safe⟩ := pending_bound_of_reached aR aM cB hH kK cC reached time allowed
  have validation := encode_request_iff_validation aR aM cB hH kK cC (s := timed) (h := h)
    (line := line) (kind := kind) (wait := wait) (ctx := ctx) refs writable heads
  constructor
  · rintro ⟨payload, next, ran, fits⟩
    refine ⟨validation.mp ⟨_, ran⟩, ?_⟩
    intro _ off other after encoded
    cases Result.ok_injective (ran.symm.trans encoded)
    by_contra some
    have := fits some
    omega
  · rintro ⟨valid, boundary⟩
    obtain ⟨⟨payload, next⟩, ran⟩ := validation.mpr valid
    refine ⟨_, _, ran, fun some => ?_⟩
    by_contra bad
    exact some (boundary (by omega) (by omega) payload next ran)

/-- Checks on actual encoder outputs and on the exchange being answered. -/
def RequiredChecks (s : Engine) : Command B H → Prop
  | .Request h ctx method target version room kind wait =>
    RequestChecks aR aM cB hH kK cC s h
      (rules.RequestLine.mk (method := method) (target := target) (version := version))
      room kind wait ctx
  | .Response h ctx version status reason room kind drain =>
    ∀ info facts, connection.Rules.oldest s.rules = ok (some info) → fields.facts_of hH h = ok facts →
      Response.Checks aR aM cB hH kK cC s info facts h
        (rules.ResponseMessage.mk (version := version) (status := status) (reason := reason)
          (kind := kind) (context := ctx)) room drain
  | _ => False

theorem result_iff_required {now cmd returned needed next old replace buffer} {timed : Engine}
    (reached : RetryReached aR aM cB hH kK cC s)
    (refused : Http1.take_above aR aM cB hH kK cC s now cmd = ok (.Err (.Room returned needed), next))
    (time : rules.Http1.time aR aM cB hH kK cC s now = ok timed)
    (eq : commandBuffer cmd = some (old, replace))
    (refs : ∀ b, ∃ bytes, aR.as_ref b = ok bytes)
    (writable : ∃ view, aM.as_mut buffer = ok view) (heads : HeadCalls hH)
    (clock : ∀ c t, ∃ date, cC.date c t = ok date)
    (active : ActiveRetryHead hH timed (replace buffer)) :
    RetryHeadResult aR aM cB hH kK cC timed (replace buffer) ↔
      RequiredChecks aR aM cB hH kK cC timed (replace buffer) := by
  cases cmd with
  | Request h ctx method target version room kind wait =>
    have same := (Prod.mk.inj (Option.some.inj eq)).2
    subst replace
    change RetryRequestReady hH timed h kind wait at active
    exact request_encoding_iff_checks aR aM cB hH kK cC reached time active.allowed refs writable heads
  | Response h ctx version status reason room kind drain =>
    have same := (Prod.mk.inj (Option.some.inj eq)).2
    subst replace
    have counted := Response.section_of_room aR aM cB hH kK cC refused
    have queues : RetryQueues timed := by
      have held := retry_queues_of_reached aR aM cB hH kK cC reached
      rw [http1_time_eq, ok.injEq] at time
      subst timed
      split <;> exact held
    simp only [ActiveRetryHead] at active
    obtain ⟨server, write, oldest, read⟩ := active
    have ready {info facts} (first : connection.Rules.oldest timed.rules = ok (some info))
        (found : fields.facts_of hH h = ok facts) : Response.Ready aR aM hH cC timed info facts h buffer :=
      { queues, refs, writable, heads, clock, first, found, counted }
    simp only [RetryHeadResult, RequiredChecks]
    constructor
    · intro run info facts first found
      exact (Response.respond_iff_checks aR aM cB hH kK cC (ready first found) server write drain).mp run
    · intro checks
      refine oldest.elim fun info first => read.elim fun facts found => ?_
      exact (Response.respond_iff_checks aR aM cB hH kK cC (ready first found) server write drain).mpr
        (checks info facts first found)
  | FinishWith trailers room =>
    have same := (Prod.mk.inj (Option.some.inj eq)).2
    subst replace
    cases active
  | _ => cases eq

/-- The original retry histories and callback guarantees restricted to
the branches that inspect a written head or use a pending slot. -/
def RetryValidation : Prop :=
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
          RequiredChecks aR aM cB hH kK cC timed (replace buffer)

/-- The remaining checks are necessary as well as sufficient. The
trailer handler needs no further checks. -/
theorem intake_room_retry_iff_validation :
    IntakeRoomRetryReturns (HEAD := HEAD) (LINES := LINES) (PENDING := PENDING)
      (USER := USER) (WIRE := WIRE) aR aM cB hH kK cC ↔
    RetryValidation (HEAD := HEAD) (LINES := LINES) (PENDING := PENDING)
      (USER := USER) (WIRE := WIRE) aR aM cB hH kK cC := by
  rw [intake_room_retry_iff_heads]
  constructor <;>
    intro given s next now cmd returned needed old replace reached refused eq
      ret buffer bytes readable enough refs writable clones heads clocks knows timed time live active
  all_goals
    have reads : HeadCalls hH := {
      octets := fun h => (heads h).1
      count := fun h => (heads h).2.1
      field := fun h => (heads h).2.2 }
    have checks := result_iff_required aR aM cB hH kK cC reached refused time eq refs writable
      reads clocks active
    have branch := given s next now cmd returned needed old replace reached refused eq
      buffer bytes readable enough refs writable clones heads clocks knows timed time live active
  · exact checks.mp branch
  · exact checks.mpr branch

end Http1EnginePorts
