import FictionetEngineHttp1.Groups.Http1_rest
import Http1Engine.Effect.Http1.PortIntake
import Http1Engine.Effect.Http1.RetryQueues

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EnginePortIntake

namespace Http1EnginePorts

section

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
  (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)
  {s next : Http1 B H K C HEAD LINES PENDING USER WIRE}
  {now : fictionet_core.Time}

/-- Each public intake gives back its input and preserves the whole engine on refusal. -/
theorem intake_refusal
    (s next : Http1 B H K C HEAD LINES PENDING USER WIRE) (now : fictionet_core.Time) :
    (∀ ev returned, Http1.take_below aR aM cB hH kK cC s now ev = ok (.Err returned, next) →
      returned = ev ∧ next = s ∧ next.now = s.now) ∧
    (∀ cmd returned, Http1.take_above aR aM cB hH kK cC s now cmd = ok (.Err returned, next) →
      next = s ∧ next.now = s.now ∧
      (returned = .Busy cmd ∨ ∃ needed, returned = .Room cmd needed)) := by
  constructor
  · intro ev returned read
    obtain ⟨same, rfl⟩ := take_below_refused aR aM cB hH kK cC read
    exact ⟨same, rfl, rfl⟩
  · intro cmd returned read
    obtain ⟨rfl, answer⟩ := take_above_refused aR aM cB hH kK cC read
    exact ⟨rfl, rfl, answer⟩

/-- The needed capacity is the encoded length. A retry of the same command
with a replacement buffer of at least that capacity cannot return `Room`. -/
theorem intake_room {cmd returned : Command B H} {needed : Usize}
    (refused : Http1.take_above aR aM cB hH kK cC s now cmd =
      ok (.Err (.Room returned needed), next)) :
    returned = cmd ∧ next = s ∧
      CommandRoomBytes hH s cmd needed.val ∧
      ∃ old replace octets, commandBuffer cmd = some (old, replace) ∧
        aR.as_ref old = ok octets ∧ octets.length < needed.val ∧
        ∀ buffer bytes, aR.as_ref buffer = ok bytes → needed.val ≤ bytes.length →
          ∀ rejected again after, Http1.take_above aR aM cB hH kK cC s now (replace buffer) ≠
            ok (.Err (.Room rejected again), after) := by
  obtain ⟨count, item, state, retry⟩ := intake_room_effect aR aM cB hH kK cC refused
  refine ⟨item, state, count.counted, ?_⟩
  apply Exists.intro count.old
  apply Exists.intro count.replace
  apply Exists.intro count.octets
  exact ⟨count.buffer, count.readable, count.short, retry⟩

local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE

variable (take : Http1 B H K C HEAD LINES PENDING USER WIRE → fictionet_core.Time → Command B H →
  Result (core.result.Result Unit (CommandRefused B H) × Http1 B H K C HEAD LINES PENDING USER WIRE))

/-- A public call, including a refusal, takes one turn. A call without
a returned state ends the run. -/
def RetryPublicTurn (states : Nat → Option Engine) (i : Nat) : Prop :=
  match states i with
  | none => states (i + 1) = none
  | some before =>
    let stateOf := fun {A : Type}
        (call : Result (A × Engine)) => do
      let (_, after) ← call
      ok after
    ∃ read,
      ((∃ time event, read = stateOf (Http1.take_below aR aM cB hH kK cC before time event)) ∨
        (∃ time command, read = stateOf (take before time command)) ∨
        (∃ time, read = stateOf (Http1.step aR aM cB hH kK cC before time)) ∨
        read = stateOf (Http1.give_above aR aM cB hH kK cC before) ∨
        read = stateOf (Http1.give_below aR aM cB hH kK cC before) ∨
        read = stateOf (Http1.rest aR aM cB hH kK cC before)) ∧
      states (i + 1) = match read.match with
        | .ok after => some after
        | _ => none

/-- The same intake is used throughout the history and at the retry. -/
def RetryReachedWith (s : Engine) : Prop :=
  ∃ (states : Nat → Option Engine) (turns : Nat) (opened : fictionet_core.Time)
      (config : Config) (server : Bool) (knowledge : K) (clock : C) (initial : Engine),
    Http1.new HEAD LINES PENDING USER WIRE aR aM cB hH kK cC opened config server knowledge clock =
      ok (some initial) ∧ states 0 = some initial ∧
    (∀ i, i < turns → RetryPublicTurn aR aM cB hH kK cC take states i) ∧ states turns = some s

/-- A retry with enough room from an engine reached through public calls
returns an answer other than `Room` when the caller operations return. -/
def IntakeRoomRetryReturns : Prop :=
  ∀ (s next : Http1 B H K C HEAD LINES PENDING USER WIRE) (now : fictionet_core.Time)
    (cmd returned : Command B H) (needed : Usize),
    RetryReachedWith aR aM cB hH kK cC take s →
    take s now cmd = ok (.Err (.Room returned needed), next) →
    ∃ old replace, commandBuffer cmd = some (old, replace) ∧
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
        ∃ answer after,
          take s now (replace buffer) = ok (answer, after) ∧
          ∀ rejected again, answer ≠ .Err (.Room rejected again)

end

end Http1EnginePorts
