import Http1Engine.TimeoutSpec
import Http1Engine.Effect.Core.Result

/-! # What restarts the idle interval during a step -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (Pushed)

set_option autoImplicit false

namespace Http1Timeout

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE

/-- A delivered part of a message. Switching protocols, reporting an error
and releasing a local wait are control events. -/
def Message : Event B → Prop
  | .RequestHead _ | .ResponseHead .. | .Content .. | .EndMessage .. => True
  | .Interim _ status _ => status ≠ 101#u16
  | _ => False

/-- While HTTP continues, traffic is new output for the transport (including
a finish), a delivered message part, or consuming bytes past the closure
barrier. Just freeing a segment does not count. -/
def Traffic (s next : Engine) (events : List (Event B)) : Prop :=
  next.front.isSome ≠ s.front.isSome ∨ next.wire.len ≠ s.wire.len ∨
  (∃ ev ∈ events, Message ev) ∨
  (s.read = .Discard ∧ ∃ before after, s.segment = some before ∧
    next.segment = some after ∧ before.at < after.at)

/-- Check the exact new application events, including the empty suffix.
Once the connection is gone there is no further HTTP idle interval. -/
def Activity (s next : Engine) : Prop :=
  next.now = s.now ∧ (next.connection.live = true → s.connection.live = true ∧
    ∃ events, Pushed s.user next.user events ∧
      (Traffic s next events → next.last_activity = s.now) ∧
      (¬ Traffic s next events → next.last_activity = s.last_activity))

variable (calls : Calls (Http1 B H K C HEAD LINES PENDING USER WIRE) B H K C)

/-- Every rule in the step, up to and including the final quiet rule.
The end state and the progress bit are the ones the public call returned. -/
inductive Turn (law : Engine → Engine → Prop) : Engine → Bool → Engine → Prop where
  | done {s final} (stop : calls.advance s = ok (false, final)) (check : law s final) :
      Turn law s false final
  | more {s mid did final} (move : calls.advance s = ok (true, mid)) (check : law s mid)
      (rest : Turn law mid did final) : Turn law s true final

def StepActivity : Prop :=
  ∀ cfg opened turns s, Run calls cfg opened turns s →
    ∀ now did final, calls.step s now = ok (did, final) →
      Turn calls Activity { s with now := max s.now now.micros } did final

end Http1Timeout
