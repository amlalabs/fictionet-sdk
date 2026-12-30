import Http1Engine.TimeoutSpec

open Aeneas Aeneas.Std Result fictionet_engine_http1

set_option autoImplicit false

namespace Http1Timeout

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE

def WritesMore (s next : Engine) : Prop :=
  s.wire.len.val + s.front.isSome.toNat < next.wire.len.val + next.front.isSome.toNat

/-- A waiting application may send the body on its own initiative.
A refusal cannot silently release the wait. -/
def EndsWait (cmd : Command B H) (s next : Engine) : Prop :=
  match cmd with
  | .Content _ | .Finish | .FinishWith .. =>
    WritesMore s next ∨ next.connection.live = false
  | .Close => next.write = .Ended
  | _ => False

variable (calls : Calls (Http1 B H K C HEAD LINES PENDING USER WIRE) B H K C)

def CommandWait : Prop :=
  ∀ cfg opened turns s, Run calls cfg opened turns s →
    ∀ now cmd answer next, calls.above s now cmd = ok (answer, next) →
      ∀ w due, s.write = .Body w → w.waiting = some due →
        next.write = .Body w ∨ (answer = .Ok () ∧ EndsWait cmd s next)

end Http1Timeout
