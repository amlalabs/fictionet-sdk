import Http1Engine.TimeoutSpec
import Http1Engine.Effect.Core.Result

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (Pushed)

set_option autoImplicit false

namespace Http1Timeout

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE

/-- A step or a delivery from the transport can keep the same pending
body, stop writing altogether, or release that very body with a notice
to the application. A notice already in the queue cannot pay for it. -/
def WaitKept (s final : Engine) : Prop :=
  ∀ w due, s.write = .Body w → w.waiting = some due →
    final.write = .Body w ∨ final.write = .Ended ∨
      (final.write = .Body { w with waiting := none } ∧
       ∃ events, Pushed s.user final.user events ∧ .BodyMayProceed w.number ∈ events)

variable (calls : Calls (Http1 B H K C HEAD LINES PENDING USER WIRE) B H K C)

def StepWait : Prop :=
  ∀ cfg opened turns s, Run calls cfg opened turns s →
    (∀ now did final, calls.step s now = ok (did, final) → WaitKept s final) ∧
    (∀ now event answer final, calls.below s now event = ok (answer, final) → WaitKept s final)

end Http1Timeout
