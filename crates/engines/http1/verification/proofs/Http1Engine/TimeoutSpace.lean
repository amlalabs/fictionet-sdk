import Http1Engine.TimeoutSpec
import Http1Engine.Effect.Core.Result

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (Pushed)

set_option autoImplicit false

namespace Http1Timeout

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE

variable (calls : Calls (Http1 B H K C HEAD LINES PENDING USER WIRE) B H K C)

/-- Admission reserves enough room for a refusal, a Continue release
and an abandonment, then a stop. In particular a client queuing one
refusal without writing cannot lose its idle deadline for lack of room. -/
def TimeoutSpace : Prop :=
  ∀ cfg opened turns s, Run calls cfg opened turns s → s.connection.live = true →
    ∀ now cmd next, calls.above s now cmd = ok (.Ok (), next) →
      s.user.len.val + 6 ≤ USER.val ∧ s.wire.len.val + 6 ≤ WIRE.val ∧
      (next.user.len.val ≤ s.user.len.val + 3 → next.wire.len.val ≤ s.wire.len.val + 2 →
        Space next 4 ∧ (next.server = false → IdleEnabled next))

end Http1Timeout
