import Millis
import Http1Engine.IdleOrigin
import Http1Engine.StepEffects

open Aeneas Aeneas.Std Result fictionet_engine_http1
open fictionet_core (Time)

set_option autoImplicit false

namespace Http1Timeout

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE

variable (calls : Calls (Http1 B H K C HEAD LINES PENDING USER WIRE) B H K C)

/-- If a simultaneous Continue release leaves the stop short of room,
exactly two event places remain and there is an unfinished body.
Pulling the oldest event restores the stop immediately. No time or
transport input has to pass and no further event need be pulled. -/
def Deferred (s final : Engine) : Prop :=
  (∃ n, Released s n final) ∧ final.user.len.val + 2 = USER.val ∧
  (∃ rd, final.read = .Body rd) ∧
  ∃ event ready after, calls.giveAbove final = ok (some event, ready) ∧
    calls.wake ready = ok (some (Machines.moment 0#u64)) ∧ calls.step ready (Machines.moment 0#u64) = ok (true, after) ∧
    FinalStop ready after

/-- A stop with no unfinished body can use the last two event places. -/
def IdleStop : Prop :=
  ∀ cfg opened turns s, Run calls cfg opened turns s →
    ∃ m, History calls.storage cfg opened turns s m ∧
      (s.connection.live = true → CanStop s →
        ∀ due : U64, Http1Spec.IdleAt (cfg.idle_timeout.map (·.val)) m.last.val due.val →
          WakesBy calls s due ∧ (s.below ≠ .Failed → IdleTurn s →
            ∀ now, due ≤ now.micros → ∃ final, calls.step s now = ok (true, final) ∧
              (FinalStop s final ∨ Deferred calls s final)))

end Http1Timeout
