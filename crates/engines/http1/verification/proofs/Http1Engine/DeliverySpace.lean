import Http1Engine.IdleStop

open Aeneas Aeneas.Std Result fictionet_engine_http1
open fictionet_core (Time)

set_option autoImplicit false

namespace Http1Timeout

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE

/-- Leave space for recovery and closure, a possible incomplete message,
and any outstanding Continue notice. Reserve both stream controls until
writing ends. -/
def Reserve (s : Engine) : Prop :=
  s.user.len.val + (match s.read with | .Body _ => 3 | _ => 2) +
    (match s.write with | .Body w => w.waiting.isSome.toNat | _ => 0) ≤ USER.val ∧
  s.wire.len.val + (match s.write with | .Ended => 1 | _ => 2) ≤ WIRE.val

variable (calls : Calls (Http1 B H K C HEAD LINES PENDING USER WIRE) B H K C)

/-- Every live prefix, including after each delivery, even when the
application has never taken an event and the stream has taken no writes. -/
def DeliverySpace : Prop :=
  ∀ cfg opened turns s, Run calls cfg opened turns s → s.connection.live = true → Reserve s

/-- The server pause still applies. Neither queue needs draining, even
when the same step releases a waiting request body first. -/
def IdleWithoutPull : Prop :=
  ∀ cfg opened turns s, Run calls cfg opened turns s →
    ∃ m, History calls.storage cfg opened turns s m ∧
      (s.connection.live = true →
        (s.server = true → s.front = none → s.write ≠ .Ended →
          s.rules.errors = 0#usize ∧ (∀ w, s.write ≠ .Body w) ∧
            ∀ row, Oldest s row → row.received = false) →
        ∀ due : U64, Http1Spec.IdleAt (cfg.idle_timeout.map (·.val)) m.last.val due.val →
          WakesBy calls s due ∧ (s.below ≠ .Failed → IdleTurn s →
            ∀ now, due ≤ now.micros → ∃ final, calls.step s now = ok (true, final) ∧ FinalStop s final))

end Http1Timeout
