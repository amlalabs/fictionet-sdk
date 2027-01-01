import Millis
import Http1Engine.TimeoutSpec

open Aeneas Aeneas.Std Result fictionet_engine_http1

set_option autoImplicit false

namespace Http1Timeout

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE

/-- A ready writer with no output has room for an automatic error,
including when an earlier exchange still awaits its application answer.
Once the error is first, wake immediately. The first rule of the next
step queues response octets and ends writing or closes the connection
if the response cannot be written or the peer has already ended. -/
def ErrorSpace (calls : Calls Engine B H K C) : Prop :=
  ∀ cfg opened turns s, Run calls cfg opened turns s → s.connection.live = true →
    s.server = true → s.write = .Ready → s.front = none →
      Space s 4 ∧ (s.below ≠ .Failed → ∀ row, Oldest s row → row.error ≠ none →
        calls.wake s = ok (some (Machines.moment 0#u64)) ∧ ∀ now,
          First calls s now (fun mid => mid.connection.live = false ∨
            (mid.write = .Ended ∧ ∃ head, mid.front = some (.Octets (.Short head) false))) ∧
          ∃ final, calls.step s now = ok (true, final))

end Http1Timeout
