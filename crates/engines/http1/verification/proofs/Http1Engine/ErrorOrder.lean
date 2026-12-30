import Http1Engine.TimeoutSpec

open Aeneas Aeneas.Std Result fictionet_engine_http1

set_option autoImplicit false

namespace Http1Timeout

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE

/-- An error pauses the idle clock only behind an automatic response
or a request fully received and waiting for its application response. -/
def ErrorOrder (calls : Calls Engine B H K C) : Prop :=
  ∀ cfg opened turns s, Run calls cfg opened turns s → s.connection.live = true →
    s.server = true → s.write = .Ready → s.front = none → s.rules.errors ≠ 0#usize →
      ∃ row, Oldest s row ∧ (row.error ≠ none ∨ row.received = true)

end Http1Timeout
