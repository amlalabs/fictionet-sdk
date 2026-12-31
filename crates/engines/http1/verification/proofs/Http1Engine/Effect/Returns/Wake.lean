import Http1Engine.PublicReturns
import Http1Engine.Effect.Http1.TimeoutHistory

open Aeneas Aeneas.Std Result fictionet_engine_http1

set_option autoImplicit false

namespace Http1EngineReturns

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

variable (s : Http1 B H K C HEAD LINES PENDING USER WIRE)

local notation "driver" => Http1Timeout.native (HEAD := HEAD) (LINES := LINES) (PENDING := PENDING)
  (USER := USER) (WIRE := WIRE) aR aM cB hH kK cC

variable {cfg : Config} {opened : fictionet_core.Time}
variable {turns : List (Http1 B H K C HEAD LINES PENDING USER WIRE × Http1Timeout.Call B H)}

theorem wake_returns (run : Http1Timeout.Run driver cfg opened turns s) :
    Returns (rules.Http1.wake aR aM cB hH kK cC s) := by
  have covered := Http1Timeout.history_of_run aR aM cB hH kK cC run
  have size := covered.capacity
  have pending : s.rules.pending.val ≤ PENDING.val := covered.safe.2.pending
  exact Http1EngineRuns.wake_returns aR aM cB hH kK cC s (by scalar_tac)

end Http1EngineReturns
