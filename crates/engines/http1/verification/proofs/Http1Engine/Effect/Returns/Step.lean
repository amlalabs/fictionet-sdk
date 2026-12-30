import Http1Engine.PublicReturns
import Http1Engine.Effect.Returns.Selected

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


open Http1EngineRuns

theorem step_iff_settle {timed : Http1 B H K C HEAD LINES PENDING USER WIRE} {t}
    (tick : rules.Http1.time aR aM cB hH kK cC s t = ok timed) :
    Returns (Http1.step aR aM cB hH kK cC s t) ↔
      Returns (Http1.settle_loop aR aM cB hH kK cC timed false) := by
  rw [Http1.step, tick, bind_ok]

theorem step_returns
    (ops : Supplied aR aM cB hH kK cC) (run : Http1Timeout.Run driver cfg opened turns s)
    (t : fictionet_core.Time) : Returns (Http1.step aR aM cB hH kK cC s t) := by
  have tick := http1_time_eq aR aM cB hH kK cC s t
  exact (step_iff_settle aR aM cB hH kK cC s tick).mpr
    (settle_of_obligations aR aM cB hH kK cC
      (selected_returns aR aM cB hH kK cC _ _ _ _ _) ops (.step run tick))

end Http1EngineReturns
