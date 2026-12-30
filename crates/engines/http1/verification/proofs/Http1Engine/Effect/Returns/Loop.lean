import Http1Engine.PublicReturns
import Http1Engine.Effect.Returns.Progress
import Http1Engine.Effect.Returns.Step
import Http1Engine.Effect.Returns.TakeBelow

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

theorem obligations_of_public
    (proof : PublicReturns aR aM cB hH kK cC HEAD LINES PENDING USER WIRE) :
    LoopObligations aR aM cB hH kK cC HEAD LINES PENDING USER WIRE := by
  intro ops before did path work
  apply obligations_of_settle aR aM cB hH kK cC ops path work
  clear work
  induction path with
  | step run tick =>
    exact (step_iff_settle aR aM cB hH kK cC _ tick).mp ((proof.2 ops _ _ _ _ run).step _)
  | take run room tick input =>
    exact (take_below_iff_settle aR aM cB hH kK cC _ _ _ room tick input).mp
      ((proof.2 ops _ _ _ _ run).take_below _ _)
  | more _ turn ih => exact (advanced aR aM cB hH kK cC turn _).mp ih

end Http1EngineReturns
