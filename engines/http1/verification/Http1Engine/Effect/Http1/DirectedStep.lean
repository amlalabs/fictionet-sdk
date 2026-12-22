module
public import FictionetEngineHttp1.Groups.Http1_step
public import FictionetEngineHttp1.Groups.rules_Http1_start_request_body
public import FictionetEngineHttp1.Groups.Http1_take_command
public import FictionetEngineHttp1.Groups.rules_Http1_command
import all FictionetEngineHttp1.Groups.Http1_step
import all FictionetEngineHttp1.Groups.Http1_take_command
@[expose] public section

/-! The clock step shared by the application's command and the engine step. -/

open Aeneas Aeneas.Std Result fictionet_engine_http1

namespace Http1EngineOverPipe

set_option autoImplicit false

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

theorem take_command_eq (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (t : fictionet_core.Time) (cmd : Command B H) :
    Http1.take_command aR aM cB hH kK cC s t cmd =
      (do
        let u ← rules.Http1.time aR aM cB hH kK cC s t
        rules.Http1.command aR aM cB hH kK cC u cmd) := by rfl

theorem step_eq (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (t : fictionet_core.Time) :
    Http1.step aR aM cB hH kK cC s t =
      (do
        let u ← rules.Http1.time aR aM cB hH kK cC s t
        Http1.settle aR aM cB hH kK cC u) := by rfl

end Http1EngineOverPipe
