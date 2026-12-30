import Http1Engine.PublicReturns
import Http1Engine.Effect.Returns.Message
import Http1Engine.Effect.Returns.Progress

open Aeneas Aeneas.Std Result fictionet_engine_http1

set_option autoImplicit false

namespace Http1EngineReturns

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

variable (s : Http1 B H K C HEAD LINES PENDING USER WIRE)

open Http1EngineRuns
open Http1EngineLengthBody (ok_eq_ok bind_eq_ok uadd_ok usub_ok usize_saturating_sub_val)
local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE

variable {s} {next : Http1 B H K C HEAD LINES PENDING USER WIRE}
open Http1EnginePorts Http1EngineRules

/-- Every live iteration that selects the reader can complete the selected call. -/
theorem selected_returns (HEAD LINES PENDING USER WIRE : Usize) :
    LoopObligations aR aM cB hH kK cC HEAD LINES PENDING USER WIRE := by
  intro ops s did path work idle
  have ready := (reader_selected aR aM cB hH kK cC work idle).1
  have free : s.parked.val < Usize.max := by
    rw [readable_free aR aM cB hH kK cC ready]
    scalar_tac
  have message := message_returns aR aM cB hH kK cC ops path work.live free
  have ended := end_of_stream_returns aR aM cB hH kK cC path work.live free ops.read
  unfold ReadTasks
  split
  · exact message
  · exact fun _ => message
  · exact ended
  · exact fun _ => ended
  · trivial

end Http1EngineReturns
