import Http1Engine.PublicReturns
import Http1Engine.Effect.Http1.RoomBelow

open Aeneas Aeneas.Std Result fictionet_engine_http1

set_option autoImplicit false

namespace Http1EngineReturns

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

variable (s : Http1 B H K C HEAD LINES PENDING USER WIRE)

theorem room_below_returns : Returns (rules.Http1.room_below aR aM cB hH kK cC s) :=
  ⟨_, Http1EngineRuns.room_below_eq aR aM cB hH kK cC s⟩

end Http1EngineReturns
