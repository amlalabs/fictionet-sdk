import Http1Engine.PublicReturns
import Http1Engine.Effect.Http1.RetryRest

open Aeneas Aeneas.Std Result fictionet_engine_http1

set_option autoImplicit false

namespace Http1EngineReturns

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

variable (s : Http1 B H K C HEAD LINES PENDING USER WIRE)

theorem rest_returns (clones : ∀ b, Returns (cB.clone b)) :
    Returns (Http1.rest aR aM cB hH kK cC s) := by
  obtain ⟨_, _, run⟩ := Http1EnginePorts.rest_returns aR aM cB hH kK cC clones s
  exact ⟨_, run⟩

end Http1EngineReturns
