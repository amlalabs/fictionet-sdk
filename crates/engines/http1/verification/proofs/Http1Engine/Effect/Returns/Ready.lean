import Http1Engine.PublicReturns
import Http1Engine.Effect.Returns.Underway
import Http1Engine.Effect.Returns.Transport
import Http1Engine.Effect.Http1.WakeStep

open Aeneas Aeneas.Std Result fictionet_engine_http1

set_option autoImplicit false

namespace Http1EngineReturns

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

variable (s : Http1 B H K C HEAD LINES PENDING USER WIRE)

open Http1EngineRuns Http1EnginePorts
local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE

variable {s} {did : Bool}

/-- Only an enabled rule on a live connection with a functioning
transport can require further work. -/
structure Working (s : Engine) : Prop where
  live : s.connection.live = true
  below : s.below ≠ .Failed
  ready : rules.Http1.enabled aR aM cB hH kK cC s = ok true

theorem settle_quiet (quiet : rules.Http1.enabled aR aM cB hH kK cC s = ok false) (did : Bool) :
    Returns (Http1.settle_loop aR aM cB hH kK cC s did) := by
  have done := advance_quiet aR aM cB hH kK cC (now := s.now) quiet (fun _ same => same)
  exact stopped aR aM cB hH kK cC done.1 did

theorem settle_unless_working (path : Underway aR aM cB hH kK cC s did)
    (off : ¬ Working aR aM cB hH kK cC s) :
    Returns (Http1.settle_loop aR aM cB hH kK cC s did) := by
  cases live : s.connection.live
  case false => exact settle_dead aR aM cB hH kK cC live did
  by_cases failed : s.below = .Failed
  · exact settle_failed aR aM cB hH kK cC path.safe.left failed did
  obtain ⟨yes, enabled⟩ := path.enabled
  cases yes
  · exact settle_quiet aR aM cB hH kK cC enabled did
  · exact (off ⟨live, failed, enabled⟩).elim

end Http1EngineReturns
