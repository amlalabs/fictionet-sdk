import Http1Engine.PublicReturns
import Http1Engine.Effect.Returns.Advance
import Http1Engine.Effect.Returns.Finite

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
open Http1EngineLengthBody (Ok bind_eq_ok)

/-- Only a reader selected on an actual live iteration needs to return. -/
def LoopObligations (HEAD LINES PENDING USER WIRE : Usize) : Prop :=
  Supplied aR aM cB hH kK cC →
  ∀ (s : Http1 B H K C HEAD LINES PENDING USER WIRE) did,
    Underway aR aM cB hH kK cC s did → Working aR aM cB hH kK cC s →
    (rules.Http1.own_work aR aM cB hH kK cC s = ok none → ReadTasks aR aM cB hH kK cC s)

theorem obligations_of_settle (ops : Supplied aR aM cB hH kK cC)
    (path : Underway aR aM cB hH kK cC s did) (work : Working aR aM cB hH kK cC s)
    (finished : Returns (Http1.settle_loop aR aM cB hH kK cC s did)) :
    (rules.Http1.own_work aR aM cB hH kK cC s = ok none → ReadTasks aR aM cB hH kK cC s) := by
  obtain ⟨_, loop⟩ := finished
  apply (advance_iff_read aR aM cB hH kK cC ops path work).mp
  rw [Http1.settle_loop.eq_1] at loop
  obtain ⟨_, first, _⟩ := bind_eq_ok.mp loop
  exact ⟨_, first⟩

theorem settle_of_obligations
    (proof : LoopObligations aR aM cB hH kK cC HEAD LINES PENDING USER WIRE)
    (ops : Supplied aR aM cB hH kK cC) (path : Underway aR aM cB hH kK cC s did) :
    Returns (Http1.settle_loop aR aM cB hH kK cC s did) := by
  by_cases work : Working aR aM cB hH kK cC s
  case neg => exact settle_unless_working aR aM cB hH kK cC path work
  have finite := path.finite
  induction finite generalizing did with
  | intro s _ ih =>
    have reads := proof ops s did path work
    obtain ⟨⟨more, next⟩, turn⟩ := (advance_iff_read aR aM cB hH kK cC ops path work).mpr reads
    cases more
    case false => exact stopped aR aM cB hH kK cC turn did
    rw [advanced aR aM cB hH kK cC turn]
    have later := Underway.more path turn
    by_cases enabled : Working aR aM cB hH kK cC next
    · exact ih next turn later enabled
    · exact settle_unless_working aR aM cB hH kK cC later enabled

end Http1EngineReturns
