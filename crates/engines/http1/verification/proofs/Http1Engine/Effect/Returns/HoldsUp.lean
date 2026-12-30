import Http1Engine.PublicReturns

open Aeneas Aeneas.Std Result fictionet_engine_http1

set_option autoImplicit false

namespace Http1EngineReturns

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

variable (s : Http1 B H K C HEAD LINES PENDING USER WIRE)

theorem holds_up_returns : Returns (rules.Http1.holds_up aR aM cB hH kK cC s) :=
  by
    simp only [rules.Http1.holds_up, fictionet_core.queue.Queue.is_empty, bind_ok]
    exact ⟨_, rfl⟩

end Http1EngineReturns
