module
public import FictionetEngineHttp1
import all FictionetEngineHttp1.Groups.connection_Info_is_last
@[expose] public section

/-! # Effect lemma for `connection.Info.is_last` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1

namespace Http1EngineRules

set_option autoImplicit false

/-- Nothing is sent behind this request before its final response. -/
def isLast (info : connection.Info) : Bool := !info.traits.idempotent || info.upgrade

/-- Exact equation for `connection.Info.is_last`. -/
theorem is_last_eq (info : connection.Info) :
    connection.Info.is_last info = ok (isLast info) := by
  unfold connection.Info.is_last isLast
  cases info.traits.idempotent <;> rfl

end Http1EngineRules
