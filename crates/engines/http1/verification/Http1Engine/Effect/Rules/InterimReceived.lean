module
public import FictionetEngineHttp1
import all FictionetEngineHttp1.Groups.connection_Rules_interim_received
@[expose] public section

/-! # Effect lemma for `connection.Rules.interim_received` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1

namespace Http1EngineRules

set_option autoImplicit false

theorem rules_interim_received_eq {P : Usize} (r : connection.Rules P) (stops : Bool) :
    connection.Rules.interim_received r stops =
      ok { r with stop_requests := (r.stop_requests || stops) } := by rfl

end Http1EngineRules
