module
public import FictionetEngineHttp1
import all FictionetEngineHttp1.Groups.connection_Rules_impl_stop_requests
@[expose] public section

/-! # Effect lemma for `connection.Rules.impl.stop_requests` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1

namespace Http1EngineRules

set_option autoImplicit false

theorem rules_stop_requests_eq {P : Usize} (r : connection.Rules P) :
    connection.Rules.impl.stop_requests r = ok r.stop_requests := by rfl

end Http1EngineRules
