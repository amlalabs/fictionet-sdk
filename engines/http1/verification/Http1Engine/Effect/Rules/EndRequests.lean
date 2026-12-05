module
public import FictionetEngineHttp1
@[expose] public section

/-! # Effect lemma for `connection.Rules.end_requests` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1

namespace Http1EngineRules

set_option autoImplicit false

theorem rules_end_requests_eq {P : Usize} (r : connection.Rules P) :
    connection.Rules.end_requests r = ok { r with stop_requests := true } := rfl

end Http1EngineRules
