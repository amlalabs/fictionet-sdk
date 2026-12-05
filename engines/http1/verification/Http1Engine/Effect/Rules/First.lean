module
public import FictionetEngineHttp1
@[expose] public section

/-! # Effect lemma for `connection.Rules.impl.first` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1

namespace Http1EngineRules

set_option autoImplicit false

theorem rules_first_eq {P : Usize} (r : connection.Rules P) :
    connection.Rules.impl.first r = ok r.first := rfl

end Http1EngineRules
