module
public import FictionetEngineHttp1
import all FictionetEngineHttp1.Groups.connection_Rules_impl_pending
@[expose] public section

/-! # Effect lemma for `connection.Rules.impl.pending` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1

namespace Http1EngineRules

set_option autoImplicit false

theorem rules_pending_eq {P : Usize} (r : connection.Rules P) :
    connection.Rules.impl.pending r = ok r.pending := by rfl

end Http1EngineRules
