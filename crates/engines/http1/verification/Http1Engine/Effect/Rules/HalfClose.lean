module
public import FictionetEngineHttp1
import all FictionetEngineHttp1.Groups.connection_Rules_half_close
@[expose] public section

/-! # Effect lemma for `connection.Rules.half_close` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1

namespace Http1EngineRules

set_option autoImplicit false

theorem rules_half_close_eq {P : Usize} (r : connection.Rules P) :
    connection.Rules.half_close r =
      ok { r with stop_requests := true, stop_processing := true } := by rfl

end Http1EngineRules
