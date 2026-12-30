module
public import FictionetEngineHttp1.Groups.connection_Rules_is_pending
import all FictionetEngineHttp1.Groups.connection_Rules_is_pending
@[expose] public section

open Aeneas Aeneas.Std Result fictionet_engine_http1

namespace Http1EngineRules

theorem is_pending_returns {P : Usize} (r : connection.Rules P) (n : U64) :
    ∃ pending, r.is_pending n = ok pending := by
  unfold connection.Rules.is_pending
  simp only [lift, bind_ok]
  exact ⟨_, rfl⟩

end Http1EngineRules
