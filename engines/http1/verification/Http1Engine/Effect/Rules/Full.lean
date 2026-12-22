module
public import FictionetEngineHttp1
public import Http1Engine.Effect.Core.Result
import all FictionetEngineHttp1.Groups.connection_Rules_full
@[expose] public section

/-! # Effect lemma for `connection.Rules.full` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (ok_eq_ok)

namespace Http1EngineRules

set_option autoImplicit false

theorem rules_full_eq {P : Usize} (r : connection.Rules P) :
    connection.Rules.full r = ok (decide (r.pending ≥ P)) := by rfl

end Http1EngineRules

namespace Http1EngineRuns

set_option autoImplicit false

/-- `connection.Rules.full r = ok false` implies `r.pending < P` (given `pending ≤ P`). -/
theorem rules_full_false_lt {P : Usize} (r : connection.Rules P) (_hpP : r.pending.val ≤ P.val)
    (h : connection.Rules.full r = ok false) : r.pending.val < P.val := by
  rw [Http1EngineRules.rules_full_eq, ok_eq_ok] at h
  simp [ge_iff_le, UScalar.le_equiv] at h; omega

end Http1EngineRuns
