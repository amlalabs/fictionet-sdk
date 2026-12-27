module
public import Http1Engine.Effect.Http1.HalfClose
public import Http1Engine.Effect.Http1.FinishClosure
import all FictionetEngineHttp1.Groups.rules_Http1_finish_server
@[expose] public section

/-! # Effect lemma for `rules.Http1.finish_server` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (ok_eq_ok)

namespace Http1EngineRuns

set_option autoImplicit false

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Two-way effect lemma for `rules.Http1.finish_server`. -/
theorem finish_server_iff (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    rules.Http1.finish_server aR aM cB hH kK cC s = ok s' ↔
      ∃ s2, rules.Http1.half_close aR aM cB hH kK cC s = ok s2 ∧
        rules.Http1.finish_closure aR aM cB hH kK cC s2 false = ok s' := by
  unfold rules.Http1.finish_server
  constructor
  · intro h; ok_simp h; exact h
  · rintro ⟨s2, hhc, hfc⟩; rw [hhc, Std.bind_ok, hfc]

theorem finish_server_effect (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (h : rules.Http1.finish_server aR aM cB hH kK cC s = ok s') :
    ∃ s2, rules.Http1.half_close aR aM cB hH kK cC s = ok s2 ∧
      rules.Http1.finish_closure aR aM cB hH kK cC s2 false = ok s' :=
  (finish_server_iff aR aM cB hH kK cC s s').mp h

end Http1EngineRuns
