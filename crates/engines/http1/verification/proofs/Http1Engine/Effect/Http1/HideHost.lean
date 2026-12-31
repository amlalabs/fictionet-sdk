module
public import Http1Engine.Effect.Http1.Shared
import all FictionetEngineHttp1.Groups.rules_Http1_hide_host_loop
@[expose] public section

/-! # Effect lemma for `rules.Http1.hide_host` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (Ok ok_eq_ok bind_eq_ok)

namespace Http1EngineRuns

set_option autoImplicit false

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- `hide_host` changes only which line is hidden. -/
theorem hide_host_kept {s next : Http1 B H K C HEAD LINES PENDING USER WIRE} {absolute : Bool}
    (run : rules.Http1.hide_host aR aM cB hH kK cC s absolute = ok next) :
    ∃ hidden, next = { s with hidden_field := hidden } := by
  unfold rules.Http1.hide_host at run
  split at run
  · obtain ⟨hidden, _, same⟩ := bind_eq_ok.mp run
    exact ⟨hidden, (ok_eq_ok.mp same).symm⟩
  · exact ⟨none, (ok_eq_ok.mp run).symm⟩

/-- `hide_host` keeps all core fields and `user`. -/
theorem hide_host_core (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (absolute : Bool) :
    Ok (rules.Http1.hide_host aR aM cB hH kK cC s absolute) fun s' =>
      SameCore s s' ∧ s'.user = s.user := by
  intro s' run
  obtain ⟨_, rfl⟩ := hide_host_kept aR aM cB hH kK cC run
  exact ⟨SameCore.of_rfl, rfl⟩

end Http1EngineRuns
