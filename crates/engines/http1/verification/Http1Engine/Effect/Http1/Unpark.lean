module
public import Http1Engine.Effect.Http1.Shared
import all FictionetEngineHttp1.Groups.rules_Http1_unpark
@[expose] public section

/-! # Effect lemma for `rules.Http1.unpark` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (Ok ok_eq_ok)

namespace Http1EngineRuns

set_option autoImplicit false

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Exact run relation of `rules.Http1.unpark`. -/
inductive UnparkRun (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop where
  | dec (hne : s.parked ≠ 0#usize) (i : Usize) (hsub : s.parked - 1#usize = ok i)
      (hs' : s' = { s with parked := i })
  | zero (hz : s.parked = 0#usize) (hs' : s' = s)

/-- Two-way effect lemma for `rules.Http1.unpark`. -/
theorem unpark_iff (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    rules.Http1.unpark aR aM cB hH kK cC s = ok s' ↔ UnparkRun s s' := by
  unfold rules.Http1.unpark
  constructor
  · intro h
    split at h
    · rename_i hne
      ok_simp h; obtain ⟨i, hsub, hs'⟩ := h
      exact .dec (by simpa using hne) i hsub hs'.symm
    · rename_i hz
      exact .zero (UScalar.eq_of_val_eq (by simpa using hz)) (ok_eq_ok.mp h).symm
  · intro h
    cases h with
    | dec hne i hsub hs' => simp [hne, hsub, hs']
    | zero hz hs' => simp [hz, hs']

theorem unpark_core (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Ok (rules.Http1.unpark aR aM cB hH kK cC s) fun s' => SameCore s s' ∧ s'.user = s.user := by
  intro s' h
  cases (unpark_iff aR aM cB hH kK cC s s').mp h with
  | dec _ _ _ hs' => subst hs'; exact ⟨SameCore.of_rfl, rfl⟩
  | zero _ hs' => subst hs'; exact ⟨SameCore.of_rfl, rfl⟩

end Http1EngineRuns
