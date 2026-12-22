module
public import Http1Engine.Effect.Rules.Row
import all FictionetEngineHttp1.Groups.connection_Rules_request_sent
@[expose] public section

/-! # Effect lemma for `connection.Rules.request_sent` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (bind_eq_ok bind_tc_eq_ok itree_bind_eq_ok ok_eq_ok)

namespace Http1EngineRules

set_option autoImplicit false

variable {P : Usize}

/-- Exact run relation of `connection.Rules.request_sent`. -/
inductive RequestSentRun (r : connection.Rules P) (n : U64) (r' : connection.Rules P) : Prop where
  | missed (j : Usize) (hrow : connection.Rules.row r n = ok j) (hge : ¬ j < P) (hr : r' = r)
  | updated (j : Usize) (hrow : connection.Rules.row r n = ok j) (hlt : j < P)
      (x : connection.Info) (hx : r.rows.val[j.val]? = some x)
      (hr : r' = { r with rows := r.rows.set j { x with received := true } })

/-- Two-way effect lemma for `connection.Rules.request_sent`. -/
theorem request_sent_iff (r : connection.Rules P) (n : U64) (r' : connection.Rules P) :
    connection.Rules.request_sent r n = ok r' ↔ RequestSentRun r n r' := by
  unfold connection.Rules.request_sent
  constructor
  · intro h
    ok_simp h
    obtain ⟨j, hrow, h⟩ := h
    split at h
    · ok_simp h
      obtain ⟨x, h⟩ := h
      obtain ⟨back, hidx, h⟩ := h
      obtain ⟨hx, rfl⟩ := index_mut_ok r.rows j x back hidx
      exact .updated j hrow ‹_› x hx h.symm
    · exact .missed j hrow ‹_› (ok_eq_ok.mp h).symm
  · intro h
    cases h with
    | missed j hrow hge hr => rw [hrow, Std.bind_ok]; simp [hge, hr]
    | updated j hrow hlt x hx hr =>
      rw [hrow, Std.bind_ok]
      simp only [hlt, ↓reduceIte]
      rw [Http1EngineLengthBody.array_index_mut_usize_of_getElem? _ _ _ hx]
      simp [hr]

/-- `request_sent` marks one row's content sent, or does nothing. -/
theorem request_sent_ok {r r' : connection.Rules P} {n : U64}
    (h : connection.Rules.request_sent r n = ok r') :
    r' = r ∨ ∃ (j : Usize) (x : connection.Info), r.rows.val[j.val]? = some x ∧
      r' = { r with rows := Aeneas.Std.Array.set r.rows j { x with received := true } } := by
  cases (request_sent_iff r n r').mp h with
  | missed _ _ _ hr => exact Or.inl hr
  | updated j _ _ x hx hr => exact Or.inr ⟨j, x, hx, hr⟩

end Http1EngineRules
