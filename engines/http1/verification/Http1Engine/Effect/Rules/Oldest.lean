module
public import Http1Engine.Effect.Rules.Shared
import all FictionetEngineHttp1.Groups.connection_Rules_oldest
@[expose] public section

/-! # Effect lemma for `connection.Rules.oldest` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (bind_eq_ok bind_tc_eq_ok itree_bind_eq_ok ok_eq_ok)

namespace Http1EngineRules

set_option autoImplicit false

variable {P : Usize}

/-- Exact run relation of `connection.Rules.oldest`. -/
inductive OldestRun (r : connection.Rules P) (o : Option connection.Info) : Prop where
  | empty (hp : r.pending = 0#usize) (ho : o = none)
  | badStart (hp : r.pending ≠ 0#usize) (hst : r.start ≥ P) (ho : o = none)
  | some (hp : r.pending ≠ 0#usize) (hst : ¬ r.start ≥ P) (info : connection.Info)
      (hrow : r.rows.val[r.start.val]? = some info) (ho : o = some info)

/-- Two-way effect lemma for `connection.Rules.oldest`. -/
theorem oldest_iff (r : connection.Rules P) (o : Option connection.Info) :
    connection.Rules.oldest r = ok o ↔ OldestRun r o := by
  unfold connection.Rules.oldest
  constructor
  · intro h
    split at h
    · exact .empty ‹_› (ok_eq_ok.mp h).symm
    · split at h
      · exact .badStart ‹_› ‹_› (ok_eq_ok.mp h).symm
      · ok_simp h
        obtain ⟨x, hx, h⟩ := h
        exact .some ‹_› ‹_› x (index_ok _ _ _ hx) h.symm
  · intro h
    cases h with
    | empty hp ho => simp [hp, ho]
    | badStart hp hst ho => simp [hp, hst, ho]
    | some hp hst info hrow ho =>
      simp only [hp, ↓reduceIte, hst, Http1EngineLengthBody.array_index_usize_of_getElem? _ _ _ hrow,
        bind_ok, ho]

/-- Postcondition when `connection.Rules.oldest` returns a row. -/
structure OldestSome (r : connection.Rules P) (o : Option connection.Info)
    (info : connection.Info) : Prop where
  eq_some : o = some info
  pend_ne : r.pending.val ≠ 0
  start_lt : r.start.val < P.val
  row : rowAt r 0 = some info

theorem oldest_ok (r : connection.Rules P) (o : Option connection.Info)
    (h : connection.Rules.oldest r = ok o) :
    (o = none ∧ (r.pending.val = 0 ∨ P.val ≤ r.start.val)) ∨
      ∃ info, OldestSome r o info := by
  cases (oldest_iff r o).mp h with
  | empty hp ho => exact Or.inl ⟨ho, Or.inl (by simpa using congrArg UScalar.val hp)⟩
  | badStart _ hst ho => exact Or.inl ⟨ho, Or.inr ((UScalar.le_equiv _ _).mp hst)⟩
  | some hp hst info hrow ho =>
    have hne : r.pending.val ≠ 0 := fun h0 => hp (UScalar.eq_of_val_eq (by simpa using h0))
    have hlt : r.start.val < P.val := by have := (UScalar.le_equiv _ _).not.mp hst; omega
    exact Or.inr ⟨info, {
      eq_some := ho
      pend_ne := hne
      start_lt := hlt
      row := by unfold rowAt; rw [Nat.add_zero, Nat.mod_eq_of_lt hlt]; exact hrow
    }⟩

theorem oldest_of_rowAt (r : connection.Rules P) (info : connection.Info)
    (hpn : r.pending.val ≠ 0) (hst : r.start.val < P.val)
    (hrow0 : rowAt r 0 = some info) :
    connection.Rules.oldest r = ok (some info) := by
  apply (oldest_iff r (some info)).mpr
  refine .some (fun e => hpn (by simp [e])) (fun e => by have := (UScalar.le_equiv _ _).mp e; omega)
    info ?_ rfl
  unfold rowAt at hrow0
  rw [Nat.add_zero, Nat.mod_eq_of_lt hst] at hrow0
  exact hrow0

/-- `oldest`: the row at `start` when a request is pending. -/
theorem client_oldest_ok {r : connection.Rules P} {o : Option connection.Info} (hs : r.start.val < P.val)
    (hp : 0 < r.pending.val) (h : connection.Rules.oldest r = ok o) :
    ∃ x, r.rows.val[r.start.val]? = some x ∧ o = some x := by
  rcases oldest_ok r o h with ⟨-, hbad | hbad⟩ | ⟨info, hold⟩
  · omega
  · omega
  · have hrow := hold.row
    unfold rowAt at hrow
    rw [Nat.add_zero, Nat.mod_eq_of_lt hs] at hrow
    exact ⟨info, hrow, hold.eq_some⟩

end Http1EngineRules

namespace Http1EngineRuns

set_option autoImplicit false

theorem oldest_of_rowAt {P : Usize} (r : connection.Rules P) (info : connection.Info)
    (hpn : r.pending.val ≠ 0) (hst : r.start.val < P.val)
    (hrow0 : Http1EngineRules.rowAt r 0 = some info) :
    connection.Rules.oldest r = ok (some info) :=
  Http1EngineRules.oldest_of_rowAt r info hpn hst hrow0

end Http1EngineRuns
