module
public import Http1Engine.Effect.Rules.Slot
public import Http1Engine.Effect.Rules.Oldest
import all FictionetEngineHttp1.Groups.connection_Rules_remove_oldest
import all FictionetEngineHttp1.Groups.connection_Rules_slot
@[expose] public section

/-! # Effect lemma for `connection.Rules.remove_oldest` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (bind_eq_ok bind_tc_eq_ok itree_bind_eq_ok ok_eq_ok usub_ok)

namespace Http1EngineRules

set_option autoImplicit false

variable {P : Usize}

/-- Exact run relation of `connection.Rules.remove_oldest`. -/
inductive RemoveOldestRun (r r' : connection.Rules P) : Prop where
  | none (ho : connection.Rules.oldest r = ok none) (hr : r' = r)
  | some (info : connection.Info) (ho : connection.Rules.oldest r = ok (some info))
      (i : Usize) (hi : (if (core.option.Option.is_some info.error && (r.errors != 0#usize)) = true
        then r.errors - 1#usize else ok r.errors) = ok i)
      (i1 : Usize) (hi1 : (if ((!info.traits.idempotent) && (r.unrepeatable != 0#usize)) = true
        then r.unrepeatable - 1#usize else ok r.unrepeatable) = ok i1)
      (i2 : Usize) (hi2 : connection.Rules.slot { r with errors := i, unrepeatable := i1 } 1#usize = ok i2)
      (i3 : Usize) (hi3 : r.pending - 1#usize = ok i3)
      (hr : r' = { r with
        start := i2
        pending := i3
        first := core.num.U64.wrapping_add r.first 1#u64
        errors := i
        unrepeatable := i1 })

/-- Two-way effect lemma for `connection.Rules.remove_oldest`. -/
theorem remove_oldest_iff (r r' : connection.Rules P) :
    connection.Rules.remove_oldest r = ok r' ↔ RemoveOldestRun r r' := by
  unfold connection.Rules.remove_oldest
  constructor
  · intro h
    ok_simp h
    obtain ⟨o, ho, h⟩ := h
    cases o with
    | none => exact .none ho (ok_eq_ok.mp h).symm
    | some info =>
      ok_simp h
      obtain ⟨i, hi, h⟩ := h
      obtain ⟨i1, hi1, h⟩ := h
      obtain ⟨i2, hi2, h⟩ := h
      obtain ⟨i3, hi3, h⟩ := h
      obtain ⟨i4, hi4, h⟩ := h
      have hi4' : i4 = core.num.U64.wrapping_add r.first 1#u64 := (ok_eq_ok.mp hi4).symm
      subst hi4'
      exact .some info ho i hi i1 hi1 i2 hi2 i3 hi3 h.symm
  · intro h
    cases h with
    | none ho hr => rw [ho, Std.bind_ok, hr]
    | some info ho i hi i1 hi1 i2 hi2 i3 hi3 hr =>
      rw [ho]; simp only [bind_ok]; rw [hi]; simp only [bind_ok]
      have hnot : decide (¬info.traits.idempotent = true) = !info.traits.idempotent := by
        cases info.traits.idempotent <;> rfl
      rw [hnot, hi1]; simp only [bind_ok]; rw [hi2]; simp only [bind_ok]
      rw [hi3]; simp [lift, hr]

/-- What `remove_oldest` did when a request was pending. -/
structure Removed (r r' : connection.Rules P) (info : connection.Info) : Prop where
  row : rowAt r 0 = some info
  pend : r.pending.val ≠ 0
  start : r'.start.val = (r.start.val + 1) % P.val
  pending : r'.pending.val = r.pending.val - 1
  first : r'.first.val = (r.first.val + 1) % 2 ^ 64
  next : r'.next_number = r.next_number
  rows : r'.rows = r.rows
  errors : r'.errors.val =
    if info.error.isSome ∧ r.errors.val ≠ 0 then r.errors.val - 1 else r.errors.val
  unrepeatable : r'.unrepeatable.val =
    if info.traits.idempotent = false ∧ r.unrepeatable.val ≠ 0 then r.unrepeatable.val - 1
    else r.unrepeatable.val
  limit : r'.process_limit = r.process_limit
  stopReq : r'.stop_requests = r.stop_requests
  stopProc : r'.stop_processing = r.stop_processing
  gate : r'.recovery_gate = r.recovery_gate

theorem remove_oldest_ok (r r' : connection.Rules P) (h : connection.Rules.remove_oldest r = ok r') :
    (r' = r ∧ (r.pending.val = 0 ∨ P.val ≤ r.start.val)) ∨ ∃ info, Removed r r' info := by
  cases (remove_oldest_iff r r').mp h with
  | none ho hr =>
    rcases oldest_ok r none ho with ⟨-, hn⟩ | ⟨_, hold⟩
    · exact Or.inl ⟨hr, hn⟩
    · have := hold.eq_some; cases this
  | some info ho i hi i1 hi1 i2 hi2 i3 hi3 hr =>
    rcases oldest_ok r (some info) ho with ⟨hc, -⟩ | ⟨info', hold⟩
    · cases hc
    · have heq := Option.some.inj hold.eq_some; subst heq
      have hst_lt := hold.start_lt
      have hsl := slot_ok _ 1#usize i2 hst_lt (by simp; omega) hi2
      subst hr
      refine Or.inr ⟨info, {
        row := hold.row
        pend := hold.pend_ne
        start := by simpa using hsl.1
        pending := by simp [usub_ok hi3]
        first := by simp [u64_size']
        next := rfl, rows := rfl
        errors := by rw [cond_sub_ok _ _ _ hi]; split_ifs <;> simp_all
        unrepeatable := by rw [cond_sub_ok _ _ _ hi1]; split_ifs <;> simp_all
        limit := rfl, stopReq := rfl, stopProc := rfl, gate := rfl
      }⟩

theorem rowAt_removed {r r' : connection.Rules P} {info : connection.Info}
    (hr : Removed r r' info) (k : Nat) : rowAt r' k = rowAt r (k + 1) := by
  unfold rowAt
  rw [hr.rows, hr.start]
  congr 1
  rw [Nat.mod_add_mod]
  congr 1
  omega

/-- What `remove_oldest` did to the ring when a request was pending. -/
structure client_Removed (r r' : connection.Rules P) : Prop where
  rows : r'.rows = r.rows
  start : r'.start.val = (r.start.val + 1) % P.val
  pending : r'.pending.val = r.pending.val - 1
  first : r'.first.val = (r.first.val + 1) % 2 ^ 64
  next : r'.next_number = r.next_number
  unrep : ∃ x, r.rows.val[r.start.val]? = some x ∧ r'.unrepeatable.val =
    if x.traits.idempotent = false ∧ r.unrepeatable.val ≠ 0 then r.unrepeatable.val - 1
    else r.unrepeatable.val
  stop : r'.stop_requests = r.stop_requests
  gate : r'.recovery_gate = r.recovery_gate

theorem client_remove_oldest_ok {r r' : connection.Rules P} (hs : r.start.val < P.val)
    (hp : 0 < r.pending.val) (h : connection.Rules.remove_oldest r = ok r') : client_Removed r r' := by
  rcases remove_oldest_ok r r' h with ⟨-, hbad | hbad⟩ | ⟨info, hR⟩
  · omega
  · omega
  · have hrow := hR.row
    unfold rowAt at hrow
    rw [Nat.add_zero, Nat.mod_eq_of_lt hs] at hrow
    exact {
      rows := hR.rows, start := hR.start, pending := hR.pending, first := hR.first
      next := hR.next, unrep := ⟨info, hrow, hR.unrepeatable⟩
      stop := hR.stopReq, gate := hR.gate
    }

end Http1EngineRules
