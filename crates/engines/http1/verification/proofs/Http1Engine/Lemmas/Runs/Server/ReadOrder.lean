import Http1Engine.Lemmas.Runs.Common

/-! # Only the newest request may still be receiving its body -/

open Aeneas Aeneas.Std Result fictionet_engine_http1 Http1Spec
open Http1EngineRules

set_option autoImplicit false

namespace Http1EngineRuns

variable {P : Usize} {r r' : connection.Rules P} {d d' : Read}

/-- A server cannot start reading another head or pause after CONNECT
until it has received the full body of every pending request. -/
def ReadOrder (r : connection.Rules P) (d : Read) : Prop :=
  ∀ k < r.pending.val, ∀ info, rowAt r k = some info → info.received = false →
    k + 1 = r.pending.val ∧ d ≠ .Head ∧ d ≠ .Paused

namespace ReadOrder

theorem waiting (order : ReadOrder r d) (head : d ≠ .Head → d ≠ .Paused →
    d' ≠ .Head ∧ d' ≠ .Paused) : ReadOrder r d' := by
  intro k hk row atRow inc
  obtain ⟨last, one, two⟩ := order k hk row atRow inc
  exact ⟨last, head one two⟩

theorem update (order : ReadOrder r d) {i : Nat} {before after : connection.Info}
    (cap : r.pending.val ≤ P.val) (pending : r'.pending = r.pending)
    (old : rowAt r i = some before)
    (rows : ∀ k < P.val, rowAt r' k = if k = i then some after else rowAt r k)
    (kept : after.received = before.received) : ReadOrder r' d := by
  intro k hk row atRow inc
  rw [pending] at hk ⊢
  rw [rows k (by omega)] at atRow
  split at atRow
  next eq =>
    cases atRow
    exact order k hk before (eq ▸ old) (kept.symm.trans inc)
  · exact order k hk row atRow inc

theorem insert (order : ReadOrder r .Head) {o : Option U64} {row : connection.Info}
    (start : r.start.val < P.val) (cap : r.pending.val ≤ P.val)
    (run : connection.Rules.receive_request r row = ok (o, r'))
    (body : row.received = false → d' ≠ .Head ∧ d' ≠ .Paused) : ReadOrder r' d' := by
  rcases receive_request_ok r row (o, r') start cap run with ⟨-, eq⟩ | ⟨tmp, add⟩
  · dsimp only at eq
    subst eq
    exact order.waiting fun no => absurd rfl no
  intro k hk info atRow inc
  have len : r'.pending.val = r.pending.val + 1 := by rw [add.pending, add.inserted.pending]
  have lookup : rowAt tmp k = some info := by
    unfold rowAt at atRow ⊢
    rw [← add.rows, ← add.start]
    exact atRow
  have rows := add.inserted.rows k (by have := add.inserted.room; omega)
  rw [lookup] at rows
  split at rows
  · cases rows
    exact ⟨by omega, body inc⟩
  · exact absurd rfl (order k (by omega) info rows.symm inc).2.1

theorem finish {ch log} {n : U64} (order : ReadOrder r d) (inv : RulesInv ch r log)
    (active : r.stop_processing = false) (num : n.val = (recvCount log - 1) % 2 ^ 64)
    (run : connection.Rules.content_end r n = ok r') : ReadOrder r' d' := by
  have live := (inv.opened active).2.2
  have count := live.count
  intro k hk info atRow inc
  refine (content_end_ok r n r' inv.start inv.pend run).elim ?_ ?_
  · rintro ⟨rfl, miss⟩
    have last := (order k hk info atRow inc).1
    have := offOf_eq live n k hk (by rw [num]; congr 1; omega)
    omega
  · rintro ⟨_, _, set⟩
    have len : r'.pending = r.pending := by rw [set.state]
    rw [len] at hk
    rw [set.rows_eq k (lt_of_lt_of_le hk inv.pend)] at atRow
    split at atRow
    · cases atRow; cases inc
    next ne =>
      have last := (order k hk info atRow inc).1
      exact absurd (offOf_eq live n k hk (by rw [num]; congr 1; omega)).symm ne

theorem interim (order : ReadOrder r d) {st close} (start : r.start.val < P.val)
    (cap : r.pending.val ≤ P.val) (pos : r.pending.val ≠ 0)
    (run : connection.Rules.interim_sent r st close = ok r') : ReadOrder r' d := by
  refine (interim_sent_ok r st close r' start pos run).elim ?_ ?_
  · rintro ⟨-, rfl⟩
    exact order
  · intro updated
    obtain ⟨_, _, hp⟩ := updated.2
    exact order.update cap (by rw [hp.state]) hp.row hp.rows_eq rfl

end ReadOrder
end Http1EngineRuns
