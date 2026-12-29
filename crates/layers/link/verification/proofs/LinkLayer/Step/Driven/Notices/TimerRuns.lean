import LinkLayer.Inv.State.Awaits
import LinkLayer.Step.Driven.Notices.Count

/-! # Before Link's timer no entry's timer runs out

Link's timer is set to the first time an entry of the Neighbor Cache has something to do. An entry that is owed a
solicitation waits for the time its solicitations are spaced from, and that is no later than the start of its own timer. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState

set_option autoImplicit false

namespace LinkDriven

variable {lm : _root_.Link.Calls.LinkMemory}

variable {c : _root_.Link.Calls.Config} {s : lm.State} {q : _root_.Link.Calls.State} {row : nd.Neighbour6}

theorem not_awaitsTest (source : noSource s.nd = false) : ¬ awaitsTest s.nd :=
  fun waits => of_decide_eq_false source waits.1

/-- The solicitations of an entry that is owed one are spaced from less than RetransTimer before. -/
theorem spaced_lately (inv : StateInv c s q) (sends : ¬ awaitsTest s.nd) {t : Nat} (rests : s.due.val = U64.max ∨ t < s.due.val)
    (member : row ∈ s.nd.cache.val) (some_ : row.address ≠ 0#u128) (asks : row.want_ns ≠ .Nothing) :
    ∃ w : U64, row.ns_spaced_from = .At w ∧ t < w.val + s.nd.retrans_ms.val := by
  have bound := (inv.due_bound.2.2.1 row member some_).2 asks
  rw [nsDueAt_sends sends] at bound
  have due : t < activeAt _ := (rests.resolve_left fun never => by
    have : 0 < U64.max := by simp [U64.max, U64.numBits]
    unfold activeAt at bound
    omega).trans_le bound
  cases spaced : row.ns_spaced_from with
  | Never => simp [spaced, whenReady, activeAt] at due
  | At w =>
    rw [spaced] at due
    exact ⟨w, rfl, due.trans_le ((activeAt_le _).trans (Nat.min_le_right _ _))⟩

/-- Before Link's timer an entry's timer runs, where the host has an address to send from. -/
theorem timer_runs (inv : StateInv c s q) (source : noSource s.nd = false) {t : U64} (early : t.val < s.due.val)
    (member : row ∈ s.nd.cache.val) (some_ : row.address ≠ 0#u128) (live : row.failed = false) :
    ranOut s.nd t row = false := by
  have fields := inv.cache_fields row member some_
  have due := early.trans_le (inv.due_bound.2.2.1 row member some_).1
  rw [fields.deadline_eq live] at due
  have asked (asks : row.want_ns ≠ .Nothing) : t.val < row.since.val + s.nd.retrans_ms.val := by
    obtain ⟨w, spaced, lately⟩ := spaced_lately inv (not_awaitsTest source) (.inr early) member some_ asks
    exact lately.trans_le (Nat.add_le_add_right (inv.cache_spaced_le_since row member some_ w spaced) _)
  unfold cacheDeadline at due
  unfold ranOut lasts
  cases reach : row.entry.reach <;> cases wants : row.want_ns <;>
    simp only [reach, wants, activeAt, ne_eq, reduceCtorEq, not_false_eq_true, forall_const, Option.any_some, Option.any_none,
      decide_eq_false_iff_not, not_le, LinkEffect.delay_first_probe_time_ms_eq] at due asked ⊢ <;> first | omega | (simp; omega)

end LinkDriven
