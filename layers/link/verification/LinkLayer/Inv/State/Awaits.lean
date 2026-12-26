import LinkLayer.Inv.State.Invariant

/-! # The link waits for an address test exactly when its record does

The code reads its own table (`awaitsTest`), the record its own addresses (`NdState.AwaitsTest`). -/

open Aeneas Aeneas.Std fictionet_layer_link

set_option autoImplicit false

namespace LinkLayerState

variable {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}

/-- An own table without a zero address answers zero exactly when no address of it is assigned. -/
theorem sourceIn_eq_zero {owned : List nd.Own} (used : ∀ o ∈ owned, o.address ≠ 0#u128) :
    sourceIn owned = 0#u128 ↔ ∀ o ∈ owned, isAssigned o = false := by
  unfold sourceIn
  cases found : owned.find? isAssigned with
  | none => simpa using List.find?_eq_none.mp found
  | some o =>
    have there := List.mem_of_find?_eq_some found
    exact iff_of_false (by simpa using used o there)
      fun none_ => by simpa [none_ o there] using List.find?_some found

/-- The code finds no address to send from exactly when the record has none assigned. -/
theorem StateInv.sourceIn_eq_zero_iff (inv : StateInv c s q) :
    sourceIn (s.nd.own.val.take s.nd.own_len.val) = 0#u128 ↔ ¬ ∃ a, q.nd.assigned a = true := by
  have used : ∀ o ∈ s.nd.own.val.take s.nd.own_len.val, o.address ≠ 0#u128 := by
    intro o member
    obtain ⟨i, inside, rfl⟩ := List.getElem_of_mem member
    have inside : i < s.nd.own_len.val := by simp at inside; omega
    exact (inv.own_nonzero i inside _ (by rw [← List.getElem?_take_of_lt inside]; exact List.getElem?_eq_getElem _)).1
  rw [sourceIn_eq_zero used]
  simp only [_root_.Link.Calls.NdState.assigned, inv.own_eq, List.any_eq_true, List.mem_filterMap, not_exists]
  refine ⟨fun none_ a oa ⟨⟨o, member, read⟩, holds⟩ => ?_, fun none_ o member => ?_⟩
  · have := none_ o member
    cases state : o.state <;> simp_all [isAssigned]
    subst read
    simp at holds
  · cases state : o.state <;> simp only [isAssigned, state]
    exact absurd ⟨⟨o, member, by rw [state]⟩, by simp⟩ (none_ (ip6Of o.address) _)

/-- The code tests an address exactly when the record has one tentative. -/
theorem StateInv.tests_iff (inv : StateInv c s q) :
    (∃ o ∈ s.nd.own.val.take s.nd.own_len.val, o.state = .Tentative) ↔ ∃ a, q.nd.tentative a = true := by
  simp only [_root_.Link.Calls.NdState.tentative, _root_.Link.Calls.NdState.test, inv.own_eq,
    List.findSome?_isSome_iff, List.mem_filterMap]
  refine ⟨fun ⟨o, member, state⟩ => ⟨ip6Of o.address, _, ⟨o, member, by rw [state]⟩, by simp⟩,
    fun ⟨a, oa, ⟨o, member, read⟩, holds⟩ => ⟨o, member, ?_⟩⟩
  cases state : o.state <;> simp only [state, Option.some.injEq, reduceCtorEq] at read
  · rfl
  · subst read
    simp at holds

theorem StateInv.awaitsTest_iff (inv : StateInv c s q) : awaitsTest s.nd ↔ q.nd.AwaitsTest :=
  and_congr inv.sourceIn_eq_zero_iff inv.tests_iff

/-- An address test that begins puts no solicitation forward. -/
theorem nsDueAt_le_of_test_begins {n n' : ArrayNd} {o : nd.Own} (tested : o.state = .Tentative)
    (own : n'.own.val.take n'.own_len.val = n.own.val.take n.own_len.val ++ [o])
    (retrans : n'.retrans_ms = n.retrans_ms) (spaced : When) : nsDueAt n spaced ≤ nsDueAt n' spaced := by
  by_cases waits : awaitsTest n
  · have : awaitsTest n' := by
      obtain ⟨none_, p, member, tests⟩ := waits
      unfold awaitsTest
      rw [own]
      exact ⟨by simpa [sourceIn, List.find?_append, isAssigned, tested] using none_, p, List.mem_append_left _ member, tests⟩
    rw [nsDueAt, nsDueAt, ite_eq_left waits, ite_eq_left this]
  · rw [nsDueAt_sends waits, ← retrans]
    exact activeAt_le_nsDueAt n' spaced

/-- An address test that begins puts no solicitation forward. -/
theorem nsDueAt_le_of_test_begins {n n' : ArrayNd} {o : nd.Own} (tested : o.state = .Tentative)
    (own : n'.own.val.take n'.own_len.val = n.own.val.take n.own_len.val ++ [o])
    (retrans : n'.retrans_ms = n.retrans_ms) (spaced : When) : nsDueAt n spaced ≤ nsDueAt n' spaced := by
  by_cases waits : awaitsTest n
  · have : awaitsTest n' := by
      obtain ⟨none_, p, member, tests⟩ := waits
      unfold awaitsTest
      rw [own]
      exact ⟨by simpa [sourceIn, List.find?_append, isAssigned, tested] using none_, p, List.mem_append_left _ member, tests⟩
    rw [nsDueAt, nsDueAt, ite_eq_left waits, ite_eq_left this]
  · rw [nsDueAt_sends waits, ← retrans]
    exact activeAt_le_nsDueAt n' spaced

/-- A link without a timer awaits no test: a test has a deadline. -/
theorem StateInv.sends_of_no_timer (inv : StateInv c s q) (idle : s.due = core.num.U64.MAX) : ¬ awaitsTest s.nd := by
  rintro ⟨-, o, member, tests⟩
  obtain ⟨i, within, there⟩ := List.getElem_of_mem member
  have inside : i < s.nd.own_len.val := by simp at within; omega
  have there : s.nd.own.val[i]? = some o := by
    rw [← List.getElem?_take_of_lt inside, List.getElem?_eq_getElem within, there]
  have facts := inv.own_dad_inv i inside o there tests
  have due := inv.due_bound.2.1 i inside o there tests
  have never : s.due.val = U64.max := by rw [idle]; exact u64_max_val
  have ends : ∃ n, o.deadline.val = activeAt n := by
    have most := facts.sent_le
    by_cases unsent : o.dad.sent.val = 0
    · exact ⟨_, (facts.unsent unsent).2⟩
    · exact ⟨_, (facts.sent_once (by omega)).2.2⟩
  obtain ⟨n, ends⟩ := ends
  have := u64_max_nat
  unfold activeAt at ends
  omega

end LinkLayerState
