import DnsEngine.Effect.Lib.Search

/-! # Loops over the rows of one section -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace DnsResolver

/-- The rows of a section, between those of other sections, are at the places from its first. -/
theorem row_at {α β : Type} {R : α → β → Prop} {records front rows back : List α} {xs : List β}
    (table : records = front ++ rows ++ back) (tells : List.Forall₂ R rows xs) {k : Nat} {x : β}
    (at_ : xs[k]? = some x) : ∃ row, records[front.length + k]? = some row ∧ R row x := by
  obtain ⟨below, rfl⟩ := List.getElem?_eq_some_iff.1 at_
  have inside : k < rows.length := tells.length_eq ▸ below
  refine ⟨rows[k], ?_, tells.get inside below⟩
  rw [table, List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left inside, List.getElem?_eq_getElem inside]

/-- A loop over the places from `first` to `last`, one for each member of `xs`: what each turn
keeps for the members so far holds at the end for all. -/
theorem over_rows {α σ : Type} {xs : List α} {Inv : List α → σ → Prop}
    {loop : σ → Usize → Result σ} {first last : Usize} (length : last.val = first.val + xs.length)
    (turn : ∀ k a s (i : Usize), xs[k]? = some a → i.val = first.val + k → i.val < last.val →
      Inv (xs.take k) s →
        ∃ s', Inv (xs.take k ++ [a]) s' ∧ loop s i = (do let next ← i + 1#usize; loop s' next))
    (stop : ∀ s (i : Usize), last.val ≤ i.val → loop s i = ok s) {s : σ} (start : Inv [] s) :
    ∃ s', loop s first = ok s' ∧ Inv xs s' := by
  suffices ∀ rest k s (i : Usize), k + rest = xs.length → i.val = first.val + k →
      Inv (xs.take k) s → ∃ s', loop s i = ok s' ∧ Inv xs s' from
    this xs.length 0 s first (Nat.zero_add _) rfl start
  intro rest
  induction rest with
  | zero =>
    intro k s i all at_ inv
    exact ⟨s, stop s i (by omega), by rwa [List.take_of_length_le (by omega)] at inv⟩
  | succ rest ih =>
    intro k s i all at_ inv
    have below : k < xs.length := by omega
    obtain ⟨s', inv, run⟩ := turn k _ s i (List.getElem?_eq_getElem below) at_ (by omega) inv
    obtain ⟨next, step, isNext⟩ := Loop.loopIndex_next i last (by omega)
    rw [run, step, bind_ok]
    exact ih (k + 1) s' next (by omega) (by omega) (by rwa [List.take_succ_eq_append_getElem below])

end DnsResolver
