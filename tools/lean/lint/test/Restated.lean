import Library

/-! A theorem that states what a shared lemma (`Library.ok_of_spec`) states,
under other names for its variables and a universe of its own: this file
must fail to build. A theorem with another statement is fine. -/

open Aeneas Aeneas.Std Result

private theorem copy_ok_of_spec {β : Type _} {r : Result β} {Q : β → Prop} (hq : r ⦃ x => Q x ⦄) :
    ∃ w, r = ok w ∧ Q w := by
  cases r <;> simp_all
-- error: fragile proof (restated): copy_ok_of_spec states what Library.ok_of_spec (Library) states; delete it and use Library.ok_of_spec

theorem ok_of_spec_value {β : Type} {r : Result β} {Q : β → Prop} (hq : r ⦃ Q ⦄) :
    ∃ w, r = ok w := by
  obtain ⟨w, hw, _⟩ := Library.ok_of_spec hq
  exact ⟨w, hw⟩
