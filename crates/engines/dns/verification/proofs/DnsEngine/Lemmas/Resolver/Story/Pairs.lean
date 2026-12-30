import FictionetEngineDns

/-! # Two lists in step

Of `List.Forall₂`: what stands at one place, and what is left when places go. -/

set_option autoImplicit false

namespace DnsResolver

variable {α β : Type} {R S : α → β → Prop} {xs : List α} {ys : List β}

theorem pairs_at (all : List.Forall₂ R xs ys) {k : Nat} {x : α} (at_ : xs[k]? = some x) :
    ∃ y, ys[k]? = some y ∧ R x y := by
  obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.1 at_
  have inside' : k < ys.length := all.length_eq ▸ inside
  exact ⟨_, List.getElem?_eq_getElem inside', all.get inside inside'⟩

theorem pairs_mem (all : List.Forall₂ R xs ys) {x : α} (mem : x ∈ xs) :
    ∃ y ∈ ys, R x y := by
  obtain ⟨k, at_⟩ := List.getElem?_of_mem mem
  obtain ⟨y, at_', fits⟩ := pairs_at all at_
  exact ⟨y, List.mem_of_getElem? at_', fits⟩

theorem pairs_last (all : List.Forall₂ R xs ys) {y : β} (at_ : ys.getLast? = some y) :
    ∃ x, xs.getLast? = some x ∧ R x y := by
  rw [List.getLast?_eq_getElem?] at at_
  obtain ⟨x, at_, fits⟩ := pairs_at all.flip at_
  exact ⟨x, by rwa [List.getLast?_eq_getElem?, all.length_eq], fits⟩

theorem pairs_imp (all : List.Forall₂ R xs ys) (imp : ∀ x, ∀ y ∈ ys, R x y → S x y) :
    List.Forall₂ S xs ys := by
  induction all with
  | nil => exact .nil
  | cons fits _ ih =>
    exact .cons (imp _ _ (by simp) fits) (ih fun x y mem => imp x y (List.mem_cons_of_mem _ mem))

theorem pairs_erase (all : List.Forall₂ R xs ys) (k : Nat) :
    List.Forall₂ R (xs.eraseIdx k) (ys.eraseIdx k) := by
  induction all generalizing k with
  | nil => exact .nil
  | cons fits rest ih =>
    cases k with
    | zero => exact rest
    | succ k => exact .cons fits (ih k)

/-- The second list filtered: of the first one is left what stood by the rest. -/
theorem pairs_filter (all : List.Forall₂ R xs ys) (stays : β → Bool) :
    ∃ xs', xs'.Sublist xs ∧ List.Forall₂ R xs' (ys.filter stays) ∧
      ∀ x ∈ xs, x ∈ xs' ∨ ∃ y ∈ ys, R x y ∧ stays y = false := by
  induction all with
  | nil => exact ⟨[], .slnil, .nil, by simp⟩
  | @cons x y xs ys fits _ ih =>
    obtain ⟨xs', sub, all, rest⟩ := ih
    have rest : ∀ x' ∈ xs, x' ∈ xs' ∨ ∃ y' ∈ y :: ys, R x' y' ∧ stays y' = false :=
      fun x' mem => (rest x' mem).imp_right
        fun ⟨y', mem, both⟩ => ⟨y', List.mem_cons_of_mem _ mem, both⟩
    cases keep : stays y with
    | true =>
      refine ⟨x :: xs', sub.cons_cons x, by simpa [keep] using ⟨fits, all⟩, fun x' mem => ?_⟩
      rcases List.mem_cons.1 mem with rfl | mem
      · simp
      · exact (rest x' mem).imp_left (List.mem_cons_of_mem _)
    | false =>
      refine ⟨xs', sub.cons x, by simpa [keep] using all, fun x' mem => ?_⟩
      rcases List.mem_cons.1 mem with rfl | mem
      · exact .inr ⟨y, by simp, fits, keep⟩
      · exact rest x' mem

end DnsResolver
