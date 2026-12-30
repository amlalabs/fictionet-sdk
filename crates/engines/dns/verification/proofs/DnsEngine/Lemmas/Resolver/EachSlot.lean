import DnsEngine.Record.Resolver.Held

/-! # What changes between the slots before and after -/

open Aeneas Aeneas.Std

set_option autoImplicit false

namespace DnsResolver

variable {held held' : Usize → Option Held} {x x' : Held}

theorem EachSlot.refl {Changed : Held → Held → Prop} (refl : ∀ x, Changed x x) :
    EachSlot held held Changed := fun slot => by
  cases held slot with
  | none => rfl
  | some x => exact ⟨x, rfl, refl x⟩

theorem EachSlot.back {Changed : Held → Held → Prop} (each : EachSlot held held' Changed)
    {slot : Usize} (at_ : held' slot = some x') : ∃ x, held slot = some x ∧ Changed x x' := by
  have here := each slot
  cases was : held slot with
  | none => simp only [was, at_] at here; cases here
  | some x =>
    simp only [was, at_, Option.some.injEq] at here
    obtain ⟨_, rfl, changed⟩ := here
    exact ⟨x, rfl, changed⟩

theorem EachSlot.at {Changed : Held → Held → Prop} (each : EachSlot held held' Changed)
    {slot : Usize} (at_ : held slot = some x) : ∃ x', held' slot = some x' ∧ Changed x x' := by
  simpa only [at_] using each slot

theorem EachSlot.imp {One Two : Held → Held → Prop} (each : EachSlot held held' One)
    (imp : ∀ slot x x', held slot = some x → One x x' → Two x x') : EachSlot held held' Two :=
  fun slot => by
    have here := each slot
    cases was : held slot with
    | none => simpa only [was] using here
    | some x =>
      simp only [was] at here
      exact here.imp fun x' both => ⟨both.1, imp slot x x' was both.2⟩

/-- Only one slot changes. -/
theorem EachSlot.only {Changed : Held → Held → Prop} {slot : Usize} (was : held slot = some x)
    (alone : held' slot = some x' ∧ ∀ other, other ≠ slot → held' other = held other)
    (here : Changed x x') (others : ∀ other y, other ≠ slot → held other = some y → Changed y y) :
    EachSlot held held' Changed := fun other => by
  by_cases same : other = slot
  · subst same
    simp only [was]
    exact ⟨x', alone.1, here⟩
  · cases at_ : held other with
    | none => exact (alone.2 other same).trans at_
    | some y => exact ⟨y, (alone.2 other same).trans at_, others other y same at_⟩

end DnsResolver
