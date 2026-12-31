import LayerJoin.Pair.Merge
import StackProofs.Lemmas.RefusedSends

/-! # The answers on both sides of a pair

What crossed a pair is a merge of what crossed each of its two layers. That each of the three lists is `Answered`
does not follow from the two or from the one, so it is kept of all three. -/

open Aeneas Aeneas.Std Result fictionet_core Machines Machines.Calls

set_option autoImplicit false

namespace StackAccept

variable {Bl Ab Rq Ur Rd Rf Q A N Ab' Rq' Ur' Rf' Q' A' Ab₁ Rq₁ Ur₁ Q₁ A₁ Ab₂ Rq₂ Ur₂ Q₂ A₂ : Type}

section Lift

variable {fa : Ab → Ab'} {fr : Rq → Rq'} {fu : Ur → Ur'} {ff : Rf → Rf'} {fq : Q → Q'} {fx : A → A'}
  {a : List (Ev Bl Ab Rq Ur Rd Rf Q A N)}

private theorem unsent_lift {why : N} :
    .unsent why ∈ a.map (Ev.lift (Bl := Bl) (Rd := Rd) (N := N) fa fr fu ff fq fx) ↔ .unsent why ∈ a := by
  constructor
  · rintro here
    obtain ⟨e, there, is⟩ := List.mem_map.mp here
    cases e <;> cases is
    exact there
  · exact fun here => List.mem_map.mpr ⟨_, here, rfl⟩

private theorem request_lift {rq : Rd} :
    .down (.request rq) ∈ a.map (Ev.lift (Bl := Bl) (Rd := Rd) (N := N) fa fr fu ff fq fx) ↔
      .down (.request rq) ∈ a := by
  constructor
  · rintro here
    obtain ⟨e, there, is⟩ := List.mem_map.mp here
    cases e <;> try cases is
    rename_i item
    cases item <;> cases is
    exact there
  · exact fun here => List.mem_map.mpr ⟨_, here, rfl⟩

end Lift

variable {num : layer.Routed Bl} {n₁ n₂ : U8}
  {H : List (Ev Bl (layer.Either Ab₁ Ab₂) (layer.Either Rq₁ Rq₂) (layer.Either Ur₁ Ur₂) Rd (layer.PairRefusal Bl Rf)
    (layer.Either Q₁ Q₂) (layer.Either A₁ A₂) N)}
  {h₁ : List (Ev Bl Ab₁ Rq₁ Ur₁ Rd Rf Q₁ A₁ N)} {h₂ : List (Ev Bl Ab₂ Rq₂ Ur₂ Rd Rf Q₂ A₂ N)}

/-- Where the pair asked nothing, neither side did, so nothing was refused. -/
theorem Answered.of_merge (merged : Merge num n₁ n₂ H h₁ h₂) (first : Answered h₁) (second : Answered h₂)
    (none_ : ∀ rq, .down (.request rq) ∉ H) : Answered H := by
  have sides : (∀ rq, .down (.request rq) ∈ H ↔ .down (.request rq) ∈ h₁ ∨ .down (.request rq) ∈ h₂) ∧
      ∀ why, .unsent why ∈ H ↔ .unsent why ∈ h₁ ∨ .unsent why ∈ h₂ := by
    clear first second none_
    induction merged <;> simp_all [unsent_lift, request_lift, or_assoc, or_comm, or_left_comm]
  refine .of_none none_ fun why here => ?_
  rcases (sides.2 why).mp here with there | there
  · obtain ⟨rq, there⟩ := first.asked why there
    exact none_ rq ((sides.1 rq).mpr (.inl there))
  · obtain ⟨rq, there⟩ := second.asked why there
    exact none_ rq ((sides.1 rq).mpr (.inr there))

/-- What crossed the pair is `Answered`, and so is what crossed each layer. What came back to the pair came back to the layer
that had asked. -/
structure SidesAnswered (H : List (Ev Bl (layer.Either Ab₁ Ab₂) (layer.Either Rq₁ Rq₂) (layer.Either Ur₁ Ur₂) Rd
    (layer.PairRefusal Bl Rf) (layer.Either Q₁ Q₂) (layer.Either A₁ A₂) N))
    (h₁ : List (Ev Bl Ab₁ Rq₁ Ur₁ Rd Rf Q₁ A₁ N)) (h₂ : List (Ev Bl Ab₂ Rq₂ Ur₂ Rd Rf Q₂ A₂ N)) : Prop where
  pair : Answered H
  first : Answered h₁
  second : Answered h₂
  back : Interleave (refusedSends H) (refusedSends h₁) (refusedSends h₂)

theorem SidesAnswered.append {H' h₁' h₂'} (before : SidesAnswered H h₁ h₂) (after : SidesAnswered H' h₁' h₂') :
    SidesAnswered (H ++ H') (h₁ ++ h₁') (h₂ ++ h₂') where
  pair := before.pair.append after.pair
  first := before.first.append after.first
  second := before.second.append after.second
  back := by
    rw [before.pair.refusedSends_append after.pair, before.first.refusedSends_append after.first,
      before.second.refusedSends_append after.second]
    exact before.back.append after.back

private theorem of_lift {fa : Ab → Ab'} {fr : Rq → Rq'} {fu : Ur → Ur'} {ff : Rf → Rf'} {fq : Q → Q'} {fx : A → A'}
    {a : List (Ev Bl Ab Rq Ur Rd Rf Q A N)}
    (silent : came (a.map (Ev.lift (Bl := Bl) (Rd := Rd) (N := N) fa fr fu ff fq fx)) = [] ∧
      downs (a.map (Ev.lift (Bl := Bl) (Rd := Rd) (N := N) fa fr fu ff fq fx)) = []) :
    (∀ rq, .down (.request rq) ∉ a) ∧ ∀ why, .unsent why ∉ a := by
  refine ⟨fun rq here => ?_, fun why here => ?_⟩
  · have : Item.request rq ∈ downs (a.map (Ev.lift (Bl := Bl) (Rd := Rd) (N := N) fa fr fu ff fq fx)) :=
      List.mem_filterMap.mpr ⟨_, request_lift.mpr here, rfl⟩
    simp [silent.2] at this
  · have : .never why ∈ came (a.map (Ev.lift (Bl := Bl) (Rd := Rd) (N := N) fa fr fu ff fq fx)) :=
      mem_came_never.mpr (unsent_lift.mpr here)
    simp [silent.1] at this

/-- The first layer went on and passed nothing below it. -/
theorem SidesAnswered.on_first {fa fr fu ff fq fx} {items : List (Ev Bl Ab₁ Rq₁ Ur₁ Rd Rf Q₁ A₁ N)}
    (before : SidesAnswered H h₁ h₂)
    (silent : came (items.map (Ev.lift (Bl := Bl) (Rd := Rd) (N := N) fa fr fu ff fq fx)) = [] ∧
      downs (items.map (Ev.lift (Bl := Bl) (Rd := Rd) (N := N) fa fr fu ff fq fx)) = []) :
    SidesAnswered (H ++ items.map (Ev.lift (Bl := Bl) (Rd := Rd) (N := N) fa fr fu ff fq fx)) (h₁ ++ items) h₂ :=
  have ⟨asked, refused⟩ := of_lift silent
  { pair := before.pair.append (.of_silent silent.1 silent.2)
    first := before.first.append (.of_none asked refused)
    second := before.second
    back := by
      rw [refusedSends_more _ fun why here => refused why (unsent_lift.mp here), refusedSends_more _ refused]; exact before.back }

/-- The second layer went on and passed nothing below it. -/
theorem SidesAnswered.on_second {fa fr fu ff fq fx} {items : List (Ev Bl Ab₂ Rq₂ Ur₂ Rd Rf Q₂ A₂ N)}
    (before : SidesAnswered H h₁ h₂)
    (silent : came (items.map (Ev.lift (Bl := Bl) (Rd := Rd) (N := N) fa fr fu ff fq fx)) = [] ∧
      downs (items.map (Ev.lift (Bl := Bl) (Rd := Rd) (N := N) fa fr fu ff fq fx)) = []) :
    SidesAnswered (H ++ items.map (Ev.lift (Bl := Bl) (Rd := Rd) (N := N) fa fr fu ff fq fx)) h₁ (h₂ ++ items) :=
  have ⟨asked, refused⟩ := of_lift silent
  { pair := before.pair.append (.of_silent silent.1 silent.2)
    first := before.first
    second := before.second.append (.of_none asked refused)
    back := by
      rw [refusedSends_more _ fun why here => refused why (unsent_lift.mp here), refusedSends_more _ refused]; exact before.back }

end StackAccept
