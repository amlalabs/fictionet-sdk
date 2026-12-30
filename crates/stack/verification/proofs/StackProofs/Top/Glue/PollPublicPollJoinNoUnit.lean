import StackProofs.Top.Glue.PollLayerLiveHistoryParametricCore
import StackProofs.Top.Glue.PollTransportIpUnitOrder
import StackProofs.Lemmas.HeadlineJoinCore

/-! # A layer that is given nothing to send

While a frame arrives or Link is pulled, no transport gives IP a unit. The composition asks a
layer for its header only when there is a unit to send, so where no header is read, no unit
from above is ever in the history. -/

open Aeneas Aeneas.Std Result fictionet_core
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

variable {S Bl Ab Rf Ur Rq Rd N K Q A : Type}

/-- Nothing from above was a unit to send, with its octets or without. -/
def NoUnitAbove (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) : Prop :=
  (∀ asked octets, (.above (.unit asked octets) : Ev Bl Ab Rq Ur Rd Rf Q A N) ∉ h) ∧
    ∀ asked, (.above (.request asked) : Ev Bl Ab Rq Ur Rd Rf Q A N) ∉ h

/-- What came from above asked for a unit to `asked`: the unit itself, or only the question for its header. -/
def RequestIn (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) (asked : Rq) : Prop :=
  (∃ octets, .above (.unit asked octets) ∈ h) ∨ .above (.request asked) ∈ h

theorem NoUnitAbove.not_asked {h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} (none_ : NoUnitAbove h) {asked : Rq} : ¬ RequestIn h asked :=
  fun is => is.elim (fun ⟨_, here⟩ => none_.1 _ _ here) (none_.2 _)

theorem NoUnitAbove.nil : NoUnitAbove ([] : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) :=
  ⟨(fun _ _ no => nomatch no), fun _ no => nomatch no⟩

theorem NoUnitAbove.append {a b : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} (first : NoUnitAbove a) (next : NoUnitAbove b) :
    NoUnitAbove (a ++ b) :=
  ⟨fun asked octets here => (List.mem_append.mp here).elim (first.1 asked octets) (next.1 asked octets),
    fun asked here => (List.mem_append.mp here).elim (first.2 asked) (next.2 asked)⟩

/-- Nor with the lessons taken out. -/
theorem NoUnitAbove.unlesson {ci : Q → Bool} {ai : A → Bool} {h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} (none_ : NoUnitAbove h) :
    NoUnitAbove (unlesson ci ai h) :=
  ⟨fun asked octets here => none_.1 asked octets (List.mem_of_mem_filter here),
    fun asked here => none_.2 asked (List.mem_of_mem_filter here)⟩

/-- So no unit is among those written from above. -/
theorem NoUnitAbove.written {h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} (none_ : NoUnitAbove h) :
    writtenUnitsAbove h = [] := by
  refine List.filterMap_eq_nil_iff.mpr fun asked here => ?_
  obtain ⟨ev, listed, is⟩ := List.mem_filterMap.mp here
  cases ev <;> cases is
  cases asked with
  | unit rq bs => exact (none_.1 rq bs listed).elim
  | _ => rfl

variable {m : layer.Takes S Bl Ab Rf Ur Rq Rd N K} {api : Api S Q A} {bound : Nat} {back : Rf → Bl → Prop}
  {backUp : Ur → Ab → Prop} {Inv : S → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop} {C : S → Prop}
  {sized : Rq → Nat → Prop} {sizedDown : Rd → Nat → Prop} {okT : U64 → Prop} {inside : S → U64 → Prop}
  {arrivalOk : Bl → Prop}

private theorem held_no_unit {s : S} {h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} {now : U64}
    (held : HeldOn m backUp (fun s h => Inv s h ∧ C s) s h now) (none_ : NoUnitAbove h) :
    HeldOn m backUp (fun s h => Inv s h ∧ C s ∧ NoUnitAbove h) s h now := by
  refine ⟨?_, ?_⟩
  · obtain ⟨s', ran, inv, c⟩ := held.drop
    exact ⟨s', ran, inv, c, none_.append (by simp [NoUnitAbove])⟩
  · obtain ⟨record, ran, each⟩ := held.held
    refine ⟨record, ran, fun x is => ?_⟩
    obtain ⟨⟨s', ran', inv, c⟩, refused⟩ := each x is
    refine ⟨⟨s', ran', inv, c, none_.append (by simp [NoUnitAbove])⟩, fun why holds => ?_⟩
    obtain ⟨k, hold, s₃, ran₃, inv₃, c₃⟩ := refused why holds
    exact ⟨k, hold, s₃, ran₃, inv₃, c₃, none_.append (by simp [NoUnitAbove])⟩

/-- **A layer whose header is never read is never given a unit.** -/
theorem lawful_no_unit (laws : Lawful m api bound back backUp (fun s h => Inv s h ∧ C s) sized sizedDown okT inside
      arrivalOk (some fun _ => False)) :
    Lawful m api bound back backUp (fun s h => Inv s h ∧ C s ∧ NoUnitAbove h) sized sizedDown okT inside arrivalOk
      (some fun _ => False) := by
  refine ⟨?_, ?_, ?_, fun _ _ impossible => impossible.elim, ?_, ?_, ?_, ?_⟩
  · rintro s h now time b ok ⟨inv, c, none_⟩
    obtain ⟨a, s', ran, hands, went⟩ := laws.arrive now time b ok ⟨inv, c⟩
    refine ⟨a, s', ran, hands, went.imp ?_ ?_⟩
    · rintro ⟨ls, reached, held⟩
      have still : NoUnitAbove (h ++ .below b :: answer a ++ ls.map Ev.lost) := by
        rw [List.append_assoc]
        exact none_.append (by cases a <;> simp [NoUnitAbove, answer])
      refine ⟨ls, fun settled => ?_, fun is => held_no_unit (held is) still⟩
      obtain ⟨inv, c⟩ := reached settled
      exact ⟨inv, c, still⟩
    · rintro ⟨is, inv, c⟩
      exact ⟨is, inv, c, none_.append (by simp [NoUnitAbove])⟩
  · rintro s h now time ⟨inv, c, none_⟩
    obtain ⟨x, s', ran, inv, c⟩ := laws.pull now time ⟨inv, c⟩
    exact ⟨x, s', ran, inv, c, none_.append (by cases x <;> simp [NoUnitAbove, pulled])⟩
  · rintro s h now time q asked ⟨inv, c, none_⟩
    obtain ⟨x, s', ran, inv, c⟩ := laws.call now time q asked ⟨inv, c⟩
    exact ⟨x, s', ran, inv, c, none_.append (by simp [NoUnitAbove])⟩
  · rintro s h now time rq ⟨inv, c, none_⟩
    obtain ⟨s', ran, inv, c⟩ := laws.want now time rq ⟨inv, c⟩
    exact ⟨s', ran, inv, c, none_⟩
  · rintro s h now time ⟨inv, c, none_⟩
    obtain ⟨o, s', h', ran, grew, ⟨inv, c⟩, more⟩ := laws.prepare now time ⟨inv, c⟩
    have still : NoUnitAbove h' := by
      obtain ⟨k, rfl, _⟩ := grew
      exact none_.append ⟨(fun _ _ here => nomatch List.eq_of_mem_replicate here),
        fun _ here => nomatch List.eq_of_mem_replicate here⟩
    refine ⟨o, s', h', ran, grew, ⟨inv, c, still⟩, fun hd is => ?_⟩
    obtain ⟨len, size, emit, unsent, s₁, ran₁, inv₁, c₁⟩ := more hd is
    refine ⟨len, size, fun out fits => ?_, fun why => ?_, s₁, ran₁, inv₁, c₁, still.append (by simp [NoUnitAbove])⟩
    · obtain ⟨s₂, w, ran₂, length, inv₂, c₂⟩ := emit out fits
      exact ⟨s₂, w, ran₂, length, inv₂, c₂, still.append (by simp [NoUnitAbove])⟩
    · obtain ⟨s₂, ran₂, inv₂, c₂⟩ := unsent why
      exact ⟨s₂, ran₂, inv₂, c₂, still.append (by simp [NoUnitAbove])⟩
  · rintro s h ⟨inv, c, none_⟩
    obtain ⟨s', ran, inv, c⟩ := laws.unblocked ⟨inv, c⟩
    exact ⟨s', ran, inv, c, none_⟩
  · rintro s h ⟨inv, c, _⟩
    exact laws.wake ⟨inv, c⟩

theorem answers_no_unit (laws : Answers m backUp (fun s h => Inv s h ∧ C s) okT arrivalOk) :
    Answers m backUp (fun s h => Inv s h ∧ C s ∧ NoUnitAbove h) okT arrivalOk := by
  refine ⟨?_, ?_⟩
  · rintro s h s' now time b x why ok ⟨inv, c, none_⟩ ran holds
    obtain ⟨s'', ran', inv, c⟩ := laws.refused now time b x why ok ⟨inv, c⟩ ran holds
    exact ⟨s'', ran', inv, c, none_.append (by simp [NoUnitAbove])⟩
  · rintro s h s' now time x why ⟨inv, c, none_⟩ ran holds
    obtain ⟨s'', ran', inv, c⟩ := laws.pulled now time x why ⟨inv, c⟩ ran holds
    exact ⟨s'', ran', inv, c, none_.append (by simp [NoUnitAbove])⟩

#print axioms lawful_no_unit
#print axioms answers_no_unit

end StackGlue.Poll
