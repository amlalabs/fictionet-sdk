import StackProofs.Top.Glue.PollLayerLiveHistoryParametricCore
import StackProofs.Lemmas.Answered
import StackProofs.Lemmas.HeadlineJoinCore
import LayerJoin.Recorded

/-! # A transport whose user is not there

While a frame arrives or a turn is taken, no socket calls its transport. A join never calls the
API of its upper layer, so a lawful transport stays lawful when its history is said to hold no
call (`NoCallAbove`). It says too that a unit asked for without its octets got its error at once: the join hands one
down only to refuse it. -/

open Aeneas Aeneas.Std Result fictionet_core
open Machines Machines.Calls
open StackAccept (Answered)

set_option autoImplicit false

namespace StackGlue.Poll

variable {S Bl Ab Rf Ur Rq Rd N K Q A : Type}

/-- No call of the API passed, and no answer to one; and each unit handed down got its own answer. -/
def NoCallAbove (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) : Prop :=
  (∀ e ∈ h, match e with
    | .above (.call _) | .up (.answer _) => False
    | _ => True) ∧ Answered h

theorem NoCallAbove.nil : NoCallAbove ([] : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) :=
  ⟨(fun _ no => nomatch no), trivial⟩

theorem NoCallAbove.append {a b : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} (first : NoCallAbove a) (next : NoCallAbove b) :
    NoCallAbove (a ++ b) :=
  ⟨fun e here => (List.mem_append.mp here).elim (first.1 e) (next.1 e), first.2.append next.2⟩

variable {m : layer.Takes S Bl Ab Rf Ur Rq Rd N K} {api : Api S Q A} {bound : Nat} {back : Rf → Bl → Prop}
  {backUp : Ur → Ab → Prop} {Inv : S → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
  {sized : Rq → Nat → Prop} {sizedDown : Rd → Nat → Prop} {okT : U64 → Prop} {inside : S → U64 → Prop}
  {arrivalOk : Bl → Prop} {headerEvidence : Option (S → Prop)}

private theorem held_no_call {s : S} {h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} {now : U64}
    (held : HeldOn m backUp Inv s h now) (none_ : NoCallAbove h) :
    HeldOn m backUp (fun s h => Inv s h ∧ NoCallAbove h) s h now := by
  refine ⟨?_, ?_⟩
  · obtain ⟨s₁, ran, inv⟩ := held.drop
    exact ⟨s₁, ran, inv, none_.append (by simp [NoCallAbove, Answered])⟩
  · obtain ⟨record, ran, each⟩ := held.held
    refine ⟨record, ran, fun x is => ?_⟩
    obtain ⟨⟨s₁, ran₁, inv⟩, refused⟩ := each x is
    refine ⟨⟨s₁, ran₁, inv, none_.append (by simp [NoCallAbove, Answered])⟩, fun why holds => ?_⟩
    obtain ⟨k, hold, s₂, ran₂, inv₂⟩ := refused why holds
    exact ⟨k, hold, s₂, ran₂, inv₂, none_.append (by simp [NoCallAbove, Answered])⟩

/-- **A lawful transport stays lawful without its user.** -/
theorem lawful_no_call (transport : Rq → False)
    (laws : Lawful m api bound back backUp Inv sized sizedDown okT inside arrivalOk headerEvidence) :
    Lawful m api.noCalls bound back backUp (fun s h => Inv s h ∧ NoCallAbove h) sized sizedDown okT inside arrivalOk
      headerEvidence := by
  refine ⟨?_, ?_, fun _ _ _ impossible => impossible.elim, fun rq => (transport rq).elim,
    fun _ _ rq => (transport rq).elim, ?_, ?_, fun inv => laws.wake inv.1⟩
  · rintro s h now time b ok ⟨inv, none_⟩
    obtain ⟨a, s₁, ran, hands, went⟩ := laws.arrive now time b ok inv
    refine ⟨a, s₁, ran, hands, went.imp ?_ ?_⟩
    · rintro ⟨ls, reached, held⟩
      have still : NoCallAbove (h ++ .below b :: answer a ++ ls.map Ev.lost) := by
        rw [List.append_assoc]
        exact none_.append ⟨by cases a <;> simp [answer],
          .of_none (by cases a <;> simp [answer]) (by cases a <;> simp [answer])⟩
      exact ⟨ls, fun settled => ⟨reached settled, still⟩, fun is => held_no_call (held is) still⟩
    · rintro ⟨is, inv⟩
      exact ⟨is, inv, none_.append (by simp [NoCallAbove, Answered])⟩
  · rintro s h now time ⟨inv, none_⟩
    obtain ⟨x, s₁, ran, inv⟩ := laws.pull now time inv
    exact ⟨x, s₁, ran, inv, none_.append (by cases x <;> simp [NoCallAbove, Answered, pulled])⟩
  · rintro s h now time ⟨inv, none_⟩
    obtain ⟨o, s₁, h₁, ran, grew, inv, more⟩ := laws.prepare now time inv
    have still : NoCallAbove h₁ := by
      obtain ⟨k, rfl, _⟩ := grew
      exact none_.append ⟨fun _ here => by rw [List.eq_of_mem_replicate here]; trivial,
        .of_none (fun _ here => nomatch List.eq_of_mem_replicate here)
          fun _ here => nomatch List.eq_of_mem_replicate here⟩
    refine ⟨o, s₁, h₁, ran, grew, ⟨inv, still⟩, fun hd is => ?_⟩
    obtain ⟨len, size, emit, unsent, s₂, ran₂, inv₂⟩ := more hd is
    refine ⟨len, size, fun out fits => ?_, fun why => ?_, s₂, ran₂, inv₂,
      still.append (by simp [NoCallAbove, Answered])⟩
    · obtain ⟨s₃, w, ran₃, length, inv₃⟩ := emit out fits
      exact ⟨s₃, w, ran₃, length, inv₃, still.append (by simp [NoCallAbove, Answered])⟩
    · obtain ⟨s₃, ran₃, inv₃⟩ := unsent why
      exact ⟨s₃, ran₃, inv₃, still.append (by simp [NoCallAbove, Answered])⟩
  · rintro s h ⟨inv, none_⟩
    obtain ⟨s₁, ran, inv⟩ := laws.unblocked inv
    exact ⟨s₁, ran, inv, none_⟩

theorem answers_no_call (laws : Answers m backUp Inv okT arrivalOk) :
    Answers m backUp (fun s h => Inv s h ∧ NoCallAbove h) okT arrivalOk := by
  refine ⟨?_, ?_⟩
  · rintro s h s₁ now time b x why ok ⟨inv, none_⟩ ran holds
    obtain ⟨s₂, ran₂, inv⟩ := laws.refused now time b x why ok inv ran holds
    exact ⟨s₂, ran₂, inv, none_.append (by simp [NoCallAbove, Answered])⟩
  · rintro s h s₁ now time x why ⟨inv, none_⟩ ran holds
    obtain ⟨s₂, ran₂, inv⟩ := laws.pulled now time x why inv ran holds
    exact ⟨s₂, ran₂, inv, none_.append (by simp [NoCallAbove, Answered])⟩

#print axioms lawful_no_call
#print axioms answers_no_call

end StackGlue.Poll
