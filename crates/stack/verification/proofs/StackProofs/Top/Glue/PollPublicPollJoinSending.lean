import StackProofs.Top.Glue.PollPublicPollJoinStill

/-! # A layer that only sends

While a transport sends, no frame arrives and nothing is pulled from Link. So Link hands no record up, and nothing arrives at IP. -/

open Aeneas Aeneas.Std Result fictionet_core
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

variable {S Bl Ab Rf Ur Rq Rd N K Q A : Type}

/-- The layer `m`, which has nothing to pull. -/
abbrev sending (m : layer.Takes S Bl Ab Rf Ur Rq Rd N K) : layer.Takes S Bl Ab Rf Ur Rq Rd N K :=
  { m with pull := fun s _ => ok (.Nothing, s) }

/-- No record was handed up. -/
def NoRecordUp (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) : Prop := ∀ record, (.up (.record record) : Ev Bl Ab Rq Ur Rd Rf Q A N) ∉ h

theorem NoRecordUp.append {a b : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} (first : NoRecordUp a) (next : NoRecordUp b) : NoRecordUp
    (a ++ b) :=
  fun record here => (List.mem_append.mp here).elim (first record) (next record)

variable {m : layer.Takes S Bl Ab Rf Ur Rq Rd N K} {api : Api S Q A} {bound : Nat} {back : Rf → Bl → Prop}
  {backUp : Ur → Ab → Prop} {Inv : S → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop} {sized : Rq → Nat → Prop}
  {sizedDown : Rd → Nat → Prop} {okT : U64 → Prop} {inside : S → U64 → Prop} {arrivalOk : Bl → Prop}

/-- **Such a layer keeps its laws and hands no record up**, where nothing arrives at it. -/
theorem sending_lawful (laws : Lawful m api bound back backUp Inv sized sizedDown okT inside arrivalOk) :
    Lawful (sending m) api bound back backUp (fun s h => Inv s h ∧ NoRecordUp h) sized sizedDown okT inside (fun _ => False) where
  arrive _ _ _ no := no.elim
  pull := by
    rintro s h now - ⟨inv, none_⟩
    exact ⟨.Nothing, s, rfl, by simpa [pulled] using inv, none_.append (by simp [NoRecordUp, pulled])⟩
  call := by
    rintro s h now time q asked ⟨inv, none_⟩
    obtain ⟨x, s', ran, inv⟩ := laws.call now time q asked inv
    exact ⟨x, s', ran, inv, none_.append (by simp [NoRecordUp])⟩
  header := by
    rintro s h rq ⟨inv, none_⟩
    obtain ⟨o, prepared, ran, inv, again, now_, never⟩ := laws.header rq inv
    refine ⟨o, prepared, ran, ⟨inv, none_⟩, again, fun hd is => ?_, fun why is now time =>
      ⟨never why is now time, none_.append (by simp [NoRecordUp])⟩⟩
    obtain ⟨len, least, wraps, refusals⟩ := now_ hd is
    refine ⟨len, least, fun now time room fits size => ?_, fun why selected => ?_⟩
    · obtain ⟨s', written, ran', length, body, sized, inv⟩ := wraps now time room fits size
      exact ⟨s', written, ran', length, body, sized, inv, none_.append (by simp [NoRecordUp])⟩
    · obtain ⟨g, answered, next⟩ := refusals why selected
      exact ⟨g, answered, fun now time => ⟨next now time, none_.append (by simp [NoRecordUp])⟩⟩
  want := by
    rintro s h now time rq ⟨inv, none_⟩
    obtain ⟨s', ran, inv⟩ := laws.want now time rq inv
    exact ⟨s', ran, inv, none_⟩
  prepare := by
    rintro s h now time ⟨inv, none_⟩
    obtain ⟨o, s', h', ran, grew, inv, more⟩ := laws.prepare now time inv
    have still : NoRecordUp h' := by
      obtain ⟨k, rfl, _⟩ := grew
      exact none_.append fun _ here => nomatch List.eq_of_mem_replicate here
    refine ⟨o, s', h', ran, grew, ⟨inv, still⟩, fun hd is => ?_⟩
    obtain ⟨len, size, emit, unsent, s₁, ran₁, inv₁⟩ := more hd is
    refine ⟨len, size, fun out fits => ?_, fun why => ?_, s₁, ran₁, inv₁, still.append (by simp [NoRecordUp])⟩
    · obtain ⟨s₂, w, ran₂, length, inv₂⟩ := emit out fits
      exact ⟨s₂, w, ran₂, length, inv₂, still.append (by simp [NoRecordUp])⟩
    · obtain ⟨s₂, ran₂, inv₂⟩ := unsent why
      exact ⟨s₂, ran₂, inv₂, still.append (by simp [NoRecordUp])⟩
  unblocked := by
    rintro s h ⟨inv, none_⟩
    obtain ⟨s', ran, inv⟩ := laws.unblocked inv
    exact ⟨s', ran, inv, none_⟩
  wake live := laws.wake live.1

/-- It hands up nothing that could be refused. -/
theorem sending_answers : Answers (sending m) backUp (fun s h => Inv s h ∧ NoRecordUp h) okT (fun _ => False) :=
  ⟨fun _ _ _ _ _ no => no.elim, fun _ _ _ _ _ ran => nomatch Library.ok_inj ran⟩

#print axioms sending_lawful

end StackGlue.Poll
