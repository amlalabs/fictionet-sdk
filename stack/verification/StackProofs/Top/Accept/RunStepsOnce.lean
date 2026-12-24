import StackProofs.Top.Accept.RunSteps

/-! # The steps of the run are one list

A call has one step of its run (`RunStepOf.unique`): the call shown, the clock and the addresses
are read by functions of the call and of the state after it, and the frames read, the frames
written and the lengths refused are those of the one list of entries the code leaves. So a trace
has one list of steps (`StepsOf.unique`), and the time TCP has after a call is one
(`TcpClock.unique`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

/-- A call has one step of its run. -/
theorem RunStepOf.unique {p : PublicProfile} {before after : p.State} {call : PublicCall p before after}
    {one two : Step} (first : RunStepOf call one) (second : RunStepOf call two) : one = two := by
  obtain ⟨⟨said₁, ⟨clock₁, now₁, at₁, -⟩, addressing₁⟩, entries₁, calls₁, order₁, native₁, read₁, wrote₁, refused₁⟩ := first
  obtain ⟨⟨said₂, ⟨clock₂, now₂, at₂, -⟩, addressing₂⟩, entries₂, calls₂, order₂, native₂, read₂, wrote₂, refused₂⟩ := second
  obtain rfl := order₁.unique order₂
  obtain ⟨read, wrote, refused⟩ := deviceLists_unique native₁ native₂
  obtain rfl : clock₁ = clock₂ := Library.ok_inj (now₁.symm.trans now₂)
  have addressing : one.addressing = two.addressing := Library.ok_inj (addressing₁.symm.trans addressing₂)
  cases one
  cases two
  simp only [Step.mk.injEq]
  exact ⟨said₁.trans said₂.symm, at₁.trans at₂.symm, (read₁.trans read).trans read₂.symm,
    (wrote₁.trans wrote).trans wrote₂.symm, (refused₁.trans refused).trans refused₂.symm, addressing⟩

/-- A trace has one list of steps of its run. -/
theorem StepsOf.unique {p : PublicProfile} {before after : p.State} {calls : PublicTrace p before after}
    {one : List Step} (first : StepsOf (fun _ _ => RunStepOf) calls one) :
    ∀ {two : List Step}, StepsOf (fun _ _ => RunStepOf) calls two → one = two := by
  induction first with
  | nil state =>
    intro two second
    cases second
    rfl
  | cons shown _ ih =>
    intro two second
    cases second with
    | cons shown₂ more₂ => rw [shown.unique shown₂, ih more₂]

/-- A program trace has one list of steps of its run. -/
theorem ProgramSteps.unique {p : PublicProfile} {iface last : p.Iface} {sockets final : p.Sockets}
    {calls : ProgramTrace p iface sockets last final} {one : List Step}
    (first : ProgramSteps (fun _ _ _ => RunStepOf) calls one) :
    ∀ {two : List Step}, ProgramSteps (fun _ _ _ => RunStepOf) calls two → one = two := by
  induction first with
  | nil iface sockets =>
    intro two second
    cases second
    rfl
  | cons shown _ ih =>
    intro two second
    cases second with
    | cons shown₂ more₂ => rw [shown.unique shown₂, ih more₂]

/-- The time TCP has after a call is one. -/
theorem TcpClock.unique {g : Program} {step : Step} {one two : Nat} (first : TcpClock g step one)
    (second : TcpClock g step two) : one = two :=
  first.trans second.symm

#print axioms RunStepOf.unique
#print axioms StepsOf.unique
#print axioms ProgramSteps.unique
#print axioms TcpClock.unique

end StackAccept
