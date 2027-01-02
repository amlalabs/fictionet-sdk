import StackProofs.Acceptance.WholeStack
import StackProofs.Top.Glue.PollPublicPollJoinDeviceOrderCall
import StackProofs.Top.Glue.PollDeviceGrantEmit

/-! # The whole-stack statement with the steps of the run

The text (`StackAccept.MeetsRfc`) lets the proof choose the steps, and `StepOf` reads what the
device saw of a call from the device alone (`Receives`, `Sends`). For a device that does not keep
what it is asked and given, more than one list of refused lengths and of written frames meets
`StepOf`. `RunStepOf` takes them from the run: the native code of the call, run on the recording
device, leaves one list of entries (`PublicCall.DeviceOrder`, `PublicCall.DeviceOrder.unique`), and
the frames read, the frames written and the lengths refused are those of that list.

`RunMeetsRfc` is the text's statement for these steps: the same `o`, `s`, `MadeAsAsked` and
`Allowed`. It is NOT proved here; its proof is the assembly of all parts. `programMeetsRfc_of_run`
is proved: the text's `ProgramMeetsRfc` follows from it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

/-- The frames the device gave in these calls, in order. -/
def readIn {D : Type} (calls : List (PublicDeviceCall D)) : List (List U8) :=
  calls.filterMap fun
    | .received _ _ frame => some frame.val
    | _ => none

/-- The frames written to the device in these calls, in order: the octets the stack put there. -/
def wroteIn {D : Type} (calls : List (PublicDeviceCall D)) : List (List U8) :=
  calls.filterMap fun
    | .wrote _ write => some write.operation.emitted.val
    | _ => none

/-- The lengths the device had no room for in these calls, in order. -/
def refusedIn {D : Type} (calls : List (PublicDeviceCall D)) : List Nat :=
  calls.filterMap fun
    | .noRoom _ len => some len.val
    | _ => none

/-- `step` is the step of the native run of `call`: what the text asks of a step, and its frames
read, frames written and lengths refused are the device calls of that run, in order. `entries` is
the one list the code leaves on the recording device, and `calls` are its entries as device calls. -/
structure RunStepOf {p : PublicProfile} {before after : p.State} (call : PublicCall p before after) (step : Step) :
    Prop where
  shown : StepOf call step
  run : ∃ entries calls, call.DeviceOrder entries ∧ PublicDeviceOrder p.driver before.dev entries calls after.dev ∧
    step.read = readIn calls ∧ step.wrote = wroteIn calls ∧ step.refused = refusedIn calls

/-- The frames read, the frames written and the lengths refused are fixed by the entries: two readings
of one list of entries as device calls give the same three lists. So the `calls` of `RunStepOf.run`
are no choice of the proof. -/
theorem deviceLists_unique {D : Type} {driver : device.Device D} {dev out₁ : D} {entries : List (PublicDeviceEntry D)} {c₁ : List (PublicDeviceCall D)}
    (one : PublicDeviceOrder driver dev entries c₁ out₁) : ∀ {c₂ : List (PublicDeviceCall D)} {out₂ : D}, PublicDeviceOrder driver dev entries c₂ out₂ →
    readIn c₁ = readIn c₂ ∧ wroteIn c₁ = wroteIn c₂ ∧ refusedIn c₁ = refusedIn c₂ := by
  induction one with
  | done dev =>
    intro c₂ out₂ two
    cases two
    exact ⟨rfl, rfl, rfl⟩
  | nothing receive rest ih =>
    intro c₂ out₂ two
    cases two with
    | nothing receive₂ rest₂ =>
      obtain ⟨a, b, c⟩ := ih rest₂
      exact ⟨a, b, c⟩
  | received receive release rest ih =>
    intro c₂ out₂ two
    cases two with
    | received receive₂ release₂ rest₂ =>
      obtain ⟨a, b, c⟩ := ih rest₂
      exact ⟨by simp only [readIn, List.filterMap_cons] at a ⊢; rw [a], b, c⟩
  | @noRoom dev out now len raw back entries calls transmit unavailable rest ih =>
    intro c₂ out₂ two
    generalize same : (PublicDeviceEntry.asked now dev len raw raw (back raw) :: entries) = list at two
    cases two with
    | done => cases same
    | nothing => cases same
    | received => cases same
    | noRoom transmit₂ unavailable₂ rest₂ =>
      simp only [List.cons.injEq, PublicDeviceEntry.asked.injEq] at same
      obtain ⟨⟨rfl, -, rfl, rfl, -, next⟩, rfl⟩ := same
      rw [← next] at rest₂
      obtain ⟨a, b, c⟩ := ih rest₂
      exact ⟨a, b, by simp only [refusedIn, List.filterMap_cons] at c ⊢; rw [c]⟩
    | wrote transmit₂ enough₂ length₂ filled₂ send₂ same₂ rest₂ =>
      simp only [List.cons.injEq, PublicDeviceEntry.asked.injEq] at same
      obtain ⟨⟨-, -, hlen, hraw, -, -⟩, -⟩ := same
      subst hlen
      rcases unavailable with none_ | ⟨short, some_, less⟩
      · rw [none_] at hraw
        cases hraw
      · rw [some_] at hraw
        cases hraw
        exact absurd enough₂ (not_le.mpr less)
  | @wrote dev next out now len buffer emitted written back write entries calls transmit enough length filled send same rest ih =>
    intro c₂ out₂ two
    generalize eq : (PublicDeviceEntry.asked now dev len (some buffer) (some written) (back (some written)) :: PublicDeviceEntry.sent (back (some written)) next :: entries) = list at two
    cases two with
    | done => cases eq
    | nothing => cases eq
    | received => cases eq
    | noRoom transmit₂ unavailable₂ rest₂ =>
      simp only [List.cons.injEq, PublicDeviceEntry.asked.injEq] at eq
      obtain ⟨⟨rfl, -, rfl, raw₁, raw₂, next⟩, rfl⟩ := eq
      cases rest₂
    | @wrote _ next₂ _ _ _ buffer₂ emitted₂ written₂ back₂ write₂ entries₂ calls₂ transmit₂ enough₂ length₂ filled₂ send₂ same₂ rest₂ =>
      simp only [List.cons.injEq, PublicDeviceEntry.asked.injEq, PublicDeviceEntry.sent.injEq, Option.some.injEq] at eq
      obtain ⟨⟨-, -, hlen, -, hw, -⟩, ⟨-, hn⟩, he⟩ := eq
      subst hlen hn he
      obtain ⟨a, b, c⟩ := ih rest₂
      have octets : emitted.val = emitted₂.val := by
        have fit₁ : emitted.length ≤ buffer.length := by scalar_tac
        have fit₂ : emitted₂.length ≤ buffer₂.length := by scalar_tac
        have one : written.val.take emitted.length = emitted.val := by rw [filled]; exact grantWriteback_take fit₁
        have two : written₂.val.take emitted₂.length = emitted₂.val := by rw [filled₂]; exact grantWriteback_take fit₂
        have l1 : emitted.length = len.val := by scalar_tac
        have l2 : emitted₂.length = len.val := by scalar_tac
        rw [l1] at one
        rw [l2, ← hw] at two
        exact one.symm.trans two
      exact ⟨a, by simp only [wroteIn, List.filterMap_cons, same, same₂, octets] at b ⊢; rw [b], c⟩

/-- A call has one step of the run. -/
theorem RunStepOf.unique {p : PublicProfile} {before after : p.State} {call : PublicCall p before after} {one two : Step}
    (first : RunStepOf call one) (second : RunStepOf call two) : one = two := by
  obtain ⟨⟨said₁, ⟨clock₁, now₁, micros₁, -⟩, addressing₁⟩, _, _, order₁, device₁, read₁, wrote₁, refused₁⟩ := first
  obtain ⟨⟨said₂, ⟨clock₂, now₂, micros₂, -⟩, addressing₂⟩, _, _, order₂, device₂, read₂, wrote₂, refused₂⟩ := second
  obtain rfl := order₁.unique order₂
  obtain ⟨read, wrote, refused⟩ := deviceLists_unique device₁ device₂
  obtain rfl : clock₁ = clock₂ := Result.ok_injective (now₁.symm.trans now₂)
  obtain ⟨_, _, _, _, _, _, _ | _, _⟩ := one <;> obtain ⟨_, _, _, _, _, _, _ | _, _⟩ := two <;> simp_all

/-- The statement of the whole-stack statement for the steps of the run. -/
def RunMeetsRfc : Prop := MeetsRfc fun _ _ _ => RunStepOf

theorem StepsOf.mono {p : PublicProfile} {one two : Shows p}
    (weaker : ∀ before after (call : PublicCall p before after) step, one before after call step → two before after call step)
    {before after : p.State} {calls : PublicTrace p before after} {steps : List Step} (listed : StepsOf one calls steps) :
    StepsOf two calls steps := by
  induction listed with
  | nil state => exact .nil state
  | cons shown _ ih => exact .cons (weaker _ _ _ _ shown) ih

theorem ProgramSteps.mono {p : PublicProfile} {one two : ∀ p, Shows p}
    (weaker : ∀ q before after (call : PublicCall q before after) step,
      one q before after call step → two q before after call step)
    {iface last : p.Iface} {sockets final : p.Sockets}
    {calls : ProgramTrace p iface sockets last final} {steps : List Step}
    (listed : ProgramSteps one calls steps) : ProgramSteps two calls steps := by
  induction listed with
  | nil iface sockets => exact .nil iface sockets
  | cons shown _ ih => exact .cons (weaker _ _ _ _ _ shown) ih

/-- Where a call shows one step, a trace shows one list of steps. -/
theorem ProgramSteps.unique {p : PublicProfile} {shows : ∀ p, Shows p}
    (one : ∀ q before after (call : PublicCall q before after) step step', shows q before after call step →
      shows q before after call step' → step = step')
    {iface last : p.Iface} {sockets final : p.Sockets} {calls : ProgramTrace p iface sockets last final} {steps : List Step}
    (first : ProgramSteps shows calls steps) : ∀ {steps' : List Step}, ProgramSteps shows calls steps' → steps = steps' := by
  induction first with
  | nil => exact fun second => by cases second; rfl
  | cons shown _ ih =>
    intro _ second
    cases second with
    | cons shown' more => rw [one _ _ _ _ _ _ shown shown', ih more]

/-- The text's statement follows. -/
theorem programMeetsRfc_of_run (run : RunMeetsRfc) : ProgramMeetsRfc := by
  obtain ⟨o, all⟩ := run
  refine ⟨o, ?_⟩
  intro p initial start last final calls
  obtain ⟨s, steps, made, listed, allowed⟩ := all p start calls
  exact ⟨s, steps, made, listed.mono (fun _ _ _ _ _ step => step.shown), allowed⟩

#print axioms deviceLists_unique
#print axioms programMeetsRfc_of_run

end StackAccept
