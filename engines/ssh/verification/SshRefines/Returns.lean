import SshRefines.Steps

/-! # The engine answers every application command and drain

`SshSpec.Transition.refused` gives every application command a transition
in every state, and `emptyTransport` / `emptyNotice` do the same for the two
drains. So the engine must answer each of them: `step` never returns "no
observation" for one. `command_returns` proves it once, by unfolding the
translated `step`, for every Rust input whose spec input is an application
command or a drain (`answered`). `refuses` takes it as its `returns`
hypothesis. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

namespace SshRefines

variable {B N M A W : Type}

/-- The Rust inputs whose spec input is an application command
(`SshSpec.applicationCommand`) or a drain. -/
def answered : step.Input B N → Bool
  | .Preamble .. | .Banner .. | .SendGeneric .. | .AnswerOpen .. | .AnswerGlobal .. |
    .AnswerRequest .. | .OpenLocal .. | .GlobalRequest .. | .ChannelRequest .. |
    .SendData .. | .EndOutput .. | .CloseChannel .. | .GrantWindow .. | .Read .. |
    .ProgramExit .. | .Disconnect .. | .DrainTransport | .DrainNotice => true
  | _ => false

/-- A step that wraps its handler's result in `some`. -/
theorem some_of_wrapped {X Y S T : Type} {f : Result (X × S)} (g : X → Y) (k : S → T)
    {o : Option Y} {s' : T}
    (h : Aeneas.Std.bind f (fun p => ok (some (g p.1), k p.2)) = ok (o, s')) : o.isSome := by
  cases f with
  | ret p =>
    obtain ⟨x, t⟩ := p
    rw [bind_ok] at h
    rw [← (Prod.mk.inj (Result.ok_injective h)).1]
    rfl
  | vis i k =>
    rw [bind_vis] at h
    exact absurd h vis_not_ok
  | div =>
    rw [bind_div] at h
    exact absurd h div_not_ok

/-- Every application command and drain gets an observation. -/
theorem command_returns (bi : world.Bytes B) (wi : world.World W B N M) (ai : world.Accounts A B)
    (s : engine.Ssh B W A N M) (i : step.Input B N) (h : answered i = true) :
    ∀ o s', step.Ssh.step bi wi ai s i = ok (o, s') → o.isSome := by
  intro o s' hs
  cases i <;> simp only [answered, Bool.false_eq_true] at h <;> unfold step.Ssh.step at hs
  all_goals first
    | exact some_of_wrapped (fun x => x) (fun t => t) hs
    | exact some_of_wrapped step.Observation.Transport (fun r => { s with output := r }) hs
    | exact some_of_wrapped step.Observation.Notice (fun r => { s with notices := r }) hs

#print axioms command_returns

end SshRefines
