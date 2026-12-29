import StackProofs.Top.Glue.PollNetTraceIpStill
import StackProofs.Top.Glue.PollNetTraceIpPartsRan

/-! # The calls of the steps, as they ran -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open fictionet_layer_ip

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory} {T : Type}

/-- One step, and the calls of it. -/
theorem ipCallsOf_one {im : IpMemory} {T : Type} (kind : IpStepKind T) (calls : List (IpCallAt im)) :
    ipCallsOf [⟨kind, calls⟩] = calls := by
  simp only [ipCallsOf, List.flatMap_cons, List.flatMap_nil, List.append_nil]

/-- Every call the steps list ran as it is named, each from the very IP layer the one before it
left. -/
structure IpStepsRan (steps : List (IpStepMade im T)) (before next : IpOwedPoint im) : Prop where
  ran : IpCallsRan (ipCallsOf steps) before.ip next.ip

theorem IpStepsRan.none (point : IpOwedPoint im) : IpStepsRan (T := T) [] point point :=
  ⟨.none _⟩

theorem IpStepsRan.trans {a b : List (IpStepMade im T)} {x y z : IpOwedPoint im} (first : IpStepsRan a x y)
    (then_ : IpStepsRan b y z) : IpStepsRan (a ++ b) x z where
  ran := first.ran.steps then_.ran

/-- The configure of a poll asks nothing and sends nothing. -/
theorem RoutesSteps.idle {p : PublicProfile} {timed cfg : p.Iface} {steps : List (IpStepMade p.ip p.TransportTurn)}
    (made : RoutesSteps p timed cfg steps) : ∀ call ∈ ipCallsOf steps, call.Idle := by
  unfold RoutesSteps at made
  split at made
  · obtain ⟨_, _, rfl⟩ := made
    intro call here
    obtain rfl := List.mem_singleton.mp here
    exact IpOp.plain.idle trivial
  · rw [made]; simp [ipCallsOf]

/-- The configure and the pull of a poll are no steps that can write. -/
theorem RoutesSteps.others {p : PublicProfile} {timed cfg : p.Iface} {steps : List (IpStepMade p.ip p.TransportTurn)}
    (made : RoutesSteps p timed cfg steps) : ∀ step ∈ steps, step.kind.states = Option.none := by
  unfold RoutesSteps at made
  split at made
  · obtain ⟨_, _, rfl⟩ := made; simp
  · rw [made]; simp

theorem PullSteps.others {p : PublicProfile} {s : stackOn! p.link p.ip} {set : p.Sockets}
    {steps : List (IpStepMade p.ip p.TransportTurn)} (made : PullSteps p s set steps) :
    ∀ step ∈ steps, step.kind.states = Option.none := by
  obtain ⟨_, _, rfl⟩ := made; simp

/-- The one call of a setter. -/
theorem IpStepsRan.own {call : IpCallAt im} {before next : IpOwedPoint im}
    (calls : IpCallsRan [call] before.ip next.ip) : IpStepsRan (T := T) [⟨.own, [call]⟩] before next :=
  ⟨by rw [ipCallsOf_one]; exact calls⟩

end StackGlue.Poll
