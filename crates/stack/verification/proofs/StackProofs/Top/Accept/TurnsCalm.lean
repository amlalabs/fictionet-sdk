import StackProofs.Top.Glue.LoopBegun
import StackProofs.Top.Glue.PollNetTraceTurnStarts

/-! # No wait of Link's is over where a step of a poll's egress loop begins

A poll pulls Link before its egress loop, and the calls to send in the loop keep what the last pull left
(`PublicCall.IpSteps.calm`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {before after : p.State} {m : PublicModel p}
  {steps early late : List (IpStepMade p.ip p.TransportTurn)}

/-- Link is so where each step that can write begins. -/
private def StepsCalm (m : PublicModel p) (steps : List (IpStepMade p.ip p.TransportTurn)) : Prop :=
  ∀ step ∈ steps, ∀ turn, step.kind.states = some turn → PublicCalm m.base turn.iface

private theorem StepsCalm.loop {timestamp now : fictionet_core.Time} {isIp udpEmpty received changed : Bool} {start : p.State}
    (begun : LoopBegun p before timestamp isIp udpEmpty received now start) (reached : PublicReached p before m)
    (none_ : NoTurns early) (egress : EgressSteps p isIp udpEmpty now start changed late) :
    StepsCalm m (early ++ late) := fun step mem turn is ethernet six =>
  (List.mem_append.mp mem).elim (fun mem => nomatch (none_ step mem).symm.trans is) fun mem =>
    (egress.along link_calm_sends.walk step mem).2.1 turn is (begun.calm reached ethernet six)

/-- **No wait of Link's is over where a step that can write begins.** -/
theorem PublicCall.IpSteps.calm {call : PublicCall p before after} (listed : call.IpSteps steps)
    (reached : PublicReached p before m) :
    ∀ step ∈ steps, ∀ turn, step.kind.states = some turn → PublicCalm m.base turn.iface := by
  have quiet := listed.no_turns
  cases call with
  | poll =>
    obtain ⟨_, _, _, _, _, _, _, _, _, -, -, -, entered, routes, receive, egress, rfl⟩ := listed
    exact StepsCalm.loop (.poll entered) reached (routes.no_turns.append receive.no_turns) egress
  | pollEgress =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, run, -, routes, pull, egress, rfl⟩ := listed
    exact StepsCalm.loop (.egress run) reached (routes.no_turns.append pull.no_turns) egress
  | _ => exact fun step mem _ is => nomatch (quiet step mem).symm.trans is

#print axioms PublicCall.IpSteps.calm

end StackGlue.Poll
