import StackProofs.Top.Glue.LoopBegun
import StackProofs.Top.Glue.LoopQuietRow
import StackProofs.Top.Glue.PollNetTraceStepRowAt
import StackProofs.Top.Glue.PollNetTraceTurnStarts

/-! # The rows of a call, parted where its egress loop starts

No transport asks IP to send before the loop, and Link reads no frame from there on. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {rows : List (PublicStepRow p)} {m next : PublicModel p} {seen : List (PublicObservation p)}

/-- No transport asks IP to send in steps that have no native states. -/
theorem PublicStepRows.unasked (made : PublicStepRows p rows m seen next) (none_ : NoTurns (rows.map (·.step))) :
    PublicUnasked m next := by
  induction made with
  | done _ _ _ _ unasked => exact unasked
  | @step row _ _ _ _ _ _ _ _ stands _ _ _ _ unasked _ ih =>
    have ⟨still, none_⟩ := List.forall_mem_cons.mp none_
    refine unasked.trans ((stands.unasked ?_).trans (ih none_))
    cases kind : row.step.kind <;> simp_all

/-- **The parts of a call**: up to `begun`, where the steps `egress` of its loop start, and the rest. -/
theorem PublicStepRows.egress_parts {first egress : List (IpStepMade p.ip p.TransportTurn)} {begun : p.State}
    (made : PublicStepRows p rows m seen next) (listed : rows.map (·.step) = first ++ egress) (none_ : NoTurns first)
    (unread : ∀ step ∈ egress, ∀ octets turn, step.kind ≠ .frame octets turn) (settle : SettleFirst begun egress) :
    ∃ mb dev received rest, seen = received ++ rest ∧ m.Follows received mb ∧ mb.Follows rest next ∧
      PublicUnasked m mb ∧ PublicObservation.Unread rest ∧ PublicReached p ⟨begun.ifaceState, dev, begun.sockets⟩ mb := by
  obtain ⟨_, _, rfl⟩ := settle
  obtain ⟨_, _, rfl, rfl, tail⟩ := List.map_eq_append_iff.mp listed
  rw [← tail] at unread
  obtain ⟨_, _, rfl, settled, -⟩ := List.map_eq_cons_iff.mp tail
  obtain ⟨_, _, _, rfl, before, loop⟩ := made.split
  cases loop with
  | step follows during stands _ read _ _ unasked rest =>
    have loop := PublicStepRows.step (until_ := []) (.refl _) during stands .nil read (.same rfl) rfl (.same rfl) rest
    have ⟨dev, reached⟩ := stands.starts _ (congrArg (·.kind.states) settled)
    exact ⟨_, dev, _, _, (List.append_assoc ..).symm, before.follows.trans follows, loop.follows,
      (before.unasked none_).trans unasked, loop.unread fun _ here => unread _ (List.mem_map_of_mem here), reached⟩

/-- **A call has an egress loop, or no step that can write.** -/
theorem PublicCall.IpSteps.egress_or_none {before after : p.State} {call : PublicCall p before after}
    {steps : List (IpStepMade p.ip p.TransportTurn)} (made : call.IpSteps steps) :
    NoTurns steps ∨ ∃ timestamp isIp udpEmpty received now start first egress,
      LoopBegun p before timestamp isIp udpEmpty received now start ∧ steps = first ++ egress ∧ NoTurns first ∧
      EgressSteps p isIp udpEmpty now start received egress := by
  cases call with
  | poll =>
    obtain ⟨_, _, _, _, _, _, _, _, _, -, -, -, entry, routes, receive, egress, rfl⟩ := made
    exact .inr ⟨_, _, _, _, _, _, _, _, .poll entry, rfl, routes.no_turns.append receive.no_turns, egress⟩
  | pollEgress =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, run, -, routes, pull, egress, rfl⟩ := made
    exact .inr ⟨_, _, _, _, _, _, _, _, .egress run, rfl, routes.no_turns.append pull.no_turns, egress⟩
  | _ => exact .inl made.no_turns

#print axioms PublicStepRows.egress_parts
#print axioms PublicCall.IpSteps.egress_or_none

end StackGlue.Poll
