import StackProofs.Top.Glue.PollEgressLowerReadiness
import StackProofs.Top.Glue.PollEgressReasmDue
import StackProofs.Top.Glue.PollNativeIpAdmissionCompletedReached
import StackProofs.Top.Glue.PollPublicPollJoinCalls
import StackProofs.Top.Glue.PollPublicPollJoinLaws

/-! # A poll that sends leaves no reassembly past its deadline

RFC 1122, 3.3.2 and RFC 8200, 4.5: the reassembly of a packet ends at its deadline. `poll` and
`poll_egress` end each one that is due, and it does not matter whether the device took a frame. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

/-- Every reassembly held has its deadline after the stack's clock. -/
def NoReassemblyDue {R MB : Usize} (s : Stack R MB) : Prop :=
  IpLayerTop.NoneDue (s.ip.reasm.slots.val.take s.ip.reasm.count.val) s.last_now

private theorem ReasmDueAfter.none_due {R MB : Usize} {s : Stack R MB} (due : ReasmDueAfter s.last_now s.ip) :
    NoReassemblyDue s :=
  IpLayerTop.none_due_of_first_deadline (due.slots.earliestEq ▸ due.later)

private theorem ReasmDueAfter.wakes_later {R MB : Usize} {s : Stack R MB} (due : ReasmDueAfter s.last_now s.ip) :
    ∃ wake, fictionet_layer_ip.reasm.Reassembly.wake (StackEffect.Tx.ipMem R MB) s.ip.reasm = ok wake ∧
      s.last_now.val < wake.val :=
  ⟨_, rfl, due.later⟩

private theorem PublicReached.reasmSlots {state : p.State} {m : PublicModel p} (reached : PublicReached p state m) :
    ReasmSlotsConsistent state.ifaceState.stack.ip.reasm := by
  have named : ReasmNamed6 state.ifaceState.stack.ip := by
    rcases reached.lower.lower with staged | aligned
    · exact staged.ip.reasmNamed6
    · exact aligned.ip.reasmNamed6
  obtain ⟨_, _, _, inv, _⟩ := named
  exact reasmSlotsConsistent_of_reasmInv inv

private theorem PublicReached.egress_loop_first_deadline {start mid : p.State} {m : PublicModel p}
    (reached : PublicReached p start m) {now : time.Instant} {isIp udpEmpty marked changed : Bool}
    (loop : EgressLoopRun p.driver now p.tcp p.udp isIp udpEmpty start mid marked changed) :
    ReasmDueAfter mid.ifaceState.stack.last_now mid.ifaceState.stack.ip := by
  have ready := reached.lower.ready
  have most : facade.MAX_INSTANT_MS.val = 9223372036854775 := by unfold facade.MAX_INSTANT_MS; decide
  have bound : start.ifaceState.stack.last_now.val < U64.max - 1 := by
    have : start.ifaceState.stack.last_now.val ≤ facade.MAX_INSTANT_MS.val := reached.lower.maxTime
    rw [U64.max_eq]; omega
  rw [(egress_loop_keeps_ready loop ready).2.2]
  exact egress_loop_reasm_due_after loop reached.reasmSlots ready bound

private theorem PublicReached.poll_due_after {before after : p.State} {m : PublicModel p} (reached : PublicReached p before m)
    {timestamp : time.Instant} {answer : iface.PollResult}
    (ran : iface.InterfaceOf.poll p.driver p.tcp p.udp before.ifaceState timestamp before.dev before.sockets =
      ok (answer, after.toTuple)) :
    ReasmDueAfter after.ifaceState.stack.last_now after.ifaceState.stack.ip := by
  obtain ⟨_, _, _, _, prefix_, loop, _, _, same, _⟩ :=
    (public_poll_run_iff p.driver p.tcp p.udp before after timestamp answer).mp ran
  obtain ⟨_, _, _, _, seen, _⟩ := public_poll_before_egress_ran (public_poll_step_laws p) prefix_ reached
  rw [← same]
  exact seen.there.egress_loop_first_deadline loop

/-- **After `poll` no reassembly is past its deadline.** -/
theorem PublicReached.poll_no_reassembly_due {before after : p.State} {m : PublicModel p} (reached : PublicReached p before m)
    {timestamp : time.Instant} {answer : iface.PollResult}
    (ran : iface.InterfaceOf.poll p.driver p.tcp p.udp before.ifaceState timestamp before.dev before.sockets =
      ok (answer, after.toTuple)) : NoReassemblyDue after.ifaceState.stack :=
  (reached.poll_due_after ran).none_due

/-- After `poll` IP's reassemblies ask to be looked at only after the stack's clock. -/
theorem PublicReached.poll_reassembly_wakes_later {before after : p.State} {m : PublicModel p}
    (reached : PublicReached p before m) {timestamp : time.Instant} {answer : iface.PollResult}
    (ran : iface.InterfaceOf.poll p.driver p.tcp p.udp before.ifaceState timestamp before.dev before.sockets =
      ok (answer, after.toTuple)) :
    ∃ wake, fictionet_layer_ip.reasm.Reassembly.wake (StackEffect.Tx.ipMem _ _) after.ifaceState.stack.ip.reasm =
      ok wake ∧ after.ifaceState.stack.last_now.val < wake.val :=
  (reached.poll_due_after ran).wakes_later

private theorem PublicReached.pollEgress_due_after {before after : p.State} {m : PublicModel p}
    (reached : PublicReached p before m) {timestamp : time.Instant} {answer : iface.PollResult}
    (ran : iface.egress.InterfaceOf.poll_egress p.driver p.tcp p.udp before.ifaceState timestamp before.dev
      before.sockets = ok (answer, after.toTuple)) :
    ReasmDueAfter after.ifaceState.stack.last_now after.ifaceState.stack.ip := by
  obtain ⟨_, _, _, _, _, _, _, _, _, run⟩ := (standalone_egress_run_iff p.driver p.tcp p.udp).mp ran
  obtain ⟨_, _, _, _, seen, _⟩ := public_standalone_egress_entered (public_poll_step_laws p) reached run
  have looped := seen.there.egress_loop_first_deadline run.loop
  rw [run.final]
  exact looped

/-- **After `poll_egress` no reassembly is past its deadline.** -/
theorem PublicReached.pollEgress_no_reassembly_due {before after : p.State} {m : PublicModel p}
    (reached : PublicReached p before m) {timestamp : time.Instant} {answer : iface.PollResult}
    (ran : iface.egress.InterfaceOf.poll_egress p.driver p.tcp p.udp before.ifaceState timestamp before.dev
      before.sockets = ok (answer, after.toTuple)) : NoReassemblyDue after.ifaceState.stack :=
  (reached.pollEgress_due_after ran).none_due

/-- After `poll_egress` IP's reassemblies ask to be looked at only after the stack's clock. -/
theorem PublicReached.pollEgress_reassembly_wakes_later {before after : p.State} {m : PublicModel p}
    (reached : PublicReached p before m) {timestamp : time.Instant} {answer : iface.PollResult}
    (ran : iface.egress.InterfaceOf.poll_egress p.driver p.tcp p.udp before.ifaceState timestamp before.dev
      before.sockets = ok (answer, after.toTuple)) :
    ∃ wake, fictionet_layer_ip.reasm.Reassembly.wake (StackEffect.Tx.ipMem _ _) after.ifaceState.stack.ip.reasm =
      ok wake ∧ after.ifaceState.stack.last_now.val < wake.val :=
  (reached.pollEgress_due_after ran).wakes_later

#print axioms PublicReached.poll_reassembly_wakes_later
#print axioms PublicReached.pollEgress_reassembly_wakes_later
#print axioms PublicReached.poll_no_reassembly_due
#print axioms PublicReached.pollEgress_no_reassembly_due

end StackGlue.Poll
