import StackProofs.Top.Glue.PollReturnsSyncSockets
import StackProofs.Effect.Stack.LearnNeighbour4
import IpLayer.Effect.Ip.Unblocked
import StackProofs.Top.Glue.PollReturnsAsk
import StackProofs.Effect.SetReassemblyTimeout
import StackProofs.Top.Glue.PollNetTraceStart
import StackProofs.Top.Glue.PollNetTraceStepPollAt
import StackProofs.Top.Glue.PollNetTraceStepPollDelay
import StackProofs.Top.Glue.PollPublicReachedSettingsNeighbour
import StackProofs.Top.Glue.PollNativeGivenSetters

/-! # `learn_neighbour4` returns

Every public call is a step of the interface, so calls lead to the link it leaves, on Ethernet and
on bare IP, and such a link takes the pair. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open LinkLayerArp LinkLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {before after : p.State}

/-- Every public call is a step of the interface, up to the lists `setIpAddrs` keeps beside the stack. -/
private theorem PublicCall.interface_step (call : PublicCall p before after) :
    ∃ mid, InterfaceStep before.ifaceState mid ∧ mid.stack = after.ifaceState.stack := by
  cases call with
  | poll _ _ _ ran => refine ⟨_, ?_, rfl⟩; exact .poll ran
  | pollIngressSingle _ _ _ ran => refine ⟨_, ?_, rfl⟩; exact .poll_ingress_single ran
  | pollEgress _ _ _ ran => refine ⟨_, ?_, rfl⟩; exact .poll_egress ran
  | pollMaintenance _ _ _ ran => refine ⟨_, ?_, rfl⟩; exact .poll_maintenance ran
  | learnNeighbour4 _ _ _ _ ran => refine ⟨_, ?_, rfl⟩; exact .stack (.learn ran)
  | pollAt _ _ _ ran =>
    refine ⟨_, ?_, rfl⟩
    obtain ⟨_, rfl⟩ := PollAtRead.of_run ran; exact .untouched rfl
  | pollDelay _ _ _ ran =>
    refine ⟨_, ?_, rfl⟩
    obtain ⟨_, rfl⟩ := PollDelayRead.of_run ran; exact .untouched rfl
  | setIpAddrs _ answer _ ran =>
    rcases set_ip_addrs_made ran with ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, _, mid, _, _, _, _, configured, rfl⟩
    · exact ⟨before.ifaceState, .untouched rfl, rfl⟩
    · exact ⟨mid, .configure configured, by cases answer <;> rfl⟩
  | setRoutes _ _ _ ran =>
    refine ⟨_, ?_, rfl⟩
    exact .untouched (congrArg (·.link) (set_routes_frame ran).1)
  | setAnyIp _ _ ran =>
    refine ⟨_, ?_, rfl⟩
    unfold Stack.set_any_ip fictionet_layer_ip.Ip.set_any_ip at ran
    obtain ⟨_, passes, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_, _, passes⟩ := Library.bind_ok_inv passes
    obtain ⟨_, _, passes⟩ := Library.bind_ok_inv passes
    obtain rfl := Library.ok_inj passes
    exact .untouched (copied_preserves_layers ran).1
  | joinGroup4 _ _ _ ran =>
    refine ⟨_, ?_, rfl⟩
    unfold Stack.join_group4 at ran
    obtain ⟨⟨_, _⟩, _, ran⟩ := Library.bind_ok_inv ran
    simp only [uncurry_apply_pair] at ran
    split at ran
    · obtain ⟨⟨_, _⟩, _, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj ran; exact .untouched rfl
    · obtain ⟨_, rfl⟩ := Library.ok_pair_inj ran; exact .untouched rfl
  | joinGroup6 _ _ _ ran =>
    refine ⟨_, ?_, rfl⟩
    unfold Stack.join_group6 at ran
    obtain ⟨⟨_, _⟩, _, ran⟩ := Library.bind_ok_inv ran
    simp only [uncurry_apply_pair] at ran
    split at ran
    · obtain ⟨⟨_, _⟩, _, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj ran; exact .untouched rfl
    · obtain ⟨_, rfl⟩ := Library.ok_pair_inj ran; exact .untouched rfl
  | leaveGroup4 _ _ _ ran =>
    refine ⟨_, ?_, rfl⟩
    unfold Stack.leave_group4 at ran
    obtain ⟨⟨_, _⟩, _, ran⟩ := Library.bind_ok_inv ran
    simp only [uncurry_apply_pair] at ran
    split at ran
    · obtain ⟨⟨_, _⟩, _, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj ran; exact .untouched rfl
    · obtain ⟨_, rfl⟩ := Library.ok_pair_inj ran; exact .untouched rfl
  | leaveGroup6 _ _ _ ran =>
    refine ⟨_, ?_, rfl⟩
    unfold Stack.leave_group6 at ran
    obtain ⟨⟨_, _⟩, _, ran⟩ := Library.bind_ok_inv ran
    simp only [uncurry_apply_pair] at ran
    split at ran
    · obtain ⟨⟨_, _⟩, _, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj ran; exact .untouched rfl
    · obtain ⟨_, rfl⟩ := Library.ok_pair_inj ran; exact .untouched rfl
  | setReceiveLimit _ _ ran => refine ⟨_, ?_, rfl⟩; exact .stack (.set_receive_limit ran)
  | setReassemblyTimeout _ _ _ ran =>
    refine ⟨_, ?_, rfl⟩
    rcases StackEffect.set_reassembly_timeout_cases ran with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;>
      exact .untouched rfl
  | setHardwareAddr _ _ _ ran => refine ⟨_, ?_, rfl⟩; exact .stack (.set_hardware_addr ran)
  | _ => refine ⟨_, ?_, rfl⟩; exact .untouched rfl

/-- Every public call is a sequence of calls on the link. -/
theorem PublicCall.keeps_linkCalled (call : PublicCall p before after)
    (called : LinkCalled 4#usize False before.ifaceState.stack.link) : LinkCalled 4#usize False after.ifaceState.stack.link := by
  obtain ⟨_, step, same⟩ := call.interface_step
  rw [← same]
  exact step.keeps_linkCalled called

/-- Calls lead to the link of a new network. -/
theorem PublicNetStart.linkCalled {state : p.State} (start : PublicNetStart p state) :
    LinkCalled 4#usize False state.ifaceState.stack.link :=
  (StackStep.set_receive_limit start.limited).keeps_linkCalled (iface_new_linkCalled start.ifaceNew)

/-- Link learns, IP's `unblocked` always returns, and the sockets' does on the tables of a reached state. -/
theorem PublicAsk.learnNeighbour4_returns {m : PublicModel p} (reached : PublicReached p before m)
    (called : LinkCalled 4#usize False before.ifaceState.stack.link) (address : U32)
    (link : Std.Array U8 6#usize) : (PublicAsk.learnNeighbour4 address link : PublicAsk p).Returns before := by
  obtain ⟨told, heard, _⟩ := reached.pollTables.unblocked
  obtain ⟨_, _, learned, _⟩ := called.learned before.ifaceState.stack.last_now address link
  exact ⟨_, told, StackEffect.learn_neighbour4_of (above := sockets.SocketSet.Insts.Fictionet_stackUpper p.tcp p.udp)
    (s := before.ifaceState.stack) learned
    (IpEffect.ip_unblocked_effect (StackEffect.stackMem p.R p.MB) before.ifaceState.stack.ip) heard⟩

#print axioms PublicCall.keeps_linkCalled
#print axioms PublicNetStart.linkCalled
#print axioms PublicAsk.learnNeighbour4_returns

end StackGlue.Poll
