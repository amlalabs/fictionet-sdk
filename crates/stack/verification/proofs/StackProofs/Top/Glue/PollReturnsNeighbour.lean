import StackProofs.Effect.InterfaceSettings
import StackProofs.Effect.Iface.TellsSockets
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
  | learnNeighbour4 _ _ _ _ ran =>
    obtain ⟨_, took, rfl⟩ := StackEffect.interface_learn_neighbour4_iff.mp ran
    refine ⟨_, ?_, rfl⟩
    exact .stack (.learn took)
  | pollAt _ _ _ ran =>
    refine ⟨_, ?_, rfl⟩
    obtain ⟨_, rfl⟩ := PollAtRead.of_run ran; exact .untouched rfl
  | pollDelay _ _ _ ran =>
    refine ⟨_, ?_, rfl⟩
    obtain ⟨_, rfl⟩ := PollDelayRead.of_run ran; exact .untouched rfl
  | setIpAddrs _ answer _ _ ran =>
    rcases set_ip_addrs_made (StackEffect.set_ip_addrs_ran ran).1 with ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, _, mid, _, _, _, _, ⟨_, rfl, rfl⟩ | ⟨_, configured⟩, rfl⟩
    · exact ⟨before.ifaceState, .untouched rfl, rfl⟩
    · exact ⟨before.ifaceState, .untouched rfl, rfl⟩
    · exact ⟨mid, .configure configured, by cases answer <;> rfl⟩
  | setRoutes _ _ _ ran =>
    refine ⟨_, ?_, rfl⟩
    exact .untouched (congrArg (·.link) (set_routes_frame ran).1)
  | setAnyIp _ _ _ ran =>
    refine ⟨_, ?_, rfl⟩
    replace ran := (StackEffect.set_any_ip_ran ran).1
    unfold Stack.set_any_ip fictionet_layer_ip.Ip.set_any_ip at ran
    obtain ⟨_, passes, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_, _, passes⟩ := Library.bind_ok_inv passes
    obtain ⟨_, _, passes⟩ := Library.bind_ok_inv passes
    obtain rfl := Library.ok_inj passes
    exact .untouched (copied_preserves_layers ran).1
  | joinGroup4 _ _ _ ran =>
    obtain ⟨_, took, rfl⟩ := StackEffect.interface_join_group4_iff.mp ran
    refine ⟨_, ?_, rfl⟩
    unfold Stack.join_group4 at took
    obtain ⟨⟨_, _⟩, _, took⟩ := Library.bind_ok_inv took
    simp only [uncurry_apply_pair] at took
    split at took
    · obtain ⟨⟨_, _⟩, _, took⟩ := Library.bind_ok_inv took
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj took; exact .untouched rfl
    · obtain ⟨_, rfl⟩ := Library.ok_pair_inj took; exact .untouched rfl
  | joinGroup6 _ _ _ ran =>
    obtain ⟨_, took, rfl⟩ := StackEffect.interface_join_group6_iff.mp ran
    refine ⟨_, ?_, rfl⟩
    unfold Stack.join_group6 at took
    obtain ⟨⟨_, _⟩, _, took⟩ := Library.bind_ok_inv took
    simp only [uncurry_apply_pair] at took
    split at took
    · obtain ⟨⟨_, _⟩, _, took⟩ := Library.bind_ok_inv took
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj took; exact .untouched rfl
    · obtain ⟨_, rfl⟩ := Library.ok_pair_inj took; exact .untouched rfl
  | leaveGroup4 _ _ _ ran =>
    obtain ⟨_, took, rfl⟩ := StackEffect.interface_leave_group4_iff.mp ran
    refine ⟨_, ?_, rfl⟩
    unfold Stack.leave_group4 at took
    obtain ⟨⟨_, _⟩, _, took⟩ := Library.bind_ok_inv took
    simp only [uncurry_apply_pair] at took
    split at took
    · obtain ⟨⟨_, _⟩, _, took⟩ := Library.bind_ok_inv took
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj took; exact .untouched rfl
    · obtain ⟨_, rfl⟩ := Library.ok_pair_inj took; exact .untouched rfl
  | leaveGroup6 _ _ _ ran =>
    obtain ⟨_, took, rfl⟩ := StackEffect.interface_leave_group6_iff.mp ran
    refine ⟨_, ?_, rfl⟩
    unfold Stack.leave_group6 at took
    obtain ⟨⟨_, _⟩, _, took⟩ := Library.bind_ok_inv took
    simp only [uncurry_apply_pair] at took
    split at took
    · obtain ⟨⟨_, _⟩, _, took⟩ := Library.bind_ok_inv took
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj took; exact .untouched rfl
    · obtain ⟨_, rfl⟩ := Library.ok_pair_inj took; exact .untouched rfl
  | setReceiveLimit _ _ ran =>
    obtain ⟨_, took, rfl⟩ := StackEffect.interface_set_receive_limit_iff.mp ran
    refine ⟨_, ?_, rfl⟩
    exact .stack (.set_receive_limit took)
  | setReassemblyTimeout _ _ _ ran =>
    obtain ⟨_, took, rfl⟩ := StackEffect.interface_set_reassembly_timeout_iff.mp ran
    refine ⟨_, ?_, rfl⟩
    rcases StackEffect.set_reassembly_timeout_cases took with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;>
      exact .untouched rfl
  | setHardwareAddr _ _ _ ran =>
    obtain ⟨_, took, rfl⟩ := StackEffect.interface_set_hardware_addr_iff.mp ran
    refine ⟨_, ?_, rfl⟩
    exact .stack (.set_hardware_addr took)
  | connect _ _ _ _ _ _ _ ran =>
    refine ⟨_, ?_, rfl⟩
    exact .untouched (congrArg (·.stack.link) (StackEffect.tcpSockets_connect_frame ran))
  | _ => refine ⟨_, ?_, rfl⟩; exact .untouched rfl

/-- Every public call is a sequence of calls on the link. -/
theorem PublicCall.keeps_linkCalled (call : PublicCall p before after)
    (called : LinkCalled .DEFAULT False before.ifaceState.stack.link) : LinkCalled .DEFAULT False after.ifaceState.stack.link := by
  obtain ⟨_, step, same⟩ := call.interface_step
  rw [← same]
  exact step.keeps_linkCalled called

/-- Link learns, IP's `unblocked` always returns, and the sockets' does on the tables of a reached state. -/
theorem PublicAsk.learnNeighbour4_returns {m : PublicModel p} (reached : PublicReached p before m)
    (called : LinkCalled .DEFAULT False before.ifaceState.stack.link) (address : U32)
    (link : Std.Array U8 6#usize) : (PublicAsk.learnNeighbour4 address link : PublicAsk p).Returns before := by
  obtain ⟨told, heard, _⟩ := reached.pollTables.unblocked
  obtain ⟨_, _, learned, _⟩ := called.learned before.ifaceState.stack.last_now address link
  exact ⟨_, told, StackEffect.interface_learn_neighbour4_iff.mpr ⟨_, StackEffect.learn_neighbour4_of (above := sockets.SocketSet.Insts.Fictionet_stackUpper p.tcp p.udp)
    (s := before.ifaceState.stack) learned
    (IpEffect.ip_unblocked_effect (StackEffect.stackMem p.R p.MB) before.ifaceState.stack.ip) heard, rfl⟩⟩

#print axioms PublicCall.keeps_linkCalled
#print axioms PublicAsk.learnNeighbour4_returns

end StackGlue.Poll
