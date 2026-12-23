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
import StackProofs.Top.Glue.PollNativeHardwareSetterFrame

/-! # `learn_neighbour4` returns on a table that a new interface has and every call keeps

`NeighbourTableReady` says that the ARP table's hint and its used part are in order. On Ethernet
Link's relation has it; on a bare IP link, where the table is not used, it does not say so. Each
of the 72 calls keeps it on both. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open LinkLayerArp LinkEffect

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
  | learnNeighbour4 _ _ _ _ ran => refine ⟨_, ?_, rfl⟩; exact .learn ran
  | pollAt _ _ _ ran =>
    refine ⟨_, ?_, rfl⟩
    obtain ⟨_, rfl⟩ := PollAtRead.of_run ran; exact .untouched (.refl _)
  | pollDelay _ _ _ ran =>
    refine ⟨_, ?_, rfl⟩
    obtain ⟨_, rfl⟩ := PollDelayRead.of_run ran; exact .untouched (.refl _)
  | setIpAddrs _ answer _ ran =>
    rcases set_ip_addrs_made ran with ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, _, mid, _, _, _, _, configured, rfl⟩
    · exact ⟨before.ifaceState, .untouched (.refl _), rfl⟩
    · exact ⟨mid, .configure configured, by cases answer <;> rfl⟩
  | setRoutes _ _ _ ran =>
    refine ⟨_, ?_, rfl⟩
    exact .untouched (by rw [(set_routes_frame ran).1]; exact .refl _)
  | setAnyIp _ _ ran =>
    refine ⟨_, ?_, rfl⟩
    unfold Stack.set_any_ip fictionet_layer_ip.Ip.set_any_ip at ran
    obtain ⟨_, passes, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_, _, passes⟩ := Library.bind_ok_inv passes
    obtain ⟨_, _, passes⟩ := Library.bind_ok_inv passes
    obtain rfl := Library.ok_inj passes
    exact .untouched (by dsimp only [EgressState.withStack]; rw [(copied_preserves_layers ran).1]; exact .refl _)
  | joinGroup4 _ _ _ ran =>
    refine ⟨_, ?_, rfl⟩
    unfold Stack.join_group4 at ran
    obtain ⟨⟨_, _⟩, _, ran⟩ := Library.bind_ok_inv ran
    simp only [uncurry_apply_pair] at ran
    split at ran
    · obtain ⟨⟨_, _⟩, _, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj ran; exact .untouched (.refl _)
    · obtain ⟨_, rfl⟩ := Library.ok_pair_inj ran; exact .untouched (.refl _)
  | joinGroup6 _ _ _ ran =>
    refine ⟨_, ?_, rfl⟩
    unfold Stack.join_group6 at ran
    obtain ⟨⟨_, _⟩, _, ran⟩ := Library.bind_ok_inv ran
    simp only [uncurry_apply_pair] at ran
    split at ran
    · obtain ⟨⟨_, _⟩, _, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj ran; exact .untouched (.refl _)
    · obtain ⟨_, rfl⟩ := Library.ok_pair_inj ran; exact .untouched (.refl _)
  | leaveGroup4 _ _ _ ran =>
    refine ⟨_, ?_, rfl⟩
    unfold Stack.leave_group4 at ran
    obtain ⟨⟨_, _⟩, _, ran⟩ := Library.bind_ok_inv ran
    simp only [uncurry_apply_pair] at ran
    split at ran
    · obtain ⟨⟨_, _⟩, _, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj ran; exact .untouched (.refl _)
    · obtain ⟨_, rfl⟩ := Library.ok_pair_inj ran; exact .untouched (.refl _)
  | leaveGroup6 _ _ _ ran =>
    refine ⟨_, ?_, rfl⟩
    unfold Stack.leave_group6 at ran
    obtain ⟨⟨_, _⟩, _, ran⟩ := Library.bind_ok_inv ran
    simp only [uncurry_apply_pair] at ran
    split at ran
    · obtain ⟨⟨_, _⟩, _, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj ran; exact .untouched (.refl _)
    · obtain ⟨_, rfl⟩ := Library.ok_pair_inj ran; exact .untouched (.refl _)
  | setReceiveLimit _ _ ran =>
    refine ⟨_, ?_, rfl⟩
    unfold Stack.set_receive_limit fictionet_layer_link.Link.set_receive_limit at ran
    rw [Std.bind_ok] at ran
    cases Library.ok_inj ran
    exact .untouched ⟨rfl, rfl, rfl⟩
  | setReassemblyTimeout _ _ _ ran =>
    refine ⟨_, ?_, rfl⟩
    rcases StackEffect.set_reassembly_timeout_cases ran with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;>
      exact .untouched (.refl _)
  | setHardwareAddr _ _ _ ran =>
    refine ⟨_, ?_, rfl⟩
    obtain ⟨_, rfl⟩ := stack_set_hardware_addr_frame ran
    exact .untouched ⟨rfl, rfl, rfl⟩
  | _ => refine ⟨_, ?_, rfl⟩; exact .untouched (.refl _)

/-- Every public call keeps the neighbour table. -/
theorem PublicCall.keeps_neighbours (call : PublicCall p before after)
    (ready : NeighbourTableReady before.ifaceState.stack.link) : NeighbourTableReady after.ifaceState.stack.link := by
  obtain ⟨_, step, same⟩ := call.interface_step
  rw [← same]
  exact step.keeps_neighbour_ready ready

/-- A new interface has it. -/
theorem PublicNetStart.neighbours {state : p.State} (start : PublicNetStart p state) :
    NeighbourTableReady state.ifaceState.stack.link := by
  have fresh := iface_new_neighbour start.ifaceNew
  have limited := start.limited
  unfold Stack.set_receive_limit fictionet_layer_link.Link.set_receive_limit at limited
  rw [Std.bind_ok] at limited
  rw [← Library.ok_inj limited]
  exact NeighbourTableReady.unchanged fresh ⟨rfl, rfl, rfl⟩

/-- Link learns on a ready table, IP's `unblocked` always returns, and the sockets' does on the tables of a
reached state. -/
theorem PublicAsk.learnNeighbour4_returns {m : PublicModel p} (reached : PublicReached p before m)
    (ready : NeighbourTableReady before.ifaceState.stack.link) (address : U32)
    (link : Std.Array U8 6#usize) : (PublicAsk.learnNeighbour4 address link : PublicAsk p).Returns before := by
  obtain ⟨told, heard, _⟩ := reached.pollTables.unblocked
  obtain ⟨_, _, learned⟩ := neighbour_learn_returns ready before.ifaceState.stack.last_now address link
  exact ⟨_, told, StackEffect.learn_neighbour4_of (above := sockets.SocketSet.Insts.Fictionet_stackUpper p.tcp p.udp)
    (s := before.ifaceState.stack) learned
    (IpEffect.ip_unblocked_effect (StackEffect.stackMem p.R p.MB) before.ifaceState.stack.ip) heard⟩

#print axioms PublicCall.keeps_neighbours
#print axioms PublicNetStart.neighbours
#print axioms PublicAsk.learnNeighbour4_returns

end StackGlue.Poll
