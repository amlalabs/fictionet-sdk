import StackProofs.Effect.SocketViewCalls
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
import StackProofs.Top.Glue.PollPublicReachedSettingsLinkConfigure

/-! # `learn_neighbour4` returns

Every public call is a step of the interface, so calls lead to the link it leaves, on Ethernet and
on bare IP, and such a link takes the pair. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open LinkLayerArp LinkLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {before after : p.State}

/-- Every public call is a sequence of calls on the link. -/
theorem PublicCall.keeps_link {P : p.link.State → Prop} (K : LinkKeepsAll P) (call : PublicCall p before after)
    (held : P before.ifaceState.stack.link) : P after.ifaceState.stack.link := by
  cases call with
  | poll _ _ _ ran => refine InterfaceStep.keeps_link K ?_ held; exact .poll ran
  | pollIngressSingle _ _ _ ran => refine InterfaceStep.keeps_link K ?_ held; exact .poll_ingress_single ran
  | pollEgress _ _ _ ran => refine InterfaceStep.keeps_link K ?_ held; exact .poll_egress ran
  | learnNeighbour4 _ _ _ _ ran =>
    obtain ⟨_, took, rfl⟩ := StackEffect.interface_learn_neighbour4_iff.mp ran
    refine InterfaceStep.keeps_link K ?_ held
    exact .stack (.learn took)
  | pollAt _ _ _ ran =>
    refine InterfaceStep.keeps_link K ?_ held
    obtain ⟨_, rfl⟩ := PollAtRead.of_run ran; exact .untouched rfl
  | pollDelay _ _ _ ran =>
    refine InterfaceStep.keeps_link K ?_ held
    obtain ⟨_, rfl⟩ := PollDelayRead.of_run ran; exact .untouched rfl
  | setIpAddrs _ answer _ _ ran =>
    obtain ⟨given, gives, heard⟩ := StackEffect.set_ip_addrs_ran ran
    have taken : P given.stack.link := by
      rcases set_ip_addrs_made gives with
        ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, ⟨_, rfl, rfl⟩ | ⟨_, configured⟩, rfl⟩
      · exact held
      · exact held
      · have kept := iface_configure_keeps_link K configured held
        cases answer <;> exact kept
    rcases heard with ⟨-, rfl, -⟩ | ⟨-, tells⟩
    · exact taken
    · exact tell_ip_addrs_keeps_link K tells taken
  | setRoutes _ _ _ ran =>
    refine InterfaceStep.keeps_link K ?_ held
    exact .untouched (congrArg (·.link) (set_routes_frame ran).1)
  | applyRoutes _ _ waits ran => exact routes_due_keeps_link K ((ite_eq_left waits).trans (StackEffect.apply_routes_ran waits ran).1) held
  | setAnyIp _ _ _ ran =>
    refine InterfaceStep.keeps_link K ?_ held
    replace ran := (StackEffect.set_any_ip_ran ran).1
    unfold Stack.set_any_ip fictionet_layer_ip.Ip.set_any_ip at ran
    obtain ⟨_, passes, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_, _, passes⟩ := Library.bind_ok_inv passes
    obtain ⟨_, _, passes⟩ := Library.bind_ok_inv passes
    obtain rfl := Library.ok_inj passes
    exact .untouched (copied_preserves_layers ran).1
  | joinGroup4 _ _ _ ran =>
    obtain ⟨_, took, rfl⟩ := StackEffect.interface_join_group4_iff.mp ran
    refine InterfaceStep.keeps_link K ?_ held
    unfold Stack.join_group4 at took
    obtain ⟨⟨_, _⟩, _, took⟩ := Library.bind_ok_inv took
    simp only [uncurry_apply_pair] at took
    split at took
    · obtain ⟨⟨_, _⟩, _, took⟩ := Library.bind_ok_inv took
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj took; exact .untouched rfl
    · obtain ⟨_, rfl⟩ := Library.ok_pair_inj took; exact .untouched rfl
  | joinGroup6 _ _ _ ran =>
    obtain ⟨_, took, rfl⟩ := StackEffect.interface_join_group6_iff.mp ran
    refine InterfaceStep.keeps_link K ?_ held
    unfold Stack.join_group6 at took
    obtain ⟨⟨_, _⟩, _, took⟩ := Library.bind_ok_inv took
    simp only [uncurry_apply_pair] at took
    split at took
    · obtain ⟨⟨_, _⟩, _, took⟩ := Library.bind_ok_inv took
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj took; exact .untouched rfl
    · obtain ⟨_, rfl⟩ := Library.ok_pair_inj took; exact .untouched rfl
  | leaveGroup4 _ _ _ ran =>
    obtain ⟨_, took, rfl⟩ := StackEffect.interface_leave_group4_iff.mp ran
    refine InterfaceStep.keeps_link K ?_ held
    unfold Stack.leave_group4 at took
    obtain ⟨⟨_, _⟩, _, took⟩ := Library.bind_ok_inv took
    simp only [uncurry_apply_pair] at took
    split at took
    · obtain ⟨⟨_, _⟩, _, took⟩ := Library.bind_ok_inv took
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj took; exact .untouched rfl
    · obtain ⟨_, rfl⟩ := Library.ok_pair_inj took; exact .untouched rfl
  | leaveGroup6 _ _ _ ran =>
    obtain ⟨_, took, rfl⟩ := StackEffect.interface_leave_group6_iff.mp ran
    refine InterfaceStep.keeps_link K ?_ held
    unfold Stack.leave_group6 at took
    obtain ⟨⟨_, _⟩, _, took⟩ := Library.bind_ok_inv took
    simp only [uncurry_apply_pair] at took
    split at took
    · obtain ⟨⟨_, _⟩, _, took⟩ := Library.bind_ok_inv took
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj took; exact .untouched rfl
    · obtain ⟨_, rfl⟩ := Library.ok_pair_inj took; exact .untouched rfl
  | setReceiveLimit _ _ ran =>
    obtain ⟨_, took, rfl⟩ := StackEffect.interface_set_receive_limit_iff.mp ran
    refine InterfaceStep.keeps_link K ?_ held
    exact .stack (.set_receive_limit took)
  | setReassemblyTimeout _ _ _ ran =>
    obtain ⟨_, took, rfl⟩ := StackEffect.interface_set_reassembly_timeout_iff.mp ran
    refine InterfaceStep.keeps_link K ?_ held
    rcases StackEffect.set_reassembly_timeout_cases took with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;>
      exact .untouched rfl
  | setHardwareAddr _ _ _ ran =>
    obtain ⟨_, took, rfl⟩ := StackEffect.interface_set_hardware_addr_iff.mp ran
    refine InterfaceStep.keeps_link K ?_ held
    exact .stack (.set_hardware_addr took)
  | connect _ _ _ _ _ _ _ ran =>
    rw [StackEffect.tcp_view_connect] at ran
    refine InterfaceStep.keeps_link K ?_ held
    exact .untouched (congrArg (·.stack.link) (StackEffect.tcpSockets_connect_frame ran))
  | _ => exact held

theorem PublicCall.keeps_linkCalled (call : PublicCall p before after)
    (called : LinkCalled .DEFAULT False before.ifaceState.stack.link) : LinkCalled .DEFAULT False after.ifaceState.stack.link :=
  call.keeps_link linkCalled_calls called

/-- Link learns, IP's `unblocked` always returns, and the sockets' does on the tables of a reached state. -/
theorem PublicAsk.learnNeighbour4_returns {m : PublicModel p} (reached : PublicReached p before m)
    (called : LinkCalled .DEFAULT False before.ifaceState.stack.link) (address : U32)
    (link : Std.Array U8 6#usize) : (PublicAsk.learnNeighbour4 address link : PublicAsk p).Returns before := by
  obtain ⟨told, heard, _⟩ := reached.pollTables.unblocked
  obtain ⟨_, _, learned, _⟩ := called.learned before.ifaceState.stack.last_now address link
  exact ⟨_, told, StackEffect.interface_learn_neighbour4_iff.mpr ⟨_, StackEffect.learn_neighbour4_of (above := sockets.SocketSet.Insts.Fictionet_stackUpper p.tcp p.udp)
    (s := before.ifaceState.stack) learned
    (IpEffect.ip_unblocked_effect (StackEffect.stackMem p.R p.MB) before.ifaceState.stack.ip) heard, rfl⟩⟩

#print axioms PublicCall.keeps_link
#print axioms PublicCall.keeps_linkCalled
#print axioms PublicAsk.learnNeighbour4_returns

end StackGlue.Poll
