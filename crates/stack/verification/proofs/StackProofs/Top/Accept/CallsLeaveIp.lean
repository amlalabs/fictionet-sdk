import StackProofs.Acceptance.OnMemory
import StackProofs.Effect.SocketViewCalls
import StackProofs.Effect.Sockets.TcpConnect
import StackProofs.Effect.InterfaceSettings
import IpLayer.Top.PutOff
import IpLayer.Top.SettersKept
import StackProofs.Effect.Iface.TellsSockets
import StackProofs.Effect.Stack.SetReceiveLimit
import StackProofs.Effect.SetReassemblyTimeout
import StackProofs.Top.Glue.PollNativeLowerIpFrame
import StackProofs.Top.Glue.PollNetTraceLimitAfterHardware
import StackProofs.Top.Glue.PollNetTraceLimitAfterLearn
import StackProofs.Top.Glue.PollNetTraceLimitAfterWake
import StackProofs.Top.Glue.PollNetTraceReached
import StackProofs.Top.Glue.PollPublicPollJoinGroups
import StackProofs.Top.Glue.PollPublicReachedSettingsAddressLimitConfigure

/-! # What the calls that are no poll leave of IP

`heldByIp` is the state of IP that only a poll or a new list of addresses changes. The other calls start no wait of IP
either, and `learn_neighbour4` ends one. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerTop StackGlue.Poll

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackAccept

/-- The errors counted, the IPv4 settings, the Redirect in force and the reassemblies. -/
def heldByIp {R MB : Usize} (ip : StackDriven.IpState R MB) := (ip.host.limit4, held4 ip.host, ip.reasm)

/-- `ip'` has what `heldByIp` names from `ip`, and waits for nothing if `ip` did not. -/
def LeavesIp {R MB : Usize} (ip ip' : StackDriven.IpState R MB) : Prop := heldByIp ip' = heldByIp ip ∧ IpKept NoWait ip ip'

variable {p : PublicProfile}

private theorem same_leaves {R MB : Usize} {before after : stackOn! lm R MB} (same : after = before) : LeavesIp before.ip after.ip :=
  same ▸ ⟨rfl, id⟩

private theorem group_leaves {before : p.State} {m : PublicModel p} (reached : PublicReached p before m)
    {call : MulticastCall} {answer : Bool} {next : stackOn! p.link p.R p.MB}
    (ran : call.run before.ifaceState.stack = ok (answer, next)) : LeavesIp before.ifaceState.stack.ip next.ip := by
  have kept := ipNativeUnified_group_kept (before := before.ifaceState.stack) reached.lower.lower.ip ran
  unfold MulticastKept at kept
  rw [kept]
  exact ⟨rfl, id⟩

private theorem any_ip_leaves {before after : stackOn! p.link p.R p.MB} {any_ip : Bool} (ran : Stack.set_any_ip p.link.mem before any_ip = ok after) :
    LeavesIp before.ip after.ip := by
  have limit := (stack_set_any_ip_six_fit ran).limit4_eq
  obtain ⟨_, set, ran⟩ := Library.bind_ok_inv ran
  have ⟨host, reasm, retry, deferred⟩ := set_any_ip_kept set
  rw [(copied_preserves_layers ran).2.1] at limit ⊢
  exact ⟨congrArg₂ Prod.mk limit (congrArg₂ Prod.mk host reasm),
    fun waits => ⟨retry.trans waits.1, deferred.trans waits.2⟩⟩

/-- **Every public call but the polls, `set_ip_addrs` and `apply_routes` leaves this state of IP.** -/
theorem PublicCall.leaves_ip {before after : p.State} {m : PublicModel p} (call : PublicCall p before after)
    (reached : PublicReached p before m) :
    match call with
    | .poll .. | .pollIngressSingle .. | .pollEgress .. | .setIpAddrs .. | .applyRoutes .. => True
    | _ => LeavesIp before.ifaceState.stack.ip after.ifaceState.stack.ip := by
  cases call
  case poll | pollIngressSingle | pollEgress | setIpAddrs | applyRoutes => trivial
  case pollAt ran => exact same_leaves (congrArg (·.stack) (PollAtRead.of_run ran).2)
  case pollDelay ran => exact same_leaves (congrArg (·.stack) (PollDelayRead.of_run ran).2)
  case setRoutes ran => exact same_leaves (set_routes_frame ran).1
  case setAnyIp ran => exact any_ip_leaves (StackEffect.set_any_ip_ran ran).1
  case joinGroup4 group _ _ ran =>
    obtain ⟨_, took, rfl⟩ := StackEffect.interface_join_group4_iff.mp ran
    exact group_leaves reached (call := .join4 group) took
  case joinGroup6 group _ _ ran =>
    obtain ⟨_, took, rfl⟩ := StackEffect.interface_join_group6_iff.mp ran
    exact group_leaves reached (call := .join6 group) took
  case leaveGroup4 group _ _ ran =>
    obtain ⟨_, took, rfl⟩ := StackEffect.interface_leave_group4_iff.mp ran
    exact group_leaves reached (call := .leave4 group) took
  case leaveGroup6 group _ _ ran =>
    obtain ⟨_, took, rfl⟩ := StackEffect.interface_leave_group6_iff.mp ran
    exact group_leaves reached (call := .leave6 group) took
  case setReceiveLimit limit _ ran =>
    obtain ⟨_, took, rfl⟩ := StackEffect.interface_set_receive_limit_iff.mp ran
    cases Library.ok_inj ((StackEffect.set_receive_limit_eq before.ifaceState.stack limit).symm.trans took)
    exact ⟨rfl, id⟩
  case setReassemblyTimeout ran =>
    obtain ⟨_, took, rfl⟩ := StackEffect.interface_set_reassembly_timeout_iff.mp ran
    rcases StackEffect.set_reassembly_timeout_cases took with ⟨-, -, rfl⟩ | ⟨-, -, same⟩
    · exact ⟨rfl, id⟩
    · exact same_leaves same
  case setHardwareAddr ran =>
    obtain ⟨_, took, rfl⟩ := StackEffect.interface_set_hardware_addr_iff.mp ran
    rcases stack_set_hardware_addr_moves reached took with ⟨_, -, -, -, -, same, -⟩ | ⟨-, -, same, -⟩
    all_goals
      change LeavesIp _ (EgressState.withStack before _).ifaceState.stack.ip
      rw [same]
      exact ⟨rfl, id⟩
  case learnNeighbour4 ran =>
    obtain ⟨_, took, rfl⟩ := StackEffect.interface_learn_neighbour4_iff.mp ran
    change LeavesIp _ (Stack.ip _)
    rw [stack_learn_neighbour4_frame took]
    exact ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩
  case connect ran => exact same_leaves (congrArg (·.stack) (StackEffect.tcpSockets_connect_frame
    (StackEffect.tcp_view_connect _ ▸ ran)))
  all_goals exact ⟨rfl, id⟩

#print axioms PublicCall.leaves_ip

end StackAccept
