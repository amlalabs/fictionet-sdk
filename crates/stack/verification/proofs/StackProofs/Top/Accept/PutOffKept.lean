import StackProofs.Effect.SocketViewCalls
import StackProofs.Effect.InterfaceSettings
import StackProofs.Effect.Sockets.TcpConnect
import StackProofs.Top.Glue.PollNetStartInterface
import StackProofs.Acceptance.PublicNetStart
import StackProofs.Effect.Iface.TellsSockets
import StackProofs.Top.Accept.CallsLeaveIp
import StackProofs.Top.Accept.LookupsOver
import StackProofs.Top.Glue.PollIpIdle
import StackProofs.Top.Glue.PollNativeHardwareSetterFrame
import StackProofs.Top.Glue.PollPublicLearnNeighbourStage
import StackProofs.Top.Glue.PutOffWaitsPolls
import StackProofs.Top.Glue.PollPublicRoutesInstalled

/-! # What IP put off, Link still waits for: every public call

`PutOffWaits` holds of a new interface, and every public call keeps it. In a poll a lookup may be put off
(`PutOffHeld`); none is when the call ends. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerTop LinkLayerTop StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile}

/-- A new interface's IP waits for nothing. -/
theorem put_off_start {initial : p.State} (start : PublicNetStart p initial) (medium : fictionet_layer_link.Medium) :
    PutOffWaits medium initial.ifaceState.stack.link initial.ifaceState.stack.ip := by
  rw [start.iface]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, configured, same, _⟩ :=
    (iface_new_initial_facts _ _ _ _ _ _ _ _ _ start.ifaceNew).readback
  rw [same]
  have none_ := configured_no_wait configured
  exact .idle none_

/-- **Every public call keeps what IP put off waiting for Link.** -/
theorem PublicCall.keeps_put_off {before after : p.State} {m : PublicModel p} (call : PublicCall p before after)
    (reached : PublicReached p before m) (over : before.ifaceState.stack.lookups = .Last)
    (held : PutOffWaits m.base.medium before.ifaceState.stack.link before.ifaceState.stack.ip) :
    PutOffWaits m.base.medium after.ifaceState.stack.link after.ifaceState.stack.ip := by
  have still {next : stackOn! p.link p.ip} (same : next = before.ifaceState.stack) : PutOffWaits m.base.medium next.link next.ip :=
    same ▸ held
  have group {call : MulticastCall} {answer : Bool} {next : stackOn! p.link p.ip}
      (ran : call.run before.ifaceState.stack = ok (answer, next)) : PutOffWaits m.base.medium next.link next.ip := by
    have kept := ipNativeUnified_group_kept (before := before.ifaceState.stack) reached.lower.lower.ip ran
    unfold MulticastKept at kept
    rw [kept]
    exact held.ip (.host _)
  have configure {addressing answer} {next : p.Iface}
      (configured : iface.InterfaceOf.configure p.link.mem p.ip.mem before.ifaceState addressing = ok (answer, next)) :
      PutOffWaits m.base.medium next.stack.link next.stack.ip := by
    unfold iface.InterfaceOf.configure at configured
    obtain ⟨⟨applied, _⟩, configured, made⟩ := Library.bind_ok_inv configured
    have kept := held.configure configured
    cases applied <;> (obtain ⟨-, rfl⟩ := Library.ok_pair_inj made; exact kept)
  have polls := PutOffWaits.polls p m.base.medium
  obtain ⟨_, _, -, there⟩ := public_call_steps call reached
  have over (off : after.ifaceState.stack.lookups = .PutOff) : False :=
    nomatch (call.keeps_lookups_over reached over).symm.trans off
  cases call
  case poll ran => exact (polls.poll (PutOffWaits.entered held · ·) there.udp.carrier.table rfl reached ran).mono over
  case pollEgress ran =>
    exact (polls.poll_egress (PutOffWaits.entered held · ·) there.udp.carrier.table rfl reached ran).mono over
  case pollIngressSingle ran =>
    exact (polls.poll_ingress_single (PutOffWaits.entered held · ·) there.udp.carrier.table ran).mono over
  case pollAt ran => exact still (congrArg (·.stack) (PollAtRead.of_run ran).2)
  case pollDelay ran => exact still (congrArg (·.stack) (PollDelayRead.of_run ran).2)
  case setRoutes ran => exact still (set_routes_frame ran).1
  case setIpAddrs ran =>
    obtain ⟨given, gives, told⟩ := StackEffect.set_ip_addrs_ran ran
    have taken : PutOffWaits m.base.medium given.stack.link given.stack.ip := by
      rcases set_ip_addrs_made gives with ⟨-, -, same⟩ | ⟨_, _, _, _, _, _, _, -, -, -, -, takes, same⟩
      · exact still (congrArg (·.stack) same)
      rcases takes with ⟨-, rfl, rfl⟩ | ⟨-, configured⟩
      · subst same; exact held
      · have kept := configure configured
        subst same
        split <;> exact kept
    rcases told with ⟨-, rfl, -⟩ | ⟨-, tells⟩
    · exact taken
    · exact (polls.tell_ip_addrs (taken.mono False.elim) tells).mono over
  case applyRoutes waits ran => exact configure (reached.routes_due_configures (StackEffect.apply_routes_ran waits ran).1)
  case setAnyIp ran =>
    obtain ⟨_, set, ran⟩ := Library.bind_ok_inv (StackEffect.set_any_ip_ran ran).1
    obtain ⟨link, ip, -⟩ := copied_preserves_layers ran
    change PutOffWaits _ (Stack.link _) (Stack.ip _)
    rw [link, ip]
    exact held.ip (.set_any_ip set)
  case joinGroup4 address _ _ ran =>
    obtain ⟨_, took, rfl⟩ := StackEffect.interface_join_group4_iff.mp ran
    exact group (call := .join4 address) took
  case joinGroup6 address _ _ ran =>
    obtain ⟨_, took, rfl⟩ := StackEffect.interface_join_group6_iff.mp ran
    exact group (call := .join6 address) took
  case leaveGroup4 address _ _ ran =>
    obtain ⟨_, took, rfl⟩ := StackEffect.interface_leave_group4_iff.mp ran
    exact group (call := .leave4 address) took
  case leaveGroup6 address _ _ ran =>
    obtain ⟨_, took, rfl⟩ := StackEffect.interface_leave_group6_iff.mp ran
    exact group (call := .leave6 address) took
  case setReceiveLimit ran =>
    obtain ⟨_, took, rfl⟩ := StackEffect.interface_set_receive_limit_iff.mp ran
    obtain ⟨_, limited, took⟩ := Library.bind_ok_inv took
    cases Library.ok_inj took
    exact held.link (.set_receive_limit limited)
  case setReassemblyTimeout ran =>
    obtain ⟨_, took, rfl⟩ := StackEffect.interface_set_reassembly_timeout_iff.mp ran
    rcases StackEffect.set_reassembly_timeout_cases took with ⟨-, -, rfl⟩ | ⟨-, -, same⟩
    · exact held.ip (.host _)
    · exact still same
  case setHardwareAddr ran =>
    obtain ⟨_, took, rfl⟩ := StackEffect.interface_set_hardware_addr_iff.mp ran
    obtain ⟨⟨_, _⟩, set, took⟩ := Library.bind_ok_inv took
    cases Library.ok_inj took
    exact held.link (.set_hardware_addr set)
  case learnNeighbour4 ran =>
    obtain ⟨_, took, rfl⟩ := StackEffect.interface_learn_neighbour4_iff.mp ran
    exact .unblocked (stack_learn_neighbour4_told took).1
  case connect ran => exact still (congrArg (·.stack) (StackEffect.tcpSockets_connect_frame
    (StackEffect.tcp_view_connect _ ▸ ran)))
  all_goals exact held

#print axioms put_off_start
#print axioms PublicCall.keeps_put_off

end StackAccept
