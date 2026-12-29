import StackProofs.Acceptance.OnMemory
import LinkLayer.Top.StateReads
import LinkLayer.Top.ToldAll
import StackProofs.Effect.Iface.TellsSockets
import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Glue.PollNetTraceAddressesGiven
import StackProofs.Top.Glue.PollNetTraceStart
import StackProofs.Top.Glue.PollNetTraceStepPollAt
import StackProofs.Top.Glue.PollNetTraceStepPollDelay
import StackProofs.Top.Glue.PollPublicPollJoinCalls
import StackProofs.Top.Glue.PollPublicPollJoinGroups
import StackProofs.Top.Glue.PollPublicPollJoinLaws
import StackProofs.Top.Glue.PollPublicPollJoinSingle
import StackProofs.Top.Glue.PollReturnsNeighbour
import StackProofs.Top.Glue.PollPublicRoutesInstalled

/-! # Between two calls Link owes IP no report that an address is assigned

The last pull of a poll takes every such report to IP and the sends after it add none, and a setting adds none
(`PublicCall.owes_no_report`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open LinkLayerState LinkLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {before after : p.State} {m : PublicModel p}

/-- An addressing that is taken or refused leaves Link with none. -/
private theorem PublicReached.configured_owes_no_report (reached : PublicReached p before m) (ethernet : m.base.medium = .Ethernet)
    (none_ : ∀ a, ¬ AssignedOwed before.ifaceState.stack.link a) {addressing answer} {given : p.Iface}
    (configured : iface.InterfaceOf.configure p.link.mem before.ifaceState addressing = ok (answer, given)) :
    ∀ a, ¬ AssignedOwed given.stack.link a := by
  have told : ToldAll before.ifaceState.stack.link :=
    ⟨reached.lower.called, reached.lower.medium.trans ethernet, none_⟩
  unfold iface.InterfaceOf.configure at configured
  obtain ⟨⟨applied, _⟩, stack, made⟩ := Library.bind_ok_inv configured
  cases applied with
  | false =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj made
    rw [(stack_configure_native_refused stack).1]
    exact none_
  | true =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj made
    exact (stack_configure_keeps_link (P := ToldAll) .address4 .set_ipv4_broadcasts (fun plain told => told.request plain)
      stack told).none_owed

/-- Taking a list of addresses leaves Link with none. -/
theorem PublicReached.given_owes_no_report (reached : PublicReached p before m) (ethernet : m.base.medium = .Ethernet)
    (none_ : ∀ a, ¬ AssignedOwed before.ifaceState.stack.link a) {cidrs : Slice fictionet_core.addresses.Cidr}
    {answer : Bool} {given : p.Iface} (gives : iface.InterfaceOf.give_ip_addrs p.link.mem before.ifaceState cidrs = ok (answer, given)) :
    ∀ a, ¬ AssignedOwed given.stack.link a := by
  rcases set_ip_addrs_made gives with ⟨-, -, rfl⟩ | ⟨_, _, _, _, _, _, _, -, -, -, -, takes, rfl⟩
  · exact none_
  rcases takes with ⟨-, rfl, rfl⟩ | ⟨-, configured⟩
  · exact none_
  have kept := reached.configured_owes_no_report ethernet none_ configured
  cases answer <;> exact kept

/-- **Every public call leaves Link with no report for IP that an address is assigned**, on Ethernet. -/
theorem PublicCall.owes_no_report (call : PublicCall p before after) (reached : PublicReached p before m)
    (ethernet : m.base.medium = .Ethernet) (none_ : ∀ a, ¬ AssignedOwed before.ifaceState.stack.link a) :
    ∀ a, ¬ AssignedOwed after.ifaceState.stack.link a := by
  have told : ToldAll before.ifaceState.stack.link :=
    ⟨reached.lower.called, reached.lower.medium.trans ethernet, none_⟩
  have rests {s : p.Iface} (at_ : LinkRests s) (a : U128) : ¬ AssignedOwed s.stack.link a := at_.told a
  have pulled_ {s : p.Iface} (at_ : LinkPulled s) : LinkRests s := at_.1.tests.emptied at_.2
  have still {next : stackOn! p.link p.R p.MB} (same : next.link = before.ifaceState.stack.link) (a : U128) :
      ¬ AssignedOwed next.link a := same ▸ none_ a
  have group {call : IpLayerTop.MulticastCall} {answer : Bool} {next : stackOn! p.link p.R p.MB}
      (ran : call.run before.ifaceState.stack = ok (answer, next)) (a : U128) : ¬ AssignedOwed next.link a := by
    have kept := ipNativeUnified_group_kept (before := before.ifaceState.stack) reached.lower.lower.ip ran
    unfold MulticastKept at kept
    exact still (congrArg (·.link) kept) a
  cases call
  case poll timestamp answer ran =>
    obtain ⟨_, _, _, _, entry, loop, -, -, same, -⟩ :=
      (public_poll_run_iff p.driver p.tcp p.udp before after timestamp answer).1 ran
    obtain ⟨_, _, _, _, _, ⟨-, pulled⟩, _⟩ := public_poll_before_egress_ran (public_poll_step_laws p) entry reached
    exact rests (same ▸ egress_loop_keeps_link link_rests_sends loop (pulled_ pulled))
  case pollEgress ran =>
    obtain ⟨_, _, _, _, _, _, _, _, _, run⟩ := (standalone_egress_run_iff p.driver p.tcp p.udp).mp ran
    obtain ⟨_, _, _, _, _, ⟨-, pulled⟩, _⟩ := public_standalone_egress_entered (public_poll_step_laws p) reached run
    have settled := egress_loop_keeps_link link_rests_sends run.loop (pulled_ pulled)
    rw [run.final]
    exact rests settled
  case pollIngressSingle ran =>
    obtain ⟨_, _, _, _, _, at_, _⟩ := PublicCall.pollIngressSingle_made (public_poll_step_laws p) reached ran
    exact rests (pulled_ at_)
  case pollAt ran => exact still (congrArg (·.stack.link) (PollAtRead.of_run ran).2)
  case pollDelay ran => exact still (congrArg (·.stack.link) (PollDelayRead.of_run ran).2)
  case setRoutes ran => exact still (congrArg (·.link) (set_routes_frame ran).1)
  case setIpAddrs ran =>
    obtain ⟨_, gives, ⟨-, rfl, -⟩ | ⟨-, tells⟩⟩ := StackEffect.set_ip_addrs_ran ran
    · exact reached.given_owes_no_report ethernet none_ gives
    · obtain ⟨_, there⟩ := reached.given gives
      obtain ⟨_, _, _, _, _, ⟨⟨-, at_⟩, -⟩, _⟩ := public_told_ran (public_poll_step_laws p) there tells
      exact rests (pulled_ at_)
  case applyRoutes waits ran =>
    exact reached.configured_owes_no_report ethernet none_ (reached.routes_due_configures (StackEffect.apply_routes_ran waits ran).1)
  case setAnyIp ran =>
    obtain ⟨_, _, ran⟩ := Library.bind_ok_inv (StackEffect.set_any_ip_ran ran).1
    exact still (copied_preserves_layers ran).1
  case setReceiveLimit ran =>
    obtain ⟨_, took, rfl⟩ := StackEffect.interface_set_receive_limit_iff.mp ran
    exact (told.set_receive_limit (stack_set_receive_limit_call took)).none_owed
  case setHardwareAddr ran =>
    obtain ⟨_, took, rfl⟩ := StackEffect.interface_set_hardware_addr_iff.mp ran
    exact (told.set_hardware_addr (stack_set_hardware_addr_call took)).none_owed
  case learnNeighbour4 ran =>
    obtain ⟨_, took, rfl⟩ := StackEffect.interface_learn_neighbour4_iff.mp ran
    obtain ⟨_, took⟩ := stack_learn_neighbour4_call took
    obtain ⟨_, _, again, learned⟩ := told.called.learned before.ifaceState.stack.last_now _ _
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj (took.symm.trans again)
    exact (told.learned (told.called.learn took) learned).none_owed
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
  case setReassemblyTimeout ran =>
    obtain ⟨_, took, rfl⟩ := StackEffect.interface_set_reassembly_timeout_iff.mp ran
    rcases StackEffect.set_reassembly_timeout_cases took with ⟨-, -, rfl⟩ | ⟨-, -, same⟩
    · exact none_
    · exact still (congrArg (·.link) same)
  case connect ran => exact still (congrArg (·.stack.link) (StackEffect.tcpSockets_connect_frame
    (StackEffect.tcp_view_connect _ ▸ ran)))
  all_goals exact none_

end StackGlue.Poll
