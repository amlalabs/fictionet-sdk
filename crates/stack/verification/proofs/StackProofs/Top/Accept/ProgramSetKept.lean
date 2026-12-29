import StackProofs.Acceptance.OnMemory
import StackProofs.Effect.SocketViewCalls
import StackProofs.Acceptance.ProgramCall
import StackProofs.Effect.Iface.TellsSockets
import StackProofs.Effect.InterfaceSettings
import StackProofs.Effect.Sockets.TcpConnect
import StackProofs.Effect.Stack.SetReceiveLimit
import StackProofs.Effect.SetReassemblyTimeout
import StackProofs.Top.Glue.PollNetTraceReached
import StackProofs.Top.Glue.PollPublicPollJoinGroups
import StackProofs.Top.Glue.PollPublicReachedSettingsAddressLimitConfigure
import StackProofs.Top.Glue.PollPublicReachedSettingsProgramSetKeep
import StackProofs.Top.Glue.PollPublicReachedSettingsIpFrames
import StackProofs.Top.Glue.PollNetTraceLimitAfterWake
import StackProofs.Top.Glue.PollNetTraceLimitAfterLists
import StackProofs.Top.Glue.PollNetTraceLimitAfterHardware
import StackProofs.Top.Glue.PollNetTraceLimitAfterLearn
import StackProofs.Top.Glue.PollPublicRoutesInstalled

/-! # What the program set of IP after a public call

`programSet` holds what the reads of groups and `any_ip` answer from. Only the four group calls write the
groups and only `set_any_ip` writes `any_ip`: the polls keep both by the walk of every IP call the stack
makes (`programSetKeeper`), the settings by their own frames, and the other calls return the stack they
were given.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackAccept

open StackGlue.Poll

private theorem configure_keeps {R MB : Usize} (set) : ConfigureKeepsIp lm R MB (ProgramSetIs set) :=
  fun _ _ _ _ _ _ _ _ ran held => (stack_configure_keeps_program_set ran).trans held

variable {p : PublicProfile}

/-- **After every public call but a group call** the program's settings of IP are the ones before it, with the
`any_ip` that `set_any_ip` asked. -/
theorem PublicCall.program_set_after {before after : p.State} {m : PublicModel p} (call : PublicCall p before after)
    (reached : PublicReached p before m) (other : ∀ change answer, shownBy call ≠ .group change answer) :
    programSet after.ifaceState.stack.ip.host =
      match shownBy call with
      | .anyIp on => programSet { before.ifaceState.stack.ip.host with
          config := { before.ifaceState.stack.ip.host.config with any_ip := on } }
      | _ => programSet before.ifaceState.stack.ip.host := by
  have keep := programSetKeeper (R := p.R) (MB := p.MB) (programSet before.ifaceState.stack.ip.host)
  have configure := configure_keeps (R := p.R) (MB := p.MB) (programSet before.ifaceState.stack.ip.host)
  have deferral {medium} : DeferralKeeps medium (ProgramSetIs (R := p.R) (MB := p.MB) (programSet before.ifaceState.stack.ip.host)) :=
    fun _ _ _ _ _ told => ((SameFitted.of (IpLayerTop.deferred_for_reads StackDriven.ipMem_laws told)).settled).keeps_program_set
  cases call
  case poll ran => exact poll_keeps_ip_property keep deferral ran (configure.begun rfl)
  case pollEgress ran => exact poll_egress_keeps_ip_property keep.toIpQuietKeeper deferral ran (configure.begun rfl)
  case pollIngressSingle ran => exact poll_ingress_single_keeps_ip_property keep ran (configure.begun rfl)
  case pollAt ran => exact congrArg (fun i : p.Iface => programSet i.stack.ip.host) (PollAtRead.of_run ran).2
  case pollDelay ran => exact congrArg (fun i : p.Iface => programSet i.stack.ip.host) (PollDelayRead.of_run ran).2
  case setIpAddrs ran =>
    change programSet _ = programSet _
    obtain ⟨given, gives, told⟩ := StackEffect.set_ip_addrs_ran ran
    have taken : programSet given.stack.ip.host = programSet before.ifaceState.stack.ip.host := by
      rcases set_ip_addrs_made gives with ⟨-, -, same⟩ | ⟨_, _, _, _, _, _, _, -, -, -, -, ⟨-, rfl, rfl⟩ | ⟨-, configured⟩, same⟩
      · rw [same]
      · rw [same]; rfl
      · have kept := configure.interface configured rfl
        rw [same]
        split <;> exact kept
    rcases told with ⟨-, rfl, -⟩ | ⟨-, tells⟩
    · exact taken
    · exact tell_ip_addrs_keeps_ip_property keep.toIpPullKeeper tells taken
  case setRoutes ran => exact congrArg (fun s : stackOn! p.link p.R p.MB => programSet s.ip.host) (set_routes_frame ran).1
  case applyRoutes waits ran =>
    exact configure.interface (reached.routes_due_configures (StackEffect.apply_routes_ran waits ran).1) rfl
  case setAnyIp ran => exact (stack_set_any_ip_six_fit (StackEffect.set_any_ip_ran ran).1).settled.programSet_eq
  case joinGroup4 => exact absurd rfl (other _ _)
  case joinGroup6 => exact absurd rfl (other _ _)
  case leaveGroup4 => exact absurd rfl (other _ _)
  case leaveGroup6 => exact absurd rfl (other _ _)
  case setReceiveLimit limit _ ran =>
    obtain ⟨next, took, rfl⟩ := StackEffect.interface_set_receive_limit_iff.mp ran
    have same : _ = next :=
      Library.ok_inj ((StackEffect.set_receive_limit_eq before.ifaceState.stack limit).symm.trans took)
    exact (congrArg (fun s : stackOn! p.link p.R p.MB => programSet s.ip.host) same).symm
  case setReassemblyTimeout ran =>
    obtain ⟨_, took, rfl⟩ := StackEffect.interface_set_reassembly_timeout_iff.mp ran
    change programSet _ = programSet _
    rcases StackEffect.set_reassembly_timeout_cases took with ⟨-, -, same⟩ | ⟨-, -, same⟩
    · rw [same]; rfl
    · rw [same]
  case setHardwareAddr ran =>
    obtain ⟨_, took, rfl⟩ := StackEffect.interface_set_hardware_addr_iff.mp ran
    rcases stack_set_hardware_addr_moves reached took with ⟨_, -, -, -, -, same, -⟩ | ⟨-, -, same, -⟩
    · have kept := congrArg (fun s : p.State => programSet s.ifaceState.stack.ip.host) same
      exact kept
    · have kept := congrArg (fun s : p.State => programSet s.ifaceState.stack.ip.host) same
      exact kept
  case learnNeighbour4 ran =>
    obtain ⟨_, took, rfl⟩ := StackEffect.interface_learn_neighbour4_iff.mp ran
    have kept := congrArg (fun s : stackOn! p.link p.R p.MB => programSet s.ip.host) (stack_learn_neighbour4_frame took)
    exact kept
  case connect ran =>
    have kept := congrArg (fun i : p.Iface => programSet i.stack.ip.host) (StackEffect.tcpSockets_connect_frame
      (StackEffect.tcp_view_connect _ ▸ ran))
    exact kept
  all_goals rfl

/-- The groups joined, and how many they are, after every public call but a group call. -/
theorem PublicCall.keeps_groups {before after : p.State} {m : PublicModel p} (call : PublicCall p before after)
    (reached : PublicReached p before m) (other : ∀ change answer, shownBy call ≠ .group change answer) :
    liveGroups4 after.ifaceState.stack.ip = liveGroups4 before.ifaceState.stack.ip ∧
      liveGroups6 after.ifaceState.stack.ip = liveGroups6 before.ifaceState.stack.ip ∧
      after.ifaceState.stack.ip.host.groups4_len.val = before.ifaceState.stack.ip.host.groups4_len.val ∧
      after.ifaceState.stack.ip.host.groups6_len.val = before.ifaceState.stack.ip.host.groups6_len.val := by
  have kept := PublicCall.program_set_after call reached other
  split at kept <;>
    (simp only [programSet, Prod.mk.injEq] at kept; exact ⟨kept.1, kept.2.1, congrArg Prod.fst kept.2.2.1, congrArg Prod.snd kept.2.2.1⟩)

/-- A group call leaves `any_ip`. -/
private theorem group_keeps_any_ip {before : p.State} {m : PublicModel p} (reached : PublicReached p before m)
    {call : IpLayerTop.MulticastCall} {answer : Bool} {next : stackOn! p.link p.R p.MB}
    (ran : call.run before.ifaceState.stack = ok (answer, next)) :
    next.ip.host.config.any_ip = before.ifaceState.stack.ip.host.config.any_ip := by
  have live := reached.lower.lower.ip
  have kept := ipNativeUnified_group_kept (before := before.ifaceState.stack) live ran
  unfold MulticastKept at kept
  have same := congrArg (fun s : stackOn! p.link p.R p.MB => s.ip.host.config.any_ip) kept
  exact same

/-- **`any_ip` after a public call.** -/
theorem PublicCall.any_ip_after {before after : p.State} {m : PublicModel p} (call : PublicCall p before after)
    (reached : PublicReached p before m) :
    after.ifaceState.stack.ip.host.config.any_ip =
      match shownBy call with
      | .anyIp on => on
      | _ => before.ifaceState.stack.ip.host.config.any_ip := by
  by_cases other : ∀ change answer, shownBy call ≠ .group change answer
  · have kept := PublicCall.program_set_after call reached other
    split at kept <;> (simp only [programSet, Prod.mk.injEq] at kept; simp_all)
  · cases call <;> simp only [shownBy, ne_eq, ProgramCall.group.injEq, reduceCtorEq, not_false_eq_true,
      implies_true, not_true_eq_false] at other
    case joinGroup4 group answer next ran =>
      obtain ⟨_, took, rfl⟩ := StackEffect.interface_join_group4_iff.mp ran
      exact group_keeps_any_ip reached (call := .join4 group) took
    case joinGroup6 group answer next ran =>
      obtain ⟨_, took, rfl⟩ := StackEffect.interface_join_group6_iff.mp ran
      exact group_keeps_any_ip reached (call := .join6 group) took
    case leaveGroup4 group answer next ran =>
      obtain ⟨_, took, rfl⟩ := StackEffect.interface_leave_group4_iff.mp ran
      exact group_keeps_any_ip reached (call := .leave4 group) took
    case leaveGroup6 group answer next ran =>
      obtain ⟨_, took, rfl⟩ := StackEffect.interface_leave_group6_iff.mp ran
      exact group_keeps_any_ip reached (call := .leave6 group) took

#print axioms PublicCall.keeps_groups
#print axioms PublicCall.any_ip_after

end StackAccept
