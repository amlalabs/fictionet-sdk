import IpLayer.Top.RecordHop4
import StackProofs.Effect.Iface.TellsSockets
import StackProofs.Top.Accept.CallsLeaveIp
import StackProofs.Top.Accept.SettledKept
import StackProofs.Top.Glue.PollNativeHardwareSetterFrame
import StackProofs.Top.Glue.PollPublicLearnNeighbourStage
import StackProofs.Top.Glue.PublicCallSets
import StackProofs.Top.Glue.WaitsEntered
import StackProofs.Top.Glue.PollPublicRoutesInstalled

/-! # What a transport put off waits: every public call

`WaitsKept.public_call`: `WaitsStand` holds after every public call. A poll and the calls that set the stack are walked
here. Of the calls on the sockets alone the caller says that they keep the fact. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerTop LinkLayerTop StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile} {Before Waits : stackOn! p.link p.ip → p.Sockets → Prop}

/-- `configure` leaves the stack, or the sockets are about to be told. -/
private theorem configured_entered {s next : p.Iface} {ss : p.Sockets} {addressing answer}
    (stands : WaitsStand Waits s.stack ss) (configured : iface.InterfaceOf.configure p.link.mem p.ip.mem s addressing = ok (answer, next)) :
    if answer then WaitsEntered Waits next.stack ss else next.stack = s.stack := by
  unfold iface.InterfaceOf.configure at configured
  obtain ⟨⟨applied, _⟩, takes, made⟩ := Library.bind_ok_inv configured
  cases applied <;> cases Library.ok_inj made
  · exact (stack_configure_native_refused takes).1
  · exact stands.counted (stack_configure_preserves_config_gen_marked stands.marked takes)
      (stack_configure_config_gen_changes takes)

/-- `set_ip_addrs` leaves the stack, or the sockets are about to be told. -/
private theorem given_addrs_entered {s next : p.Iface} {ss : p.Sockets} {cidrs answer}
    (stands : WaitsStand Waits s.stack ss) (ran : iface.InterfaceOf.give_ip_addrs p.link.mem p.ip.mem s cidrs = ok (answer, next)) :
    if answer then WaitsEntered Waits next.stack ss else next.stack = s.stack := by
  rcases set_ip_addrs_made ran with ⟨-, rfl, rfl⟩ | ⟨_, _, _, _, _, _, _, -, -, -, -, ⟨-, rfl, rfl⟩ | ⟨-, configured⟩, rfl⟩
  · rfl
  · exact stands.same
  · have entered := configured_entered stands configured
    cases answer <;> exact entered

/-- **Every public call.** -/
theorem _root_.StackGlue.Poll.WaitsKept.public_call (kept : WaitsKept p Before Waits) {before after : p.State} {m : PublicModel p} (call : PublicCall p before after) (reached : PublicReached p before m)
    (stands : WaitsStand Waits before.ifaceState.stack before.sockets)
    (later : ∀ t : U64, before.ifaceState.stack.last_now.val < t.val →
      Before { before.ifaceState.stack with last_now := t } before.sockets)
    (sockets : call.setsStack = false → Waits before.ifaceState.stack after.sockets) :
    WaitsStand Waits after.ifaceState.stack after.sockets := by
  cases sets : call.setsStack with
  | false => rw [PublicCall.leaves_stack sets]; exact stands.sockets (sockets sets) (PublicCall.leaves_count sets)
  | true =>
  have carried := kept.toWaitsCarried
  have group {call : MulticastCall} {answer : Bool} {next : stackOn! p.link p.ip}
      (ran : call.run before.ifaceState.stack = ok (answer, next)) : WaitsStand Waits next before.sockets := by
    have same := ipNativeUnified_group_kept (before := before.ifaceState.stack) reached.lower.lower.ip ran
    unfold MulticastKept at same
    rw [same]
    exact stands.untold carried ⟨.refl _, groups_routed StackDriven.ipMem_laws, rfl, id, rfl, id⟩ rfl
  have polls := kept.polls m.base.medium
  obtain ⟨_, _, -, there⟩ := public_call_steps call reached
  have entered {eff timed cfg timestamp} := kept.entered (eff := eff) (timed := timed) (cfg := cfg)
    (timestamp := timestamp) stands reached.lower.ready later
  cases call
  case poll ran => exact (polls.poll entered there.udp.carrier.table rfl reached ran).stand
  case pollEgress ran => exact (polls.poll_egress entered there.udp.carrier.table rfl reached ran).stand
  case pollIngressSingle ran => exact (kept.intake.poll_ingress_single entered there.udp.carrier.table ran).stand
  case setIpAddrs ran =>
    obtain ⟨_, gives, told⟩ := StackEffect.set_ip_addrs_ran ran
    have given := given_addrs_entered stands gives
    rcases told with ⟨rfl, rfl, rfl⟩ | ⟨rfl, tells⟩
    · exact stands.untold carried (.copy (congrArg (·.link) given) (congrArg (·.ip) given)
        (congrArg (·.last_now) given) (congrArg (·.lookups) given)) (congrArg (·.config_gen) given)
    · exact (kept.intake.tell_ip_addrs (WaitsEntered.clocked kept.toWaitsIntake given) tells).stand
  case applyRoutes waits ran =>
    obtain ⟨due, syncs⟩ := StackEffect.apply_routes_ran waits ran
    exact (carried.told_all (configured_entered stands (reached.routes_due_configures due)) syncs).stand
  case setAnyIp ran =>
    obtain ⟨sets, -, syncs⟩ := StackEffect.set_any_ip_ran ran
    unfold Stack.set_any_ip at sets
    obtain ⟨_, -, copied⟩ := Library.bind_ok_inv sets
    have changed := stack_copied_config_gen_changes copied
    exact (carried.told_all (stands.counted (stack_copied_config_gen_marked copied) changed) syncs).stand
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
    unfold Stack.set_receive_limit at took
    obtain ⟨_, limited, took⟩ := Library.bind_ok_inv took
    cases Library.ok_inj took
    exact stands.untold carried ⟨.set_receive_limit limited, .refl _, rfl, id, rfl, (·.set_receive_limit limited)⟩ rfl
  case setReassemblyTimeout ran =>
    obtain ⟨_, took, rfl⟩ := StackEffect.interface_set_reassembly_timeout_iff.mp ran
    rcases StackEffect.set_reassembly_timeout_cases took with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
    · exact stands.untold carried ⟨.refl _, reassembly_timeout_routed, rfl, id, rfl, id⟩ rfl
    · exact stands
  case setHardwareAddr ran =>
    obtain ⟨_, took, rfl⟩ := StackEffect.interface_set_hardware_addr_iff.mp ran
    unfold Stack.set_hardware_addr at took
    obtain ⟨⟨_, _⟩, set, took⟩ := Library.bind_ok_inv took
    cases Library.ok_inj took
    exact stands.untold carried ⟨.set_hardware_addr set, .refl _, rfl, id, rfl, (·.set_hardware_addr set)⟩ rfl
  case learnNeighbour4 ran =>
    obtain ⟨_, took, rfl⟩ := StackEffect.interface_learn_neighbour4_iff.mp ran
    obtain ⟨_, _, _, -, -, told, rfl⟩ := StackEffect.learn_neighbour4_ran took
    have count := unblocked_keeps_config_gen told
    exact ⟨stands.marked, kept.told stands.waits told _, count ▸ stands.inStep⟩
  all_goals cases sets

#print axioms StackGlue.Poll.WaitsKept.public_call

end StackAccept
