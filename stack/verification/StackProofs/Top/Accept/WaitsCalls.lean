import IpLayer.Top.RecordHop4
import StackProofs.Effect.Iface.TellsSockets
import StackProofs.Top.Accept.CallsLeaveIp
import StackProofs.Top.Accept.SettledKept
import StackProofs.Top.Glue.PollNativeHardwareSetterFrame
import StackProofs.Top.Glue.PollPublicLearnNeighbourStage
import StackProofs.Top.Glue.PublicCallSets
import StackProofs.Top.Glue.WaitsEntered

/-! # What a transport put off waits: every public call

`WaitsIntake.public_call`: `WaitsStand` holds after every public call. A poll and the calls that set the stack are walked
here. Of the calls on the sockets alone the caller says that they keep the fact. A poll that sends may keep less
(`Within`), and the caller says that it ends with the whole. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerTop LinkLayerTop StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile} {Before Waits BeforeWithin Within : Stack p.R p.MB → p.Sockets → Prop}

/-- `set_ip_addrs` leaves the stack, or the sockets are about to be told. -/
private theorem given_addrs_entered {s next : p.Iface} {ss : p.Sockets} {cidrs answer}
    (stands : WaitsStand Waits s.stack ss) (ran : iface.InterfaceOf.give_ip_addrs s cidrs = ok (answer, next)) :
    if answer then WaitsEntered Waits next.stack ss else next.stack = s.stack := by
  rcases set_ip_addrs_made ran with ⟨-, rfl, rfl⟩ | ⟨_, _, _, _, _, _, _, -, -, -, -, ⟨-, rfl, rfl⟩ | ⟨-, configured⟩, rfl⟩
  · rfl
  · exact stands.same
  · unfold iface.InterfaceOf.configure at configured
    obtain ⟨⟨applied, _⟩, takes, made⟩ := Library.bind_ok_inv configured
    cases applied <;> cases Library.ok_inj made
    · exact (stack_configure_native_refused takes).1
    · exact stands.counted (stack_configure_preserves_config_gen_marked stands.marked takes)
        (stack_configure_config_gen_changes takes)

/-- **Every public call.** -/
theorem _root_.StackGlue.Poll.WaitsIntake.public_call (kept : WaitsIntake p Before Waits)
    (within : WaitsKept p BeforeWithin Within) (weaker : ∀ {a ss}, Before a ss → BeforeWithin a ss) {before after : p.State}
    {m : PublicModel p} (call : PublicCall p before after) (reached : PublicReached p before m)
    (stands : WaitsStand Waits before.ifaceState.stack before.sockets)
    (later : ∀ t : U64, before.ifaceState.stack.last_now.val < t.val →
      Before { before.ifaceState.stack with last_now := t } before.sockets)
    (sockets : call.setsStack = false → Waits before.ifaceState.stack after.sockets)
    (sent : PublicCall.isSendingPoll call = true → Within after.ifaceState.stack after.sockets →
      Waits after.ifaceState.stack after.sockets) :
    WaitsStand Waits after.ifaceState.stack after.sockets := by
  cases sets : call.setsStack with
  | false => rw [PublicCall.leaves_stack sets]; exact stands.sockets (sockets sets) (PublicCall.leaves_count sets)
  | true =>
  have carried := kept.toWaitsCarried
  have group {call : MulticastCall} {answer : Bool} {next : Stack p.R p.MB}
      (ran : call.run before.ifaceState.stack = ok (answer, next)) : WaitsStand Waits next before.sockets := by
    have same := ipNativeUnified_group_kept (before := before.ifaceState.stack) reached.lower.lower.ip ran
    unfold MulticastKept at same
    rw [same]
    exact stands.unmoved carried (.of_ip ⟨.refl _, groups_routed StackDriven.ipMem_laws, rfl, id⟩ rfl rfl) rfl
  have polls := within.polls m.base.medium
  have entered {eff timed cfg timestamp} := kept.entered (eff := eff) (timed := timed) (cfg := cfg)
    (timestamp := timestamp) stands reached.lower.ready later
  cases call
  case poll ran =>
    have held := polls.poll (fun advance routes => (entered advance routes).weaker weaker) rfl reached ran
    exact { held.stand with waits := sent rfl held.waits }
  case pollEgress ran =>
    have held := polls.poll_egress (fun advance routes => (entered advance routes).weaker weaker) rfl reached ran
    exact { held.stand with waits := sent rfl held.waits }
  case pollIngressSingle ran => exact (kept.intake.poll_ingress_single entered ran).stand
  case pollMaintenance ran => exact (kept.intake.poll_maintenance entered ran).stand
  case syncSockets ran => exact (carried.told_all stands.same ran).stand
  case setIpAddrs ran =>
    obtain ⟨gives, told⟩ := StackEffect.set_ip_addrs_ran ran
    have given := given_addrs_entered stands gives
    rcases told with ⟨rfl, rfl⟩ | ⟨rfl, syncs⟩
    · exact stands.unmoved carried (.copy (congrArg (·.link) given) (congrArg (·.ip) given)
        (congrArg (·.last_now) given) (congrArg (·.lookups) given)) (congrArg (·.config_gen) given)
    · exact (carried.told_all given syncs).stand
  case setAnyIp ran =>
    obtain ⟨sets, -, syncs⟩ := StackEffect.set_any_ip_ran ran
    unfold Stack.set_any_ip at sets
    obtain ⟨_, -, copied⟩ := Library.bind_ok_inv sets
    have changed := stack_copied_config_gen_changes copied
    exact (carried.told_all (stands.counted (stack_copied_config_gen_marked copied) changed) syncs).stand
  case joinGroup4 address _ _ ran => exact group (call := .join4 address) ran
  case joinGroup6 address _ _ ran => exact group (call := .join6 address) ran
  case leaveGroup4 address _ _ ran => exact group (call := .leave4 address) ran
  case leaveGroup6 address _ _ ran => exact group (call := .leave6 address) ran
  case setReceiveLimit ran =>
    unfold Stack.set_receive_limit at ran
    obtain ⟨_, limited, ran⟩ := Library.bind_ok_inv ran
    cases Library.ok_inj ran
    exact stands.unmoved carried (.of_link ⟨.set_receive_limit limited, .refl _, rfl, id⟩
      (set_receive_limit_timer limited) rfl) rfl
  case setReassemblyTimeout ran =>
    rcases StackEffect.set_reassembly_timeout_cases ran with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
    · exact stands.unmoved carried (.of_ip ⟨.refl _, reassembly_timeout_routed, rfl, id⟩ rfl rfl) rfl
    · exact stands
  case setHardwareAddr ran =>
    unfold Stack.set_hardware_addr at ran
    obtain ⟨⟨_, _⟩, set, ran⟩ := Library.bind_ok_inv ran
    cases Library.ok_inj ran
    exact stands.unmoved carried (.of_link ⟨.set_hardware_addr set, .refl _, rfl, id⟩ (set_hardware_addr_timer set) rfl) rfl
  case learnNeighbour4 ran =>
    obtain ⟨_, _, _, -, -, told, rfl⟩ := StackEffect.learn_neighbour4_ran ran
    have count := unblocked_keeps_config_gen told
    exact ⟨stands.marked, kept.told stands.waits told _, count ▸ stands.inStep⟩
  all_goals cases sets

#print axioms StackGlue.Poll.WaitsIntake.public_call

end StackAccept
