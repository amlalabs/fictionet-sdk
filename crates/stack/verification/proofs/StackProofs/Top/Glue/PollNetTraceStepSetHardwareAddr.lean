import StackProofs.Effect.InterfaceSettings
import StackProofs.Top.Glue.PollNetTraceStationCallStep
import StackProofs.Top.Glue.PollNetTraceSaw

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

open LinkLayerForm

namespace StackGlue.Poll

/-- `setHardwareAddr` on Ethernet, given an address that is neither zero nor a group, answers yes and shows
one event of Link, the new station address. In every other case it shows nothing and changes nothing, and
answers yes only on bare IP given no address. -/
theorem PublicCall.setHardwareAddr_shows {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model) {address : Option (Std.Array U8 6#usize)} {answer : Bool}
    {next : p.Iface} (ran : iface.settings.InterfaceOf.set_hardware_addr p.link.mem p.ip.mem before.ifaceState address = ok (answer, next)) :
    let call : PublicCall p before (before.withIface next) := .setHardwareAddr address answer next ran
    (∃ (station : Std.Array U8 6#usize) (valid : LinkEffect.isInvalidEthAddress .Ethernet station = false),
      address = some station ∧ before.ifaceState.stack.link.medium = .Ethernet ∧ answer = true ∧
      ∃ after, call.Valid p model after [.linkStep (setAddressEv station (station_individual valid))] ∧
        PublicReached p (before.withIface next) after) ∨
    ((answer = true ↔ before.ifaceState.stack.link.medium = .Ip ∧ address = none) ∧
      (before.ifaceState.stack.link.medium = .Ethernet →
        ∀ station, address = some station → LinkEffect.isInvalidEthAddress .Ethernet station = true) ∧
      before.withIface next = before ∧ call.Valid p model model [] ∧
      PublicReached p (before.withIface next) model) := by
  obtain ⟨_, took, rfl⟩ := StackEffect.interface_set_hardware_addr_iff.mp ran
  rcases stack_set_hardware_addr_moves reached took with
    ⟨station, valid, given, medium, yes, _, after⟩ | ⟨answered, refused, same, after⟩
  · exact .inl ⟨station, valid, given, medium, yes, _, station_valid (station_individual valid) _ rfl rfl, after⟩
  · exact .inr ⟨answered, refused, same, .quiet _ rfl rfl, after⟩

/-- `setHardwareAddr` made the step `SettingOf` names: the one event of Link on Ethernet given an address
that is neither zero nor a group, and nothing in every other case. -/
theorem PublicCall.setHardwareAddr_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model) {address : Option (Std.Array U8 6#usize)} {answer : Bool}
    {next : p.Iface} (ran : iface.settings.InterfaceOf.set_hardware_addr p.link.mem p.ip.mem before.ifaceState address = ok (answer, next)) :
    (PublicCall.setHardwareAddr (p := p) (before := before) address answer next ran : PublicCall p before
      (before.withIface next)).StepsSaw model := by
  obtain ⟨_, took, rfl⟩ := StackEffect.interface_set_hardware_addr_iff.mp ran
  rcases stack_set_hardware_addr_moves reached took with
    ⟨station, valid, given, medium, yes, -, after⟩ | ⟨-, refused, -, after⟩
  · exact .setting (station_valid (station_individual valid) _ rfl rfl) after
      (Or.inl ⟨station, valid, given, medium, yes, rfl, rfl⟩)
  · exact .setting (.quiet _ rfl rfl) after
      (Or.inr ⟨fun station given medium => refused medium station given, rfl, rfl⟩)

#print axioms PublicCall.setHardwareAddr_shows
#print axioms PublicCall.setHardwareAddr_steps

end StackGlue.Poll
