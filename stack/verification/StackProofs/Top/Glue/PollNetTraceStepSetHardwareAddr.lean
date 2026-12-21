import StackProofs.Top.Glue.PollNetTraceStationCallStep

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `setHardwareAddr` moves a reached state to a reached state: the station change on Ethernet
with an address that is neither zero nor a group, and nothing in every other case. -/
theorem PublicCall.setHardwareAddr_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model) {address : Option (Std.Array U8 6#usize)} {answer : Bool}
    {next : Stack p.R p.MB} (ran : Stack.set_hardware_addr before.ifaceState.stack address = ok (answer, next)) :
    (PublicCall.setHardwareAddr (p := p) (before := before) address answer next ran :
      PublicCall p before (before.withStack next)).Steps model := by
  rcases stack_set_hardware_addr_moves reached ran with ⟨_, valid, rfl, _, _, _, after⟩ | ⟨_, _, after⟩
  · exact ⟨_, _, station_valid (station_individual valid) _ rfl rfl, after⟩
  · exact .quiet rfl after

#print axioms PublicCall.setHardwareAddr_steps

end StackGlue.Poll
