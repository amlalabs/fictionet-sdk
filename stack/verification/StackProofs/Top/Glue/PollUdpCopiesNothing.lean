import StackProofs.Top.Glue.PollUdpRetainedSourceTransitionSpec

/-! # Runs of UDP that copy no configuration

Two events of UDP's retained form copy the stack's sources, addresses and sizes to UDP:
`.refresh` and `.configured (.configure _)`. `UdpCopiesNothing run` says a run holds neither. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

/-- No event of the run copies the stack's configuration to UDP. -/
def UdpCopiesNothing (run : List RetainedUdpEvent) : Prop :=
  ∀ event ∈ run, (∀ live, event ≠ .refresh live) ∧ ∀ live, event ≠ .configured (.configure live)

theorem UdpCopiesNothing.nil : UdpCopiesNothing [] := fun _ here => nomatch here

/-- One step of UDP's own form copies nothing. -/
theorem UdpCopiesNothing.pull (event : UdpPullEvent) : UdpCopiesNothing [.configured (.pull event)] := by
  intro copied here
  obtain rfl := List.mem_singleton.mp here
  exact ⟨fun _ no => (nomatch no), fun _ no => (nomatch no)⟩

#print axioms UdpCopiesNothing.pull

end StackGlue.Poll
