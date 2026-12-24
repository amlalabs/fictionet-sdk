import StackProofs.Top.Glue.PollPublicPollJoinRoutesReached
import StackProofs.Top.Glue.PollNetTraceReplay

/-! # What a configuration shows has no device call and no frame -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerTop
open LinkLayerForm

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

open PublicObservation in
/-- What a configuration shows has no device call and no frame. -/
theorem configurationSeen_quiet (link : List LinkConfigEv) (ip : List IpNativeRoutedEv) :
    device (configurationSeen (p := p) link ip) = [] ∧ framesRead (configurationSeen (p := p) link ip) = [] ∧
      framesOverLimit (configurationSeen (p := p) link ip) = [] ∧
      linkDeviceFrames (links (configurationSeen (p := p) link ip)) =
        deviceLinkFrames (configurationSeen (p := p) link ip) := by
  obtain ⟨_, _, links, _, _, _, _, _, _, frames⟩ := configurationSeen_reads (p := p) link ip
  refine ⟨?_, ?_, ?_, by rw [links, frames]; rfl⟩ <;>
    simp [configurationSeen, device, framesRead, framesOverLimit, List.filterMap_append, List.filterMap_map]

#print axioms configurationSeen_quiet

end StackGlue.Poll
