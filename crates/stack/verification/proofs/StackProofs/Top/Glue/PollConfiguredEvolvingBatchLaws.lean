import StackProofs.Top.Glue.PollConfiguredEvolvingLinkLaws
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedRfc
import StackProofs.Top.Glue.PollEntryIpConfiguredMtu
import StackProofs.Top.Glue.PollConfiguredIpCommit

/-! Native configuration batch laws for the evolving poll relations. -/

open Aeneas Aeneas.Std Result fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open FictionetSpec.Ip.Host UdpLayerTop
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {lm : _root_.Link.Calls.LinkMemory} {im : IpMemory}

/-- The native whole-configuration batch law follows from the exact evolved
IP commit replay. -/
theorem ipConfigureCommitStep_of_evolvedRel
    (c : Config) (e4 : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six : StartSix) (ctor : Whole.State → Prop) :
    IpConfigureCommitStep (lm := lm) (im := im) (IpEvolvedRel c e4 g4 g6 six ctor) := by
  intro before out addrs4 addrs4Len addrs6 addrs6Len routing log history related returned
  obtain ⟨_, _, _, _, _, _, after⟩ := related.configure_result returned
  exact ⟨_, after⟩

#print axioms configuredLinkStagedClockLaws
#print axioms ipConfigureCommitStep_of_evolvedRel

end StackGlue.Poll
