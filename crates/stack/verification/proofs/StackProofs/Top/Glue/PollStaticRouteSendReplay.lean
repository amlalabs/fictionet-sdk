import StackProofs.Top.Glue.PollEntryIpConfiguredState
import StackProofs.Top.Glue.PollEntryIpSettingEvents
import StackProofs.Top.Glue.PollEntryIpEvolvedState
import StackProofs.Top.Glue.PollNativeIpAdmissionMeaning
import IpLayer.Lemmas.SpecFields.StepSend

open Aeneas Aeneas.Std
open fictionet_layer_ip IpLayerHost IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackGlue.Poll

/-- The path of an IPv4 Redirect. -/
def redirectPathKey (rs rd : U32) (rt : U8) : PathKey :=
  ⟨false, natBytes 4 rs.val, natBytes 4 rd.val, rt.val⟩

end StackGlue.Poll
