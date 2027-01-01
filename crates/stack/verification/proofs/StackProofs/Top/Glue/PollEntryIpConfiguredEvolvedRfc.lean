import IpLayer.Top.Form.Stays
import IpLayer.Top.Runs.AnyStart
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedInv
import StackProofs.Top.Glue.PollEntryIpCommitNative
import StackProofs.Top.Glue.PollNativeIpAdmissionMeaning
import StackProofs.Top.Glue.PollEntryIpPlaces6
import StackProofs.Top.Glue.PollPublicReachedSettingsAddressLimitConfigure

/-! A call that keeps what the settings do not name keeps the limits of the tables. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

section EvolvedRelation

variable {im : IpMemory}

theorem IpConfigAuxPreserved.tableLimitsEq {before after : StackDriven.IpState im}
    (kept : IpConfigAuxPreserved before after) : tableLimits after.host = tableLimits before.host := by
  rw [tableLimits, kept.addressLimitsEq, kept.routeLimitsEq]
  rfl

end EvolvedRelation

end StackGlue.Poll
