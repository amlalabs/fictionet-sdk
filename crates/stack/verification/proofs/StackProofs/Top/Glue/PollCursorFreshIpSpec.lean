import StackProofs.Top.Glue.PollNativeIpEgressFixedClock
import StackProofs.Top.Glue.PollNativeIpAdmissionStack
import StackProofs.Top.Glue.PollEntryIpConfigNative
import IpLayer.Lemmas.V4.Refused
import IpLayer.Top.Routes.HeldAddress4
import IpLayer.Top.Admission.Class4
import IpLayer.Top.Routes.Select4
import IpLayer.Top.Fragment.FullTable
import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtuV4FragHeldSpec
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedV4Hop
import StackProofs.Top.Glue.PollEntryIpNativePrepareV4Send
import IpLayer.Lemmas.V4.Echo.V4Echo
import IpLayer.Top.Routed.PathsHop
import StackProofs.Top.Glue.PollEntryIpNativeMinMtuInv
import IpLayer.Lemmas.Redirect
import IpLayer.Lemmas.V4.Base.SpecDestChoice
import IpLayer.Lemmas.SpecFields.Deliver4
import IpLayer.Lemmas.SpecFields.HostPaths
import IpLayer.Lemmas.SpecFields.HostRules
import StackProofs.Top.Glue.RedirectLowGateway
import IpLayer.Top.Routed.StaticHop4
import IpLayer.Lemmas.V4.Reasm.V4Reassembled
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedV4FragNonFirst
import IpLayer.Lemmas.SpecFields.FragEvent4
import StackProofs.Top.Glue.PollEntryIpArriveClockLeaves
import StackProofs.Top.Glue.PollEntryIpNativeStepSettings
import StackProofs.Top.Glue.PollNativeReasmSweep
import IpLayer.Lemmas.V4.EndSlot
import IpLayer.Top.LaterClock
import IpLayer.Top.Error4.TimeExceeded
import StackProofs.Top.Glue.PollNativeKeyEndsLog
import IpLayer.Lemmas.Expire
import IpLayer.Lemmas.V4.Arrive.V4Fragment
import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtuV6Core
import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtuV6
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedV4FragHelpers
import StackProofs.Top.Glue.PollReassemblyDrop
import IpLayer.Lemmas.V4.Timeout
import IpLayer.Top.Error4.Cut
import IpLayer.Top.Error4.Whole
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedV6Expire
import IpLayer.Lemmas.Queue.Pop
import IpLayer.Lemmas.Queue.Front
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedHelpers
import IpLayer.Effect.Ip.Unblocked
import IpLayer.Effect.PathMtuClock
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedRefuse
import IpLayer.Lemmas.SpecFields.StepArrive
import IpLayer.Top.Join.RoomMade
import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtuRefuse
import StackProofs.Top.Glue.PollEntryIpNativeArrivalHighMtu
import StackProofs.Top.Glue.PollEntryIpNativeArrivalApply6
import StackProofs.Top.Glue.PollEntryIpNativePreparedEmit
import IpLayer.Lemmas.SpecFields.Read4
import IpLayer.Effect.V4.DeliverIcmp
import IpLayer.Top.Report4
import IpLayer.Lemmas.V4.Deliver.Answer4OfErrorKind
import IpLayer.Lemmas.V4.Deliver.V4DeliverAnswers
import IpLayer.Lemmas.V6.Send.V6ReportInnerSpec3
import IpLayer.Top.Join.RefusedOwedOnly
import IpLayer.Top.Join.HostParts

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open FictionetSpec.Ip FictionetSpec.Ip.Host
open IpLayerTop Machines Machines.Calls
open StackDriven.Prepare (ipLayer ipTakes)
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}


end StackGlue.Poll
