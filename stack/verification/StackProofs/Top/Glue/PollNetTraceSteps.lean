import StackProofs.Top.Glue.PollNetTraceStepPoll
import StackProofs.Top.Glue.PollNetTraceStepAccept
import StackProofs.Top.Glue.PollNetTraceStepPollIngressSingle
import StackProofs.Top.Glue.PollNetTraceStepPollEgress
import StackProofs.Top.Glue.PollNetTraceStepPollMaintenance
import StackProofs.Top.Glue.PollNetTraceStepSyncSockets
import StackProofs.Top.Glue.PollNetTraceStepPollAt
import StackProofs.Top.Glue.PollNetTraceStepPollDelay
import StackProofs.Top.Glue.PollNetTraceStepSetIpAddrs
import StackProofs.Top.Glue.PollNetTraceStepSetRoutes
import StackProofs.Top.Glue.PollNetTraceStepSetAnyIp
import StackProofs.Top.Glue.PollNetTraceStepJoinGroup4
import StackProofs.Top.Glue.PollNetTraceStepJoinGroup6
import StackProofs.Top.Glue.PollNetTraceStepLeaveGroup4
import StackProofs.Top.Glue.PollNetTraceStepLeaveGroup6
import StackProofs.Top.Glue.PollNetTraceStepSetReceiveLimit
import StackProofs.Top.Glue.PollNetTraceStepSetReassemblyTimeout
import StackProofs.Top.Glue.PollNetTraceStepSetHardwareAddr
import StackProofs.Top.Glue.PollNetTraceStepLearnNeighbour4
import StackProofs.Top.Glue.PollNetTraceStepDrawPort
import StackProofs.Top.Glue.PollNetTraceStepSourceFor
import StackProofs.Top.Glue.PollNetTraceStepDirectedBroadcast
import StackProofs.Top.Glue.PollNetTraceStepDeviceIpMtu
import StackProofs.Top.Glue.PollNetTraceStepReadNow
import StackProofs.Top.Glue.PollNetTraceStepReadAddressing
import StackProofs.Top.Glue.PollNetTraceStepReadIpAddrs
import StackProofs.Top.Glue.PollNetTraceStepReadRoutes
import StackProofs.Top.Glue.PollNetTraceStepReadHardwareAddr
import StackProofs.Top.Glue.PollNetTraceStepReadMedium
import StackProofs.Top.Glue.PollNetTraceStepReadReceiveLimit
import StackProofs.Top.Glue.PollNetTraceStepReadReassemblyTimeout
import StackProofs.Top.Glue.PollNetTraceStepReadAnyIp
import StackProofs.Top.Glue.PollNetTraceStepHasGroup4
import StackProofs.Top.Glue.PollNetTraceStepHasGroup6
import StackProofs.Top.Glue.PollNetTraceStepUdpMaxSizes
import StackProofs.Top.Glue.PollNetTraceStepAddTcp
import StackProofs.Top.Glue.PollNetTraceStepRemoveTcp
import StackProofs.Top.Glue.PollNetTraceStepReleaseTcp
import StackProofs.Top.Glue.PollNetTraceStepListen
import StackProofs.Top.Glue.PollNetTraceStepConnect
import StackProofs.Top.Glue.PollNetTraceStepSetTcpOptions
import StackProofs.Top.Glue.PollNetTraceStepCloseTcp
import StackProofs.Top.Glue.PollNetTraceStepAbortTcp
import StackProofs.Top.Glue.PollNetTraceStepTakeTcpIcmpError
import StackProofs.Top.Glue.PollNetTraceStepTakeAbandoned
import StackProofs.Top.Glue.PollNetTraceStepTcpSendSlice
import StackProofs.Top.Glue.PollNetTraceStepTcpSendRoom
import StackProofs.Top.Glue.PollNetTraceStepTcpSendWritten
import StackProofs.Top.Glue.PollNetTraceStepTcpRecvSlice
import StackProofs.Top.Glue.PollNetTraceStepTcpConsume
import StackProofs.Top.Glue.PollNetTraceStepTcpStatus
import StackProofs.Top.Glue.PollNetTraceStepTcpOptions
import StackProofs.Top.Glue.PollNetTraceStepTcpReadable
import StackProofs.Top.Glue.PollNetTraceStepTcpPeek
import StackProofs.Top.Glue.PollNetTraceStepTcpPeekSlice
import StackProofs.Top.Glue.PollNetTraceStepAddUdp
import StackProofs.Top.Glue.PollNetTraceStepRemoveUdp
import StackProofs.Top.Glue.PollNetTraceStepCloseUdp
import StackProofs.Top.Glue.PollNetTraceStepBindUdp
import StackProofs.Top.Glue.PollNetTraceStepSetUdpOptions
import StackProofs.Top.Glue.PollNetTraceStepTakeUdpError
import StackProofs.Top.Glue.PollNetTraceStepPermitBootstrap
import StackProofs.Top.Glue.PollNetTraceStepEndBootstrap
import StackProofs.Top.Glue.PollNetTraceUdpSendSlice
import StackProofs.Top.Glue.PollNetTraceStepUdpSendRoom
import StackProofs.Top.Glue.PollNetTraceUdpSendWritten
import StackProofs.Top.Glue.PollNetTraceStepUdpRecv
import StackProofs.Top.Glue.PollNetTraceStepUdpRecvSlice
import StackProofs.Top.Glue.PollNetTraceStepUdpStatus
import StackProofs.Top.Glue.PollNetTraceStepUdpOptions
import StackProofs.Top.Glue.PollNetTraceStepUdpPeek
import StackProofs.Top.Glue.PollNetTraceStepUdpPeekSlice

/-! # Every public call steps from a reached state to a reached state

One case for each constructor, each with its law from its own file. `public_call_stepsSaw` says of the step that
the native code of the call made it (`Saw`), for every call that `Saw` has a case for. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- The three calls that `PublicCall.Saw` has no case for yet. -/
def PublicCall.sawUncased {p : PublicProfile} {before after : p.State} : PublicCall p before after → Bool
  | .syncSockets .. | .setIpAddrs .. | .learnNeighbour4 .. => true
  | _ => false

/-- A call that `Saw` holds of has a case. -/
theorem PublicCall.Saw.cased {p : PublicProfile} {before after : p.State} {call : PublicCall p before after}
    {m next : PublicModel p} {seen : List (PublicObservation p)} (saw : call.Saw m next seen) :
    call.sawUncased = false := by
  cases saw with
  | nothing _ free => cases call <;> first | rfl | exact nomatch free
  | receiveLimit => rfl
  | tcp _ _ named => cases call <;> first | rfl | exact (named : False).elim
  | poll _ polls => cases call <;> first | rfl | exact nomatch polls
  | udp _ _ _ named => cases call <;> first | rfl | exact (named : False).elim
  | made _ _ _ _ named => cases call <;> first | rfl | exact (named : False).elim
  | setting _ _ _ _ named => cases call <;> first | rfl | exact (named : False).elim

/-- Every call that `Saw` has a case for made a step that its native code names. -/
theorem public_call_stepsSaw {p : PublicProfile} {before after : p.State} (call : PublicCall p before after)
    {model : PublicModel p} (reached : PublicReached p before model) (cased : call.sawUncased = false) :
    call.StepsSaw model := by
  cases call with
  | poll _ _ _ ran => exact PublicCall.poll_steps reached ran
  | pollIngressSingle _ _ _ ran => exact PublicCall.pollIngressSingle_steps reached ran
  | pollEgress _ _ _ ran => exact PublicCall.pollEgress_steps reached ran
  | pollMaintenance _ _ _ ran => exact PublicCall.pollMaintenance_steps reached ran
  | syncSockets | setIpAddrs | learnNeighbour4 => exact nomatch cased
  | pollAt _ _ _ ran => exact PublicCall.pollAt_steps reached ran
  | pollDelay _ _ _ ran => exact PublicCall.pollDelay_steps reached ran
  | setRoutes _ _ _ ran => exact PublicCall.setRoutes_steps reached ran
  | setAnyIp _ _ ran => exact PublicCall.setAnyIp_steps reached ran
  | joinGroup4 _ _ _ ran => exact PublicCall.joinGroup4_steps reached ran
  | joinGroup6 _ _ _ ran => exact PublicCall.joinGroup6_steps reached ran
  | leaveGroup4 _ _ _ ran => exact PublicCall.leaveGroup4_steps reached ran
  | leaveGroup6 _ _ _ ran => exact PublicCall.leaveGroup6_steps reached ran
  | setReceiveLimit _ _ ran => exact PublicCall.setReceiveLimit_steps reached ran
  | setReassemblyTimeout _ _ _ ran => exact PublicCall.setReassemblyTimeout_steps reached ran
  | setHardwareAddr _ _ _ ran => exact PublicCall.setHardwareAddr_steps reached ran
  | drawPort _ _ ran => exact PublicCall.drawPort_steps reached ran
  | sourceFor _ _ ran => exact PublicCall.sourceFor_steps reached ran
  | directedBroadcast _ _ ran => exact PublicCall.directedBroadcast_steps reached ran
  | deviceIpMtu _ ran => exact PublicCall.deviceIpMtu_steps reached ran
  | readNow _ ran => exact PublicCall.readNow_steps reached ran
  | readAddressing _ ran => exact PublicCall.readAddressing_steps reached ran
  | readIpAddrs _ ran => exact PublicCall.readIpAddrs_steps reached ran
  | readRoutes _ ran => exact PublicCall.readRoutes_steps reached ran
  | readHardwareAddr _ ran => exact PublicCall.readHardwareAddr_steps reached ran
  | readMedium _ ran => exact PublicCall.readMedium_steps reached ran
  | readReceiveLimit _ ran => exact PublicCall.readReceiveLimit_steps reached ran
  | readReassemblyTimeout _ ran => exact PublicCall.readReassemblyTimeout_steps reached ran
  | readAnyIp _ ran => exact PublicCall.readAnyIp_steps reached ran
  | hasGroup4 _ _ ran => exact PublicCall.hasGroup4_steps reached ran
  | hasGroup6 _ _ ran => exact PublicCall.hasGroup6_steps reached ran
  | udpMaxSizes _ _ _ _ ran => exact PublicCall.udpMaxSizes_steps reached ran
  | addTcp _ _ ran => exact PublicCall.addTcp_steps reached ran
  | removeTcp _ _ _ _ ran => exact PublicCall.removeTcp_steps reached ran
  | releaseTcp _ _ _ _ ran => exact PublicCall.releaseTcp_steps reached ran
  | accept _ _ _ _ _ ran => exact PublicCall.accept_steps reached ran
  | listen _ _ _ _ _ ran => exact PublicCall.listen_steps reached ran
  | connect _ _ _ _ _ _ _ ran => exact PublicCall.connect_steps reached ran
  | setTcpOptions _ _ _ _ _ ran => exact PublicCall.setTcpOptions_steps reached ran
  | closeTcp _ _ _ _ ran => exact PublicCall.closeTcp_steps reached ran
  | abortTcp _ _ _ _ ran => exact PublicCall.abortTcp_steps reached ran
  | takeTcpIcmpError _ _ _ _ ran => exact PublicCall.takeTcpIcmpError_steps reached ran
  | takeAbandoned _ _ _ _ ran => exact PublicCall.takeAbandoned_steps reached ran
  | tcpSendSlice _ _ _ _ _ ran => exact PublicCall.tcpSendSlice_steps reached ran
  | tcpSendRoom _ _ _ _ _ ran length => exact PublicCall.tcpSendRoom_steps reached ran length
  | tcpSendWritten _ _ _ _ _ ran => exact PublicCall.tcpSendWritten_steps reached ran
  | tcpRecvSlice _ _ _ _ _ _ ran => exact PublicCall.tcpRecvSlice_steps reached ran
  | tcpConsume _ _ _ _ _ ran => exact PublicCall.tcpConsume_steps reached ran
  | tcpStatus _ _ _ ran => exact PublicCall.tcpStatus_steps reached ran
  | tcpOptions _ _ _ ran => exact PublicCall.tcpOptions_steps reached ran
  | tcpReadable _ _ _ ran => exact PublicCall.tcpReadable_steps reached ran
  | tcpPeek _ _ _ _ ran => exact PublicCall.tcpPeek_steps reached ran
  | tcpPeekSlice _ _ _ _ _ ran => exact PublicCall.tcpPeekSlice_steps reached ran
  | addUdp _ _ ran => exact PublicCall.addUdp_steps reached ran
  | removeUdp _ _ _ _ ran => exact PublicCall.removeUdp_steps reached ran
  | closeUdp _ _ _ _ ran => exact PublicCall.closeUdp_steps reached ran
  | bindUdp _ _ _ _ _ ran => exact PublicCall.bindUdp_steps reached ran
  | setUdpOptions _ _ _ _ _ ran => exact PublicCall.setUdpOptions_steps reached ran
  | takeUdpError _ _ _ _ ran => exact PublicCall.takeUdpError_steps reached ran
  | permitBootstrap _ _ _ _ ran => exact PublicCall.permitBootstrap_steps reached ran
  | endBootstrap _ _ _ _ ran => exact PublicCall.endBootstrap_steps reached ran
  | udpSendSlice _ _ _ _ _ _ ran => exact PublicCall.udpSendSlice_steps reached ran
  | udpSendRoom _ _ _ _ _ _ _ ran length => exact PublicCall.udpSendRoom_steps reached ran length
  | udpSendWritten _ _ _ _ ran => exact PublicCall.udpSendWritten_steps reached ran
  | udpRecv _ _ _ _ ran => exact PublicCall.udpRecv_steps reached ran
  | udpRecvSlice _ _ _ _ _ _ ran => exact PublicCall.udpRecvSlice_steps reached ran
  | udpStatus _ _ _ ran => exact PublicCall.udpStatus_steps reached ran
  | udpOptions _ _ _ ran => exact PublicCall.udpOptions_steps reached ran
  | udpPeek _ _ _ ran => exact PublicCall.udpPeek_steps reached ran
  | udpPeekSlice _ _ _ _ _ ran => exact PublicCall.udpPeekSlice_steps reached ran

/-- Every public call has a step. -/
theorem public_call_steps {p : PublicProfile} {before after : p.State} (call : PublicCall p before after)
    {model : PublicModel p} (reached : PublicReached p before model) : call.Steps model := by
  by_cases cased : call.sawUncased = false
  · exact (public_call_stepsSaw call reached cased).steps
  cases call with
  | syncSockets _ ran =>
    rcases PublicCall.syncSockets_shows reached ran with ⟨_, _, shown⟩ | ⟨_, _, _, valid, _, _, _, _, there⟩
    · exact ⟨_, _, shown⟩
    · exact ⟨_, _, valid, there⟩
  | setIpAddrs _ _ _ ran => exact PublicCall.setIpAddrs_steps reached ran
  | learnNeighbour4 _ _ _ _ ran =>
    obtain ⟨_, _, _, shown, after, _⟩ := PublicCall.learnNeighbour4_shows reached ran
    exact ⟨_, _, shown, after⟩
  | _ => exact (cased rfl).elim

end StackGlue.Poll
