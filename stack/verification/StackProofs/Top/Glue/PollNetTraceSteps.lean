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

One case for each constructor, each with its law from its own file. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

theorem public_call_steps {p : PublicProfile} {before after : p.State} (call : PublicCall p before after)
    {model : PublicModel p} (reached : PublicReached p before model) : call.Steps model := by
  cases call with
  | poll _ _ _ ran => exact PublicCall.poll_steps reached ran
  | pollIngressSingle _ _ _ ran => exact PublicCall.pollIngressSingle_steps reached ran
  | pollEgress _ _ _ ran => exact PublicCall.pollEgress_steps reached ran
  | pollMaintenance _ _ _ ran => exact PublicCall.pollMaintenance_steps reached ran
  | syncSockets _ ran =>
    rcases PublicCall.syncSockets_shows reached ran with ⟨_, _, shown⟩ | ⟨_, _, _, valid, _, _, _, _, there⟩
    · exact ⟨_, _, shown⟩
    · exact ⟨_, _, valid, there⟩
  | pollAt _ _ _ ran => exact (PublicCall.pollAt_steps reached ran).steps
  | pollDelay _ _ _ ran => exact (PublicCall.pollDelay_steps reached ran).steps
  | setIpAddrs _ _ _ ran => exact PublicCall.setIpAddrs_steps reached ran
  | setRoutes _ _ _ ran => exact (PublicCall.setRoutes_steps reached ran).steps
  | setAnyIp _ _ ran => exact ⟨_, _, (PublicCall.setAnyIp_shows reached ran).choose_spec⟩
  | joinGroup4 _ _ _ ran => exact ⟨_, _, (PublicCall.joinGroup4_shows reached ran).choose_spec⟩
  | joinGroup6 _ _ _ ran => exact ⟨_, _, (PublicCall.joinGroup6_shows reached ran).choose_spec⟩
  | leaveGroup4 _ _ _ ran => exact ⟨_, _, (PublicCall.leaveGroup4_shows reached ran).choose_spec⟩
  | leaveGroup6 _ _ _ ran => exact ⟨_, _, (PublicCall.leaveGroup6_shows reached ran).choose_spec⟩
  | setReceiveLimit _ _ ran => exact (PublicCall.setReceiveLimit_steps reached ran).steps
  | setReassemblyTimeout _ _ _ ran => exact ⟨_, _, (PublicCall.setReassemblyTimeout_shows reached ran).choose_spec⟩
  | setHardwareAddr _ _ _ ran =>
    rcases PublicCall.setHardwareAddr_shows reached ran with ⟨_, _, _, _, _, _, shown⟩ | ⟨_, _, _, shown⟩ <;>
      exact ⟨_, _, shown⟩
  | learnNeighbour4 _ _ _ _ ran =>
    obtain ⟨_, _, _, shown, after, _⟩ := PublicCall.learnNeighbour4_shows reached ran
    exact ⟨_, _, shown, after⟩
  | drawPort _ _ ran => exact (PublicCall.drawPort_steps reached ran).steps
  | sourceFor _ _ ran => exact (PublicCall.sourceFor_steps reached ran).steps
  | directedBroadcast _ _ ran => exact (PublicCall.directedBroadcast_steps reached ran).steps
  | deviceIpMtu _ ran => exact (PublicCall.deviceIpMtu_steps reached ran).steps
  | readNow _ ran => exact (PublicCall.readNow_steps reached ran).steps
  | readAddressing _ ran => exact (PublicCall.readAddressing_steps reached ran).steps
  | readIpAddrs _ ran => exact (PublicCall.readIpAddrs_steps reached ran).steps
  | readRoutes _ ran => exact (PublicCall.readRoutes_steps reached ran).steps
  | readHardwareAddr _ ran => exact (PublicCall.readHardwareAddr_steps reached ran).steps
  | readMedium _ ran => exact (PublicCall.readMedium_steps reached ran).steps
  | readReceiveLimit _ ran => exact (PublicCall.readReceiveLimit_steps reached ran).steps
  | readReassemblyTimeout _ ran => exact (PublicCall.readReassemblyTimeout_steps reached ran).steps
  | readAnyIp _ ran => exact (PublicCall.readAnyIp_steps reached ran).steps
  | hasGroup4 _ _ ran => exact (PublicCall.hasGroup4_steps reached ran).steps
  | hasGroup6 _ _ ran => exact (PublicCall.hasGroup6_steps reached ran).steps
  | udpMaxSizes _ _ _ _ ran => exact (PublicCall.udpMaxSizes_steps reached ran).steps
  | addTcp _ _ ran => exact (PublicCall.addTcp_steps reached ran).steps
  | removeTcp _ _ _ _ ran => exact (PublicCall.removeTcp_steps reached ran).steps
  | releaseTcp _ _ _ _ ran => exact (PublicCall.releaseTcp_steps reached ran).steps
  | accept _ _ _ _ _ ran => exact (PublicCall.accept_steps reached ran).steps
  | listen _ _ _ _ _ ran => exact (PublicCall.listen_steps reached ran).steps
  | connect _ _ _ _ _ _ _ ran => exact (PublicCall.connect_steps reached ran).steps
  | setTcpOptions _ _ _ _ _ ran => exact (PublicCall.setTcpOptions_steps reached ran).steps
  | closeTcp _ _ _ _ ran => exact (PublicCall.closeTcp_steps reached ran).steps
  | abortTcp _ _ _ _ ran => exact (PublicCall.abortTcp_steps reached ran).steps
  | takeTcpIcmpError _ _ _ _ ran => exact (PublicCall.takeTcpIcmpError_steps reached ran).steps
  | takeAbandoned _ _ _ _ ran => exact (PublicCall.takeAbandoned_steps reached ran).steps
  | tcpSendSlice _ _ _ _ _ ran => exact (PublicCall.tcpSendSlice_steps reached ran).steps
  | tcpSendRoom _ _ _ _ _ ran length => exact (PublicCall.tcpSendRoom_steps reached ran length).steps
  | tcpSendWritten _ _ _ _ _ ran => exact PublicCall.tcpSendWritten_steps reached ran
  | tcpRecvSlice _ _ _ _ _ _ ran => exact (PublicCall.tcpRecvSlice_steps reached ran).steps
  | tcpConsume _ _ _ _ _ ran => exact (PublicCall.tcpConsume_steps reached ran).steps
  | tcpStatus _ _ _ ran => exact (PublicCall.tcpStatus_steps reached ran).steps
  | tcpOptions _ _ _ ran => exact (PublicCall.tcpOptions_steps reached ran).steps
  | tcpReadable _ _ _ ran => exact (PublicCall.tcpReadable_steps reached ran).steps
  | tcpPeek _ _ _ _ ran => exact (PublicCall.tcpPeek_steps reached ran).steps
  | tcpPeekSlice _ _ _ _ _ ran => exact (PublicCall.tcpPeekSlice_steps reached ran).steps
  | addUdp _ _ ran => exact (PublicCall.addUdp_steps reached ran).steps
  | removeUdp _ _ _ _ ran => exact (PublicCall.removeUdp_steps reached ran).steps
  | closeUdp _ _ _ _ ran => exact (PublicCall.closeUdp_steps reached ran).steps
  | bindUdp _ _ _ _ _ ran => exact PublicCall.bindUdp_steps reached ran
  | setUdpOptions _ _ _ _ _ ran => exact (PublicCall.setUdpOptions_steps reached ran).steps
  | takeUdpError _ _ _ _ ran => exact (PublicCall.takeUdpError_steps reached ran).steps
  | permitBootstrap _ _ _ _ ran => exact (PublicCall.permitBootstrap_steps reached ran).steps
  | endBootstrap _ _ _ _ ran => exact (PublicCall.endBootstrap_steps reached ran).steps
  | udpSendSlice _ _ _ _ _ _ ran => exact PublicCall.udpSendSlice_steps reached ran
  | udpSendRoom _ _ _ _ _ _ _ ran length => exact (PublicCall.udpSendRoom_steps reached ran length).steps
  | udpSendWritten _ _ _ _ ran => exact PublicCall.udpSendWritten_steps reached ran
  | udpRecv _ _ _ _ ran => exact (PublicCall.udpRecv_steps reached ran).steps
  | udpRecvSlice _ _ _ _ _ _ ran => exact (PublicCall.udpRecvSlice_steps reached ran).steps
  | udpStatus _ _ _ ran => exact (PublicCall.udpStatus_steps reached ran).steps
  | udpOptions _ _ _ ran => exact (PublicCall.udpOptions_steps reached ran).steps
  | udpPeek _ _ _ ran => exact (PublicCall.udpPeek_steps reached ran).steps
  | udpPeekSlice _ _ _ _ _ ran => exact (PublicCall.udpPeekSlice_steps reached ran).steps

end StackGlue.Poll
