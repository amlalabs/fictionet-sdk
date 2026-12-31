import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Glue.PollNetTraceStepPoll
import StackProofs.Top.Glue.PollNetTraceStepListener
import StackProofs.Top.Glue.PollNetTraceStepPollIngressSingle
import StackProofs.Top.Glue.PollNetTraceStepPollEgress
import StackProofs.Top.Glue.PollNetTraceStepPollAt
import StackProofs.Top.Glue.PollNetTraceStepPollDelay
import StackProofs.Top.Glue.PollNetTraceStepSetIpAddrs
import StackProofs.Top.Glue.PollNetTraceStepSetRoutes
import StackProofs.Top.Glue.PollNetTraceStepApplyRoutes
import StackProofs.Top.Glue.PollNetTraceStepSetAnyIp
import StackProofs.Top.Glue.PollNetTraceStepJoinGroup4
import StackProofs.Top.Glue.PollNetTraceStepJoinGroup6
import StackProofs.Top.Glue.PollNetTraceStepLeaveGroup4
import StackProofs.Top.Glue.PollNetTraceStepLeaveGroup6
import StackProofs.Top.Glue.PollNetTraceStepSetReceiveLimit
import StackProofs.Top.Glue.PollNetTraceStepSetReassemblyTimeout
import StackProofs.Top.Glue.PollNetTraceStepSetHardwareAddr
import StackProofs.Top.Glue.PollNetTraceStepLearnNeighbour4
import StackProofs.Top.Glue.PollNetTraceStepSourceFor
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
import StackProofs.Top.Glue.PollNetTraceStepGiveUpUdpRoom
import StackProofs.Top.Glue.PollNetTraceStepUdpSendRoom
import StackProofs.Top.Glue.PollNetTraceUdpSendWritten
import StackProofs.Top.Glue.PollNetTraceStepUdpRecv
import StackProofs.Top.Glue.PollNetTraceStepUdpRecvSlice
import StackProofs.Top.Glue.PollNetTraceStepUdpStatus
import StackProofs.Top.Glue.PollNetTraceStepUdpOptions
import StackProofs.Top.Glue.PollNetTraceStepUdpPeek
import StackProofs.Top.Glue.PollNetTraceStepUdpPeekOptions
import StackProofs.Top.Glue.PollNetTraceStepUdpPeekSlice

/-! # Every public call steps from a reached state to a reached state

One case for each constructor, each with its law from its own file, and one for the calls on a listener. `public_call_stepsSaw` says of the step that
the native code of the call made it (`Saw`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- Every public call but those on a listener, which are made of others, made a step that its native code names. -/
theorem public_call_stepsSaw {p : PublicProfile} {before after : p.State} (call : PublicCall p before after)
    (one : call.onListener = false) {model : PublicModel p} (reached : PublicReached p before model) : call.StepsSaw model := by
  cases call with
  | poll _ _ _ ran => exact PublicCall.poll_steps reached ran
  | pollIngressSingle _ _ _ ran => exact PublicCall.pollIngressSingle_steps reached ran
  | pollEgress _ _ _ ran => exact PublicCall.pollEgress_steps reached ran
  | setIpAddrs _ _ _ _ ran => exact PublicCall.setIpAddrs_steps reached ran
  | learnNeighbour4 _ _ _ _ ran => exact PublicCall.learnNeighbour4_steps reached ran
  | pollAt _ _ _ ran => exact PublicCall.pollAt_steps reached ran
  | pollDelay _ _ _ ran => exact PublicCall.pollDelay_steps reached ran
  | setRoutes _ _ _ ran => exact PublicCall.setRoutes_steps reached ran
  | applyRoutes _ _ waits ran => exact PublicCall.applyRoutes_steps reached waits ran
  | setAnyIp _ _ _ ran => exact PublicCall.setAnyIp_steps reached ran
  | joinGroup4 _ _ _ ran => exact PublicCall.joinGroup4_steps reached ran
  | joinGroup6 _ _ _ ran => exact PublicCall.joinGroup6_steps reached ran
  | leaveGroup4 _ _ _ ran => exact PublicCall.leaveGroup4_steps reached ran
  | leaveGroup6 _ _ _ ran => exact PublicCall.leaveGroup6_steps reached ran
  | setReceiveLimit _ _ ran => exact PublicCall.setReceiveLimit_steps reached ran
  | setReassemblyTimeout _ _ _ ran => exact PublicCall.setReassemblyTimeout_steps reached ran
  | setHardwareAddr _ _ _ ran => exact PublicCall.setHardwareAddr_steps reached ran
  | sourceFor _ _ ran => exact PublicCall.sourceFor_steps reached ran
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
  | addTcp _ _ _ ran => exact PublicCall.addTcp_steps reached ran
  | removeTcp _ _ _ _ ran => exact PublicCall.removeTcp_steps reached ran
  | releaseTcp _ _ _ _ ran => exact PublicCall.releaseTcp_steps reached ran
  | openListener | accept | closeListener | abortListener | setListenerOptions => cases one
  | listenerStatus | listenerOptions => exact .quiet rfl reached
  | listen _ _ _ _ _ ran => exact PublicCall.listen_steps reached (StackEffect.tcp_view_listen p.tcp ▸ ran)
  | connect _ _ _ _ _ _ _ ran => exact PublicCall.connect_steps reached (StackEffect.tcp_view_connect p.tcp ▸ ran)
  | setTcpOptions _ _ _ _ _ ran =>
    exact PublicCall.setTcpOptions_steps reached (StackEffect.tcp_view_set_options p.tcp ▸ ran)
  | closeTcp _ _ _ _ ran => exact PublicCall.closeTcp_steps reached (StackEffect.tcp_view_close p.tcp ▸ ran)
  | abortTcp _ _ _ _ ran => exact PublicCall.abortTcp_steps reached (StackEffect.tcp_view_abort p.tcp ▸ ran)
  | takeTcpIcmpError _ _ _ _ ran =>
    exact PublicCall.takeTcpIcmpError_steps reached (StackEffect.tcp_view_take_icmp_error p.tcp ▸ ran)
  | takeAbandoned _ _ _ _ ran =>
    exact PublicCall.takeAbandoned_steps reached (StackEffect.tcp_view_take_abandoned p.tcp ▸ ran)
  | tcpSendSlice _ _ _ _ _ ran =>
    exact PublicCall.tcpSendSlice_steps reached (StackEffect.tcp_view_send_slice p.tcp ▸ ran)
  | tcpSendRoom _ _ _ _ _ ran length =>
    exact PublicCall.tcpSendRoom_steps reached (StackEffect.tcp_view_send_room p.tcp ▸ ran) length
  | tcpSendWritten _ _ _ _ _ ran =>
    exact PublicCall.tcpSendWritten_steps reached (StackEffect.tcp_view_send_written p.tcp ▸ ran)
  | tcpRecvSlice _ _ _ _ _ _ ran =>
    exact PublicCall.tcpRecvSlice_steps reached (StackEffect.tcp_view_recv_slice p.tcp ▸ ran)
  | tcpConsume _ _ _ _ _ ran => exact PublicCall.tcpConsume_steps reached (StackEffect.tcp_view_consume p.tcp ▸ ran)
  | tcpStatus _ _ _ ran => exact PublicCall.tcpStatus_steps reached ran
  | tcpOptions _ _ _ ran => exact PublicCall.tcpOptions_steps reached ran
  | tcpPeek _ _ _ _ ran => exact PublicCall.tcpPeek_steps reached ran
  | tcpPeekSlice _ _ _ _ _ _ ran =>
    exact PublicCall.tcpPeekSlice_steps reached (StackEffect.tcp_view_peek_slice p.tcp ▸ ran)
  | addUdp _ _ _ ran => exact PublicCall.addUdp_stepsSaw reached ran
  | removeUdp _ _ _ _ ran => exact PublicCall.removeUdp_steps reached ran
  | closeUdp _ _ _ _ ran => exact PublicCall.closeUdp_stepsSaw reached (StackEffect.udp_view_close p.udp ▸ ran)
  | bindUdp _ _ _ _ _ ran => exact PublicCall.bindUdp_steps reached ran
  | setUdpOptions _ _ _ _ _ ran =>
    exact PublicCall.setUdpOptions_steps reached (StackEffect.udp_view_set_options p.udp ▸ ran)
  | takeUdpError _ _ _ _ ran =>
    exact PublicCall.takeUdpError_steps reached (StackEffect.udp_view_take_error p.udp ▸ ran)
  | permitBootstrap _ _ _ _ ran => exact PublicCall.permitBootstrap_steps reached ran
  | endBootstrap _ _ _ _ ran => exact PublicCall.endBootstrap_steps reached ran
  | udpSendSlice _ _ _ _ _ _ ran =>
    exact PublicCall.udpSendSlice_steps reached (StackEffect.udp_view_send_slice p.udp ▸ ran)
  | udpSendRoom _ _ _ _ _ _ _ ran length =>
    exact PublicCall.udpSendRoom_steps reached (StackEffect.udp_view_send_room p.udp ▸ ran) length
  | udpSendWritten _ _ _ _ ran =>
    exact PublicCall.udpSendWritten_steps reached (StackEffect.udp_view_send_written p.udp ▸ ran)
  | giveUpUdpRoom _ _ _ _ ran =>
    exact PublicCall.giveUpUdpRoom_steps reached (StackEffect.udp_view_give_up_room p.udp ▸ ran)
  | udpRecv _ _ _ _ ran => exact PublicCall.udpRecv_steps reached (StackEffect.udp_view_recv p.udp ▸ ran)
  | udpRecvSlice _ _ _ _ _ _ ran =>
    exact PublicCall.udpRecvSlice_steps reached (StackEffect.udp_view_recv_slice p.udp ▸ ran)
  | udpStatus _ _ _ ran => exact PublicCall.udpStatus_steps reached ran
  | udpOptions _ _ _ ran => exact PublicCall.udpOptions_steps reached ran
  | udpPeek _ _ _ ran => exact PublicCall.udpPeek_steps reached ran
  | udpPeekOptions _ _ _ ran => exact PublicCall.udpPeekOptions_steps reached ran
  | udpPeekSlice _ _ _ _ _ ran => exact PublicCall.udpPeekSlice_steps reached ran

/-- Every public call has a step. -/
theorem public_call_steps {p : PublicProfile} {before after : p.State} (call : PublicCall p before after)
    {model : PublicModel p} (reached : PublicReached p before model) : call.Steps model :=
  match on : call.onListener with
  | false => (public_call_stepsSaw call on reached).steps
  | true => call.steps_on_listener on reached

end StackGlue.Poll
