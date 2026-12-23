import StackProofs.Top.Glue.PollNetTraceStepQuietIface
import StackProofs.Top.Glue.PollNetTraceStepQuietTcp
import StackProofs.Top.Glue.PollNetTraceStepQuietUdp

/-! # Every non-poll, non-setting, non-configure public call emits no Link or IP log events

Each of the fifty-eight public calls that neither polls nor calls IP or Link directly moves a
reached state to a reached state with `linkSteps seen = []` and `ipSteps seen = []`, so its
observations hold no IP setting or commit event and no Link station or neighbour event. -/

set_option autoImplicit false

namespace StackGlue.Poll

/-- Whether a public call is neither a poll, `setIpAddrs`, nor one of the nine calls that already
have an explicit event law (`syncSockets`, `setAnyIp`, the four group calls,
`setReassemblyTimeout`, `setHardwareAddr`, `learnNeighbour4`). -/
def PublicCall.IsQuietLower {p : PublicProfile} {before after : p.State} : PublicCall p before after → Prop
  | .poll .. | .pollIngressSingle .. | .pollEgress .. | .pollMaintenance ..
  | .syncSockets .. | .setIpAddrs .. | .setAnyIp ..
  | .joinGroup4 .. | .joinGroup6 .. | .leaveGroup4 .. | .leaveGroup6 ..
  | .setReassemblyTimeout .. | .setHardwareAddr .. | .learnNeighbour4 .. => False
  | _ => True

/-- Every one of the fifty-eight non-poll, non-setting, non-configure public calls moves a reached
state to a reached state with empty Link and IP log deltas (hence no setting, commit, station, or
neighbour event). -/
theorem PublicCall.quiet_shows_no_lower {p : PublicProfile} {before after : p.State}
    (call : PublicCall p before after) {model : PublicModel p} (reached : PublicReached p before model)
    (quiet : call.IsQuietLower) : call.ShowsNoLower model := by
  cases call with
  | poll | pollIngressSingle | pollEgress | pollMaintenance
  | syncSockets | setIpAddrs | setAnyIp
  | joinGroup4 | joinGroup6 | leaveGroup4 | leaveGroup6
  | setReassemblyTimeout | setHardwareAddr | learnNeighbour4 => exact quiet.elim
  | pollAt _ _ _ ran => exact PublicCall.pollAt_shows_quiet reached ran
  | pollDelay _ _ _ ran => exact PublicCall.pollDelay_shows_quiet reached ran
  | setRoutes _ _ _ ran => exact PublicCall.setRoutes_shows_quiet reached ran
  | setReceiveLimit _ _ ran => exact PublicCall.setReceiveLimit_shows_quiet reached ran
  | drawPort _ _ ran => exact PublicCall.drawPort_shows_quiet reached ran
  | sourceFor _ _ ran => exact PublicCall.sourceFor_shows_quiet reached ran
  | directedBroadcast _ _ ran => exact PublicCall.directedBroadcast_shows_quiet reached ran
  | deviceIpMtu _ ran => exact PublicCall.deviceIpMtu_shows_quiet reached ran
  | readNow _ ran => exact PublicCall.readNow_shows_quiet reached ran
  | readAddressing _ ran => exact PublicCall.readAddressing_shows_quiet reached ran
  | readIpAddrs _ ran => exact PublicCall.readIpAddrs_shows_quiet reached ran
  | readRoutes _ ran => exact PublicCall.readRoutes_shows_quiet reached ran
  | readHardwareAddr _ ran => exact PublicCall.readHardwareAddr_shows_quiet reached ran
  | readMedium _ ran => exact PublicCall.readMedium_shows_quiet reached ran
  | readReceiveLimit _ ran => exact PublicCall.readReceiveLimit_shows_quiet reached ran
  | readReassemblyTimeout _ ran => exact PublicCall.readReassemblyTimeout_shows_quiet reached ran
  | readAnyIp _ ran => exact PublicCall.readAnyIp_shows_quiet reached ran
  | hasGroup4 _ _ ran => exact PublicCall.hasGroup4_shows_quiet reached ran
  | hasGroup6 _ _ ran => exact PublicCall.hasGroup6_shows_quiet reached ran
  | udpMaxSizes _ _ _ _ ran => exact PublicCall.udpMaxSizes_shows_quiet reached ran
  | addTcp _ _ ran => exact PublicCall.addTcp_shows_quiet reached ran
  | removeTcp _ _ _ _ ran => exact PublicCall.removeTcp_shows_quiet reached ran
  | releaseTcp _ _ _ _ ran => exact PublicCall.releaseTcp_shows_quiet reached ran
  | accept _ _ _ _ _ ran => exact PublicCall.accept_shows_quiet reached ran
  | listen _ _ _ _ _ ran => exact PublicCall.listen_shows_quiet reached ran
  | connect _ _ _ _ _ _ _ ran => exact PublicCall.connect_shows_quiet reached ran
  | setTcpOptions _ _ _ _ _ ran => exact PublicCall.setTcpOptions_shows_quiet reached ran
  | closeTcp _ _ _ _ ran => exact PublicCall.closeTcp_shows_quiet reached ran
  | abortTcp _ _ _ _ ran => exact PublicCall.abortTcp_shows_quiet reached ran
  | takeTcpIcmpError _ _ _ _ ran => exact PublicCall.takeTcpIcmpError_shows_quiet reached ran
  | takeAbandoned _ _ _ _ ran => exact PublicCall.takeAbandoned_shows_quiet reached ran
  | tcpSendSlice _ _ _ _ _ ran => exact PublicCall.tcpSendSlice_shows_quiet reached ran
  | tcpSendRoom _ _ _ _ _ ran length => exact PublicCall.tcpSendRoom_shows_quiet reached ran length
  | tcpSendWritten _ _ _ _ _ ran => exact PublicCall.tcpSendWritten_shows_quiet reached ran
  | tcpRecvSlice _ _ _ _ _ _ ran => exact PublicCall.tcpRecvSlice_shows_quiet reached ran
  | tcpConsume _ _ _ _ _ ran => exact PublicCall.tcpConsume_shows_quiet reached ran
  | tcpStatus _ _ _ ran => exact PublicCall.tcpStatus_shows_quiet reached ran
  | tcpOptions _ _ _ ran => exact PublicCall.tcpOptions_shows_quiet reached ran
  | tcpReadable _ _ _ ran => exact PublicCall.tcpReadable_shows_quiet reached ran
  | tcpPeek _ _ _ _ ran => exact PublicCall.tcpPeek_shows_quiet reached ran
  | tcpPeekSlice _ _ _ _ _ ran => exact PublicCall.tcpPeekSlice_shows_quiet reached ran
  | addUdp _ _ ran => exact PublicCall.addUdp_shows_quiet reached ran
  | removeUdp _ _ _ _ ran => exact PublicCall.removeUdp_shows_quiet reached ran
  | closeUdp _ _ _ _ ran => exact PublicCall.closeUdp_shows_quiet reached ran
  | bindUdp _ _ _ _ _ ran => exact PublicCall.bindUdp_shows_quiet reached ran
  | setUdpOptions _ _ _ _ _ ran => exact PublicCall.setUdpOptions_shows_quiet reached ran
  | takeUdpError _ _ _ _ ran => exact PublicCall.takeUdpError_shows_quiet reached ran
  | permitBootstrap _ _ _ _ ran => exact PublicCall.permitBootstrap_shows_quiet reached ran
  | endBootstrap _ _ _ _ ran => exact PublicCall.endBootstrap_shows_quiet reached ran
  | udpSendSlice _ _ _ _ _ _ ran => exact PublicCall.udpSendSlice_shows_quiet reached ran
  | udpSendRoom _ _ _ _ _ _ _ ran length => exact PublicCall.udpSendRoom_shows_quiet reached ran length
  | udpSendWritten _ _ _ _ ran => exact PublicCall.udpSendWritten_shows_quiet reached ran
  | udpRecv _ _ _ _ ran => exact PublicCall.udpRecv_shows_quiet reached ran
  | udpRecvSlice _ _ _ _ _ _ ran => exact PublicCall.udpRecvSlice_shows_quiet reached ran
  | udpStatus _ _ _ ran => exact PublicCall.udpStatus_shows_quiet reached ran
  | udpOptions _ _ _ ran => exact PublicCall.udpOptions_shows_quiet reached ran
  | udpPeek _ _ _ ran => exact PublicCall.udpPeek_shows_quiet reached ran
  | udpPeekSlice _ _ _ _ _ ran => exact PublicCall.udpPeekSlice_shows_quiet reached ran

/-- Corollary in the setting/commit/station/neighbour vocabulary for every quiet call. -/
theorem PublicCall.quiet_shows_no_setting_events {p : PublicProfile} {before after : p.State}
    (call : PublicCall p before after) {model : PublicModel p} (reached : PublicReached p before model)
    (quiet : call.IsQuietLower) :
    ∃ next seen, call.Valid p model next seen ∧ PublicReached p after next ∧ PublicSeenQuiet seen :=
  (call.quiet_shows_no_lower reached quiet).quiet

#print axioms PublicCall.quiet_shows_no_lower
#print axioms PublicCall.quiet_shows_no_setting_events

end StackGlue.Poll
