import StackProofs.Top.Glue.PollReturnsConfigure
import StackProofs.Top.Glue.PollReturnsSetIpAddrs
import StackProofs.Top.Glue.PollReturnsDrawPort
import StackProofs.Top.Glue.PollReturnsGroups
import StackProofs.Top.Glue.PollReturnsInterface
import StackProofs.Top.Glue.PollReturnsNeighbour
import StackProofs.Top.Glue.PollReturnsSyncSockets
import StackProofs.Top.Glue.PollReturnsTcpAdd
import StackProofs.Top.Glue.PollReturnsTcpClose
import StackProofs.Top.Glue.PollReturnsTcpConnect
import StackProofs.Top.Glue.PollReturnsTcpOpen
import StackProofs.Top.Glue.PollReturnsTcpReads
import StackProofs.Top.Glue.PollReturnsTcpReceive
import StackProofs.Top.Glue.PollReturnsTcpReports
import StackProofs.Top.Glue.PollReturnsTcpSend
import StackProofs.Top.Glue.PollReturnsTcpSettings
import StackProofs.Top.Glue.PollReturnsTcpTable
import StackProofs.Top.Glue.PollReturnsUdpAdd
import StackProofs.Top.Glue.PollReturnsUdpBind
import StackProofs.Top.Glue.PollReturnsUdpReads
import StackProofs.Top.Glue.PollReturnsUdpReceive
import StackProofs.Top.Glue.PollReturnsUdpSend
import StackProofs.Top.Glue.PollReturnsUdpSocket
import StackProofs.Top.Glue.PollReturnsWake
import StackProofs.Top.Glue.PollReturnsListener

/-! # Every public call that moves no frame returns

From every reached state, for any arguments. `PublicAsk.Needs` names what a call asks of its
caller: a drawn port asks for four octets left in the port stream, and `set_ip_addrs` and
`set_any_ip`, which tell the sockets, and a bind of a UDP socket ask for a memory that takes a list of addresses, which the crate's own memories do.

`PublicTablesKept` holds at the start and is kept by every call, so it asks nothing of a caller. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {before after : p.State} {m : PublicModel p}

/-- The calls that take frames from the device or give it frames. -/
def PublicAsk.movesFrames : PublicAsk p → Bool
  | .poll _ | .pollIngressSingle _ | .pollEgress _ => true
  | _ => false

/-- What a call that moves no frame asks of its caller. -/
def PublicAsk.Needs (before : p.State) : PublicAsk p → Prop
  | .connect _ _ _ endpoint => endpoint.port = 0#u16 → PortsLeft before.ifaceState.cx
  | .setIpAddrs _ | .applyRoutes | .setAnyIp _ | .bindUdp .. => AddressesSet p
  | _ => True

/-- What the tables hold after every call, beside what `PublicReached` says. -/
structure PublicTablesKept (p : PublicProfile) (state : p.State) : Prop where
  tcp : PublicTcpTableKept p state.sockets.tcp
  link : LinkLayerTop.LinkCalled .DEFAULT False state.ifaceState.stack.link

theorem PublicNetStart.tablesKept {state : p.State} (start : PublicNetStart p state)
    (reached : PublicReached p state m) : PublicTablesKept p state :=
  ⟨start.tcpTableKept reached, start.linkCalled⟩

theorem PublicReached.tablesKept (reached : PublicReached p before m) (kept : PublicTablesKept p before)
    (call : PublicCall p before after) : PublicTablesKept p after :=
  ⟨reached.tcpTableKept kept.tcp call, call.keeps_linkCalled kept.link⟩

theorem PublicReached.other_calls_return (reached : PublicReached p before m) (kept : PublicTablesKept p before)
    (ask : PublicAsk p) (still : ask.movesFrames = false) (needs : ask.Needs before) : ask.Returns before := by
  cases ask with
  | poll | pollIngressSingle | pollEgress => cases still
  | connect handle minted remote endpoint => exact reached.connect_returns handle minted remote endpoint needs
  | learnNeighbour4 address link => exact PublicAsk.learnNeighbour4_returns reached kept.link address link
  | addTcp => exact reached.addTcp_returns kept.tcp.seated.sized kept.tcp.ready.entries _
  | tcpOptions handle minted => exact PublicAsk.tcpOptions_returns kept.tcp.fit handle minted
  | pollAt => exact reached.pollAt_returns _
  | pollDelay => exact reached.pollDelay_returns _
  | setIpAddrs => exact reached.setIpAddrs_returns needs _
  | setRoutes => exact PublicAsk.setRoutes_returns _
  | applyRoutes => exact reached.applyRoutes_returns needs
  | setAnyIp => exact reached.setAnyIp_returns needs _
  | joinGroup4 => exact reached.joinGroup4_returns _
  | joinGroup6 => exact reached.joinGroup6_returns _
  | leaveGroup4 => exact reached.leaveGroup4_returns _
  | leaveGroup6 => exact reached.leaveGroup6_returns _
  | hasGroup4 => exact reached.hasGroup4_returns _
  | hasGroup6 => exact reached.hasGroup6_returns _
  | setReceiveLimit => exact PublicAsk.setReceiveLimit_returns _
  | setReassemblyTimeout => exact PublicAsk.setReassemblyTimeout_returns _
  | setHardwareAddr => exact PublicAsk.setHardwareAddr_returns _
  | sourceFor => exact reached.sourceFor_returns _
  | readNow => exact PublicAsk.readNow_returns
  | readAddressing => exact PublicAsk.readAddressing_returns
  | readIpAddrs => exact PublicAsk.readIpAddrs_returns
  | readRoutes => exact PublicAsk.readRoutes_returns
  | readHardwareAddr => exact PublicAsk.readHardwareAddr_returns
  | readMedium => exact PublicAsk.readMedium_returns
  | readReceiveLimit => exact PublicAsk.readReceiveLimit_returns
  | readReassemblyTimeout => exact PublicAsk.readReassemblyTimeout_returns
  | readAnyIp => exact PublicAsk.readAnyIp_returns
  | udpMaxSizes => exact reached.udpMaxSizes_returns _ _ _
  | removeTcp _ minted => exact reached.removeTcp_returns _ minted
  | releaseTcp _ minted => exact reached.releaseTcp_returns _ minted
  | openListener => exact reached.openListener_returns kept.tcp _ _ _ _
  | accept _ minted => exact reached.accept_returns kept.tcp _ minted
  | closeListener _ minted => exact reached.closeListener_returns kept.tcp _ minted
  | abortListener _ minted => exact reached.abortListener_returns kept.tcp _ minted
  | setListenerOptions _ minted => exact reached.setListenerOptions_returns kept.tcp _ minted _
  | listenerStatus _ minted => exact reached.listenerStatus_returns kept.tcp _ minted
  | listenerOptions _ minted => exact PublicAsk.listenerOptions_returns _ minted
  | listen _ minted => exact reached.listen_returns _ minted _
  | setTcpOptions _ minted => exact reached.setTcpOptions_returns _ minted _
  | closeTcp _ minted => exact reached.closeTcp_returns _ minted
  | abortTcp _ minted => exact reached.abortTcp_returns _ minted
  | takeTcpIcmpError _ minted => exact PublicAsk.takeTcpIcmpError_returns _ minted
  | takeAbandoned _ minted => exact PublicAsk.takeAbandoned_returns _ minted
  | tcpSendSlice _ minted => exact reached.tcpSendSlice_returns _ minted _
  | tcpSendRoom _ minted => exact reached.tcpSendRoom_returns _ minted
  | tcpSendWritten _ minted => exact reached.tcpSendWritten_returns _ minted _
  | tcpRecvSlice _ minted => exact reached.tcpRecvSlice_returns _ minted _
  | tcpConsume _ minted => exact reached.tcpConsume_returns _ minted _
  | tcpStatus _ minted => exact reached.tcpStatus_returns _ minted
  | tcpPeek _ minted => exact reached.tcpPeek_returns _ minted _
  | tcpPeekSlice _ minted => exact reached.tcpPeekSlice_returns _ minted _
  | addUdp => exact reached.addUdp_returns _
  | removeUdp _ minted => exact reached.removeUdp_returns _ minted
  | closeUdp _ minted => exact reached.closeUdp_returns _ minted
  | bindUdp _ minted => exact reached.bindUdp_returns needs _ minted _
  | setUdpOptions _ minted => exact PublicAsk.setUdpOptions_returns _ minted _
  | takeUdpError _ minted => exact PublicAsk.takeUdpError_returns _ minted
  | permitBootstrap _ minted => exact reached.permitBootstrap_returns _ minted
  | endBootstrap _ minted => exact PublicAsk.endBootstrap_returns _ minted
  | udpSendSlice _ minted => exact reached.udpSendSlice_returns _ minted _ _
  | udpSendRoom _ minted => exact reached.udpSendRoom_returns _ minted _ _
  | udpSendWritten _ minted => exact reached.udpSendWritten_returns _ minted
  | giveUpUdpRoom _ minted => exact PublicAsk.giveUpUdpRoom_returns _ minted
  | udpRecv _ minted => exact reached.udpRecv_returns _ minted
  | udpRecvSlice _ minted => exact reached.udpRecvSlice_returns _ minted _
  | udpStatus _ minted => exact reached.udpStatus_returns _ minted
  | udpOptions _ minted => exact PublicAsk.udpOptions_returns _ minted
  | udpPeek _ minted => exact reached.udpPeek_returns _ minted
  | udpPeekOptions _ minted => exact reached.udpPeekOptions_returns _ minted
  | udpPeekSlice _ minted => exact reached.udpPeekSlice_returns _ minted _

#print axioms PublicReached.other_calls_return

end StackGlue.Poll
