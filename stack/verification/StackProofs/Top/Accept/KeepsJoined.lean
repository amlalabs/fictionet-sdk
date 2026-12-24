import StackProofs.Top.Accept.EndTcpCalls
import StackProofs.Top.Accept.KeepsPeeks
import StackProofs.Top.Accept.KeepsSetters
import StackProofs.Top.Accept.KeepsTakes
import StackProofs.Top.Accept.KeepsTcpAccept
import StackProofs.Top.Accept.KeepsTcpAdd
import StackProofs.Top.Accept.KeepsTcpData
import StackProofs.Top.Accept.KeepsTcpEnding
import StackProofs.Top.Accept.KeepsTcpOpen
import StackProofs.Top.Accept.KeepsTcpSendRoom
import StackProofs.Top.Accept.KeepsUdpAdd
import StackProofs.Top.Accept.KeepsUdpBind
import StackProofs.Top.Accept.KeepsUdpClose
import StackProofs.Top.Accept.KeepsUdpPermit
import StackProofs.Top.Accept.KeepsUdpReceives
import StackProofs.Top.Accept.KeepsUdpSends
import StackProofs.Top.Accept.KeepsUdpTakes
import StackProofs.Top.Accept.SettledKept

/-! # The ledger after a call, for the calls that are joined

`ledgerJoined` names them, by what the program sees of the call. `keepsProgram_joined` is `KeepsProgram` for
each, whatever it answers.

NOT PROVED, so `false` in `ledgerJoined`: the four polls; `accept` that handed a connection over or was refused
(`KeepsTcpAccept` has some of its ways, #1459); `send_written` of TCP (#1360); taking back the permission of a
UDP socket (#1362). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

/-- The calls whose ledger is proved for every answer. -/
def ledgerJoined : ProgramCall → Bool
  | .poll .. | .pollOne .. | .pollEgress .. | .maintenance _ => false
  | .tcpAccept _ (.Ok none) _ => true
  | .tcpAccept .. | .tcpWritten .. | .udpPermission _ false _ => false
  | _ => true

theorem keepsProgram_joined {p : PublicProfile} {before after : p.State} {s : Settings} (call : PublicCall p before after)
    (joined : ledgerJoined (shownBy call) = true) : KeepsProgram codeOffsets s call := by
  cases call with
  | poll | pollIngressSingle | pollEgress | pollMaintenance | tcpSendWritten | endBootstrap => cases joined
  | syncSockets => exact keepsProgram_syncSockets ..
  | pollAt => exact keepsProgram_pollAt ..
  | pollDelay => exact keepsProgram_pollDelay ..
  | setIpAddrs => exact keepsProgram_setIpAddrs ..
  | setRoutes => exact keepsProgram_setRoutes ..
  | setAnyIp => exact keepsProgram_setAnyIp ..
  | joinGroup4 => exact keepsProgram_joinGroup4 ..
  | joinGroup6 => exact keepsProgram_joinGroup6 ..
  | leaveGroup4 => exact keepsProgram_leaveGroup4 ..
  | leaveGroup6 => exact keepsProgram_leaveGroup6 ..
  | setReceiveLimit => exact keepsProgram_setReceiveLimit ..
  | setReassemblyTimeout => exact keepsProgram_setReassemblyTimeout ..
  | setHardwareAddr => exact keepsProgram_setHardwareAddr ..
  | learnNeighbour4 => exact keepsProgram_learnNeighbour4 ..
  | drawPort => exact keepsProgram_drawPort ..
  | udpMaxSizes => exact keepsProgram_udpMaxSizes ..
  | addTcp => exact keepsProgram_addTcp ..
  | removeTcp => exact keepsProgram_removeTcp ..
  | releaseTcp => exact keepsProgram_releaseTcp ..
  | accept _ _ answer =>
    match answer with
    | .Ok none => exact keepsProgram_accept_none ..
    | .Ok (some _) | .Err _ => cases joined
  | listen => exact keepsProgram_listen ..
  | connect => exact keepsProgram_connect ..
  | setTcpOptions _ _ _ answer =>
    match answer with
    | .Ok () => exact keepsProgram_setTcpOptions_ok ..
    | .Err _ => exact keepsProgram_setTcpOptions_refused ..
  | closeTcp => exact keepsProgram_closeTcp ..
  | abortTcp => exact keepsProgram_abortTcp ..
  | takeTcpIcmpError => exact keepsProgram_takeTcpIcmpError ..
  | takeAbandoned => exact keepsProgram_takeAbandoned ..
  | tcpSendSlice => exact keepsProgram_tcpSendSlice ..
  | tcpSendRoom _ _ answer =>
    match answer with
    | .Ok _ => exact keepsProgram_tcpSendRoom_ok ..
    | .Err _ => exact keepsProgram_tcpSendRoom_refused ..
  | tcpRecvSlice => exact keepsProgram_tcpRecvSlice ..
  | tcpConsume => exact keepsProgram_tcpConsume ..
  | tcpReadable => exact keepsProgram_tcpReadable ..
  | tcpPeek => exact keepsProgram_tcpPeek ..
  | tcpPeekSlice => exact keepsProgram_tcpPeekSlice ..
  | addUdp => exact keepsProgram_addUdp ..
  | removeUdp => exact keepsProgram_removeUdp ..
  | closeUdp => exact keepsProgram_closeUdp ..
  | bindUdp => exact keepsProgram_bindUdp ..
  | setUdpOptions => exact keepsProgram_setUdpOptions ..
  | takeUdpError => exact keepsProgram_takeUdpError ..
  | permitBootstrap => exact keepsProgram_permitBootstrap ..
  | udpSendSlice => exact keepsProgram_udpSendSlice ..
  | udpSendRoom => exact keepsProgram_udpSendRoom ..
  | udpSendWritten => exact keepsProgram_udpSendWritten ..
  | udpRecv => exact keepsProgram_udpRecv ..
  | udpRecvSlice => exact keepsProgram_udpRecvSlice ..
  | udpPeek => exact keepsProgram_udpPeek ..
  | udpPeekSlice => exact keepsProgram_udpPeekSlice ..
  | _ => exact keepsProgram_reads _ rfl

#print axioms keepsProgram_joined

end StackAccept
