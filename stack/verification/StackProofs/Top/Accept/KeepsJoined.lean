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
(`KeepsTcpAccept` has some of its ways); `send_written` of TCP; taking back the permission of a UDP socket. -/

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
  | syncSockets => apply keepsProgram_syncSockets
  | pollAt => apply keepsProgram_pollAt
  | pollDelay => apply keepsProgram_pollDelay
  | setIpAddrs => apply keepsProgram_setIpAddrs
  | setRoutes => apply keepsProgram_setRoutes
  | setAnyIp => apply keepsProgram_setAnyIp
  | joinGroup4 => apply keepsProgram_joinGroup4
  | joinGroup6 => apply keepsProgram_joinGroup6
  | leaveGroup4 => apply keepsProgram_leaveGroup4
  | leaveGroup6 => apply keepsProgram_leaveGroup6
  | setReceiveLimit => apply keepsProgram_setReceiveLimit
  | setReassemblyTimeout => apply keepsProgram_setReassemblyTimeout
  | setHardwareAddr => apply keepsProgram_setHardwareAddr
  | learnNeighbour4 => apply keepsProgram_learnNeighbour4
  | drawPort => apply keepsProgram_drawPort
  | udpMaxSizes => apply keepsProgram_udpMaxSizes
  | addTcp => apply keepsProgram_addTcp
  | removeTcp => apply keepsProgram_removeTcp
  | releaseTcp => apply keepsProgram_releaseTcp
  | accept _ _ answer =>
    match answer with
    | .Ok none => apply keepsProgram_accept_none
    | .Ok (some _) | .Err _ => cases joined
  | listen => apply keepsProgram_listen
  | connect => apply keepsProgram_connect
  | setTcpOptions _ _ _ answer =>
    match answer with
    | .Ok () => apply keepsProgram_setTcpOptions_ok
    | .Err _ => apply keepsProgram_setTcpOptions_refused
  | closeTcp => apply keepsProgram_closeTcp
  | abortTcp => apply keepsProgram_abortTcp
  | takeTcpIcmpError => apply keepsProgram_takeTcpIcmpError
  | takeAbandoned => apply keepsProgram_takeAbandoned
  | tcpSendSlice => apply keepsProgram_tcpSendSlice
  | tcpSendRoom _ _ answer =>
    match answer with
    | .Ok _ => apply keepsProgram_tcpSendRoom_ok
    | .Err _ => apply keepsProgram_tcpSendRoom_refused
  | tcpRecvSlice => apply keepsProgram_tcpRecvSlice
  | tcpConsume => apply keepsProgram_tcpConsume
  | tcpReadable => apply keepsProgram_tcpReadable
  | tcpPeek => apply keepsProgram_tcpPeek
  | tcpPeekSlice => apply keepsProgram_tcpPeekSlice
  | addUdp => apply keepsProgram_addUdp
  | removeUdp => apply keepsProgram_removeUdp
  | closeUdp => apply keepsProgram_closeUdp
  | bindUdp => apply keepsProgram_bindUdp
  | setUdpOptions => apply keepsProgram_setUdpOptions
  | takeUdpError => apply keepsProgram_takeUdpError
  | permitBootstrap => apply keepsProgram_permitBootstrap
  | udpSendSlice => apply keepsProgram_udpSendSlice
  | udpSendRoom => apply keepsProgram_udpSendRoom
  | udpSendWritten => apply keepsProgram_udpSendWritten
  | udpRecv => apply keepsProgram_udpRecv
  | udpRecvSlice => apply keepsProgram_udpRecvSlice
  | udpPeek => apply keepsProgram_udpPeek
  | udpPeekSlice => apply keepsProgram_udpPeekSlice
  | _ => exact keepsProgram_reads _ rfl

#print axioms keepsProgram_joined

end StackAccept
