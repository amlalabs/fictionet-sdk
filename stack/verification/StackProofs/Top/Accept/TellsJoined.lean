import StackProofs.Top.Accept.EndTcpCalls
import StackProofs.Top.Accept.TellsTcpOpen
import StackProofs.Top.Accept.TellsTcpRead
import StackProofs.Top.Accept.TellsTcpRecvConsume
import StackProofs.Top.Accept.TellsTcpSend
import StackProofs.Top.Accept.TellsUdpCalls

/-! # `Tells` after a call, for the calls that are joined

`tellsJoined` names them, by what the program sees of the call. `tellsCall_joined` is `TellsCall` for each.

NOT PROVED, so `false` in `tellsJoined`: the four polls; `listen` and `connect` refused (`TellsTcpLastName`,
`TellsTcpConnectBusy` and `TellsCalls` have some of the reasons); `accept` that handed a connection over or was
refused (#1459, #1460); `send_room` of TCP (#954), `send_written` (#1360) and `consume` (#899); a UDP socket that
got no place or no port; what is sent, shown and taken at UDP; its options and its error. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

/-- The calls whose answer is proved to be true of the records. -/
def tellsJoined : ProgramCall → Bool
  | .tcpListen _ _ (.Ok ()) | .tcpConnect _ _ _ (.Ok ()) | .tcpAccept _ (.Ok none) _ | .udpAdd (.Ok _)
  | .udpBind _ _ (.Ok ()) => true
  | .poll .. | .pollOne .. | .pollEgress .. | .maintenance _ | .tcpListen .. | .tcpConnect .. | .tcpAccept ..
  | .tcpRoom .. | .tcpWritten .. | .tcpConsume .. | .udpAdd _ | .udpBind .. | .udpOptions .. | .udpError ..
  | .udpSend .. | .udpRoom .. | .udpWritten .. | .udpShown .. | .udpTaken .. => false
  | _ => true

theorem tellsCall_joined {p : PublicProfile} {before after : p.State} {s : Settings} (call : PublicCall p before after)
    (joined : tellsJoined (shownBy call) = true) : TellsCall codeOffsets s call := by
  cases call with
  | addTcp => exact tellsCall_addTcp ..
  | removeTcp => exact tellsCall_removeTcp ..
  | releaseTcp => exact tellsCall_releaseTcp ..
  | abortTcp => exact tellsCall_abortTcp ..
  | closeTcp => exact tellsCall_closeTcp ..
  | setTcpOptions => exact tellsCall_setTcpOptions ..
  | takeTcpIcmpError => exact tellsCall_takeTcpIcmpError ..
  | takeAbandoned => exact tellsCall_takeAbandoned ..
  | listen _ _ _ answer =>
    match answer with
    | .Ok () => exact tellsCall_listen_ok ..
    | .Err _ => cases joined
  | connect _ _ _ _ answer =>
    match answer with
    | .Ok () => exact tellsCall_connect_ok ..
    | .Err _ => cases joined
  | accept _ _ answer =>
    match answer with
    | .Ok none => exact tellsCall_accept_none ..
    | .Ok (some _) | .Err _ => cases joined
  | tcpSendSlice => exact tellsCall_tcpSendSlice ..
  | tcpRecvSlice => exact tellsCall_tcpRecvSlice ..
  | tcpReadable => exact tellsCall_tcpReadable ..
  | tcpPeek => exact tellsCall_tcpPeek ..
  | tcpPeekSlice => exact tellsCall_tcpPeekSlice ..
  | addUdp answer =>
    match answer with
    | .Ok _ => exact tellsCall_addUdp_given ..
    | .Err _ => cases joined
  | bindUdp _ _ _ answer =>
    match answer with
    | .Ok () => exact tellsCall_bindUdp_taken ..
    | .Err _ => cases joined
  | removeUdp => exact tellsCall_removeUdp ..
  | closeUdp => exact tellsCall_closeUdp ..
  | permitBootstrap => exact tellsCall_permitBootstrap ..
  | endBootstrap => exact tellsCall_endBootstrap ..
  | _ => first
    | exact nomatch joined
    | exact tellsCall_interface _ rfl rfl
    | exact tellsCall_setting _ rfl

#print axioms tellsCall_joined

end StackAccept
