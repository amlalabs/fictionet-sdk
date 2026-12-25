import StackProofs.Top.Accept.EndTcpCalls
import StackProofs.Top.Accept.TellsTcpOpen
import StackProofs.Top.Accept.TellsTcpRead
import StackProofs.Top.Accept.TellsTcpRecvConsume
import StackProofs.Top.Accept.TellsTcpSend
import StackProofs.Top.Accept.TellsUdpAddRefused
import StackProofs.Top.Accept.TellsUdpBindRefused
import StackProofs.Top.Accept.TellsUdpShown
import StackProofs.Top.Accept.TellsUdpTaken

/-! # `Tells` after a call, for the calls that are joined

`tellsJoined` names them, by what the program sees of the call. `tellsCall_joined` is `TellsCall` for each.

NOT PROVED, so `false` in `tellsJoined`: `listen` and `connect` refused (`TellsTcpLastName`, `TellsTcpConnectBusy`
and `TellsCalls` have some of the reasons); `accept` that handed a connection over or was refused (#1459, #1460);
`send_room` of TCP (#954), `send_written` (#1360) and `consume` (#899); `bind` of a UDP socket refused for its address
(#1530, #643); what is sent at UDP. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

/-- The calls whose answer is proved to be true of the records. -/
def tellsJoined : ProgramCall → Bool
  | .tcpListen _ _ (.Ok ()) | .tcpConnect _ _ _ (.Ok ()) | .tcpAccept _ (.Ok none) _ => true
  | .tcpListen .. | .tcpConnect .. | .tcpAccept .. | .tcpRoom .. | .tcpWritten .. | .tcpConsume ..
  | .udpBind _ _ (.Err .NotLocal) | .udpSend .. | .udpRoom .. | .udpWritten .. => false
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
    | .Err _ => exact tellsCall_addUdp_refused ..
  | bindUdp _ _ _ answer =>
    match answer with
    | .Ok () => exact tellsCall_bindUdp_taken ..
    | .Err .NotLocal => cases joined
    | .Err e => exact tellsCall_bindUdp_refused _ _ (by rintro rfl; cases joined)
  | removeUdp => exact tellsCall_removeUdp ..
  | closeUdp => exact tellsCall_closeUdp ..
  | setUdpOptions => exact tellsCall_setUdpOptions ..
  | takeUdpError => exact tellsCall_takeUdpError ..
  | udpPeek => exact tellsCall_udpPeek ..
  | udpPeekSlice => exact tellsCall_udpPeekSlice ..
  | udpRecv => exact tellsCall_udpRecv ..
  | udpRecvSlice => exact tellsCall_udpRecvSlice ..
  | permitBootstrap => exact tellsCall_permitBootstrap ..
  | endBootstrap => exact tellsCall_endBootstrap ..
  | _ => first
    | exact nomatch joined
    | exact tellsCall_poll _ rfl
    | exact tellsCall_interface _ rfl rfl
    | exact tellsCall_setting _ rfl

#print axioms tellsCall_joined

end StackAccept
