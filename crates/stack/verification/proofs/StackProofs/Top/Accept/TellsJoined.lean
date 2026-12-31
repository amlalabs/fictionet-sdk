import StackProofs.Top.Accept.EndTcpCalls
import StackProofs.Top.Accept.TellsTcpAdd
import StackProofs.Top.Accept.TellsTcpConnect
import StackProofs.Top.Accept.TellsTcpListen
import StackProofs.Top.Accept.TellsTcpRead
import StackProofs.Top.Accept.TellsTcpRecvConsume
import StackProofs.Top.Accept.TellsTcpSend
import StackProofs.Top.Accept.TellsUdpAddRefused
import StackProofs.Top.Accept.TellsUdpBindRefused
import StackProofs.Top.Accept.TellsUdpSends
import StackProofs.Top.Accept.TellsUdpShown
import StackProofs.Top.Accept.TellsUdpTaken

/-! # `Tells` after a call

`tellsCall_joined` is `TellsCall` for every call on one socket at most, from the theorem of each. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

theorem tellsCall_joined {p : PublicProfile} {before after : p.State} {s : Settings} (call : PublicCall p before after)
    (one : call.onListener = false) (addresses : AddressesHeld before.ifaceState.cx) : TellsCall codeOffsets s call := by
  cases call with
  | addTcp => exact tellsCall_addTcp ..
  | removeTcp => exact tellsCall_removeTcp ..
  | releaseTcp => exact tellsCall_releaseTcp ..
  | abortTcp => exact tellsCall_abortTcp ..
  | closeTcp => exact tellsCall_closeTcp ..
  | setTcpOptions => exact tellsCall_setTcpOptions ..
  | takeTcpIcmpError => exact tellsCall_takeTcpIcmpError ..
  | takeAbandoned => exact tellsCall_takeAbandoned ..
  | listen => exact tellsCall_listen ..
  | connect => exact tellsCall_connect addresses ..
  | openListener | accept | closeListener | abortListener | setListenerOptions => cases one
  | tcpSendSlice => exact tellsCall_tcpSendSlice ..
  | tcpSendRoom => exact tellsCall_tcpSendRoom ..
  | tcpSendWritten => exact tellsCall_tcpSendWritten ..
  | tcpConsume => exact tellsCall_tcpConsume ..
  | tcpRecvSlice => exact tellsCall_tcpRecvSlice ..
  | tcpPeek => exact tellsCall_tcpPeek ..
  | tcpPeekSlice => exact tellsCall_tcpPeekSlice ..
  | addUdp _ answer =>
    match answer with
    | .Ok _ => exact tellsCall_addUdp_given ..
    | .Err _ => exact tellsCall_addUdp_refused ..
  | bindUdp _ _ _ answer =>
    match answer with
    | .Ok () => exact tellsCall_bindUdp_taken ..
    | .Err _ => exact tellsCall_bindUdp_refused addresses ..
  | removeUdp => exact tellsCall_removeUdp ..
  | closeUdp => exact tellsCall_closeUdp ..
  | setUdpOptions => exact tellsCall_setUdpOptions ..
  | takeUdpError => exact tellsCall_takeUdpError ..
  | udpSendSlice => exact tellsCall_udpSendSlice addresses ..
  | udpSendRoom => exact tellsCall_udpSendRoom addresses ..
  | udpSendWritten => exact tellsCall_udpSendWritten addresses ..
  | giveUpUdpRoom => exact tellsCall_giveUpUdpRoom ..
  | udpPeek => exact tellsCall_udpPeek ..
  | udpPeekOptions => exact tellsCall_udpPeekOptions ..
  | udpPeekSlice => exact tellsCall_udpPeekSlice ..
  | udpRecv => exact tellsCall_udpRecv ..
  | udpRecvSlice => exact tellsCall_udpRecvSlice ..
  | permitBootstrap => exact tellsCall_permitBootstrap ..
  | endBootstrap => exact tellsCall_endBootstrap ..
  | setIpAddrs _ answer =>
    match answer with
    | false => exact tellsCall_setting _ rfl
    | true => exact tellsCall_handsUp _ rfl
  | _ => first
    | exact tellsCall_handsUp _ rfl
    | exact tellsCall_interface _ rfl rfl
    | exact tellsCall_setting _ rfl

#print axioms tellsCall_joined

end StackAccept
