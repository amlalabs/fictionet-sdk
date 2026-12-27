import StackProofs.Acceptance.Device
import StackProofs.Top.Glue.PollNetTraceReplay

/-! # What a program sees of a call

`ProgramCall` is a call as its caller sees it: what was passed, what was answered, and
the octets that went either way. It holds no state of the stack. `shownBy` reads it off
a native run.

`Step` is one call with what the device and the clock show of it, and `StepOf` reads it off a
native run. The statement speaks of steps, so it holds no state of the stack either.

`UserCall` is what TCP's record says a user did. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_streams.tcp (TcpName TcpHostCall TcpHostAnswer TcpSetting TcpError)
open IpLayerTop (MulticastCall)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

/-- `out` is what the call left in the caller's buffer. -/
def octetsRead {E : Type} (answer : core.result.Result Usize E) (out : Slice U8) : core.result.Result (List U8) E :=
  match answer with
  | .Ok n => .Ok (out.val.take n.val)
  | .Err e => .Err e

def octetsLent {E : Type} : core.result.Result (Slice U8) E → core.result.Result (List U8) E
  | .Ok s => .Ok s.val
  | .Err e => .Err e

def datagramLent {E : Type} :
    core.result.Result (Slice U8 × sockets.udp.UdpTo) E → core.result.Result (List U8 × sockets.udp.UdpTo) E
  | .Ok (s, from_) => .Ok (s.val, from_)
  | .Err e => .Err e

def datagramRead {E : Type} (answer : core.result.Result (Usize × sockets.udp.UdpTo) E) (out : Slice U8) :
    core.result.Result (List U8 × sockets.udp.UdpTo) E :=
  match answer with
  | .Ok (n, from_) => .Ok (out.val.take n.val, from_)
  | .Err e => .Err e

/-- What CLOSE answers (RFC 9293 3.10.4). -/
inductive Closing where
  | closed
  | unknownHandle
  /-- "error: connection does not exist". -/
  | noConnection

/-- A call that only reads, with its answer: a setting of the interface, or the options or the status
of a socket. -/
inductive Reading where
  | group (v6 : Bool) (group : Nat) (joined : Bool)
  | anyIp (on : Bool)
  | receiveLimit (limit : Usize)
  | reassemblyTimeout (wait : time.Duration)
  | hardware (address : Option (Std.Array U8 6#usize))
  | medium (medium : fictionet_layer_link.Medium)
  /-- The largest IP packet the device carries. -/
  | mtu (mtu : U32)
  | clock (now : time.Instant)
  | addressing (addressing : iface.Addressing)
  /-- The addresses and the routes the interface was given, in the order given. -/
  | addresses (list : List fictionet_layer_ip.given.GivenCidr)
  | routes (list : List fictionet_layer_ip.given.GivenRoute)
  | source (remote : addresses.Address) (answer : Option addresses.Address)
  | broadcast (remote : U32) (answer : Bool)
  | tcpOptions (handle : sockets.TcpHandle) (answer : core.result.Result sockets.tcp.TcpOptions sockets.InvalidHandle)
  | tcpStatus (handle : sockets.TcpHandle) (answer : core.result.Result sockets.tcp.TcpStatus sockets.InvalidHandle)
  | udpOptions (handle : sockets.UdpHandle) (answer : core.result.Result sockets.udp.UdpOptions sockets.InvalidHandle)
  | udpStatus (handle : sockets.UdpHandle) (answer : core.result.Result sockets.udp.UdpStatus sockets.InvalidHandle)

inductive ProgramCall where
  | poll (asked : time.Instant) (answer : iface.PollResult)
  | pollEgress (asked : time.Instant) (answer : iface.PollResult)
  /-- At most one frame is taken, and none sent. -/
  | pollOne (asked : time.Instant) (answer : iface.PollIngressSingleResult)
  | maintenance (asked : time.Instant)
  | sync
  /-- When the next poll is needed. -/
  | wakeAt (asked : time.Instant) (due : Option time.Instant)
  /-- How long until then. -/
  | wakeIn (asked : time.Instant) (wait : Option time.Duration)
  | addresses (asked : List fictionet_layer_ip.given.GivenCidr) (answer : Bool)
  | routes (asked : List fictionet_layer_ip.given.GivenRoute) (answer : Bool)
  | anyIp (on : Bool)
  | group (change : MulticastCall) (answer : Bool)
  | reassemblyTimeout (asked : time.Duration) (answer : Bool)
  | receiveLimit (limit : Usize)
  | hardware (address : Option (Std.Array U8 6#usize)) (answer : Bool)
  | learn4 (address : U32) (link : Std.Array U8 6#usize)
  | tcpAdd (answer : core.result.Result sockets.TcpHandle sockets.Full)
  | tcpListen (handle : sockets.TcpHandle) (at_ : sockets.ListenEndpoint)
      (answer : core.result.Result Unit sockets.tcp.ListenError)
  | tcpConnect (handle : sockets.TcpHandle) (remote : sockets.Endpoint) (from_ : sockets.ListenEndpoint)
      (answer : core.result.Result Unit sockets.tcp.ConnectError)
  | tcpAccept (listener : sockets.listener.Listening)
      (answer : core.result.Result (Option sockets.TcpHandle) sockets.listener.AcceptError)
      (kept : sockets.listener.Listening)
  | tcpClose (handle : sockets.TcpHandle) (answer : Closing)
  | tcpAbort (handle : sockets.TcpHandle) (answer : core.result.Result Unit sockets.InvalidHandle)
  | tcpRelease (handle : sockets.TcpHandle) (answer : core.result.Result Unit sockets.InvalidHandle)
  | tcpRemove (handle : sockets.TcpHandle) (answer : core.result.Result Unit sockets.InvalidHandle)
  | tcpOptions (handle : sockets.TcpHandle) (options : sockets.tcp.TcpOptions)
      (answer : core.result.Result Unit sockets.tcp.OptionsError)
  | tcpSend (handle : sockets.TcpHandle) (data : List U8) (answer : core.result.Result Usize sockets.tcp.SendError)
  /-- The octets the caller left in the room it was given. -/
  | tcpRoom (handle : sockets.TcpHandle) (written : core.result.Result (List U8) sockets.tcp.SendError)
  | tcpWritten (handle : sockets.TcpHandle) (count : Usize) (answer : core.result.Result Unit sockets.tcp.SendError)
  /-- Octets shown and left where they are, `most` at most. -/
  | tcpShown (handle : sockets.TcpHandle) (most : Nat) (answer : core.result.Result (List U8) sockets.tcp.RecvError)
  /-- Octets handed over, `most` at most. -/
  | tcpTaken (handle : sockets.TcpHandle) (most : Nat) (answer : core.result.Result (List U8) sockets.tcp.RecvError)
  | tcpConsume (handle : sockets.TcpHandle) (count : Usize) (answer : core.result.Result Unit sockets.tcp.RecvError)
  /-- The last ICMP error about the connection, taken. -/
  | tcpError (handle : sockets.TcpHandle)
      (answer : core.result.Result (Option fictionet_interface_datagrams.IcmpMessage) sockets.InvalidHandle)
  /-- The octets the connection gave up, counted since the last such call. -/
  | tcpAbandoned (handle : sockets.TcpHandle) (answer : core.result.Result U64 sockets.InvalidHandle)
  | udpAdd (answer : core.result.Result sockets.UdpHandle sockets.Full)
  | udpBind (handle : sockets.UdpHandle) (at_ : sockets.ListenEndpoint)
      (answer : core.result.Result Unit sockets.udp.BindError)
  | udpClose (handle : sockets.UdpHandle) (answer : core.result.Result Unit sockets.InvalidHandle)
  | udpOptions (handle : sockets.UdpHandle) (options : sockets.udp.UdpOptions)
      (answer : core.result.Result Unit sockets.udp.UdpOptionsError)
  | udpSend (handle : sockets.UdpHandle) (data : List U8) (to_ : sockets.udp.UdpTo)
      (answer : core.result.Result Unit sockets.udp.UdpSendError)
  | udpRoom (handle : sockets.UdpHandle) (len : Usize) (to_ : sockets.udp.UdpTo)
      (written : core.result.Result (List U8) sockets.udp.UdpSendError)
  | udpWritten (handle : sockets.UdpHandle) (answer : core.result.Result Unit sockets.udp.UdpSendError)
  /-- The room of the socket given up: what the caller left in it is not sent. A socket without one answers the same.
  The datagrams queued, what was told of errors and every other socket stay as they were. -/
  | udpRoomGivenUp (handle : sockets.UdpHandle) (answer : core.result.Result Unit sockets.InvalidHandle)
  /-- The next datagram shown and left where it is, when it is no longer than `most`. -/
  | udpShown (handle : sockets.UdpHandle) (most : Nat)
      (answer : core.result.Result (List U8 × sockets.udp.UdpTo) sockets.udp.UdpRecvError)
  /-- The IP options of the next datagram, which is left where it is. -/
  | udpOptionsShown (handle : sockets.UdpHandle) (answer : core.result.Result (List U8) sockets.udp.UdpRecvError)
  /-- The next datagram handed over, when it is no longer than `most`. -/
  | udpTaken (handle : sockets.UdpHandle) (most : Nat)
      (answer : core.result.Result (List U8 × sockets.udp.UdpTo) sockets.udp.UdpRecvError)
  /-- The last error of the socket, taken. -/
  | udpError (handle : sockets.UdpHandle)
      (answer : core.result.Result (Option sockets.udp.UdpError) sockets.InvalidHandle)
  /-- The permission to send from 0.0.0.0, given or taken back. -/
  | udpPermission (handle : sockets.UdpHandle) (on : Bool) (done : Bool)
  | reads (what : Reading)
  /-- The draw of a port, and the size limits of a UDP datagram. -/
  | other

/-- What the program sees of a native run. -/
def shownBy {p : PublicProfile} {before after : p.State} : PublicCall p before after → ProgramCall
  | .poll asked answer _ _ => .poll asked answer
  | .pollEgress asked answer _ _ => .pollEgress asked answer
  | .pollIngressSingle asked answer _ _ => .pollOne asked answer
  | .pollMaintenance asked _ _ _ => .maintenance asked
  | .syncSockets _ _ => .sync
  | .pollAt asked due _ _ => .wakeAt asked due
  | .pollDelay asked wait _ _ => .wakeIn asked wait
  | .setIpAddrs asked answer _ _ _ => .addresses asked.val answer
  | .setRoutes asked answer _ _ => .routes asked.val answer
  | .setAnyIp on _ _ _ => .anyIp on
  | .joinGroup4 g answer _ _ => .group (.join4 g) answer
  | .leaveGroup4 g answer _ _ => .group (.leave4 g) answer
  | .joinGroup6 g answer _ _ => .group (.join6 g) answer
  | .leaveGroup6 g answer _ _ => .group (.leave6 g) answer
  | .setReassemblyTimeout asked answer _ _ => .reassemblyTimeout asked answer
  | .setReceiveLimit limit _ _ => .receiveLimit limit
  | .setHardwareAddr address answer _ _ => .hardware address answer
  | .learnNeighbour4 address link _ _ _ => .learn4 address link
  | .addTcp answer _ _ => .tcpAdd answer
  | .listen handle _ at_ answer _ _ => .tcpListen handle at_ answer
  | .connect handle _ remote from_ answer _ _ _ => .tcpConnect handle remote from_ answer
  | .accept listener _ answer _ kept _ => .tcpAccept listener answer kept
  | .closeTcp handle _ answer _ _ => .tcpClose handle (match answer with
      | .Ok _ => .closed | .Err .InvalidHandle => .unknownHandle | .Err .InvalidState => .noConnection)
  | .takeTcpIcmpError handle _ answer _ _ => .tcpError handle answer
  | .takeAbandoned handle _ answer _ _ => .tcpAbandoned handle answer
  | .abortTcp handle _ answer _ _ => .tcpAbort handle answer
  | .releaseTcp handle _ answer _ _ => .tcpRelease handle answer
  | .removeTcp handle _ answer _ _ => .tcpRemove handle answer
  | .setTcpOptions handle _ options answer _ _ => .tcpOptions handle options answer
  | .tcpSendSlice handle _ data answer _ _ => .tcpSend handle data.val answer
  | .tcpSendRoom handle _ answer _ written _ _ => .tcpRoom handle (octetsLent (loanReturned answer written))
  | .tcpSendWritten handle _ count answer _ _ => .tcpWritten handle count answer
  | .tcpReadable handle _ answer _ => .tcpShown handle Usize.max (octetsLent answer)
  | .tcpPeek handle _ most answer _ => .tcpShown handle most.val (octetsLent answer)
  | .tcpPeekSlice handle _ out answer _ filled _ => .tcpShown handle out.length (octetsRead answer filled)
  | .tcpRecvSlice handle _ out answer _ filled _ => .tcpTaken handle out.length (octetsRead answer filled)
  | .tcpConsume handle _ count answer _ _ => .tcpConsume handle count answer
  | .addUdp answer _ _ => .udpAdd answer
  | .takeUdpError handle _ answer _ _ => .udpError handle answer
  | .permitBootstrap handle _ answer _ _ => .udpPermission handle true (match answer with | .Ok _ => true | .Err _ => false)
  | .endBootstrap handle _ answer _ _ => .udpPermission handle false (match answer with | .Ok _ => true | .Err _ => false)
  | .bindUdp handle _ at_ answer _ _ => .udpBind handle at_ answer
  | .closeUdp handle _ answer _ _ => .udpClose handle answer
  | .removeUdp handle _ answer _ _ => .udpClose handle answer
  | .setUdpOptions handle _ options answer _ _ => .udpOptions handle options answer
  | .udpSendSlice handle _ data to_ answer _ _ => .udpSend handle data.val to_ answer
  | .udpSendRoom handle _ len to_ answer _ written _ _ => .udpRoom handle len to_ (octetsLent (loanReturned answer written))
  | .udpSendWritten handle _ answer _ _ => .udpWritten handle answer
  | .giveUpUdpRoom handle _ answer _ _ => .udpRoomGivenUp handle answer
  | .udpPeek handle _ answer _ => .udpShown handle Usize.max (datagramLent answer)
  | .udpPeekOptions handle _ answer _ => .udpOptionsShown handle (octetsLent answer)
  | .udpPeekSlice handle _ out answer filled _ => .udpShown handle out.length (datagramRead answer filled)
  | .udpRecv handle _ answer _ _ => .udpTaken handle Usize.max (datagramLent answer)
  | .udpRecvSlice handle _ out answer _ filled _ => .udpTaken handle out.length (datagramRead answer filled)
  | .hasGroup4 group joined _ => .reads (.group false group.val joined)
  | .hasGroup6 group joined _ => .reads (.group true group.val joined)
  | .readAnyIp on _ => .reads (.anyIp on)
  | .readReceiveLimit limit _ => .reads (.receiveLimit limit)
  | .readReassemblyTimeout wait _ => .reads (.reassemblyTimeout wait)
  | .readHardwareAddr address _ => .reads (.hardware address)
  | .readMedium medium _ => .reads (.medium medium)
  | .deviceIpMtu mtu _ => .reads (.mtu mtu)
  | .readNow now _ => .reads (.clock now)
  | .readAddressing addressing _ => .reads (.addressing addressing)
  | .readIpAddrs list _ => .reads (.addresses list.val)
  | .readRoutes list _ => .reads (.routes list.val)
  | .sourceFor remote answer _ => .reads (.source remote answer)
  | .directedBroadcast remote answer _ => .reads (.broadcast remote answer)
  | .tcpOptions handle _ answer _ => .reads (.tcpOptions handle answer)
  | .tcpStatus handle _ answer _ => .reads (.tcpStatus handle answer)
  | .udpOptions handle _ answer _ => .reads (.udpOptions handle answer)
  | .udpStatus handle _ answer _ => .reads (.udpStatus handle answer)
  | .drawPort .. | .udpMaxSizes .. => .other

/-- One call, as the program, its device and its clock see it. -/
structure Step where
  call : ProgramCall
  /-- The interface's clock after the call, in microseconds. -/
  now : Int
  /-- The frames the call took from the device, and the ones it gave it, in order. -/
  read : List (List U8)
  wrote : List (List U8)
  /-- The lengths the device lent no room for in the call. -/
  refused : List Nat
  /-- The interface's addresses and routes after the call. -/
  addressing : iface.Addressing

/-- The device refused a frame in the call. -/
def Step.noRoom (step : Step) : Prop := step.refused ≠ []

/-- What the calls take from the device and give it. A poll reads all the device has, then
writes; the clock is the one the interface shows after it. -/
def OnTheDevice {p : PublicProfile} {before after : p.State} (call : PublicCall p before after) (now : time.Instant)
    (read : List (List U8)) (refused : List Nat) (wrote : List (List U8)) : Prop :=
  match call with
  | .poll _ _ next _ => ∃ middle, Receives p.driver now before.dev read middle ∧
      Sends p.driver now middle refused wrote next.dev
  | .pollEgress _ _ next _ => read = [] ∧ Sends p.driver now before.dev refused wrote next.dev
  | .pollIngressSingle _ _ next _ => refused = [] ∧ wrote = [] ∧
      ((p.driver.receive before.dev now = ok (none, next.dev) ∧ read = []) ∨
        ∃ frame taken, p.driver.receive before.dev now = ok (some frame, taken) ∧
          p.driver.release taken = ok next.dev ∧ read = [frame.val])
  | _ => read = [] ∧ refused = [] ∧ wrote = []

/-- `step` is what a native run shows. It reads the clock and the addresses by the calls a program
has for them. -/
structure StepOf {p : PublicProfile} {before after : p.State} (call : PublicCall p before after) (step : Step) : Prop where
  said : step.call = shownBy call
  device : ∃ clock, iface.InterfaceOf.impl.now after.ifaceState = ok clock ∧ step.now = clock.micros.val ∧
    OnTheDevice call clock step.read step.refused step.wrote
  addressing : iface.InterfaceOf.addressing after.ifaceState = ok step.addressing

/-- One call of TCP's user, as TCP's record has it with its answer. -/
inductive UserCall where
  | opened (call : TcpHostCall) (nm : TcpName)
  | sent (nm : TcpName) (octets : List U8)
  | received (nm : TcpName) (octets : List U8)
  | closed (nm : TcpName)
  | aborted (nm : TcpName)
  | released (nm : TcpName)
  | set (nm : TcpName) (setting : TcpSetting)
  | refused (call : TcpHostCall) (why : TcpError)
  /-- A status, or an answer that is not one of the call. -/
  | else_ (call : TcpHostCall) (answer : TcpHostAnswer)
  /-- A call without its answer right after it. TCP answers a call before anything else passes. -/
  | unanswered (call : TcpHostCall)

def userCallOf (call : TcpHostCall) (data : Slice U8) (answer : TcpHostAnswer) (out : List U8) : UserCall :=
  match call, answer with
  | _, .Refused why => .refused call why
  | .OpenActive .., .Named nm | .OpenPassive .., .Named nm => .opened call nm
  | .SendWritten nm _ _, .Taken => .sent nm data.val
  | .ReceiveRead nm _, .Received count => .received nm (out.take count.val)
  | .Close nm, .Taken => .closed nm
  | .Abort nm, .Taken => .aborted nm
  | .Release nm, .Taken => .released nm
  | .Set nm setting, .Taken => .set nm setting
  | call, answer => .else_ call answer

/-- The user's calls in a piece of TCP's record, in order. -/
def userCalls : List TcpLayerTopJoin.LayerEvSettle → List UserCall
  | .above (.call (.inl (call, data))) :: .up (.answer (.inl (answer, out))) :: rest =>
    userCallOf call data answer out :: userCalls rest
  | .above (.call (.inl (call, _))) :: rest => .unanswered call :: userCalls rest
  | _ :: rest => userCalls rest
  | [] => []

end StackAccept
