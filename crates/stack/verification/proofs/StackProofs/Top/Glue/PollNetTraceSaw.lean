import StackProofs.Top.Glue.PollNetTraceTcpFrame
import StackProofs.Top.Glue.PollTcpHostRanAnswered
import StackProofs.Top.Glue.PollPublicPollJoinReportsKept
import StackProofs.Top.Glue.PollNetTraceTcpCalls
import StackProofs.Top.Glue.PollNetTraceStepQuietPollCore
import StackProofs.Top.Glue.PollPublicOnClock
import StackProofs.Top.Glue.PollLinkRestsOnRecord
import StackProofs.Top.Glue.PollPublicPollJoinDeviceOrderCall
import StackProofs.Top.Glue.PollNetTraceUdpSends
import StackProofs.Top.Glue.PollNetTraceSettingCalls

/-! # What a call saw, from its native run

`PublicCall.Valid` and `PublicReached` say that a step of the model fits a call. They do not say that
the step is the one the code made: a model with a settlement of a TCP row that the code never ran
fits every call as well. `PublicCall.Saw call start next seen` is the stricter relation: it
names what the native code of the call did.

STATED SO FAR: the calls whose native code calls no layer and takes no device (`layerFree`): the reads,
the peeks, the two wake reads, `setRoutes`, `setUdpOptions` and the three
`take…` calls. They saw nothing, and the model stays. Most of them call no function of a layer at
all. The others read a layer through a function that returns no state (`tcpStatus`,
`tcpPeek`, `tcpPeekSlice`, `udpStatus`, `udpPeek`, `udpPeekOptions`, `udpPeekSlice`, `udpMaxSizes`, `readMedium`,
`readReceiveLimit`, `readHardwareAddr`, `readReassemblyTimeout`, `readAnyIp`, `hasGroup4`, `hasGroup6`),
or return an interface whose stack is the one before (`pollAt`, `pollDelay`). `tcpPeekSlice` also notes in the
socket's entry how many octets it showed, which no layer holds. None of these reads is a
call of a layer's host interface, so none is an event of a layer's history.

`setReceiveLimit` is not among them: it writes Link's receive limit. It has a case of its own, which
says the same of the histories: none holds the limit, so it saw nothing and the model stays.

THE CALLS ON THE TCP TABLE (`tcp`): the call made the host calls `PublicCall.TcpCallsOf` names
(PollNetTraceTcpCalls.lean), a list read off the path its native code took. TCP's history goes on by
exactly those calls and their answers. TCP's own log (`tcpLog`) goes on by `steps`. With no host call
`steps` is empty. With a host call `steps` is STILL FREE here, NOT FIXED: it is whatever TCP's relation holds
with after the calls, since no fact of the TCP layer names the step of a host call from the run. Of the
entries among them, the OPEN of each name answered, and each CLOSE, RELEASE, ABORT and new R2, are tied to
the calls (`onRecord`). They are on the clock of the TCP table (`timed`). Text that waited through them counts its wait
as before (`texts`). The table may have grown first (`grown`), and went through the run of these calls (`ran`).
Stated so far for: `tcpConsume`, `abortTcp`, `closeTcp`, `tcpSendRoom`, `setTcpOptions`, `tcpRecvSlice`,
`tcpSendSlice`, `removeTcp`, `releaseTcp`, `listen`, `connect`, `addTcp`, `tcpSendWritten`.

THE CALLS ON THE UDP TABLE (`udp`): the call added to the model the record `PublicCall.UdpCallsOf`
names (PollNetTraceUdpCalls.lean), read off the native reads of the call and one for the call and the
model before. Stated so far for: `addUdp`, `removeUdp`, `closeUdp`, `endBootstrap`, `permitBootstrap`,
`udpSendRoom`, `udpRecv`, `udpRecvSlice`, and for `udpSendSlice` and `udpSendWritten` that the table
refused by itself. A bind and a datagram that was queued are `made`: the step
`PublicCall.UdpMadeOf` names (PollNetTraceUdpSends.lean), with UDP's own events under an exists.

THE SETTINGS (`setting`): the call made the step `PublicCall.SettingOf` names (PollNetTraceSettingCalls.lean):
the model after and what was shown. Each is a function of the call's arguments, its answer and the native
states before and after for: `setAnyIp`, `joinGroup4`, `joinGroup6`, `leaveGroup4`,
`leaveGroup6`, `setReassemblyTimeout`, `setHardwareAddr`. For `learnNeighbour4` it names the calls the code made and what
each logged, but some of it is NOT FIXED: that file says what.

A LIST OF ADDRESSES THAT IS TAKEN (`taken`): the interface took it (`AddressesGiven`), and then the sockets and IP heard of it
(`PublicTold`): each layer handed up what it owed, as in a poll, and no transport asked IP to send. One that is refused is a
setting.

THE THREE POLLS (`poll`): the step is quiet for Link and IP (`PublicPollQuiet`: no setting, no commit but
from a configuration that was due), what UDP logged reads as what crossed its sides in the call, and TCP's own
events are on the clock the stack has after the call (`PublicOnClock`). Each socket's entry holds what TCP and UDP
handed up for it (`TcpReportsKept`, `UdpErrorsKept`), and text that waited through the poll counts its wait as before
(`PublicTextStood`). After a poll that sends, no timer of Link is due, or the device refused Link's own frame and its
"later" ends Link's record (`LinkRestsOnRecord`). Which events they are is NOT FIXED here: `Valid` and
`PublicReached`, which stand beside `Saw` everywhere it is used, say what they fit.

Every public call but those on a listener has a case, and its native code made such a step (`public_call_stepsSaw`,
PollNetTraceSteps.lean). A call on a listener is made of calls that have one (`PublicCall.listener_steps`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

/-- The calls whose native code calls no layer and takes no device. -/
def PublicCall.layerFree {before after : p.State} : PublicCall p before after → Bool
  | .pollAt .. | .pollDelay .. | .setRoutes ..
  | .sourceFor .. | .readNow .. | .readAddressing ..
  | .readIpAddrs .. | .readRoutes .. | .readHardwareAddr .. | .readMedium .. | .readReceiveLimit ..
  | .readReassemblyTimeout .. | .readAnyIp .. | .hasGroup4 .. | .hasGroup6 .. | .udpMaxSizes ..
  | .takeTcpIcmpError .. | .takeAbandoned ..
  | .listenerStatus .. | .listenerOptions .. | .tcpStatus .. | .tcpOptions .. | .tcpPeek .. | .tcpPeekSlice ..
  | .setUdpOptions .. | .takeUdpError ..
  | .udpStatus .. | .udpOptions .. | .udpPeek .. | .udpPeekOptions .. | .udpPeekSlice .. => true
  | _ => false

/-- What the answer of a poll tells: a socket changed, or no frame was read. -/
def PublicCall.Tells {before after : p.State} : PublicCall p before after → Prop
  | .poll _ answer .. | .pollEgress _ answer .. => answer ≠ .None
  | .pollIngressSingle _ answer .. => answer ≠ .PacketProcessed
  | _ => True

/-- The two polls that send. -/
def PublicCall.sendsFrames {before after : p.State} : PublicCall p before after → Bool
  | .poll .. | .pollEgress .. => true
  | _ => false

/-- What the sockets and IP heard at an interface that took a list of addresses. -/
structure PublicTold (before after : p.State) (m next : PublicModel p) (seen : List (PublicObservation p)) : Prop where
  reached : PublicReached p before m
  follows : m.Follows seen next
  kept : PublicPollKept before after seen m True
  timed : PublicOnClock after m next ⟨before.ifaceState.stack.last_now, before.ifaceState.clockMicros⟩
  unasked : PublicUnasked m next

/-- What the native code of the call did to the model, and what it showed. -/
inductive PublicCall.Saw {p : PublicProfile} : {before after : p.State} → PublicCall p before after →
    PublicModel p → PublicModel p → List (PublicObservation p) → Prop where
  /-- A call that calls no layer and takes no device saw nothing. -/
  | nothing {before after : p.State} (call : PublicCall p before after) (free : call.layerFree = true)
      (model : PublicModel p) : PublicCall.Saw call model model []
  /-- `setReceiveLimit` writes Link's receive limit, which no history holds: it saw nothing. -/
  | receiveLimit {before : p.State} (limit : Usize) (next : p.Iface)
      (ran : iface.settings.InterfaceOf.set_receive_limit p.link.mem p.ip.mem before.ifaceState limit = ok next) (model : PublicModel p) :
      PublicCall.Saw (PublicCall.setReceiveLimit (p := p) (before := before) limit next ran) model model []
  /-- A call on the TCP table made the host calls its code made, and no other. -/
  | tcp {before after : p.State} (call : PublicCall p before after)
      (calls : List (TcpLayerTopJoin.TcpSettleCall × TcpLayerTopJoin.TcpSettleAnswer)) (named : call.TcpCallsOf calls)
      (steps : List TcpLayerTopJoin.TcpSettleEv) (quiet : calls = [] → steps = [])
      (model : PublicModel p) (onRecord : CallsOnRecord model.tcpLog calls steps)
      (timed : Machines.Calls.Stamped model.tcpRules model.tcpLog before.sockets.tcp.now (model.tcpLog ++ steps))
      {larger : p.TcpTable} {more : Bool} (grown : StackEffect.TcpTableGrown p.tcp before.sockets.tcp larger more)
      {opens : Usize → Prop}
      (ran : TcpTableRanCalls p.tcp p.storage.tcpLayer model.base.mtu opens larger calls after.sockets.tcp)
      (texts : PublicTextStood model before.sockets.tcp.host after.sockets.tcp.host steps) :
      PublicCall.Saw call model (model.tcpRan steps calls) (tcpRanSeen steps calls)
  /-- A poll is quiet for Link and IP, its answer tells of what the transports heard, and TCP's events are on
  the clock the stack has after it. After one that sends, no timer of Link is late by its record. -/
  | poll {before after : p.State} (call : PublicCall p before after) (polls : call.isPoll = true)
      (model next : PublicModel p) (seen : List (PublicObservation p))
      (kept : PublicPollKept before after seen model call.Tells)
      (timed : PublicOnClock after model next (pollClock after))
      (rests : call.sendsFrames = true → LinkRestsOnRecord call.Refused after next) :
      PublicCall.Saw call model next seen
  /-- A call on the UDP table added the record its native reads name, and no other. -/
  | udp {before after : p.State} (call : PublicCall p before after) (model : PublicModel p) (record : UdpRecord)
      (named : call.UdpCallsOf model record) : PublicCall.Saw call model (record.next model) record.seen
  /-- A bind, or a datagram that was queued. -/
  | made {before after : p.State} (call : PublicCall p before after) (model next : PublicModel p)
      (seen : List (PublicObservation p)) (named : call.UdpMadeOf model next seen) : PublicCall.Saw call model next seen
  /-- A settings call made the step `SettingOf` names, and no other. -/
  | setting {before after : p.State} (call : PublicCall p before after) (model next : PublicModel p)
      (seen : List (PublicObservation p)) (named : call.SettingOf model next seen) : PublicCall.Saw call model next seen
  /-- A list of addresses that is taken: the interface took it, and then the sockets and IP heard of it. -/
  | taken {before : p.State} (cidrs : Slice fictionet_core.addresses.Cidr) {took next : p.Iface} {told : p.Sockets}
      (ran : iface.InterfaceOf.set_ip_addrs p.link.mem p.ip.mem p.tcp p.udp before.ifaceState cidrs before.sockets = ok (true, next, told))
      (gives : iface.InterfaceOf.give_ip_addrs p.link.mem p.ip.mem before.ifaceState cidrs = ok (true, took))
      {model mid last : PublicModel p} {taking telling : List (PublicObservation p)}
      (gave : AddressesGiven before.ifaceState cidrs true took model mid taking)
      (tells : PublicTold (before.withIface took) ((before.withIface next).withSockets told) mid last telling) :
      PublicCall.Saw (PublicCall.setIpAddrs (p := p) (before := before) cidrs true next told ran) model last
        (taking ++ telling)

/-- The law of one call at one reached state, with the step its native code made. -/
def PublicCall.StepsSaw {before after : p.State} (call : PublicCall p before after) (start : PublicModel p) :
    Prop :=
  ∃ next seen, call.Saw start next seen ∧ call.Valid p start next seen ∧ PublicReached p after next

variable {before after : p.State} {call : PublicCall p before after} {model : PublicModel p}

/-- There is a step. -/
theorem PublicCall.StepsSaw.steps (saw : call.StepsSaw model) : call.Steps model :=
  let ⟨next, seen, _, valid, reached⟩ := saw
  ⟨next, seen, valid, reached⟩

/-- A call that calls no layer and takes no device, to a state the same model is reached at. -/
theorem PublicCall.StepsSaw.quiet (device : call.DeviceCalls []) (reached : PublicReached p after model)
    (ip : call.IpSteps [] := by exact rfl) (free : call.layerFree = true := by rfl) : call.StepsSaw model :=
  ⟨model, [], .nothing call free model, .quiet call device ip, reached⟩

/-- `setReceiveLimit`, to a state the same model is reached at. -/
theorem PublicCall.StepsSaw.receiveLimit {limit : Usize} {next : p.Iface}
    {ran : iface.settings.InterfaceOf.set_receive_limit p.link.mem p.ip.mem before.ifaceState limit = ok next}
    (reached : PublicReached p (before.withIface next) model) :
    (PublicCall.setReceiveLimit (p := p) (before := before) limit next ran).StepsSaw model :=
  ⟨model, [], .receiveLimit limit next ran model, .quiet _ rfl rfl, reached⟩

/-- A call on the TCP table whose host calls are the ones its code made, after the table grew. -/
theorem PublicCall.StepsSaw.tcpRanOn {larger next : p.TcpTable} {more : Bool} {iface : p.Iface}
    {call : PublicCall p before { before.withTcp next with ifaceState := iface }}
    (lower : PublicLowerReached p iface model)
    (device : call.DeviceCalls []) (reached : PublicReached p before model)
    {opens : Usize → Prop} {calls : List (TcpLayerTopJoin.TcpSettleCall × TcpLayerTopJoin.TcpSettleAnswer)}
    (named : call.TcpCallsOf calls) (grown : StackEffect.TcpTableGrown p.tcp before.sockets.tcp larger more)
    (ran : TcpTableRanCalls p.tcp p.storage.tcpLayer model.base.mtu opens larger calls next)
    (ip : call.IpSteps [] := by exact rfl) :
    call.StepsSaw model :=
  let ⟨steps, quiet, onRecord, timed, texts, valid, after⟩ :=
    tcpRanOn_made (onDevice := call.DeviceCalls) (onIp := call.IpSteps) lower device reached grown ran.1 ran.2.1 ip
  ⟨_, _, .tcp call calls named steps quiet model onRecord timed grown ran texts, valid, after⟩

/-- A call on the TCP table whose host calls are the ones its code made. -/
theorem PublicCall.StepsSaw.tcpRan {next : p.TcpTable} {call : PublicCall p before (before.withTcp next)}
    (device : call.DeviceCalls []) (reached : PublicReached p before model)
    {opens : Usize → Prop} {calls : List (TcpLayerTopJoin.TcpSettleCall × TcpLayerTopJoin.TcpSettleAnswer)}
    (named : call.TcpCallsOf calls)
    (ran : TcpTableRanCalls p.tcp p.storage.tcpLayer model.base.mtu opens before.sockets.tcp calls
      next)
    (ip : call.IpSteps [] := by exact rfl) :
    call.StepsSaw model :=
  .tcpRanOn (next := next) (iface := before.ifaceState) (call := call) reached.lower device reached named (.same p.storage.tcpLayer.rows _) ran ip

/-- A bind, or a datagram that was queued. -/
theorem PublicCall.StepsSaw.made {next : PublicModel p} {seen : List (PublicObservation p)}
    (named : call.UdpMadeOf model next seen) (valid : call.Valid p model next seen)
      (reached : PublicReached p after next) :
    call.StepsSaw model :=
  ⟨next, seen, .made call model next seen named, valid, reached⟩

/-- A settings call whose step is the one `SettingOf` names. -/
theorem PublicCall.StepsSaw.setting {next : PublicModel p} {seen : List (PublicObservation p)}
    (valid : call.Valid p model next seen) (reached : PublicReached p after next)
    (named : call.SettingOf model next seen) : call.StepsSaw model :=
  ⟨next, seen, .setting call model next seen named, valid, reached⟩

#print axioms PublicCall.StepsSaw.setting
#print axioms PublicCall.StepsSaw.tcpRan
#print axioms PublicCall.StepsSaw.steps
#print axioms PublicCall.StepsSaw.receiveLimit
#print axioms PublicCall.StepsSaw.quiet

end StackGlue.Poll
