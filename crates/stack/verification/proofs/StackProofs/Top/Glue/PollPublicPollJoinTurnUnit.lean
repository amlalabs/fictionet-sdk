import StackProofs.Top.Glue.HearsErrors
import StackProofs.Top.Glue.OwesStay
import StackProofs.Top.Glue.PollNetTraceStepsMade
import StackProofs.Top.Glue.PollPublicPollJoinKept
import StackProofs.Top.Glue.PollPublicPollJoinDeviceOrderStep
import StackProofs.Top.Glue.PollNetTraceDeviceReplayRun
import StackProofs.Top.Glue.PollNetTraceUdpSentIpPosition
import StackProofs.Top.Glue.PollNetTraceWriteProducerCalls

/-! # What one transport turn gave to IP

The unit, its place among all units IP was given by the transports, the frame written for it,
and what each transport passed. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls
open StackHeadlineJoin StackIpTold StackIpLessons
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer ipTakes networkTakes transportsTakes)
open fictionet_layer_udp UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

/-- `crossed` is what UDP passed, and `pair` what both transports passed, in the histories
of `m`: what `PublicCrossed.upper` says there is. -/
structure PublicModel.UpperAt (m : PublicModel p) (crossed : List PublicUdpHistoryItem)
    (pair : List (Ev PollIpUp (layer.Either TcpLayerTop.Ab UdpLayerSim.Ab) (layer.Either layer.NoUnit layer.NoUnit)
      (layer.Either TcpLayerTop.Ur UdpLayerSim.Ur) (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading) PollIpRefusal
      (layer.Either TcpLayerTopJoin.TcpSettleCall PublicUdpQuestion)
      (layer.Either TcpLayerTopJoin.TcpSettleAnswer PublicUdpAnswer) fictionet_interface_datagrams.SendRefusal)) :
    Prop where
  crossing : PublicUdpCrossing [] m.udp.log crossed
  read : UdpEndsRead m.accepted m.ended crossed
  linked : LinkedRecords (unlesson ipLessonCall ipLessonAnswer m.ipEvents) pair
  merged : Merge (Bl := PollIpUp) ipUpRouted fictionet_layer_tcp.PROTOCOL fictionet_layer_udp.PROTOCOL pair m.tcpEvents
    crossed

/-- The frame a device call wrote, as an event of the device. -/
def PublicDeviceCall.written {D : Type} : PublicDeviceCall D → Option (PublicDeviceEvent D)
  | .wrote _ write => some (.transmitted write)
  | _ => none

/-- What one step of `turn`, with the device calls `calls`, gave to IP. `m` and `next` are
the models before and after it. -/
structure PublicTurnUnit (turn : layer.Turn) (went : iface.Went) (calls : List (PublicDeviceCall p.D))
    (m next : PublicModel p) (unit : Option PublicTransportUnit) : Prop where
  /-- One unit if the step sent, and none if it did not. -/
  sent : unit.isSome = true ↔ went = .Sent
  /-- A frame written for it has the unit's octets behind its IP options, after the headers and before Ethernet's padding. The options
  are in IP's header, where IP may have recorded a time. -/
  frame : ∀ handed, unit = some handed → calls ≠ [] → ∃ now write front padding, calls = [.wrote now write] ∧
    write.operation.emitted.val = front ++ handed.2.drop handed.1.options.len.val ++ List.replicate padding 0#u8
  /-- It stands after all units IP was given before. -/
  units : next.transportUnits = m.transportUnits ++ unit.toList
  /-- Link's history gained the frame written, and no other. -/
  link : linkDeviceFrames next.linkEvents = linkDeviceFrames m.linkEvents ++
    calls.filterMap fun | .wrote _ write => some (.transmitted write.operation.emitted.val) | _ => none
  tcp : writtenUnitsDown next.tcpEvents = writtenUnitsDown m.tcpEvents ++
    match turn with | .First => unit.toList | .Second => []
  /-- The unit of a step of TCP passed TCP first, and alone if a frame was written for it. -/
  alone : turn = .First → ∀ handed, unit = some handed → ∃ heard,
    next.tcpEvents = m.tcpEvents ++ .down (.unit handed.1 handed.2) :: heard ∧ (calls ≠ [] → heard = [])
  /-- What UDP passed goes on from any reading of what it had passed. -/
  udp : ∀ {crossed pair}, m.UpperAt crossed pair → ∃ items more, next.UpperAt (crossed ++ items) (pair ++ more) ∧
    writtenUnitsDown items = match turn with | .First => [] | .Second => unit.toList

/-- A UDP step that gave IP a unit ended one datagram by it, the one accepted as `id`, and no other. If the
unit goes from 0.0.0.0, the datagram had its permission when the step started. -/
def PublicUdpPermitted (p : PublicProfile) (before : p.State) (m next : PublicModel p)
    (unit : Option PublicTransportUnit) : Prop :=
  ∀ handed, unit = some handed → ∃ id, next.ended = m.ended ++ [(id, .sent handed.2)] ∧
    (handed.1.initializing = true → UdpGoes p before.sockets m.accepted id)

/-- The same step in the native code: the unit is the one of its listed calls, request and octets, one that left in a frame has
its device call, and one that stayed inside the host is in IP's history. A datagram from 0.0.0.0 went under its permission. -/
structure PublicTurnNative (p : PublicProfile) (turn : layer.Turn) (isIp : Bool) (now : fictionet_core.Time)
    (device : List (PublicDeviceCall p.D))
    (before after : p.State) (m next : PublicModel p) (unit : Option PublicTransportUnit) : Prop where
  listed : ∀ calls, turnStepCalls p turn isIp now before = ok calls → unit.toList = ipCallsUnits calls ∧
    (ipCallsFraming calls ≠ [] → device ≠ []) ∧ CrossedInside before.ifaceState.stack.last_now calls m next
  permitted : turn = .Second → PublicUdpPermitted p before m next unit
  /-- What IP owes after the step it owed before it. -/
  owed : OwesOf (OwesStill before.ifaceState.stack) after.ifaceState.stack.ip
  /-- IP goes on choosing its next hops from the same routes. -/
  routed : IpLayerTop.routing after.ifaceState.stack.ip.host = IpLayerTop.routing before.ifaceState.stack.ip.host
  /-- TCP hears errors at most from a step of UDP: those that the host sent itself for the datagram. -/
  hears : turn = .Second → ∃ own, own.tcp = before.sockets.tcp ∧
    HearsErrors (socketUpper p.tcp p.udp) before.ifaceState.stack.last_now own after.sockets
  /-- What a SYN of a TCP step passed in the queue of replies was put off when the step began. -/
  syns : turn = .First → ∀ handed, unit = some handed → ∃ es, next.tcpLog = m.tcpLog ++ es ∧
    TcpTop.SynsPass p.tcp.fictionet_layer_tcpmemoryMemoryInst (tcpAtMtu before.sockets.tcp.host m.base.mtu) m.tcpLog es
  sent : ∀ handed, unit = some handed → SentHome before.ifaceState.stack handed.1 ∨
    device ≠ [] ∧ PublicIpSent before.ifaceState.stack m next handed

end StackGlue.Poll
