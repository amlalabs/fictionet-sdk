import StackProofs.Top.Glue.PollNetTraceModel
import StackProofs.Top.Glue.PollNetTraceCrossing
import StackProofs.Top.Glue.PollNetTraceUdpEndsKept
import StackProofs.Top.Glue.PollNetTraceUdpRooms
import StackProofs.Top.Glue.PollPublicPollJoinIpLog
import StackProofs.Top.Glue.PollBuilderOrderInit
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceFrameLiftCarrier
import StackProofs.Top.Glue.PollMixedAppliedRoutes
import StackProofs.Top.Glue.PollNativeOwedOutputContract
import StackProofs.Top.Glue.PollNativeTransportRouteHistory
import StackProofs.Top.Glue.PollPublicUdpFacadeHistory
import StackProofs.Top.Glue.PollPublicEmptyRoutesClosedCore

/-! # What holds at a state a public trace reached

`PublicReached p state model` relates the native state to the model, part by part.
Each part reads only the native fields it names, so a call that leaves those fields
alone keeps the part (`PollNetTraceFrame`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines Machines.Calls
open FictionetSpec.Ip.Host IpLayerTop
open StackHeadlineJoin (ipUpRouted)
open StackIpTold (ipLessonCall ipLessonAnswer)

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

/-- The stack with no receive limit. The Link relation is of the link as it reads a frame
within the limit; a longer one never reaches its decoder. -/
abbrev unlimitedStack {R MB : Usize} (s : Stack R MB) : Stack R MB :=
  { s with link := { s.link with receive_limit := core.num.Usize.MAX } }

/-- The book of the control messages at `point` is that of IP at `ip`, and the messages it sent
are those IP's whole log sends, in order: the same clock, octets, TOS and next hop. -/
structure PublicOwedAt (ip : StackDriven.IpState p.R p.MB) (l : List IpNativeRoutedEv) (point : IpOwedPoint p.R p.MB) :
    Prop where
  layer : point.ip = ip
  here : point.book.At ip.host
  sent : point.book.sent = ipOwedOutputs l

/-- The same for some point that the model's goes on to by native calls of IP, in order. -/
def PublicOwedOutputs (m : PublicModel p) (ip : StackDriven.IpState p.R p.MB) (l : List IpNativeRoutedEv) : Prop :=
  ∃ next, m.owed.GoesOn next ∧ PublicOwedAt ip l next

/-- Link and IP at their histories, with what a call reads of the stack's clock. -/
structure PublicLowerReached (p : PublicProfile) (s : p.Iface) (m : PublicModel p) : Prop where
  lower : ColdWildcardLowerAt m.base.link m.base.linkClock m.base.ipCfg [] [] [] publicInitialSix m.base.ipStart
    (unlimitedStack s.stack) m.linkTarget m.linkLog m.linkEvents m.ipLog m.ipEvents
  ready : LowerStackReady s.stack
  /-- The addresses UDP reads are ones a host can hold. -/
  sources : StackUdpAddressValidity s.stack
  /-- The stack's own copy of `any_ip`. The one in the UDP layer is renewed by a sync. -/
  anyIpCopied : (addressListsOf s.stack.addresses).any_ip = s.stack.ip.host.config.any_ip
  medium : s.stack.link.medium = m.base.medium
  /-- The interface's generation is never one a fresh socket set has. -/
  marked : StackConfigGenMarked s.stack.config_gen
  deviceMtu : s.cx.device_ip_mtu = m.base.mtu
  maxTime : s.stack.last_now ≤ facade.MAX_INSTANT_MS
  timeRead : facade.micros_to_ms s.now.micros = ok s.stack.last_now
  installed : InstalledRoutesFrom s m.applied
  owed : PublicOwedAt s.stack.ip m.ipLog m.owed

/-- A fresh TCP host has the device MTU zero. The first sync with the interface, or an
active open, writes the interface's. -/
abbrev tcpAtMtu {TM B G C O : Type} (host : fictionet_layer_tcp.Tcp TM B G C O) (mtu : U32) :
    fictionet_layer_tcp.Tcp TM B G C O := { host with device_mtu := mtu }

/-- TCP at its history. No call before the first sync reads the device MTU, so the
history is that of a host with the interface's from the start. -/
def PublicTcpReached (p : PublicProfile) (t : p.TcpTable) (m : PublicModel p) : Prop :=
  TcpLayerTopJoin.OpenResolutionRelWithSettle p.tcp.fictionet_layer_tcpmemoryMemoryInst p.storage.tcpLayer
    m.base.tcpCfg m.base.tcpKey m.base.cookieKey m.base.mtu (tcpAtMtu t.host m.base.mtu) m.tcpLog m.tcpEvents

structure PublicUdpReached (p : PublicProfile) (sockets : p.Sockets) (m : PublicModel p) : Prop where
  carrier : PublicSourceCarrier p.udp m.base.udpCfg m.base.udpFacts m.base.udpRows
    (UdpSourceNative p.udp.fictionet_layer_udpmemoryMemoryInst.AddressListInst)
    (PublicUdpOrdinalSourceAlignment m.accepted) m.udp sockets
  /-- The datagrams the RFC model holds as ordinary ones are the ledger's, in order. -/
  aligned : ∃ q tagged, PublicSourceState p.udp.fictionet_layer_udpmemoryMemoryInst m.base.udpCfg m.base.udpFacts
      m.base.udpRows sockets.udp.udp m.udp.ordinary m.udp.log.model q tagged m.udp.entries m.udp.lookups m.udp.refusal ∧
    PublicUdpOrdinalAlignment m.accepted m.udp tagged
  ledger : ∃ owing, UdpLedger m.accepted m.ended owing ∧
    UdpOrdinaryOwing sockets.udp.udp m.accepted m.udp.refusal owing
  /-- A room `send_room` gave stands on a bound row, to ends that a send may have. -/
  rooms : UdpRoomsMade p.udp sockets.udp

/-- What crossed between the layers is one run: what Link gave IP is what IP took,
and what IP gave TCP and UDP, and they IP, is what the others took. -/
structure PublicCrossed (p : PublicProfile) (m : PublicModel p) : Prop where
  lower : Machines.Calls.Joined m.base.link.r₁ _root_.Link.Calls.linkReading
    (ipNativeRoutedRfc m.base.ipCfg [] [] [] publicInitialSix) RfcFormIpReading.ipReading
    m.linkLog m.linkEvents m.ipLog m.ipEvents
  ip : Kept (ipNativeRoutedRfc m.base.ipCfg [] [] [] publicInitialSix) RfcFormIpReading.ipReading m.ipLog m.ipEvents
  tcp : Kept (TcpLayerTopJoin.openResolutionFormWithSettle m.base.tcpCfg m.base.mtu m.base.tcpKey m.base.cookieKey)
    TcpLayerTopJoin.tcpReadingWithSettle m.tcpLog m.tcpEvents
  udp : Kept (retainedUdpForm m.base.udpFacts m.base.udpCfg) publicUdpReading m.udp.ordinary m.udp.log.model
  upper : ∃ crossed H, PublicUdpCrossing m.udp.log crossed ∧ UdpEndsRead m.accepted m.ended crossed ∧
    LinkedRecords (unlesson ipLessonCall ipLessonAnswer m.ipEvents) H ∧
    Merge (Bl := PollIpUp) ipUpRouted fictionet_layer_tcp.PROTOCOL fictionet_layer_udp.PROTOCOL H m.tcpEvents crossed

structure PublicReached (p : PublicProfile) (state : p.State) (m : PublicModel p) : Prop where
  lower : PublicLowerReached p state.ifaceState m
  tcp : PublicTcpReached p state.sockets.tcp m
  udp : PublicUdpReached p state.sockets m
  crossed : PublicCrossed p m
  /-- TCP has the interface's device MTU, or the sockets have never synced with the
  interface. Then the next poll syncs them first. -/
  synced : state.sockets.tcp.host.device_mtu = m.base.mtu ∨ state.sockets.config_gen.bv.getLsbD 0 = false

end StackGlue.Poll
