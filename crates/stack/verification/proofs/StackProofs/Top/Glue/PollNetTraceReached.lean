import StackProofs.Acceptance.Inside
import StackProofs.Lemmas.SidesAnswered
import LinkLayer.Top.Form.Agree
import StackProofs.Top.Glue.PollPublicReachedSettingsLinkPolls
import StackProofs.Top.Glue.PollAppliedHeld
import StackProofs.Top.Glue.PollTcpHostRan
import StackProofs.Top.Glue.PollNetTraceLeftOnly
import StackProofs.Top.Glue.PollNetTraceTcpLeftOnly
import StackProofs.Top.Glue.PollUdpSizesWritten
import StackProofs.Top.Glue.PollNetTraceModel
import StackProofs.Top.Glue.PollNetTraceCrossing
import StackProofs.Top.Glue.PollNetTraceUdpEndsKept
import StackProofs.Top.Glue.PollNetTraceUdpRooms
import StackProofs.Top.Glue.PollPublicPollJoinIpLog
import StackProofs.Top.Glue.PollBuilderOrderInit
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceFrameLiftCarrier
import StackProofs.Top.Glue.PollNativeOwedOutputContract
import StackProofs.Top.Glue.PollNativeTransportRouteHistory
import StackProofs.Top.Glue.PollPublicUdpFacadeHistory

/-! # What holds at a state a public trace reached

`PublicReached p state model` relates the native state to the model, part by part.
Each part reads only the native fields it names, so a call that leaves those fields
alone keeps the part (`PollNetTraceFrame`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines Machines.Calls
open FictionetSpec.Ip.Host IpLayerTop
open StackHeadlineJoin (ipUpRouted)
open StackIpTold (ipLessonCall ipLessonAnswer)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {p : PublicProfile}

/-- The stack with no receive limit. The Link relation is of the link as it reads a frame
within the limit; a longer one never reaches its decoder. -/
abbrev unlimitedStack {im : IpMemory} (s : stackOn! lm im) : stackOn! lm im :=
  { s with link := { s.link with receive_limit := core.num.Usize.MAX } }

/-- The IP layer at `point` is `ip`. -/
structure PublicOwedAt (ip : StackDriven.IpState p.ip) (l : List IpNativeRoutedEv) (point : IpOwedPoint p.ip) :
    Prop where
  layer : point.ip = ip

/-- The reached Ethernet record is read at the latest clock of its Link log.
The model's configuration target can lag an aligned Link after a poll. -/
def PublicArpRecorded (p : PublicProfile) (s : p.Iface) (m : PublicModel p) : Prop :=
  m.base.medium = .Ethernet → ∀ now : U64,
    (LinkLayerForm.linkConfigRfc m.base.linkCfg).latest m.linkLog = now.val →
    LinkLayerForm.LinkArpRecord m.base.linkCfg
      { (unlimitedStack s.stack).link with now } m.linkLog

/-- Link and IP at their histories, with what a call reads of the stack's clock. -/
structure PublicLowerReached (p : PublicProfile) (s : p.Iface) (m : PublicModel p) : Prop where
  lower : ColdWildcardLowerAt m.base.link m.base.linkClock m.base.ipCfg [] [] [] publicInitialSix m.base.ipStart
    (unlimitedStack s.stack) m.linkTarget m.linkLog m.linkEvents m.ipLog m.ipEvents
  ready : LowerStackReady s.stack
  /-- The addresses UDP reads are ones a host can hold. -/
  sources : StackUdpAddressValidity s.stack
  /-- The stack's own copy of `any_ip`. The one in the UDP layer is renewed by a sync. -/
  anyIpCopied : (addressListsOf s.stack.addresses).any_ip = s.stack.ip.host.config.any_ip
  /-- The stack's own copy of the payload sizes. The one in the UDP layer is renewed by a sync. -/
  sizesCopied : PayloadsAt m.base.mtu.val s.stack.sizes
  medium : s.stack.link.medium = m.base.medium
  /-- The interface's generation is never one a fresh socket set has. -/
  marked : StackConfigGenMarked s.stack.config_gen
  deviceMtu : s.cx.device_ip_mtu = m.base.mtu
  maxTime : s.stack.last_now ≤ facade.MAX_INSTANT_MS
  timeRead : fictionet_core.clock.micros_to_ms s.now.micros = ok s.stack.last_now
  installed : InstalledRoutesFrom s m.applied
  owed : PublicOwedAt s.stack.ip m.ipLog m.owed
  /-- Calls lead to the interface's link. -/
  called : IfaceLinkCalled s
  /-- The layers hold the addressing last applied, and only the routes the interface shows may be newer. -/
  held : AppliedHeld s m.applied
  arp : PublicArpRecorded p s m

/-- **At every reached state** IP has places for four addresses and eight routes of each family. -/
theorem PublicLowerReached.table_limits {s : p.Iface} {m : PublicModel p} (at_ : PublicLowerReached p s m) :
    tableLimits s.stack.ip.host = ((4#usize, 4#usize), (8#usize, 8#usize)) :=
  at_.lower.ip.table_limits

/-- TCP at its history, with what it left alone. No call before the first sync reads the device MTU, so the
history is that of a host with the interface's from the start. -/
def PublicTcpReached (p : PublicProfile) (t : p.TcpTable) (m : PublicModel p) : Prop :=
  TcpLeftRel p.tcp.fictionet_layer_tcpmemoryMemoryInst p.storage.tcpLayer
    m.base.tcpCfg m.base.tcpKey m.base.cookieKey m.base.mtu (tcpAtMtu t.host m.base.mtu) m.tcpLog m.tcpEvents

structure PublicUdpReached (p : PublicProfile) (sockets : p.Sockets) (m : PublicModel p) : Prop where
  carrier : PublicSourceCarrier p.udp m.base.udpCfg m.base.udpFacts m.udpRows
    (UdpSourceNative p.udp.fictionet_layer_udpmemoryMemoryInst.AddressListInst)
    (PublicUdpOrdinalSourceAlignment m.accepted) m.udp sockets
  /-- The datagrams the RFC model holds as ordinary ones are the ledger's, in order. -/
  aligned : ∃ q tagged, PublicSourceState p.udp.fictionet_layer_udpmemoryMemoryInst m.base.udpCfg m.base.udpFacts
      m.udpRows sockets.udp.udp m.udp.ordinary m.udp.log.model q tagged m.udp.entries m.udp.refusal ∧
    PublicUdpOrdinalAlignment m.accepted m.udp tagged
  ledger : ∃ owing, UdpLedger m.accepted m.ended owing ∧
    UdpOrdinaryOwing sockets.udp.udp m.accepted m.udp.refusal owing
  /-- A room `send_room` gave stands on a bound row, to ends that a send may have. -/
  rooms : UdpRoomsMade p.udp sockets.udp
  /-- The table keeps queue sizes that the configuration asks for, so a row it gets later has them. -/
  queues : sockets.udp.queue_entries.val ≠ 0 ∧ m.base.udpCfg.cap ≤ sockets.udp.queue_bytes.val
  /-- The datagrams wait in the order they were accepted. -/
  order : InQueueOrder m.accepted

/-- The log of IP gives the link nothing for an address of the host's own, and nothing stays inside the host where the device brings
it back. -/
def PublicModel.Inside {p : PublicProfile} (m : PublicModel p) (log : List IpNativeRoutedEv) : Prop :=
  StackAccept.StaysInside m.base.ipCfg (ipEvolvedStart m.base.ipCfg [] [] [] publicInitialSix fun _ => True) (m.base.medium = .Ip)
      log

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
  inside : m.Inside m.ipLog
  upper : ∃ crossed H, PublicUdpCrossing [] m.udp.log crossed ∧ UdpEndsRead m.accepted m.ended crossed ∧
    LinkedRecords (unlesson ipLessonCall ipLessonAnswer m.ipEvents) H ∧
    Merge (Bl := PollIpUp) ipUpRouted fictionet_layer_tcp.PROTOCOL fictionet_layer_udp.PROTOCOL H m.tcpEvents crossed ∧
    StackAccept.SidesAnswered H m.tcpEvents crossed

/-- The transports hold what the interface's MTU gives: TCP the device MTU, and UDP the payload sizes. The first sync
gives both, and nothing takes them away. -/
def PublicSynced (p : PublicProfile) (state : p.State) (m : PublicModel p) : Prop :=
  state.sockets.tcp.host.device_mtu = m.base.mtu ∧ PayloadsAt m.base.mtu.val (udpSizes state.sockets.udp.udp)

theorem PublicSynced.withTcp {state : p.State} {m : PublicModel p} (synced : PublicSynced p state m) {next : p.TcpTable}
    (kept : next.host.device_mtu = state.sockets.tcp.host.device_mtu) : PublicSynced p (state.withTcp next) m :=
  ⟨kept.trans synced.1, synced.2⟩

theorem PublicSynced.withUdp {state : p.State} {m : PublicModel p} (synced : PublicSynced p state m) {next : p.UdpTable}
    (kept : udpSizes next.udp = udpSizes state.sockets.udp.udp) : PublicSynced p (state.withUdp next) m := by
  refine ⟨synced.1, ?_⟩
  change PayloadsAt _ (udpSizes next.udp)
  rw [kept]; exact synced.2

structure PublicReached (p : PublicProfile) (state : p.State) (m : PublicModel p) : Prop where
  lower : PublicLowerReached p state.ifaceState m
  tcp : PublicTcpReached p state.sockets.tcp m
  udp : PublicUdpReached p state.sockets m
  crossed : PublicCrossed p m
  /-- The transports hold what the interface's MTU gives, or the sockets have never synced with the
  interface. Then the next poll syncs them first. -/
  synced : PublicSynced p state m ∨ state.sockets.config_gen &&& ~~~9223372036854775808#u64 = 0#u64
  /-- Every frame Link was given and left alone is a control frame left while Link's rules were not finished. -/
  linkLeft : LinkLeftOnly m.base.medium m.base.link.r₁ m.linkLog m.linkEvents

/-- The model says nothing of the packets that stayed inside the host in this egress. -/
theorem PublicReached.withTurns {s : p.State} {m : PublicModel p} (reached : PublicReached p s m) (local_turns : U8) :
    PublicReached p { s with ifaceState := { s.ifaceState with local_turns } } m :=
  { reached with lower := { reached.lower with held := { reached.lower.held with } } }

/-- Frame lemma: any reached state whose Link log and events are unchanged keeps `linkLeft`. -/
theorem PublicReached.of_same_link {before after : p.State} {m next : PublicModel p}
    (reached : PublicReached p before m) (base : next.base = m.base) (log : next.linkLog = m.linkLog)
    (events : next.linkEvents = m.linkEvents)
    (lower : PublicLowerReached p after.ifaceState next) (tcp : PublicTcpReached p after.sockets.tcp next)
    (udp : PublicUdpReached p after.sockets next) (crossed : PublicCrossed p next)
    (synced : PublicSynced p after next ∨
      after.sockets.config_gen &&& ~~~9223372036854775808#u64 = 0#u64) :
    PublicReached p after next where
  lower := lower
  tcp := tcp
  udp := udp
  crossed := crossed
  synced := synced
  linkLeft := by rw [base, log, events]; exact reached.linkLeft

/-- Frame lemma: any reached state whose Link log grows while Link's boundary events stay the same
keeps `linkLeft`. -/
theorem PublicReached.of_link_log_append {before after : p.State} {m next : PublicModel p}
    (reached : PublicReached p before m) (base : next.base = m.base)
    {more : List LinkLayerForm.LinkConfigEv} (log : next.linkLog = m.linkLog ++ more)
    (events : next.linkEvents = m.linkEvents)
    (lower : PublicLowerReached p after.ifaceState next) (tcp : PublicTcpReached p after.sockets.tcp next)
    (udp : PublicUdpReached p after.sockets next) (crossed : PublicCrossed p next)
    (synced : PublicSynced p after next ∨
      after.sockets.config_gen &&& ~~~9223372036854775808#u64 = 0#u64) :
    PublicReached p after next where
  lower := lower
  tcp := tcp
  udp := udp
  crossed := crossed
  synced := synced
  linkLeft := by rw [base, log, events]; exact reached.linkLeft.append_log

/-- Frame lemma: any reached state whose Link log grows and whose new Link boundary events leave no
frame alone keeps `linkLeft`. -/
theorem PublicReached.of_link_quiet {before after : p.State} {m next : PublicModel p}
    (reached : PublicReached p before m) (base : next.base = m.base)
    {more : List LinkLayerForm.LinkConfigEv} {added : List PollLinkEv}
    (log : next.linkLog = m.linkLog ++ more) (events : next.linkEvents = m.linkEvents ++ added)
    (taken : ∀ b, .offered b ∉ added)
    (lower : PublicLowerReached p after.ifaceState next) (tcp : PublicTcpReached p after.sockets.tcp next)
    (udp : PublicUdpReached p after.sockets next) (crossed : PublicCrossed p next)
    (synced : PublicSynced p after next ∨
      after.sockets.config_gen &&& ~~~9223372036854775808#u64 = 0#u64) :
    PublicReached p after next where
  lower := lower
  tcp := tcp
  udp := udp
  crossed := crossed
  synced := synced
  linkLeft := by rw [base, log, events]; exact reached.linkLeft.append taken

end StackGlue.Poll
