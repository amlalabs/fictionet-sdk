import StackProofs.Top.Glue.PollNetStartInterface
import LinkLayer.Top.Form.StartTick
import StackProofs.Acceptance.PublicNetStart
import StackProofs.Top.Glue.PollPublicStackStep
import StackProofs.Top.Glue.PollConfiguredEvolvingLinkPacks
import StackProofs.Top.Glue.PollInterfaceConstructor
import StackProofs.Top.Glue.PollNetTraceReached
import UdpLayer.Top.NewFacts

/-! # What the start of a public trace (`PublicNetStart`) shows -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- What Link's log shows at the start: its clock went to the time the network was made at, and nothing went in or out. -/
structure LinkStart {p : PublicProfile} (m : PublicModel p) (startMs : U64) : Prop where
  below : m.linkLog.flatMap m.base.link.r₁.below = []
  above : m.linkLog.flatMap m.base.link.r₁.above = []
  up : m.linkLog.flatMap m.base.link.r₁.up = []
  down : m.linkLog.flatMap m.base.link.r₁.down = []
  latest : m.base.link.r₁.latest m.linkLog = startMs.val
  ticks : LinkLayerForm.OnlyTicks m.linkLog

/-- The model of a fresh network: the settings it was made with, and nothing on record. -/
structure PublicProfile.InitialModel (p : PublicProfile) {state : p.State} (start : PublicNetStart p state)
    (m : PublicModel p) : Prop where
  mtu : m.base.mtu = state.ifaceState.cx.device_ip_mtu
  /-- The device's IP MTU, up to the packets asked for. -/
  usedMtu : ∃ caps, p.driver.capabilities start.device = ok caps ∧
    m.base.mtu.val = StackGlue.Poll.usedMtu start.packetBytes caps
  /-- The clock and the receive limit are the ones asked for. -/
  now : state.ifaceState.now = start.now
  receiveLimit : state.ifaceState.stack.link.receive_limit = start.receiveLimit
  medium : m.base.medium = state.ifaceState.stack.link.medium
  tcpCfg : m.base.tcpCfg = TcpProtoSpec.HostCalls.tcpHostConfig p.tcp.fictionet_layer_tcpmemoryMemoryInst start.tcpCfg start.tcpArenas.rows
  tcpKey : m.base.tcpKey = start.tcpKey
  cookieKey : m.base.cookieKey = start.cookieKey
  udpRows : (udpRowsOf p.udp).count state.sockets.udp.udp.rows = ok m.udpRows
  /-- Link, IP and UDP as the constructors were asked for them. -/
  linkCfg : LinkMadeWith p.driver start.linkArenas start.address start.linkSources start.device m.base.medium m.base.mtu m.base.linkCfg
  ipCfg : ∃ caps mtu, p.driver.capabilities start.device = ok caps ∧ mtu.val = m.base.mtu.val ∧
    m.base.ipCfg = initStackIpConfig mtu caps.loopback start.ipv4Ids.seed
  udpMade : UdpLayerTop.UdpNewMade p.udp.fictionet_layer_udpmemoryMemoryInst start.udpCfg start.udpHost
    start.udpArenas state.sockets.udp.udp m.base.udpCfg m.base.udpFacts
  linkStart : LinkStart m state.ifaceState.stack.last_now
  link : m.linkEvents = []
  /-- IP starts with the places it was given for ordinary messages, but for four. -/
  ring : ∀ q, m.base.ipStart q → (_root_.Link.Calls.placesOf p.ip.messagesRef start.ipArenas.messages).length = q.ring + 4
  ipLog : m.ipLog = []
  ip : m.ipEvents = []
  tcpLog : m.tcpLog = []
  tcp : m.tcpEvents = []
  udp : m.udp.log = []
  udpOrdinary : m.udp.ordinary = []
  accepted : m.accepted = []
  ended : m.ended = []
  /-- IP as the constructor made it. -/
  owed : m.owed = .start state.ifaceState.stack.ip

/-- Calls lead to the link of a new network. -/
theorem PublicNetStart.linkCalled {p : PublicProfile} {state : p.State} (start : PublicNetStart p state) :
    IfaceLinkCalled state.ifaceState :=
  (StackStep.set_receive_limit start.stackLimited).keeps_linkCalled (iface_new_keeps_link linkCalled_calls .new start.ifaceNew)

end StackGlue.Poll
