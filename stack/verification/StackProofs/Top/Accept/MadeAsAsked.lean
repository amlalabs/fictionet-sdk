import StackProofs.Acceptance.WholeStack
import StackProofs.Top.Glue.PollNetTraceStartReceivePolicy

/-! # The settings of a network as its constructors made it

`MadeAsAsked` (#865, start rows 5 to 10) is NOT PROVED here.

`startSettings` reads the settings off the model `public_net_constructed_reached` gives and off the
native state. For these settings the fields `ipMtu`, `tcp`, `tcpKey`, `cookieKey`, `udp`,
`receiveLimit` and `started` hold with nothing assumed (`startSettings_asked`). They are seven fields
of the clause, not the clause.

The other fields wait for facts that are not proved. Each private lemma below takes its fact as a
hypothesis and is no proved field:

* `tcpPlaces`: `O12`, of `Tcp::new` alone (TCP).
* `link`: `L1`, of `Link::new` alone (Link), and `LinkMadeAs`, of the start theorem (the stack's start).
  The address is the one `Link::new` was given (six zeros on bare IP) and the reachable time the one it
  drew (`drawnReachable`).
* `device`, `expiry`: `StartRow5`, of the constructors alone, and that the model's IP settings are
  the native ones (the stack's start).
* `udpFacts`: that the offsets' draw of a UDP port is the UDP layer's (row 4).

`udpPlaces`, `udpAddresses`, `udpSizes`, `udpBootstrap`, `udpBuffer`, `udpRows` and `udpKey` have no
lemma here. The UDP configuration of the model is a witness the start theorem hides, and a fact of
`Udp::new` alone (U4) names another witness; only the start theorem can say they are one. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open UdpLayerSim

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {state : p.State}

/-- The settings of a fresh network: those of its model, the UDP sizes it was given, and the receive
limit and the clock of the native state. `tcpPlaces` is the number of rows of TCP's storage. -/
def startSettings (start : PublicNetStart p state) (m : PublicModel p) (tcpPlaces : Nat) : Settings where
  mtu := m.base.mtu
  medium := m.base.medium
  link := m.base.linkCfg
  ip := m.base.ipCfg
  tcp := m.base.tcpCfg
  tcpPlaces
  tcpKey := m.base.tcpKey
  cookieKey := m.base.cookieKey
  udp := start.udpCfg
  udpPlaces := m.base.udpRows.val
  udpStart := m.base.udpCfg
  udpFacts := m.base.udpFacts
  receiveLimit := state.ifaceState.stack.link.receive_limit
  started := state.ifaceState.now.micros.val

/-- Seven fields of `MadeAsAsked` for the settings of a fresh network: the IP MTU is the device's, TCP's
settings and keys and UDP's sizes are the ones given, and so are the receive limit and the clock. -/
theorem startSettings_asked (start : PublicNetStart p state) {m : PublicModel p} (initial : p.InitialModel start m)
    (tcpPlaces : Nat) :
    (startSettings start m tcpPlaces).ip.mtu.val = (startSettings start m tcpPlaces).mtu.val ∧
      (startSettings start m tcpPlaces).tcp = start.tcpCfg ∧
      (startSettings start m tcpPlaces).tcpKey = start.tcpKey ∧
      (startSettings start m tcpPlaces).cookieKey = start.cookieKey ∧
      (startSettings start m tcpPlaces).udp = start.udpCfg ∧
      (startSettings start m tcpPlaces).receiveLimit = start.receiveLimit ∧
      (startSettings start m tcpPlaces).started = start.now.micros.val := by
  obtain ⟨limit, _, _, facts⟩ := new_iface_with_receive_policy start.ifaceNew start.limited
  have clock : state.ifaceState.now = start.fresh.now := by
    have read := congrArg iface.InterfaceOf.now start.iface
    exact read
  refine ⟨m.base.ipMtu, initial.tcpCfg, initial.tcpKey, initial.cookieKey, rfl, limit, ?_⟩
  change state.ifaceState.now.micros.val = _
  rw [clock, facts.nowEq]

/-! ## Joins that wait for a fact -/

/-- O12 (TCP): `Tcp::new` makes a host only on storage with at least as many rows as asked for. -/
def O12 (p : PublicProfile) : Prop :=
  ∀ (config : fictionet_layer_tcp.memory.Config) (arenas : fictionet_layer_tcp.memory.Arenas p.TM p.B p.G p.C p.O)
    (key : Std.Array U8 32#usize) (made : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O),
    fictionet_layer_tcp.Tcp.new p.tcp.fictionet_layer_tcpmemoryMemoryInst config arenas key = ok (some made) →
    ∃ n, p.tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count
        arenas.rows = ok n ∧ config.connections.val ≤ n.val

/-- Not a proved field: it waits for `O12`. -/
private theorem tcpPlaces_of_O12 (o12 : O12 p) (start : PublicNetStart p state) (m : PublicModel p) :
    ∃ n, p.tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count
        start.tcpArenas.rows = ok n ∧ (startSettings start m n.val).tcpPlaces = n.val ∧
      start.tcpCfg.connections.val ≤ n.val :=
  let ⟨n, counted, enough⟩ := o12 _ _ _ _ start.tcpNew
  ⟨n, counted, rfl, enough⟩

/-- L1 (Link): the link `Link::new` makes on the stack's arrays keeps a station for 60 s, calls a
neighbour unreachable after 3 s, holds 16 notices and two routers, and draws its reachable time between
a half and one and a half of 30 s (RFC 4861 6.3.2). -/
def L1 : Prop :=
  ∀ (arenas : StackHeadlineJoin.ArrayLinkArenas) (medium : fictionet_layer_link.Medium)
    (address : Std.Array U8 6#usize) (sources : fictionet_layer_link.Sources) (mtu : U32) made,
    fictionet_layer_link.Link.new StackEffect.Tx.linkMem fictionet_layer_link.memory.Config.DEFAULT arenas medium
      address sources mtu = ok (some made) →
    fictionet_layer_link.KEEP_MS = 60000#u64 ∧
      fictionet_layer_link.memory.Config.DEFAULT.unreachable_ms = 3000#u64 ∧
      fictionet_layer_link.memory.Config.DEFAULT.upward_notices = 16#usize ∧
      fictionet_layer_link.nd.REACHABLE_TIME_MS = 30000#u64 ∧
      _root_.Link.Calls.linkRouterPlaces StackEffect.Tx.linkMem.coreconvertAsRefSelf_Routers6SliceRouter6Inst
        arenas.routers6 = 2 ∧
      ∀ bare, 15000 ≤ (_root_.Link.Calls.linkLayerConfig address sources.nd bare fictionet_layer_link.nd.sample_from
          60000#u64 3000#u64 16#usize 30000#u64 2 mtu).vars₀.reachableTime ∧
        (_root_.Link.Calls.linkLayerConfig address sources.nd bare fictionet_layer_link.nd.sample_from
          60000#u64 3000#u64 16#usize 30000#u64 2 mtu).vars₀.reachableTime ≤ 45000

/-- What the start theorem hides of Link: the model's Link settings are those of the link `Link::new`
made, at the hardware address the interface was given on Ethernet, and at six zeros on bare IP. -/
def LinkMadeAs (start : PublicNetStart p state) (m : PublicModel p) (address : Std.Array U8 6#usize) : Prop :=
  ∃ (arenas : StackHeadlineJoin.ArrayLinkArenas) (made : _),
    fictionet_layer_link.Link.new StackEffect.Tx.linkMem fictionet_layer_link.memory.Config.DEFAULT arenas
      m.base.medium address start.linkSources m.base.mtu = ok (some made) ∧
    m.base.linkCfg = _root_.Link.Calls.linkLayerConfig address start.linkSources.nd
      (match m.base.medium with | .Ethernet => false | .Ip => true) fictionet_layer_link.nd.sample_from
      fictionet_layer_link.KEEP_MS fictionet_layer_link.memory.Config.DEFAULT.unreachable_ms
      fictionet_layer_link.memory.Config.DEFAULT.upward_notices fictionet_layer_link.nd.REACHABLE_TIME_MS
      (_root_.Link.Calls.linkRouterPlaces StackEffect.Tx.linkMem.coreconvertAsRefSelf_Routers6SliceRouter6Inst
        arenas.routers6) m.base.mtu ∧
    (m.base.medium = .Ethernet → start.address = some address) ∧
    (m.base.medium = .Ip → address = Array.repeat 6#usize 0#u8)

/-- The reachable time Link draws at `Link::new` from the sources the interface was given: what
`sample_from` answers on the stream of `linkSources.nd` for the base of 30 s. -/
def drawnReachable (start : PublicNetStart p state) (m : PublicModel p) (address : Std.Array U8 6#usize) : Nat :=
  (_root_.Link.Calls.linkLayerConfig address start.linkSources.nd
    (match m.base.medium with | .Ethernet => false | .Ip => true) fictionet_layer_link.nd.sample_from
    60000#u64 3000#u64 16#usize 30000#u64 2 m.base.mtu).vars₀.reachableTime

/-- Not a proved field: it waits for `L1` and `LinkMadeAs`. The hardware address is the one `Link::new`
was given and the reachable time the one it drew, not any in the range. -/
private theorem link_of_L1 (l1 : L1) (start : PublicNetStart p state) (m : PublicModel p)
    (address : Std.Array U8 6#usize) (made : LinkMadeAs start m address) (tcpPlaces : Nat) :
    (startSettings start m tcpPlaces).link =
        linkSettings (startSettings start m tcpPlaces).medium address (startSettings start m tcpPlaces).mtu.val
          (drawnReachable start m address) ∧
      15000 ≤ drawnReachable start m address ∧ drawnReachable start m address ≤ 45000 ∧
      ((startSettings start m tcpPlaces).medium = .Ethernet → start.address = some address) ∧
      ((startSettings start m tcpPlaces).medium = .Ip → address = Array.repeat 6#usize 0#u8) := by
  obtain ⟨arenas, link, new, cfg, given, zeros⟩ := made
  obtain ⟨keep, unreachable, notices, base, places, range⟩ := l1 _ _ _ _ _ _ new
  refine ⟨?_, (range _).1, (range _).2, given, zeros⟩
  change m.base.linkCfg = linkSettings m.base.medium address m.base.mtu.val (drawnReachable start m address)
  rw [cfg, keep, unreachable, notices, base, places]
  unfold drawnReachable
  generalize m.base.medium = medium
  cases medium <;> rfl

/-- Start row 5, of the constructors alone: the medium is Ethernet on an Ethernet device with an address,
the MTU is the device's without the Ethernet header, or the most the arenas take, and IP starts with no
gateway, a hop limit of 64, a reassembly time of 60 s and ten minutes for a path's MTU. -/
def StartRow5 (start : PublicNetStart p state) : Prop :=
  ∃ caps most, p.driver.capabilities start.device = ok caps ∧
    state.ifaceState.stack.link.medium =
      (match caps.medium, start.address with | .Ethernet, some _ => .Ethernet | _, _ => .Ip) ∧
    arena_mtu p.R p.MB = ok most ∧
    state.ifaceState.cx.device_ip_mtu.val = min (caps.max_transmission_unit.val -
      match state.ifaceState.stack.link.medium with | .Ethernet => 14 | .Ip => 0) most.val ∧
    state.ifaceState.stack.ip.host.config = {
      gateway4 := 0#u32, gateway6 := 0#u128, hop_limit := 64#u8, mtu := state.ifaceState.stack.ip.host.config.mtu
      path_mtu_expiry_ms := (600000#u64, 600000#u64), reassembly_timeout_ms := 60000#u64
      any_ip := false, loopback := caps.loopback }

/-- Not proved fields (`device` and `expiry`): they wait for `StartRow5` and for `native`, that the model's
IP settings are the native ones, which the start theorem hides. -/
private theorem device_of_row5 (start : PublicNetStart p state) {m : PublicModel p} (initial : p.InitialModel start m)
    (row5 : StartRow5 start) (native : m.base.ipCfg = state.ifaceState.stack.ip.host.config) (tcpPlaces : Nat) :
    (∃ caps most, p.driver.capabilities start.device = ok caps ∧
      (startSettings start m tcpPlaces).medium =
        (match caps.medium, start.address with | .Ethernet, some _ => .Ethernet | _, _ => .Ip) ∧
      arena_mtu p.R p.MB = ok most ∧
      (startSettings start m tcpPlaces).mtu.val = min (caps.max_transmission_unit.val -
        match (startSettings start m tcpPlaces).medium with | .Ethernet => 14 | .Ip => 0) most.val ∧
      (startSettings start m tcpPlaces).ip = {
        gateway4 := 0#u32, gateway6 := 0#u128, hop_limit := 64#u8, mtu := (startSettings start m tcpPlaces).ip.mtu
        path_mtu_expiry_ms := (startSettings start m tcpPlaces).ip.path_mtu_expiry_ms
        reassembly_timeout_ms := 60000#u64, any_ip := false, loopback := caps.loopback }) ∧
      (startSettings start m tcpPlaces).ip.path_mtu_expiry_ms = (600000#u64, 600000#u64) := by
  obtain ⟨caps, most, capable, medium, arenas, mtu, config⟩ := row5
  have ip : (startSettings start m tcpPlaces).ip = state.ifaceState.stack.ip.host.config := native
  have expiry : state.ifaceState.stack.ip.host.config.path_mtu_expiry_ms = (600000#u64, 600000#u64) := by
    rw [config]
  refine ⟨⟨caps, most, capable, ?_, arenas, ?_, ?_⟩, ?_⟩
  · change m.base.medium = _
    rw [initial.medium]
    exact medium
  · change m.base.mtu.val = min (_ - match m.base.medium with | .Ethernet => 14 | .Ip => 0) _
    rw [initial.mtu, initial.medium]
    exact mtu
  · rw [ip, expiry]
    exact config
  · rw [ip]
    exact expiry

/-- Not a proved field: it waits for `draw`, that the offsets' draw of a UDP port is the UDP layer's (row 4). -/
private theorem udpFacts_of_row4 (o : Offsets)
    (draw : ∀ key k ports bound, ephemeralDrawOf key k ports bound = o.udpPort key k)
    (start : PublicNetStart p state) (m : PublicModel p) (tcpPlaces : Nat) :
    UdpFactsOf o (startSettings start m tcpPlaces).udpStart (startSettings start m tcpPlaces).udpFacts :=
  let layer := m.base.udpLayer
  { settings := layer.settings, sendBuffer := layer.send_buffer, noOptions := layer.max_send_options
    ports := layer.max_ports, addresses := layer.host_addresses, noTunnels := layer.send_tunnel_ports
    noFragments := layer.local_fragmentation, sends := layer.send_facts, host := layer.host
    range := layer.ephemeral
    draw := by
      change m.base.udpFacts.ephemeralDraw = _
      rw [layer.ephemeral_draw]
      funext k ports bound
      exact draw _ _ _ _ }

#print axioms startSettings_asked

end StackAccept
