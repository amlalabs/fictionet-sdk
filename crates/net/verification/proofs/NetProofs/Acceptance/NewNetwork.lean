import NetProofs.Acceptance.NewMemory
import StackProofs.Top.Glue.PollNetTraceStart

/-! # A new network

`NewNetworkMeets` says, of the calls in `Makers`, for every device, setting, limit and time:

* each call on the settings changes its own setting and no other (`SettingsKept`);
* `Builder::build` always answers and leaves the device as it was. It gives a network exactly when
  the ports, the device, the limits and the allocator allow it, and otherwise the error of the first
  of these that does not (`Answers`);
* the network it gives stands on new memory (`NewMemory`), and is one the whole-stack statement
  starts from, made on the user's settings, secrets and sizes, at the time the caller gave
  (`OnSettings`). The time is any `now`.

**It is a statement about the public call alone.** `native.build` is the translated
`Builder::build`; no text of it is written by hand, and the memory is no argument: it is what the
call itself made.

**The allocator's answer is a model written by hand** (`alloc.vec.Vec.refused`,
`crates/net/verification/proofs/NetModels/TryReserveExact.lean`). It depends only on the type of the values, the
length of the vector and the count asked for, so **a run where the allocator grants the first of two
equal requests and refuses the second is covered by no theorem**. `Room` is that model's answers to
what `build` asks. No theorem says that memory is there: where the model refuses, `build` answers
`ArenasRefused`, and nothing here says when that is.

**`Builder::build_in` is tested, not proved.** It is not translated, and no clause here is about
it, the caller's arenas or `Error::TooSmall`. Its runs are `crates/net/tests/suite/accept_new_network_lent.rs`
and `built_sockets.rs`.

What it names beside the calls:

* Of `net`, private: `NewMemory` says a new UDP row by `iface::build::unbound`, and the memory has
  the type `iface::build::SetMemory`. No clause is about another private function.
* Of the stack and the layers: `arena_mtu`, and IP's `data_in` and `SLOTS`, for what the arenas take;
  the device's `capabilities`; TCP's `Conn.closed_with_flight`, `Run.EMPTY` and `NO_RESET`, UDP's
  `Queue.new`, `Meta.EMPTY` and its addresses' `NONE`, and the set's `TcpEntry.EMPTY` and
  `UdpEntry.EMPTY`, for new memory; `EARLY_RUNS`, `RESETS`, `MIN_RECEIVE_BUFFER` and `usize::MAX`
  for the settings the user did not give.
* `PublicNetStart`, the start of the whole-stack statement. It names the constructors of the layers,
  `Stack.set_receive_limit`, and `TcpLayerTopStart.InstallsCookieKey`.

What it does not say:

* Three of the eight default limits: how many octets a TCP connection receives and sends and how many
  runs its scoreboard has before `Builder::tcp` is called. Only that they are sizes a network can
  have (`Taken`); with no connections they size nothing.
* In which order the allocator is asked, and that nothing is asked after a refusal.

`NewNetworkWrong.lean` and `NewNetworkWrongSet.lean` have the wrong builders this refuses. Each is
`native` with another `build`, made of `Builder::build` and nothing under it, and each is refused by
what its calls answer. Where the refusal needs a network, it has the premise that the allocator
gives one (`Room`): under a model that refuses everything there is no network to be wrong. The
native run is `crates/net/tests/suite/accept_new_network.rs`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll

set_option autoImplicit false

namespace NetAccept

/-! ## The settings -/

/-- Each call on the settings changes its own and no other. -/
structure SettingsKept (make : Makers) : Prop where
  config : ∀ hardware isn ports link ipv4Ids,
    make.config hardware isn ports link ipv4Ids = ok ⟨hardware, isn, ports, link, ipv4Ids, none, none, core.num.Usize.MAX⟩
  udpPorts : ∀ config source, make.udpPorts config source = ok { config with udp_ports := some source }
  cookieKey : ∀ config key, make.cookieKey config key = ok { config with cookie_key := some key }
  receiveLimit : ∀ config limit, make.receiveLimit config limit = ok { config with receive_limit := limit }
  /-- No sockets, and limits a network can have, as `Limits::new` documents them. -/
  builder : ∀ config, ∃ limits, make.builder config = ok ⟨config, limits⟩ ∧
    limits.tcp.connections.val = 0 ∧ limits.tcp.early_runs = fictionet_layer_tcp.memory.EARLY_RUNS ∧
    limits.tcp.resets = fictionet_layer_tcp.RESETS ∧
    limits.udp = ⟨0#usize, 1#usize, fictionet_layer_udp.MIN_RECEIVE_BUFFER⟩ ∧ Taken (sizesOf limits)
  /-- The scoreboard has a run for each two segments of 536 octets (RFC 9293 3.7.1) and one more. -/
  tcp : ∀ {acquire R MB} (b : Builder acquire R MB) (connections receive send : Usize), ∃ runs : Usize,
    runs.val = send.val / 1072 + 1 ∧ make.tcp b connections receive send =
      ok { b with limits := { b.limits with tcp := { b.limits.tcp with
        connections := connections, receive_bytes := receive, send_bytes := send, runs := runs } } }
  udp : ∀ {acquire R MB} (b : Builder acquire R MB) (sockets entries payload : Usize),
    make.udp b sockets entries payload = ok { b with limits := { b.limits with udp := ⟨sockets, entries, payload⟩ } }
  limits : ∀ {acquire R MB} (b : Builder acquire R MB) limits, make.limits b limits = ok { b with limits := limits }
  acquiring : ∀ {acquire R MB} (b : Builder acquire R MB), make.acquiring b = ok ⟨b.config, b.limits⟩
  ipArenas : ∀ {acquire R MB} (R2 MB2 : Usize) (b : Builder acquire R MB),
    make.ipArenas R2 MB2 b = ok ⟨b.config, b.limits⟩

/-! ## What is refused, and with what -/

/-- The Ethernet address asked for; none on bare IP. -/
def etherOf : fictionet_net.wire.HardwareAddress → Option (Std.Array U8 6#usize)
  | .Ip => none
  | .Ethernet a => some a

/-- `mtu` is the IP MTU the network uses: the device's, without the 14 octets of an
Ethernet header, up to what the arenas take. -/
def UsesMtu (R MB : Usize) (caps : device.DeviceCapabilities) (mtu : Nat) : Prop :=
  ∃ most, arena_mtu R MB = ok most ∧ mtu = min most.val
    (match caps.medium with
      | .Ethernet => caps.max_transmission_unit.val - 14
      | .Ip => caps.max_transmission_unit.val)

/-- The device is one a network can be made on. -/
def Serves (R MB : Usize) (caps : device.DeviceCapabilities) (hardware : fictionet_net.wire.HardwareAddress) : Prop :=
  ∃ mtu data, UsesMtu R MB caps mtu ∧
    fictionet_layer_ip.memory.data_in R fictionet_layer_ip.reasm.SLOTS = ok data ∧
    -- RFC 791 section 3.2: every link carries 68 octets.
    68 ≤ mtu ∧
    -- RFC 1122 section 3.3.2: a host reassembles 576 octets at least, and what its link carries.
    max mtu 576 ≤ data.val + 20 ∧
    -- RFC 8200 section 5: on a link IPv6 runs on, 1500 octets.
    (1280 ≤ mtu → 1500 ≤ data.val + 40) ∧
    -- No message of ICMP is longer than an IP datagram.
    MB.val / 4 ≤ 65535 ∧
    -- IEEE 802.3: a station's own address is not of a group, and not zero.
    (∀ a, caps.medium = .Ethernet → hardware = .Ethernet a →
      (∃ first, a.val[0]? = some first ∧ first.val % 2 = 0) ∧ ∃ octet ∈ a.val, octet ≠ 0#u8) ∧
    -- RFC 894: on an Ethernet, IP datagrams go in Ethernet frames, so the station has an address.
    (caps.medium = .Ethernet → ∃ a, hardware = .Ethernet a)

/-- A network with UDP sockets has a source of UDP ports. -/
def PortsGiven (config : NetConfig) (limits : NetLimits) : Prop :=
  limits.udp.sockets.val ≠ 0 → config.udp_ports.isSome

/-- What `Builder::build` answers, and when: the first of the ports, the device, the limits and the
memory that is wrong gives the error. `Room` is the allocator's answer, by the model. No other error
is one of `build`'s. -/
def Answers {acquire : Bool} {R MB : Usize} (caps : device.DeviceCapabilities) (b : Builder acquire R MB) {T : Type} :
    core.result.Result T NetError → Prop :=
  let cfg := sizesOf b.limits
  let device := PortsGiven b.config b.limits ∧ Serves R MB caps b.config.hardware
  fun
  | .Ok _ => device ∧ Taken cfg ∧ Fits cfg ∧ Room cfg ∧ RowsNumbered cfg
  | .Err .NoUdpPorts => ¬ PortsGiven b.config b.limits
  | .Err .Device => PortsGiven b.config b.limits ∧ ¬ Serves R MB caps b.config.hardware
  | .Err (.Layout .InvalidConfig) => device ∧ ¬ Taken cfg
  | .Err (.Layout .Overflow) => device ∧ Taken cfg ∧ ¬ Fits cfg
  | .Err .ArenasRefused => device ∧ Taken cfg ∧ Fits cfg ∧ ¬ (Room cfg ∧ RowsNumbered cfg)
  | .Err _ => False

/-! ## The network made -/

/-- The key of the UDP ports: the source given, and zeros when none was, for then no socket draws
one. -/
def udpKeyOf (config : NetConfig) : Std.Array U8 32#usize :=
  match config.udp_ports with
  | some source => source.seed
  | none => Array.repeat 32#usize 0#u8

/-- `start` is made on the user's settings, at the user's time, and on this memory. -/
structure OnSettings {p : PublicProfile} (config : NetConfig) (cfg : sockets.layout.SocketConfig)
    (memory : MemoryOf p) (device : p.D) (now : time.Instant) {state : p.State} (start : PublicNetStart p state) :
    Prop where
  now : start.now = now
  device : start.device = device
  address : start.address = etherOf config.hardware
  receiveLimit : start.receiveLimit = config.receive_limit
  /-- Each secret is the one given for its use. -/
  linkSources : start.linkSources = config.link
  ports : start.ports = config.ports
  ipv4Ids : start.ipv4Ids = config.ipv4_ids
  isnKey : start.tcpKey = config.isn_key.seed
  cookieKey : start.cookieKey = config.cookie_key.map (·.seed)
  /-- A new network has no address, and no room for a datagram before it has one. -/
  udpHost : start.udpHost = ⟨0#u32, 0#u128, 0#usize, 0#usize, udpKeyOf config⟩
  id : start.id = cfg.id
  tcpSizes : start.tcpCfg = cfg.tcp
  udpSizes : start.udpCfg = cfg.udp
  tcpRows : start.tcpArenas = { rows := memory.tcp_rows, owed := memory.tcp_owed }
  tcpEntries : start.tcpEntries = memory.tcp_entries
  udpRows : start.udpArenas = { rows := memory.udp_rows, addresses := memory.udp_addresses }
  udpEntries : start.udpEntries = memory.udp_entries
  /-- What a status answers for the capacity of a buffer is its size. -/
  capacities : start.caps = ⟨cfg.tcp.receive_bytes, cfg.tcp.send_bytes, cfg.udp.entries, cfg.udp.payload_bytes⟩

/-- `n`, with the device its caller holds. -/
def stateOf {p : PublicProfile} (n : Network p) (dev : p.D) : p.State :=
  { ifaceState := n.iface.core, dev := dev, sockets := n.sockets }

/-- A run of `Builder::build`: it answers, with the device as it was, as `Answers` says, and a network it
gives stands on new memory and is a start of the whole-stack statement on the settings asked for. -/
def Builds {D : Type} {acquire : Bool} {R MB : Usize} (driver : device.Device D) (b : Builder acquire R MB)
    (caps : device.DeviceCapabilities) (dev : D) (now : time.Instant)
    (run : Result (Answer (heapOf acquire R MB driver) × D)) : Prop :=
  ∃ answer, run = ok (answer, dev) ∧ Answers caps b answer ∧
    ∀ net, answer = .Ok net →
      ∃ memory : MemoryOf (heapOf acquire R MB driver), NewMemory (sizesOf b.limits) memory ∧
        ∃ start : PublicNetStart (heapOf acquire R MB driver) (stateOf net dev),
          OnSettings b.config (sizesOf b.limits) memory dev now start

/-- The statement, for the makers `make`. -/
structure NewNetworkMeets (make : Makers) : Prop where
  settings : SettingsKept make
  /-- `Builder::build`, on any device that tells what it can do, at any time. -/
  build : ∀ {D : Type} {acquire : Bool} (R MB : Usize) (driver : device.Device D) (b : Builder acquire R MB) (dev : D)
    (caps : device.DeviceCapabilities), driver.capabilities dev = ok caps → ∀ (now : time.Instant),
      Builds driver b caps dev now (make.build driver b dev now)

/-- **A new network is as asked.** The calls that run. -/
def NewNetworkIsAsAsked : Prop := NewNetworkMeets native

end NetAccept
