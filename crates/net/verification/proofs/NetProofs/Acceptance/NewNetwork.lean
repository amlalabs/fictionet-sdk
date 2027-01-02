import NetProofs.Acceptance.HeapProfile
import NetProofs.Acceptance.LentMemory
import StackProofs.Top.Glue.PollNetTraceStart

/-! # A new network

`NewNetworkMeets` says, of the calls in `Makers`, for every device, setting, limit and time:

* each call on the settings changes its own setting and no other (`SettingsKept`);
* `Builder::build` always answers and leaves the device as it was. It gives a network exactly when the device, the limits
  and the heap allow it, and otherwise the error of the first of these that does not (`Answers`);
* **when the heap refuses a request, whichever it is, the answer is `Allocation`, and every block
  granted before has gone back**. For a device or limits that are refused, the heap is asked nothing;
* the network it gives stands on new memory (`NewLinkMemory` for its link, `NewIpMemory` for its IP, `NewMemory` for its
  sockets), which owns every block the heap gave, and is one the whole-stack statement starts from, made on the user's
  settings, secrets and sizes, at the time the caller gave (`OnSettings`). The time is any `now`;
* `Limits::try_memory_bytes` answers the octets the blocks of the network need together, no more and
  no less, or what is wrong with the limits (`Sizes`), and `Limits::memory_bytes` the same number;
* `Builder::build_in` refuses a device and limits as `Builder::build` does, then memory shorter than that number,
  with the number itself (`TooSmall`). With as many octets or more it does as `Builder::build` on any heap that has
  them (`Lends`), and **never answers `Allocation`: `memory_bytes` octets are enough**.

**It is a statement about the public calls, on any heap.** `native.build` and `native.buildIn` are the translated
`Builder::build_from` and `Builder::build_on`, all of `Builder::build` and `Builder::build_in` but the choice of the heap.
No text of it is written by hand, and the memory is no argument: it is what the call itself made. The heap is any that
keeps the promise of `Heap.lean`. What stands between that promise and the program's allocator is trusted, and listed in
`docs/proofs.md`.

The heap of `Builder::build_in` is any that has the octets of the program's memory to give. What the one it makes
does with them is trusted, as listed there.

What it names beside the calls:

* Of `net`, private: `iface::build::SetMemory`, the type of the memory. A new UDP row is written out.
* Of the stack and the layers: the device's `capabilities`; TCP's `Conn.closed_with_flight`, `Run.EMPTY` and
  `NO_RESET`, UDP's `Queue.new`, `Meta.EMPTY`, a socket's fields and its addresses' `NONE`, the set's `TcpEntry.EMPTY` and
  `UdpEntry.EMPTY`, the link's `NO_NEIGHBOUR`, `NO_NEIGHBOUR6`, `NOTHING_UP` and `Arenas.on`, and IP's `NO_MESSAGE`,
  `data_in` and `Arenas.on`, for new memory; `usize::MAX` for a receive limit the user did not give.
* `PublicNetStart`, the start of the whole-stack statement. It names the constructors of the layers,
  the interface's `set_receive_limit`, and `TcpLayerTopStart.InstallsCookieKey`.

What it does not say: in which order the heap is asked, and that nothing is asked after a refusal.

**Not proved: that the blocks go back after `ArenasRefused`.** The clause says that all were granted,
and no call of the heap gives one back. The constructors of the layers own the memory by then, and
drop it when they refuse it. The translation has no drop, so Lean cannot see it. Tests do:
`crates/net/src/net/builder/tests.rs` for the blocks of the link, of IP and of the sockets together, and
`crates/net/src/iface/owned/tests.rs` for the sockets', whichever layer refuses. `build` comes there only on a
heap that grants more than 2^32 rows, or places for more resets than half of what a `usize` counts.

`NewNetworkWrong.lean` and `NewNetworkWrongSet.lean` have the wrong builders this refuses. Each is
`native` with another `build`, made of `Builder::build` and nothing under it, and each is refused by
what its calls answer. The native run is `crates/net/tests/suite/accept_new_network.rs`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll

set_option autoImplicit false

namespace NetAccept

universe u

/-! ## The settings -/

/-- What `TcpBuffers::new` and `UdpBuffers::new` give. No number of runs is named there. -/
def defaultTcp : TcpSizes := { receive_bytes := 65536#usize, send_bytes := 65536#usize, early_runs := none }
def defaultUdp : UdpSizes := { datagrams := 16#usize, bytes := 65536#usize }

/-- The limits that `Builder::build` makes a network on: one group of each kind of socket, of the default sizes. On a heap
that has memory to give later the sizes do not matter (`StartPlaces`, `StartQueues`): a socket takes its own when it
opens. -/
def limitsOf {A : Type} (memory : NetCapacity A) : NetLimits where
  tcp := .from [(memory.tcp, defaultTcp)] (by scalar_tac)
  udp := .from [(memory.udp, defaultUdp)] (by scalar_tac)
  resets := memory.resets
  neighbors := memory.neighbors
  packet_bytes := memory.packet_bytes
  icmp_messages := memory.icmp_messages

/-- Each call on the settings changes its own and no other. -/
structure SettingsKept (make : Makers.{u}) : Prop where
  /-- The sizes `TcpBuffers` and `UdpBuffers` document. -/
  tcpBuffers : make.tcpBuffers = ok defaultTcp
  tcpReceiveBytes : ∀ buffers octets, make.tcpReceiveBytes buffers octets = ok { buffers with receive_bytes := octets }
  tcpSendBytes : ∀ buffers octets, make.tcpSendBytes buffers octets = ok { buffers with send_bytes := octets }
  tcpEarlyRuns : ∀ buffers count, make.tcpEarlyRuns buffers count = ok { buffers with early_runs := some count }
  udpBuffers : make.udpBuffers = ok defaultUdp
  udpDatagrams : ∀ buffers count, make.udpDatagrams buffers count = ok { buffers with datagrams := count }
  udpBytes : ∀ buffers octets, make.udpBytes buffers octets = ok { buffers with bytes := octets }
  /-- No sockets, places for neighbours that follow the sockets, packets of 1500 octets and 16 ICMP messages. -/
  noSockets : make.noSockets = ok {
    tcp := .from [] (by simp), udp := .from [] (by simp), resets := 4#usize
    neighbors := .ForSockets, packet_bytes := 1500#usize, icmp_messages := 16#usize }
  tcpSockets : ∀ limits groups, make.tcpSockets limits groups = ok { limits with tcp := groups }
  udpSockets : ∀ limits groups, make.udpSockets limits groups = ok { limits with udp := groups }
  tcpResets : ∀ limits count, make.tcpResets limits count = ok { limits with resets := count }
  neighbors : ∀ limits count, make.neighbors limits count = ok { limits with neighbors := .Set count }
  packetBytes : ∀ limits octets, make.packetBytes limits octets = ok { limits with packet_bytes := octets }
  icmpMessages : ∀ limits count, make.icmpMessages limits count = ok { limits with icmp_messages := count }
  /-- No sockets, the rest as with `Limits`; no SYN cookies, no limit on a frame, and the global allocator. -/
  builder : ∀ hardware secrets, make.builder hardware secrets = ok ⟨hardware, secrets, none, core.num.Usize.MAX,
    { tcp := 0#usize, udp := 0#usize, resets := 4#usize, neighbors := .ForSockets, packet_bytes := 1500#usize
      icmp_messages := 16#usize, allocator := .mk }⟩
  builderIn : ∀ hardware secrets limits,
    make.builderIn hardware secrets limits = ok ⟨hardware, secrets, none, core.num.Usize.MAX, limits⟩
  synCookies : ∀ {M : Type} {acquire} (b : Builder M acquire) key,
    make.synCookies b key = ok { b with cookie_key := some ⟨key⟩ }
  receiveLimit : ∀ {M : Type} {acquire} (b : Builder M acquire) octets,
    make.receiveLimit b octets = ok { b with receive_limit := octets }
  acquiring : ∀ {M : Type} {acquire} (b : Builder M acquire), make.acquiring b =
    ok ⟨b.hardware, b.secrets, b.cookie_key, b.receive_limit, b.memory⟩
  tcpCapacity : ∀ {A : Type} {acquire} (b : Builder (NetCapacity A) acquire) count,
    make.tcpCapacity b count = ok { b with memory := { b.memory with tcp := count } }
  udpCapacity : ∀ {A : Type} {acquire} (b : Builder (NetCapacity A) acquire) count,
    make.udpCapacity b count = ok { b with memory := { b.memory with udp := count } }
  heapResets : ∀ {A : Type} {acquire} (b : Builder (NetCapacity A) acquire) count,
    make.heapResets b count = ok { b with memory := { b.memory with resets := count } }
  heapNeighbors : ∀ {A : Type} {acquire} (b : Builder (NetCapacity A) acquire) count,
    make.heapNeighbors b count = ok { b with memory := { b.memory with neighbors := .Set count } }
  heapPacketBytes : ∀ {A : Type} {acquire} (b : Builder (NetCapacity A) acquire) octets,
    make.heapPacketBytes b octets = ok { b with memory := { b.memory with packet_bytes := octets } }
  heapIcmpMessages : ∀ {A : Type} {acquire} (b : Builder (NetCapacity A) acquire) count,
    make.heapIcmpMessages b count = ok { b with memory := { b.memory with icmp_messages := count } }
  allocator : ∀ {A B : Type} {acquire} clone (b : Builder (NetCapacity A) acquire) (allocator : B),
    make.allocator clone b allocator = ok { b with memory := { b.memory with allocator } }

/-! ## What is refused, and with what -/

/-- The Ethernet address asked for; none on bare IP. -/
def etherOf : fictionet_net.address.HardwareAddress → Option (Std.Array U8 6#usize)
  | .Ip => none
  | .Ethernet a => some a

/-- The longest IP packet the device takes: an Ethernet frame has 14 octets of header before it. -/
def ipMtuOf (caps : device.DeviceCapabilities) : Nat :=
  match caps.medium with
  | .Ethernet => caps.max_transmission_unit.val - 14
  | .Ip => caps.max_transmission_unit.val

/-- The device is one a network can be made on. -/
def Serves (caps : device.DeviceCapabilities) (hardware : fictionet_net.address.HardwareAddress) : Prop :=
  -- RFC 791 section 3.2: every link carries 68 octets.
  68 ≤ ipMtuOf caps ∧
  -- IEEE 802.3: a station's own address is not of a group, and not zero.
  (∀ a, caps.medium = .Ethernet → hardware = .Ethernet a →
    (∃ first, a.val[0]? = some first ∧ first.val % 2 = 0) ∧ ∃ octet ∈ a.val, octet ≠ 0#u8) ∧
  -- RFC 894: on an Ethernet, IP datagrams go in Ethernet frames, so the station has an address.
  (caps.medium = .Ethernet → ∃ a, hardware = .Ethernet a)

/-- What `Builder::build` answers, and what it did with the heap: the first of the device, the limits and the
memory that is wrong gives the error. When a size is refused and there are too many sockets as well, either is told. No
other error is one of `build`'s. -/
def Answers {M : Type} {acquire : Bool} (caps : device.DeviceCapabilities) (b : Builder M acquire) (limits : NetLimits)
    (events : List Event) {T : Type} : core.result.Result T NetError → Prop :=
  let device := Serves caps b.hardware
  let taken := Taken limits
  let fits := Fits limits
  fun
  | .Ok _ => device ∧ taken ∧ fits ∧ RowsNumbered limits ∧ AllGranted events
  | .Err .Device => ¬ device ∧ events = []
  | .Err (.Layout .InvalidConfig) => device ∧ ¬ taken ∧ events = []
  | .Err (.Layout .Overflow) => device ∧ ¬ fits ∧ events = []
  | .Err .Allocation => device ∧ taken ∧ fits ∧ .refused ∈ events ∧ AllReturned events
  | .Err .ArenasRefused => device ∧ taken ∧ fits ∧ ¬ RowsNumbered limits ∧ AllGranted events
  | .Err _ => False

/-! ## The network made -/

/-- `start` is made on the user's settings, at the user's time, and on this memory. -/
structure OnSettings {p : PublicProfile} {M : Type} {acquire : Bool} (b : Builder M acquire) (limits : NetLimits)
    (link : p.link.Arenas) (ip : p.ip.Arenas) (memory : MemoryOf p) (device : p.D) (now : fictionet_core.Time)
    {state : p.State} (start : PublicNetStart p state) :
    Prop where
  now : start.now = now
  device : start.device = device
  address : start.address = etherOf b.hardware
  receiveLimit : start.receiveLimit = b.receive_limit
  /-- Each secret is the one given for its use. -/
  linkSources : start.linkSources = { nd := ⟨b.secrets.neighbor_times⟩, dad := ⟨b.secrets.duplicate_address_nonces⟩ }
  ports : start.ports = ⟨b.secrets.tcp_ports⟩
  ipv4Ids : start.ipv4Ids = ⟨b.secrets.ipv4_identifications⟩
  isnKey : start.tcpKey = b.secrets.tcp_sequence_numbers
  cookieKey : start.cookieKey = b.cookie_key.map (·.seed)
  /-- A new network has no address. -/
  udpHost : start.udpHost = ⟨0#u32, 0#u128, b.secrets.udp_ports⟩
  id : start.id = 0#u32
  linkArenas : start.linkArenas = link
  ipArenas : start.ipArenas = ip
  /-- The network sends no longer packet than asked for: with the device's own, this is the MTU `PublicNetStart`
  starts on. -/
  packetBytes : start.packetBytes = limits.packet_bytes
  tcpPlaces : start.tcpCfg.connections.val = (eachOf limits.tcp).length
  resets : start.tcpCfg.resets = limits.resets
  udpPlaces : start.udpCfg.sockets.val = (eachOf limits.udp).length
  tcpRows : start.tcpArenas = { rows := memory.tcp_rows, owed := memory.tcp_owed }
  tcpEntries : start.tcpEntries = memory.tcp_entries
  udpRows : start.udpArenas = { rows := memory.udp_rows, addresses := memory.udp_addresses }
  udpEntries : start.udpEntries = memory.udp_entries

/-- `n`, with the device its caller holds. -/
def stateOf {p : PublicProfile} (n : Network p) (dev : p.D) : p.State :=
  { ifaceState := n.iface.core, dev := dev, sockets := n.sockets }

/-- A run of `Builder::build` on `limits` from the state `h` of the heap, and `g` of the three heaps for later: it answers, with the
device as it was, as `Answers` says, and a network it gives stands on new memory, its link's, its IP's
and its sockets', which owns all that the heap gave, and is a start of the whole-stack statement on the settings asked for. The heaps for
later are in the network as they were given. -/
def Builds {M B G D : Type} {H : Type u} {acquire : Bool} (driver : device.Device D)
    {later : fictionet_net.iface.heap.Heap G B} (grows : Grows later) (log : H → List Event) (b : Builder M acquire)
    (limits : NetLimits) (caps : device.DeviceCapabilities) (h : H) (g : G × G × G) (dev : D) (now : fictionet_core.Time)
    (run : Result (Answer B G × H × D)) : Prop :=
  ∃ answer h' events, run = ok (answer, h', dev) ∧ log h' = log h ++ events ∧ Answers caps b limits events answer ∧
    ∀ net, answer = .Ok net →
      ∃ (link : HeapLink) (ip : HeapIp B G) (memory : HeapMemory B G), NewLinkMemory limits link ∧
        NewIpMemory later limits g.1 ip ∧
        NewMemory later limits g.2 memory ∧ Owns ((link, ip), memory) (blocks events) ∧
        ∃ start : PublicNetStart (heapOf acquire driver grows) (stateOf (p := heapOf acquire driver grows) net dev),
          OnSettings b limits link ip memory dev now start

/-- A run of `Builder::build_in` from the state `h` of a heap with `octets` to give, when `sized` is what
`Limits::try_memory_bytes` answers. The first of the device, the limits and the number of octets that is wrong gives
the error, and the heap is asked nothing. With none wrong it is a run that would do for `Builder::build`, and no
request was refused. -/
def BuildsIn {D : Type} {H : Type u} {acquire : Bool} (driver : device.Device D)
    (log : H → List Event) (b : Builder NetLimits acquire) (caps : device.DeviceCapabilities) (octets : Usize) (h : H)
    (dev : D) (now : fictionet_core.Time)
    (run : Result (Answer fictionet_block.region.Borrowed fictionet_net.iface.heap.NoHeap × H × D)) :
    core.result.Result Usize sockets.layout.LayoutError → Prop :=
  let device := Serves caps b.hardware
  let refused why := run = ok (.Err why, h, dev)
  fun sized => (¬ device → refused .Device) ∧ (device → match sized with
    | .Err why => refused (.Layout why)
    | .Ok needed =>
      if octets < needed then refused (.TooSmall needed)
      else Builds driver (noHeap_grows _) log b b.memory caps h ((), (), ()) dev now run ∧ ∀ h' dev', run ≠ ok (.Err .Allocation, h', dev'))

/-- The statement, for the makers `make`. -/
structure NewNetworkMeets (make : Makers.{u}) : Prop where
  settings : SettingsKept make
  /-- `Builder::build`, on any device that tells what it can do, on any heap that keeps its promise, with any to
  grow from that keeps its own, at any time. -/
  build : ∀ {A G D : Type} {H : Type u} {acquire : Bool} (driver : device.Device D)
    (heap : fictionet_net.iface.heap.Heap H A) (log : H → List Event), Keeps heap log →
    ∀ (later : fictionet_net.iface.heap.Heap G A) (grows : Grows later) (b : Builder (NetCapacity A) acquire) (h : H) (g : G × G × G)
      (dev : D) (caps : device.DeviceCapabilities),
      driver.capabilities dev = ok caps → ∀ (now : fictionet_core.Time),
        Builds driver grows log b (limitsOf b.memory) caps h g dev now (make.build driver heap later b h g dev now)
  /-- `Limits::try_memory_bytes`. -/
  sizes : ∀ limits, ∃ sized, make.tryMemoryBytes limits = ok sized ∧ Sizes limits sized
  /-- `Limits::memory_bytes` gives that number, and panics when there is none. -/
  size : ∀ limits octets, make.memoryBytes limits = ok octets ↔ make.tryMemoryBytes limits = ok (.Ok octets)
  /-- `Builder::build_in`, on any heap that has `octets` left. -/
  buildIn : ∀ {D : Type} {H : Type u} {acquire : Bool} (driver : device.Device D)
    (heap : fictionet_net.iface.heap.Heap H fictionet_block.region.Borrowed) (log : H → List Event) (left : H → Nat), Keeps heap log → Lends heap left →
    ∀ (b : Builder NetLimits acquire) (octets : Usize) (h : H) (dev : D) (caps : device.DeviceCapabilities),
      octets.val ≤ left h → driver.capabilities dev = ok caps → ∀ (now : fictionet_core.Time),
        ∃ sized, make.tryMemoryBytes b.memory = ok sized ∧
          BuildsIn driver log b caps octets h dev now (make.buildIn driver heap b octets h dev now) sized

/-- **A new network is as asked.** The calls that run. -/
def NewNetworkIsAsAsked : Prop := NewNetworkMeets native.{u}

end NetAccept
