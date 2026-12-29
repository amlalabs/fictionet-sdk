import NetProofs.Acceptance.HeapProfile
import NetProofs.Acceptance.LentMemory
import StackProofs.Top.Glue.PollNetTraceStart

/-! # A new network

`NewNetworkMeets` says, of the calls in `Makers`, for every device, setting, limit and time:

* each call on the settings changes its own setting and no other (`SettingsKept`);
* `Builder::build` always answers and leaves the device as it was. It gives a network exactly when
  the device, the limits and the heap allow it, and otherwise the error of the first
  of these that does not (`Answers`);
* **when the heap refuses a request, whichever it is, the answer is `Allocation`, and every block
  granted before has gone back**. For a device or limits that are refused, the heap is asked nothing;
* the network it gives stands on new memory (`NewLinkMemory` for its link, `NewMemory` for its sockets),
  which owns every block the heap gave, and is one the whole-stack statement starts from, made on the user's settings, secrets and sizes, at
  the time the caller gave (`OnSettings`). The time is any `now`;
* `Limits::try_memory_bytes` answers the octets the blocks of the network need together, no more and
  no less, or what is wrong with the limits (`Sizes`), and `Limits::memory_bytes` the same number;
* `Builder::build_in` refuses a device and limits as `Builder::build` does, then memory shorter than that number,
  with the number itself (`TooSmall`). With as many octets or more it does as `Builder::build` on any heap that has
  them (`Lends`), and **never answers `Allocation`: `memory_bytes` octets are enough**.

**It is a statement about the public calls, on any heap.** `native.build` and `native.buildIn` are the translated
`Builder::build_on`, all of `Builder::build` and `Builder::build_in` but the choice of the heap. No text of it is written by
hand, and the memory is no argument: it is what the call itself made. The heap is any that keeps the
promise of `Heap.lean`. What stands between that promise and the program's allocator is trusted, and
listed in `docs/proofs.md`.

The heap of `Builder::build_in` is any that has the octets of the program's memory to give. What the one it makes
does with them is trusted, as listed there.

What it names beside the calls:

* Of `net`, private: `iface::build::SetMemory`, the type of the memory. A new UDP row is written out.
* Of the stack and the layers: `arena_mtu`, for the longest IPv4 datagram the arenas take;
  the device's `capabilities`; TCP's `Conn.closed_with_flight`, `Run.EMPTY` and `NO_RESET`, UDP's
  `Queue.new`, `Meta.EMPTY`, a socket's fields and its addresses' `NONE`, the set's `TcpEntry.EMPTY` and
  `UdpEntry.EMPTY`, and the link's `NO_NEIGHBOUR`, `NO_NEIGHBOUR6`, `NOTHING_UP` and `Arenas.on`, for new memory;
  `usize::MAX` for a receive limit the user did not give.
* `PublicNetStart`, the start of the whole-stack statement. It names the constructors of the layers,
  the interface's `set_receive_limit`, and `TcpLayerTopStart.InstallsCookieKey`.

What it does not say: in which order the heap is asked, and that nothing is asked after a refusal.

**Not proved: that the blocks go back after `ArenasRefused`.** The clause says that all were granted,
and no call of the heap gives one back. The constructors of the layers own the memory by then, and
drop it when they refuse it. The translation has no drop, so Lean cannot see it. Tests do:
`crates/net/src/net/builder/tests.rs` for the link's and the sockets' blocks together, and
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

/-- Each call on the settings changes its own and no other. -/
structure SettingsKept (make : Makers.{u}) : Prop where
  /-- No sockets, the sizes `Limits` documents for each, and places for neighbours that follow the sockets. The scoreboard has a run for each two segments of 536
  octets (RFC 9293 3.7.1) that fit the send buffer, and one more. -/
  noSockets : make.noSockets = ok {
    tcp := { connections := 0#usize, receive_bytes := 65536#usize, send_bytes := 65536#usize, runs := 62#usize,
             early_runs := 256#usize, resets := 4#usize }
    udp := { sockets := 0#usize, entries := 16#usize, payload_bytes := 65536#usize }
    neighbors := .ForSockets }
  tcpSockets : ∀ limits count, make.tcpSockets limits count =
    ok { limits with tcp := { limits.tcp with connections := count } }
  tcpReceiveBytes : ∀ limits octets, make.tcpReceiveBytes limits octets =
    ok { limits with tcp := { limits.tcp with receive_bytes := octets } }
  /-- The scoreboard goes with the send buffer. -/
  tcpSendBytes : ∀ limits (octets : Usize), ∃ runs : Usize, runs.val = octets.val / 1072 + 1 ∧
    make.tcpSendBytes limits octets = ok { limits with tcp := { limits.tcp with send_bytes := octets, runs := runs } }
  tcpEarlyRuns : ∀ limits count, make.tcpEarlyRuns limits count =
    ok { limits with tcp := { limits.tcp with early_runs := count } }
  tcpResets : ∀ limits count, make.tcpResets limits count =
    ok { limits with tcp := { limits.tcp with resets := count } }
  udpSockets : ∀ limits count, make.udpSockets limits count =
    ok { limits with udp := { limits.udp with sockets := count } }
  udpDatagrams : ∀ limits count, make.udpDatagrams limits count =
    ok { limits with udp := { limits.udp with entries := count } }
  udpQueueBytes : ∀ limits octets, make.udpQueueBytes limits octets =
    ok { limits with udp := { limits.udp with payload_bytes := octets } }
  neighbors : ∀ limits count, make.neighbors limits count = ok { limits with neighbors := .Set count }
  /-- No SYN cookies, no limit on a frame, and the global allocator. -/
  builder : ∀ hardware secrets limits,
    make.builder hardware secrets limits = ok ⟨hardware, secrets, limits, none, core.num.Usize.MAX, .mk⟩
  synCookies : ∀ {A : Type} {acquire R MB} (b : Builder A acquire R MB) key,
    make.synCookies b key = ok { b with cookie_key := some ⟨key⟩ }
  receiveLimit : ∀ {A : Type} {acquire R MB} (b : Builder A acquire R MB) octets,
    make.receiveLimit b octets = ok { b with receive_limit := octets }
  allocator : ∀ {A B : Type} {acquire R MB} clone (b : Builder A acquire R MB) (allocator : B),
    make.allocator clone b allocator = ok ⟨b.hardware, b.secrets, b.limits, b.cookie_key, b.receive_limit, allocator⟩
  acquiring : ∀ {A : Type} {acquire R MB} (b : Builder A acquire R MB), make.acquiring b =
    ok ⟨b.hardware, b.secrets, b.limits, b.cookie_key, b.receive_limit, b.allocator⟩
  ipArenas : ∀ {A : Type} {acquire R MB} (R2 MB2 : Usize) (b : Builder A acquire R MB),
    make.ipArenas R2 MB2 b = ok ⟨b.hardware, b.secrets, b.limits, b.cookie_key, b.receive_limit, b.allocator⟩

/-! ## What is refused, and with what -/

/-- The Ethernet address asked for; none on bare IP. -/
def etherOf : fictionet_net.address.HardwareAddress → Option (Std.Array U8 6#usize)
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
def Serves (R MB : Usize) (caps : device.DeviceCapabilities) (hardware : fictionet_net.address.HardwareAddress) : Prop :=
  ∃ mtu most, UsesMtu R MB caps mtu ∧ arena_mtu R MB = ok most ∧
    -- RFC 791 section 3.2: every link carries 68 octets.
    68 ≤ mtu ∧
    -- RFC 1122 section 3.3.2: a host reassembles 576 octets at least, and what its link carries.
    max mtu 576 ≤ most.val ∧
    -- RFC 8200 section 5: on a link IPv6 runs on, 1500 octets. The IPv6 header is 20 octets longer.
    (1280 ≤ mtu → 1500 ≤ most.val + 20) ∧
    -- IEEE 802.3: a station's own address is not of a group, and not zero.
    (∀ a, caps.medium = .Ethernet → hardware = .Ethernet a →
      (∃ first, a.val[0]? = some first ∧ first.val % 2 = 0) ∧ ∃ octet ∈ a.val, octet ≠ 0#u8) ∧
    -- RFC 894: on an Ethernet, IP datagrams go in Ethernet frames, so the station has an address.
    (caps.medium = .Ethernet → ∃ a, hardware = .Ethernet a)

/-- What `Builder::build` answers, and what it did with the heap: the first of the device, the limits and the
memory that is wrong gives the error. No other error is one of `build`'s. -/
def Answers {A : Type} {acquire : Bool} {R MB : Usize} (caps : device.DeviceCapabilities) (b : Builder A acquire R MB)
    (events : List Event) {T : Type} : core.result.Result T NetError → Prop :=
  let device := Serves R MB caps b.hardware
  let taken := Taken b.limits
  let fits := Fits b.limits
  fun
  | .Ok _ => device ∧ taken ∧ fits ∧ RowsNumbered (sizesOf b.limits) ∧ AllGranted events
  | .Err .Device => ¬ device ∧ events = []
  | .Err (.Layout .InvalidConfig) => device ∧ ¬ taken ∧ events = []
  | .Err (.Layout .Overflow) => device ∧ taken ∧ ¬ fits ∧ events = []
  | .Err .Allocation => device ∧ taken ∧ fits ∧ .refused ∈ events ∧ AllReturned events
  | .Err .ArenasRefused => device ∧ taken ∧ fits ∧ ¬ RowsNumbered (sizesOf b.limits) ∧ AllGranted events
  | .Err _ => False

/-! ## The network made -/

/-- `start` is made on the user's settings, at the user's time, and on this memory. -/
structure OnSettings {p : PublicProfile} {A : Type} {acquire : Bool} {R MB : Usize} (b : Builder A acquire R MB)
    (link : p.link.Arenas) (memory : MemoryOf p) (device : p.D) (now : time.Instant) {state : p.State} (start : PublicNetStart p state) :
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
  /-- A new network has no address, and no room for a datagram before it has one. -/
  udpHost : start.udpHost = ⟨0#u32, 0#u128, 0#usize, 0#usize, b.secrets.udp_ports⟩
  id : start.id = 0#u32
  linkArenas : start.linkArenas = link
  tcpSizes : start.tcpCfg = b.limits.tcp
  udpSizes : start.udpCfg = b.limits.udp
  tcpRows : start.tcpArenas = { rows := memory.tcp_rows, owed := memory.tcp_owed }
  tcpEntries : start.tcpEntries = memory.tcp_entries
  udpRows : start.udpArenas = { rows := memory.udp_rows, addresses := memory.udp_addresses }
  udpEntries : start.udpEntries = memory.udp_entries
  /-- What a status answers for the capacity of a buffer is its size. -/
  capacities : start.caps = ⟨b.limits.tcp.receive_bytes, b.limits.tcp.send_bytes, b.limits.udp.entries,
    b.limits.udp.payload_bytes⟩

/-- `n`, with the device its caller holds. -/
def stateOf {p : PublicProfile} (n : Network p) (dev : p.D) : p.State :=
  { ifaceState := n.iface.core, dev := dev, sockets := n.sockets }

/-- A run of `Builder::build` from the state `h` of the heap, and `g` of the heap for later: it answers, with the
device as it was, as `Answers` says, and a network it gives stands on new memory, its link's and its sockets', which
owns all that the heap gave, and is a start of the whole-stack statement on the settings asked for. The heap for later
is in the network as it was given. -/
def Builds {A B G D : Type} {H : Type u} {acquire : Bool} {R MB : Usize} (driver : device.Device D)
    {later : fictionet_net.iface.heap.Heap G B} (grows : Grows later) (log : H → List Event) (b : Builder A acquire R MB)
    (caps : device.DeviceCapabilities) (h : H) (g : G) (dev : D) (now : time.Instant)
    (run : Result (Answer B G R MB × H × D)) : Prop :=
  ∃ answer h' events, run = ok (answer, h', dev) ∧ log h' = log h ++ events ∧ Answers caps b events answer ∧
    ∀ net, answer = .Ok net →
      ∃ (link : HeapLink) (memory : HeapMemory B G), NewLinkMemory b.limits link ∧
        NewMemory (sizesOf b.limits) g memory ∧ Owns (link, memory) (blocks events) ∧
        ∃ start : PublicNetStart (heapOf acquire R MB driver grows) (stateOf (p := heapOf acquire R MB driver grows) net dev),
          OnSettings b link memory dev now start

/-- A run of `Builder::build_in` from the state `h` of a heap with `octets` to give, when `sized` is what
`Limits::try_memory_bytes` answers. The first of the device, the limits and the number of octets that is wrong gives
the error, and the heap is asked nothing. With none wrong it is a run that would do for `Builder::build`, and no
request was refused. -/
def BuildsIn {A D : Type} {H : Type u} {acquire : Bool} {R MB : Usize} (driver : device.Device D)
    (log : H → List Event) (b : Builder A acquire R MB) (caps : device.DeviceCapabilities) (octets : Usize) (h : H)
    (dev : D) (now : time.Instant)
    (run : Result (Answer fictionet_block.region.Borrowed fictionet_net.iface.heap.NoHeap R MB × H × D)) :
    core.result.Result Usize sockets.layout.LayoutError → Prop :=
  let device := Serves R MB caps b.hardware
  let refused why := run = ok (.Err why, h, dev)
  fun sized => (¬ device → refused .Device) ∧ (device → match sized with
    | .Err why => refused (.Layout why)
    | .Ok needed =>
      if octets < needed then refused (.TooSmall needed)
      else Builds driver (noHeap_grows _) log b caps h () dev now run ∧ ∀ h' dev', run ≠ ok (.Err .Allocation, h', dev'))

/-- The statement, for the makers `make`. -/
structure NewNetworkMeets (make : Makers.{u}) : Prop where
  settings : SettingsKept make
  /-- `Builder::build`, on any device that tells what it can do, on any heap that keeps its promise, with any to
  grow from that keeps its own, at any time. -/
  build : ∀ {A G D : Type} {H : Type u} {acquire : Bool} (R MB : Usize) (driver : device.Device D)
    (heap : fictionet_net.iface.heap.Heap H A) (log : H → List Event), Keeps heap log →
    ∀ (later : fictionet_net.iface.heap.Heap G A) (grows : Grows later) (b : Builder A acquire R MB) (h : H) (g : G)
      (dev : D) (caps : device.DeviceCapabilities),
      driver.capabilities dev = ok caps → ∀ (now : time.Instant),
        Builds driver grows log b caps h g dev now (make.build driver heap later b h g dev now)
  /-- `Limits::try_memory_bytes`. -/
  sizes : ∀ limits, ∃ sized, make.tryMemoryBytes limits = ok sized ∧ Sizes limits sized
  /-- `Limits::memory_bytes` gives that number, and panics when there is none. -/
  size : ∀ limits octets, make.memoryBytes limits = ok octets ↔ make.tryMemoryBytes limits = ok (.Ok octets)
  /-- `Builder::build_in`, on any heap that has `octets` left. -/
  buildIn : ∀ {A D : Type} {H : Type u} {acquire : Bool} (R MB : Usize) (driver : device.Device D)
    (heap : fictionet_net.iface.heap.Heap H fictionet_block.region.Borrowed) (log : H → List Event) (left : H → Nat), Keeps heap log → Lends heap left →
    ∀ (b : Builder A acquire R MB) (octets : Usize) (h : H) (dev : D) (caps : device.DeviceCapabilities),
      octets.val ≤ left h → driver.capabilities dev = ok caps → ∀ (now : time.Instant),
        ∃ sized, make.tryMemoryBytes b.limits = ok sized ∧
          BuildsIn driver log b caps octets h dev now (make.buildIn driver heap b octets h dev now) sized

/-- **A new network is as asked.** The calls that run. -/
def NewNetworkIsAsAsked : Prop := NewNetworkMeets native.{u}

end NetAccept
