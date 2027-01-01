import IpLayer.Top.AddressesTaken
import IpLayer.Top.Given.Split
import NetProofs.Acceptance.Reached
import NetProofs.Acceptance.RoutesPut
import NetProofs.Lemmas.Calls.GivenList
import NetProofs.Lemmas.Calls.ShownList

/-! # The polls, the lists and the settings of a network

`NetworkCallsMeet` says of each call that polls the network, asks when the next poll is due, or sets
or reads the interface: it is the call of the stack its documentation names, on this network, with the
program's arguments; the program gets the stack's answer; and nothing else of the network changes.
A clause written as an equation says too that the call returns whenever the stack's does. Two clauses on the
lists say that the read returns, four say only what a refusal means, and one which time is refused. What the stack's calls do on the
wire is `ProgramMeetsRfc`.

`set_routes` is two calls of the stack, the second for a list that is taken: the routes count at once, and what waits to be
sent stays (`RoutesPut.lean`). `set_ip_addrs` and `learn_neighbor` are two calls of the stack each too, and for them `AddressesMeetTheirUse` and
`NeighbourMeetsItsUse` say what the program sees after the call:

* the program reads the list it gave. From the call on it can bind to and send from each IPv4 address of it, and
  each IPv6 one on a link with no address test. On a link with the test it can do neither from a new IPv6 address,
  and on no link from an address left out;
* a send to the neighbour finds its link address, with no ARP request. Nothing waits for a link address any more, and
  with a datagram queued or a segment that waited `poll_at` says now, or 0 for a time below 0.

The program gives a list of addresses or routes; the stack gets that whole list, in order, each route
the same in the stack's type. The stack holds four addresses of a family and eight routes. A list it has no place
for is refused (`ListFits`), and a refused call changes nothing, as the documentation of the three calls that refuse says.

Named from the proofs beside the calls: `PublicProfile` and `NetOf` (a network on any memory and
device), and `givenRoute`, `shownRoute` (the same route
in the types of `net` and the stack, field by field).

An IPv6 address needs a record of the link to reach IP. The link's queue for them holds sixteen, and one more is lost:
a defect, "IP is not told of an address with 16 records waiting" in `rfc/link/DEVIATIONS.md`. `set_ip_addrs` empties
the queue, so a program of `Net` never fills it on a link with no test; one that calls the interface alone can, and
`Tells` leaves that out.

Left out: that a network is what the builder makes. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll NetCalls

set_option autoImplicit false

namespace NetAccept

abbrev Refusable (α E : Type) := core.result.Result α E
abbrev Instant := fictionet_core.Time
abbrev Cidr := addresses.Cidr
abbrev Route := fictionet_net.iface.types.Route
abbrev Hardware := fictionet_net.address.HardwareAddress
/-- The refusals of a setting. Each but that of the routes is one value: the call that gives it says why. -/
abbrev AddressRefused := fictionet_net.iface.AddressRefused
abbrev RoutesRefused := fictionet_net.iface.types.RoutesRefused
abbrev HardwareAddrRefused := fictionet_net.iface.HardwareAddrRefused
abbrev ReassemblyTimeoutRefused := fictionet_net.iface.ReassemblyTimeoutRefused
abbrev GroupRefused := fictionet_net.error.GroupRefused
/-- A group is named by any value that turns into an address. -/
abbrev NamesGroup (A : Type) := core.convert.Into A addresses.Address

/-- The calls. -/
structure NetworkCalls where
  poll : ∀ p : PublicProfile, NetOf p → Instant → p.D → Result (iface.PollResult × NetOf p × p.D)
  pollIngressSingle : ∀ p : PublicProfile, NetOf p → Instant → p.D →
    Result (iface.PollIngressSingleResult × NetOf p × p.D)
  pollEgress : ∀ p : PublicProfile, NetOf p → Instant → p.D → Result (iface.PollResult × NetOf p × p.D)
  pollAt : ∀ p : PublicProfile, NetOf p → Instant → Result (Option Instant)
  pollDelay : ∀ p : PublicProfile, NetOf p → Instant → Result (Option core.time.Duration)
  setIpAddrs : ∀ p : PublicProfile, NetOf p → Slice Cidr → Result (Refusable Unit AddressRefused × NetOf p)
  setRoutes : ∀ p : PublicProfile, NetOf p → Slice Route → Result (Refusable Unit RoutesRefused × NetOf p)
  setHardwareAddr : ∀ p : PublicProfile, NetOf p → Hardware → Result (Refusable Unit HardwareAddrRefused × NetOf p)
  setAnyIp : ∀ p : PublicProfile, NetOf p → Bool → Result (NetOf p)
  setReceiveLimit : ∀ p : PublicProfile, NetOf p → Usize → Result (NetOf p)
  setReassemblyTimeout : ∀ p : PublicProfile, NetOf p → core.time.Duration →
    Result (Refusable Unit ReassemblyTimeoutRefused × NetOf p)
  learnNeighbor : ∀ p : PublicProfile, NetOf p → fictionet_net.core.net.ip_addr.Ipv4Addr →
    fictionet_net.address.EthernetAddress → Result (NetOf p)
  joinGroup : ∀ (p : PublicProfile) {A : Type}, NamesGroup A → NetOf p → A → Result (Refusable Unit GroupRefused × NetOf p)
  leaveGroup : ∀ (p : PublicProfile) {A : Type}, NamesGroup A → NetOf p → A → Result (Refusable Unit GroupRefused × NetOf p)
  hasGroup : ∀ (p : PublicProfile) {A : Type}, NamesGroup A → NetOf p → A → Result Bool
  ipAddrs : ∀ p : PublicProfile, NetOf p → Result (Slice Cidr)
  routes : ∀ p : PublicProfile, NetOf p → Result (Slice Route)
  hardwareAddr : ∀ p : PublicProfile, NetOf p → Result Hardware
  anyIp : ∀ p : PublicProfile, NetOf p → Result Bool
  receiveLimit : ∀ p : PublicProfile, NetOf p → Result Usize
  reassemblyTimeout : ∀ p : PublicProfile, NetOf p → Result core.time.Duration
  udpMaxSizes : ∀ p : PublicProfile, NetOf p → addresses.Address → addresses.Address → U8 → Result (Usize × Usize)
  sourceAddress : ∀ p : PublicProfile, NetOf p → addresses.Address → Result (Option addresses.Address)

/-- The ones that run. The list of routes is read as a slice, as a program reads it. -/
def nativeNetwork : NetworkCalls where
  poll p := fictionet_net.net.Net.poll p.tcp p.udp p.link.mem p.ip.mem p.driver
  pollIngressSingle p := fictionet_net.net.Net.poll_ingress_single p.tcp p.udp p.link.mem p.ip.mem p.driver
  pollEgress p := fictionet_net.net.Net.poll_egress p.tcp p.udp p.link.mem p.ip.mem p.driver
  pollAt p := fictionet_net.net.Net.poll_at p.tcp p.udp p.link.mem p.ip.mem
  pollDelay p := fictionet_net.net.Net.poll_delay p.tcp p.udp p.link.mem p.ip.mem
  setIpAddrs p := fictionet_net.net.Net.set_ip_addrs p.tcp p.udp p.link.mem p.ip.mem
  setRoutes p := fictionet_net.net.Net.set_routes p.tcp p.udp p.link.mem p.ip.mem
  setHardwareAddr p := fictionet_net.net.Net.set_hardware_addr p.tcp p.udp p.link.mem p.ip.mem
  setAnyIp p := fictionet_net.net.Net.set_any_ip p.tcp p.udp p.link.mem p.ip.mem
  setReceiveLimit p := fictionet_net.net.Net.set_receive_limit p.tcp p.udp p.link.mem p.ip.mem
  setReassemblyTimeout p := fictionet_net.net.Net.set_reassembly_timeout p.tcp p.udp p.link.mem p.ip.mem
  learnNeighbor p := fictionet_net.net.Net.learn_neighbor p.tcp p.udp p.link.mem p.ip.mem
  joinGroup p _ names := fictionet_net.net.Net.join_multicast_group p.tcp p.udp p.link.mem p.ip.mem names
  leaveGroup p _ names := fictionet_net.net.Net.leave_multicast_group p.tcp p.udp p.link.mem p.ip.mem names
  hasGroup p _ names := fictionet_net.net.Net.has_multicast_group p.tcp p.udp p.link.mem p.ip.mem names
  ipAddrs p := fictionet_net.net.Net.ip_addrs p.tcp p.udp p.link.mem p.ip.mem
  routes p n := do
    let list ← fictionet_net.net.Net.routes p.tcp p.udp p.link.mem p.ip.mem n
    fictionet_net.iface.types.RouteList.Insts.CoreOpsDerefDerefSliceRoute.deref list
  hardwareAddr p := fictionet_net.net.Net.hardware_addr p.tcp p.udp p.link.mem p.ip.mem
  anyIp p := fictionet_net.net.Net.any_ip p.tcp p.udp p.link.mem p.ip.mem
  receiveLimit p := fictionet_net.net.Net.receive_limit p.tcp p.udp p.link.mem p.ip.mem
  reassemblyTimeout p := fictionet_net.net.Net.reassembly_timeout p.tcp p.udp p.link.mem p.ip.mem
  udpMaxSizes p := fictionet_net.net.Net.udp_max_sizes p.tcp p.udp p.link.mem p.ip.mem
  sourceAddress p := fictionet_net.net.Net.source_address p.tcp p.udp p.link.mem p.ip.mem

/-! ## What they must do -/

section

variable {p : PublicProfile}

/-- `n` with another interface of the stack, and with another stack below it. -/
def withInterface (n : NetOf p) (core : p.Iface) : NetOf p := { n with iface := { core } }

end

/-- The sockets, as the layer above IP that the stack tells. -/
abbrev ofSockets (p : PublicProfile) := sockets.SocketSet.Insts.Fictionet_stackUpper p.tcp p.udp

/-- The answer of a call that may refuse. The stack tells whether it took what it was given. -/
def accepted (taken : Bool) : Refusable Unit Unit := if taken then .Ok () else .Err ()

/-- The answer of `set_routes` to a list of `count` routes. More than eight are too many, whatever they are. -/
def routesAccepted (count : Nat) (taken : Bool) : Refusable Unit RoutesRefused :=
  if taken then .Ok () else .Err (if 8 < count then .TooMany else .Router)

/-- An address as one number, its first octet the highest (RFC 791 appendix B, RFC 4291 2.2). -/
def number4 (octets : Std.Array U8 4#usize) : U32 := core.num.U32.from_be_bytes octets
def number6 (octets : Std.Array U8 16#usize) : U128 := core.num.U128.from_be_bytes octets

/-- The hardware address of a link: an Ethernet one, or none on a medium of bare IP packets. -/
def hardware : Option (Std.Array U8 6#usize) → Hardware
  | some address => .Ethernet address
  | none => .Ip

/-- A poll is the stack's, at the program's time, on its device and its sockets. -/
structure PollsMeet (calls : NetworkCalls) : Prop where
  poll : ∀ (p : PublicProfile) (n : NetOf p) (now : Instant) (dev : p.D), calls.poll p n now dev = do
    let (answer, core, dev, sockets) ← iface.InterfaceOf.poll p.link.mem p.ip.mem p.driver p.tcp p.udp n.iface.core now dev n.sockets
    ok (answer, { iface := { core }, sockets }, dev)
  pollIngressSingle : ∀ (p : PublicProfile) (n : NetOf p) (now : Instant) (dev : p.D),
    calls.pollIngressSingle p n now dev = do
      let (answer, core, dev, sockets) ←
        iface.ingress.InterfaceOf.poll_ingress_single p.link.mem p.ip.mem p.driver p.tcp p.udp n.iface.core now dev n.sockets
      ok (answer, { iface := { core }, sockets }, dev)
  pollEgress : ∀ (p : PublicProfile) (n : NetOf p) (now : Instant) (dev : p.D), calls.pollEgress p n now dev = do
    let (answer, core, dev, sockets) ←
      iface.egress.InterfaceOf.poll_egress p.link.mem p.ip.mem p.driver p.tcp p.udp n.iface.core now dev n.sockets
    ok (answer, { iface := { core }, sockets }, dev)
  pollAt : ∀ (p : PublicProfile) (n : NetOf p) (now : Instant), calls.pollAt p n now =
    iface.InterfaceOf.poll_at p.link.mem p.ip.mem p.tcp p.udp n.iface.core now n.sockets
  pollDelay : ∀ (p : PublicProfile) (n : NetOf p) (now : Instant), calls.pollDelay p n now =
    iface.InterfaceOf.poll_delay p.link.mem p.ip.mem p.tcp p.udp n.iface.core now n.sockets

/-- The calls of `Net` lead a program to this state. `set_routes` is the only one that gives the stack routes; every other makes calls
of the stack that give it none. -/
inductive MadeByNet (calls : NetworkCalls) {p : PublicProfile} : p.State → Prop
  | start {state : p.State} (first : PublicNetStart p state) : MadeByNet calls state
  | setRoutes {n next : NetOf p} {dev : p.D} {routes : Slice Route} {answer : Refusable Unit RoutesRefused}
      (before : MadeByNet calls (stateOf n dev)) (ran : calls.setRoutes p n routes = ok (answer, next)) :
      MadeByNet calls (stateOf next dev)
  | other {state next : p.State} (before : MadeByNet calls state) (call : PublicCall p state next)
      (noRoutes : ∀ list, StackAccept.shownBy call ≠ .routes list true) : MadeByNet calls next

/-- The two lists. `list` is the program's list of routes in the stack's type; there is one for each list. -/
structure ListsMeet (calls : NetworkCalls) : Prop where
  setIpAddrs : ∀ (p : PublicProfile) (n : NetOf p) (cidrs : Slice Cidr), calls.setIpAddrs p n cidrs = do
      let (taken, core, sockets) ← iface.InterfaceOf.set_ip_addrs p.link.mem p.ip.mem p.tcp p.udp n.iface.core cidrs n.sockets
      ok (accepted taken, { iface := { core }, sockets })
  tooManyAddrs : ∀ (p : PublicProfile) (n : NetOf p) (cidrs : Slice Cidr), 8 < cidrs.length →
    calls.setIpAddrs p n cidrs = ok (.Err (), n)
  /-- "with the addresses as they were" -/
  refusedAddrs : ∀ (p : PublicProfile) (n next : NetOf p) (cidrs : Slice Cidr),
    calls.setIpAddrs p n cidrs = ok (.Err (), next) → next = n
  setRoutes : ∀ (p : PublicProfile) (n : NetOf p) (routes : Slice Route) (list : Slice fictionet_layer_ip.given.GivenRoute),
    routes.length ≤ 8 → list.val = routes.val.map givenRoute → calls.setRoutes p n routes = do
      let (taken, core) ← iface.InterfaceOf.set_routes p.link.mem p.ip.mem n.iface.core list
      let next ← if taken then routed (withInterface n core) else ok (withInterface n core)
      ok (routesAccepted routes.length taken, next)
  /-- "The routes count at once, also for what already waits to be sent: it stays". -/
  routesPut : ∀ {p : PublicProfile} {n next : NetOf p} {routes : Slice Route}, Reached n →
    calls.setRoutes p n routes = ok (.Ok (), next) →
      (∃ list core, list.val = routes.val.map givenRoute ∧ iface.InterfaceOf.set_routes p.link.mem p.ip.mem n.iface.core list = ok (true, core) ∧
        RoutesPut (withInterface n core) next) ∧ routed next = ok next
  /-- So on a network that `Net` made no routes ever wait to be put in force. -/
  noneWait : ∀ {p : PublicProfile} {n : NetOf p} {dev : p.D}, MadeByNet calls (stateOf n dev) → routed n = ok n
  /-- It returns, on memory whose own `UdpMemory::set_addresses` does. -/
  routesReturn : ∀ {p : PublicProfile} {n : NetOf p} {routes : Slice Route}, AddressesSet p → Reached n →
    ∃ answer, calls.setRoutes p n routes = ok answer
  /-- "with the routes as they were" -/
  tooManyRoutes : ∀ (p : PublicProfile) (n : NetOf p) (routes : Slice Route), 8 < routes.length →
    calls.setRoutes p n routes = ok (.Err .TooMany, n)
  /-- Eight routes fit, "for more than IFACE_MAX_ROUTE_COUNT" it refuses. A list with a route by an address
  that no router has may be refused too: the two reasons that the whole-stack statement has (`SettingsAsked.noRoutes`).
  The answer says which of the two it was. -/
  routesFit : ∀ (p : PublicProfile) (n next : NetOf p) (routes : Slice Route) (why : RoutesRefused),
    calls.setRoutes p n routes = ok (.Err why, next) → match why with
      | .TooMany => 8 < routes.length
      | .Router => ∃ route ∈ routes.val, StackAccept.NotForRouters route.via_router
  /-- Both reads return on any network, and the program is shown the stack's list. -/
  ipAddrs : ∀ (p : PublicProfile) (n : NetOf p), ∃ held, iface.InterfaceOf.ip_addrs p.link.mem p.ip.mem n.iface.core = ok held ∧
    calls.ipAddrs p n = ok held
  routes : ∀ (p : PublicProfile) (n : NetOf p), ∃ held shown, iface.InterfaceOf.routes p.link.mem p.ip.mem n.iface.core = ok held ∧
    calls.routes p n = ok shown ∧ shown.val = held.val.map shownRoute

/-! ### What the program sees after `set_ip_addrs` -/

section

variable {p : PublicProfile}

/-- A UDP bind to `address` and `port`, a number or any. -/
def bindTo (n : NetOf p) (address : addresses.Address) (port : fictionet_net.socket.LocalPort) (buffers : UdpBuffers)
    (options : UdpOptions) :
    Result (Refusable fictionet_net.net.handles.UdpSocket fictionet_net.error.BindError × NetOf p) :=
  fictionet_net.net.Net.bind_udp p.tcp p.udp p.link.mem p.ip.mem ⟨ok⟩ n { address := some address, port } buffers options

/-- The program can use `address` as its own: a send that names it as the source has a source the host holds, and no
bind to it is refused as one to another's address. -/
structure Usable (n : NetOf p) (address : addresses.Address) : Prop where
  sends : Stack.holds_source p.link.mem p.ip.mem n.iface.core.stack address = ok true
  binds : ∀ port buffers options left, MadeByNew options.ip_options →
    bindTo n address port buffers options ≠ ok (.Err .NotLocal, left)

/-- It cannot: a send that names it is refused, and no bind to it is taken. -/
structure Unusable (n : NetOf p) (address : addresses.Address) : Prop where
  sends : Stack.holds_source p.link.mem p.ip.mem n.iface.core.stack address = ok false
  binds : ∀ port buffers options left socket, MadeByNew options.ip_options →
    bindTo n address port buffers options ≠ ok (.Ok socket, left)

/-- The link tests an IPv6 address before the host uses it (RFC 4862 5.4): Ethernet, with one probe or more. -/
def Tests (n : NetOf p) : Prop :=
  n.iface.core.stack.link.medium = .Ethernet ∧ 0 < n.iface.core.stack.link.nd.dad_transmits.val

/-- The link's queue to IP has room for a record of each of the four IPv6 addresses a list may have. -/
def Tells (n : NetOf p) : Prop :=
  n.iface.core.stack.link.owed_up_len.val + 4 ≤ n.iface.core.stack.link.upward_notices.val

def IsIpv4 : addresses.Address → Prop
  | .V4 _ => True
  | .V6 _ => False

/-- The lists the stack takes, if a host may hold each address: four of a family at most, and IPv6 addresses only on a
link whose IP MTU is 1280 or more (RFC 8200 5). It is the condition the stack's own text of `set_ip_addrs` calls
`ListFits`, here for the program's list. -/
def ListFits (n : NetOf p) (cidrs : Slice Cidr) : Prop :=
  open Classical in
  cidrs.length ≤ 8 ∧ (cidrs.val.filter fun c => IsIpv4 c.address).length ≤ 4 ∧
    (cidrs.val.filter fun c => ¬ IsIpv4 c.address).length ≤ 4 ∧
    ((∃ c ∈ cidrs.val, ¬ IsIpv4 c.address) → 1280 ≤ n.iface.core.stack.link.device_mtu.val)

/-- A host may have the addresses of the list: the rules of `rfc/ip` for an address of an interface, over the list as
the stack holds it (`IpLayerHost.AddressesTaken`, which names the one limit that is the stack's own). -/
def HostMayHold (cidrs : Slice Cidr) : Prop :=
  ∀ (config : fictionet_layer_ip.Config) (groups4 : List U32) (groups6 : List U128),
    IpLayerHost.AddressesTaken
      (RfcFormIpReading.ipHostOf config.gateway4 config.gateway6 config.hop_limit config.mtu config.reassembly_timeout_ms
        config.loopback ((IpGiven.fours cidrs.val).map fun e => (e.address, e.«prefix»))
        ((IpGiven.sixes cidrs.val).map fun e => (e.address, e.«prefix»)) groups4 groups6)
      (IpGiven.fours cidrs.val) (IpGiven.sixes cidrs.val)

end

/-- "Replaces the addresses with `cidrs`": `next` is the network after the call was taken.

What `held`, `leftOut` and `tested` leave out: a network that a program has after 2^61 or more polls and calls that set
the addresses or `any_ip`. The stack stamps its addresses with a counter of 63 bits, and the sockets copy the addresses
when their stamp is another. When the counter has gone all the way round since they last did, they keep the old
addresses, and a bind is asked of those. Nothing is said here of such a network; every one before it is meant. -/
structure AddressesMeetTheirUse (calls : NetworkCalls) : Prop where
  /-- "`Address`, with the addresses as they were, for more than half of `IFACE_MAX_ADDR_COUNT` in one family ... or any
  IPv6 address on a link whose IP MTU is under 1280". -/
  fits : ∀ (p : PublicProfile) (n : NetOf p) (cidrs : Slice Cidr), Reached n → ¬ ListFits n cidrs →
    calls.setIpAddrs p n cidrs = ok (.Err (), n)
  /-- A list that fits, of addresses a host may have, is taken, on memory whose own `UdpMemory::set_addresses` returns. -/
  taken : ∀ (p : PublicProfile) (n : NetOf p) (cidrs : Slice Cidr), AddressesSet p → Reached n → ListFits n cidrs →
    HostMayHold cidrs → ∃ next, calls.setIpAddrs p n cidrs = ok (.Ok (), next)
  /-- The program reads the list it gave, in its order. -/
  shown : ∀ (p : PublicProfile) (n next : NetOf p) (cidrs : Slice Cidr), calls.setIpAddrs p n cidrs = ok (.Ok (), next) →
    ∃ shown, calls.ipAddrs p next = ok shown ∧ shown.val = cidrs.val
  /-- "An IPv4 address is the host's from this call. An IPv6 address is the host's from this call on a link with no
  address test." -/
  held : ∀ (p : PublicProfile) (n next : NetOf p) (cidrs : Slice Cidr), ReachedInStamps n (2 ^ 61) →
    calls.setIpAddrs p n cidrs = ok (.Ok (), next) → ∀ cidr ∈ cidrs.val,
      IsIpv4 cidr.address ∨ (¬ Tests n ∧ Tells n) → Usable next cidr.address
  /-- An address the list leaves out is the host's no more. With `any_ip` on, others may be used too. -/
  leftOut : ∀ (p : PublicProfile) (n next : NetOf p) (cidrs : Slice Cidr), ReachedInStamps n (2 ^ 61) →
    calls.setIpAddrs p n cidrs = ok (.Ok (), next) → calls.anyIp p n = ok false → ∀ address,
      ¬ Unspecified address → (∀ cidr ∈ cidrs.val, cidr.address ≠ address) → Unusable next address
  /-- "And from the poll at which its Duplicate Address Detection passes on Ethernet. Until then a send naming it as
  the source is refused and a bind to it is refused": an address that was not in the list before the call. -/
  tested : ∀ (p : PublicProfile) (n next : NetOf p) (cidrs before : Slice Cidr), ReachedInStamps n (2 ^ 61) →
    calls.setIpAddrs p n cidrs = ok (.Ok (), next) → calls.anyIp p n = ok false → Tests n → calls.ipAddrs p n = ok before →
      ∀ cidr ∈ cidrs.val, ¬ IsIpv4 cidr.address → (∀ old ∈ before.val, old.address ≠ cidr.address) →
        Unusable next cidr.address
  /-- No record waits for IP after the call. -/
  told : ∀ (p : PublicProfile) (n next : NetOf p) (cidrs : Slice Cidr), Reached n →
    calls.setIpAddrs p n cidrs = ok (.Ok (), next) → next.iface.core.stack.link.owed_up_len = 0#usize

/-! ### What the program sees after `learn_neighbor` -/

section

variable {p : PublicProfile}

/-- The link address a send to `address` goes to now, `none` when the link must ask for it. -/
def linkOf (n : NetOf p) (address : U32) : Result (Option (Std.Array U8 6#usize)) :=
  fictionet_layer_link.Link.lookup p.link.mem n.iface.core.stack.link address n.iface.core.stack.last_now

/-- One station may have `address`: it is no multicast address, not the limited broadcast, and no directed broadcast of
the interface. -/
def OfStation (n : NetOf p) (address : U32) : Prop :=
  let link := n.iface.core.stack.link
  address.val / 2 ^ 28 ≠ 14 ∧ address.val ≠ 2 ^ 32 - 1 ∧ address ∉ link.ipv4_broadcasts.val.take link.broadcasts_len.val

/-- The neighbour table has a place for `address`: the one it has, or one never used. Which pair goes when it has none
is the link's rule ("Bounded ARP table" in `rfc/link/DEVIATIONS.md`). -/
def HasPlace (n : NetOf p) (address : U32) : Prop :=
  ∃ row ∈ n.iface.core.stack.link.neighbours.val,
    (row.kept ≠ .Empty ∧ row.address = address) ∨ (row.kept = .Empty ∧ row.until.val = 0)

/-- No message of IP, no segment and no datagram waits for a link address: the next poll asks for each again. -/
structure NothingWaits (n : NetOf p) : Prop where
  ip : n.iface.core.stack.ip.deferred_at = core.num.U64.MAX
  tcp : n.sockets.tcp.host.deferred_mask = 0#u8
  udp : n.sockets.udp.udp.deferred_at = core.num.U64.MAX

end

/-- "Learns that the neighbor `address` is at `link`": `next` is the network after the call. -/
structure NeighbourMeetsItsUse (calls : NetworkCalls) : Prop where
  /-- A neighbour whose link address was not known: a send to it now goes to `link`. -/
  known : ∀ (p : PublicProfile) (n next : NetOf p) (address : fictionet_net.core.net.ip_addr.Ipv4Addr)
    (link : fictionet_net.address.EthernetAddress), Reached n → calls.learnNeighbor p n address link = ok next →
      n.iface.core.stack.link.medium = .Ethernet → OfStation n (number4 address.octets) → HasPlace n (number4 address.octets) →
      linkOf n (number4 address.octets) = ok none → linkOf next (number4 address.octets) = ok (some link)
  /-- What waited may go, whatever the link did with the pair. -/
  waits : ∀ (p : PublicProfile) (n next : NetOf p) (address : fictionet_net.core.net.ip_addr.Ipv4Addr)
    (link : fictionet_net.address.EthernetAddress), calls.learnNeighbor p n address link = ok next → NothingWaits next
  /-- So with a datagram queued on a socket the next poll is due at once. -/
  due : ∀ (p : PublicProfile) (n next : NetOf p) (address : fictionet_net.core.net.ip_addr.Ipv4Addr)
    (link : fictionet_net.address.EthernetAddress) (h : sockets.UdpHandle) (status : sockets.udp.UdpStatus) (now : Instant),
    Reached n → calls.learnNeighbor p n address link = ok next →
      sockets.udp_calls.UdpSockets.status p.udp next.sockets.udp h = ok (.Ok status) → 0 < status.send_queue.val →
      next.iface.core.now.micros.val ≤ now.micros.val →
      ∃ due, calls.pollAt p next now = ok (some due) ∧ due.micros.val ≤ now.micros.val

  /-- And with a segment that waited: when TCP, told that it may send (`heard`), has a segment to send, the next poll is
  due at once. -/
  segment : ∀ (p : PublicProfile) (n next : NetOf p) (address : fictionet_net.core.net.ip_addr.Ipv4Addr)
    (link : fictionet_net.address.EthernetAddress) (now : Instant), Reached n → calls.learnNeighbor p n address link = ok next →
      (∃ heard unit left, fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.unblocked
          p.tcp.fictionet_layer_tcpmemoryMemoryInst n.sockets.tcp.host = ok heard ∧
        fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.prepare
          p.tcp.fictionet_layer_tcpmemoryMemoryInst heard n.iface.core.stack.last_now = ok (some unit, left)) →
      next.iface.core.now.micros.val ≤ now.micros.val →
      ∃ due, calls.pollAt p next now = ok (some due) ∧ due.micros.val ≤ now.micros.val

/-- The settings. -/
structure SettingsMeet (calls : NetworkCalls) : Prop where
  setHardwareAddr : ∀ (p : PublicProfile) (n : NetOf p) (address : Option (Std.Array U8 6#usize)),
    calls.setHardwareAddr p n (hardware address) = do
      let (taken, core) ← iface.settings.InterfaceOf.set_hardware_addr p.link.mem p.ip.mem n.iface.core address
      ok (accepted taken, withInterface n core)
  /-- "with nothing changed" -/
  refusedHardware : ∀ (p : PublicProfile) (n next : NetOf p) (address : Hardware),
    calls.setHardwareAddr p n address = ok (.Err (), next) → next = n
  setAnyIp : ∀ (p : PublicProfile) (n : NetOf p) (on : Bool), calls.setAnyIp p n on = do
    let (core, sockets) ← iface.InterfaceOf.set_any_ip p.link.mem p.ip.mem p.tcp p.udp n.iface.core on n.sockets
    ok { iface := { core }, sockets }
  setReceiveLimit : ∀ (p : PublicProfile) (n : NetOf p) (limit : Usize), calls.setReceiveLimit p n limit = do
    let core ← iface.settings.InterfaceOf.set_receive_limit p.link.mem p.ip.mem n.iface.core limit
    ok (withInterface n core)
  setReassemblyTimeout : ∀ (p : PublicProfile) (n : NetOf p) (timeout : core.time.Duration),
    calls.setReassemblyTimeout p n timeout = do
      let (taken, core) ← iface.settings.InterfaceOf.set_reassembly_timeout p.link.mem p.ip.mem n.iface.core timeout
      ok (accepted taken, withInterface n core)
  /-- "the time is zero": that time is refused, and no other. -/
  refusesZero : ∀ (p : PublicProfile) (n next : NetOf p) (timeout : core.time.Duration) (answer),
    calls.setReassemblyTimeout p n timeout = ok (answer, next) →
      (answer = .Err () ↔ timeout.secs.val = 0 ∧ timeout.nanos.val = 0)
  /-- "The old time stays." -/
  refusedTimeout : ∀ (p : PublicProfile) (n next : NetOf p) (timeout : core.time.Duration),
    calls.setReassemblyTimeout p n timeout = ok (.Err (), next) → next = n
  learnNeighbor : ∀ (p : PublicProfile) (n : NetOf p) (address : fictionet_net.core.net.ip_addr.Ipv4Addr)
    (link : fictionet_net.address.EthernetAddress), calls.learnNeighbor p n address link = do
      let (core, sockets) ← iface.settings.InterfaceOf.learn_neighbour4 p.link.mem p.ip.mem p.tcp p.udp n.iface.core n.sockets (number4 address.octets) link
      ok { withInterface n core with sockets }
  joinGroup : ∀ (p : PublicProfile) {A : Type} (names : NamesGroup A) (n : NetOf p) (group : A),
    calls.joinGroup p names n group = do
      let address ← names.into group
      let (joined, core) ← match address with
        | .V4 a => iface.settings.InterfaceOf.join_group4 p.link.mem p.ip.mem n.iface.core (number4 a)
        | .V6 a => iface.settings.InterfaceOf.join_group6 p.link.mem p.ip.mem n.iface.core (number6 a)
      ok (accepted joined, withInterface n core)
  /-- Leaving a group the interface had not joined is refused. -/
  leaveGroup : ∀ (p : PublicProfile) {A : Type} (names : NamesGroup A) (n : NetOf p) (group : A),
    calls.leaveGroup p names n group = do
      let address ← names.into group
      let (had, core) ← match address with
        | .V4 a => iface.settings.InterfaceOf.leave_group4 p.link.mem p.ip.mem n.iface.core (number4 a)
        | .V6 a => iface.settings.InterfaceOf.leave_group6 p.link.mem p.ip.mem n.iface.core (number6 a)
      ok (accepted had, withInterface n core)

/-- The reads. -/
structure InterfaceReadsMeet (calls : NetworkCalls) : Prop where
  hasGroup : ∀ (p : PublicProfile) {A : Type} (names : NamesGroup A) (n : NetOf p) (group : A),
    calls.hasGroup p names n group = do
      let address ← names.into group
      match address with
        | .V4 a => iface.settings.InterfaceOf.has_group4 p.link.mem p.ip.mem n.iface.core (number4 a)
        | .V6 a => iface.settings.InterfaceOf.has_group6 p.link.mem p.ip.mem n.iface.core (number6 a)
  hardwareAddr : ∀ (p : PublicProfile) (n : NetOf p), calls.hardwareAddr p n = do
    let address ← iface.settings.InterfaceOf.hardware_addr p.link.mem p.ip.mem n.iface.core
    ok (hardware address)
  anyIp : ∀ (p : PublicProfile) (n : NetOf p), calls.anyIp p n = iface.settings.InterfaceOf.any_ip p.link.mem p.ip.mem n.iface.core
  receiveLimit : ∀ (p : PublicProfile) (n : NetOf p), calls.receiveLimit p n = iface.settings.InterfaceOf.receive_limit p.link.mem p.ip.mem n.iface.core
  reassemblyTimeout : ∀ (p : PublicProfile) (n : NetOf p),
    calls.reassemblyTimeout p n = iface.settings.InterfaceOf.reassembly_timeout p.link.mem p.ip.mem n.iface.core
  udpMaxSizes : ∀ (p : PublicProfile) (n : NetOf p) («local» remote : addresses.Address) (tos : U8),
    calls.udpMaxSizes p n «local» remote tos =
      iface.settings.InterfaceOf.udp_max_sizes p.link.mem p.ip.mem n.iface.core «local» remote tos
  sourceAddress : ∀ (p : PublicProfile) (n : NetOf p) (destination : addresses.Address),
    calls.sourceAddress p n destination = iface.settings.InterfaceOf.source_for p.link.mem p.ip.mem n.iface.core destination

/-- The statement, for the calls `calls`. -/
def NetworkCallsMeet (calls : NetworkCalls) : Prop :=
  PollsMeet calls ∧ ListsMeet calls ∧ SettingsMeet calls ∧ InterfaceReadsMeet calls ∧ AddressesMeetTheirUse calls ∧
    NeighbourMeetsItsUse calls

/-- The calls that run. -/
def NetworkCallsAreTheStacks : Prop := NetworkCallsMeet nativeNetwork

end NetAccept
