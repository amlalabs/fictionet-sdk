import IpLayer.Top.AddressesTaken
import IpLayer.Top.Given.Split
import NetProofs.Acceptance.Reached
import NetProofs.Lemmas.Calls.GivenList
import NetProofs.Lemmas.Calls.ShownList

/-! # The polls, the lists and the settings of a network

`NetworkCallsMeet` says of each call that polls the network, asks when the next poll is due, or sets
or reads the interface: it is the call of the stack its documentation names, on this network, with the
program's arguments; the program gets the stack's answer; and nothing else of the network changes.
A clause written as an equation says too that the call returns whenever the stack's does. Two clauses on the
lists say that the read returns, and three say only what a refusal means. What the stack's calls do on the
wire is `ProgramMeetsRfc`.

`set_ip_addrs` and `learn_neighbour4` are two calls of the stack each, and for them `AddressesMeetTheirUse` and
`NeighbourMeetsItsUse` say what the program sees after the call:

* the program reads the list it gave. From the call on it can bind to and send from each IPv4 address of it, and
  each IPv6 one on a link with no address test. On a link with the test it can do neither from a new IPv6 address,
  and on no link from an address left out;
* a send to the neighbour finds its link address, with no ARP request. Nothing waits for a link address any more, and
  with a datagram queued or a segment that waited `poll_at` says now.

The program gives a list of addresses or routes; the stack gets that whole list, in order, each entry
the same in the stack's type. The stack holds four addresses of a family and eight routes. A list it has no place
for is refused (`ListFits`), and a refused call changes nothing, as the documentation of the three calls that refuse says.

Named from the proofs beside the calls: `PublicProfile` and `NetOf` (a network on any memory and
device), and `givenCidr`, `givenRoute`, `givenAddress`, `shownCidr`, `shownRoute`, `shownAddress` (the
same address, network or route in the types of `net` and the stack, field by field).

An IPv6 address needs a record of the link to reach IP. The link's queue for them holds sixteen, and one more is lost:
a defect, "IP is not told of an address with 16 records waiting" in `rfc/link/DEVIATIONS.md`. `set_ip_addrs` empties
the queue, so a program of `Net` never fills it on a link with no test; one that calls the interface alone can, and
`Tells` leaves that out.

Left out: `poll_maintenance` stands in `SocketCalls.lean`. `set_reassembly_timeout` keeps the old
timeout for one under a millisecond and does not tell the program, which is an open question; the clause here says
what the stack does with the value, and changes when the call tells. That a network is what the builder
makes is not said here. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll NetCalls

set_option autoImplicit false

namespace NetAccept

abbrev Refusable (α : Type) := core.result.Result α fictionet_net.net.error.Error
abbrev Instant := time.Instant
abbrev IpAddress := fictionet_net.wire.IpAddress
abbrev IpCidr := fictionet_net.wire.IpCidr
abbrev Route := fictionet_net.iface.types.Route
abbrev Hardware := fictionet_net.wire.HardwareAddress
/-- A group is named by any value that turns into an address. -/
abbrev NamesGroup (A : Type) := core.convert.Into A IpAddress

/-- The calls. -/
structure NetworkCalls where
  poll : ∀ p : PublicProfile, NetOf p → Instant → p.D → Result (iface.PollResult × NetOf p × p.D)
  pollIngressSingle : ∀ p : PublicProfile, NetOf p → Instant → p.D →
    Result (iface.PollIngressSingleResult × NetOf p × p.D)
  pollEgress : ∀ p : PublicProfile, NetOf p → Instant → p.D → Result (iface.PollResult × NetOf p × p.D)
  pollAt : ∀ p : PublicProfile, NetOf p → Instant → Result (Option Instant × NetOf p)
  pollDelay : ∀ p : PublicProfile, NetOf p → Instant → Result (Option time.Duration × NetOf p)
  setIpAddrs : ∀ p : PublicProfile, NetOf p → Slice IpCidr → Result (Refusable Unit × NetOf p)
  setRoutes : ∀ p : PublicProfile, NetOf p → Slice Route → Result (Refusable Unit × NetOf p)
  setHardwareAddr : ∀ p : PublicProfile, NetOf p → Hardware → Result (Refusable Unit × NetOf p)
  setAnyIp : ∀ p : PublicProfile, NetOf p → Bool → Result (NetOf p)
  setReceiveLimit : ∀ p : PublicProfile, NetOf p → Usize → Result (NetOf p)
  setReassemblyTimeout : ∀ p : PublicProfile, NetOf p → time.Duration → Result (NetOf p)
  learnNeighbour4 : ∀ p : PublicProfile, NetOf p → fictionet_net.core.net.ip_addr.Ipv4Addr →
    fictionet_net.wire.EthernetAddress → Result (NetOf p)
  joinGroup : ∀ (p : PublicProfile) {A : Type}, NamesGroup A → NetOf p → A → Result (Bool × NetOf p)
  leaveGroup : ∀ (p : PublicProfile) {A : Type}, NamesGroup A → NetOf p → A → Result (Bool × NetOf p)
  hasGroup : ∀ (p : PublicProfile) {A : Type}, NamesGroup A → NetOf p → A → Result Bool
  ipAddrs : ∀ p : PublicProfile, NetOf p → Result (Slice IpCidr)
  routes : ∀ p : PublicProfile, NetOf p → Result (Slice Route)
  hardwareAddr : ∀ p : PublicProfile, NetOf p → Result Hardware
  anyIp : ∀ p : PublicProfile, NetOf p → Result Bool
  receiveLimit : ∀ p : PublicProfile, NetOf p → Result Usize
  reassemblyTimeout : ∀ p : PublicProfile, NetOf p → Result time.Duration
  udpMaxSizes : ∀ p : PublicProfile, NetOf p → IpAddress → IpAddress → U8 → Result (Usize × Usize)
  sourceAddress : ∀ p : PublicProfile, NetOf p → IpAddress → Result (Option IpAddress)

/-- The ones that run. The two lists are read as slices, as a program reads them. -/
def nativeNetwork : NetworkCalls where
  poll p := fictionet_net.net.Net.poll p.tcp p.udp p.driver
  pollIngressSingle p := fictionet_net.net.Net.poll_ingress_single p.tcp p.udp p.driver
  pollEgress p := fictionet_net.net.Net.poll_egress p.tcp p.udp p.driver
  pollAt p := fictionet_net.net.Net.poll_at p.tcp p.udp
  pollDelay p := fictionet_net.net.Net.poll_delay p.tcp p.udp
  setIpAddrs p := fictionet_net.net.Net.set_ip_addrs p.tcp p.udp
  setRoutes p := fictionet_net.net.Net.set_routes p.tcp p.udp
  setHardwareAddr p := fictionet_net.net.Net.set_hardware_addr p.tcp p.udp
  setAnyIp p := fictionet_net.net.Net.set_any_ip p.tcp p.udp
  setReceiveLimit p := fictionet_net.net.Net.set_receive_limit p.tcp p.udp
  setReassemblyTimeout p := fictionet_net.net.Net.set_reassembly_timeout p.tcp p.udp
  learnNeighbour4 p := fictionet_net.net.Net.learn_neighbour4 p.tcp p.udp
  joinGroup p _ names := fictionet_net.net.Net.join_multicast_group p.tcp p.udp names
  leaveGroup p _ names := fictionet_net.net.Net.leave_multicast_group p.tcp p.udp names
  hasGroup p _ names := fictionet_net.net.Net.has_multicast_group p.tcp p.udp names
  ipAddrs p n := do
    let list ← fictionet_net.net.Net.ip_addrs p.tcp p.udp n
    fictionet_net.iface.types.IpAddrs.Insts.CoreOpsDerefDerefSliceIpCidr.deref list
  routes p n := do
    let list ← fictionet_net.net.Net.routes p.tcp p.udp n
    fictionet_net.iface.types.RouteList.Insts.CoreOpsDerefDerefSliceRoute.deref list
  hardwareAddr p := fictionet_net.net.Net.hardware_addr p.tcp p.udp
  anyIp p := fictionet_net.net.Net.any_ip p.tcp p.udp
  receiveLimit p := fictionet_net.net.Net.receive_limit p.tcp p.udp
  reassemblyTimeout p := fictionet_net.net.Net.reassembly_timeout p.tcp p.udp
  udpMaxSizes p := fictionet_net.net.Net.udp_max_sizes p.tcp p.udp
  sourceAddress p := fictionet_net.net.Net.source_address p.tcp p.udp

/-! ## What they must do -/

section

variable {p : PublicProfile}

/-- `n` with another interface of the stack, and with another stack below it. -/
def withInterface (n : NetOf p) (core : p.Iface) : NetOf p := { n with iface := { core } }
def withStack (n : NetOf p) (stack : Stack p.R p.MB) : NetOf p := withInterface n { n.iface.core with stack }

end

/-- The sockets, as the layer above IP that the stack tells. -/
abbrev ofSockets (p : PublicProfile) := sockets.SocketSet.Insts.Fictionet_stackUpper p.tcp p.udp

/-- The answer of a call that may refuse, and why. -/
def refusal (why : fictionet_net.net.error.Error) (taken : Bool) : Refusable Unit := if taken then .Ok () else .Err why

/-- An address as one number, its first octet the highest (RFC 791 appendix B, RFC 4291 2.2). -/
def number4 (address : fictionet_net.core.net.ip_addr.Ipv4Addr) : U32 := core.num.U32.from_be_bytes address.octets
def number6 (address : fictionet_net.core.net.ip_addr.Ipv6Addr) : U128 := core.num.U128.from_be_bytes address.octets

/-- The hardware address of a link: an Ethernet one, or none on a medium of bare IP packets. -/
def hardware : Option (Std.Array U8 6#usize) → Hardware
  | some address => .Ethernet address
  | none => .Ip

/-- A poll is the stack's, at the program's time, on its device and its sockets. -/
structure PollsMeet (calls : NetworkCalls) : Prop where
  poll : ∀ (p : PublicProfile) (n : NetOf p) (now : Instant) (dev : p.D), calls.poll p n now dev = do
    let (answer, core, dev, sockets) ← iface.InterfaceOf.poll p.driver p.tcp p.udp n.iface.core now dev n.sockets
    ok (answer, { iface := { core }, sockets }, dev)
  pollIngressSingle : ∀ (p : PublicProfile) (n : NetOf p) (now : Instant) (dev : p.D),
    calls.pollIngressSingle p n now dev = do
      let (answer, core, dev, sockets) ←
        iface.ingress.InterfaceOf.poll_ingress_single p.driver p.tcp p.udp n.iface.core now dev n.sockets
      ok (answer, { iface := { core }, sockets }, dev)
  pollEgress : ∀ (p : PublicProfile) (n : NetOf p) (now : Instant) (dev : p.D), calls.pollEgress p n now dev = do
    let (answer, core, dev, sockets) ←
      iface.egress.InterfaceOf.poll_egress p.driver p.tcp p.udp n.iface.core now dev n.sockets
    ok (answer, { iface := { core }, sockets }, dev)
  pollAt : ∀ (p : PublicProfile) (n : NetOf p) (now : Instant), calls.pollAt p n now = do
    let (answer, core) ← iface.InterfaceOf.poll_at p.tcp p.udp n.iface.core now n.sockets
    ok (answer, withInterface n core)
  pollDelay : ∀ (p : PublicProfile) (n : NetOf p) (now : Instant), calls.pollDelay p n now = do
    let (answer, core) ← iface.InterfaceOf.poll_delay p.tcp p.udp n.iface.core now n.sockets
    ok (answer, withInterface n core)

/-- The two lists. `list` is the program's list in the stack's type; there is one for each list. -/
structure ListsMeet (calls : NetworkCalls) : Prop where
  setIpAddrs : ∀ (p : PublicProfile) (n : NetOf p) (cidrs : Slice IpCidr) (list : Slice fictionet_layer_ip.given.GivenCidr),
    cidrs.length ≤ 8 → list.val = cidrs.val.map givenCidr → calls.setIpAddrs p n cidrs = do
      let (taken, core, sockets) ← iface.InterfaceOf.set_ip_addrs p.tcp p.udp n.iface.core list n.sockets
      if taken then
        -- A time gone by: the clock stays, and IP takes what the link has for it.
        let (core, sockets) ← iface.InterfaceOf.poll_maintenance p.tcp p.udp core { micros := 0#i64 } sockets
        ok (.Ok (), { iface := { core }, sockets })
      else ok (.Err .Address, { iface := { core }, sockets })
  tooManyAddrs : ∀ (p : PublicProfile) (n : NetOf p) (cidrs : Slice IpCidr), 8 < cidrs.length →
    calls.setIpAddrs p n cidrs = ok (.Err .Address, n)
  /-- "with the addresses as they were" -/
  refusedAddrs : ∀ (p : PublicProfile) (n next : NetOf p) (cidrs : Slice IpCidr) (why : fictionet_net.net.error.Error),
    calls.setIpAddrs p n cidrs = ok (.Err why, next) → next = n
  setRoutes : ∀ (p : PublicProfile) (n : NetOf p) (routes : Slice Route) (list : Slice fictionet_layer_ip.given.GivenRoute),
    routes.length ≤ 8 → list.val = routes.val.map givenRoute → calls.setRoutes p n routes = do
      let (taken, core) ← iface.InterfaceOf.set_routes n.iface.core list
      ok (refusal .RouteTableFull taken, withInterface n core)
  /-- "with the routes as they were" -/
  tooManyRoutes : ∀ (p : PublicProfile) (n : NetOf p) (routes : Slice Route), 8 < routes.length →
    calls.setRoutes p n routes = ok (.Err .RouteTableFull, n)
  /-- Eight routes fit, "for more than IFACE_MAX_ROUTE_COUNT" it refuses. An IPv4 router that is a group is none, so a
  list with one may be refused too: the two reasons that the whole-stack statement has (`SettingsAsked.noRoutes`). -/
  routesFit : ∀ (p : PublicProfile) (n next : NetOf p) (routes : Slice Route) (why : fictionet_net.net.error.Error),
    calls.setRoutes p n routes = ok (.Err why, next) → 8 < routes.length ∨
      ∃ route ∈ routes.val, ∃ router, route.via_router = .Ipv4 router ∧ (number4 router).val / 2 ^ 28 = 14
  /-- Both reads return on any network, and the program is shown the stack's list. -/
  ipAddrs : ∀ (p : PublicProfile) (n : NetOf p), ∃ held shown, iface.InterfaceOf.ip_addrs n.iface.core = ok held ∧
    calls.ipAddrs p n = ok shown ∧ shown.val = held.val.map shownCidr
  routes : ∀ (p : PublicProfile) (n : NetOf p), ∃ held shown, iface.InterfaceOf.routes n.iface.core = ok held ∧
    calls.routes p n = ok shown ∧ shown.val = held.val.map shownRoute

/-! ### What the program sees after `set_ip_addrs` -/

section

variable {p : PublicProfile}

/-- A UDP bind to `address` and `port`. -/
def bindTo (n : NetOf p) (address : IpAddress) (port : U16) :
    Result (Refusable fictionet_net.net.handles.UdpSocket × NetOf p) :=
  fictionet_net.net.Net.bind_udp p.tcp p.udp ⟨ok⟩ n { addr := some address, port }

/-- The program can use `address` as its own: a send that names it as the source has a source the host holds, and no
bind to it is refused as one to another's address. -/
structure Usable (n : NetOf p) (address : IpAddress) : Prop where
  sends : Stack.holds_source n.iface.core.stack (givenAddress address) = ok true
  binds : ∀ port left, bindTo n address port ≠ ok (.Err .NotLocal, left)

/-- It cannot: a send that names it is refused, and no bind to it is taken. -/
structure Unusable (n : NetOf p) (address : IpAddress) : Prop where
  sends : Stack.holds_source n.iface.core.stack (givenAddress address) = ok false
  binds : ∀ port left socket, bindTo n address port ≠ ok (.Ok socket, left)

/-- The link tests an IPv6 address before the host uses it (RFC 4862 5.4): Ethernet, with one probe or more. -/
def Tests (n : NetOf p) : Prop :=
  n.iface.core.stack.link.medium = .Ethernet ∧ 0 < n.iface.core.stack.link.nd.dad_transmits.val

/-- The link's queue to IP has room for a record of each of the four IPv6 addresses a list may have. -/
def Tells (n : NetOf p) : Prop :=
  n.iface.core.stack.link.owed_up_len.val + 4 ≤ n.iface.core.stack.link.upward_notices.val

def IsIpv4 : IpAddress → Prop
  | .Ipv4 _ => True
  | .Ipv6 _ => False

/-- The address no host has: 0.0.0.0 or `::`. -/
def IsUnspecified : IpAddress → Prop
  | .Ipv4 a => ∀ o ∈ a.octets.val, o = 0#u8
  | .Ipv6 a => ∀ o ∈ a.octets.val, o = 0#u8

/-- The lists the stack takes, if a host may hold each address: four of a family at most, and IPv6 addresses only on a
link whose IP MTU is 1280 or more (RFC 8200 5). It is the condition the stack's own text of `set_ip_addrs` calls
`ListFits`, here for the program's list. -/
def ListFits (n : NetOf p) (cidrs : Slice IpCidr) : Prop :=
  open Classical in
  cidrs.length ≤ 8 ∧ (cidrs.val.filter fun c => IsIpv4 c.address).length ≤ 4 ∧
    (cidrs.val.filter fun c => ¬ IsIpv4 c.address).length ≤ 4 ∧
    ((∃ c ∈ cidrs.val, ¬ IsIpv4 c.address) → 1280 ≤ n.iface.core.stack.link.device_mtu.val)

/-- A host may have the addresses of the list: the rules of `rfc/ip` for an address of an interface, over the list as
the stack holds it (`IpLayerHost.AddressesTaken`, which names the one limit that is the stack's own). -/
def HostMayHold (cidrs : Slice IpCidr) : Prop :=
  let given := cidrs.val.map givenCidr
  ∀ (config : fictionet_layer_ip.Config) (groups4 : List U32) (groups6 : List U128),
    IpLayerHost.AddressesTaken
      (RfcFormIpReading.ipHostOf config.gateway4 config.gateway6 config.hop_limit config.mtu config.reassembly_timeout_ms
        config.loopback ((IpGiven.fours given).map fun e => (e.address, e.«prefix»))
        ((IpGiven.sixes given).map fun e => (e.address, e.«prefix»)) groups4 groups6)
      (IpGiven.fours given) (IpGiven.sixes given)

end

/-- "Replaces the addresses with `cidrs`": `next` is the network after the call was taken.

What `held`, `leftOut` and `tested` leave out: a network that a program has after 2^61 or more polls and calls that set
the addresses or `any_ip`. The stack stamps its addresses with a counter of 63 bits, and the sockets copy the addresses
when their stamp is another. When the counter has gone all the way round since they last did, they keep the old
addresses, and a bind is asked of those. Nothing is said here of such a network; every one before it is meant. -/
structure AddressesMeetTheirUse (calls : NetworkCalls) : Prop where
  /-- "`Address`, with the addresses as they were, for more than half of `IFACE_MAX_ADDR_COUNT` in one family ... or any
  IPv6 address on a link whose IP MTU is under 1280". -/
  fits : ∀ (p : PublicProfile) (n : NetOf p) (cidrs : Slice IpCidr), Reached n → ¬ ListFits n cidrs →
    calls.setIpAddrs p n cidrs = ok (.Err .Address, n)
  /-- A list that fits, of addresses a host may have, is taken. -/
  taken : ∀ (p : PublicProfile) (n : NetOf p) (cidrs : Slice IpCidr), Reached n → ListFits n cidrs → HostMayHold cidrs →
    ∃ next, calls.setIpAddrs p n cidrs = ok (.Ok (), next)
  /-- The program reads the list it gave, in its order. -/
  shown : ∀ (p : PublicProfile) (n next : NetOf p) (cidrs : Slice IpCidr), calls.setIpAddrs p n cidrs = ok (.Ok (), next) →
    ∃ shown, calls.ipAddrs p next = ok shown ∧ shown.val = cidrs.val
  /-- "An IPv4 address is the host's from this call. An IPv6 address is the host's from this call on a link with no
  address test." -/
  held : ∀ (p : PublicProfile) (n next : NetOf p) (cidrs : Slice IpCidr), ReachedInStamps n (2 ^ 61) →
    calls.setIpAddrs p n cidrs = ok (.Ok (), next) → ∀ cidr ∈ cidrs.val,
      IsIpv4 cidr.address ∨ (¬ Tests n ∧ Tells n) → Usable next cidr.address
  /-- An address the list leaves out is the host's no more. With `any_ip` on, others may be used too. -/
  leftOut : ∀ (p : PublicProfile) (n next : NetOf p) (cidrs : Slice IpCidr), ReachedInStamps n (2 ^ 61) →
    calls.setIpAddrs p n cidrs = ok (.Ok (), next) → calls.anyIp p n = ok false → ∀ address,
      ¬ IsUnspecified address → (∀ cidr ∈ cidrs.val, cidr.address ≠ address) → Unusable next address
  /-- "And from the poll at which its Duplicate Address Detection passes on Ethernet. Until then a send naming it as
  the source is refused and a bind to it is refused": an address that was not in the list before the call. -/
  tested : ∀ (p : PublicProfile) (n next : NetOf p) (cidrs before : Slice IpCidr), ReachedInStamps n (2 ^ 61) →
    calls.setIpAddrs p n cidrs = ok (.Ok (), next) → calls.anyIp p n = ok false → Tests n → calls.ipAddrs p n = ok before →
      ∀ cidr ∈ cidrs.val, ¬ IsIpv4 cidr.address → (∀ old ∈ before.val, old.address ≠ cidr.address) →
        Unusable next cidr.address
  /-- No record waits for IP after the call. -/
  told : ∀ (p : PublicProfile) (n next : NetOf p) (cidrs : Slice IpCidr), Reached n →
    calls.setIpAddrs p n cidrs = ok (.Ok (), next) → next.iface.core.stack.link.owed_up_len = 0#usize

/-! ### What the program sees after `learn_neighbour4` -/

section

variable {p : PublicProfile}

/-- The link address a send to `address` goes to now, `none` when the link must ask for it. -/
def linkOf (n : NetOf p) (address : U32) : Result (Option (Std.Array U8 6#usize)) :=
  fictionet_layer_link.Link.lookup StackEffect.Tx.linkMem n.iface.core.stack.link address n.iface.core.stack.last_now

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
    (link : fictionet_net.wire.EthernetAddress), Reached n → calls.learnNeighbour4 p n address link = ok next →
      n.iface.core.stack.link.medium = .Ethernet → OfStation n (number4 address) → HasPlace n (number4 address) →
      linkOf n (number4 address) = ok none → linkOf next (number4 address) = ok (some link)
  /-- What waited may go, whatever the link did with the pair. -/
  waits : ∀ (p : PublicProfile) (n next : NetOf p) (address : fictionet_net.core.net.ip_addr.Ipv4Addr)
    (link : fictionet_net.wire.EthernetAddress), calls.learnNeighbour4 p n address link = ok next → NothingWaits next
  /-- So with a datagram queued on a socket the next poll is due at once. -/
  due : ∀ (p : PublicProfile) (n next : NetOf p) (address : fictionet_net.core.net.ip_addr.Ipv4Addr)
    (link : fictionet_net.wire.EthernetAddress) (h : sockets.UdpHandle) (status : sockets.udp.UdpStatus) (now : Instant),
    Reached n → calls.learnNeighbour4 p n address link = ok next →
      sockets.udp_calls.UdpSockets.status p.udp next.sockets.udp h = ok (.Ok status) → 0 < status.send_queue.val →
      next.iface.core.now.micros.val ≤ now.micros.val →
      ∃ due after, calls.pollAt p next now = ok (some due, after) ∧ due.micros.val ≤ now.micros.val

  /-- And with a segment that waited: when TCP, told that it may send (`heard`), has a segment to send, the next poll is
  due at once. -/
  segment : ∀ (p : PublicProfile) (n next : NetOf p) (address : fictionet_net.core.net.ip_addr.Ipv4Addr)
    (link : fictionet_net.wire.EthernetAddress) (now : Instant), Reached n → calls.learnNeighbour4 p n address link = ok next →
      (∃ heard unit left, fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked
          p.tcp.fictionet_layer_tcpmemoryMemoryInst n.sockets.tcp.host = ok heard ∧
        fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
          p.tcp.fictionet_layer_tcpmemoryMemoryInst heard n.iface.core.stack.last_now = ok (some unit, left)) →
      next.iface.core.now.micros.val ≤ now.micros.val →
      ∃ due after, calls.pollAt p next now = ok (some due, after) ∧ due.micros.val ≤ now.micros.val

/-- The settings. -/
structure SettingsMeet (calls : NetworkCalls) : Prop where
  setHardwareAddr : ∀ (p : PublicProfile) (n : NetOf p) (address : Option (Std.Array U8 6#usize)),
    calls.setHardwareAddr p n (hardware address) = do
      let (taken, stack) ← Stack.set_hardware_addr n.iface.core.stack address
      ok (refusal .HardwareAddress taken, withStack n stack)
  /-- "with nothing changed" -/
  refusedHardware : ∀ (p : PublicProfile) (n next : NetOf p) (address : Hardware) (why : fictionet_net.net.error.Error),
    calls.setHardwareAddr p n address = ok (.Err why, next) → next = n
  setAnyIp : ∀ (p : PublicProfile) (n : NetOf p) (on : Bool), calls.setAnyIp p n on = do
    let (core, sockets) ← iface.InterfaceOf.set_any_ip p.tcp p.udp n.iface.core on n.sockets
    ok { iface := { core }, sockets }
  setReceiveLimit : ∀ (p : PublicProfile) (n : NetOf p) (limit : Usize), calls.setReceiveLimit p n limit = do
    let stack ← Stack.set_receive_limit n.iface.core.stack limit
    ok (withStack n stack)
  setReassemblyTimeout : ∀ (p : PublicProfile) (n : NetOf p) (timeout : time.Duration),
    calls.setReassemblyTimeout p n timeout = do
      let (_, stack) ← Stack.set_reassembly_timeout n.iface.core.stack timeout
      ok (withStack n stack)
  learnNeighbour4 : ∀ (p : PublicProfile) (n : NetOf p) (address : fictionet_net.core.net.ip_addr.Ipv4Addr)
    (link : fictionet_net.wire.EthernetAddress), calls.learnNeighbour4 p n address link = do
      let (stack, sockets) ← Stack.learn_neighbour4 (ofSockets p) n.iface.core.stack n.sockets (number4 address) link
      ok { withStack n stack with sockets }
  joinGroup : ∀ (p : PublicProfile) {A : Type} (names : NamesGroup A) (n : NetOf p) (group : A),
    calls.joinGroup p names n group = do
      let address ← names.into group
      let (joined, stack) ← match address with
        | .Ipv4 a => Stack.join_group4 n.iface.core.stack (number4 a)
        | .Ipv6 a => Stack.join_group6 n.iface.core.stack (number6 a)
      ok (joined, withStack n stack)
  leaveGroup : ∀ (p : PublicProfile) {A : Type} (names : NamesGroup A) (n : NetOf p) (group : A),
    calls.leaveGroup p names n group = do
      let address ← names.into group
      let (had, stack) ← match address with
        | .Ipv4 a => Stack.leave_group4 n.iface.core.stack (number4 a)
        | .Ipv6 a => Stack.leave_group6 n.iface.core.stack (number6 a)
      ok (had, withStack n stack)

/-- The reads. -/
structure InterfaceReadsMeet (calls : NetworkCalls) : Prop where
  hasGroup : ∀ (p : PublicProfile) {A : Type} (names : NamesGroup A) (n : NetOf p) (group : A),
    calls.hasGroup p names n group = do
      let address ← names.into group
      match address with
        | .Ipv4 a => Stack.has_group4 n.iface.core.stack (number4 a)
        | .Ipv6 a => Stack.has_group6 n.iface.core.stack (number6 a)
  hardwareAddr : ∀ (p : PublicProfile) (n : NetOf p), calls.hardwareAddr p n = do
    let address ← Stack.hardware_addr n.iface.core.stack
    ok (hardware address)
  anyIp : ∀ (p : PublicProfile) (n : NetOf p), calls.anyIp p n = Stack.any_ip n.iface.core.stack
  receiveLimit : ∀ (p : PublicProfile) (n : NetOf p), calls.receiveLimit p n = Stack.receive_limit n.iface.core.stack
  reassemblyTimeout : ∀ (p : PublicProfile) (n : NetOf p),
    calls.reassemblyTimeout p n = Stack.reassembly_timeout n.iface.core.stack
  udpMaxSizes : ∀ (p : PublicProfile) (n : NetOf p) («local» remote : IpAddress) (tos : U8),
    calls.udpMaxSizes p n «local» remote tos =
      Stack.udp_max_sizes n.iface.core.stack (givenAddress «local») (givenAddress remote) tos
  sourceAddress : ∀ (p : PublicProfile) (n : NetOf p) (destination : IpAddress),
    calls.sourceAddress p n destination = do
      let source ← iface.context.Context.source_for n.iface.core.cx (givenAddress destination)
      ok (source.map shownAddress)

/-- The statement, for the calls `calls`. -/
def NetworkCallsMeet (calls : NetworkCalls) : Prop :=
  PollsMeet calls ∧ ListsMeet calls ∧ SettingsMeet calls ∧ InterfaceReadsMeet calls ∧ AddressesMeetTheirUse calls ∧
    NeighbourMeetsItsUse calls

/-- The calls that run. -/
def NetworkCallsAreTheStacks : Prop := NetworkCallsMeet nativeNetwork

end NetAccept
