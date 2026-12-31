import LayerIpAcceptance.Runs.Owed

/-! What changes the host: a report of the link, a Redirect, and the calls of the user, each with
its answer. -/

open Aeneas Aeneas.Std
open fictionet_core fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerSend IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
set_option autoImplicit false

namespace IpLayerAcceptance.Runs

/-- How many addresses of a family the stack's IP has places for (`memory::OwnedIp`). No RFC text says what
a host does with more: it holds the first ones. -/
def addressPlaces : Nat := 4

/-- The IPv6 table after the report `ev`: what the link says of one configured address (RFC 4862 5.4,
5.4.5, 5.5.4), or the router it names (RFC 4861 6.3.6); the host holds the addresses reported unique. -/
def ReportedSix (six : Whole.Six) : Whole.Ev → Whole.Six → Prop
  | .linkAddress r, six' => six.report r ≠ six ∧ six' = { six.report r with held := (six.report r).assigned.take addressPlaces }
  | .linkMtu l, six' => l.router ≠ six.router ∧
      six' = { six with router := l.router, held := { six with router := l.router }.assigned.take addressPlaces }
  | _, _ => False

/-- A report of the link: `Reconfigured` when it changes the table, with each owed IPv6 message checked
again (RFC 4861 6.3.5); otherwise only the link MTU it may bring. No IPv4 message is touched. -/
def LinkReported (c₀ : Config) (pick : RoutePick) (st : IpHost) (ev : Whole.Ev) (st' : IpHost) : Prop :=
  let mtu := match ev with
    | .linkMtu l => linkMtuAfter (st.hostConfig c₀).mtu6 st.q.linkMtu6 l
    | _ => st.q.linkMtu6
  let st₁ : IpHost := { st with q := { st.q with linkMtu6 := mtu } }
  ((∃ r, ev = .linkAddress r) ∨ ∃ l, ev = .linkMtu l) ∧
  (((¬ ∃ six, ReportedSix st.q.six ev six) ∧ st' = st₁) ∨
   ∃ six owed picked, ReportedSix st.q.six ev six ∧
    let paths := { st.q.paths with routes := st.q.paths.routes.filter fun e => !e.key.ipv6 }
    let st₂ : IpHost := { st₁ with q := { st₁.q with six, paths } }
    RecheckedAll c₀ pick st₂ id st.q.owed st.picked owed picked ∧
    st' = { st₂ with picked, q := { st₂.q with owed } })

/-- A report leaves one table. -/
theorem reportedSix_one {six a b : Whole.Six} {ev : Whole.Ev} (ha : ReportedSix six ev a) (hb : ReportedSix six ev b) :
    a = b := by
  cases ev <;> first | exact ha.elim | exact ha.2.trans hb.2.symm

/-- The cache after the datagram of an IPv4 SEND on the path `k` was made. The host has room for one
Redirect: a SEND on another path drops it (RFC 1122 3.3.1.3: entries may be replaced), but not
while messages are owed, which may go by it. -/
def IpHost.routesAfterSend (st : IpHost) (k : PathKey) : List RouteEntry :=
  if st.q.owed = [] then st.q.paths.routes.filter fun e => e.key.ipv6 || decide (e.key = k) else st.q.paths.routes

/-- An IPv4 SEND: `EventStep` over the cache there is, and the cache `routesAfterSend`. -/
def SendStep4 (c₀ : Config) (pick : RoutePick) (st : IpHost) (now clockMs : Nat) (req : Send)
    (r : Ipv4SendResult) (frames : List StackBoundary.Frame) (u : StackBoundary.SendResult) (st' : IpHost) : Prop :=
  EventStep c₀ pick st (.send4 now clockMs req r frames u)
    (if u = .sent then st.routesAfterSend (sendKey req) else st.q.paths.routes) st'

/-- The host that judges a Redirect about the path `k` naming `gateway`: `hostOn k`, for which no address
it may send from at the clock is another gateway. -/
def RedirectAccepted (c₀ : Config) (pick : RoutePick) (st : IpHost) (sender : List UInt8) (k : PathKey)
    (gateway : List UInt8) : Prop :=
  RedirectAcceptable4 (st.hostOn c₀ pick st.clock k) st.q.paths sender k gateway ∧
    ¬ st.SendsFrom4 c₀ pick st.clock gateway

/-- One owed message, its path's Redirect now naming `gateway` for `k`: on `k` it goes to `gateway`; on the
path of the Redirect replaced, to its first hop without that one, or, when there is none, where it
went; any other stays. `st` has the new cache. -/
def RedirectMoves (c₀ : Config) (pick : RoutePick) (st : IpHost) (old : List RouteEntry) (k : PathKey)
    (gateway : List UInt8) (before after : StackBoundary.Frame × Option Nat) : Prop :=
  let key := frameKey before.1
  if key = k then after = ({ before.1 with nextHop := gateway }, some st.clock)
  else if ∃ e ∈ old, e.key = key ∧ key.ipv6 = false then
    (∃ hop, st.FirstHopAt c₀ pick st.clock key hop ∧ after = ({ before.1 with nextHop := hop }, some st.clock)) ∨
      ((¬ ∃ hop, st.FirstHopAt c₀ pick st.clock key hop) ∧ after = (before.1, none))
  else after = before

/-- The host accepts the datagram `p` that brings the Redirect naming `gateway` for the path `k` (`Accepted4`: it is for the
host, and not from an address the host holds and refuses), and the Redirect is acceptable from its source. -/
def RedirectHeard (c₀ : Config) (pick : RoutePick) (st : IpHost) (p : List UInt8) (link : StackBoundary.LinkCast)
    (k : PathKey) (gateway : List UInt8) : Prop :=
  Accepted4 (st.hostFor c₀ pick st.clock (.recv4 p link .none) (answerPath4 p)) p link ipChoices.timestampOption ∧
    RedirectAccepted c₀ pick st (source4 p) k gateway

/-- The host took the Redirect in the datagram `p` naming `gateway` for the path `k`, whole or reassembled, with
messages owed or not: "A host receiving a Redirect message MUST update its routing information
accordingly" (RFC 1122 3.2.2.2). Its entry takes the place of the one before, marked with the gateway in
whose place it stands (`MarkedFor`). The rest of a datagram that has begun to leave, which stands in front, goes on as
it did (`Whole.OwedHop`). One that is not acceptable changes nothing. -/
def RedirectTook (c₀ : Config) (pick : RoutePick) (st : IpHost) (p : List UInt8)
    (link : StackBoundary.LinkCast) (k : PathKey) (gateway : List UInt8) (st' : IpHost) : Prop :=
  (RedirectHeard c₀ pick st p link k gateway ∧
    ∃ own, MarkedFor (st.hostOn c₀ pick st.clock k) st.q.paths (source4 p) k own ∧
    let routes := ⟨k, gateway, some own⟩ :: st.q.paths.routes.filter fun e => e.key.ipv6
    let st₁ : IpHost := { st with q := { st.q with paths := { st.q.paths with routes } } }
    let places := st.q.owed.zip st.picked
    ∃ moved, List.Forall₂ (RedirectMoves c₀ pick st₁ st.q.paths.routes k gateway) (places.dropWhile (laterFragment ·.1)) moved ∧
      let after := places.takeWhile (laterFragment ·.1) ++ moved
      st' = { st₁ with picked := after.map Prod.snd, q := { st₁.q with owed := after.map Prod.fst } }) ∨
  (¬ RedirectHeard c₀ pick st p link k gateway ∧ st' = st)

/-- The Redirect `e` of `st` stands under the routes and addresses of `st₁`: `TakenRedirect.Stands`, for the
hosts on its path before and after, and `gateway` is no address the host may now send from. The gateway in whose
place it was put is the path's first hop without it before and after: one whose route has ended does not come
back with a new route. -/
def RedirectStands (c₀ : Config) (pick : RoutePick) (st st₁ : IpHost) (e : RouteEntry) : Prop :=
  let bare : HostPaths := { st.q.paths with routes := [] }
  ¬ st₁.SendsFrom4 c₀ pick st₁.clock e.gateway ∧
  ∃ router, e.insteadOf = some router ∧ FirstHop (st.hostOn c₀ pick st.clock e.key) bare e.key router ∧
    TakenRedirect.Stands (st₁.hostOn c₀ pick st₁.clock e.key) bare ⟨e.key, e.gateway, some router⟩

/-- What a user asks IP to be configured with. -/
structure IpAsked where
  addrs4 : List Cidr4
  addrs6 : List Cidr6
  routes4 : List routes.Route4
  routes6 : List routes.Route6
  gateway4 : U32
  gateway6 : U128

/-- The directed broadcast address of `c`'s network (RFC 1122 3.2.1.3 (d)). -/
def directedBroadcast4 (c : Cidr4) : BitVec 32 :=
  (c.address.bv &&& cidrMask4 c.«prefix».val) ||| ~~~(cidrMask4 c.«prefix».val)

/- RFC text (verbatim):
RFC 1122 3.2.1.3:
  IP addresses are not permitted to have the value 0 or -1 for
  any of the <Host-number>, <Network-number>, or <Subnet-
  number> fields (except in the special cases listed above).
-/
/-- The IPv4 addresses a host may hold together (RFC 1122 3.2.1.3): none of network 0 (a) or 127 (g), of
class D or E, or that is a directed broadcast address of one of the networks (d), nor a network
whose directed broadcast is the limited one (c); not the broadcast address of the Link-Local prefix (RFC 3927 2.6.2); and none whose network number or host number is 0.
A /31 has no reserved host number (RFC 3021 2.1), and a /32 has no host number. -/
def MayHold4 (addrs : List Cidr4) : Prop :=
  ∀ c ∈ addrs, c.«prefix».val ≤ 32 ∧ c.address.val / 2 ^ 24 ≠ 0 ∧ c.address.val / 2 ^ 24 ≠ 127 ∧
    c.address.val / 2 ^ 24 < 224 ∧ c.address.val ≠ 0xA9FEFFFF ∧ (c.«prefix».val < 31 → directedBroadcast4 c ≠ BitVec.allOnes 32) ∧
    c.address.bv &&& cidrMask4 c.«prefix».val ≠ 0 ∧
    (c.«prefix».val < 31 → c.address.bv &&& ~~~(cidrMask4 c.«prefix».val) ≠ 0) ∧
    ∀ net ∈ addrs, net.«prefix».val < 31 → c.address.bv ≠ directedBroadcast4 net

/-- The IPv6 addresses a host may hold: unicast ones (RFC 4291 2.5.2, 2.5.3, 2.7). -/
def MayHold6 (addrs : List Cidr6) : Prop := ∀ c ∈ addrs, c.«prefix».val ≤ 128 ∧ validUnicast6 c.address.bv

inductive IpCall where
  | transport (call : Whole.FromTransport)
  | configure (asked : IpAsked)
  | group (call : MulticastCall)

inductive IpAnswer where
  | up (answer : Whole.Up)
  | configured (ok : Bool)
  | grouped (ok : Bool)
  /-- The call returned and has nothing to say. -/
  | returned

/-- The user's calls. A call that brings no clock has no time: it is at the clock IP knows. -/
inductive IpCallEv where
  | configure (now : Nat) (asked : IpAsked)
  /-- The host may not hold the addresses asked for. -/
  | configureRefused (asked : IpAsked)
  | anyIp (now : Nat) (on : Bool)
  | loopback (on : Bool)
  | group (call : MulticastCall) (ok : Bool)
  | timeout (ms : U64) (ok : Bool)
  | acquiring (on : Bool)

def IpCallEv.above : IpCallEv → List IpCall
  | .configure _ asked | .configureRefused asked => [.configure asked]
  | .anyIp _ on => [.transport (.setAnyIp on)]
  | .loopback on => [.transport (.setLoopback on)]
  | .group call _ => [.group call]
  | .timeout ms _ => [.transport (.setReassemblyTimeout ms.val)]
  | .acquiring on => [.transport (.setAcquiring4 on)]

def IpCallEv.up : IpCallEv → List IpAnswer
  | .configure .. => [.configured true]
  | .configureRefused _ => [.configured false]
  | .group _ ok => [.grouped ok]
  | .timeout _ false => [.up .timeoutRefused]
  | .timeout _ true | .anyIp .. | .loopback _ | .acquiring _ => [.returned]

def IpCallEv.time : IpCallEv → Option Nat
  | .configure now _ | .anyIp now _ => some now
  | _ => none

/-- The IPv6 table for the addresses and router asked for: each address with what the link last said of
it (neither unique, deprecated nor a duplicate when it said nothing), the router the link named kept. -/
def configuredSix (six : Whole.Six) (asked : IpAsked) : Whole.Six :=
  let said := fun c : List UInt8 × Nat => (six.configured.find? fun e => decide (e.cidr.1 = c.1))
  let after : Whole.Six :=
    { configured := asked.addrs6.map fun c =>
        ⟨cidr6Of c, (said (cidr6Of c)).any (·.assigned), (said (cidr6Of c)).any (·.deprecated),
          (said (cidr6Of c)).any (·.duplicate)⟩
      held := six.held, gateway := routerOf asked.gateway6, router := six.router }
  { after with held := after.assigned.take addressPlaces }

/-- A configure that is taken: the host has what was asked, the Redirect in force stays when it stands
(`RedirectStands`), and every owed message is checked again. Path MTU estimates stay. -/
def Configured (c₀ : Config) (pick : RoutePick) (st : IpHost) (asked : IpAsked) (st' : IpHost) : Prop :=
  let st₁ : IpHost :=
    { st with
      gateway4 := asked.gateway4, addrs4 := asked.addrs4.take addressPlaces, routes4 := asked.routes4, default4 := 0, routes6 := asked.routes6, default6 := 0
      q := { st.q with six := configuredSix st.q.six asked, gateway4 := RfcFormIpReading.ipGateway4 asked.gateway4 } }
  ∃ routes owed picked,
    (∀ e, e ∈ routes ↔ e ∈ st.q.paths.routes ∧ e.key.ipv6 = false ∧ RedirectStands c₀ pick st st₁ e) ∧
    routes.Sublist st.q.paths.routes ∧
    let st₂ : IpHost := { st₁ with q := { st₁.q with paths := { st.q.paths with routes } } }
    RecheckedAll c₀ pick st₂ (fun _ => true) st.q.owed st.picked owed picked ∧
    st' = { st₂ with picked, q := { st₂.q with owed } }

/-- An IGMPv2 message from the host's first address, or 0.0.0.0 with none (RFC 2236 2, 3), or an MLDv2 Report
from its first link-local address, or `::` with none (RFC 3810 5.2.13), to its own destination. It is no fragment. MLDv2 messages
"are identified in IPv6 packets by a preceding Next Header value of 58" (RFC 3810 5), which is the one of the Hop-by-Hop Options
header before the message. -/
def GroupMessage (c₀ : Config) (st : IpHost) (call : MulticastCall) (f : StackBoundary.Frame) : Prop :=
  let v4 := fun (content : BitVec 32 → Nat → Nat → List UInt8 → Prop) => ∃ d : Ipv4Datagram,
    Ipv4Encodes d f.bytes ∧ Ipv4Whole d ∧ natBytes 4 d.header.src.toNat = (st.addrs4.head?.elim (List.replicate 4 0)
      fun c => natBytes 4 c.address.val) ∧ f.nextHop = natBytes 4 d.header.dst.toNat ∧
    content d.header.dst d.header.ttl.toNat d.header.protocol.toNat d.payload
  let v6 := fun (content : BitVec 128 → BitVec 128 → Nat → Nat → List UInt8 → Prop) => ∃ (p : Ipv6Packet) (protocol offset : Nat),
    Ipv6Encodes (protocolConfig6 (st.hostConfig c₀)) p f.bytes ∧
    p.header.src = (((st.q.six.held.map Prod.fst).find? fun a => MulticastWire.v6IsLinkLocal (beNat a 0 16)).elim 0#128
      addr6) ∧ f.nextHop = natBytes 16 p.header.dst.toNat ∧
    p.tail = .upper protocol offset ∧ content p.header.src p.header.dst p.header.hopLimit.toNat protocol p.body
  f.tos = 0 ∧ match call with
    | .join4 g => v4 (Igmp2JoinReport g.bv)
    | .leave4 g => v4 (Igmp2LeaveMessage g.bv)
    | .join6 g => v6 fun source target => Mld2JoinReport source target g.bv
    | .leave6 g => v6 fun source target => Mld2LeaveReport source target g.bv

/-- The group tables after a call, on a link of `mtu` octets, with the reports `due` before it. An IPv6 group is joined only on a link
that carries IPv6: "IPv6 requires that every link in the Internet have an MTU of 1280 octets or
greater" (RFC 8200 5). -/
def GroupTables (mtu : Usize) (due : List MulticastCall) (old4 : List U32) (old6 : List U128) (ok : Bool) (new4 : List U32)
    (new6 : List U128) : MulticastCall → Prop
  | .join6 group =>
      GroupJoin (1280 ≤ mtu.val ∧ mldReportableGroup group.bv) group 8 (leaving6 due) old6 ok new6 ∧ new4 = old4
  | call => call.Tables mtu due old4 old6 ok new4 new6

/-- The report of `call`, the first still due, leaves (`sent`), or the link refuses it: made now, from an address the host may send
from and to a first hop of its path. It waits for no place in the ring of owed messages. -/
def GroupReported (c₀ : Config) (pick : RoutePick) (st : IpHost) (now : Nat) (call : MulticastCall) (f : StackBoundary.Frame)
    (sent : Bool) (st' : IpHost) : Prop :=
  now = st.clock ∧ ∃ rest added, st.due = call :: rest ∧ GroupMessage c₀ st call f ∧ st.SourceKept c₀ pick st.clock f ∧
    st.FirstHopAt c₀ pick st.clock (frameKey f) f.nextHop ∧ (sent = true → f.bytes.length ≤ c₀.mtu.val) ∧
    Recorded4 c₀ st now f sent added ∧
    st' = { st with
      due := rest
      q := { st.q with
        sent4 := st.q.sent4 ++ added
        sent6 := if sent && (frameKey f).ipv6 then st.q.sent6 ++ [(source6 f.bytes, destination6 f.bytes)]
          else st.q.sent6 } }

/-- What each call does. -/
def IpCallStep (c₀ : Config) (pick : RoutePick) (st : IpHost) : IpCallEv → IpHost → Prop
  | .configure now asked, st' =>
      MayHold4 asked.addrs4 ∧ MayHold6 asked.addrs6 ∧
      ∃ st₁, ClockMoved c₀ pick st now st₁ ∧ Configured c₀ pick st₁ asked st'
  | .configureRefused asked, st' => ¬ (MayHold4 asked.addrs4 ∧ MayHold6 asked.addrs6) ∧ st' = st
  | .anyIp now on, st' =>
      ∃ st₁ owed picked, ClockMoved c₀ pick st now st₁ ∧
        RecheckedAll c₀ pick { st₁ with anyIp := on } (fun _ => true) st₁.q.owed st₁.picked owed picked ∧
        st' = { st₁ with anyIp := on, picked, q := { st₁.q with owed } }
  | .loopback on, st' => st' = { st with q := { st.q with loopback := on } }
  | .group call ok, st' =>
      ∃ groups4 groups6, GroupTables c₀.mtu st.due st.groups4 st.groups6 ok groups4 groups6 call ∧
        st' = { st with groups4, groups6, due := if ok then call.reportedLast st.due else st.due }
  | .timeout ms ok, st' =>
      (ok = true ↔ ms.val ≠ 0 ∧ ms.val ≤ (2 ^ 64 - 1) / 2) ∧
        st' = if ok then { st with timeout4 := ms, q := { st.q with timeout4 := ms.val } } else st
  | .acquiring on, st' => st' = { st with q := { st.q with acquiring4 := on } }

/-- Every call is shown, and so is its answer or return. -/
theorem ipCall_shown (ev : IpCallEv) : (∃ call, ev.above = [call]) ∧ ∃ answer, ev.up = [answer] := by
  cases ev with
  | timeout ms ok => cases ok <;> exact ⟨⟨_, rfl⟩, _, rfl⟩
  | _ => exact ⟨⟨_, rfl⟩, _, rfl⟩

/-- A configure is never both taken and refused. -/
theorem configure_one_answer {c₀ : Config} {pick : RoutePick} {st a b : IpHost} {now : Nat} {asked : IpAsked}
    (taken : IpCallStep c₀ pick st (.configure now asked) a) (refused : IpCallStep c₀ pick st (.configureRefused asked) b) :
    False := refused.1 ⟨taken.1, taken.2.1⟩

end IpLayerAcceptance.Runs
