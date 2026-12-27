import LayerIpAcceptance.Runs.Arrive6
import LayerIpAcceptance.Runs.Ends4
import LayerIpAcceptance.Runs.Settings

/-! The RFC rules of the running IP host in the form every layer meets (`Machines.Rfc`): its events,
what each shows at the four sides, the state after each, and the logs with nothing left to do.

A static route, an address only taken in, a joined group and a changed address are the host's from
the call that made them on, and every event reads the host as it is at that event. The host a step
sees is a function of the state and of the path the event is about (`IpHost.hostFor`): no event
brings a route, a router or an address of its own choice. -/

open Aeneas Aeneas.Std
open fictionet_core fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
set_option autoImplicit false

namespace IpLayerAcceptance.Runs

/-- The clauses a hole asks for beyond the host's calls, its routes and its addresses. Each is one
hole of its own; with all of them the rules are complete. -/
structure Clauses where
  /-- Silence about an IPv6 packet has a reason (`Told6`). -/
  silence6 : Bool := false
  /-- An ICMPv6 error is owed unless there is a reason for silence (`Due6`). -/
  due6 : Bool := false
  /-- Only an Echo Request, or a packet that asks for an error, may be left untaken (`MayWait`). -/
  untaken : Bool := false
  /-- The error for a datagram a transport handed back is owed unless there is a reason
  (`HandedBack`). -/
  handedBack : Bool := false

def Clauses.all : Clauses := ⟨true, true, true, true⟩

/-- An event of the running IP host. -/
inductive Event where
  /-- A call gave IP the clock `now`. -/
  | clock (now : Nat)
  /-- An event of `Whole.Step`. -/
  | host (ev : Whole.Ev)
  /-- A Redirect came in the datagram `p`, whole or as the reassembly `k`, naming `gateway` for the
  path `path`. -/
  | redirect (k : Option Key) (p : List UInt8) (link : StackBoundary.LinkCast) (path : PathKey)
      (gateway : List UInt8)
  /-- The first message owed left. -/
  | left (now : Nat) (f : StackBoundary.Frame)
  /-- The link refused it for good. -/
  | leftUnsent (f : StackBoundary.Frame) (why : StackBoundary.SendRefusal)
  /-- An IPv4 reassembly ended at its deadline. -/
  | ends4 (now : Nat) (k : Key) (owe : List StackBoundary.Frame)
  /-- The link reported an address or its parameters. -/
  | reported (ev : Whole.Ev)
  /-- A transport asked for the sizes to an IPv6 destination (RFC 1122 3.4 GET_MAXSIZES). -/
  | sizes6 (destination : List UInt8) (mmsR mmsS : Nat)
  /-- A call of the user. -/
  | called (ev : IpCallEv)

/-- What `Whole.Ev` shows at each side: the same for every host. -/
def seen : Rfc Whole.Ev Whole.Below Whole.Up Whole.FromTransport Whole.Down :=
  Whole.whole ⟨fun _ _ _ _ _ => RfcFormIpReading.ipHostAt 0#u8 0#usize [] [] [] [] none none false 0,
    ⟨[], [], none, none⟩, none, false, 0, 0⟩ ipChoices

def Event.below : Event → List Whole.Below
  | .host ev | .reported ev => seen.below ev
  | .redirect none p link .. => [.input (.ipv4 p link)]
  | .leftUnsent _ why => [.unsent why]
  | _ => []

def Event.above : Event → List IpCall
  | .host ev => (seen.above ev).map .transport
  | .sizes6 destination .. => [.transport (.maxSizes ⟨true, [], destination, 0⟩)]
  | .called ev => ev.above
  | _ => []

def Event.up : Event → List IpAnswer
  | .host ev => (seen.up ev).map .up
  | .sizes6 _ mmsR mmsS => [.up (.maxSizes mmsR mmsS)]
  | .called ev => ev.up
  | _ => []

def Event.down : Event → List Whole.Down
  | .host ev => seen.down ev
  | .left _ f => [.frame f]
  | .leftUnsent f _ => [.request f.nextHop f.bytes.length f.tos]
  | _ => []

def Event.time : Event → Option Nat
  | .clock now | .left now _ | .ends4 now .. => some now
  | .host ev => seen.time ev
  | .called ev => ev.time
  | _ => none

/-- `p` carries a Redirect that reads (RFC 792, RFC 1122 3.2.2.2): it names `gateway` for the path of
the datagram it quotes. -/
def RedirectNames (p : List UInt8) (path : PathKey) (gateway : List UInt8) : Prop :=
  ∃ d code g quote, ipv4Meaning p false ipChoices.timestampOption = some d ∧
    FictionetSpec.Ip.v4Protocol p = 1 ∧ (∀ e, ¬ FictionetSpec.Ip.Icmp4HasError d.payload e) ∧
    icmp4Meaning d.payload = some (.redirect code g quote) ∧ code.toNat ≤ 3 ∧ quotedProtocol quote ≠ none ∧
    path = ⟨false, source4 quote, natBytes 4 (v4Dst quote), FictionetSpec.Ip.v4Tos quote⟩ ∧ gateway = natBytes 4 g.toNat

/-- The datagram the event answers as an ICMPv4 message is a Redirect: `Event.redirect` has the rule. -/
def IsRedirect : Whole.Ev → Prop
  | .icmp4 _ p .. | .completeReasmIcmp4 _ _ p .. => ∃ path gateway, RedirectNames p path gateway
  | _ => False

/-- The IPv4 reassembly `k` is complete and `p` is the datagram it makes, whose first fragment came
in a frame `link` (as `Whole.Step`'s `.completeReasm4`). -/
def Completed4 (c₀ : Config) (st : IpHost) (k : Key) (p : List UInt8) (link : StackBoundary.LinkCast) : Prop :=
  ∃ r n z body code, (k, r) ∈ st.q.reasm ∧ (∃ s d pr i, k = .v4 s d pr i) ∧ Finished r n z ∧
    FitsReassembly4 (st.hostConfig c₀) st.q.reassembly_data4 z.header.length n ∧ Reassembles r.fragments n body ∧
    ReassemblyEcn r.fragments code ∧ p = reassembledEcn4 z.header n code ++ body ∧ (link != .unicast) = z.linkGroup

/-- `st` without the reassembly the Redirect came as, if it did. -/
def IpHost.withoutReasm (st : IpHost) : Option Key → IpHost
  | none => st
  | some k => { st with q := released st.q k }

/-- The path `k` has a first hop now. -/
def IpHost.HasHop (c₀ : Config) (pick : RoutePick) (st : IpHost) (k : PathKey) : Prop :=
  ∃ hop, st.FirstHopAt c₀ pick st.clock k hop

/-- The longest packet that may leave on the IPv6 path `k` (RFC 8201 5.4). -/
def IpHost.longest6 (c₀ : Config) (st : IpHost) (k : PathKey) : Nat :=
  let cfg := st.q.cfg6 (st.hostConfig c₀)
  min cfg.mtu6 (st.q.paths.sendLimit cfg k)

/-- The routes of the cache after the event: a SEND on another path may take the place of the
Redirect kept (`routesAfterSend`); nothing else changes it but a Redirect and a configure. -/
def IpHost.routesAfter (st : IpHost) : Whole.Ev → List RouteEntry
  | .send4 _ _ req _ _ .sent => st.routesAfterSend (sendKey req)
  | _ => st.q.paths.routes

/-- An event about a path, with the clauses `asked`: `EventStep` for the host on that path, or one of
the events of `Mended6`, which owe nothing. -/
def PathStep (asked : Clauses) (c₀ : Config) (pick : RoutePick) (st : IpHost) (ev : Whole.Ev) (st' : IpHost) : Prop :=
  ¬ IsRedirect ev ∧ (∀ now k owe, ev ≠ .expireReasm4 now k owe) ∧ (asked.due6 = true → Due6 c₀ pick st ev) ∧
  ((EventStep c₀ pick st ev (st.routesAfter ev) st' ∧
      (asked.handedBack = true → ∃ errors4, HandedBack c₀ pick st ev errors4 ∧ st'.errors4 = errors4) ∧
      (asked.silence6 = true → ∀ k, ev.path = some k →
        Told6 (st.hostFor c₀ pick st.clock ev k) st.q (st.HasHop c₀ pick { k with tos := 0 })
          (st.longest6 c₀ { k with tos := 0 }) ev)) ∨
    (st.OnTime ev ∧ ∃ k q', ev.path = some k ∧ Mended6 (st.hostFor c₀ pick st.clock ev k) st.q ev q' ∧
      st' = { st with q := { q' with paths := { q'.paths with routes := st.q.paths.routes } } }))

/-- The rule of each event. -/
def Step (asked : Clauses) (c₀ : Config) (pick : RoutePick) (st : IpHost) : Event → IpHost → Prop
  | .clock now, st' => ClockMoved c₀ pick st now st'
  | .host ev, st' => PathStep asked c₀ pick st ev st' ∨ OtherStep c₀ st ev st'
  | .redirect k p link path gateway, st' =>
      RedirectNames p path gateway ∧ SourceRouteAllowed4 ipChoices p ∧ (∀ key, k = some key → Completed4 c₀ st key p link) ∧
      ∃ st₁, RedirectTook c₀ pick st p link path gateway st₁ ∧ st' = st₁.withoutReasm k
  | .left now f, st' => Leaves c₀ pick st now f true st'
  | .leftUnsent f _, st' => Leaves c₀ pick st st.clock f false st'
  | .ends4 now k owe, st' => ReassemblyEnds4 c₀ pick st now k owe st'
  | .reported ev, st' => LinkReported c₀ pick st ev st'
  | .sizes6 destination mmsR mmsS, st' => st' = st ∧ Sizes6 c₀ st destination mmsR mmsS
  | .called ev, st' => IpCallStep c₀ pick st ev st'

/-- The packet may be left untaken while the ring of owed messages is full: it asks for one more
message. It is a whole Echo Request for the host, or an IPv6 packet with an error that is answered
(RFC 1122 3.2.2.6, RFC 4443 4.2; a full ring is the host's limit). Never a Packet Too Big, a
Destination Unreachable, a Redirect or a Neighbor Discovery message. -/
def MayWait (c₀ : Config) (pick : RoutePick) (st : IpHost) : Whole.Below → Prop
  | .input (.ipv4 p link) =>
      Accepted4 (st.hostOn c₀ pick st.clock (answerPath4 p)) p link ipChoices.timestampOption ∧
        ∃ d c id sq data, ipv4Meaning p false ipChoices.timestampOption = some d ∧
          FictionetSpec.Ip.v4Protocol p = 1 ∧ icmp4Meaning d.payload = some (.echo c id sq data)
  | .input (.ipv6 p _) =>
      let cfg := st.hostOn c₀ pick st.clock (answerPath6 p)
      EchoRequest6 cfg p ∨ ∃ e, Stops6 cfg p e
  | _ => False

/-- The memory a host is given: how many datagrams it reassembles at once, how many messages it keeps
owed, and the octets of data one reassembly holds. -/
structure Room where
  slots : Nat
  ring : Nat
  data : Nat

/-- The host the stack makes: the settings `c₀` and the memory `room`, no address, no route, no group. -/
def Starts (c₀ : Config) (room : Room) (st : IpHost) : Prop :=
  st.q.slots = room.slots ∧ st.q.ring = room.ring ∧ st.q.reassembly_data4 = some room.data ∧
    st.q.pmtu4.count = 61 ∧ st.q.pmtu6Slots = 61 ∧
  st.anyIp = c₀.any_ip ∧ st.groups4 = [] ∧ st.groups6 = [] ∧ st.timeout4 = c₀.reassembly_timeout_ms ∧
    st.gateway4 = c₀.gateway4 ∧ st.addrs4 = [] ∧ st.routes4 = [] ∧ st.default4 = 0 ∧ st.routes6 = [] ∧ st.default6 = 0 ∧ st.clock = 0 ∧ st.errors4 = [] ∧
    st.picked = [] ∧ Whole.State.Initial st.q ∧ (st.hosts c₀).Start st.q ∧
    st.q.six = ⟨[], [], IpLayerSend.routerOf c₀.gateway6, none⟩

/-- The states a log of the host leads to. -/
abbrev Reaches (asked : Clauses) (c₀ : Config) (room : Room) (pick : RoutePick) : List Event → IpHost → Prop :=
  Rfc.Runs (Starts c₀ room) (Step asked c₀ pick)

/-- No timed event happened while a reassembly was past its deadline. -/
def OnDeadline (asked : Clauses) (c₀ : Config) (room : Room) (pick : RoutePick) (log : List Event) : Prop :=
  ∀ pre e post st t, log = pre ++ e :: post → Reaches asked c₀ room pick pre st → e.time = some t → ¬ st.q.Overdue t

/-- The RFC rules of the running IP host, with the clauses `asked`. An arrival brings a clock, and the shared
form reads `controlOnly` before that clock is in the log, so it is read at a host whose clock moved on. -/
def rules (asked : Clauses) (c₀ : Config) (room : Room) (pick : RoutePick) : Rfc Event Whole.Below IpAnswer IpCall Whole.Down :=
  let base := Rfc.ofSteps (Starts c₀ room) (Step asked c₀ pick) (fun st => st.q.owed = [] ∧ st.q.reasm = [] ∧ st.q.held = none)
    Event.below Event.above Event.up Event.down Event.time
  { base with
    Finished := fun log => base.Finished log ∧ OnDeadline asked c₀ room pick log
    controlOnly := fun log b => ∀ st, Reaches asked c₀ room pick log st → ∃ now st₁, ClockMoved c₀ pick st now st₁ ∧
      if asked.untaken then MayWait c₀ pick st₁ b else st₁.ControlOnlyAt c₀ st₁.clock b }

end IpLayerAcceptance.Runs
