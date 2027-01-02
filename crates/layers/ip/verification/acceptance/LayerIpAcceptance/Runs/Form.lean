import LayerIpAcceptance.Runs.Arrive6
import LayerIpAcceptance.Runs.Ends4
import LayerIpAcceptance.Runs.Settings
import RfcFormIpHostDraws4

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
  /-- The first report of a group still due left. -/
  | reportLeft (now : Nat) (call : MulticastCall) (f : StackBoundary.Frame)
  /-- The link refused it for good. -/
  | reportUnsent (call : MulticastCall) (f : StackBoundary.Frame) (why : StackBoundary.SendRefusal)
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
    ⟨[], [], none, none⟩, none, false, 0, 0, False⟩ ipChoices

def Event.below : Event → List Whole.Below
  | .host ev | .reported ev => seen.below ev
  | .redirect none p link .. => [.input (.ipv4 p link)]
  | .leftUnsent _ why | .reportUnsent _ _ why => [.unsent why]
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
  | .left _ f | .reportLeft _ _ f => [.frame f]
  | .leftUnsent f _ | .reportUnsent _ f _ => [.request f.nextHop f.bytes.length f.tos]
  | _ => []

def Event.time : Event → Option Nat
  | .clock now | .left now _ | .reportLeft now _ _ | .ends4 now .. => some now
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
        Told6 (st.hostFor c₀ pick st.clock ev k) st.q (st.HasHop c₀ pick { k with tos := 0 }) ev)) ∨
    (st.OnTime ev ∧ ∃ k q', ev.path = some k ∧ Mended6 (st.hostFor c₀ pick st.clock ev k) st.q ev q' ∧
      st' = { st with q := { q' with paths := { q'.paths with routes := st.q.paths.routes } } }))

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

/-- An error about the datagram `p` that a transport handed back is due: one may be sent, and its path has a first hop. Not said:
that it fits the link and that the limit on the rate of errors lets it go, for the host looks for room before both. -/
def ErrorDue (c₀ : Config) (pick : RoutePick) (st : IpHost) (p : List UInt8) (link : StackBoundary.LinkCast) (why : HandBack) : Prop :=
  let hopTo := fun k => ∃ hop, st.FirstHopAt c₀ pick st.clock k hop
  (¬ NoErrorAbout4 (st.hostFor c₀ pick st.clock (.handBack4 st.clock p link why []) (answerPath4 p)) p link ∧
      hopTo ⟨false, destination4 p, source4 p, 0⟩) ∨
    (¬ NoErrorAbout6 (st.hostFor c₀ pick st.clock (.handBack6 st.clock p link why none) (answerPath6 p)) (st.hostConfig c₀) p link ∧
      hopTo ⟨true, destination6 p, source6 p, 0⟩)

/-- What the host loses when its memory refuses the octets for one message: that message, and nothing else (`Whole.Loses`). Each
event has the request `no` that was refused, one the host may make for that message, and the memory's own record has the same requests
(`StackAcceptance.IpRuns.Beside.refused`).
* The answer to a packet of those that may be left untaken with a full ring, or an error that is due: nothing changes.
* The answer to a reassembled datagram: it is let go as with a full ring.
* The Time Exceeded of a reassembly past its deadline whose first fragment came: only behind as many messages as there are
  `slots`, for whose octets every message about a packet leaves room. -/
def Loses (asked : Clauses) (c₀ : Config) (pick : RoutePick) (st : IpHost) (no : Machines.Storage.Refusal) :
    Whole.Lost → IpHost → Prop
  | .answer b, st' => MayWait c₀ pick st b ∧ st.q.Asks (b.octets + 48) ∧ st.q.MayAsk (st.q.kept + (b.octets + 48)) no ∧
      st' = { st with q := { st.q with refused := st.q.refused ++ [no] } }
  | .handedBack now p link why, st' =>
      now = st.clock ∧ ErrorDue c₀ pick st p link why ∧ st.q.Asks (longestError p) ∧
        st.q.MayAsk (st.q.kept + longestError p) no ∧ st' = { st with q := { st.q with refused := st.q.refused ++ [no] } }
  | .completed k, st' =>
      let after := { st' with q := { st'.q with ring := st.q.full.ring, refused := st.q.refused } }
      (∃ ev, (ev = .dropReasm4 k ∨ ev = .dropReasm6 k) ∧ PathStep asked c₀ pick { st with q := st.q.full } ev after) ∧
        (∃ r n z, (k, r) ∈ st.q.reasm ∧ Finished r n z ∧ st.q.Asks (z.header.length + n + 48) ∧
          st.q.MayAsk (st.q.kept + (z.header.length + n + 48)) no) ∧
        st'.q.ring = st.q.ring ∧ st'.q.refused = st.q.refused ++ [no]
  | .ended now k, st' =>
      now = st.clock ∧ st.q.slots ≤ st.q.messages ∧
        (∃ r z, (k, r) ∈ st.q.reasm ∧ r.deadline ≤ now ∧ (¬ ∃ n z, Finished r n z) ∧ r.zero = some z ∧ r.abandoned = false ∧
          st.q.MayAsk (z.invoking.length + 48) no) ∧
        st' = { st with q := { released st.q k with refused := st.q.refused ++ [no] } }

/-- The rule of each event. -/
def Step (asked : Clauses) (c₀ : Config) (pick : RoutePick) (st : IpHost) : Event → IpHost → Prop
  | .clock now, st' => ClockMoved c₀ pick st now st'
  | .host (.refused lost no), st' => Loses asked c₀ pick st no lost st'
  | .host ev, st' => PathStep asked c₀ pick st ev st' ∨ OtherStep c₀ st ev st'
  | .redirect k p link path gateway, st' =>
      RedirectNames p path gateway ∧ SourceRouteAllowed4 ipChoices p ∧ (∀ key, k = some key → Completed4 c₀ st key p link) ∧
      ∃ st₁, RedirectTook c₀ pick st p link path gateway st₁ ∧ st' = st₁.withoutReasm k
  | .left now f, st' => Leaves c₀ pick st now f true st'
  | .leftUnsent f _, st' => Leaves c₀ pick st st.clock f false st'
  | .reportLeft now call f, st' => GroupReported c₀ pick st now call f true st'
  | .reportUnsent call f _, st' => GroupReported c₀ pick st st.clock call f false st'
  | .ends4 now k owe, st' => ReassemblyEnds4 c₀ pick st now k owe st'
  | .reported ev, st' => LinkReported c₀ pick st ev st'
  | .sizes6 destination mmsR mmsS, st' => st' = st ∧ Sizes6 c₀ st destination mmsR mmsS
  | .called ev, st' => IpCallStep c₀ pick st ev st'

/-- The IPv4 Identifications the host drew, after the step from `st` by the event to `st'` (`Draws4`): a datagram a transport sends
and the report of a group draw one as they leave, a message as it becomes owed, whether it leaves later or not. Each message still owed keeps the place it
drew at, to whatever hop it goes. The record reads the step alone: no part of it is chosen. -/
noncomputable def IpHost.draws4 (c₀ : Config) (pick : RoutePick) (st : IpHost) (ev : Event) (st' : IpHost) (a : Draws4) : Draws4 :=
  let kept (stays : Bool → StackBoundary.Frame → Prop) : Draws4 := { a with waiting := eachWaiting stays st.q.owed a.waiting }
  let onTime := st.SourceKept c₀ pick st'.clock
  let goes := fun begun f => st'.SourceKept c₀ pick st'.clock f ∧ ∃ hop, OwedHop (st'.hostConfig c₀)
      (st'.FirstHopAt c₀ pick st'.clock (frameKey f)) begun f hop
  match ev with
  | .clock _ => kept fun _ => onTime
  | .host ev => a.next (st.hosts c₀) ipChoices st.q ev st'.q
  | .left .. => a.out (st'.q.sent4.drop st.q.sent4.length)
  | .reportLeft .. => a.send (st'.q.sent4.drop st.q.sent4.length)
  | .leftUnsent .. => { a with waiting := a.waiting.drop (st.q.owed.length - st'.q.owed.length) }
  | .ends4 _ _ owe => a.owe ipChoices owe
  | .reported ev => kept fun begun f => (∃ six, ReportedSix st.q.six ev six) → (frameKey f).ipv6 = true → goes begun f
  | .called (.configure ..) | .called (.anyIp ..) => kept fun begun f => onTime f ∧ goes begun f
  | .redirect .. | .reportUnsent .. | .sizes6 .. | .called _ => a

/-- A step of the host with its record of draws, which keeps what this host keeps of RFC 6864 4.3: an Identification repeats only
once its counter went around (`countedIds4`; see the section on counter wrap in `rfc/ip/DEVIATIONS.md`). -/
def StepDraws4 (asked : Clauses) (c₀ : Config) (pick : RoutePick) : IpHost × Draws4 → Event → IpHost × Draws4 → Prop
  | (st, a), ev, (st', a') => Step asked c₀ pick st ev st' ∧ a' = st.draws4 c₀ pick ev st' a ∧ countedIds4 c₀ a'.drawn a'.sent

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
  st.anyIp = c₀.any_ip ∧ st.groups4 = [] ∧ st.groups6 = [] ∧ st.due = [] ∧ st.timeout4 = c₀.reassembly_timeout_ms ∧
    st.gateway4 = c₀.gateway4 ∧ st.addrs4 = [] ∧ st.routes4 = [] ∧ st.default4 = 0 ∧ st.routes6 = [] ∧ st.default6 = 0 ∧ st.clock = 0 ∧ st.errors4 = [] ∧
    st.picked = [] ∧ Whole.State.Initial st.q ∧ (st.hosts c₀).Start st.q ∧
    st.q.six = ⟨[], [], IpLayerSend.routerOf c₀.gateway6, none⟩

/-- The host the stack makes has drawn no Identification. -/
def StartsDraws4 (c₀ : Config) (room : Room) : IpHost × Draws4 → Prop
  | (st, a) => Starts c₀ room st ∧ a = {}

/-- The states a log of the host leads to. -/
def Reaches (asked : Clauses) (c₀ : Config) (room : Room) (pick : RoutePick) (log : List Event) (st : IpHost) : Prop :=
  ∃ a, Rfc.Runs (StartsDraws4 c₀ room) (StepDraws4 asked c₀ pick) log (st, a)

/-- No timed event happened while a reassembly was past its deadline. -/
def OnDeadline (asked : Clauses) (c₀ : Config) (room : Room) (pick : RoutePick) (log : List Event) : Prop :=
  ∀ pre e post st t, log = pre ++ e :: post → Reaches asked c₀ room pick pre st → e.time = some t → ¬ st.q.Overdue t

/-- The RFC rules of the running IP host, with the clauses `asked`. An arrival brings a clock, and the shared
form reads `controlOnly` before that clock is in the log, so it is read at a host whose clock moved on. -/
def rules (asked : Clauses) (c₀ : Config) (room : Room) (pick : RoutePick) : Rfc Event Whole.Below IpAnswer IpCall Whole.Down :=
  let base := Rfc.ofSteps (StartsDraws4 c₀ room) (StepDraws4 asked c₀ pick) (fun (st, _) => st.q.owed = [] ∧ st.due = [] ∧ st.q.reasm = [] ∧ st.q.held = none)
    Event.below Event.above Event.up Event.down Event.time
  { base with
    Finished := fun log => base.Finished log ∧ OnDeadline asked c₀ room pick log
    controlOnly := fun log b => ∀ st, Reaches asked c₀ room pick log st → ∃ now st₁, ClockMoved c₀ pick st now st₁ ∧
      if asked.untaken then MayWait c₀ pick st₁ b else st₁.ControlOnlyAt c₀ st₁.clock b }

end IpLayerAcceptance.Runs
