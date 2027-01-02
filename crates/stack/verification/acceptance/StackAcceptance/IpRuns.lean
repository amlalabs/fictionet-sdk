import LayerIpAcceptance.Runs.Form
import RfcFormIpReading
import RfcFormLinkReading
import StackAcceptance.IpCalls

/-! # What IP must do in the running stack

`Meets asked calls`: every IP the stack makes, whatever memory and MTU its user gives it, meets the RFC
rules of `LayerIpAcceptance/Runs` through the calls the stack makes: the layer's own
(`Machines.Calls.MeetsRfc`), and as API calls everything a user sets (`configure` with addresses, static
routes and gateways, `any_ip`, groups, the reassembly timeout, loopback) and a transport asks. The
theorem to prove is `Meets {} shipped`. A hole of its own adds its clause to `asked`.

**Nothing in the tree proves `Meets` or `MeetsRules`.** They are a goal. What is proved of the stack is
`StackAccept.ProgramMeetsRfc`, over the rules of IP it names itself.

Beside the shared form:
* `Reads`: what the stack reads of IP is what the rules' host has.
* `waits`: which SEND may be told to wait.
* `header`: the answer of `header_for` is the layer's `header`.
* `clock`, `waits`, `progress`: `path_mtu_clock`, `deferred_for` and `lower_progress`, which the stack calls and the
  shared form does not have. They keep `Rel`, and bring at most the clock.

Not said here: that `Stack.configure` returns (its link part is the stack's own hole); it is said what
it did to IP when it does. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open _root_.Link.Calls (placesOf)
open fictionet_core fictionet_layer_ip fictionet_stack
open FictionetSpec.Ip FictionetSpec.Ip.Host
open IpLayerWire IpLayerHost IpLayerTop
open Machines Machines.Calls
open IpLayerAcceptance.Runs

set_option autoImplicit false

namespace StackAcceptance.IpRuns

/-- A call of the user or of a transport. -/
inductive Asks where
  | configure (addrs4 : Array Cidr4 8#usize) (n4 : Usize) (addrs6 : Array Cidr6 8#usize) (n6 : Usize) (routing : given.Routing)
  | group (call : MulticastCall)
  | anyIp (on : Bool)
  | loopback (on : Bool)
  | timeout (ms : U64)
  | acquiring (on : Bool)
  | sizes4 (path : U32 × U32 × U8)
  | sizes6 (destination : U128)
  | pathTooBig (lesson : fictionet_interface_datagrams.TooBig)

inductive Answers where
  | done (ok : Bool)
  | timed (ok : Bool)
  | sizes (receive send : U32)
  | returned
  | pathTaken

/-- The calls of `Asks`, by the functions of `calls`. -/
def Calls.api {im : IpMemory} (calls : Calls im) : Api (IpState im) Asks Answers where
  call ip now
    | .configure addrs4 n4 addrs6 n6 routing => do
        let (did, ip) ← calls.configure ip now addrs4 n4 addrs6 n6 routing
        ok (.done did, ip)
    | .group call => do let (did, ip) ← calls.group ip call; ok (.done did, ip)
    | .anyIp on => do let ip ← calls.setAnyIp ip now on; ok (.returned, ip)
    | .loopback on => do let ip ← calls.setLoopback ip on; ok (.returned, ip)
    | .timeout ms => do let (did, ip) ← calls.setTimeout ip ms; ok (.timed did, ip)
    | .acquiring on => do let ip ← calls.setAcquiring ip on; ok (.returned, ip)
    | .sizes4 path => do let (receive, send) ← calls.sizes4 ip now path; ok (.sizes receive send, ip)
    | .sizes6 destination => do let (receive, send) ← calls.sizes6 ip destination; ok (.sizes receive send, ip)
    | .pathTooBig lesson => do let ip ← calls.pathTooBig ip now lesson; ok (.pathTaken, ip)

/-- What a configure asks for: the first `n` of each list, at most eight. -/
def askedOf (addrs4 : Array Cidr4 8#usize) (n4 : Usize) (addrs6 : Array Cidr6 8#usize) (n6 : Usize)
    (routing : given.Routing) : IpAsked where
  addrs4 := addrs4.val.take n4.val
  addrs6 := addrs6.val.take n6.val
  routes4 := routing.routes4.val.take routing.routes4_len.val
  routes6 := routing.routes6.val.take routing.routes6_len.val
  gateway4 := routing.gateway4
  gateway6 := routing.gateway6

/-- A call as the rules read it. -/
def readAsk : Asks → IpLayerAcceptance.Runs.IpCall
  | .configure addrs4 n4 addrs6 n6 routing => .configure (askedOf addrs4 n4 addrs6 n6 routing)
  | .group call => .group call
  | .anyIp on => .transport (.setAnyIp on)
  | .loopback on => .transport (.setLoopback on)
  | .timeout ms => .transport (.setReassemblyTimeout ms.val)
  | .acquiring on => .transport (.setAcquiring4 on)
  | .sizes4 (source, destination, tos) => .transport (.maxSizes ⟨false, natBytes 4 source.val, natBytes 4 destination.val, tos.val⟩)
  | .sizes6 destination => .transport (.maxSizes ⟨true, [], natBytes 16 destination.val, 0⟩)
  | .pathTooBig lesson => .transport (.pathTooBig (RfcFormIpReading.ipReportOf lesson))

/-- An answer stands for the one the rules give. -/
def readAnswer : Answers → IpLayerAcceptance.Runs.IpAnswer → Prop
  | .done did, .configured ok | .done did, .grouped ok => did = ok
  | .timed did, .returned => did = true
  | .timed did, .up .timeoutRefused => did = false
  | .sizes receive send, .up (.maxSizes mmsR mmsS) => receive.val = mmsR ∧ send.val = mmsS
  | .returned, .returned => True
  | .pathTaken, .up .pathTaken => True
  | _, _ => False

/-- What crosses IP, read as the rules': packets, SENDs and refusals as `ipReading` has them. -/
noncomputable def reading : Reading Whole.Below IpLayerAcceptance.Runs.IpAnswer IpLayerAcceptance.Runs.IpCall Whole.Down
    (Took (fictionet_interface_packets.ToIp (Slice U8)) fictionet_interface_datagrams.SendRefusal)
    (Told Upward Answers fictionet_interface_datagrams.SendRefusal)
    (Asked (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)
      (layer.PairRefusal Upward (fictionet_interface_datagrams.PortUnreachable (fictionet_interface_datagrams.Datagram (Slice U8)))) Asks)
    (Item (fictionet_interface_packets.Frame U32) fictionet_interface_packets.Taken) where
  below := RfcFormIpReading.ipReading.below
  above := fun _ asked => match asked with
    | .call call => readAsk call
    | .unit send octets => .transport (RfcFormIpReading.ipReading.above [] (.unit send octets))
    | .request send => .transport (RfcFormIpReading.ipReading.above [] (.request send))
    | .refusal why => .transport (RfcFormIpReading.ipReading.above [] (.refusal why))
  up := fun told answer => match told, answer with
    | .answer a, answer => readAnswer a answer
    | .record x, .up u => RfcFormIpReading.ipReading.up (.record x) u
    | .never why, .up u => RfcFormIpReading.ipReading.up (.never why) u
    | _, _ => False
  down := RfcFormIpReading.ipReading.down
  released := some (.transport .releaseHeld)

/-- The link tells IP of an IPv6 address or of its parameters only on a link that carries IPv6 (RFC 8200 5). -/
def SixOnly (mtu : Usize) : fictionet_interface_packets.ToIp (Slice U8) → Prop
  | .Parameters _ | .Address _ => 1280 ≤ mtu.val
  | _ => True

/-- What the stack reads of `ip` is what the host `st` has. -/
structure Reads {im : IpMemory} (calls : Calls im) (c₀ : Config) (ip : IpState im) (st : IpHost) : Prop where
  holds4 : ∀ a, calls.holds4 ip a = ok (decide (a ∈ st.addrs4.map (·.address)))
  holds6 : ∀ a, calls.holds6 ip a = ok (decide (natBytes 16 a.val ∈ st.q.six.held.map Prod.fst))
  hasGroup4 : ∀ g, calls.hasGroup4 ip g = ok (decide (g ∈ st.groups4))
  hasGroup6 : ∀ g, calls.hasGroup6 ip g = ok (decide (g ∈ st.groups6))
  anyIp : calls.anyIp ip = ok st.anyIp
  timeout : calls.timeout ip = ok st.timeout4
  mtu : calls.mtu ip = ok c₀.mtu

/-- The SEND `send` may be told to wait: an IPv6 packet from an address the host does not hold yet (RFC 4862 5.4). No IPv4
datagram waits. -/
def MayBeToldLater (st : IpHost) (send : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading) : Prop :=
  ∃ d, send.destination = .V6 d ∧ RfcFormIpReading.ipAddrOf send.source ∉ st.q.six.held.map Prod.fst

/-- The request that the memory refused, where the event is the loss of a message (`Whole.Lost`). -/
def refusalOf : Event → Option Machines.Storage.Refusal
  | .host ev => ev.refusal
  | _ => none

/-- What IP does beside the shared form, in every state `Rel` has. Its memory had refused the requests `before` when it was made. -/
structure Beside {im : IpMemory} (calls : Calls im) (asked : Clauses) (c₀ : Config) (room : Room) (pick : RoutePick)
    (before : List Machines.Storage.Refusal)
    (Rel : IpState im → List Event → List (Ev (fictionet_interface_packets.ToIp (Slice U8)) Upward
      (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)
      (layer.PairRefusal Upward (fictionet_interface_datagrams.PortUnreachable (fictionet_interface_datagrams.Datagram (Slice U8))))
      (fictionet_interface_packets.Frame U32) fictionet_interface_packets.Taken Asks Answers
      fictionet_interface_datagrams.SendRefusal) → Prop) : Prop where
  reads : ∀ {ip log crossed}, Rel ip log crossed → ∃ st, Reaches asked c₀ room pick log st ∧ Reads calls c₀ ip st ∧
    ∀ send after, calls.takes.LayerInst.header ip send = ok (.Later, after) → MayBeToldLater st send
  /-- The requests of the messages lost are the ones that the memory of this ring refused, in order, if it keeps a record of them (one
  is read, any there is: `Machines.Storage.Reaches.same_gain`), and there is none in a memory that never grows. -/
  refused : im.Recorded → ∀ {ip log crossed}, Rel ip log crossed → im.refused ip = before ++ log.filterMap refusalOf
  header : ∀ {ip log crossed} send, Rel ip log crossed → ∀ answer after,
    calls.takes.LayerInst.header ip send = ok (answer, after) → calls.headerFor ip send = ok answer
  /-- The clock a poll gives IP when it has nothing to do. -/
  clock : ∀ {ip log crossed} (now : U64), Rel ip log crossed → ∃ after es, calls.pathClock ip now = ok after ∧
    Rel after (log ++ es) crossed ∧ (rules asked c₀ room pick).At ((rules asked c₀ room pick).clock log now) es ∧
    OnTime (rules asked c₀ room pick) log es ((rules asked c₀ room pick).clock log now) ((rules asked c₀ room pick).clock log now)
  /-- The link will not take the message `prepare` offered until it did something, or until a time. -/
  waits : ∀ {ip log crossed} (now : U64) (retry : layer.Retry) hd offered, Rel ip log crossed →
    calls.takes.LayerInst.prepare ip now = ok (some hd, offered) →
    ∃ after es, calls.takes.LayerInst.deferred_for offered now retry = ok after ∧
      Rel after (log ++ es) (crossed ++ [.deferred (callTime now)]) ∧
      (rules asked c₀ room pick).At ((rules asked c₀ room pick).clock log now) es ∧
      OnTime (rules asked c₀ room pick) log es ((rules asked c₀ room pick).clock log now) ((rules asked c₀ room pick).clock log now)
  /-- The link did something: no event of IP. -/
  progress : ∀ {ip log crossed}, Rel ip log crossed →
    ∃ after, calls.takes.LayerInst.lower_progress ip = ok after ∧ Rel after log crossed

/-- A reassembly slot in the memory `arenas` holds a datagram of `data` octets after its header. -/
def Holds {im : IpMemory} (arenas : im.Arenas) (data : Usize) : Prop :=
  ∃ octets, im.reassemblyRef.as_ref arenas.reassembly = ok octets ∧
    memory.data_in (Slice.len octets) reasm.SLOTS = ok data

/-- The places for ICMP messages in the memory `arenas`. -/
def placesIn {im : IpMemory} (arenas : im.Arenas) : Nat := (placesOf im.messagesRef arenas.messages).length

/-- Slots for `data` octets are enough on a link of `mtu`, which an IPv4 datagram can fill (RFC 791 3.1, 65,535 octets):
for a datagram the link carries and for one of 576 octets (RFC 1122 3.3.2), whose shortest header has 20 octets, and
where IPv6 runs for one of 1500 (RFC 8200 5), whose header has 40. -/
def Enough (data mtu : Usize) : Prop :=
  mtu.val ≤ 65535 ∧ max mtu.val 576 ≤ data.val + 20 ∧ (1280 ≤ mtu.val → 1460 ≤ data.val)

/-- There are more places for ICMP messages than slots, no more of them than half of what a `usize` counts, and for each as many
octets as the Echo Reply to the longest datagram in a slot has with the IPv6 header. Octets that may grow are enough at first when
a Time Exceeded for each slot (at most 1280, RFC 4443 2.4 (c)) and four IPv4 errors of 576 fit; a `usize` counts all there may be. -/
def Answerable {im : IpMemory} (arenas : im.Arenas) (data : Usize) : Prop :=
  let first := (placesOf im.messageBytesRef arenas.message_bytes).length
  reasm.SLOTS.val < placesIn arenas ∧ placesIn arenas ≤ Usize.max / 2 ∧
    if im.grows then reasm.SLOTS.val * min (data.val + 40) 1280 + 4 * 576 ≤ first ∧ placesIn arenas * (data.val + 40) < Usize.max
    else placesIn arenas * (data.val + 40) ≤ first

/-- The MTU is one IP cannot take: shorter than any link's (RFC 791 3.2, 68 octets), or one for which the memory it was
given is not enough. -/
def NoSuchMtu {im : IpMemory} (arenas : im.Arenas) (mtu : Usize) : Prop :=
  mtu.val < 68 ∨ ∃ data, Holds arenas data ∧ ¬ (Enough data mtu ∧ Answerable arenas data)

/-- Every IP the calls make, on all memory, for every MTU and every key of the IPv4 Identifications, meets the rules with
the clauses `asked`. It keeps as many ICMP messages as the memory has places for, but for those that wait for the Time Exceeded
of the datagrams in reassembly. -/
def MeetsRules (asked : Clauses) {im : IpMemory} (calls : Calls im) : Prop :=
  ∃ pick : RoutePick, ∀ (arenas : im.Arenas) (mtu : Usize) (ipv4Ids : Array U8 32#usize),
    ∃ made, calls.new arenas mtu ipv4Ids = ok made ∧
    (made = none → NoSuchMtu arenas mtu) ∧
    ∀ (c₀ : Config) (data : Usize) ip, made = some ip → Config.new mtu = ok c₀ → Holds arenas data →
      -- A slot may hold more than the longest IPv4 datagram has: the longest IPv6 payload is 20 octets longer.
      let room : Room := ⟨reasm.SLOTS.val, placesIn arenas - reasm.SLOTS.val, data.val⟩
      Enough data mtu ∧ ∃ Rel, Rel ip [] [] ∧ Beside calls asked c₀ room pick (im.refused ip) Rel ∧
        MeetsRfc calls.takes calls.api (rules asked c₀ room pick) reading RfcFormIpReading.ipMaxPacketLen
          RfcFormIpReading.ipBack RfcFormIpReading.ipBackUp Rel (fun send n => n = send.payload.val)
          _root_.Link.Calls.linkSized true (some (SixOnly mtu)) (some fun rq => rq.options.len.val)

/-- **What IP must do in the running stack**, with the clauses `asked`, whatever memory the user gives it. -/
def Meets (asked : Clauses) (calls : ∀ im, Calls im) : Prop :=
  ∀ im : IpMemory, (∀ m : _root_.Link.Calls.LinkMemory, (calls im).AsStack m) ∧ MeetsRules asked (calls im)

end StackAcceptance.IpRuns
