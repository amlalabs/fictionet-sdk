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

Beside the shared form:
* `Reads`: what the stack reads of IP is what the rules' host has.
* `waits`: which SEND may be told to wait.
* `header`: the answer of `header_for` is the layer's `header`.
* `clock`, `waits`, `progress`: `path_mtu_clock`, `deferred_for` and `lower_progress`, which the stack calls and the
  shared form does not have. They keep `Rel`, and bring at most the clock.

Not said here: that `Stack.configure` returns (its link part is the stack's own hole); it is said what
it did to IP when it does. -/

open Aeneas Aeneas.Std Result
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
def Calls.api {R MB : Usize} (calls : Calls R MB) : Api (IpState R MB) Asks Answers where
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
def reading : Reading Whole.Below IpLayerAcceptance.Runs.IpAnswer IpLayerAcceptance.Runs.IpCall Whole.Down
    (Took (fictionet_interface_packets.ToIp (Slice U8)) fictionet_interface_datagrams.SendRefusal)
    (Told Upward Answers fictionet_interface_datagrams.SendRefusal)
    (Asked (fictionet_interface_datagrams.IpSend U32 Unit)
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
structure Reads {R MB : Usize} (calls : Calls R MB) (c₀ : Config) (ip : IpState R MB) (st : IpHost) : Prop where
  holds4 : ∀ a, calls.holds4 ip a = ok (decide (a ∈ st.addrs4.map (·.address)))
  holds6 : ∀ a, calls.holds6 ip a = ok (decide (natBytes 16 a.val ∈ st.q.six.held.map Prod.fst))
  hasGroup4 : ∀ g, calls.hasGroup4 ip g = ok (decide (g ∈ st.groups4))
  hasGroup6 : ∀ g, calls.hasGroup6 ip g = ok (decide (g ∈ st.groups6))
  anyIp : calls.anyIp ip = ok st.anyIp
  timeout : calls.timeout ip = ok st.timeout4
  mtu : calls.mtu ip = ok c₀.mtu

/-- The SEND `send` may be told to wait: an IPv6 packet from an address the host does not hold yet (RFC 4862 5.4). No IPv4
datagram waits. -/
def MayBeToldLater (st : IpHost) (send : fictionet_interface_datagrams.IpSend U32 Unit) : Prop :=
  ∃ d, send.destination = .V6 d ∧ RfcFormIpReading.ipAddrOf send.source ∉ st.q.six.held.map Prod.fst

/-- What IP does beside the shared form, in every state `Rel` has. -/
structure Beside {R MB : Usize} (calls : Calls R MB) (asked : Clauses) (c₀ : Config) (room : Room) (pick : RoutePick)
    (Rel : IpState R MB → List Event → List (Ev (fictionet_interface_packets.ToIp (Slice U8)) Upward
      (fictionet_interface_datagrams.IpSend U32 Unit)
      (layer.PairRefusal Upward (fictionet_interface_datagrams.PortUnreachable (fictionet_interface_datagrams.Datagram (Slice U8))))
      (fictionet_interface_packets.Frame U32) fictionet_interface_packets.Taken Asks Answers
      fictionet_interface_datagrams.SendRefusal) → Prop) : Prop where
  reads : ∀ {ip log crossed}, Rel ip log crossed → ∃ st, Reaches asked c₀ room pick log st ∧ Reads calls c₀ ip st ∧
    ∀ send after, calls.takes.LayerInst.header ip send = ok (.Later, after) → MayBeToldLater st send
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

/-- Memory whose longest IPv4 datagram has `most` octets is enough on a link of `mtu`: for a datagram the link carries and
for one of 576 octets (RFC 1122 3.3.2), and where IPv6 runs for one of 1500 (RFC 8200 5), whose header is 20 octets longer. -/
def Enough (most mtu : Usize) : Prop :=
  max mtu.val 576 ≤ most.val ∧ (1280 ≤ mtu.val → 1500 ≤ most.val + 20)

/-- The MTU is one IP cannot take: shorter than any link's (RFC 791 3.2, 68 octets), or one for which the memory it was
given is not enough. -/
def NoSuchMtu (R MB mtu : Usize) : Prop :=
  mtu.val < 68 ∨ ∃ most, arena_mtu R MB = ok most ∧ ¬ Enough most mtu

/-- Every IP the calls make, for every MTU and every key of the IPv4 Identifications, meets the rules with the clauses `asked`. -/
def MeetsRules (asked : Clauses) {R MB : Usize} (calls : Calls R MB) : Prop :=
  ∃ pick : RoutePick, ∀ (mtu : Usize) (ipv4Ids : Array U8 32#usize), ∃ made, calls.new mtu ipv4Ids = ok made ∧
    (made = none → NoSuchMtu R MB mtu) ∧
    ∀ (c₀ : Config) (most data messages : Usize) ip, made = some ip → Config.new mtu = ok c₀ → arena_mtu R MB = ok most →
      arena_data R MB = ok data → arena_messages R MB = ok messages →
      -- A slot may hold more than the longest IPv4 datagram has: the longest IPv6 payload is 20 octets longer.
      let room : Room := ⟨reasm.SLOTS.val, messages.val, data.val⟩
      Enough most mtu ∧ ∃ Rel, Rel ip [] [] ∧ Beside calls asked c₀ room pick Rel ∧
        MeetsRfc calls.takes calls.api (rules asked c₀ room pick) reading RfcFormIpReading.ipMaxPacketLen
          RfcFormIpReading.ipBack RfcFormIpReading.ipBackUp Rel (fun send n => n = send.payload.val)
          _root_.Link.Calls.linkSized true (some (SixOnly mtu))

/-- **What IP must do in the running stack**, with the clauses `asked`, whatever memory the user gives it. -/
def Meets (asked : Clauses) (calls : ∀ R MB, Calls R MB) : Prop :=
  ∀ R MB : Usize, (∀ m : _root_.Link.Calls.LinkMemory, (calls R MB).AsStack m) ∧ MeetsRules asked (calls R MB)

end StackAcceptance.IpRuns
