import DnsRoutes
import DnsProgress
import DnsReaderAdmission
import UdpEngineSpec
import TcpEngineSpec

/-!
Interface agreement between the DNS engine spec and its neighbors: the UDP
engine spec and the TCP engine spec below, and the callers above.

The three specs do not share Lean types for addresses and ports. DNS has
`Dns.Endpoint` (address octets as `UInt8`, port as `Fin (2^16)`), UDP has
`UdpSpec.Address` (octets as `Fin 256`) and `UdpSpec.Word`, TCP has
`TcpSpec.Address` (`UInt32`, `Fin (2^128)`) and `UInt16`. The conversions
here are the whole adapter between them. TCP's byte stream and DNS octets
are the same type, `List UInt8`.

Down, every output goes somewhere (`destination`, total on `Output`):
* `reachable_output_routed`: every output a reachable state emits has a
  destination: a UDP send, a TCP call (write, active open, close) or a
  caller's result. No emitted output is left without a taker.
* `udp_takes_send`: UDP has a step for every send, consuming it when it has
  room for a command and holding it off when it has not.
  `udp_send_answer` names UDP's answer.
* `tcp_takes_call`: TCP's host has a step for every call.

Up, every output of the layers below is handled (`fromUdp` and `tcpSignal`
are total on `UdpSpec.Delivery` and `TcpSpec.Effect`):
* `dns_accepts_datagram`: a datagram UDP delivers becomes one input the
  engine accepts while it has room. An ICMP report, a datagram from port
  0 and a datagram for an address the engine does not serve become no
  input (RFC 1035 section 7.3 leaves loss to the retransmission timer).
* `dns_accepts_tcp`: each TCP effect becomes inputs the engine accepts:
  a confirmed connection, the frames in received octets, a close, a failed
  open; the rest become none.

Above:
* `dns_accepts_call`: every caller input has a step.
* `lookup_outcome`: each lookup call begins, is answered at once with a
  failure, is answered busy, or names a handle already in use.
No Lean spec on this branch calls the DNS engine, so the callers' side of
that boundary has nothing to check against.
-/

namespace DnsLayers

open DnsEngine DnsEngine.Interface
open Dns (Bytes Endpoint Message)

private theorem ifPos {α : Type} {c : Prop} [Decidable c] (h : c) {a b : α} :
    (if c then a else b) = a := by simp [h]

private theorem ifNeg {α : Type} {c : Prop} [Decidable c] (h : ¬ c) {a b : α} :
    (if c then a else b) = b := by simp [h]

private theorem difPos {α : Type} {c : Prop} [Decidable c] (h : c) {t : c → α} {e : ¬ c → α} :
    dite c t e = t h := by simp [h]

private theorem difNeg {α : Type} {c : Prop} [Decidable c] (h : ¬ c) {t : c → α} {e : ¬ c → α} :
    dite c t e = e h := by simp [h]

/-! ## Octets, addresses and ports -/

/-- A DNS octet as a UDP octet. -/
def octet (b : UInt8) : UdpSpec.Octet := ⟨b.toNat, by have := b.toNat_lt; omega⟩

def octets (bs : Bytes) : List UdpSpec.Octet := bs.map octet

/-- UDP octets as DNS octets. -/
def bytes (os : List UdpSpec.Octet) : Bytes := os.map UdpSpec.toU

theorem toU_octet (b : UInt8) : UdpSpec.toU (octet b) = b := by
  rcases b with ⟨⟨f⟩⟩
  rfl

theorem octet_toU (o : UdpSpec.Octet) : octet (UdpSpec.toU o) = o := by
  rcases o with ⟨v, h⟩
  rfl

theorem bytes_octets (bs : Bytes) : bytes (octets bs) = bs := by
  simp only [bytes, octets, List.map_map]
  conv => rhs; rw [← List.map_id bs]
  exact List.map_congr_left fun b _ => toU_octet b

theorem octets_bytes (os : List UdpSpec.Octet) : octets (bytes os) = os := by
  simp only [bytes, octets, List.map_map]
  conv => rhs; rw [← List.map_id os]
  exact List.map_congr_left fun o _ => octet_toU o

theorem octets_length (bs : Bytes) : (octets bs).length = bs.length := List.length_map _

theorem bytes_length (os : List UdpSpec.Octet) : (bytes os).length = os.length :=
  List.length_map _

/-- DNS address octets as a UDP address: four octets are IPv4, sixteen IPv6. -/
def udpAddress (a : Bytes) : Option UdpSpec.Address :=
  if h : a.length = 4 then some (.v4 (octets a) ((octets_length a).trans h))
  else if h : a.length = 16 then some (.v6 (octets a) ((octets_length a).trans h))
  else none

/-- A UDP address as DNS address octets. -/
def dnsAddress (a : UdpSpec.Address) : Bytes := bytes a.octets

theorem dnsAddress_length (a : UdpSpec.Address) :
    (dnsAddress a).length = 4 ∨ (dnsAddress a).length = 16 := by
  cases a with
  | v4 o four => exact Or.inl ((bytes_length o).trans four)
  | v6 o sixteen => exact Or.inr ((bytes_length o).trans sixteen)

theorem udpAddress_some {a : Bytes} (h : a.length = 4 ∨ a.length = 16) :
    ∃ x, udpAddress a = some x ∧ dnsAddress x = a := by
  unfold udpAddress
  rcases h with h | h
  · exact ⟨_, difPos h, bytes_octets a⟩
  · have h4 : ¬ a.length = 4 := by omega
    exact ⟨_, (difNeg h4).trans (difPos h), bytes_octets a⟩

theorem udpAddress_dnsAddress (a : UdpSpec.Address) : udpAddress (dnsAddress a) = some a := by
  cases a with
  | v4 o four =>
    have h : (dnsAddress (.v4 o four)).length = 4 := (bytes_length o).trans four
    unfold udpAddress
    rw [difPos h]
    simp only [dnsAddress, UdpSpec.Address.octets, octets_bytes]
  | v6 o sixteen =>
    have h : (dnsAddress (.v6 o sixteen)).length = 16 := (bytes_length o).trans sixteen
    have h4 : ¬ (dnsAddress (.v6 o sixteen)).length = 4 := by omega
    unfold udpAddress
    rw [difNeg h4, difPos h]
    simp only [dnsAddress, UdpSpec.Address.octets, octets_bytes]

/-- A DNS port as a UDP port. -/
def word (p : Fin (2^16)) : UdpSpec.Word := ⟨p.val, by have := p.isLt; omega⟩

/-- DNS address octets as a TCP address (big-endian). -/
def tcpAddress (a : Bytes) : Option TcpSpec.Address :=
  if a.length = 4 then some (.v4 (UInt32.ofNat (Dns.beNat a)))
  else if a.length = 16 then
    some (.v6 ⟨Dns.beNat a % 2 ^ 128, Nat.mod_lt _ (Nat.two_pow_pos 128)⟩)
  else none

theorem tcpAddress_some {a : Bytes} (h : a.length = 4 ∨ a.length = 16) :
    ∃ x, tcpAddress a = some x := by
  unfold tcpAddress
  rcases h with h | h
  · exact ⟨_, ifPos h⟩
  · have h4 : ¬ a.length = 4 := by omega
    exact ⟨_, (ifNeg h4).trans (ifPos h)⟩

/-- A DNS endpoint as a TCP socket. -/
def tcpSocket (e : Endpoint) : Option TcpSpec.Socket :=
  (tcpAddress e.addr).map fun a => ⟨a, UInt16.ofNat e.port.val⟩

/-! ## Down: where each DNS output goes -/

/-- The UDP send for a write on a UDP route: from the local endpoint's
binding to the remote endpoint, with the host's octets as payload. -/
def udpSend (l r : Endpoint) (out : Bytes) : Option UdpSpec.Send :=
  match udpAddress l.addr, udpAddress r.addr with
  | some la, some ra =>
    some { binding := ⟨some la, word l.port⟩, destination := ra,
           destinationPort := word r.port, payload := octets out }
  | _, _ => none

theorem udpSend_some {l r : Endpoint} (hl : Endpoint.Valid l) (hr : Endpoint.Valid r)
    (out : Bytes) :
    ∃ c, udpSend l r out = some c ∧ bytes c.payload = out ∧
      c.binding.port = word l.port ∧ c.destinationPort = word r.port ∧
      c.binding.address.map dnsAddress = some l.addr ∧ dnsAddress c.destination = r.addr := by
  obtain ⟨la, hla, hla'⟩ := udpAddress_some hl.1
  obtain ⟨ra, hra, hra'⟩ := udpAddress_some hr.1
  refine ⟨{ binding := ⟨some la, word l.port⟩, destination := ra,
             destinationPort := word r.port, payload := octets out },
    by simp only [udpSend, hla, hra], bytes_octets out, rfl, rfl, ?_, hra'⟩
  simp only [Option.map_some, hla']

/-- A call on TCP's application interface (RFC 9293 section 3.9.1). -/
inductive TcpCall where
  /-- Active OPEN from a local socket to a remote one. -/
  | connect (binding : TcpSpec.Binding)
  /-- SEND on a named connection. -/
  | write (connection : Nat) (octets : List UInt8)
  /-- CLOSE of a named connection. -/
  | close (connection : Nat)

/-- Where an output goes. -/
inductive Destination where
  | udp (send : UdpSpec.Send)
  | tcp (call : TcpCall)
  | caller (handle : Nat) (result : Result)

/-- The neighbor that takes each output, with the octets `out` the host
writes for a query or response. A DNS connection key is the TCP connection
name. -/
def destination : Output → Bytes → Option Destination
  | .query (.udp l r) _, out => (udpSend l r out).map .udp
  | .respond (.udp l r) _ _ _ _, out => (udpSend l r out).map .udp
  | .query (.tcp key) _, out => some (.tcp (.write key out))
  | .respond (.tcp key) _ _ _ _, out => some (.tcp (.write key out))
  | .connect l r, _ =>
    match tcpAddress l.addr, tcpSocket r with
    | some la, some rs => some (.tcp (.connect ⟨some la, UInt16.ofNat l.port.val, some rs⟩))
    | _, _ => none
  | .close key, _ => some (.tcp (.close key))
  | .result handle result, _ => some (.caller handle result)

/-- Every output with valid endpoints has a destination. -/
theorem destination_some {o : Output} (h : OutputValid o) (out : Bytes) :
    ∃ d, destination o out = some d := by
  cases o with
  | query r m =>
    cases r with
    | udp l r =>
      obtain ⟨c, hc, _⟩ := udpSend_some h.1 h.2 out
      exact ⟨.udp c, by simp only [destination, hc, Option.map_some]⟩
    | tcp key => exact ⟨_, rfl⟩
  | respond r origin m budget held =>
    cases r with
    | udp l r =>
      obtain ⟨c, hc, _⟩ := udpSend_some h.1 h.2 out
      exact ⟨.udp c, by simp only [destination, hc, Option.map_some]⟩
    | tcp key => exact ⟨_, rfl⟩
  | connect l r =>
    obtain ⟨la, hla⟩ := tcpAddress_some h.1.1
    obtain ⟨ra, hra⟩ := tcpAddress_some h.2.1
    exact ⟨.tcp (.connect ⟨some la, UInt16.ofNat l.port.val,
        some ⟨ra, UInt16.ofNat r.port.val⟩⟩),
      by simp only [destination, tcpSocket, hla, hra, Option.map_some]⟩
  | close key => exact ⟨_, rfl⟩
  | result handle result => exact ⟨_, rfl⟩

/-- Every output the engine emits from a reachable state has a neighbor
that takes it: UDP, TCP or the caller. -/
theorem reachable_output_routed {cfg : Config} (hc : cfg.Valid) (hu : UnicastValid cfg)
    {s t : State} (hs : Reachable cfg s) {i : Input} {o : Output}
    (h : Transition cfg s i (some o) t) (out : Bytes) : ∃ d, destination o out = some d :=
  destination_some (reachable_emitted_valid hc hu hs h) out

/-- UDP takes every send: with room for a command it consumes it and
answers; without, it holds the command off and the host offers it again. -/
theorem udp_takes_send (u : UdpSpec.State) (c : UdpSpec.Send) :
    (UdpSpec.userRoom u = true →
      UdpSpec.Transition u (.userStep (some (.send c))) (.stepped true)
        (UdpSpec.send u c (UdpSpec.sendResult u c))) ∧
    (UdpSpec.userRoom u = false →
      UdpSpec.Transition u (.userStep (some (.send c))) (.stepped false) u) :=
  ⟨fun room => .userSend u c _ room rfl, fun busy => .userFull u (.send c) busy⟩

/-- UDP's answer to a send it consumed is the next answer it gives up. -/
theorem udp_send_answer (u : UdpSpec.State) (c : UdpSpec.Send) :
    (UdpSpec.answerOutput (UdpSpec.send u c (UdpSpec.sendResult u c))).1 =
      some (.sent (UdpSpec.sendResult u c)) := rfl

/-- TCP's host takes every call: an active OPEN under a new name, or a
SEND or CLOSE on a named connection. `choice` and `config` are TCP's own
settings; the premises are the ones TCP's step relation asks. -/
theorem tcp_takes_call (src : TcpSpec.IssSource) (h : TcpSpec.Host) (fresh : Nat)
    (call : TcpCall) (config : TcpSpec.Tcb) (choice : TcpSpec.Choice)
    (settings : TcpSpec.ValidConfig config) (allowed : TcpSpec.Allowed config choice)
    (hchoice : TcpSpec.HostChoice h choice)
    (batch : ∀ c ∈ h.connections, c.engine.tcb.batchPending = false) :
    TcpSpec.HostStep src h
      (match call with
      | .connect binding => h.open fresh binding true config src choice
      | .write key out => h.command key (.write out false) src choice
      | .close key => h.command key .close src choice) := by
  cases call with
  | connect binding => exact .open h fresh binding true config choice settings allowed
  | write key out =>
    exact .command h key (.write out false) choice rfl hchoice (fun _ _ _ => True.intro)
      (fun c member => .inl (batch c member))
  | close key =>
    exact .command h key .close choice rfl hchoice (fun _ _ _ => True.intro)
      (fun c member => .inl (batch c member))

/-! ## Up: what each output of the layers below becomes -/

/-- The input a UDP delivery becomes. A datagram becomes the reader's input
for its payload on the route from its destination to its source. An ICMP
report becomes none: the engine's retransmission timer covers loss
(RFC 1035 section 7.3). A datagram from port 0 has no endpoint to answer
(RFC 768), and one for an address the engine neither listens on nor
queries from is not the engine's. -/
def fromUdp (cfg : Config) (host : Host) : UdpSpec.Delivery → Option Input
  | .icmpError _ => none
  | .datagram r =>
    if h : r.sourcePort < 2 ^ 16 ∧ r.destinationPort < 2 ^ 16 then
      let l : Endpoint := ⟨dnsAddress r.destination, ⟨r.destinationPort, h.2⟩⟩
      let remote : Endpoint := ⟨dnsAddress r.source, ⟨r.sourcePort, h.1⟩⟩
      if 0 < r.sourcePort ∧ 0 < r.destinationPort ∧ r.payload.length ≤ 65535 ∧
          (l ∈ cfg.listeners ∨ ∃ src ∈ cfg.sources, src.addr = l.addr) then
        some (host.deliver (.udp l remote) (bytes r.payload))
      else none
    else none

/-- Every input a UDP delivery becomes is one the layers below can supply
while the engine has room, and the engine has a step for it. Without room
the host leaves the datagram in UDP's receive buffer. -/
theorem dns_accepts_datagram {cfg : Config} (hc : Admitted cfg) {host : Host}
    (hd : ∀ r b, Delivers r b (host.deliver r b)) {s : State} (hs : Reachable cfg s)
    (hroom : ServerRoom cfg s) {d : UdpSpec.Delivery} {i : Input}
    (h : fromUdp cfg host d = some i) :
    InputBelow cfg s i ∧ ∃ o t, Transition cfg s i o t := by
  have hbelow : InputBelow cfg s i := by
    cases d with
    | icmpError e => cases h
    | datagram r =>
      simp only [fromUdp] at h
      split at h
      · rename_i hports
        split at h
        · rename_i hok
          obtain ⟨hsp, hdp, hlen, hserve⟩ := hok
          have hi : host.deliver _ _ = i := Option.some.inj h
          have hdel := hd (.udp ⟨dnsAddress r.destination, ⟨r.destinationPort, hports.2⟩⟩
            ⟨dnsAddress r.source, ⟨r.sourcePort, hports.1⟩⟩) (bytes r.payload)
          rw [hi] at hdel
          have hl : Endpoint.Valid ⟨dnsAddress r.destination, ⟨r.destinationPort, hports.2⟩⟩ :=
            ⟨dnsAddress_length _, hdp⟩
          have hr : Endpoint.Valid ⟨dnsAddress r.source, ⟨r.sourcePort, hports.1⟩⟩ :=
            ⟨dnsAddress_length _, hsp⟩
          have hsize : (bytes r.payload).length ≤ 65535 := by rw [bytes_length]; exact hlen
          cases i with
          | message route m n =>
            obtain ⟨rfl, hdec, rfl⟩ := hdel
            exact ⟨⟨hl, hr, hserve⟩, hroom, _, rfl, hsize, hdec⟩
          | malformed route f =>
            obtain ⟨rfl, herr, hrec⟩ := hdel
            exact ⟨⟨hl, hr, hserve⟩, hroom, _, hsize, herr, hrec⟩
          | _ => exact hdel.elim
        · cases h
      · cases h
  exact ⟨hbelow, reachable_accepts hc hs hbelow⟩

/-- What a TCP effect means to the DNS host. -/
inductive TcpSignal where
  /-- The connection is established. -/
  | established
  /-- Octets arrived on the connection. -/
  | data (octets : List UInt8)
  /-- The connection ended: the peer closed, it was reset, or it is closed. -/
  | closed
  /-- A call failed. For a pending open this is a failed connect. -/
  | failed
  /-- An incoming connection asks for admission (answered to TCP, with
  `CreditRoom` deciding accept or reject). -/
  | request
  /-- Nothing for the DNS engine: wire segments, send-side progress,
  status and path reports. -/
  | none

/-- Every TCP effect, by what it means to the DNS host. -/
def tcpSignal : TcpSpec.Effect → TcpSignal
  | .established => .established
  | .data octets => .data octets
  | .endOfStream | .reset | .closed => .closed
  | .error _ => .failed
  | .request => .request
  | .segment _ | .writable _ | .urgent _ | .queued | .ok | .deliveryProblem
  | .negativeAdvice | .icmpReport _ | .pathDiscovery | .status _ _ _ | .scaleClamped _
  | .pathAck _ => .none

/-- The inputs a TCP signal on connection `key` becomes. `connection` is the
record the host keeps for the name (its endpoints and which side opened
it), `pending` the endpoints of an open still waiting on this name, and
`waiting` the octets received on the connection and not yet read as
frames. One poll reads at most one frame (`StreamDelivers`). -/
def fromTcp (cfg : Config) (host : Host) (s : State) (key : Nat) (connection : Connection)
    (pending : Option (Endpoint × Endpoint)) (waiting : Bytes) : TcpSignal → List Input
  | .established => [.established connection]
  | .data octets => (host.readAvailable cfg s key (waiting ++ octets)).1
  | .closed => [.closed key]
  | .failed =>
    match pending with
    | some (l, r) => [.connectFailed l r]
    | none => [.closed key]
  | .request => []
  | .none => []

theorem read_admitted {host : Host}
    (hread : ∀ key slots b, StreamDelivers key slots b (host.read key slots b).1
      (host.read key slots b).2)
    (cfg : Config) (s : State) (key : Nat) (b : Bytes) {i : Input}
    (hi : i ∈ (host.readAvailable cfg s key b).1) : InputBelow cfg s i := by
  have hr := hread key (readSlots cfg s) b
  change i ∈ (host.read key (readSlots cfg s) b).1 at hi
  unfold StreamDelivers at hr
  split at hr
  · rw [hr.1] at hi
    cases hi
  · rename_i hslots
    have hroom : ServerRoom cfg s :=
      (readSlots_positive cfg s).mp (Nat.pos_of_ne_zero hslots)
    cases hframe : Dns.Interface.readFrame b with
    | some pair =>
      obtain ⟨body, rest⟩ := pair
      rw [hframe] at hr
      obtain ⟨⟨j, hdelivers, hinputs⟩, _⟩ := hr
      rw [hinputs] at hi
      have hij := List.mem_singleton.mp hi
      subst hij
      exact delivers_tcp_admitted hroom (readFrame_body_bound hframe) hdelivers
    | none =>
      rw [hframe] at hr
      rw [hr.1] at hi
      split at hi
      · cases hi
      · have hij := List.mem_singleton.mp hi
        subst hij
        exact True.intro

/-- Every input a TCP effect becomes is one the layers below can supply,
and the engine has a step for it. A confirmed connection is one TCP
established for a pending open or on a listener, admitted while the engine
has credit (`Establishment`, `CreditRoom`); a full engine reads no frame. -/
theorem dns_accepts_tcp {cfg : Config} (hc : Admitted cfg) {host : Host}
    (hread : ∀ key slots b, StreamDelivers key slots b (host.read key slots b).1
      (host.read key slots b).2)
    {s : State} (hs : Reachable cfg s) (key : Nat) (connection : Connection)
    (pending : Option (Endpoint × Endpoint)) (waiting : Bytes) (effect : TcpSpec.Effect)
    (hest : tcpSignal effect = .established → Establishment cfg s connection ∧ CreditRoom cfg s)
    {i : Input}
    (hi : i ∈ fromTcp cfg host s key connection pending waiting (tcpSignal effect)) :
    InputBelow cfg s i ∧ ∃ o t, Transition cfg s i o t := by
  have hbelow : InputBelow cfg s i := by
    cases hsig : tcpSignal effect with
    | established =>
      rw [hsig] at hi
      rw [List.mem_singleton.mp hi]
      exact hest hsig
    | data octets =>
      rw [hsig] at hi
      exact read_admitted hread cfg s key _ hi
    | closed =>
      rw [hsig] at hi
      rw [List.mem_singleton.mp hi]
      exact True.intro
    | failed =>
      rw [hsig] at hi
      cases pending with
      | some pair =>
        obtain ⟨l, r⟩ := pair
        rw [List.mem_singleton.mp hi]
        exact True.intro
      | none =>
        rw [List.mem_singleton.mp hi]
        exact True.intro
    | request =>
      rw [hsig] at hi
      cases hi
    | none =>
      rw [hsig] at hi
      cases hi
  exact ⟨hbelow, reachable_accepts hc hs hbelow⟩

/-! ## Above: callers -/

/-- The inputs a caller makes: a lookup, a server answer turn, the idle
policy, an administrative abort, and zone data the host provisioned. -/
def CallerInput : Input → Prop
  | .lookup _ | .answer _ | .serverIdlePolicy _ | .abortConnection _ => True
  | .replaceZones zones => Provisioned zones
  | _ => False

/-- The engine has a step for every caller input, in every reachable state. -/
theorem dns_accepts_call {cfg : Config} (hc : Admitted cfg) {s : State}
    (hs : Reachable cfg s) {i : Input} (h : CallerInput i) : ∃ o t, Transition cfg s i o t := by
  apply reachable_accepts hc hs
  cases i with
  | lookup _ => exact True.intro
  | answer _ => exact True.intro
  | serverIdlePolicy _ => exact True.intro
  | abortConnection _ => exact True.intro
  | replaceZones zones => exact h
  | _ => exact h.elim

/-- Every lookup call has one of four outcomes: it begins; a failure result
is queued for its handle; it is answered busy at once; or its handle is
already in use and nothing changes. -/
theorem lookup_outcome {cfg : Config} {s t : State} {l : Lookup} {o : Option Output}
    (h : Transition cfg s (.lookup l) o t) :
    (o = none ∧ t = beginLookup cfg s l) ∨
    (o = none ∧ ∃ why, t = enqueue s (.result l.handle (.failed why))) ∨
    (o = some (.result l.handle (.failed .busy)) ∧ t = s) ∨
    (o = none ∧ t = s ∧ ∃ p ∈ s.lookups, p.request.handle = l.handle) := by
  cases h with
  | lookup => exact Or.inl ⟨rfl, rfl⟩
  | expiredLookup => exact Or.inr (Or.inl ⟨rfl, _, rfl⟩)
  | badLookup => exact Or.inr (Or.inl ⟨rfl, _, rfl⟩)
  | duplicateHandle _ hd => exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, hd⟩))
  | busyLookup => exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))

/-! ## Adapter preservation

These statements concern the output and state of the engine actually stepped
by the adapter. Existence of a permitted but unchosen transition would not
establish preservation. The implementation contract is explicit: these are
composition theorems, not a claim that a Rust engine has met that contract.
DNS defines no additional behavioral Extension hook.
-/

/-- A UDP adapter followed by a conforming engine stays in the DNS step
relation and reaches another admitted, reachable state. -/
theorem udp_adapter_preserves {σ : Type} {impl : Engine σ} {host : Host}
    (h : Obligations impl host) {cfg : Config} (hc : Admitted cfg) {st : σ}
    (hs : impl.Reachable cfg st) (room : ServerRoom cfg (impl.view st))
    {d : UdpSpec.Delivery} {i : Input} (hi : fromUdp cfg host d = some i) :
    Transition cfg (impl.view st) i (impl.step st i).1 (impl.view (impl.step st i).2) ∧
      impl.Reachable cfg (impl.step st i).2 := by
  have hb := (dns_accepts_datagram hc h.deliver (h.reachable hc hs) room hi).1
  exact ⟨h.refines cfg hc st i hs hb, .step st i hs hb⟩

/-- Every input chosen by the TCP adapter, including its capacity-aware
frame reader, preserves the step relation for the actual engine result. -/
theorem tcp_adapter_preserves {σ : Type} {impl : Engine σ} {host : Host}
    (h : Obligations impl host) {cfg : Config} (hc : Admitted cfg) {st : σ}
    (hs : impl.Reachable cfg st) (key : Nat) (connection : Connection)
    (pending : Option (Endpoint × Endpoint)) (waiting : Bytes) (effect : TcpSpec.Effect)
    (hest : tcpSignal effect = .established →
      Establishment cfg (impl.view st) connection ∧ CreditRoom cfg (impl.view st))
    {i : Input} (hi : i ∈ fromTcp cfg host (impl.view st) key connection pending waiting
      (tcpSignal effect)) :
    Transition cfg (impl.view st) i (impl.step st i).1 (impl.view (impl.step st i).2) ∧
      impl.Reachable cfg (impl.step st i).2 := by
  have hb := (dns_accepts_tcp hc h.read (h.reachable hc hs) key connection pending
    waiting effect hest hi).1
  exact ⟨h.refines cfg hc st i hs hb, .step st i hs hb⟩

/-- Administrative and application inputs use the same engine relation;
in particular provisioning cannot install arbitrary peer-supplied zones. -/
theorem caller_adapter_preserves {σ : Type} {impl : Engine σ} {host : Host}
    (h : Obligations impl host) {cfg : Config} (hc : Admitted cfg) {st : σ}
    (hs : impl.Reachable cfg st) {i : Input} (hi : CallerInput i) :
    Transition cfg (impl.view st) i (impl.step st i).1 (impl.view (impl.step st i).2) ∧
      impl.Reachable cfg (impl.step st i).2 := by
  have hb : InputBelow cfg (impl.view st) i := by
    cases i <;> first | exact hi | trivial
  exact ⟨h.refines cfg hc st i hs hb, .step st i hs hb⟩

/-- The writer adapter preserves the engine's selected route and wire
contract, and the destination adapter routes precisely those bytes. -/
theorem writer_adapter_preserves {σ : Type} {impl : Engine σ} {host : Host}
    (h : Obligations impl host) {cfg : Config} (hc : Admitted cfg) (hu : UnicastValid cfg)
    {st : σ} (hs : impl.Reachable cfg st) {i : Input} (hb : InputBelow cfg (impl.view st) i)
    {o : Output} (ho : (impl.step st i).1 = some o) {r : Route} {out : Bytes}
    (hw : host.write o = some (r, out)) :
    o.wire? = some r ∧ Writes o out ∧ ∃ d, destination o out = some d := by
  have step := h.refines cfg hc st i hs hb
  rw [ho] at step
  exact ⟨(h.writeSound o (r, out) hw).1, (h.writeSound o (r, out) hw).2,
    reachable_output_routed hc.1 hu (h.reachable hc hs) step out⟩

#print axioms udp_adapter_preserves
#print axioms tcp_adapter_preserves
#print axioms caller_adapter_preserves
#print axioms writer_adapter_preserves

#print axioms reachable_output_routed
#print axioms udp_takes_send
#print axioms tcp_takes_call
#print axioms dns_accepts_datagram
#print axioms dns_accepts_tcp
#print axioms dns_accepts_call
#print axioms lookup_outcome

end DnsLayers
