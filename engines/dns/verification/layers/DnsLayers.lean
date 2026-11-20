import DnsRoutes
import DnsProgress
import DnsReaderAdmission
import DnsSpecTrace
import UdpEngineSpec
import TcpEngineSpec
import ByteStream.Slicing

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
* `reachable_query_sendable` (`udpSend_result`): a UDP query is sent from
  the DNS source's address, of the destination's family; UDP's
  `sendResult` never refuses it for its family. Over a UDP state
  provisioned for the engine (`UdpProvisioned`: each source address bound
  on every usable port), its binding is bound and UDP sends it whenever the
  datagram fits. `witness_udp_query_sent`: a reachable state emits a UDP
  query and a provisioned UDP state, within its socket table, sends it.
* `reachable_connect_opens`: a connect is an active OPEN whose local
  address and remote are of one family; whenever the name, address and
  pair are free, TCP's OPEN collects the engine `openEngine` makes, which
  is in SYN-SENT, and the host then has a connection under the name with
  that pair.
* `tcp_takes_call`: TCP's host has a step for every call.

Up, every output of the layers below is handled (`fromUdp` and `tcpSignal`
are total on `UdpSpec.Delivery` and `TcpSpec.Effect`):
* `dns_accepts_datagram`: a datagram UDP delivers becomes one input the
  engine accepts while it has room. An ICMP report, a datagram from port
  0 and a datagram for an address the engine does not serve become no
  input (RFC 1035 section 7.3 leaves loss to the retransmission timer).
* The TCP adapter (`Link`, `Link.step`, `admit`, `openLink`) keeps, for
  each connection name, the octets TCP delivered and DNS has not read, the
  writes TCP has not accepted, the open it made and the admission it
  granted. `dns_accepts_tcp`: every input it hands DNS is one the engine
  accepts. The adapter cuts each write into segments of at most its
  segment limit (`segments`, with the shared `ByteStream.Transfer.cut`),
  and one SEND hands TCP one segment as a range of the write's own buffer
  (`ownedRange`). TCP accepts a segment by taking that range, with no
  answer (`tcp_room_accepts`), or refuses it for lack of send-buffer room
  and leaves it with the adapter (`tcp_full_refuses`). `refused_write_kept`,
  `refused_write_retried`, `refused_segment_retried`: a refused SEND keeps
  the connection and is offered again when TCP has room for it, the same
  octets once. `segments_contents`, `segments_fit`: the segments are the
  write's octets, in order, and each fits. `write_completes`,
  `dns_write_queued`: whenever TCP's send buffer drains after a refusal
  (`Drained`), every write, up to the largest DNS-over-TCP message, is
  queued in TCP whole and in order, and the adapter moves it to the
  accepted writes.
  `pipelined_frames_after_backpressure`: two frames in
  one delivery wait through a zero-room poll and reach DNS in order.
  `admit_accepts`, `admit_refuses`, `reserved_established`,
  `reservation_returned`: passive opens. `observations_agree`: the frames
  DNS received are exactly the deframed TCP octets, and the writes TCP
  accepted are exactly the DNS writes, in order.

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

/-- A DNS write as an owned range. The adapter holds each write in its own
buffer of exactly the write's size; each segment a SEND hands TCP is a
range of that buffer and keeps its full charge (`ByteStream.Transfer.cut`). -/
def ownedRange (b : Bytes) : ByteStream.Service.Range := ⟨b, b.length⟩

/-- TCP's send buffer has room for `b` beside the unsent and the
unacknowledged octets (RFC 9293 section 3.9.1.2, the condition of
`TcpSpec.stepCore`'s `.write`). -/
def SendRoom (t : TcpSpec.Tcb) (b : Bytes) : Prop :=
  t.unsent.length + (t.sndNext - t.sndUna).toNat + b.length ≤ t.sendCapacity

/-- A call on TCP's application interface (RFC 9293 section 3.9.1). -/
inductive TcpCall where
  /-- Active OPEN from a local socket to a remote one. -/
  | connect (binding : TcpSpec.Binding)
  /-- SEND of one owned range on a named connection. -/
  | write (connection : Nat) (range : ByteStream.Service.Range)
  /-- CLOSE of a named connection. -/
  | close (connection : Nat)
  /-- Admit the incoming connection TCP holds pending under this name. -/
  | accept (connection : Nat)
  /-- Refuse the incoming connection TCP holds pending under this name. -/
  | reject (connection : Nat)

/-- Where an output goes. -/
inductive Destination where
  | udp (send : UdpSpec.Send)
  | tcp (call : TcpCall)
  /-- A write on a TCP connection, which the adapter cuts into SENDs
  (`LinkEvent.write`). -/
  | tcpWrite (connection : Nat) (octets : Bytes)
  | caller (handle : Nat) (result : Result)

/-- The neighbor that takes each output, with the octets `out` the host
writes for a query or response. A DNS connection key is the TCP connection
name. -/
def destination : Output → Bytes → Option Destination
  | .query (.udp l r) _, out => (udpSend l r out).map .udp
  | .respond (.udp l r) _ _ _ _, out => (udpSend l r out).map .udp
  | .query (.tcp key) _, out => some (.tcpWrite key out)
  | .respond (.tcp key) _ _ _ _, out => some (.tcpWrite key out)
  | .connect l r, _ =>
    match tcpAddress l.addr, tcpSocket r with
    | some la, some rs => some (.tcp (.connect ⟨some la, UInt16.ofNat l.port.val, some rs⟩))
    | _, _ => none
  | .close key, _ => some (.tcp (.close key))
  | .result handle result, _ => some (.caller handle result)

/-- Every output with valid endpoints has a destination. -/
theorem destination_some {cfg : Config} {o : Output} (h : OutputValid cfg o) (out : Bytes) :
    ∃ d, destination o out = some d := by
  cases o with
  | query r m =>
    cases r with
    | udp l r =>
      obtain ⟨c, hc, _⟩ := udpSend_some h.1.1 h.1.2 out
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
    obtain ⟨ra, hra⟩ := tcpAddress_some h.2.1.1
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

/-- A UDP send between endpoints of one family binds a source address of
the destination's family, so UDP's `chooseSource` does not refuse it with
`familyMismatch` (RFC 1122 section 4.1.3.6). -/
theorem udpSend_sameFamily {l r : Endpoint} (hl : Endpoint.Valid l) (hfam : SameFamily l r)
    (out : Bytes) {c : UdpSpec.Send} (hc : udpSend l r out = some c) :
    ∃ a, c.binding.address = some a ∧ UdpSpec.sameFamily a c.destination = true := by
  unfold SameFamily at hfam
  unfold udpSend at hc
  rcases hl.1 with h4 | h16
  · have hr4 : r.addr.length = 4 := hfam ▸ h4
    simp only [udpAddress, h4, hr4, ↓reduceDIte, Option.some.injEq] at hc
    subst hc
    exact ⟨_, rfl, rfl⟩
  · have hr16 : r.addr.length = 16 := hfam ▸ h16
    simp only [udpAddress, h16, hr16, ↓reduceDIte, Option.some.injEq,
      show ¬ (16 = 4) by decide] at hc
    subst hc
    exact ⟨_, rfl, rfl⟩

/-- The UDP send of a DNS write binds the local endpoint's address and port. -/
theorem udpSend_binding {l r : Endpoint} {out : Bytes} {c : UdpSpec.Send}
    (hc : udpSend l r out = some c) :
    ∃ a, udpAddress l.addr = some a ∧ c.binding = ⟨some a, word l.port⟩ := by
  unfold udpSend at hc
  split at hc
  · rename_i la ra hla _
    exact ⟨la, hla, by rw [← Option.some.inj hc]⟩
  · cases hc

/-- UDP's own answer to the send of a DNS query between endpoints of one
family (RFC 1122 sections 4.1.3.5-4.1.3.6). The send names no source of its
own and asks for a checksum, so UDP's `sendResult` takes the binding's
address `a` (the DNS source endpoint's address), which is of the
destination's family. From every UDP state it is not refused with
`familyMismatch`. When the binding is bound, `a` is one of UDP's addresses
and the datagram fits, UDP sends it from `a`, and with room for a command
UDP's step for the send is that send. -/
theorem udpSend_result {l r : Endpoint} (hl : Endpoint.Valid l) (hfam : SameFamily l r)
    (out : Bytes) {c : UdpSpec.Send} (hc : udpSend l r out = some c) :
    ∃ a, c.binding.address = some a ∧ dnsAddress a = l.addr ∧
      UdpSpec.sameFamily a c.destination = true ∧
      (∀ u : UdpSpec.State, UdpSpec.sendResult u c ≠ .error .familyMismatch) ∧
      (∀ u : UdpSpec.State, c.binding ∈ u.bound → a ∈ u.addresses → UdpSpec.fits u c a = true →
        UdpSpec.sendResult u c = .ok a ∧
        (UdpSpec.userRoom u = true →
          UdpSpec.Transition u (.userStep (some (.send c))) (.stepped true)
            (UdpSpec.send u c (.ok a)))) := by
  obtain ⟨a, ha, hsame⟩ := udpSend_sameFamily hl hfam out hc
  have hsrc : c.source = none ∧ c.checksum = true := by
    unfold udpSend at hc
    split at hc
    · rw [← Option.some.inj hc]; exact ⟨rfl, rfl⟩
    · cases hc
  have hla : dnsAddress a = l.addr := by
    obtain ⟨x, hx, hbind⟩ := udpSend_binding hc
    rw [hbind] at ha
    cases (Option.some.inj ha)
    obtain ⟨y, hy, hy'⟩ := udpAddress_some hl.1
    rw [hx] at hy
    cases hy
    exact hy'
  have hchoose : ∀ u : UdpSpec.State, UdpSpec.chooseSource u c =
      if a ∉ u.addresses then .error .sourceNotLocal else .ok a := by
    intro u
    simp only [UdpSpec.chooseSource, UdpSpec.namedSource, ha, hsrc.1, hsame,
      Bool.true_eq_false, ↓reduceIte]
  have hres : ∀ u : UdpSpec.State, UdpSpec.sendResult u c =
      if c.binding ∉ u.bound then .error .notBound
      else if a ∉ u.addresses then .error .sourceNotLocal
      else if UdpSpec.fits u c a then .ok a else .error .tooLong := by
    intro u
    simp only [UdpSpec.sendResult, hchoose, hsrc.2, Bool.true_eq_false, false_and, ↓reduceIte]
    by_cases hb : c.binding ∈ u.bound <;> by_cases hm : a ∈ u.addresses <;> simp [hb, hm]
  refine ⟨a, ha, hla, hsame, ?_, ?_⟩
  · intro u
    rw [hres u]
    split
    · simp
    · split
      · simp
      · split <;> simp
  · intro u hb hm hfits
    have hok : UdpSpec.sendResult u c = .ok a := by
      rw [hres u]
      simp [hb, hm, hfits]
    refine ⟨hok, fun room => ?_⟩
    rw [← hok]
    exact .userSend u c _ room rfl

/-- The UDP state below the engine is provisioned for its queries (RFC 5452
section 9.2: the query port range is every port the platform can use, which
`Config.excludedPorts` leaves out): each configured source address is one of
UDP's addresses, and UDP holds a binding of that address on every port the
engine may draw (`UsablePort`). UDP's socket table must hold these bindings
(`UdpSpec.State.socketCapacity`); `witness_udp_query_sent` gives a UDP state
that does. -/
structure UdpProvisioned (cfg : Config) (u : UdpSpec.State) : Prop where
  addresses : ∀ src ∈ cfg.sources, ∀ a, udpAddress src.addr = some a → a ∈ u.addresses
  bound : ∀ src ∈ cfg.sources, ∀ a, udpAddress src.addr = some a →
    ∀ port, UsablePort cfg port → (⟨some a, word port⟩ : UdpSpec.Binding) ∈ u.bound

/-- Every UDP query the engine emits from a reachable state is a send UDP
makes: it has a UDP command from the DNS source endpoint's address, which is
of the destination's family, so UDP never refuses it for its family. Over a
UDP state provisioned for the engine (`UdpProvisioned`), its binding is
bound and its address is UDP's, so UDP sends it from that address whenever
the datagram fits (`udpSend_result`). -/
theorem reachable_query_sendable {cfg : Config} (hc : cfg.Valid) (hu : UnicastValid cfg)
    {s t : State} (hs : Reachable cfg s) {i : Input} {l r : Endpoint} {m : Dns.Message}
    (h : Transition cfg s i (some (.query (.udp l r) m)) t) (out : Bytes) :
    ∃ c a, udpSend l r out = some c ∧ c.binding.address = some a ∧ dnsAddress a = l.addr ∧
      UdpSpec.sameFamily a c.destination = true ∧
      (∀ u : UdpSpec.State, UdpSpec.sendResult u c ≠ .error .familyMismatch) ∧
      (∀ u : UdpSpec.State, UdpProvisioned cfg u → c.binding ∈ u.bound ∧ a ∈ u.addresses) ∧
      (∀ u : UdpSpec.State, UdpProvisioned cfg u → UdpSpec.fits u c a = true →
        UdpSpec.sendResult u c = .ok a ∧
        (UdpSpec.userRoom u = true →
          UdpSpec.Transition u (.userStep (some (.send c))) (.stepped true)
            (UdpSpec.send u c (.ok a)))) := by
  obtain ⟨⟨hl, hr⟩, hfam, ⟨src, hsrc, haddr⟩, hport⟩ := reachable_emitted_valid hc hu hs h
  obtain ⟨c, hcs, _⟩ := udpSend_some hl hr out
  obtain ⟨a, ha, hla, hsame, hnot, hsends⟩ := udpSend_result hl hfam out hcs
  obtain ⟨x, hx, hbind⟩ := udpSend_binding hcs
  have hxa : x = a := by
    rw [hbind] at ha
    exact Option.some.inj ha
  subst hxa
  have hprov : ∀ u : UdpSpec.State, UdpProvisioned cfg u → c.binding ∈ u.bound ∧ x ∈ u.addresses :=
    fun u hp => ⟨hbind ▸ hp.bound src hsrc x (haddr ▸ hx) l.port hport,
      hp.addresses src hsrc x (haddr ▸ hx)⟩
  exact ⟨c, x, hcs, ha, hla, hsame, hnot, hprov,
    fun u hp hfits => hsends u (hprov u hp).1 (hprov u hp).2 hfits⟩

/-! ### A provisioned UDP state that sends a reachable query -/

open DnsEngine.Satisfiable (creditConfig creditConfig_admitted afterSend afterSend_output queryOut
  queryRoute clientAddr drawPort upstream)

/-- `192.0.2.1`, the source address of `creditConfig`, as a UDP address. -/
def witnessSource : UdpSpec.Address := .v4 (octets clientAddr) rfl

/-- The source address bound on every usable port of `creditConfig`. -/
@[irreducible] def witnessBound : List UdpSpec.Binding :=
  ((List.finRange (2^16)).filter fun p => decide (UsablePort creditConfig p)).map
    fun p => ⟨some witnessSource, word p⟩

theorem mem_witnessBound (port : Fin (2^16)) (hport : UsablePort creditConfig port) :
    (⟨some witnessSource, word port⟩ : UdpSpec.Binding) ∈ witnessBound := by
  unfold witnessBound
  exact List.mem_map.mpr ⟨port, List.mem_filter.mpr ⟨List.mem_finRange port,
    decide_eq_true hport⟩, rfl⟩

theorem witnessBound_length : witnessBound.length ≤ 2^16 := by
  unfold witnessBound
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans (List.length_finRange).le

/-- A UDP state provisioned for `creditConfig`: its one address is the
source address, bound on every usable port (64513 bindings, within the
socket table), and IP carries datagrams of up to 65535 octets. -/
def witnessUdp : UdpSpec.State where
  addresses := [witnessSource]
  ip := { source := fun _ _ => some witnessSource, maxSizes := fun _ _ _ => (65535, 65535) }
  bound := witnessBound
  socketCapacity := 2^16
  inbox := fun _ => []
  receiveBuffer := 65535
  reportCapacity := 1
  ephemeralPorts := ⟨⟨49152, by decide⟩, ⟨65535, by decide⟩, by decide, by decide⟩
  reportUnreachable := false
  requireChecksum := false
  answer := none
  pending := none
  verdict := none
  ipTurn := .send
  drops := fun _ => 0

theorem udpAddress_clientAddr : udpAddress clientAddr = some witnessSource := rfl

theorem witnessUdp_provisioned : UdpProvisioned creditConfig witnessUdp := by
  constructor
  · intro src hsrc a ha
    have hs : src = DnsEngine.Satisfiable.source := List.mem_singleton.mp hsrc
    subst hs
    rw [show DnsEngine.Satisfiable.source.addr = clientAddr from rfl, udpAddress_clientAddr] at ha
    cases Option.some.inj ha
    exact List.mem_singleton_self _
  · intro src hsrc a ha port hport
    have hs : src = DnsEngine.Satisfiable.source := List.mem_singleton.mp hsrc
    subst hs
    rw [show DnsEngine.Satisfiable.source.addr = clientAddr from rfl, udpAddress_clientAddr] at ha
    cases Option.some.inj ha
    exact mem_witnessBound port hport

theorem witnessUdp_capacity : witnessUdp.bound.length ≤ witnessUdp.socketCapacity :=
  witnessBound_length

theorem creditConfig_unicast : UnicastValid creditConfig := by
  intro a ha
  simp only [creditConfig, DnsEngine.Satisfiable.modelConfig, List.mem_cons,
    List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl <;> decide

/-- A run the layers carry end to end: the spec reaches a state from its
start that emits a UDP query on the drain (`DnsSpecTrace.reach_send`), the
UDP state `witnessUdp` is provisioned for the engine within its socket
table, and UDP sends the query's datagram from the source address for every
payload up to 65000 octets. -/
theorem witness_udp_query_sent :
    ∃ (s t : State) (l r : Endpoint) (m : Dns.Message),
      Reachable creditConfig s ∧
      Transition creditConfig s .drain (some (.query (.udp l r) m)) t ∧
      UdpProvisioned creditConfig witnessUdp ∧
      witnessUdp.bound.length ≤ witnessUdp.socketCapacity ∧
      ∀ out : Bytes, out.length ≤ 65000 → ∃ c a, udpSend l r out = some c ∧
        UdpSpec.sendResult witnessUdp c = .ok a ∧ dnsAddress a = l.addr := by
  have ht : Transition creditConfig (afterSend 7500) .drain (some queryOut)
      { afterSend 7500 with output := [] } := .drain _ queryOut [] (afterSend_output 7500)
  refine ⟨_, _, _, _, _, DnsEngine.Trace.reach_send, ht, witnessUdp_provisioned,
    witnessUdp_capacity, ?_⟩
  intro out hlen
  obtain ⟨c, a, hcs, _, hla, _, _, _, hsends⟩ :=
    reachable_query_sendable creditConfig_admitted.1 creditConfig_unicast
      DnsEngine.Trace.reach_send ht out
  have hfits : UdpSpec.fits witnessUdp c a = true := by
    unfold udpSend at hcs
    split at hcs
    · rename_i la ra hla' hra'
      cases Option.some.inj hcs
      have hra : ra = .v4 (octets [192, 0, 2, 99]) rfl := by
        rw [show upstream.addr = [192, 0, 2, 99] from rfl] at hra'
        exact (Option.some.inj hra').symm
      subst hra
      simp only [UdpSpec.fits, witnessUdp, octets_length, UdpSpec.lengthLimit,
        UdpSpec.Address.isV4, List.length_nil, Nat.sub_zero, ↓reduceIte, decide_eq_true_eq,
        Bool.and_eq_true, Nat.add_zero]
      omega
    · cases hcs
  exact ⟨c, a, hcs, (hsends witnessUdp witnessUdp_provisioned hfits).1, hla⟩

theorem tcpAddress_isV6 {a : Bytes} {x : TcpSpec.Address} (h : tcpAddress a = some x) :
    x.isV6 = decide (a.length = 16) := by
  unfold tcpAddress at h
  by_cases h4 : a.length = 4
  · rw [ifPos h4] at h
    cases Option.some.inj h
    simp [TcpSpec.Address.isV6, h4]
  · rw [ifNeg h4] at h
    by_cases h16 : a.length = 16
    · rw [ifPos h16] at h
      cases Option.some.inj h
      simp [TcpSpec.Address.isV6, h16]
    · rw [ifNeg h16] at h
      cases h

/-! ### TCP's active OPEN -/

/-- Building outgoing segments (`finishEffects`) keeps the TCB's state. -/
theorem finishEffects_state (before t : TcpSpec.Tcb) (effects : List TcpSpec.Effect) :
    (TcpSpec.finishEffects before t effects).1.state = t.state := by
  unfold TcpSpec.finishEffects
  exact foldl_inv (fun acc : TcpSpec.Tcb × List TcpSpec.Effect => acc.1.state = t.state) _
    (fun acc e h => by cases e <;> exact h) _ _ rfl

/-- Timer bookkeeping after an event (`finalize`) keeps the TCB's state. -/
theorem finalize_state (before : TcpSpec.Tcb) (c : TcpSpec.Choice) (refresh : Bool)
    (after : TcpSpec.Tcb) (effects : List TcpSpec.Effect) :
    (TcpSpec.finalize before c refresh after effects).1.state = after.state :=
  finishEffects_state before _ _

/-- An active OPEN on a CLOSED TCB outside quiet time moves it to SYN-SENT
(RFC 9293 section 3.10.1). -/
theorem step_activeOpen_state (t : TcpSpec.Tcb) (c : TcpSpec.Choice) (time : TcpSpec.Tick)
    (iss : Int) (hclosed : t.state = .closed)
    (hquiet : t.quietUntil.any (fun d => decide (max t.now time < d)) = false) :
    (TcpSpec.step t c time (.activeOpen iss false)).1.state = .synSent := by
  have hq : TcpSpec.quietBlocked (TcpSpec.advance t time) (.activeOpen iss false) = false := hquiet
  have hc : (TcpSpec.advance t time).state = .closed := hclosed
  unfold TcpSpec.step
  simp only [hq, Bool.false_eq_true, ↓reduceIte]
  rw [finalize_state]
  simp only [TcpSpec.stepCore, hc, true_or, ↓reduceIte, Bool.false_eq_true, TcpSpec.quiet,
    TcpSpec.startSyn]

/-- Queueing a step's effects (`enqueue`) on an engine whose TCB was CLOSED
keeps the step's TCB and the engine's pair. -/
theorem enqueue_closed (before : TcpSpec.Engine) (result : TcpSpec.Tcb × List TcpSpec.Effect)
    (hclosed : before.tcb.state = .closed) :
    (TcpSpec.enqueue before result).tcb = result.1 ∧
      (TcpSpec.enqueue before result).pair = before.pair := by
  have h1 : ¬ (before.tcb.state = .timeWait ∧ result.1.state = .synReceived) := by
    rw [hclosed]; simp
  have h2 : ¬ (before.tcb.state = .synReceived ∧ result.1.state = .listen) := by
    rw [hclosed]; simp
  unfold TcpSpec.enqueue
  simp only [h1, h2, ↓reduceIte]
  exact foldl_inv (fun out : TcpSpec.Engine => out.tcb = result.1 ∧ out.pair = before.pair) _
    (fun out e h => by cases e <;> exact h) _ _ ⟨rfl, rfl⟩

/-- The connection engine TCP's active OPEN makes for `pair` (the last
branch of `TcpSpec.Host.open`): a TCB configured from the host, stepped by
the active OPEN with its ISS. -/
def openEngine (host : TcpSpec.Host) (pair : TcpSpec.SocketPair) (config : TcpSpec.Tcb)
    (iss : Int) (choice : TcpSpec.Choice) : TcpSpec.Engine :=
  let t := host.configured pair config
  TcpSpec.enqueue { pair, tcb := t, ipCapacity := host.engineIpCapacity,
                    userCapacity := host.engineUserCapacity, batchReserve := host.engineBatchReserve }
    (TcpSpec.step t choice host.now (.activeOpen iss false))

/-- Outside quiet time, the engine of an active OPEN is in SYN-SENT and has
the OPEN's pair. -/
theorem openEngine_synSent (host : TcpSpec.Host) (pair : TcpSpec.SocketPair) (config : TcpSpec.Tcb)
    (iss : Int) (choice : TcpSpec.Choice)
    (hquiet : host.quietUntil.any (fun d => decide (host.now < d)) = false) :
    (openEngine host pair config iss choice).tcb.state = .synSent ∧
      (openEngine host pair config iss choice).pair = pair := by
  obtain ⟨htcb, hpair⟩ := enqueue_closed
    { pair, tcb := host.configured pair config, ipCapacity := host.engineIpCapacity,
      userCapacity := host.engineUserCapacity, batchReserve := host.engineBatchReserve }
    (TcpSpec.step (host.configured pair config) choice host.now
      (.activeOpen iss false)) rfl
  refine ⟨?_, hpair⟩
  dsimp only [openEngine]
  rw [htcb]
  apply step_activeOpen_state _ _ _ _ rfl
  show host.quietUntil.any (fun d => decide (max host.now host.now < d)) = false
  rw [max_self]
  exact hquiet

/-- Every connect the engine emits from a reachable state is an active OPEN
TCP makes (RFC 9293 section 3.9.1.1). Its local address and remote socket
are of one family, so TCP's check `localAddress.isV6 ≠ remote.address.isV6`
never refuses it. When the name is free, the host is not quiet, the local
address is one of TCP's own unicast addresses, the remote is not a group or
directed broadcast and no connection has the pair, TCP's OPEN takes the
last branch of `Host.open`: it collects the engine `openEngine` makes for
the pair, which is in SYN-SENT, and the host then has a connection record
under the name with that pair, instead of answering an error. -/
theorem reachable_connect_opens {cfg : Config} (hc : cfg.Valid) (hu : UnicastValid cfg)
    {s t : State} (hs : Reachable cfg s) {i : Input} {l r : Endpoint}
    (h : Transition cfg s i (some (.connect l r)) t) (out : Bytes) :
    ∃ la rs, destination (.connect l r) out =
        some (.tcp (.connect ⟨some la, UInt16.ofNat l.port.val, some rs⟩)) ∧
      la.isV6 = rs.address.isV6 ∧
      ∀ (host : TcpSpec.Host) (key : Nat) (config : TcpSpec.Tcb) (iss : Int)
        (choice : TcpSpec.Choice), host.nameUsed key = false →
        host.quietUntil.any (fun d => decide (host.now < d)) = false →
        la ∈ host.addresses → la.group = false → rs.address.group = false →
        host.ip.directedBroadcast rs.address = false →
        host.connections.any (fun c => c.engine.pair ==
          TcpSpec.SocketPair.mk ⟨la, UInt16.ofNat l.port.val⟩ rs) = false →
        let pair := TcpSpec.SocketPair.mk ⟨la, UInt16.ofNat l.port.val⟩ rs
        host.open key ⟨some la, UInt16.ofNat l.port.val, some rs⟩ true config iss choice =
            host.collect ⟨key, openEngine host pair config iss choice, none⟩ ∧
          (openEngine host pair config iss choice).tcb.state = .synSent ∧
          (host.open key ⟨some la, UInt16.ofNat l.port.val, some rs⟩ true config iss
            choice).connections.any (fun c => c.name == key && c.engine.pair == pair) = true := by
  obtain ⟨hl, hr, hfam⟩ := reachable_emitted_valid hc hu hs h
  obtain ⟨la, hla⟩ := tcpAddress_some hl.1
  obtain ⟨ra, hra⟩ := tcpAddress_some hr.1
  have hsame : la.isV6 = ra.isV6 := by
    rw [tcpAddress_isV6 hla, tcpAddress_isV6 hra]
    unfold SameFamily at hfam
    rw [hfam]
  refine ⟨la, ⟨ra, UInt16.ofNat r.port.val⟩, ?_, hsame, ?_⟩
  · simp only [destination, tcpSocket, hla, hra, Option.map_some]
  · intro host key config iss choice hname hquiet hmem hgroup hrgroup hbcast hpair pair
    simp only at hrgroup hbcast
    have hbind : (some la).any (fun a => decide (a ∉ host.addresses) || a.group) = false := by
      simp [hmem, hgroup]
    have hloc : ¬ (la ∉ host.addresses ∨ la.group = true ∨ la.isV6 ≠ ra.isV6) := by
      simp [hmem, hgroup, hsame]
    have hopen : host.open key ⟨some la, UInt16.ofNat l.port.val, some ⟨ra, UInt16.ofNat r.port.val⟩⟩
        true config iss choice = host.collect ⟨key, openEngine host pair config iss choice, none⟩ := by
      unfold TcpSpec.Host.open
      simp only [hname, hquiet, Bool.true_and, Bool.false_eq_true, ↓reduceIte, hbind,
        Bool.not_true, hrgroup, hbcast, Bool.or_false, Option.some_or, hloc, hpair]
      rfl
    obtain ⟨hsyn, hepair⟩ := openEngine_synSent host pair config iss choice hquiet
    refine ⟨hopen, hsyn, ?_⟩
    rw [hopen]
    have hne : (TcpSpec.State.synSent = TcpSpec.State.listen) = False := by simp
    have hne' : (TcpSpec.State.synSent = TcpSpec.State.closed) = False := by simp
    simp only [TcpSpec.Host.collect, hsyn, hne, hne', ↓reduceIte, decide_false, Bool.or_false,
      Bool.false_eq_true, List.any_append, List.any_cons, List.any_nil, beq_self_eq_true]
    simp only [hepair, beq_self_eq_true, Bool.and_true, Bool.or_true]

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
SEND, CLOSE, accept or reject on a named connection. `choice`, `config` and
the call's ISS `iss` are TCP's own: the ISS an active OPEN draws (a SEND on
a listener opens actively), or the accepted connection's. The premises are
the ones TCP's step relation asks: the ISS in its cycle, fresh for the pair
an active OPEN resolves (`OpenFresh`, `CommandFresh`), and fresh for the
connection an accept admits. -/
theorem tcp_takes_call (src : TcpSpec.IssSource) (h : TcpSpec.Host) (fresh : Nat)
    (call : TcpCall) (config : TcpSpec.Tcb) (choice : TcpSpec.Choice) (iss : Int)
    (settings : TcpSpec.ValidConfig config) (allowed : TcpSpec.Allowed config choice)
    (hchoice : TcpSpec.HostChoice h choice)
    (batch : ∀ c ∈ h.connections, c.engine.tcb.batchPending = false)
    (hcycle : 2 ^ 32 ≤ iss ∧ iss < 2 ^ 33)
    (hopen : ∀ binding, call = .connect binding → h.OpenFresh src binding true iss)
    (hwrite : ∀ key range, call = .write key range →
      h.CommandFresh src key (.write range false) iss)
    (hiss : ∀ c ∈ h.connections,
      (TcpSpec.Event.accept iss).freshIss (src.forPair c.engine.pair) c.engine.tcb.now) :
    TcpSpec.HostStep src h
      (match call with
      | .connect binding => h.open fresh binding true config iss choice
      | .write key range => h.command key (.write range false) iss choice
      | .close key => h.command key .close iss choice
      | .accept key => h.command key (.accept iss) iss choice
      | .reject key => h.command key .reject iss choice) := by
  have noWrite : ∀ (key : Nat) (e : TcpSpec.Event), (∀ span urgent, e ≠ .write span urgent) →
      h.CommandFresh src key e iss :=
    fun _ _ ne _ _ _ ⟨span, urgent, he⟩ => absurd he (ne span urgent)
  cases call with
  | connect binding =>
    exact .open h fresh binding true config iss choice settings allowed (hopen binding rfl)
      (fun _ => hcycle)
  | write key range =>
    exact .command h key (.write range false) iss choice rfl hchoice
      (fun _ _ _ => True.intro) (fun c member => .inl (batch c member))
      (hwrite key range rfl) trivial (fun _ _ _ _ => hcycle)
  | close key =>
    exact .command h key .close iss choice rfl hchoice (fun _ _ _ => True.intro)
      (fun c member => .inl (batch c member)) (noWrite key _ (fun _ _ => nofun)) trivial
      (fun _ _ _ ⟨_, _, he⟩ => nomatch he)
  | accept key =>
    exact .command h key (.accept iss) iss choice rfl hchoice (fun c member _ => hiss c member)
      (fun c member => .inl (batch c member)) (noWrite key _ (fun _ _ => nofun)) hcycle
      (fun _ _ _ ⟨_, _, he⟩ => nomatch he)
  | reject key =>
    exact .command h key .reject iss choice rfl hchoice (fun _ _ _ => True.intro)
      (fun c member => .inl (batch c member)) (noWrite key _ (fun _ _ => nofun)) trivial
      (fun _ _ _ ⟨_, _, he⟩ => nomatch he)

/-- TCP accepts a segment of a DNS write by taking its owned range: on a
connection that takes SENDs, a nonempty segment with send-buffer room is
queued exactly, and TCP answers nothing (RFC 9293 section 3.9.1.2,
immediate local acceptance). A whole write is the range `ownedRange out`. -/
theorem tcp_room_accepts (t : TcpSpec.Tcb) (choice : TcpSpec.Choice)
    (seg : ByteStream.Service.Range)
    (nonempty : seg.bytes ≠ []) (writable : TcpSpec.writable t.state)
    (notClosing : t.closeQueued = false) (room : SendRoom t seg.bytes) :
    TcpSpec.stepCore t choice (.write seg false) =
      ({ t with unsent := t.unsent ++ seg.bytes }, [], false) := by
  have state : ¬(t.state = .listen ∨ t.state = .pending) := by
    cases h : t.state <;> simp_all [TcpSpec.writable]
  unfold SendRoom at room
  simp [TcpSpec.stepCore, state, writable, notClosing, nonempty, room]

/-- Without send-buffer room TCP refuses the segment with `error resources`
and changes nothing: the range stays with the adapter. -/
theorem tcp_full_refuses (t : TcpSpec.Tcb) (choice : TcpSpec.Choice)
    (seg : ByteStream.Service.Range)
    (nonempty : seg.bytes ≠ []) (writable : TcpSpec.writable t.state)
    (notClosing : t.closeQueued = false) (full : ¬ SendRoom t seg.bytes) :
    TcpSpec.stepCore t choice (.write seg false) =
      (t, [.error .resources], false) := by
  have state : ¬(t.state = .listen ∨ t.state = .pending) := by
    cases h : t.state <;> simp_all [TcpSpec.writable]
  unfold SendRoom at full
  simp [TcpSpec.stepCore, state, writable, notClosing, nonempty, full]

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

/-! ## Up from TCP: the adapter

TCP answers each call the host makes (RFC 9293 section 3.9.1) and reports
asynchronous effects on each connection name. The adapter keeps, for each
name, what DNS needs across those effects, and it is the only place a TCP
effect becomes a DNS input.
* `unread`: the octets TCP delivered that DNS has not read as frames. TCP
  delivers owned ranges (`data`), so the adapter owns them. A poll reads one complete
  frame, and only while DNS has room (`linkSlots`). Complete pipelined
  frames wait here through a zero-room interval and are read on a later
  poll, also after the peer's end of stream (RFC 7766 section 6.2.1.1).
* `writes`: DNS writes TCP has not wholly accepted, oldest first, each an
  owned range the adapter holds; `sent` counts the octets of the head
  write TCP already took. A DNS-over-TCP message can be 2 + 65535 octets
  (RFC 1035 section 4.2.2, RFC 7766 section 8), more than TCP's default
  send capacity, so the adapter cuts the rest of the head write to its
  `segment` limit (`headSegment`, `ByteStream.Transfer.cut`) and a SEND
  transfers that one segment to TCP. TCP accepts it by taking it, with an
  empty answer, and refuses a SEND that does not fit its send buffer with
  `error resources`, keeping the connection (`TcpSpec.stepCore`,
  `.write`). TCP sends no notice when room returns; the adapter is offered
  `sendRoom` when TCP's send buffer has room for the head segment
  (`SendRoom`), and then offers the same octets again. At most one SEND is
  outstanding, so one range at a time crosses to TCP, and only one write
  is in flight. Only TCP's answers to the segments decide the write's
  outcome: the write is accepted when TCP took its last segment. Transport termination is TCP's `reset` or `closed`; TCP
  sends one of them with every asynchronous error.
* `client`: the adapter made the open. A failed or ended open becomes
  `connectFailed` for exactly that open's endpoints.
* `reserved`: TCP holds an incoming SYN pending (`request`) until the host
  accepts or rejects it. The adapter accepts only on a listener and with a
  unit of retained credit beyond the units already reserved (`admit`). It
  holds that unit until TCP confirms establishment or the connection ends
  first.
* `eof`: the peer ended its direction. DNS keeps answering the queries that
  came before it (TCP's CLOSE-WAIT still takes writes). The adapter reports
  the close once no complete frame, held question, queued reply or waiting
  write remains (RFC 7766 section 6.2.4).
* `received`, `framed`, `submitted`, `accepted`: what was observed on each
  side, for `observations_agree`. No decision reads them.
-/

/-- What the DNS host keeps for one TCP connection name. -/
structure Link where
  key : Nat
  localEndpoint : Endpoint
  remote : Endpoint
  /-- The adapter opened it for resolver traffic; otherwise a peer opened it
  to a listener. -/
  client : Bool
  /-- TCP confirmed establishment and DNS took the connection. -/
  up : Bool := false
  /-- An accepted incoming open holding one unit of retained credit. -/
  reserved : Bool := false
  /-- The name is finished for DNS. -/
  ended : Bool := false
  unread : Bytes := []
  eof : Bool := false
  writes : List Bytes := []
  /-- The octets of the head write TCP has taken. -/
  sent : Nat := 0
  /-- The most octets one SEND hands TCP: trusted configuration, at most
  TCP's send capacity (65535 by default). -/
  segment : Nat := 16384
  /-- TCP refused the head segment for lack of room. -/
  blocked : Bool := false
  /-- DNS closed; TCP's CLOSE follows the waiting writes. -/
  closing : Bool := false
  received : Bytes := []
  framed : List Bytes := []
  submitted : List Bytes := []
  accepted : List Bytes := []

/-- What happens on one connection name. -/
inductive LinkEvent where
  /-- TCP's answer to the SEND of the head segment: empty when TCP took the
  range, or an error. -/
  | writeAnswer (answer : List TcpSpec.Effect)
  /-- TCP's send buffer has room for the head segment (`SendRoom`). -/
  | sendRoom
  /-- TCP's answer to the active OPEN. -/
  | openAnswer (effect : TcpSpec.Effect)
  /-- An effect TCP reports on the name outside a call's answer. -/
  | effect (effect : TcpSpec.Effect)
  /-- DNS wrote octets on the connection (`destination`). -/
  | write (octets : Bytes)
  /-- DNS closed the connection. -/
  | close
  /-- DNS took a step: read the next frame if it has room, or report the
  close after the peer's end of stream. -/
  | poll

/-- Reservation slots left for reading: server room, and retained credit
beyond the `reserved` units accepted incoming opens hold. -/
def linkSlots (cfg : Config) (s : State) (reserved : Nat) : Nat :=
  min (cfg.maxQueued - serverRetained s) (cfg.maxRetained - (retainedCredits s + reserved))

theorem linkSlots_room {cfg : Config} {s : State} {reserved : Nat}
    (h : 0 < linkSlots cfg s reserved) : ServerRoom cfg s := by
  apply (readSlots_positive cfg s).mp
  unfold linkSlots at h
  unfold readSlots
  omega

/-- The connection DNS takes when TCP confirms it. -/
def Link.connection (k : Link) (s : State) : Connection :=
  { key := k.key, localEndpoint := k.localEndpoint, remote := k.remote, client := k.client,
    activity := s.now }

/-- DNS has nothing left on the name: no held question, no queued reply and
no waiting write. -/
def Link.idle (k : Link) (s : State) : Bool :=
  k.writes.isEmpty && !(s.asked.any fun a => a.route == .tcp k.key) &&
    !(s.output.any (·.uses k.key))

/-- What DNS hears when the name ends: a close for a connection it took, a
failed open for the open the adapter made, nothing for an incoming open DNS
never saw. -/
def Link.lost (k : Link) : List Input :=
  if k.up then [.closed k.key]
  else if k.client then [.connectFailed k.localEndpoint k.remote]
  else []

def Link.finish (k : Link) : Link := { k with ended := true, reserved := false }

/-- The SEND the head write needs next: the next at most `segment` octets
after the `sent` octets TCP took, cut from the write's own buffer (the
range `ownedRange h` with its first `sent` octets gone). -/
def Link.headSegment (k : Link) : Option ByteStream.Service.Range :=
  match k.writes with
  | h :: _ => (ByteStream.Transfer.cut k.segment ⟨h.drop k.sent, h.length⟩).map Prod.fst
  | [] => none

/-- The SEND of the head segment, if there is one. -/
def Link.sendHead (k : Link) : List TcpCall :=
  match k.headSegment with
  | some r => [.write k.key r]
  | none => []

/-- TCP's answer to the SEND of the head segment. An empty answer is TCP
taking the range. If octets of the head write remain, the next segment is
sent. Otherwise the head write is accepted, and the first segment of the
next waiting write is sent, or the CLOSE that waited for the writes.
`error resources` keeps the segment for a retry; any other error ends the
name. -/
def Link.answer (k : Link) : List TcpSpec.Effect → Link × List Input × List TcpCall
  | [] =>
    match k.writes with
    | h :: t =>
      if k.ended = false then
        match ByteStream.Transfer.cut k.segment ⟨h.drop k.sent, h.length⟩ with
        | some (front, some _) =>
          let k' : Link := { k with sent := k.sent + front.bytes.length, blocked := false }
          (k', [], k'.sendHead)
        | some (_, none) =>
          let k' : Link :=
            { k with writes := t, sent := 0, blocked := false, accepted := k.accepted ++ [h] }
          match t with
          | _ :: _ => (k', [], k'.sendHead)
          | [] => if k.closing = true then (k'.finish, [], [.close k.key]) else (k', [], [])
        | none => (k, [], [])
      else (k, [], [])
    | [] => (k, [], [])
  | [.error .resources] =>
    (if k.ended = false ∧ k.writes ≠ [] then { k with blocked := true } else k, [], [])
  | [.error _] =>
    if k.ended = false then (k.finish, k.lost, []) else (k, [], [])
  | _ => (k, [], [])

open Classical in
/-- One event on one name: the next state of the name, the inputs DNS gets
and the calls TCP gets. `s` is the DNS state, `reserved` the units all
accepted incoming opens hold. -/
noncomputable def Link.step (cfg : Config) (host : Host) (s : State) (reserved : Nat)
    (k : Link) : LinkEvent → Link × List Input × List TcpCall
  | .poll =>
    if k.ended = false ∧ k.up = true then
      match Dns.Interface.readFrame k.unread with
      | some (b, rest) =>
        if 0 < linkSlots cfg s reserved then
          ({ k with unread := rest, framed := k.framed ++ [b] },
            [host.deliver (.tcp k.key) b], [])
        else (k, [], [])
      | none =>
        if k.eof = true ∧ k.idle s = true then (k.finish, [.closed k.key], [])
        else (k, [], [])
    else (k, [], [])
  | .effect .established =>
    if k.ended = false ∧ k.up = false then
      if Establishment cfg s (k.connection s) ∧ CreditRoom cfg s then
        ({ k with up := true, reserved := false }, [.established (k.connection s)], [])
      else (k.finish, k.lost, [.close k.key])
    else (k, [], [])
  | .effect (.data span) =>
    if k.ended = false then
      ({ k with unread := k.unread ++ span.bytes, received := k.received ++ span.bytes }, [], [])
    else (k, [], [])
  | .effect .endOfStream =>
    (if k.ended = false then { k with eof := true } else k, [], [])
  | .effect .reset =>
    if k.ended = false then (k.finish, k.lost, []) else (k, [], [])
  | .effect .closed =>
    if k.ended = false then (k.finish, k.lost, []) else (k, [], [])
  | .effect _ => (k, [], [])
  | .sendRoom =>
    if k.ended = false ∧ k.blocked = true then ({ k with blocked := false }, [], k.sendHead)
    else (k, [], [])
  | .writeAnswer answer => k.answer answer
  | .openAnswer (.error _) =>
    if k.ended = false ∧ k.up = false then (k.finish, k.lost, []) else (k, [], [])
  | .openAnswer _ => (k, [], [])
  | .write octets =>
    if k.ended = false then
      if k.writes = [] then
        let k' : Link := { k with writes := [octets], sent := 0, submitted := k.submitted ++ [octets] }
        (k', [], k'.sendHead)
      else ({ k with writes := k.writes ++ [octets], submitted := k.submitted ++ [octets] }, [], [])
    else (k, [], [])
  | .close =>
    if k.ended = false then
      if k.writes = [] then (k.finish, [], [.close k.key])
      else ({ k with closing := true }, [], [])
    else (k, [], [])

/-- An incoming connection TCP holds pending under `key`, from `r` to the
local endpoint `l`: accepted on a listener with credit beyond the reserved
units, holding one unit; refused otherwise. -/
def admit (cfg : Config) (s : State) (reserved key : Nat) (l r : Endpoint) :
    Link × List TcpCall :=
  if l ∈ cfg.listeners ∧ retainedCredits s + reserved < cfg.maxRetained then
    ({ key, localEndpoint := l, remote := r, client := false, reserved := true }, [.accept key])
  else ({ key, localEndpoint := l, remote := r, client := false, ended := true }, [.reject key])

/-- DNS's `connect` output under the name `key` the host gives TCP's OPEN. -/
def openLink (key : Nat) (l r : Endpoint) : Link × List Input × List TcpCall :=
  match tcpAddress l.addr, tcpSocket r with
  | some la, some rs =>
    ({ key, localEndpoint := l, remote := r, client := true }, [],
      [.connect ⟨some la, UInt16.ofNat l.port.val, some rs⟩])
  | _, _ =>
    (Link.finish { key, localEndpoint := l, remote := r, client := true },
      [.connectFailed l r], [])

/-- A run of events on one name, with the DNS state and reserved units at
each. -/
noncomputable def Link.run (cfg : Config) (host : Host) :
    Link → List (State × Nat × LinkEvent) → Link × List Input × List TcpCall
  | k, [] => (k, [], [])
  | k, (s, reserved, ev) :: rest =>
    let r := k.step cfg host s reserved ev
    let r' := r.1.run cfg host rest
    (r'.1, r.2.1 ++ r'.2.1, r.2.2 ++ r'.2.2)

/-- The inputs that carry a frame: a message or a malformed message. -/
def isRead : Input → Bool
  | .message _ _ _ | .malformed _ _ => true
  | _ => false

/-! ### Every input the adapter hands DNS is accepted -/

theorem lost_below (cfg : Config) (s : State) (k : Link) {i : Input} (hi : i ∈ k.lost) :
    InputBelow cfg s i := by
  unfold Link.lost at hi
  split at hi
  · rw [List.mem_singleton.mp hi]; trivial
  · split at hi
    · rw [List.mem_singleton.mp hi]; trivial
    · cases hi

theorem step_inputs_below {cfg : Config} {host : Host}
    (hd : ∀ r b, Delivers r b (host.deliver r b)) (s : State) (reserved : Nat) (k : Link)
    (ev : LinkEvent) {i : Input} (hi : i ∈ (k.step cfg host s reserved ev).2.1) :
    InputBelow cfg s i := by
  cases ev with
  | poll =>
    simp only [Link.step] at hi
    split at hi
    · split at hi
      · rename_i b rest hframe
        split at hi
        · rename_i hroom
          rw [List.mem_singleton.mp hi]
          exact delivers_tcp_admitted (linkSlots_room hroom) (readFrame_body_bound hframe)
            (hd _ _)
        · exact absurd hi List.not_mem_nil
      · split at hi
        · rw [List.mem_singleton.mp hi]; trivial
        · exact absurd hi List.not_mem_nil
    · exact absurd hi List.not_mem_nil
  | effect e =>
    cases e <;> simp only [Link.step] at hi <;> repeat' (split at hi)
    all_goals first
      | exact absurd hi List.not_mem_nil
      | exact lost_below cfg s k hi
      | rwa [List.mem_singleton.mp hi]
  | writeAnswer a =>
    simp only [Link.step, Link.answer] at hi
    repeat' (split at hi)
    all_goals first
      | exact absurd hi List.not_mem_nil
      | exact lost_below cfg s k hi
  | sendRoom =>
    simp only [Link.step] at hi
    repeat' (split at hi)
    all_goals exact absurd hi List.not_mem_nil
  | openAnswer e =>
    cases e <;> simp only [Link.step] at hi <;> repeat' (split at hi)
    all_goals first
      | exact absurd hi List.not_mem_nil
      | exact lost_below cfg s k hi
  | write o =>
    simp only [Link.step] at hi
    repeat' (split at hi)
    all_goals exact absurd hi List.not_mem_nil
  | close =>
    simp only [Link.step] at hi
    repeat' (split at hi)
    all_goals exact absurd hi List.not_mem_nil

/-- Split an adapter step into the cases of `Link.step`. -/
syntax "link_cases " ident : tactic
macro_rules
  | `(tactic| link_cases $ev) => `(tactic|
      (cases $ev:ident;
       all_goals (first | (rename_i e; cases (e : TcpSpec.Effect)) | skip);
       all_goals (first | (rename_i r; cases (r : TcpSpec.Error)) | skip);
       all_goals simp only [Link.step, Link.answer];
       all_goals repeat' split))

theorem lost_length (k : Link) : k.lost.length ≤ 1 := by
  unfold Link.lost
  repeat' split
  all_goals simp

/-- One event hands DNS at most one input, checked against the DNS state
the event saw. -/
theorem step_inputs_length (cfg : Config) (host : Host) (s : State) (reserved : Nat)
    (k : Link) (ev : LinkEvent) : (k.step cfg host s reserved ev).2.1.length ≤ 1 := by
  link_cases ev
  all_goals first | exact lost_length k | simp

/-- Every input the adapter hands DNS is one the engine accepts, and the
engine has a step for it. -/
theorem dns_accepts_tcp {cfg : Config} (hc : Admitted cfg) {host : Host}
    (hd : ∀ r b, Delivers r b (host.deliver r b)) {s : State} (hs : Reachable cfg s)
    (reserved : Nat) (k : Link) (ev : LinkEvent) {i : Input}
    (hi : i ∈ (k.step cfg host s reserved ev).2.1) :
    InputBelow cfg s i ∧ ∃ o t, Transition cfg s i o t :=
  have hb := step_inputs_below hd s reserved k ev hi
  ⟨hb, reachable_accepts hc hs hb⟩

theorem openLink_inputs_below (cfg : Config) (s : State) (key : Nat) (l r : Endpoint)
    {i : Input} (hi : i ∈ (openLink key l r).2.1) : InputBelow cfg s i := by
  unfold openLink at hi
  split at hi
  · exact absurd hi List.not_mem_nil
  · rw [List.mem_singleton.mp hi]; trivial

theorem deliver_isRead {host : Host} (hd : ∀ r b, Delivers r b (host.deliver r b))
    (r : Route) (b : Bytes) : isRead (host.deliver r b) = true := by
  have h := hd r b
  generalize host.deliver r b = i at h
  cases i <;> first | rfl | exact h.elim

theorem deliver_ne_connectFailed {host : Host} (hd : ∀ r b, Delivers r b (host.deliver r b))
    (route : Route) (b : Bytes) (l r : Endpoint) : host.deliver route b ≠ .connectFailed l r := by
  intro h
  have := hd route b
  rw [h] at this
  exact this.elim

/-- A failed open is reported only for the open the adapter made on this
name, before TCP confirmed it. -/
theorem step_connectFailed {cfg : Config} {host : Host}
    (hd : ∀ r b, Delivers r b (host.deliver r b)) (s : State) (reserved : Nat) (k : Link)
    (ev : LinkEvent) {l r : Endpoint}
    (hi : Input.connectFailed l r ∈ (k.step cfg host s reserved ev).2.1) :
    k.client = true ∧ k.up = false ∧ l = k.localEndpoint ∧ r = k.remote := by
  have lost : Input.connectFailed l r ∈ k.lost →
      k.client = true ∧ k.up = false ∧ l = k.localEndpoint ∧ r = k.remote := by
    intro h
    unfold Link.lost at h
    split at h
    · simp at h
    · split at h
      · simp only [List.mem_singleton, Input.connectFailed.injEq] at h
        rename_i hup hcl
        exact ⟨by simpa using hcl, by simpa using hup, h.1, h.2⟩
      · exact absurd h List.not_mem_nil
  revert hi
  link_cases ev
  all_goals intro hi
  all_goals first
    | exact absurd hi List.not_mem_nil
    | exact lost hi
    | (simp at hi; done)
    | exact absurd (List.mem_singleton.mp hi).symm (deliver_ne_connectFailed hd _ _ _ _)

/-! ### Writes: a refused SEND is kept and retried -/

/-- TCP's refusal of a SEND for lack of buffer room hands DNS nothing, so
the DNS connection, its held questions and its queued replies are as they
were, and the adapter keeps the connection and every waiting write. -/
theorem refused_write_kept (cfg : Config) (host : Host) (s : State) (reserved : Nat)
    (k : Link) (hk : k.ended = false) (hw : k.writes ≠ []) :
    k.step cfg host s reserved (.writeAnswer [.error .resources]) =
      ({ k with blocked := true }, [], []) := by
  simp [Link.step, Link.answer, hk, hw]

/-- A write no longer than the segment limit is one segment: its whole
owned range. -/
theorem cut_whole {limit : Nat} {out : Bytes} (nonempty : out ≠ [])
    (small : out.length ≤ limit) :
    ByteStream.Transfer.cut limit ⟨out, out.length⟩ = some (ownedRange out, none) := by
  have positive : 0 < limit := by
    have := List.length_pos_iff.mpr nonempty
    omega
  simp [ByteStream.Transfer.cut, ByteStream.Transfer.remainder, ownedRange, positive, nonempty,
    List.take_of_length_le small, List.drop_eq_nil_of_le small]

/-- A refused segment is offered again, the same range, when TCP has room
for it: the refusal and `sendRoom` change nothing but the SEND, which is
the head segment again. -/
theorem refused_segment_retried (cfg : Config) (host : Host) (k : Link)
    (hk : k.ended = false) (hw : k.writes ≠ []) (s₀ s₁ : State) (r₀ r₁ : Nat) :
    k.run cfg host [(s₀, r₀, .writeAnswer [.error .resources]), (s₁, r₁, .sendRoom)] =
      ({ k with blocked := false }, [], k.sendHead) := by
  simp [Link.run, Link.step, Link.answer, hk, hw]
  rfl

/-- The refused write is offered again, the same octets, when TCP has room
for it, and it is accepted once: TCP taking the range (an empty answer)
moves exactly those octets from the waiting writes to the accepted ones.
A write that fits one segment crosses as its whole owned range. -/
theorem refused_write_retried (cfg : Config) (host : Host) (k : Link) (hk : k.ended = false)
    (hc : k.closing = false) (out : Bytes) (hw : k.writes = [out])
    (hs : k.sent = 0) (nonempty : out ≠ []) (small : out.length ≤ k.segment)
    (s₀ s₁ s₂ : State) (r₀ r₁ r₂ : Nat) :
    k.run cfg host [(s₀, r₀, .writeAnswer [.error .resources]),
        (s₁, r₁, .sendRoom), (s₂, r₂, .writeAnswer [])] =
      ({ k with writes := [], blocked := false, accepted := k.accepted ++ [out] }, [],
        [.write k.key (ownedRange out)]) := by
  have whole := cut_whole nonempty small
  cases k
  simp_all [Link.run, Link.step, Link.answer, Link.sendHead, Link.headSegment]

/-- The same run against TCP itself: the adapter's SEND of `out` is refused
by a TCP without send-buffer room and changes nothing there; once TCP has
room, the repeated SEND queues exactly `out` in TCP, and TCP's answers,
fed back to the adapter, move `out` to the accepted writes, once. -/
theorem refused_write_retried_tcp (cfg : Config) (host : Host) (k : Link)
    (hk : k.ended = false) (hc : k.closing = false) (out : Bytes) (hw : k.writes = [out])
    (hs : k.sent = 0) (small : out.length ≤ k.segment)
    (nonempty : out ≠ []) (t₀ t₁ : TcpSpec.Tcb) (c₀ c₁ : TcpSpec.Choice)
    (w₀ : TcpSpec.writable t₀.state) (n₀ : t₀.closeQueued = false) (full : ¬ SendRoom t₀ out)
    (w₁ : TcpSpec.writable t₁.state) (n₁ : t₁.closeQueued = false) (room : SendRoom t₁ out)
    (s₀ s₁ s₂ : State) (r₀ r₁ r₂ : Nat) :
    (TcpSpec.stepCore t₀ c₀ (.write (ownedRange out) false)).1 = t₀ ∧
    (TcpSpec.stepCore t₁ c₁ (.write (ownedRange out) false)).1.unsent = t₁.unsent ++ out ∧
    k.run cfg host [(s₀, r₀, .writeAnswer (TcpSpec.stepCore t₀ c₀ (.write (ownedRange out) false)).2.1),
        (s₁, r₁, .sendRoom),
        (s₂, r₂, .writeAnswer (TcpSpec.stepCore t₁ c₁ (.write (ownedRange out) false)).2.1)] =
      ({ k with writes := [], blocked := false, accepted := k.accepted ++ [out] }, [],
        [.write k.key (ownedRange out)]) := by
  rw [tcp_full_refuses t₀ c₀ (ownedRange out) nonempty w₀ n₀ full,
    tcp_room_accepts t₁ c₁ (ownedRange out) nonempty w₁ n₁ room]
  exact ⟨rfl, rfl,
    refused_write_retried cfg host k hk hc out hw hs nonempty small s₀ s₁ s₂ r₀ r₁ r₂⟩

/-! ### Writes larger than a segment: cut, queued whole, completed -/

/-- The SENDs a range of a write needs: cut in order to the segment limit
with the shared `ByteStream.Transfer.cut`, each keeping the write's full
buffer charge. -/
def segments (limit : Nat) (span : ByteStream.Service.Range) : List ByteStream.Service.Range :=
  match _taken : ByteStream.Transfer.cut limit span with
  | none => []
  | some (front, none) => [front]
  | some (front, some rest) => front :: segments limit rest
termination_by span.bytes.length
decreasing_by
  have := ByteStream.Transfer.cut_shortens _taken
  simpa [ByteStream.Transfer.remainingBytes] using this

/-- The segments are the octets, in order. -/
theorem segments_contents {limit : Nat} (positive : 0 < limit) :
    ∀ span : ByteStream.Service.Range,
      ByteStream.Transfer.contents (segments limit span) = span.bytes := by
  intro span
  induction hn : span.bytes.length using Nat.strong_induction_on generalizing span with
  | _ n ih =>
    rw [segments]
    split
    · rename_i none
      unfold ByteStream.Transfer.cut at none
      split at none
      · cases none
      · rename_i blocked
        have empty : span.bytes = [] := by
          by_contra nonempty
          exact blocked ⟨positive, nonempty⟩
        simp [ByteStream.Transfer.contents, empty]
    · rename_i front taken
      have := ByteStream.Transfer.cut_conserves taken
      simpa [ByteStream.Transfer.contents, ByteStream.Transfer.remainingBytes] using this
    · rename_i front rest taken
      have conserved := ByteStream.Transfer.cut_conserves taken
      have shorter := ByteStream.Transfer.cut_shortens taken
      simp only [ByteStream.Transfer.remainingBytes, Option.map_some, Option.getD_some]
        at conserved shorter
      have tail := ih rest.bytes.length (hn ▸ shorter) rest rfl
      simp only [ByteStream.Transfer.contents, List.flatMap_cons] at tail ⊢
      rw [tail, conserved]

/-- The segments of what a cut left over. -/
def restSegments (limit : Nat) :
    Option ByteStream.Service.Range → List ByteStream.Service.Range
  | none => []
  | some tail => segments limit tail

/-- Every segment fits the per-range limits: nonempty, at most the segment
limit, and charged to a buffer within the backing limit. -/
theorem segments_fit {limits : ByteStream.Ownership.Limits} :
    ∀ span : ByteStream.Service.Range, span.backing ≤ limits.backing →
      ∀ r ∈ segments limits.segment span, r.footprint.Fits limits := by
  intro span
  induction hn : span.bytes.length using Nat.strong_induction_on generalizing span with
  | _ n ih =>
    intro backing r member
    rw [segments] at member
    split at member
    · cases member
    · rename_i front taken
      simp only [List.mem_singleton] at member
      subst member
      exact ByteStream.Transfer.cut_fits backing taken
    · rename_i front rest taken
      rcases List.mem_cons.mp member with same | member
      · subst same
        exact ByteStream.Transfer.cut_fits backing taken
      · have shorter := ByteStream.Transfer.cut_shortens taken
        simp only [ByteStream.Transfer.remainingBytes, Option.map_some, Option.getD_some]
          at shorter
        have same := (ByteStream.Transfer.cut_bounds taken).2.2.2.2 rest rfl
        exact ih rest.bytes.length (hn ▸ shorter) rest rfl (same ▸ backing) r member

/-- Every segment of a write fits TCP: nonempty, and, with the segment
limit at most TCP's send capacity, it has room in a drained send buffer. -/
theorem segments_fit_tcp {limit : Nat} {span : ByteStream.Service.Range}
    {r : ByteStream.Service.Range} (member : r ∈ segments limit span) (t : TcpSpec.Tcb)
    (fits : limit ≤ t.sendCapacity) (empty : t.unsent = []) (acked : t.sndNext = t.sndUna) :
    r.bytes ≠ [] ∧ r.bytes.length ≤ limit ∧ SendRoom t r.bytes := by
  have fit := segments_fit (limits := ⟨0, 0, limit, span.backing⟩) span (Nat.le_refl _) r member
  obtain ⟨positive, size, _⟩ := fit
  change 0 < r.bytes.length at positive
  change r.bytes.length ≤ limit at size
  refine ⟨List.length_pos_iff.mp positive, size, ?_⟩
  unfold SendRoom
  simp only [empty, acked, List.length_nil, Int.sub_self, Int.toNat_zero]
  omega

/-- TCP's send buffer drained from `t` to `t'`: everything queued was sent
and acknowledged, the capacity is the same, and the connection still takes
SENDs. -/
def Drained (t t' : TcpSpec.Tcb) : Prop :=
  t'.unsent = [] ∧ t'.sndNext = t'.sndUna ∧ t'.sendCapacity = t.sendCapacity ∧
    TcpSpec.writable t'.state ∧ t'.closeQueued = false

/-- One SEND of the adapter and TCP's step on it. -/
structure Round where
  before : TcpSpec.Tcb
  range : ByteStream.Service.Range
  after : TcpSpec.Tcb
  answer : List TcpSpec.Effect

/-- TCP took the range: its answer is empty. -/
def Round.taken (r : Round) : Bool := r.answer.isEmpty

/-- The adapter and TCP after a run of SENDs: the adapter's events, the
inputs DNS got and the calls TCP got from them, and every SEND with TCP's
step on it. -/
structure Pumped where
  link : Link
  tcb : TcpSpec.Tcb
  events : List LinkEvent
  inputs : List Input
  calls : List TcpCall
  rounds : List Round

/-- The adapter's SEND of the head segment against TCP, `n` times. TCP
steps on the segment (`TcpSpec.stepCore`), and its answer goes back to the
adapter. If TCP refused it, TCP's send buffer drains to `drain` of TCP's
state, the adapter is offered `sendRoom`, and TCP steps on the repeated
SEND. -/
noncomputable def pump (cfg : Config) (host : Host) (s : State) (reserved : Nat)
    (choice : TcpSpec.Choice) (drain : TcpSpec.Tcb → TcpSpec.Tcb) :
    Nat → Link → TcpSpec.Tcb → Pumped
  | 0, k, t => ⟨k, t, [], [], [], []⟩
  | n + 1, k, t =>
    match k.headSegment with
    | none => ⟨k, t, [], [], [], []⟩
    | some seg =>
      let r := TcpSpec.stepCore t choice (.write seg false)
      let a := k.step cfg host s reserved (.writeAnswer r.2.1)
      match r.2.1 with
      | [] =>
        let p := pump cfg host s reserved choice drain n a.1 r.1
        ⟨p.link, p.tcb, .writeAnswer r.2.1 :: p.events, a.2.1 ++ p.inputs, a.2.2 ++ p.calls,
          ⟨t, seg, r.1, r.2.1⟩ :: p.rounds⟩
      | _ =>
        let t' := drain r.1
        let b := a.1.step cfg host s reserved .sendRoom
        let r' := TcpSpec.stepCore t' choice (.write seg false)
        let c := b.1.step cfg host s reserved (.writeAnswer r'.2.1)
        let p := pump cfg host s reserved choice drain n c.1 r'.1
        ⟨p.link, p.tcb, .writeAnswer r.2.1 :: .sendRoom :: .writeAnswer r'.2.1 :: p.events,
          a.2.1 ++ b.2.1 ++ c.2.1 ++ p.inputs, a.2.2 ++ b.2.2 ++ c.2.2 ++ p.calls,
          ⟨t, seg, r.1, r.2.1⟩ :: ⟨t', seg, r'.1, r'.2.1⟩ :: p.rounds⟩

/-- The pumped run is the adapter's own run on its events. -/
theorem pump_run (cfg : Config) (host : Host) (s : State) (reserved : Nat)
    (choice : TcpSpec.Choice) (drain : TcpSpec.Tcb → TcpSpec.Tcb) :
    ∀ n k t, k.run cfg host ((pump cfg host s reserved choice drain n k t).events.map
        fun e => (s, reserved, e)) =
      ((pump cfg host s reserved choice drain n k t).link,
        (pump cfg host s reserved choice drain n k t).inputs,
        (pump cfg host s reserved choice drain n k t).calls)
  | 0, k, t => by simp [pump, Link.run]
  | n + 1, k, t => by
    rw [pump]
    split
    · simp [Link.run]
    · dsimp only
      split
      · simp only [List.map, Link.run, pump_run cfg host s reserved choice drain n]
      · simp only [List.map, Link.run, pump_run cfg host s reserved choice drain n,
          List.append_assoc]

/-- Every round is TCP's own step on the range the adapter sent. -/
theorem pump_rounds_tcp (cfg : Config) (host : Host) (s : State) (reserved : Nat)
    (choice : TcpSpec.Choice) (drain : TcpSpec.Tcb → TcpSpec.Tcb) :
    ∀ n k t, ∀ rd ∈ (pump cfg host s reserved choice drain n k t).rounds,
      rd.after = (TcpSpec.stepCore rd.before choice (.write rd.range false)).1 ∧
        rd.answer = (TcpSpec.stepCore rd.before choice (.write rd.range false)).2.1
  | 0, k, t => by simp [pump]
  | n + 1, k, t => by
    rw [pump]
    split
    · simp
    · dsimp only
      split
      · intro rd member
        rcases List.mem_cons.mp member with same | member
        · subst same; exact ⟨rfl, rfl⟩
        · exact pump_rounds_tcp cfg host s reserved choice drain n _ _ rd member
      · intro rd member
        rcases List.mem_cons.mp member with same | member
        · subst same; exact ⟨rfl, rfl⟩
        rcases List.mem_cons.mp member with same | member
        · subst same; exact ⟨rfl, rfl⟩
        · exact pump_rounds_tcp cfg host s reserved choice drain n _ _ rd member

/-- After a cut that leaves octets, the rest is the head write without the
octets TCP took. -/
theorem cut_rest {limit sent : Nat} {out : Bytes} {front tail : ByteStream.Service.Range}
    (taken : ByteStream.Transfer.cut limit ⟨out.drop sent, out.length⟩ = some (front, some tail)) :
    tail = ⟨out.drop (sent + front.bytes.length), out.length⟩ ∧
      sent + front.bytes.length < out.length := by
  have conserved := ByteStream.Transfer.cut_conserves taken
  simp only [ByteStream.Transfer.remainingBytes, Option.map_some, Option.getD_some] at conserved
  have backing := (ByteStream.Transfer.cut_bounds taken).2.2.2.2 tail rfl
  have nonempty : tail.bytes ≠ [] := by
    unfold ByteStream.Transfer.cut ByteStream.Transfer.remainder at taken
    split at taken
    · split at taken
      · cases taken
      · cases taken
        simp_all
    · cases taken
  have bytes : tail.bytes = out.drop (sent + front.bytes.length) := by
    have := congrArg (List.drop front.bytes.length) conserved
    rw [List.drop_left, List.drop_drop] at this
    rw [this, Nat.add_comm]
  have lengths := congrArg List.length conserved
  simp only [List.length_append, List.length_drop] at lengths
  have := List.length_pos_iff.mpr nonempty
  refine ⟨?_, by omega⟩
  cases tail
  simp_all

/-- TCP taking the head segment of a sole write: with octets left, `sent`
grows by the segment and the next segment is sent; otherwise the write is
accepted and nothing more is sent. -/
theorem answer_taken {k : Link} {out : Bytes} (hk : k.ended = false) (hc : k.closing = false)
    (hw : k.writes = [out]) {front : ByteStream.Service.Range}
    {rest : Option ByteStream.Service.Range}
    (taken : ByteStream.Transfer.cut k.segment ⟨out.drop k.sent, out.length⟩ =
      some (front, rest)) :
    k.answer [] =
      match rest with
      | some _ =>
        ({ k with sent := k.sent + front.bytes.length, blocked := false }, [],
          ({ k with sent := k.sent + front.bytes.length, blocked := false } : Link).sendHead)
      | none =>
        ({ k with writes := [], sent := 0, blocked := false, accepted := k.accepted ++ [out] },
          [], []) := by
  cases rest <;> simp [Link.answer, hw, hk, hc, taken]

/-- Progress. A sole waiting write whose head segment is outstanding, on a
TCP that takes SENDs with a segment limit at most its send capacity: if
TCP's send buffer drains after every refusal (`Drained`), then within as
many rounds as octets remain, TCP has taken every remaining octet. The
ranges TCP took are exactly the write's remaining segments, in order, so
TCP queued exactly the remaining octets; every SEND TCP got is one the
adapter issued, in order; TCP appended each taken range to its unsent
octets; DNS got no input; and the adapter holds the write as accepted. -/
theorem write_completes (cfg : Config) (host : Host) (s : State) (reserved : Nat)
    (choice : TcpSpec.Choice) (drain : TcpSpec.Tcb → TcpSpec.Tcb)
    (drains : ∀ t : TcpSpec.Tcb, TcpSpec.writable t.state → t.closeQueued = false →
      Drained t (drain t))
    (out : Bytes) :
    ∀ (n : Nat) (k : Link) (t : TcpSpec.Tcb), k.ended = false → k.closing = false →
      k.writes = [out] → k.sent < out.length → 0 < k.segment →
      k.segment ≤ t.sendCapacity → TcpSpec.writable t.state → t.closeQueued = false →
      out.length - k.sent ≤ n →
      let p := pump cfg host s reserved choice drain n k t
      p.link = { k with writes := [], sent := 0, blocked := false,
                        accepted := k.accepted ++ [out] } ∧
        p.inputs = [] ∧
        (p.rounds.filter Round.taken).map Round.range =
          segments k.segment ⟨out.drop k.sent, out.length⟩ ∧
        p.rounds.map (fun rd => TcpCall.write k.key rd.range) = k.sendHead ++ p.calls ∧
        ∀ rd ∈ p.rounds, rd.range ∈ segments k.segment ⟨out.drop k.sent, out.length⟩ ∧
          (rd.taken = true → rd.after.unsent = rd.before.unsent ++ rd.range.bytes) := by
  intro n
  induction n with
  | zero =>
    intro k t _ _ _ hs _ _ _ _ fuel
    omega
  | succ n ih =>
    intro k t hk hc hw hs positive fits w nc fuel
    have nonempty : (out.drop k.sent) ≠ [] := by
      intro empty
      rw [List.drop_eq_nil_iff] at empty
      omega
    obtain ⟨seg, rest, taken⟩ := ByteStream.Transfer.cut_exists (span := ⟨out.drop k.sent, out.length⟩)
      positive nonempty
    have head : k.headSegment = some seg := by simp [Link.headSegment, hw, taken]
    have send : k.sendHead = [.write k.key seg] := by simp [Link.sendHead, head]
    have segs : segments k.segment ⟨out.drop k.sent, out.length⟩ =
        seg :: restSegments k.segment rest := by
      rw [segments]
      split
      · rename_i none
        rw [taken] at none
        cases none
      · rename_i front same
        rw [taken] at same
        cases same
        rfl
      · rename_i front tail same
        rw [taken] at same
        cases same
        rfl
    have segFits := (ByteStream.Transfer.cut_bounds taken).1
    have segBytes : seg.bytes ≠ [] := List.length_pos_iff.mp segFits
    have segSmall := (ByteStream.Transfer.cut_bounds taken).2.1
    have headIn : seg ∈ segments k.segment ⟨out.drop k.sent, out.length⟩ := by
      rw [segs]; exact List.mem_cons_self
    -- TCP took `seg` from TCB `tb`: the rest of the run on link `kb`.
    have afterTake : ∀ (kb : Link) (tb : TcpSpec.Tcb), kb.ended = false →
        kb.closing = false → kb.writes = [out] → kb.sent = k.sent → kb.segment = k.segment →
        kb.key = k.key → k.segment ≤ tb.sendCapacity → TcpSpec.writable tb.state →
        tb.closeQueued = false →
        let a := kb.step cfg host s reserved (.writeAnswer [])
        let p := pump cfg host s reserved choice drain n a.1
          { tb with unsent := tb.unsent ++ seg.bytes }
        p.link = { kb with writes := [], sent := 0, blocked := false,
                           accepted := kb.accepted ++ [out] } ∧
          a.2.1 ++ p.inputs = [] ∧
          (p.rounds.filter Round.taken).map Round.range = restSegments k.segment rest ∧
          p.rounds.map (fun rd => TcpCall.write k.key rd.range) = a.2.2 ++ p.calls ∧
          ∀ rd ∈ p.rounds, rd.range ∈ segments k.segment ⟨out.drop k.sent, out.length⟩ ∧
            (rd.taken = true → rd.after.unsent = rd.before.unsent ++ rd.range.bytes) := by
      intro kb tb hkb hcb hwb hsb hgb hkey fitsb wb nb
      have takenb : ByteStream.Transfer.cut kb.segment ⟨out.drop kb.sent, out.length⟩ =
          some (seg, rest) := by rw [hsb, hgb]; exact taken
      have ans := answer_taken hkb hcb hwb takenb
      have stepAns : kb.step cfg host s reserved (.writeAnswer []) = kb.answer [] := by
        simp only [Link.step]
      dsimp only
      rw [stepAns, ans]
      cases rest with
      | none =>
        have done : ({ kb with writes := [], sent := 0, blocked := false,
                               accepted := kb.accepted ++ [out] } : Link).headSegment = none :=
          rfl
        cases n with
        | zero => simp [pump, restSegments]
        | succ m => simp [pump, done, restSegments]
      | some tail =>
        obtain ⟨tailEq, more⟩ := cut_rest taken
        have sub := ih { kb with sent := kb.sent + seg.bytes.length, blocked := false }
          { tb with unsent := tb.unsent ++ seg.bytes } hkb hcb hwb
          (by simp only [hsb]; exact more) (by simp only [hgb]; exact positive)
          (by simp only [hgb]; exact fitsb) wb nb (by simp only [hsb]; omega)
        dsimp only at sub
        obtain ⟨l1, l2, l3, l4, l5⟩ := sub
        have tailSegs : segments kb.segment ⟨out.drop (kb.sent + seg.bytes.length), out.length⟩ =
            segments k.segment tail := by rw [tailEq, hsb, hgb]
        refine ⟨l1, by simpa using l2, ?_, ?_, ?_⟩
        · rw [l3, tailSegs]; rfl
        · rw [← hkey, l4]
        · intro rd member
          obtain ⟨inSegs, app⟩ := l5 rd member
          refine ⟨?_, app⟩
          rw [segs]
          apply List.mem_cons_of_mem
          show rd.range ∈ segments k.segment tail
          rw [← tailSegs]
          exact inSegs
    dsimp only
    by_cases room : SendRoom t seg.bytes
    · have step := tcp_room_accepts t choice seg segBytes w nc room
      have after := afterTake k t hk hc hw rfl rfl rfl fits w nc
      dsimp only at after
      obtain ⟨l1, l2, l3, l4, l5⟩ := after
      rw [pump]
      simp only [head, step]
      refine ⟨l1, l2, ?_, ?_, ?_⟩
      · rw [List.filter_cons_of_pos (by rfl), List.map_cons, l3, segs]
      · rw [List.map_cons, l4, send]
        rfl
      · intro rd member
        rcases List.mem_cons.mp member with same | member
        · subst same
          exact ⟨headIn, fun _ => rfl⟩
        · exact l5 rd member
    · have refuse := tcp_full_refuses t choice seg segBytes w nc room
      obtain ⟨d1, d2, d3, d4, d5⟩ := drains t w nc
      have room' : SendRoom (drain t) seg.bytes := by
        unfold SendRoom
        simp only [d1, d2, d3, List.length_nil, Int.sub_self, Int.toNat_zero]
        omega
      have step' := tcp_room_accepts (drain t) choice seg segBytes d4 d5 room'
      have hw' : k.writes ≠ [] := by simp [hw]
      have blocked := refused_write_kept cfg host s reserved k hk hw'
      have retried : ({ k with blocked := true } : Link).step cfg host s reserved .sendRoom =
          ({ k with blocked := false }, [], k.sendHead) := by
        simp [Link.step, hk]
        rfl
      have after := afterTake { k with blocked := false } (drain t) hk hc hw rfl rfl rfl
        (by rw [d3]; exact fits) d4 d5
      dsimp only at after
      obtain ⟨l1, l2, l3, l4, l5⟩ := after
      rw [pump]
      simp only [head, refuse, blocked, retried, step']
      refine ⟨l1, by simpa using l2, ?_, ?_, ?_⟩
      · rw [List.filter_cons_of_neg (by simp [Round.taken]), List.filter_cons_of_pos (by rfl),
          List.map_cons, l3, segs]
      · rw [List.map_cons, List.map_cons, l4, send]
        rfl
      · intro rd member
        rcases List.mem_cons.mp member with same | member
        · subst same
          exact ⟨headIn, fun h => by simp [Round.taken] at h⟩
        rcases List.mem_cons.mp member with same | member
        · subst same
          exact ⟨headIn, fun _ => rfl⟩
        · exact l5 rd member

/-- Every message up to the largest DNS-over-TCP message is queued whole.
DNS writes a frame (a 2-octet length and up to 65535 octets, RFC 1035
section 4.2.2) on a link with no waiting write; the adapter SENDs its first
segment at once. Against a TCP that takes SENDs, with a positive segment
limit at most its send capacity, and whose send buffer drains after every
refusal, the run of at most as many rounds as the frame has octets ends
with the frame accepted and no write waiting. The ranges TCP took are the
frame's segments, so TCP queued exactly the frame's octets, in order; each
segment fits the limits and has room in a drained TCP; every SEND TCP got
is one the adapter issued, in order; TCP appended each taken range to its
unsent octets; and DNS got no input. -/
theorem dns_write_queued (cfg : Config) (host : Host) (s : State) (reserved : Nat)
    (choice : TcpSpec.Choice) (drain : TcpSpec.Tcb → TcpSpec.Tcb)
    (drains : ∀ t : TcpSpec.Tcb, TcpSpec.writable t.state → t.closeQueued = false →
      Drained t (drain t))
    (k : Link) (hk : k.ended = false) (hc : k.closing = false) (hw : k.writes = [])
    (positive : 0 < k.segment) (b : Bytes) (size : b.length < 2 ^ 16)
    (t : TcpSpec.Tcb) (fits : k.segment ≤ t.sendCapacity) (w : TcpSpec.writable t.state)
    (nc : t.closeQueued = false) :
    let out := Dns.tcpFrame b
    let first := k.step cfg host s reserved (.write out)
    let p := pump cfg host s reserved choice drain out.length first.1 t
    first.2.1 ++ p.inputs = [] ∧
      p.link.writes = [] ∧ p.link.accepted = k.accepted ++ [out] ∧ p.link.ended = false ∧
      ByteStream.Transfer.contents ((p.rounds.filter Round.taken).map Round.range) = out ∧
      (∀ rd ∈ p.rounds, rd.range.footprint.Fits ⟨0, 0, k.segment, out.length⟩ ∧
        (∀ t' : TcpSpec.Tcb, k.segment ≤ t'.sendCapacity → t'.unsent = [] →
          t'.sndNext = t'.sndUna → SendRoom t' rd.range.bytes)) ∧
      p.rounds.map (fun rd => TcpCall.write k.key rd.range) = first.2.2 ++ p.calls ∧
      (∀ rd ∈ p.rounds,
        rd.after = (TcpSpec.stepCore rd.before choice (.write rd.range false)).1 ∧
        rd.answer = (TcpSpec.stepCore rd.before choice (.write rd.range false)).2.1 ∧
        (rd.taken = true → rd.after.unsent = rd.before.unsent ++ rd.range.bytes)) := by
  dsimp only
  have frameLength : (Dns.tcpFrame b).length = 2 + b.length := by
    simp [Dns.tcpFrame, Dns.beBytes]
    omega
  let k' : Link :=
    { k with writes := [Dns.tcpFrame b], sent := 0, submitted := k.submitted ++ [Dns.tcpFrame b] }
  have firstEq : k.step cfg host s reserved (.write (Dns.tcpFrame b)) = (k', [], k'.sendHead) := by
    simp [Link.step, hk, hw, k']
  rw [firstEq]
  dsimp only
  have done := write_completes cfg host s reserved choice drain drains (Dns.tcpFrame b)
    (Dns.tcpFrame b).length k' t hk hc rfl (by show 0 < _; omega) positive fits w nc
    (by omega)
  dsimp only at done
  obtain ⟨l1, l2, l3, l4, l5⟩ := done
  have l3' : ((pump cfg host s reserved choice drain (Dns.tcpFrame b).length k' t).rounds.filter
      Round.taken).map Round.range = segments k.segment (ownedRange (Dns.tcpFrame b)) := l3
  have l5' : ∀ rd ∈ (pump cfg host s reserved choice drain (Dns.tcpFrame b).length k' t).rounds,
      rd.range ∈ segments k.segment (ownedRange (Dns.tcpFrame b)) ∧
        (rd.taken = true → rd.after.unsent = rd.before.unsent ++ rd.range.bytes) := l5
  refine ⟨by simpa using l2, by rw [l1], by rw [l1], by rw [l1]; exact hk, ?_, ?_, l4, ?_⟩
  · rw [l3']; exact segments_contents positive _
  · intro rd member
    have inSegs := (l5' rd member).1
    refine ⟨segments_fit (limits := ⟨0, 0, k.segment, (Dns.tcpFrame b).length⟩)
      (ownedRange (Dns.tcpFrame b)) (Nat.le_refl _) rd.range inSegs, ?_⟩
    intro t' fits' empty acked
    exact (segments_fit_tcp inSegs t' fits' empty acked).2.2
  · intro rd member
    obtain ⟨r1, r2⟩ := pump_rounds_tcp cfg host s reserved choice drain _ _ _ rd member
    exact ⟨r1, r2, (l5' rd member).2⟩

/-- Every write the adapter has seen is accepted by TCP or still waiting,
in the order DNS wrote it. -/
def Link.WritesAgree (k : Link) : Prop := k.accepted ++ k.writes = k.submitted

theorem step_writesAgree (cfg : Config) (host : Host) (s : State) (reserved : Nat) (k : Link)
    (ev : LinkEvent) (h : k.WritesAgree) : (k.step cfg host s reserved ev).1.WritesAgree := by
  cases k
  unfold Link.WritesAgree at *
  dsimp only at h
  subst h
  link_cases ev
  all_goals simp_all [Link.finish]

theorem sendHead_mem {k : Link} {j : Nat} {x : ByteStream.Service.Range}
    (hx : TcpCall.write j x ∈ k.sendHead) : j = k.key ∧ k.headSegment = some x := by
  unfold Link.sendHead at hx
  split at hx
  · rename_i r hr
    simp only [List.mem_singleton, TcpCall.write.injEq] at hx
    obtain ⟨rfl, rfl⟩ := hx
    exact ⟨rfl, hr⟩
  · cases hx

/-- A segment of a write: the octets from some offset inside it, at most
`limit` of them, as a range of the write's own buffer. -/
def SegmentOf (limit : Nat) (w : Bytes) (x : ByteStream.Service.Range) : Prop :=
  ∃ n < w.length, x = ⟨(w.drop n).take limit, w.length⟩

theorem headSegment_of {k : Link} {x : ByteStream.Service.Range}
    (h : k.headSegment = some x) : ∃ w ∈ k.writes, SegmentOf k.segment w x := by
  unfold Link.headSegment at h
  split at h
  · rename_i w _ hw
    refine ⟨w, by simp [hw], ?_⟩
    rw [Option.map_eq_some_iff] at h
    obtain ⟨⟨front, rest⟩, taken, rfl⟩ := h
    unfold ByteStream.Transfer.cut at taken
    split at taken
    · rename_i ready
      cases taken
      refine ⟨k.sent, ?_, rfl⟩
      have nonempty := ready.2
      simp only [ne_eq, List.drop_eq_nil_iff, Nat.not_le] at nonempty
      exact nonempty
    · cases taken
  · cases h

/-- A SEND the adapter issues carries the segment now at the head of the
waiting writes, so the octets TCP sees are ones DNS wrote. -/
theorem step_write_call (cfg : Config) (host : Host) (s : State) (reserved : Nat) (k : Link)
    (ev : LinkEvent) {j : Nat} {x : ByteStream.Service.Range}
    (hx : TcpCall.write j x ∈ (k.step cfg host s reserved ev).2.2) :
    j = k.key ∧ (k.step cfg host s reserved ev).1.headSegment = some x := by
  revert hx
  link_cases ev
  all_goals intro hx
  all_goals first
    | exact absurd hx List.not_mem_nil
    | (simp at hx; done)
    | exact sendHead_mem hx

theorem step_segment (cfg : Config) (host : Host) (s : State) (reserved : Nat) (k : Link)
    (ev : LinkEvent) : (k.step cfg host s reserved ev).1.segment = k.segment := by
  link_cases ev
  all_goals rfl

theorem step_submitted (cfg : Config) (host : Host) (s : State) (reserved : Nat) (k : Link)
    (ev : LinkEvent) : ∃ ys, (k.step cfg host s reserved ev).1.submitted = k.submitted ++ ys := by
  link_cases ev
  all_goals first
    | exact ⟨_, rfl⟩
    | (refine ⟨[], ?_⟩; simp [Link.finish])

/-! ### Reads: frames reach DNS in order, none lost or invented -/

/-- The frame at the front of `u` is a frame however the stream continues
after the octets it was read from (RFC 1035 section 4.2.2). -/
theorem readFrame_prefix {u b rest : Bytes} (h : Dns.Interface.readFrame u = some (b, rest)) :
    ∃ head, u = head ++ rest ∧
      ∀ suf, Dns.deframe (head ++ suf) = (b :: (Dns.deframe suf).1, (Dns.deframe suf).2) := by
  unfold Dns.Interface.readFrame at h
  split at h
  · rename_i hc
    cases h
    refine ⟨u.take (2 + Dns.be16 u 0), (List.take_append_drop _ _).symm, fun suf => ?_⟩
    have hlen : (u.take (2 + Dns.be16 u 0)).length = 2 + Dns.be16 u 0 := by
      simp only [List.length_take]; exact Nat.min_eq_left hc.2
    have key : ∀ m, 2 ≤ m → m ≤ u.length → Dns.be16 (u.take m ++ suf) 0 = Dns.be16 u 0 := by
      intro m hm hmu
      simp only [Dns.be16, Dns.slice, List.drop_zero]
      rw [List.take_append_of_le_length (by simp only [List.length_take]; omega), List.take_take,
        Nat.min_eq_left hm]
    have hbe : Dns.be16 (u.take (2 + Dns.be16 u 0) ++ suf) 0 = Dns.be16 u 0 :=
      key _ (by omega) hc.2
    rw [Dns.deframe]
    have hcond : 2 ≤ (u.take (2 + Dns.be16 u 0) ++ suf).length ∧
        2 + Dns.be16 (u.take (2 + Dns.be16 u 0) ++ suf) 0 ≤
          (u.take (2 + Dns.be16 u 0) ++ suf).length := by
      rw [hbe, List.length_append, hlen]; omega
    simp only [hcond, and_self, ↓reduceDIte]
    rw [hbe]
    have hdrop : (u.take (2 + Dns.be16 u 0) ++ suf).drop (2 + Dns.be16 u 0) = suf := by
      rw [List.drop_append_of_le_length (by omega)]
      simp [hlen]
    have hslice : Dns.slice (u.take (2 + Dns.be16 u 0) ++ suf) 2 (Dns.be16 u 0) =
        Dns.slice u 2 (Dns.be16 u 0) := by
      simp only [Dns.slice]
      rw [List.drop_append_of_le_length (by omega),
        List.take_append_of_le_length (by simp only [List.length_drop]; omega),
        List.drop_take]
      simp
    rw [hdrop, hslice]
  · cases h

/-- A frame written whole is read whole. -/
theorem readFrame_tcpFrame {b : Bytes} (h : b.length < 2 ^ 16) (rest : Bytes) :
    Dns.Interface.readFrame (Dns.tcpFrame b ++ rest) = some (b, rest) := by
  have hlen : (Dns.beBytes 2 b.length).length = 2 := by simp [Dns.beBytes]
  have hbe : Dns.be16 (Dns.tcpFrame b ++ rest) 0 = b.length := by
    simpa [Dns.tcpFrame, List.append_assoc] using Dns.Interface.be16_beBytes_two h (b ++ rest)
  unfold Dns.Interface.readFrame
  have hcond : 2 ≤ (Dns.tcpFrame b ++ rest).length ∧
      2 + Dns.be16 (Dns.tcpFrame b ++ rest) 0 ≤ (Dns.tcpFrame b ++ rest).length := by
    rw [hbe]; simp [Dns.tcpFrame, hlen]
  simp only [hcond, and_self, ↓reduceIte]
  rw [hbe]
  have hdrop : (Dns.tcpFrame b ++ rest).drop (2 + b.length) = rest := by
    simp [Dns.tcpFrame, List.append_assoc, List.drop_append, hlen]
  have hslice : Dns.slice (Dns.tcpFrame b ++ rest) 2 b.length = b := by
    simp [Dns.slice, Dns.tcpFrame, List.append_assoc, hlen]
  rw [hdrop, hslice]

theorem lost_isRead (k : Link) : k.lost.filter isRead = [] := by
  unfold Link.lost
  repeat' split
  all_goals rfl

/-- What one event does to the read side: nothing; or TCP delivered octets
`o`; or one complete frame `b` at the front of the unread octets went to
DNS, which had room. -/
theorem step_reads (cfg : Config) (host : Host) (s : State) (reserved : Nat) (k : Link)
    (ev : LinkEvent) :
    let r := k.step cfg host s reserved ev
    r.1.key = k.key ∧
    ((r.1.received = k.received ∧ r.1.unread = k.unread ∧ r.1.framed = k.framed ∧
        r.2.1.filter isRead = []) ∨
      (∃ o, r.1.received = k.received ++ o ∧ r.1.unread = k.unread ++ o ∧
        r.1.framed = k.framed ∧ r.2.1 = []) ∨
      (∃ b rest, Dns.Interface.readFrame k.unread = some (b, rest) ∧
        0 < linkSlots cfg s reserved ∧ r.1.received = k.received ∧ r.1.unread = rest ∧
        r.1.framed = k.framed ++ [b] ∧ r.2.1 = [host.deliver (.tcp k.key) b])) := by
  intro r
  subst r
  link_cases ev
  all_goals first
    | (refine ⟨?_, Or.inl ⟨?_, ?_, ?_, ?_⟩⟩ <;> first | trivial | exact lost_isRead k)
    | (refine ⟨?_, Or.inr (Or.inl ⟨_, rfl, rfl, ?_, ?_⟩)⟩ <;> trivial)
    | (refine ⟨?_, Or.inr (Or.inr ⟨_, _, ‹_›, ‹_›, ?_, ?_, ?_, ?_⟩)⟩ <;> trivial)

/-- The frames handed to DNS, then the frames still unread, are exactly the
frames of the TCP octets received, and the incomplete rest is the same. -/
def Link.ReadAgrees (k : Link) : Prop :=
  ∃ pre, k.received = pre ++ k.unread ∧
    ∀ suf, Dns.deframe (pre ++ suf) = (k.framed ++ (Dns.deframe suf).1, (Dns.deframe suf).2)

theorem Link.ReadAgrees.deframe {k : Link} (h : k.ReadAgrees) :
    Dns.deframe k.received = (k.framed ++ (Dns.deframe k.unread).1, (Dns.deframe k.unread).2) := by
  obtain ⟨pre, hrec, hdef⟩ := h
  rw [hrec, hdef]

theorem step_readAgrees (cfg : Config) (host : Host) (s : State) (reserved : Nat) (k : Link)
    (ev : LinkEvent) (h : k.ReadAgrees) : (k.step cfg host s reserved ev).1.ReadAgrees := by
  obtain ⟨pre, hrec, hdef⟩ := h
  rcases (step_reads cfg host s reserved k ev).2 with
    ⟨h1, h2, h3, _⟩ | ⟨o, h1, h2, h3, _⟩ | ⟨b, rest, hf, _, h1, h2, h3, _⟩
  · exact ⟨pre, by rw [h1, h2]; exact hrec, by rw [h3]; exact hdef⟩
  · exact ⟨pre, by rw [h1, h2, hrec, List.append_assoc], by rw [h3]; exact hdef⟩
  · obtain ⟨head, hu, hhead⟩ := readFrame_prefix hf
    refine ⟨pre ++ head, by rw [h1, h2, hrec, hu, List.append_assoc], fun suf => ?_⟩
    rw [h3, List.append_assoc, hdef, hhead]
    simp

/-- Over any run of events on one name: the read side keeps agreeing with
TCP's octets, and the frame inputs DNS got are the frames added, in order. -/
theorem run_reads {host : Host} (hd : ∀ r b, Delivers r b (host.deliver r b)) (cfg : Config) :
    ∀ (evs : List (State × Nat × LinkEvent)) (k : Link), k.ReadAgrees →
      (k.run cfg host evs).1.ReadAgrees ∧ (k.run cfg host evs).1.key = k.key ∧
      ∃ bs, (k.run cfg host evs).1.framed = k.framed ++ bs ∧
        (k.run cfg host evs).2.1.filter isRead = bs.map (host.deliver (.tcp k.key))
  | [], k, h => ⟨h, rfl, [], by simp [Link.run]⟩
  | (s, reserved, ev) :: rest, k, h => by
    have hstep := step_reads cfg host s reserved k ev
    obtain ⟨ih1, ih2, bs, ih3, ih4⟩ :=
      run_reads hd cfg rest (k.step cfg host s reserved ev).1
        (step_readAgrees cfg host s reserved k ev h)
    simp only [Link.run]
    refine ⟨ih1, ih2.trans hstep.1, ?_⟩
    rw [hstep.1] at ih4
    rcases hstep.2 with ⟨_, _, h3, h4⟩ | ⟨o, _, _, h3, h4⟩ | ⟨b, _, _, _, _, _, h3, h4⟩
    · exact ⟨bs, by rw [ih3, h3], by rw [List.filter_append, h4, ih4]; rfl⟩
    · exact ⟨bs, by rw [ih3, h3], by rw [List.filter_append, h4, ih4]; rfl⟩
    · refine ⟨b :: bs, by rw [ih3, h3]; simp, ?_⟩
      rw [List.filter_append, h4, ih4]
      simp [deliver_isRead hd]

theorem run_writes (cfg : Config) (host : Host) :
    ∀ (evs : List (State × Nat × LinkEvent)) (k : Link), k.WritesAgree →
      (k.run cfg host evs).1.WritesAgree ∧
      (∃ ys, (k.run cfg host evs).1.submitted = k.submitted ++ ys) ∧
      ∀ j x, TcpCall.write j x ∈ (k.run cfg host evs).2.2 →
        j = k.key ∧ ∃ w ∈ (k.run cfg host evs).1.submitted, SegmentOf k.segment w x
  | [], k, h => ⟨h, ⟨[], by simp [Link.run]⟩, fun _ _ hx => by simp [Link.run] at hx⟩
  | (s, reserved, ev) :: rest, k, h => by
    have hw := step_writesAgree cfg host s reserved k ev h
    obtain ⟨ys, hys⟩ := step_submitted cfg host s reserved k ev
    have hkey := (step_reads cfg host s reserved k ev).1
    have hseg := step_segment cfg host s reserved k ev
    obtain ⟨ih1, ⟨zs, ih2⟩, ih3⟩ := run_writes cfg host rest (k.step cfg host s reserved ev).1 hw
    simp only [Link.run]
    refine ⟨ih1, ⟨ys ++ zs, by rw [ih2, hys, List.append_assoc]⟩, fun j x hx => ?_⟩
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨hj, hhead⟩ := step_write_call cfg host s reserved k ev hx
      obtain ⟨w, hmem, hof⟩ := headSegment_of hhead
      refine ⟨hj, w, ?_, hseg ▸ hof⟩
      rw [ih2]
      apply List.mem_append_left
      rw [← hw]
      exact List.mem_append_right _ hmem
    · obtain ⟨hj, hmem⟩ := ih3 j x hx
      exact ⟨hj.trans hkey, hseg ▸ hmem⟩

/-- The DNS observations agree with the TCP events and octets they came
from, over any run on a fresh name:
* the frames DNS received, then the frames still unread, are the frames of
  the octets TCP delivered, and what is left over is the same
  (RFC 1035 section 4.2.2, `Dns.deframe`);
* the frame inputs DNS got are those frames, one input per frame, in order;
* the writes TCP accepted, then the writes still waiting, are the writes
  DNS made, each once and in order;
* every SEND carries a segment of a write DNS made on this name. -/
theorem observations_agree {host : Host} (hd : ∀ r b, Delivers r b (host.deliver r b))
    (cfg : Config) (key : Nat) (l r : Endpoint) (client : Bool) (segment : Nat)
    (evs : List (State × Nat × LinkEvent)) :
    let k : Link := { key, localEndpoint := l, remote := r, client, segment }
    let run := k.run cfg host evs
    Dns.deframe run.1.received =
        (run.1.framed ++ (Dns.deframe run.1.unread).1, (Dns.deframe run.1.unread).2) ∧
      run.2.1.filter isRead = run.1.framed.map (host.deliver (.tcp key)) ∧
      run.1.accepted ++ run.1.writes = run.1.submitted ∧
      ∀ j x, TcpCall.write j x ∈ run.2.2 →
        j = key ∧ ∃ w ∈ run.1.submitted, SegmentOf segment w x := by
  intro k run
  have hread : k.ReadAgrees := ⟨[], rfl, fun suf => by simp [k]⟩
  obtain ⟨h1, _, bs, h3, h4⟩ := run_reads hd cfg evs k hread
  obtain ⟨w1, _, w3⟩ := run_writes cfg host evs k rfl
  refine ⟨h1.deframe, ?_, w1, w3⟩
  rw [h4, h3]
  rfl

/-- Two frames in one TCP delivery, followed by the peer's end of stream:
a poll while DNS has no room reads nothing and keeps both; the next two
polls with room hand DNS the two frames in order. -/
theorem pipelined_frames_after_backpressure (cfg : Config) (host : Host) (k : Link)
    (hk : k.ended = false) (hup : k.up = true) (hu : k.unread = []) (b₁ b₂ : Bytes)
    (h₁ : b₁.length < 2 ^ 16) (h₂ : b₂.length < 2 ^ 16) (s₀ s₁ s₂ : State) (r₀ r₁ r₂ : Nat)
    (full : linkSlots cfg s₀ r₀ = 0) (room₁ : 0 < linkSlots cfg s₁ r₁)
    (room₂ : 0 < linkSlots cfg s₂ r₂) :
    let run := k.run cfg host
      [(s₀, r₀, .effect (.data (ownedRange (Dns.tcpFrame b₁ ++ Dns.tcpFrame b₂)))),
       (s₀, r₀, .effect .endOfStream), (s₀, r₀, .poll), (s₁, r₁, .poll), (s₂, r₂, .poll)]
    run.2.1 = [host.deliver (.tcp k.key) b₁, host.deliver (.tcp k.key) b₂] ∧ run.2.2 = [] ∧
      run.1.unread = [] ∧ run.1.framed = k.framed ++ [b₁, b₂] ∧ run.1.ended = false := by
  intro run
  have f₁ := readFrame_tcpFrame h₁ (Dns.tcpFrame b₂)
  have f₂ := readFrame_tcpFrame h₂ []
  rw [List.append_nil] at f₂
  simp [run, Link.run, Link.step, ownedRange, hk, hup, hu, f₁, f₂, full, room₁, room₂]

/-! ### Passive opens: admission and its reservation -/

/-- An incoming connection on a listener, with a unit of credit beyond the
reserved ones, is accepted and holds a reservation. -/
theorem admit_accepts {cfg : Config} {s : State} {reserved key : Nat} {l r : Endpoint}
    (hl : l ∈ cfg.listeners) (hroom : retainedCredits s + reserved < cfg.maxRetained) :
    admit cfg s reserved key l r =
      ({ key, localEndpoint := l, remote := r, client := false, reserved := true },
        [.accept key]) := by
  simp [admit, hl, hroom]

/-- Without a listener or without that credit it is refused, and holds no
reservation. -/
theorem admit_refuses {cfg : Config} {s : State} {reserved key : Nat} {l r : Endpoint}
    (h : l ∉ cfg.listeners ∨ cfg.maxRetained ≤ retainedCredits s + reserved) :
    (admit cfg s reserved key l r).2 = [.reject key] ∧
      (admit cfg s reserved key l r).1.reserved = false ∧
      (admit cfg s reserved key l r).1.ended = true := by
  have hn : ¬ (l ∈ cfg.listeners ∧ retainedCredits s + reserved < cfg.maxRetained) := by
    rintro ⟨hl, hr⟩
    rcases h with h | h
    · exact h hl
    · omega
  simp [admit, hn]

/-- A held reservation carries the accepted connection through
establishment: with its unit still counted (`1 ≤ reserved` and the
reserved units fit the credit), TCP's confirmation becomes DNS's
`established` and the reservation turns into the connection. -/
theorem reserved_established (cfg : Config) (host : Host) (s : State) (reserved : Nat)
    (k : Link) (hk : k.ended = false) (hup : k.up = false)
    (hest : Establishment cfg s (k.connection s))
    (hcredit : retainedCredits s + reserved ≤ cfg.maxRetained) (hheld : 1 ≤ reserved) :
    k.step cfg host s reserved (.effect .established) =
      ({ k with up := true, reserved := false }, [.established (k.connection s)], []) := by
  have hroom : CreditRoom cfg s := by unfold CreditRoom; omega
  simp [Link.step, hk, hup, hest, hroom]

/-- An accepted incoming connection that ends before TCP confirms it
returns its reservation and is never shown to DNS. -/
theorem reservation_returned (cfg : Config) (host : Host) (s : State) (reserved : Nat)
    (k : Link) (hk : k.ended = false) (hup : k.up = false) (hc : k.client = false)
    (e : TcpSpec.Effect) (he : e = .reset ∨ e = .closed) :
    (k.step cfg host s reserved (.effect e)).1.reserved = false ∧
      (k.step cfg host s reserved (.effect e)).1.ended = true ∧
      (k.step cfg host s reserved (.effect e)).2.1 = [] := by
  rcases he with rfl | rfl <;> simp [Link.step, Link.finish, Link.lost, hk, hup, hc]

#print axioms udpSend_result
#print axioms reachable_query_sendable
#print axioms reachable_connect_opens
#print axioms witness_udp_query_sent
#print axioms openEngine_synSent
#print axioms step_inputs_below
#print axioms step_inputs_length
#print axioms dns_accepts_tcp
#print axioms step_connectFailed
#print axioms refused_write_kept
#print axioms refused_write_retried
#print axioms refused_write_retried_tcp
#print axioms refused_segment_retried
#print axioms segments_contents
#print axioms segments_fit
#print axioms segments_fit_tcp
#print axioms pump_run
#print axioms pump_rounds_tcp
#print axioms write_completes
#print axioms dns_write_queued
#print axioms tcp_room_accepts
#print axioms tcp_full_refuses
#print axioms observations_agree
#print axioms pipelined_frames_after_backpressure
#print axioms admit_accepts
#print axioms admit_refuses
#print axioms reserved_established
#print axioms reservation_returned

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

/-- Every input the TCP adapter hands DNS, from TCP's effects and answers or
from its own frame reader, keeps the actual engine result in the step
relation. The adapter checks each input against the DNS state it is handed
to, one input per event (`step_inputs_length`). -/
theorem tcp_adapter_preserves {σ : Type} {impl : Engine σ} {host : Host}
    (h : Obligations impl host) {cfg : Config} (hc : Admitted cfg) {st : σ}
    (hs : impl.Reachable cfg st) (reserved : Nat) (k : Link) (ev : LinkEvent)
    {i : Input} (hi : i ∈ (k.step cfg host (impl.view st) reserved ev).2.1) :
    Transition cfg (impl.view st) i (impl.step st i).1 (impl.view (impl.step st i).2) ∧
      impl.Reachable cfg (impl.step st i).2 := by
  have hb := step_inputs_below h.deliver (impl.view st) reserved k ev hi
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
