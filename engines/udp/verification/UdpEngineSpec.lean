import UdpProtoSpec
import StackBoundary

namespace UdpSpec

/-! # UDP: RFC 768, RFC 8200 section 8.1, RFC 1122 section 4.1

What a correct UDP engine must do, stated from the RFC text. The engine sits
between one IP layer (below) and the applications on one host (above).

## MUST and MUST NOT index

Every mandatory requirement on a UDP host in scope, including the lowercase
"must" of RFC 8200 8.1 and RFC 1122 4.1.3.6 and the mandatory statements of
RFC 768, which predates the keywords. Names are in `UdpSpec` unless prefixed
with `Udp` (the protocol spec) or `FictionetSpec.Ip` (the IP protocol spec).
The scope and the exclusions below ("Left out") still apply: tunnel
zero-checksum mode (RFC 6936) is not supported, so its requirements bind the
protocol spec only.

| RFC section | Mandatory requirement | Definition stating it |
| --- | --- | --- |
| 768 Format, Fields | Header of four 16-bit fields, most significant octet first: source port, destination port, Length, checksum | `header` (`Udp.parseHeader`), `Header` (`Udp.Header`), `word` (`Udp.be16`), `octets`, `datagramFor` |
| 768 Fields | Length counts header and data, at least eight, within the octets received | `validate` (`DropReason.badLength`), `validated_length`, `received` |
| 768 Fields; 9293 3.1 | Checksum over the pseudo-header (addresses, zero, protocol 17, UDP Length), header and data padded to 16 bits, with the field taken as zero | `pseudoSum`, `words`, `sumChecks`, `datagramFor` |
| 768 Fields; 8200 8.1 | A computed zero checksum is transmitted as all ones; zero means none was sent | `datagramFor` (`65535 - sum % 65535` is never 0), `validate` |
| 768 Fields, User Interface | Source port is the sending process's port; a send gives data, ports and addresses; receive ports are created; a receive gives data, source port and address | `Send`, `Send.binding`, `Command.bind`, `BindResult`, `Received`, `userOutput` |
| 768 Fields | Destination port has meaning within its destination address: demultiplex by address and port | `lookup`, `Binding`, `receive` |
| 1122 4.1.3.2 | Pass received IP options to the application unchanged | `received` (`options := p.options`), `Received.options`, `delivery_names_destination` |
| 1122 4.1.3.2 | The application can give IP options for a send; UDP passes them to IP | `Send.options`, `outgoing`, `Outgoing.options` |
| 1122 4.1.3.3; 3.4 | Pass every ICMP error received from IP to the application, with the original header and every quoted octet; none is discarded for want of room: while a binding holds `reportCapacity` unread reports, UDP takes no further input from IP (`ipRoom`) | `IcmpError`, `IcmpReport`, `receiveIcmp`, `Delivery.icmpError`, `State.reportCapacity`, `reportsFull`, `ipRoom`, `icmp_passed_up`, `icmp_reaches_sender`, `full_reports_hold_input` |
| 6633 5 | Silently discard received ICMP Source Quench | `sourceQuench`, `receiveIcmp`, `DropReason.sourceQuench`, `source_quench_discarded` |
| 1122 4.1.3.4 | Generate and validate checksums | `datagramFor`, `validate`, `sumChecks` |
| 1122 4.1.3.4 | Checksumming defaults to on | `Send.checksum` (default `true`) |
| 1122 4.1.3.4 | Silently discard a datagram whose checksum is nonzero and invalid | `validate` (`DropReason.badChecksum`), `bad_checksum_silent` |
| 1122 4.1.3.5 | Pass the specific-destination address up | `Datagram.specificDestination`, `received`, `Received.specificDestination`, `delivery_names_destination` |
| 1122 4.1.3.5 | The application can name the source address or leave it unspecified | `Send.source`, `namedSource`, `chooseSource` |
| 1122 4.1.3.6 | Discard a datagram from an invalid source (broadcast, multicast), by UDP or by IP | UDP: `invalidSource`, `validate` (`DropReason.invalidSource`), `invalid_source_dropped`, `invalid_source_never_accepted`; IP, for directed broadcast and outside loopback: `FromIp` (its `invalid`); both: `delivered_source_valid` |
| 1122 4.1.3.6 | The source address of a sent datagram is one of the host's | `chooseSource` (`SendError.sourceNotLocal`), `SourceSound`, `send_source_local` |
| 1122 4.1.4; 3.4 | Full IP service interface: GET_SRCADDR, GET_MAXSIZES, ADVISE_DELIVPROB, RECV_ICMP | `Command.sourceAddress`, `querySource`, `Command.maxSizes`, `queryMaxSizes`, `maxPayload`, `Command.advise`, `IpOutput.advise`, `Delivery.icmpError` |
| 1122 4.1.4 | The application sets TTL, TOS and IP options; they go to IP unchanged | `Send.ttl`, `Send.tos`, `Send.options`, `outgoing`, `Outgoing` |
| 1122 3.2.2 | No ICMP error (Port Unreachable) for a datagram to a broadcast or multicast address, or where IP forbids one | `broadcastOrMulticast`, `Datagram.directedBroadcast`, `Datagram.replyAllowed`, `unreachable`, `no_unreachable_for_group`, `no_unreachable_when_forbidden` |
| 8200 8.1 | IPv6 pseudo-header: 128-bit addresses, final destination, UDP Length, next header 17 | `pseudoSum`, `Address` |
| 8200 8.1 | An IPv6 sender always computes the checksum | `sendResult` (`SendError.checksumRequired`), `datagramFor` |
| 8200 8.1 | An IPv6 receiver discards a zero checksum, and logs it (SHOULD) under its own count whatever else is wrong with the datagram | `validate` (`DropReason.ipv6ZeroChecksum`), `zeroChecksumField`, `ipv6_zero_checksum_dropped`, `validate_ipv6_zero_iff` |

## What the IP layer supplies (environment)

The engine relies on the IP layer for these. Each is a job the cited RFC gives
to IP, or lets either IP or UDP do.

* Datagrams arrive reassembled (RFC 1122 3.2.1.4: reassembly is IP's).
* Every datagram passed up is destined for this host (RFC 1122 3.2.1.3: "A
  host MUST silently discard an incoming datagram that is not destined for the
  host").
* IP gives the specific-destination address with each datagram (RFC 1122
  3.2.1.3: for a broadcast or multicast destination it is "an IP address
  assigned to the physical interface on which the datagram arrived").
* IP drops invalid sources that only IP can recognize: directed broadcasts
  need the address masks, and 127/8 from outside needs the interface. RFC 1122
  3.2.1.3 and 4.1.3.6 let this be done "by UDP or by the IP layer". UDP itself
  discards the sources it can recognize from the address alone (`invalidSource`).
  IP's part is in the formal interface: `FromIp` takes IP's classification
  (`invalid`) and says no datagram handed up has such a source, so no
  datagram from a source either layer finds invalid reaches an application
  (`delivered_source_valid`).
* `Datagram.replyAllowed` is IP's verdict on the RFC 1122 3.2.2 cases that UDP
  cannot see: link-layer broadcast, a source that is not a single host
  (zero, loopback, directed broadcast, Class E), and ICMP rate limits.
* `Datagram.directedBroadcast` is IP's verdict that the destination is a
  directed broadcast: RFC 1122 3.2.1.3 forms (d) { <Network-number>, -1 }, (e)
  { <Network-number>, <Subnet-number>, -1 } and (f) { <Network-number>, -1, -1
  }. Telling these apart needs the address masks, which IP holds. UDP adds the
  destination check it can do from the address alone (`groupDestination`), and
  together they cover RFC 1122 3.2.2's "a datagram destined to an IP broadcast
  or IP multicast address" (`broadcastOrMulticast`).
* On sending, IP builds any IPv6 Routing header. The destination UDP puts in
  the pseudo-header is the final destination, as RFC 8200 8.1 requires: on
  sending it is the destination the application names, on receipt it is the
  IPv6 Destination Address field that IP passes up.
* IP passes up every ICMP error about a UDP datagram this host sent as RFC
  1122 3.4 RECV_ICMP gives it: the ICMP message's source, destination and
  options, its header, "the original Internet header plus all the octets of
  the original message that are included in the ICMP message" (RFC 1122
  4.1.3.3 "receives from the IP layer"). IP reads the original source and
  destination addresses out of the quoted Internet header for UDP.
* `State.addresses` lists this host's unicast addresses (RFC 1122 3.2.1.3: the
  source "MUST be one of its own IP addresses (but not a broadcast or
  multicast address)"). The host and IP own this list; the engine only reads
  it. When it changes (an address acquired, or given up when a DHCP lease
  ends), the host gives the engine the new list and IP's calls as one
  `setHost` step (`StackBoundary.HostView`), before any later send. A send
  still waiting for IP from an address no longer listed is discarded (RFC
  2131 4.4.5: on expiry the client "MUST immediately discontinue use of the
  previous IP address"), so none reaches IP (`ip_output_shape`).
* `State.ip` holds the IP-layer calls of RFC 1122 3.4 that UDP hands on to the
  application (RFC 1122 4.1.4: "an application using UDP needs the functions
  of the GET_SRCADDR(), GET_MAXSIZES(), ADVISE_DELIVPROB(), and RECV_ICMP()
  calls"): GET_SRCADDR (`IpServices.source`, RFC 1122 3.3.4.3) and
  GET_MAXSIZES (`IpServices.maxSizes`, RFC 1122 3.3.2 and 3.3.3). What
  GET_SRCADDR answers is one of this host's addresses of the remote's family
  (`SourceSound`). ADVISE_DELIVPROB goes to IP as an output.

## Left out, with the reason

* Sending with Source Port zero (RFC 768: the field is optional, "If not used,
  a value of zero is inserted"; RFC 8085 5.1: "A UDP sender SHOULD NOT use a
  source port value of zero"). Every send goes out from a bound endpoint, so
  RFC 1122 4.1.3.3's "UDP MUST pass to the application layer all ICMP error
  messages" can always find the sender: an ICMP error about a datagram from
  port zero could reach no application. Stock clients always send from a
  port (a socket gets an ephemeral one before its first send), which an
  application gets here with `bind` to port 0.
* IPv6 jumbograms (RFC 2675, UDP Length 0): not used by stock clients or
  servers. A UDP datagram is limited to the 16-bit Length field.
* RFC 8200 8.1 zero-checksum mode for tunnels (RFC 6936): not used by stock
  clients or servers. An IPv6 send with checksums off is refused instead.
* RFC 1122 4.1.3.1 refers to TCP's well-known port rules (4.2.2.1). Which
  application may bind which port is the integrator's policy, not UDP's.
* Socket-API extras that no UDP RFC states: connect() filters, port sharing
  (SO_REUSEADDR), multicast group membership (IGMP/MLD are IP's).

## Choices the RFCs leave open, stated as choices

* Ephemeral ports: any free port in the configured range `ephemeralPorts`,
  which lies inside 1024..65535. RFC 6056 3.2: "the dynamic ports consist of
  the range 49152-65535. However, ephemeral port selection algorithms should
  use the whole range 1024-65535." The range and the choice of port inside it
  are left open; the whole range 1024..65535 is the recommended setting.
* Socket capacity: `socketCapacity` bounds the number of bindings. RFC 768
  User Interface permits creating receive ports but sets no table size.
  A free port is refused as `noRoom` only when the configured table is full.
* Receive buffering: `receiveBuffer` is each binding's budget for datagrams,
  which cost payload plus eight header octets. A datagram is dropped and
  counted as `full` only if its charge would exceed the budget; an exact fit
  is queued. RFC 1122 4.1.1 gives no datagram delivery guarantee.
* ICMP error reports are not charged to that budget, and none is discarded
  for want of room: RFC 1122 4.1.3.3 says "UDP MUST pass to the application
  layer all ICMP error messages that it receives from the IP layer". Reports
  have their own bound per binding, `reportCapacity`, at least one, because a
  peer can send ICMP errors without limit and the engine's storage is finite.
  The bound is kept by the interface's flow control, which RFC 1122 3.4
  leaves open: while any binding holds `reportCapacity` unread reports, UDP
  takes no further input from IP (`ipRoom`), so every error UDP receives from
  IP has room (`icmp_passed_up`). The application frees the room by reading
  (`drainUser`).
* Port Unreachable is a SHOULD (RFC 1122 4.1.3.1); `reportUnreachable` turns it
  on.
* One verdict per datagram (RFC 1122 3.4 leaves the interface's flow control
  open). For each datagram IP hands up, UDP gives IP exactly one `Verdict`:
  a Port Unreachable request for it, or a release, so IP knows when it may
  free what it keeps for that datagram. UDP takes the next input from IP only
  when IP has taken the last verdict and no binding's reports are full
  (`ipRoom`).
* Identification: RFC 1122 3.4 lets SEND pass an Id ("Passing an Id parameter
  is optional"), and RFC 768 and RFC 1122 4.1.4 do not ask UDP to pass one,
  so a send has none and IP chooses it (RFC 791 3.2).
* Checksum control (RFC 1122 4.1.3.4 MAY): a sender may turn checksums off over
  IPv4 (on by default); a receiver may require them (`requireChecksum`).
* Logging (RFC 8200 8.1 "should log the error"): every discard is counted under
  its own reason in `drops`, so an IPv6 zero checksum is told apart. A datagram
  over IPv6 with a whole header and a zero Checksum field is counted as
  `ipv6ZeroChecksum` whatever else is wrong with it (`validate` tests it
  first), so the error is logged for every such datagram.
* One command waits at a time; its answer comes back on `drainAnswer`.
-/

/-! ## Wire values -/

/-- An octet. RFC 768 data is octets. -/
abbrev Octet := Fin 256

/-- A 16-bit field: ports, length and checksum (RFC 768 Fields). -/
abbrev Word := Fin 65536

/-- An IPv4 address is 32 bits (RFC 768 pseudo-header), an IPv6 address 128 bits
(RFC 8200 8.1). -/
inductive Address where
  | v4 (octets : List Octet) (four : octets.length = 4)
  | v6 (octets : List Octet) (sixteen : octets.length = 16)
  deriving DecidableEq

def Address.octets : Address → List Octet
  | .v4 o _ => o
  | .v6 o _ => o

def Address.isV4 : Address → Bool
  | .v4 _ _ => true
  | .v6 _ _ => false

def sameFamily (a b : Address) : Bool := a.isV4 == b.isV4

/-- A multicast or limited-broadcast address: IPv4 Class D (RFC 1122 3.2.1.3)
and 255.255.255.255 (case (c)), IPv6 ff00::/8 (RFC 4291 2.7). -/
def groupDestination : Address → Bool
  | .v4 o _ =>
      (match o.head? with
       | some first => 224 ≤ first.val && first.val ≤ 239
       | none => false) ||
      o.all (fun x => x.val == 255)
  | .v6 o _ =>
      match o.head? with
      | some first => first.val == 255
      | none => false

/-- RFC 1122 4.1.3.6: a source "(e.g., a broadcast or multicast address) must be
discarded by UDP or by the IP layer". These are the invalid sources UDP can
recognize from the address alone. -/
def invalidSource (a : Address) : Bool := groupDestination a

/-- An octet as the protocol spec's (`Udp.Bytes`). -/
def toU (o : Octet) : UInt8 := ⟨BitVec.ofFin o⟩

theorem toU_toNat (o : Octet) : (toU o).toNat = o.val := rfl

/-- A 16-bit field, high octet first, read as the protocol spec reads it. -/
def word (high low : Octet) : Nat := Udp.be16 (toU high) (toU low)

theorem word_val (high low : Octet) : word high low = 256 * high.val + low.val := by
  show (0 * 256 + high.val) * 256 + low.val = _
  omega

/-- RFC 768 Checksum: 16-bit words, padded "with zero octets at the end (if
necessary) to make a multiple of two octets". -/
def words : List Octet → Nat
  | [] => 0
  | [high] => 256 * high.val
  | high :: low :: rest => word high low + words rest

/-- A 16-bit value written as two octets, high first (network order). -/
def octets (n : Word) : List Octet :=
  [⟨n.val / 256 % 256, Nat.mod_lt _ (by decide)⟩, ⟨n.val % 256, Nat.mod_lt _ (by decide)⟩]

/-! ## Headers and checksums (RFC 768, RFC 8200 8.1) -/

/-- RFC 768 header: source port, destination port, length, checksum. -/
abbrev Header := Udp.Header

def header (l : List Octet) : Option Header := Udp.parseHeader (l.map toU)

theorem header_eight (a b c d e f g h : Octet) (rest : List Octet) :
    header (a :: b :: c :: d :: e :: f :: g :: h :: rest) =
      some ⟨word a b, word c d, word e f, word g h⟩ := rfl

/-- The pseudo-header sum. RFC 768: source, destination, zero, protocol (17),
UDP length. RFC 8200 8.1: the same with 128-bit addresses, a 32-bit length
that is the UDP Length field, and next header 17. Over IPv6 the length's high
word is zero (the length fits in 16 bits) and zero + next header is one word
of value 17, so both families add the same words. -/
def pseudoSum (source destination : Address) (length : Nat) : Nat :=
  words source.octets + words destination.octets + 17 + length

/-- The ones'-complement test. The one's complement sum of the pseudo-header and
the whole datagram, checksum field included, is all ones exactly when the
plain sum is a positive multiple of 65535. The sum is never zero here because
it includes a nonzero checksum. -/
def sumChecks (source destination : Address) (datagram : List Octet) (length : Nat) : Prop :=
  (pseudoSum source destination length + words datagram) % 65535 = 0

instance (s d : Address) (b : List Octet) (n : Nat) : Decidable (sumChecks s d b n) :=
  inferInstanceAs (Decidable (_ = _))

/-! ## Inputs from IP -/

/-- A datagram IP passes up. `destination` is the IP header's destination;
`specificDestination` is RFC 1122 3.2.1.3's specific-destination address.
`options` are the IP options as received, opaque (RFC 1122 4.1.3.2 DISCUSSION:
UDP "should not make any assumptions about the format or content of options").
`tos` is the received TOS / Traffic Class. `replyAllowed` and
`directedBroadcast` are IP's verdicts (see the header). -/
abbrev Datagram := StackBoundary.Datagram Address Octet

namespace Datagram
export StackBoundary.Datagram (mk)
abbrev source (p : Datagram) := StackBoundary.Datagram.source p
abbrev destination (p : Datagram) := StackBoundary.Datagram.destination p
abbrev specificDestination (p : Datagram) := StackBoundary.Datagram.specificDestination p
abbrev bytes (p : Datagram) := StackBoundary.Datagram.bytes p
abbrev options (p : Datagram) := StackBoundary.Datagram.options p
abbrev tos (p : Datagram) := StackBoundary.Datagram.tos p
abbrev replyAllowed (p : Datagram) := StackBoundary.Datagram.replyAllowed p
abbrev directedBroadcast (p : Datagram) := StackBoundary.Datagram.directedBroadcast p
end Datagram

/-- An ICMP error IP received about a datagram this host sent (RFC 1122
4.1.3.3), whole, as RFC 1122 3.4 RECV_ICMP passes it up ("result, src, dst,
len, opt"; "the data that is passed up MUST include the original Internet
header plus all the octets of the original message that are included in the
ICMP message").
* `sender`, `destination`, `options`: the ICMP message's own IP source,
  destination and options (RECV_ICMP's src, dst and opt).
* `type`, `code`, `rest`: the ICMP header. `rest` is the four octets after the
  checksum (RFC 792; RFC 4443 2.1 "Message Body"): unused, the Parameter
  Problem pointer, or the next-hop MTU of Fragmentation Needed (RFC 1191) and
  Packet Too Big (RFC 4443 3.2).
* `originalHeader`: the quoted original Internet header, opaque.
* `localAddress`, `remote`: the original datagram's source and destination,
  which IP reads from `originalHeader`.
* `quoted`: every quoted octet of the original UDP datagram, from its header
  on. ICMP quotes at least the first 8 (RFC 1122 3.2.2, RFC 4443 2.4 (c)), so
  it carries both ports. -/
structure IcmpError where
  sender : Address
  destination : Address
  options : List Octet
  type : Octet
  code : Octet
  rest : List Octet
  rest_four : rest.length = 4
  originalHeader : List Octet
  localAddress : Address
  remote : Address
  quoted : List Octet
  deriving DecidableEq

inductive IpInput where
  | datagram (d : Datagram)
  | icmp (e : IcmpError)
  deriving DecidableEq

/-! ## Commands from applications -/

/-- An endpoint. `address = none` is a wildcard over every local address (RFC
768 Fields: the destination port "has a meaning within the context of a
particular internet destination address", so a binding may name one). -/
structure Binding where
  address : Option Address
  port : Word
  deriving DecidableEq

private def Address.orderKey : Address → List Nat
  | .v4 bytes _ => 0 :: bytes.map Fin.val
  | .v6 bytes _ => 1 :: bytes.map Fin.val

private theorem Address.orderKey_injective : Function.Injective Address.orderKey := by
  intro a b h
  cases a <;> cases b <;>
    simp_all [Address.orderKey, List.map_inj_right (fun _ _ h => Fin.eq_of_val_eq h)]

private def Binding.orderKey (b : Binding) : List Nat :=
  b.port.val :: (match b.address with | none => [] | some a => a.orderKey)

private theorem Binding.orderKey_injective : Function.Injective Binding.orderKey := by
  intro a b h
  obtain ⟨hp, ha⟩ := List.cons.inj h
  have he : a.address = b.address := by
    cases hx : a.address <;> cases hy : b.address
    · rfl
    · rename_i y
      cases y <;> simp [hx, hy, Address.orderKey] at ha
    · rename_i x
      cases x <;> simp [hx, hy, Address.orderKey] at ha
    · simp only [hx, hy] at ha
      exact congrArg some (Address.orderKey_injective ha)
  have hp' : a.port = b.port := Fin.eq_of_val_eq hp
  cases a; cases b; simp_all [Binding.orderKey]

section BindingOrder

local instance : LinearOrder Binding := LinearOrder.lift' Binding.orderKey Binding.orderKey_injective

private def bindingBefore (a b : Binding) : Bool :=
  !(b.orderKey.lex a.orderKey (fun x y => decide (x < y)))

private theorem bindingBefore_eq (a b : Binding) : bindingBefore a b = decide (a ≤ b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [bindingBefore, Bool.not_eq_true', List.lex_eq_decide_lex,
    decide_eq_false_iff_not, decide_eq_true_eq]
  change ¬ b.orderKey < a.orderKey ↔ a.orderKey ≤ b.orderKey
  exact not_lt

private def insertBinding (a : Binding) : List Binding → List Binding
  | [] => [a]
  | b :: bs => if bindingBefore a b then a :: b :: bs else b :: insertBinding a bs

private theorem insertBinding_eq (a : Binding) (bs : List Binding) :
    insertBinding a bs = List.orderedInsert (· ≤ ·) a bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    by_cases h : a ≤ b <;> simp [insertBinding, List.orderedInsert, bindingBefore_eq, h, ih]

/-- Engine policy: bindings have a canonical order by port and address.
RFC 768's User Interface does not expose binding enumeration or insertion
history. The state view records the bound endpoints without that history. -/
def orderedBindings : List Binding → List Binding
  | [] => []
  | b :: bs => insertBinding b (orderedBindings bs)

private theorem orderedBindings_eq_insertionSort (bs : List Binding) :
    orderedBindings bs = List.insertionSort (· ≤ ·) bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [orderedBindings, List.insertionSort_cons, insertBinding_eq, ih]

theorem orderedBindings_perm (bs : List Binding) : (orderedBindings bs).Perm bs := by
  rw [orderedBindings_eq_insertionSort]
  exact List.perm_insertionSort _ _

@[simp] theorem mem_orderedBindings (b : Binding) (bs : List Binding) :
    b ∈ orderedBindings bs ↔ b ∈ bs := (orderedBindings_perm bs).mem_iff

@[simp] theorem length_orderedBindings (bs : List Binding) :
    (orderedBindings bs).length = bs.length := (orderedBindings_perm bs).length_eq

theorem orderedBindings_pairwise (bs : List Binding) :
    (orderedBindings bs).Pairwise (· ≤ ·) := by
  rw [orderedBindings_eq_insertionSort]
  exact List.pairwise_insertionSort (· ≤ ·) bs

theorem orderedBindings_eq_of_perm {xs ys : List Binding} (h : xs.Perm ys) :
    orderedBindings xs = orderedBindings ys :=
  ((orderedBindings_perm xs).trans (h.trans (orderedBindings_perm ys).symm)).eq_of_pairwise'
    (orderedBindings_pairwise xs) (orderedBindings_pairwise ys)

@[simp] theorem orderedBindings_idem (bs : List Binding) :
    orderedBindings (orderedBindings bs) = orderedBindings bs :=
  orderedBindings_eq_of_perm (orderedBindings_perm bs)

theorem orderedBindings_filter (bs : List Binding) (p : Binding → Bool) :
    orderedBindings ((orderedBindings bs).filter p) = (orderedBindings bs).filter p := by
  rw [orderedBindings_eq_insertionSort]
  exact ((orderedBindings_pairwise bs).filter p).insertionSort_eq

#print axioms orderedBindings_eq_of_perm
#print axioms orderedBindings_filter

end BindingOrder

/-- RFC 768 User Interface: a send specifies "the data, source and destination
ports and addresses". The source port is that of the sending endpoint
`binding` (RFC 768 Fields: the source port "indicates the port of the sending
process"), so ICMP errors about the datagram come back to it (RFC 1122
4.1.3.3). The source address is the binding's address when it names one;
under a wildcard binding the application may name it or leave it unspecified
(`none`, RFC 1122 4.1.3.5). RFC 1122 3.4 SEND(src, dst, prot, TOS, TTL,
BufPTR, len, Id, DF, opt) and 4.1.4: the application sets IP options, TTL,
TOS and DF, passed to IP as given (`none` leaves IP's default). "Passing an
Id parameter is optional" (RFC 1122 3.4), and UDP passes none: IP chooses
the Identification. RFC 1122 4.1.3.4: checksumming defaults to on. -/
structure Send where
  binding : Binding
  source : Option Address := none
  destination : Address
  destinationPort : Word
  payload : List Octet
  options : List Octet := []
  ttl : Option Octet := none
  tos : Option Octet := none
  dontFragment : Bool := false
  checksum : Bool := true
  deriving DecidableEq

/-- RFC 1122 3.2.1.6: the TOS default "is all zero bits". -/
def Send.tosValue (c : Send) : Octet := c.tos.getD 0

/-- RFC 1122 3.4 ADVISE_DELIVPROB(sense, local, remote, TOS); `positive` is the
1-bit sense (RFC 1122 3.3.1.4). -/
structure Advice where
  positive : Bool
  localAddress : Address
  remote : Address
  tos : Octet
  deriving DecidableEq

inductive Command where
  /-- RFC 768 User Interface: "the creation of new receive ports". Port 0 asks
  for an ephemeral port. -/
  | bind (address : Option Address) (port : Word)
  | unbind (b : Binding)
  | send (c : Send)
  /-- RFC 1122 4.1.4 and 3.4: GET_SRCADDR(remote, TOS) -> local. -/
  | sourceAddress (remote : Address) (tos : Octet)
  /-- RFC 1122 4.1.4 and 3.4: GET_MAXSIZES(local, remote, TOS) -> MMS_R, MMS_S. -/
  | maxSizes (localAddress remote : Address) (tos : Octet)
  /-- RFC 1122 4.1.4 and 3.4: ADVISE_DELIVPROB(sense, local, remote, TOS). -/
  | advise (a : Advice)
  deriving DecidableEq

inductive BindError where
  | addressNotLocal
  | inUse
  | noEphemeral
  /-- Engine configuration: the receive-port table is full. RFC 768 User
  Interface sets no table size. -/
  | noRoom
  deriving DecidableEq

inductive SendError where
  /-- The sending endpoint is not bound. -/
  | notBound
  /-- The binding names a source address and the send names another. -/
  | sourceMismatch
  /-- The datagram does not fit what IP can carry (`fits`). -/
  | tooLong
  /-- RFC 8200 8.1: an IPv6 node "must compute a UDP checksum". -/
  | checksumRequired
  | familyMismatch
  /-- RFC 1122 4.1.3.6: the source "MUST be (one of) the IP address(es) of the
  host". -/
  | sourceNotLocal
  /-- RFC 1122 4.1.3.5: no local address of the destination's family to choose. -/
  | noSourceAddress
  deriving DecidableEq

/-! ## Outputs -/

/-- RFC 1122 4.1.3.5: the chosen source "SHOULD" be reported up, so a send's
answer carries it. `source` answers GET_SRCADDR (`none`: IP has no source for
that remote). `maxSizes` answers GET_MAXSIZES in UDP payload octets, the
"effective maximum UDP ... datagram size" of RFC 1122 4.1.4 (`maxPayload`). -/
inductive Answer where
  | bound (address : Option Address) (port : Word) (result : Except BindError Binding)
  | sent (result : Except SendError Address)
  | source (remote : Address) (tos : Octet) (result : Option Address)
  | maxSizes (localAddress remote : Address) (tos : Octet) (receive send : Nat)
  | advised (a : Advice)

/-- RFC 768 User Interface: receive returns "the data octets and an indication
of source port and source address". RFC 1122 4.1.3.5: the specific-destination
address is passed up. RFC 1122 4.1.3.2: options passed up. RFC 1122 4.1.4: TOS
passed up (MAY). `checksummed` is false for an IPv4 datagram sent without one. -/
structure Received where
  source : Address
  sourcePort : Nat
  destination : Address
  specificDestination : Address
  destinationPort : Nat
  payload : List Octet
  options : List Octet
  tos : Octet
  checksummed : Bool
  deriving DecidableEq

/-- RFC 1122 4.1.3.3: the ICMP error passed up whole, with the ports UDP read
from the quoted UDP header: the sending endpoint's and the remote one's. -/
structure IcmpReport where
  error : IcmpError
  localPort : Nat
  remotePort : Nat
  deriving DecidableEq

inductive Delivery where
  | datagram (r : Received)
  | icmpError (e : IcmpReport)
  deriving DecidableEq

/-- What goes to IP for one send: addresses, the UDP datagram, and RFC 1122
4.1.4's options, TTL and TOS "passed transparently to the IP layer". -/
structure Outgoing where
  source : Address
  destination : Address
  bytes : List Octet
  options : List Octet
  ttl : Option Octet
  tos : Option Octet
  dontFragment : Bool
  deriving DecidableEq

/-- A command's request to IP: a datagram, or delivery advice passed through
(RFC 1122 4.1.4). -/
inductive Request where
  | send (o : Outgoing)
  | advise (a : Advice)
  deriving DecidableEq

/-- What UDP tells IP about the datagram it took last: exactly one per
datagram. -/
inductive Verdict where
  /-- RFC 1122 4.1.3.1: ask IP to send ICMP Port Unreachable for this
  datagram. -/
  | portUnreachable (original : Datagram)
  /-- UDP asks nothing more of IP about this datagram. -/
  | release
  deriving DecidableEq

inductive IpOutput where
  | send (o : Outgoing)
  /-- RFC 1122 3.4 ADVISE_DELIVPROB, passed on as the application gave it. -/
  | advise (a : Advice)
  /-- RFC 1122 4.1.3.1: ask IP to send ICMP Port Unreachable for this datagram. -/
  | portUnreachable (original : Datagram)
  /-- UDP is done with the datagram it took last and asks nothing more. -/
  | release
  deriving DecidableEq

def Request.output : Request → IpOutput
  | .send o => .send o
  | .advise a => .advise a

def Verdict.output : Verdict → IpOutput
  | .portUnreachable p => .portUnreachable p
  | .release => .release

/-- Why a datagram, ICMP error or report was discarded. -/
inductive DropReason where
  | familyMismatch
  | invalidSource
  | short
  | badLength
  | ipv6ZeroChecksum
  | noChecksum
  | badChecksum
  | full
  | noPort
  | icmpShort
  | icmpNoPort
  /-- RFC 6633 5: "UDP endpoints MUST silently discard received ICMP Source
  Quench messages". -/
  | sourceQuench
  /-- A send waiting for IP whose source the host gave up before IP took it
  (RFC 2131 4.4.5). -/
  | sourceWithdrawn
  deriving DecidableEq

/-! ## IP-layer calls UDP hands on (RFC 1122 3.4, 4.1.4) -/

/-- The IP-layer calls of RFC 1122 3.4 that UDP gives the application. IP
fixes them; the engine only reads them.
* `source remote tos`: GET_SRCADDR(remote, TOS) -> local (RFC 1122 3.3.4.3:
  "the transport layer must ask the IP layer to perform the conceptual
  mapping"). `none` when IP has no source for that remote.
* `maxSizes local remote tos`: GET_MAXSIZES(local, remote, TOS) -> MMS_R,
  MMS_S: the largest transport message IP can receive and reassemble (RFC
  1122 3.3.2) and send (3.3.3) for that triplet. MMS_S leaves out options the
  transport layer inserts (RFC 1122 3.3.3: the header size is 20 "unless the
  IP reserves space to insert IP options for its own purposes in addition to
  any options inserted by the transport layer"). -/
structure IpServices where
  source : Address → Octet → Option Address
  maxSizes : Address → Address → Octet → Nat × Nat

/-- Environment: GET_SRCADDR answers one of this host's addresses of the
remote's family (RFC 1122 4.1.3.6: the source "MUST be (one of) the IP
address(es) of the host"). -/
def SourceSound (ip : IpServices) (addresses : List Address) : Prop :=
  ∀ remote tos a, ip.source remote tos = some a → a ∈ addresses ∧ sameFamily a remote = true

/-- The largest UDP Length IP can carry with `optionOctets` octets of IP
options or IPv6 extension headers. RFC 791 3.1: IPv4 Total Length is 16 bits,
"including internet header and data", and the header is 20 octets plus
options. RFC 8200 3: IPv6 Payload Length is 16 bits and "any extension
headers ... are considered part of the payload". The UDP Length field is 16
bits too (RFC 768 Fields), which neither bound exceeds. -/
def lengthLimit (v4 : Bool) (optionOctets : Nat) : Nat :=
  (if v4 then 65535 - 20 else 65535) - optionOctets

/-- RFC 1122 4.1.4: GET_MAXSIZES gives "the effective maximum UDP maximum
datagram size". In payload octets: IP's message size, capped by the length
fields, less the 8-octet UDP header. -/
def maxPayload (v4 : Bool) (messageSize : Nat) : Nat :=
  min messageSize (lengthLimit v4 0) - 8

/-! ## State -/

inductive IpTurn where
  | send
  | verdict
  deriving DecidableEq

/-- A range of ephemeral ports inside 1024..65535 (RFC 6056 3.2: selection
"should use the whole range 1024-65535"). -/
structure PortRange where
  low : Word
  high : Word
  registered : 1024 ≤ low.val
  ordered : low.val ≤ high.val

structure State where
  /-- This host's unicast addresses, as the host last gave them. -/
  addresses : List Address
  /-- IP's GET_SRCADDR and GET_MAXSIZES, as the host last gave them. -/
  ip : IpServices
  bound : List Binding
  /-- Engine configuration: maximum bindings. RFC 768 User Interface sets no
  socket-table size; 65535 is the default, not a protocol limit. -/
  socketCapacity : Nat := 65535
  /-- Unread deliveries per binding, oldest first. -/
  inbox : Binding → List Delivery
  /-- Engine configuration: octets of unread datagrams per binding. -/
  receiveBuffer : Nat
  /-- Engine configuration: unread ICMP error reports per binding, apart
  from its datagrams (RFC 1122 4.1.3.3). -/
  reportCapacity : Nat
  /-- Where port 0 binds pick from (RFC 6056 3.2). -/
  ephemeralPorts : PortRange
  reportUnreachable : Bool
  requireChecksum : Bool
  answer : Option Answer
  pending : Option Request
  /-- The verdict on the datagram taken last, until IP takes it. -/
  verdict : Option Verdict
  /-- Which kind of IP output goes first when both wait. -/
  ipTurn : IpTurn
  /-- Engine policy: diagnostic counts wrap modulo 2^64. They do not retain
  an unbounded event history. RFC 1122 1.2.3 calls for bounded logging
  resources but does not prescribe a counter width. -/
  drops : DropReason → Nat

/-- RFC 768 User Interface: initially no receive ports exist. The socket
capacity is engine configuration, not an RFC limit. -/
def initial (addresses : List Address) (ip : IpServices) (receiveBuffer reportCapacity : Nat)
    (ephemeralPorts : PortRange) (reportUnreachable requireChecksum : Bool)
    (socketCapacity : Nat := 65535) : State :=
  { addresses, ip, bound := [], inbox := fun _ => [], receiveBuffer, reportCapacity,
    ephemeralPorts, socketCapacity, reportUnreachable,
    requireChecksum, answer := none, pending := none, verdict := none,
    ipTurn := .send, drops := fun _ => 0 }

/-- A discard remains nonblocking when its diagnostic counter wraps. -/
def drop (s : State) (r : DropReason) : State :=
  { s with drops := fun x => if x = r then (s.drops x + 1) % 2 ^ 64 else s.drops x }

/-- Counting a discard always leaves that diagnostic within its width. -/
theorem drop_bounded (s : State) (r : DropReason) : (drop s r).drops r < 2 ^ 64 := by
  simp only [drop]
  exact Nat.mod_lt _ (by decide)

/-- At the largest diagnostic value, the next discard wraps to zero. -/
theorem drop_wraps (s : State) (r : DropReason) (h : s.drops r = 2 ^ 64 - 1) :
    (drop s r).drops r = 0 := by
  norm_num [drop, h]

/-- A discard leaves every other diagnostic count unchanged. -/
theorem drop_other (s : State) (r q : DropReason) (h : q ≠ r) :
    (drop s r).drops q = s.drops q := by
  simp [drop, h]

#print axioms drop_bounded
#print axioms drop_wraps
#print axioms drop_other

def enqueue (s : State) (b : Binding) (d : Delivery) : State :=
  { s with inbox := fun x => if x = b then s.inbox x ++ [d] else s.inbox x }

def userRoom (s : State) : Bool := s.pending.isNone && s.answer.isNone

/-- The verdict that UDP asks nothing more of IP about the datagram. -/
def release (s : State) : State := { s with verdict := some .release }

/-- Receive-buffer accounting for unread datagrams. RFC 768 Fields includes
the eight-octet UDP header, so even an empty datagram costs space. ICMP reports
cost nothing here (RFC 1122 4.1.3.3); `reports` counts them. -/
def used (s : State) (b : Binding) : Nat :=
  ((s.inbox b).map (fun
    | .datagram r => r.payload.length + 8
    | .icmpError _ => 0)).sum

/-- Unread ICMP error reports, held against `reportCapacity`. -/
def reports (s : State) (b : Binding) : Nat :=
  ((s.inbox b).map (fun
    | .datagram _ => 0
    | .icmpError _ => 1)).sum

/-- Some binding holds `reportCapacity` unread ICMP error reports. -/
def reportsFull (s : State) : Bool :=
  s.bound.any (fun b => decide (s.reportCapacity ≤ reports s b))

/-- An input from IP is taken only when no verdict waits for IP and no
binding's reports are full. RFC 1122 4.1.3.3: "UDP MUST pass to the
application layer all ICMP error messages that it receives from the IP
layer", so UDP receives an ICMP error only when it has room to pass it up;
until then IP keeps it (RFC 1122 3.4 leaves the interface's flow control
open). -/
def ipRoom (s : State) : Bool := s.verdict.isNone && !reportsFull s

/-- Demultiplexing: an exact binding first, then a wildcard (RFC 768 Fields). -/
def lookup (s : State) (address : Address) (port : Nat) : Option Binding :=
  match s.bound.find? (fun b => b.address == some address && b.port.val == port) with
  | some b => some b
  | none => s.bound.find? (fun b => b.address.isNone && b.port.val == port)

/-! ## Receiving (RFC 768, RFC 8200 8.1, RFC 1122 4.1.3) -/

/-- A whole header is present and its Checksum field is zero (RFC 768 Fields:
"An all zero transmitted checksum value means that the transmitter generated
no checksum"). -/
def zeroChecksumField (l : List Octet) : Bool :=
  match header l with
  | some h => decide (h.checksum = 0)
  | none => false

theorem zeroChecksumField_iff (l : List Octet) :
    zeroChecksumField l = true ↔ ∃ h, header l = some h ∧ h.checksum = 0 := by
  unfold zeroChecksumField
  split
  · rename_i h hh
    simp [hh]
  · rename_i hh
    simp [hh]

/-- Validation of a datagram from IP, with the first failing reason.
* RFC 8200 8.1: "IPv6 receivers must discard UDP packets containing a zero
  checksum and should log the error". This is tested first, so every such
  datagram is counted as `ipv6ZeroChecksum`, whatever else is wrong with it.
* RFC 1122 4.1.3.6: an invalid source.
* RFC 768 Fields: "the minimum value of the length is eight", and the Length
  covers header and data, so it cannot exceed the octets received.
* RFC 768 Fields / RFC 1122 4.1.3.4: zero means no checksum over IPv4 (an IPv6
  zero checksum went above); the receiver MAY require one.
* RFC 1122 4.1.3.4: "a checksum that is non-zero and invalid, UDP MUST silently
  discard". -/
def validate {Specific : Type} (requireChecksum : Bool)
    (p : StackBoundary.Datagram Address Octet Specific) : Except DropReason Header :=
  if ¬sameFamily p.source p.destination then .error .familyMismatch
  else if p.source.isV4 = false ∧ zeroChecksumField p.bytes = true then .error .ipv6ZeroChecksum
  else if invalidSource p.source then .error .invalidSource
  else match header p.bytes with
    | none => .error .short
    | some h =>
      if h.length < 8 ∨ p.bytes.length < h.length then .error .badLength
      else if h.checksum = 0 then
        if requireChecksum then .error .noChecksum
        else .ok h
      else if sumChecks p.source p.destination (p.bytes.take h.length) h.length then .ok h
      else .error .badChecksum

def received (p : Datagram) (h : Header) : Received :=
  { source := p.source, sourcePort := h.srcPort, destination := p.destination,
    specificDestination := p.specificDestination, destinationPort := h.dstPort,
    payload := (p.bytes.take h.length).drop 8, options := p.options, tos := p.tos,
    checksummed := h.checksum ≠ 0 }

/-- RFC 1122 3.2.2: "a datagram destined to an IP broadcast or IP multicast
address": multicast and limited broadcast from the address, directed broadcast
from IP's verdict. -/
def broadcastOrMulticast (p : Datagram) : Bool :=
  groupDestination p.destination || p.directedBroadcast

/-- RFC 1122 4.1.3.1 SHOULD, under RFC 1122 3.2.2's MUST NOTs: no ICMP error for
a datagram to a broadcast or multicast address, nor where IP forbids it. The
verdict is the Port Unreachable request, or a release. -/
def unreachable (s : State) (p : Datagram) : State :=
  if s.reportUnreachable && p.replyAllowed && !broadcastOrMulticast p then
    { s with verdict := some (.portUnreachable p) }
  else release (drop s .noPort)

/-- RFC 768 Fields and RFC 1122 4.1.1: validate and deliver the datagram,
subject to the engine's receive-buffer budget over unread datagrams; an exact
fit is accepted and only exceeding the budget gives `full`. Every datagram
leaves one verdict: a datagram for no binding goes to `unreachable`, every
other one is released. -/
def receive (s : State) (p : Datagram) : State :=
  match validate s.requireChecksum p with
  | .error r => release (drop s r)
  | .ok h =>
    let r := received p h
    match lookup s p.specificDestination h.dstPort with
    | some b =>
      if s.receiveBuffer < used s b + r.payload.length + 8 then release (drop s .full)
      else release (enqueue s b (.datagram r))
    | none => unreachable s p

/-- ICMPv4 Source Quench: type 4 (RFC 792) in a message IP received over
IPv4. ICMPv6 has no Source Quench; its type 4 is Parameter Problem (RFC 4443
3.4), which is passed up. -/
def sourceQuench (e : IcmpError) : Bool := e.sender.isV4 && e.type.val == 4

/-- RFC 1122 4.1.3.3: pass ICMP errors to the sending application, identified
by the original source address and port. The error is queued whole, behind
the binding's earlier deliveries, whatever its datagrams take of
`receiveBuffer` and whatever reports the binding holds: it is taken from IP
only when there is room (`ipRoom`). RFC 6633 5: Source Quench is silently
discarded. An error that names no application is counted and goes no
further: one whose quote is too short to hold the ports (`icmpShort`; RFC
1122 3.2.2 has every ICMP error carry "at least the first 8 data octets"),
or whose original source no binding covers (`icmpNoPort`). -/
def receiveIcmp (s : State) (e : IcmpError) : State :=
  if sourceQuench e then drop s .sourceQuench
  else match e.quoted with
  | a :: b :: c :: d :: _ =>
    let report : IcmpReport := { error := e, localPort := word a b, remotePort := word c d }
    match lookup s e.localAddress report.localPort with
    | some k => enqueue s k (.icmpError report)
    | none => drop s .icmpNoPort
  | _ => drop s .icmpShort

def ipInput (s : State) : IpInput → State
  | .datagram p => receive s p
  | .icmp e => receiveIcmp s e

/-! ## Commands -/

/-- RFC 6056 3.2: a port in the configured ephemeral range. -/
def ephemeral (r : PortRange) (port : Word) : Prop := r.low.val ≤ port.val ∧ port.val ≤ r.high.val

/-- Two bindings on one port overlap when either is a wildcard or they name
the same address. -/
def overlap (x y : Binding) : Bool :=
  x.port == y.port && (x.address.isNone || y.address.isNone || x.address == y.address)

def conflicts (s : State) (b : Binding) : Bool :=
  s.bound.any (fun x => overlap x b)

/-- No two bindings overlap, so each address and port has one receiver. -/
def NoOverlap (s : State) : Prop :=
  ∀ x ∈ s.bound, ∀ y ∈ s.bound, overlap x y = true → x = y

/-- A named address that is not one of this host's. -/
def foreign (s : State) : Option Address → Bool
  | some a => decide (a ∉ s.addresses)
  | none => false

/-- RFC 768 User Interface: create a receive port; RFC 6056 3.2: port 0
selects a free ephemeral port. Engine configuration limits the socket table
to `socketCapacity` bindings; neither RFC sets its size. An otherwise valid
bind returns `noRoom` exactly when that table is full. Address, conflict and
ephemeral-exhaustion errors retain precedence. -/
def BindResult (s : State) (address : Option Address) (port : Word)
    (result : Except BindError Binding) : Prop :=
  if foreign s address then
    result = .error .addressNotLocal
  else if port.val ≠ 0 then
    result = if conflicts s ⟨address, port⟩ then .error .inUse
      else if s.socketCapacity ≤ s.bound.length then .error .noRoom else .ok ⟨address, port⟩
  else
    (∃ p, ephemeral s.ephemeralPorts p ∧ conflicts s ⟨address, p⟩ = false ∧
        result = if s.socketCapacity ≤ s.bound.length then .error .noRoom
          else .ok ⟨address, p⟩) ∨
    ((∀ p, ephemeral s.ephemeralPorts p → conflicts s ⟨address, p⟩ = true) ∧
        result = .error .noEphemeral)

def bind (s : State) (address : Option Address) (port : Word)
    (result : Except BindError Binding) : State :=
  { s with
    bound := (match result with | .ok b => orderedBindings (b :: s.bound) | .error _ => s.bound),
    answer := some (.bound address port result) }

/-- Unbinding discards what the binding still holds. -/
def unbind (s : State) (b : Binding) : State :=
  { s with
    bound := s.bound.filter (fun x => x != b),
    inbox := fun x => if x = b then [] else s.inbox x }

/-- The source address a send names: the binding's when it names one (a send
naming another is refused), else the one the send names, if any. -/
def namedSource (c : Send) : Except SendError (Option Address) :=
  match c.binding.address, c.source with
  | some a, some a' => if a = a' then .ok (some a) else .error .sourceMismatch
  | some a, none => .ok (some a)
  | none, x => .ok x

/-- The source address of a send. A named source must be of the destination's
family and local (RFC 1122 4.1.3.6). An unspecified one is IP's GET_SRCADDR
for the destination and TOS (RFC 1122 4.1.3.5 "the networking software will
choose an appropriate source address"; 3.3.4.3 "the transport layer must ask
the IP layer"), so a GET_SRCADDR query names the address a send would use. -/
def chooseSource (s : State) (c : Send) : Except SendError Address :=
  match namedSource c with
  | .error e => .error e
  | .ok (some a) =>
    if sameFamily a c.destination = false then .error .familyMismatch
    else if a ∉ s.addresses then .error .sourceNotLocal
    else .ok a
  | .ok none =>
    match s.ip.source c.destination c.tosValue with
    | some a => .ok a
    | none => .error .noSourceAddress

/-- A datagram fits when its UDP Length, with the options, fits the IP length
field of the destination's family (`lengthLimit`), and fits MMS_S for the
source, destination and TOS (RFC 1122 3.3.3: the application layer "does not
send a datagram exceeding MMS_S in size"; options inserted by the transport
layer are on top of IP's own). -/
def fits (s : State) (c : Send) (source : Address) : Bool :=
  decide (c.payload.length + 8 ≤ lengthLimit c.destination.isV4 c.options.length) &&
  decide (c.payload.length + 8 + c.options.length ≤
    (s.ip.maxSizes source c.destination c.tosValue).2)

/-- The answer to a send, errors in this order. A send goes out only from a
bound endpoint. -/
def sendResult (s : State) (c : Send) : Except SendError Address :=
  if c.binding ∉ s.bound then .error .notBound
  else if c.checksum = false ∧ c.destination.isV4 = false then .error .checksumRequired
  else match chooseSource s c with
    | .error e => .error e
    | .ok a => if fits s c a then .ok a else .error .tooLong

def SendResult (s : State) (c : Send) (result : Except SendError Address) : Prop :=
  result = sendResult s c

/-- The datagram for a send from `source`. RFC 768: the checksum is the one's
complement of the one's complement sum, so it is 65535 minus the sum mod 65535;
this is never 0, so a computed zero goes out as all ones (RFC 768, RFC 8200
8.1). With checksums off (IPv4 only) the field is 0 (RFC 768). -/
def datagramFor (c : Send) (source : Address) : List Octet :=
  let length := c.payload.length + 8
  let sum := pseudoSum source c.destination length + c.binding.port.val +
    c.destinationPort.val + length + words c.payload
  let checksum := if c.checksum then 65535 - sum % 65535 else 0
  octets c.binding.port ++ octets c.destinationPort ++
    octets ⟨length % 65536, Nat.mod_lt _ (by decide)⟩ ++
    octets ⟨checksum % 65536, Nat.mod_lt _ (by decide)⟩ ++ c.payload

def outgoing (c : Send) (source : Address) : Outgoing :=
  { source, destination := c.destination, bytes := datagramFor c source,
    options := c.options, ttl := c.ttl, tos := c.tos, dontFragment := c.dontFragment }

/-- RFC 2131 section 4.1: before the client has an address it sends from
zero to limited broadcast, through a bound wildcard client port. Keep the
ordinary SEND source rule for every other call. -/
def sendInitialization (s : State) (c : Send) : Except SendError Outgoing :=
  let zero : Address := .v4 [0, 0, 0, 0] rfl
  let broadcast : Address := .v4 [255, 255, 255, 255] rfl
  if c.binding ∉ s.bound then .error .notBound
  else if c.binding.address = none ∧ c.binding.port.val = 68 ∧
      c.destinationPort.val = 67 ∧ c.destination = broadcast ∧ c.source = some zero then
    if fits s c zero then .ok (outgoing c zero) else .error .tooLong
  else .error .sourceNotLocal

theorem sendInitialization_parameters (s : State) (c : Send) (o : Outgoing)
    (accepted : sendInitialization s c = .ok o) :
    c.binding ∈ s.bound ∧ c.binding.address = none ∧ c.binding.port.val = 68 ∧
    c.destinationPort.val = 67 ∧ o = outgoing c (.v4 [0, 0, 0, 0] rfl) ∧
    c.destination = .v4 [255, 255, 255, 255] rfl := by
  unfold sendInitialization at accepted
  dsimp only at accepted
  split at accepted
  · cases accepted
  · rename_i bound
    split at accepted
    · rename_i profile
      split at accepted
      · cases accepted
        exact ⟨by simpa using bound, profile.1, profile.2.1, profile.2.2.1, rfl, profile.2.2.2.1⟩
      · cases accepted
    · cases accepted

def send (s : State) (c : Send) (result : Except SendError Address) : State :=
  { s with
    pending := (match result with | .ok a => some (.send (outgoing c a)) | .error _ => none),
    answer := some (.sent result) }

/-- GET_SRCADDR answered from IP (RFC 1122 4.1.4, 3.4). -/
def querySource (s : State) (remote : Address) (tos : Octet) : State :=
  { s with answer := some (.source remote tos (s.ip.source remote tos)) }

/-- GET_MAXSIZES answered from IP, in UDP payload octets (RFC 1122 4.1.4). -/
def queryMaxSizes (s : State) (localAddress remote : Address) (tos : Octet) : State :=
  let m := s.ip.maxSizes localAddress remote tos
  { s with answer := some (.maxSizes localAddress remote tos
      (maxPayload remote.isV4 m.1) (maxPayload remote.isV4 m.2)) }

/-- ADVISE_DELIVPROB passed on to IP (RFC 1122 4.1.4, 3.4). -/
def advise (s : State) (a : Advice) : State :=
  { s with pending := some (.advise a), answer := some (.advised a) }

/-! ## The host's view -/

/-- What the host gives the engine when its addresses or IP's services
change. -/
abbrev HostView := StackBoundary.HostView Address IpServices

/-- Whether a request waiting for IP sends from an address the view no
longer lists. -/
def Request.withdrawn (v : HostView) : Request → Bool
  | .send o => decide (o.source ∉ v.addresses)
  | .advise _ => false

/-- The host's new view. A send still waiting for IP from an address the
view no longer lists is discarded and counted (RFC 2131 4.4.5: the client
"MUST immediately discontinue use of the previous IP address"). Bindings and
their deliveries stay, the answer stays, and a waiting verdict stays: a Port
Unreachable request names a datagram IP handed up, and that ICMP message is
IP's to send. -/
def setHost (s : State) (v : HostView) : State :=
  let s' := { s with addresses := v.addresses, ip := v.services }
  match s.pending with
  | some r => if r.withdrawn v then drop { s' with pending := none } .sourceWithdrawn else s'
  | none => s'

/-- A new view changes the addresses, IP's services, what waits for IP and
one discard count; it keeps everything else. -/
theorem setHost_keeps (s : State) (v : HostView) :
    (setHost s v).addresses = v.addresses ∧ (setHost s v).ip = v.services ∧
    (setHost s v).bound = s.bound ∧ (setHost s v).inbox = s.inbox ∧
    (setHost s v).socketCapacity = s.socketCapacity ∧
    (setHost s v).receiveBuffer = s.receiveBuffer ∧
    (setHost s v).reportCapacity = s.reportCapacity ∧
    (setHost s v).ephemeralPorts = s.ephemeralPorts ∧
    (setHost s v).reportUnreachable = s.reportUnreachable ∧
    (setHost s v).requireChecksum = s.requireChecksum ∧
    (setHost s v).answer = s.answer ∧ (setHost s v).verdict = s.verdict ∧
    (setHost s v).ipTurn = s.ipTurn := by
  unfold setHost
  split
  · split <;> simp [drop]
  · simp

/-- What waits for IP after a new view: the same request, unless it is a
send from an address the view no longer lists. -/
theorem setHost_pending (s : State) (v : HostView) :
    (setHost s v).pending = match s.pending with
      | some r => if r.withdrawn v then none else some r
      | none => none := by
  unfold setHost
  split
  · split <;> simp_all [drop]
  · simp_all

/-! ## Outputs -/

/-- A command's request and a verdict take turns when both wait, so neither
starves the other. -/
def ipOutput (s : State) : Option IpOutput × State :=
  match s.pending, s.verdict, s.ipTurn with
  | some o, some _, .send => (some o.output, { s with pending := none, ipTurn := .verdict })
  | some _, some v, .verdict =>
      (some v.output, { s with verdict := none, ipTurn := .send })
  | some o, none, _ => (some o.output, { s with pending := none, ipTurn := .verdict })
  | none, some v, _ => (some v.output, { s with verdict := none, ipTurn := .send })
  | none, none, _ => (none, s)

/-- Each binding delivers in arrival order; bindings are read independently. -/
def userOutput (s : State) (b : Binding) : Option Delivery × State :=
  match s.inbox b with
  | d :: rest => (some d, { s with inbox := fun x => if x = b then rest else s.inbox x })
  | [] => (none, s)

def answerOutput (s : State) : Option Answer × State :=
  (s.answer, { s with answer := none })

/-! ## Transitions -/

inductive Action where
  | ipStep (input : Option IpInput)
  | userStep (input : Option Command)
  | drainUser (b : Binding)
  | drainAnswer
  | drainIp
  /-- The host's addresses or IP's services changed. -/
  | setHost (view : HostView)

inductive Observation where
  | stepped (consumed : Bool)
  | delivery (b : Binding) (output : Option Delivery)
  | answer (output : Option Answer)
  | ip (output : Option IpOutput)

inductive Transition : State → Action → Observation → State → Prop where
  | ipEmpty (s : State) : Transition s (.ipStep none) (.stepped false) s
  | ipFull (s : State) (i : IpInput) (busy : ipRoom s = false) :
      Transition s (.ipStep (some i)) (.stepped false) s
  | ipInput (s : State) (i : IpInput) (room : ipRoom s = true) :
      Transition s (.ipStep (some i)) (.stepped true) (ipInput s i)
  | userEmpty (s : State) : Transition s (.userStep none) (.stepped false) s
  | userFull (s : State) (c : Command) (busy : userRoom s = false) :
      Transition s (.userStep (some c)) (.stepped false) s
  | userBind (s : State) (address : Option Address) (port : Word)
      (result : Except BindError Binding)
      (room : userRoom s = true) (allowed : BindResult s address port result) :
      Transition s (.userStep (some (.bind address port))) (.stepped true)
        (bind s address port result)
  | userUnbind (s : State) (b : Binding) (room : userRoom s = true) :
      Transition s (.userStep (some (.unbind b))) (.stepped true) (unbind s b)
  | userSend (s : State) (c : Send) (result : Except SendError Address)
      (room : userRoom s = true) (allowed : SendResult s c result) :
      Transition s (.userStep (some (.send c))) (.stepped true) (send s c result)
  | userSource (s : State) (remote : Address) (tos : Octet) (room : userRoom s = true) :
      Transition s (.userStep (some (.sourceAddress remote tos))) (.stepped true)
        (querySource s remote tos)
  | userMaxSizes (s : State) (localAddress remote : Address) (tos : Octet)
      (room : userRoom s = true) :
      Transition s (.userStep (some (.maxSizes localAddress remote tos))) (.stepped true)
        (queryMaxSizes s localAddress remote tos)
  | userAdvise (s : State) (a : Advice) (room : userRoom s = true) :
      Transition s (.userStep (some (.advise a))) (.stepped true) (advise s a)
  | drainUser (s : State) (b : Binding) :
      Transition s (.drainUser b) (.delivery b (userOutput s b).1) (userOutput s b).2
  | drainAnswer (s : State) :
      Transition s .drainAnswer (.answer (answerOutput s).1) (answerOutput s).2
  | drainIp (s : State) :
      Transition s .drainIp (.ip (ipOutput s).1) (ipOutput s).2
  | setHost (s : State) (v : HostView) :
      Transition s (.setHost v) (.stepped true) (setHost s v)

/-- A finite run: the actions taken, what each showed, and where it ends. -/
inductive Run : State → List Action → List Observation → State → Prop where
  | nil (s : State) : Run s [] [] s
  | cons {s s' s'' : State} {a : Action} {o : Observation} {«as» : List Action}
      {os : List Observation} :
      Transition s a o s' → Run s' «as» os s'' → Run s (a :: «as») (o :: os) s''

def Action.isDrainIp : Action → Bool
  | .drainIp => true
  | _ => false

def Action.drains (b : Binding) : Action → Bool
  | .drainUser x => x == b
  | _ => false

def Action.unbinds (b : Binding) : Action → Bool
  | .userStep (some (.unbind x)) => x == b
  | _ => false

/-- A new view under which request `r` sends from an address the host gave
up. -/
def Action.withdraws (r : Request) : Action → Bool
  | .setHost v => r.withdrawn v
  | _ => false

/-! ## Theorems: receiving -/

/-- RFC 768 Fields: every queued datagram costs at least eight budget octets,
an empty one included; every other delivery is an ICMP report. -/
theorem used_bounds_deliveries (s : State) (b : Binding) :
    8 * (s.inbox b).length ≤ used s b + 8 * reports s b := by
  unfold used reports
  generalize s.inbox b = q
  induction q with
  | nil => simp
  | cons d rest ih =>
    cases d <;> simp_all [Nat.mul_add] <;> omega

theorem bad_checksum_silent (s : State) (p : Datagram)
    (bad : validate s.requireChecksum p = .error .badChecksum) :
    receive s p = release (drop s .badChecksum) := by
  simp [receive, bad]

/-- RFC 8200 8.1: a datagram over IPv6 is counted as `ipv6ZeroChecksum`
exactly when it has a whole header with a zero Checksum field, whatever its
source, its Length and its octets. -/
theorem validate_ipv6_zero_iff (r : Bool) (p : Datagram)
    (family : sameFamily p.source p.destination = true) :
    validate r p = .error .ipv6ZeroChecksum ↔
      (p.source.isV4 = false ∧ zeroChecksumField p.bytes = true) := by
  unfold validate
  simp only [family, not_true_eq_false, ↓reduceIte]
  constructor
  · intro ok
    split at ok
    · assumption
    split at ok
    · cases ok
    split at ok
    · cases ok
    split at ok
    · cases ok
    split at ok
    · split at ok <;> cases ok
    split at ok <;> cases ok
  · intro zero
    simp [zero]

theorem ipv6_zero_checksum_dropped (s : State) (p : Datagram) (h : Header)
    (family : sameFamily p.source p.destination = true)
    (parsed : header p.bytes = some h)
    (v6 : p.source.isV4 = false) (zero : h.checksum = 0) :
    receive s p = release (drop s .ipv6ZeroChecksum) := by
  have counted := (validate_ipv6_zero_iff s.requireChecksum p family).mpr
    ⟨v6, (zeroChecksumField_iff _).mpr ⟨h, parsed, zero⟩⟩
  simp [receive, counted]

theorem ipv4_zero_checksum_accepted (r : Bool) (p : Datagram) (h : Header)
    (family : sameFamily p.source p.destination = true)
    (valid : invalidSource p.source = false) (parsed : header p.bytes = some h)
    (lengthOk : ¬(h.length < 8 ∨ p.bytes.length < h.length))
    (v4 : p.source.isV4 = true) (zero : h.checksum = 0) (optional : r = false) :
    validate r p = .ok h := by
  simp [validate, family, valid, parsed, lengthOk, v4, zero, optional]

/-- RFC 768 Fields: a Length below eight is discarded. `checked`: the
datagram is not an IPv6 one with a zero Checksum field, which is counted as
that instead (`validate_ipv6_zero_iff`). -/
theorem short_length_dropped (r : Bool) (p : Datagram) (h : Header)
    (family : sameFamily p.source p.destination = true)
    (valid : invalidSource p.source = false) (parsed : header p.bytes = some h)
    (checked : p.source.isV4 = true ∨ h.checksum ≠ 0)
    (short : h.length < 8) : validate r p = .error .badLength := by
  have zero : ¬(p.source.isV4 = false ∧ zeroChecksumField p.bytes = true) := by
    rintro ⟨v6, z⟩
    obtain ⟨h', parsed', zero'⟩ := (zeroChecksumField_iff _).mp z
    rw [parsed] at parsed'
    cases parsed'
    rcases checked with v4 | nonzero
    · rw [v4] at v6; cases v6
    · exact nonzero zero'
  simp [validate, family, zero, valid, parsed, short]

/-- RFC 1122 4.1.3.6: a datagram from an invalid source is discarded. `checked`:
it is not an IPv6 one with a zero Checksum field, which is counted as that
instead (`validate_ipv6_zero_iff`); `invalid_source_never_accepted` covers
both. -/
theorem invalid_source_dropped (r : Bool) (p : Datagram)
    (family : sameFamily p.source p.destination = true)
    (checked : ¬(p.source.isV4 = false ∧ zeroChecksumField p.bytes = true))
    (invalid : invalidSource p.source = true) : validate r p = .error .invalidSource := by
  simp [validate, family, checked, invalid]

/-- RFC 1122 4.1.3.6: no datagram from an invalid source is accepted. -/
theorem invalid_source_never_accepted (r : Bool) (p : Datagram) (h : Header)
    (invalid : invalidSource p.source = true) : validate r p ≠ .ok h := by
  intro ok
  unfold validate at ok
  split at ok
  · cases ok
  split at ok
  · cases ok
  cases ok

theorem validated_length (r : Bool) (p : Datagram) (h : Header)
    (ok : validate r p = .ok h) : 8 ≤ h.length ∧ h.length ≤ p.bytes.length := by
  unfold validate at ok
  split at ok
  · cases ok
  split at ok
  · cases ok
  split at ok
  · cases ok
  split at ok
  · cases ok
  next h' parsed =>
    split at ok
    · cases ok
    next lengthOk =>
      change ¬ (h'.length < 8 ∨ p.bytes.length < h'.length) at lengthOk
      have : 8 ≤ h'.length ∧ h'.length ≤ p.bytes.length := by omega
      split at ok
      · split at ok
        · cases ok
        cases ok; exact this
      split at ok
      · cases ok; exact this
      · cases ok

/-- RFC 8200 8.1: no datagram over IPv6 with a zero Checksum field is
accepted. -/
theorem validated_checksum (r : Bool) (p : Datagram) (h : Header)
    (ok : validate r p = .ok h) : h.checksum ≠ 0 ∨ p.source.isV4 = true := by
  have parsed : header p.bytes = some h := by
    unfold validate at ok
    split at ok
    · cases ok
    split at ok
    · cases ok
    split at ok
    · cases ok
    split at ok
    · cases ok
    next h' parsed =>
      split at ok
      · cases ok
      split at ok
      · split at ok
        · cases ok
        cases ok; exact parsed
      split at ok
      · cases ok; exact parsed
      · cases ok
  by_cases zero : h.checksum = 0
  · right
    cases v4 : p.source.isV4
    · exfalso
      unfold validate at ok
      split at ok
      · cases ok
      split at ok
      · cases ok
      · rename_i counted
        exact counted ⟨v4, (zeroChecksumField_iff _).mpr ⟨h, parsed, zero⟩⟩
    · rfl
  · exact Or.inl zero

theorem bound_delivery (s : State) (p : Datagram) (h : Header) (b : Binding)
    (valid : validate s.requireChecksum p = .ok h)
    (found : lookup s p.specificDestination h.dstPort = some b)
    (room : ¬s.receiveBuffer < used s b + (received p h).payload.length + 8) :
    receive s p = release (enqueue s b (.datagram (received p h))) := by
  simp [receive, valid, found, room]

theorem full_binding_drops (s : State) (p : Datagram) (h : Header) (b : Binding)
    (valid : validate s.requireChecksum p = .ok h)
    (found : lookup s p.specificDestination h.dstPort = some b)
    (full : s.receiveBuffer < used s b + (received p h).payload.length + 8) :
    receive s p = release (drop s .full) := by
  simp [receive, valid, found, full]

theorem port_unreachable_stored (s : State) (p : Datagram) (h : Header)
    (valid : validate s.requireChecksum p = .ok h)
    (unbound : lookup s p.specificDestination h.dstPort = none)
    (reports : s.reportUnreachable = true) (allowed : p.replyAllowed = true)
    (unicast : broadcastOrMulticast p = false) :
    receive s p = { s with verdict := some (.portUnreachable p) } := by
  simp [receive, valid, unbound, unreachable, reports, allowed, unicast]

/-- RFC 1122 3.2.2: no ICMP error for a datagram sent to a broadcast or
multicast address, directed broadcasts included. -/
theorem no_unreachable_for_group (s : State) (p : Datagram) (h : Header)
    (valid : validate s.requireChecksum p = .ok h)
    (unbound : lookup s p.specificDestination h.dstPort = none)
    (group : broadcastOrMulticast p = true) :
    receive s p = release (drop s .noPort) := by
  simp [receive, valid, unbound, unreachable, group]

theorem no_unreachable_when_forbidden (s : State) (p : Datagram) (h : Header)
    (valid : validate s.requireChecksum p = .ok h)
    (unbound : lookup s p.specificDestination h.dstPort = none)
    (forbidden : p.replyAllowed = false) :
    receive s p = release (drop s .noPort) := by
  simp [receive, valid, unbound, unreachable, forbidden]

/-- RFC 1122 4.1.3.5: the specific-destination address is passed up. -/
theorem delivery_names_destination (p : Datagram) (h : Header) :
    (received p h).specificDestination = p.specificDestination ∧
      (received p h).source = p.source ∧ (received p h).options = p.options := by
  simp [received]

/-- RFC 6633 5: a Source Quench changes nothing but its drop count. -/
theorem source_quench_discarded (s : State) (e : IcmpError) (quench : sourceQuench e = true) :
    receiveIcmp s e = drop s .sourceQuench := by
  simp [receiveIcmp, quench]

/-- RFC 1122 4.1.3.3: every matched report other than Source Quench is queued
whole, whatever `used`, `receiveBuffer` and the reports the binding holds
are. None is discarded for want of room. -/
theorem icmp_passed_up (s : State) (e : IcmpError) (a b c d : Octet) (rest : List Octet)
    (k : Binding) (notQuench : sourceQuench e = false)
    (quoted : e.quoted = a :: b :: c :: d :: rest)
    (found : lookup s e.localAddress (word a b) = some k) :
    receiveIcmp s e = enqueue s k (.icmpError
      { error := e, localPort := word a b, remotePort := word c d }) := by
  simp [receiveIcmp, notQuench, quoted, found]

/-- The report bound is kept by flow control, not by discarding: while a
binding holds `reportCapacity` unread reports, an input from IP is refused
and stays with IP, and nothing changes. -/
theorem full_reports_hold_input (s s' : State) (i : IpInput) (o : Observation)
    (full : reportsFull s = true) (step : Transition s (.ipStep (some i)) o s') :
    o = .stepped false ∧ s' = s := by
  cases step with
  | ipFull => exact ⟨rfl, rfl⟩
  | ipInput _ room => simp [ipRoom, full] at room

/-- Every input UDP takes from IP arrives with room for a report at every
binding: each bound endpoint holds fewer than `reportCapacity`. -/
theorem taken_input_has_room (s : State) (room : ipRoom s = true) (k : Binding)
    (bound : k ∈ s.bound) : reports s k < s.reportCapacity := by
  simp only [ipRoom, reportsFull, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
    decide_eq_true_eq] at room
  exact Nat.lt_of_not_le (room.2 k bound)

theorem receive_keeps_command_room (s : State) (i : IpInput) :
    userRoom (ipInput s i) = userRoom s := by
  cases i with
  | datagram p =>
    simp only [ipInput, receive]
    split
    · rfl
    · split
      · split <;> rfl
      · simp only [unreachable]; split <;> rfl
  | icmp e =>
    simp only [ipInput, receiveIcmp]
    split
    · rfl
    · split
      · split <;> rfl
      · rfl

/-- Every datagram leaves exactly one verdict: a Port Unreachable request for
that very datagram, or a release. -/
theorem receive_verdict (s : State) (p : Datagram) :
    (receive s p).verdict = some .release ∨
      (receive s p).verdict = some (.portUnreachable p) := by
  unfold receive
  split
  · exact Or.inl rfl
  · dsimp only
    split
    · split <;> exact Or.inl rfl
    · unfold unreachable
      split
      · exact Or.inr rfl
      · exact Or.inl rfl

/-- An ICMP error leaves the verdict slot as it was: it is not a datagram IP
keeps anything for. -/
theorem receiveIcmp_verdict (s : State) (e : IcmpError) :
    (receiveIcmp s e).verdict = s.verdict := by
  unfold receiveIcmp
  split
  · rfl
  · split
    · dsimp only
      split <;> rfl
    · rfl

#print axioms receive_verdict
#print axioms receiveIcmp_verdict

/-! ## Theorems: commands -/

/-- RFC 768 User Interface, with the configured socket capacity: a grant
always has a table entry available. -/
theorem bind_ok_has_room (s : State) (address : Option Address) (port : Word) (b : Binding)
    (allowed : BindResult s address port (.ok b)) : s.bound.length < s.socketCapacity := by
  by_cases room : s.bound.length < s.socketCapacity
  · exact room
  have full : s.socketCapacity ≤ s.bound.length := by omega
  unfold BindResult at allowed
  split at allowed
  · cases allowed
  split at allowed
  · split at allowed
    · cases allowed
    · simp at allowed
  · simp at allowed

/-- RFC 768 User Interface, with the configured socket capacity: `noRoom`
cannot be used to refuse a bind while a table entry is available. -/
theorem bind_no_room_only_when_full (s : State) (address : Option Address) (port : Word)
    (allowed : BindResult s address port (.error .noRoom)) :
    s.socketCapacity ≤ s.bound.length := by
  by_cases h : s.socketCapacity ≤ s.bound.length
  · exact h
  unfold BindResult at allowed
  split at allowed
  · cases allowed
  split at allowed
  · split at allowed
    · cases allowed
    · simp at allowed
  · simp at allowed

/-- RFC 768 User Interface: a free named port fails exactly at the engine's
configured capacity, while address and port conflicts retain precedence. -/
theorem bind_named_no_room_iff (s : State) (address : Option Address) (port : Word)
    (localAddress : foreign s address = false) (named : port.val ≠ 0) :
    BindResult s address port (.error .noRoom) ↔
      conflicts s ⟨address, port⟩ = false ∧ s.socketCapacity ≤ s.bound.length := by
  cases h : conflicts s ⟨address, port⟩ <;> simp [BindResult, localAddress, named, h]

/-- RFC 768 User Interface: an allowed bind preserves the configured table
bound, including a table of capacity zero. -/
theorem bind_keeps_capacity (s : State) (address : Option Address) (port : Word)
    (result : Except BindError Binding) (bounded : s.bound.length ≤ s.socketCapacity)
    (allowed : BindResult s address port result) :
    (bind s address port result).bound.length ≤ (bind s address port result).socketCapacity := by
  cases result with
  | error e => simpa [bind] using bounded
  | ok b =>
    have room := bind_ok_has_room s address port b allowed
    simpa [bind] using Nat.succ_le_of_lt room

theorem bind_named_in_use (s : State) (address : Option Address) (port : Word)
    (result : Except BindError Binding) (isLocal : ∀ a, address = some a → a ∈ s.addresses)
    (named : port.val ≠ 0) (taken : conflicts s ⟨address, port⟩ = true)
    (allowed : BindResult s address port result) : result = .error .inUse := by
  unfold BindResult at allowed
  cases address with
  | none => simp_all [foreign]
  | some a => simp_all [foreign]

/-- RFC 8085 5.1: "A UDP receiver SHOULD NOT bind to port zero", and "A UDP
sender SHOULD NOT use a source port value of zero": a bind never gives port
zero, and every send goes out from a bound endpoint. -/
theorem bind_port_nonzero (s : State) (address : Option Address) (port : Word) (b : Binding)
    (allowed : BindResult s address port (.ok b)) : b.port.val ≠ 0 := by
  unfold BindResult at allowed
  split at allowed
  · cases allowed
  split at allowed
  · rename_i named
    split at allowed
    · cases allowed
    split at allowed
    · cases allowed
    · cases allowed; exact named
  · rcases allowed with ⟨q, range, -, result⟩ | ⟨-, result⟩
    · split at result
      · cases result
      · cases result
        have := s.ephemeralPorts.registered
        have := range.1
        show q.val ≠ 0
        omega
    · cases result

theorem bind_ephemeral_free (s : State) (address : Option Address) (b : Binding)
    (allowed : BindResult s address ⟨0, by decide⟩ (.ok b)) :
    ephemeral s.ephemeralPorts b.port ∧ conflicts s b = false ∧ b.address = address := by
  have room := Nat.not_le_of_lt (bind_ok_has_room s address ⟨0, by decide⟩ b allowed)
  unfold BindResult at allowed
  simp only [room, ite_false] at allowed
  by_cases hx : foreign s address = true
  · rw [ite_eq_left hx] at allowed; cases allowed
  rw [ite_eq_right hx, ite_eq_right (by simp)] at allowed
  rcases allowed with ⟨p, eph, free, eq⟩ | ⟨_, bad⟩
  · cases eq; exact ⟨eph, free, rfl⟩
  · cases bad

theorem sendResult_ok (s : State) (c : Send) (a : Address) (ok : sendResult s c = .ok a) :
    c.binding ∈ s.bound ∧ chooseSource s c = .ok a ∧ fits s c a = true := by
  unfold sendResult at ok
  split at ok
  · cases ok
  next mem =>
    split at ok
    · cases ok
    split at ok
    · cases ok
    next a' hc =>
      split at ok
      · next hf => cases ok; exact ⟨Classical.not_not.mp mem, hc, hf⟩
      · cases ok

/-- A send's source is one of this host's addresses, of the destination's
family (RFC 1122 4.1.3.6), given IP's GET_SRCADDR does so. -/
theorem send_source_local (s : State) (c : Send) (a : Address)
    (sound : SourceSound s.ip s.addresses) (allowed : SendResult s c (.ok a)) :
    a ∈ s.addresses ∧ sameFamily a c.destination = true := by
  have ⟨_, hc, _⟩ := sendResult_ok s c a allowed.symm
  unfold chooseSource at hc
  split at hc
  · cases hc
  · split at hc
    · cases hc
    split at hc
    · cases hc
    next fam nl =>
      cases hc
      exact ⟨Classical.not_not.mp nl, by simpa using fam⟩
  · split at hc
    · next a' h => cases hc; exact sound _ _ _ h
    · cases hc

/-- A send goes out only from a bound endpoint, so the datagram's source port
is a bound port (RFC 768 Fields: "the port of the sending process"). -/
theorem send_from_binding (s : State) (c : Send) (a : Address)
    (allowed : SendResult s c (.ok a)) : c.binding ∈ s.bound :=
  (sendResult_ok s c a allowed.symm).1

/-- An unbound endpoint cannot send. -/
theorem unbound_send_refused (s : State) (c : Send) (r : Except SendError Address)
    (unbound : c.binding ∉ s.bound) (allowed : SendResult s c r) : r = .error .notBound := by
  simp [SendResult, sendResult, unbound] at allowed; exact allowed

/-- What is sent fits the length field of its family with its options, and
MMS_S (RFC 791 3.1, RFC 8200 3, RFC 1122 3.3.3). -/
theorem sent_fits (s : State) (c : Send) (a : Address) (allowed : SendResult s c (.ok a)) :
    c.payload.length + 8 ≤ lengthLimit c.destination.isV4 c.options.length ∧
      c.payload.length + 8 + c.options.length ≤
        (s.ip.maxSizes a c.destination c.tosValue).2 := by
  have ⟨_, _, hf⟩ := sendResult_ok s c a allowed.symm
  simpa [fits] using hf

/-- An IPv4 datagram is never accepted beyond what Total Length can carry. -/
theorem ipv4_send_fits_total_length (s : State) (c : Send) (a : Address)
    (v4 : c.destination.isV4 = true) (allowed : SendResult s c (.ok a)) :
    20 + c.options.length + (c.payload.length + 8) ≤ 65535 := by
  have h := (sent_fits s c a allowed).1
  simp [lengthLimit, v4] at h
  omega

theorem oversize_send_refused (s : State) (c : Send) (r : Except SendError Address)
    (large : c.payload.length + 8 > 65535) (allowed : SendResult s c r) :
    ∀ a, r ≠ .ok a := by
  intro a ok
  subst ok
  have h := (sent_fits s c a allowed).1
  unfold lengthLimit at h
  split at h <;> omega

/-- GET_SRCADDR names the source an unspecified send would use. -/
theorem query_matches_send (s : State) (c : Send) (a : Address)
    (wild : c.binding.address = none) (unnamed : c.source = none)
    (allowed : SendResult s c (.ok a)) : s.ip.source c.destination c.tosValue = some a := by
  have ⟨_, hc, _⟩ := sendResult_ok s c a allowed.symm
  simp only [chooseSource, namedSource, wild, unnamed] at hc
  split at hc
  · next a' h => cases hc; exact h
  · cases hc

theorem held_command_waits (s s' : State) (c : Command) (o : Observation)
    (busy : userRoom s = false) (t : Transition s (.userStep (some c)) o s') : s' = s := by
  cases t <;> simp_all

/-! ## Theorems: what is sent is what is received (RFC 768, RFC 8200 8.1) -/

theorem word_octets (n : Word) (rest : List Octet) :
    words (octets n ++ rest) = n.val + words rest := by
  simp only [octets, List.cons_append, List.nil_append, words, word_val]
  have := n.isLt
  omega

theorem header_datagramFor (c : Send) (a : Address) :
    header (datagramFor c a) = some
      ⟨c.binding.port.val, c.destinationPort.val, (c.payload.length + 8) % 65536,
        (if c.checksum then 65535 - (pseudoSum a c.destination (c.payload.length + 8) +
          c.binding.port.val + c.destinationPort.val + (c.payload.length + 8) +
          words c.payload) % 65535 else 0) % 65536⟩ := by
  simp only [datagramFor, octets, List.cons_append, List.nil_append, header_eight, word_val,
    Udp.Header.mk.injEq, Option.some.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- A datagram built by `datagramFor` passes the receiver's checks and carries
the sender's ports, length and payload. Sender and receiver agree on the
checksum, and the checksum field is never 0 when checksums are on. -/
theorem sent_datagram_received (c : Send) (a : Address) (d : Datagram) (r : Bool)
    (fits : c.payload.length + 8 ≤ 65535) (on : c.checksum = true)
    (family : sameFamily a c.destination = true) (valid : invalidSource a = false)
    (src : d.source = a) (dst : d.destination = c.destination)
    (bytes : d.bytes = datagramFor c a) :
    ∃ h, validate r d = .ok h ∧ h.srcPort = c.binding.port.val ∧
      h.dstPort = c.destinationPort.val ∧ h.length = c.payload.length + 8 ∧
      h.checksum ≠ 0 ∧ (received d h).payload = c.payload := by
  generalize hT : pseudoSum a c.destination (c.payload.length + 8) + c.binding.port.val +
    c.destinationPort.val + (c.payload.length + 8) + words c.payload = T
  have hdr := header_datagramFor c a
  simp only [on, ↓reduceIte, hT] at hdr
  have lmod : (c.payload.length + 8) % 65536 = c.payload.length + 8 := by omega
  have cmod : (65535 - T % 65535) % 65536 = 65535 - T % 65535 := by omega
  rw [lmod, cmod] at hdr
  have len : (datagramFor c a).length = c.payload.length + 8 := by
    simp [datagramFor, octets]
  have w : words (datagramFor c a) = c.binding.port.val + c.destinationPort.val +
      (c.payload.length + 8) % 65536 + (65535 - T % 65535) % 65536 + words c.payload := by
    simp only [datagramFor, on, ↓reduceIte, List.append_assoc, word_octets, hT]
    omega
  rw [lmod, cmod] at w
  have sum : sumChecks a c.destination (datagramFor c a) (c.payload.length + 8) := by
    unfold sumChecks
    rw [w]
    omega
  have fam' : sameFamily d.source d.destination = true := by rw [src, dst]; exact family
  have v' : invalidSource d.source = false := by rw [src]; exact valid
  refine ⟨⟨c.binding.port.val, c.destinationPort.val, c.payload.length + 8, 65535 - T % 65535⟩,
    ?_, rfl, rfl, rfl, ?_, ?_⟩
  · have notShort : ¬(c.payload.length + 8 < 8 ∨ c.payload.length + 8 < c.payload.length + 8) := by
      omega
    have nz : (65535 - T % 65535 = 0) = False := by
      apply propext; constructor
      · intro h; omega
      · intro h; exact h.elim
    have sum' : sumChecks d.source d.destination
        ((datagramFor c a).take (c.payload.length + 8)) (c.payload.length + 8) := by
      rw [src, dst, List.take_of_length_le (by omega)]; exact sum
    have checked : ¬(d.source.isV4 = false ∧ zeroChecksumField (datagramFor c a) = true) := by
      rintro ⟨-, zero⟩
      obtain ⟨h', parsed, none⟩ := (zeroChecksumField_iff _).mp zero
      rw [hdr] at parsed
      cases parsed
      have : 65535 - T % 65535 = 0 := none
      omega
    simp only [validate, fam', v', bytes, checked, hdr, len, notShort, nz, sum',
      not_true_eq_false,
      ite_false, ite_true, Bool.false_eq_true]
  · show 65535 - T % 65535 ≠ 0
    omega
  · simp only [received, bytes]
    simp [datagramFor, octets]

/-! ## Theorems: liveness

The environment drains: IP takes output when it can send (`drainIp`), and an
application that wants its data reads its binding (`drainUser`). These are the
fairness assumptions, and they are the environment's choices: UDP cannot make
IP send or an application read. Given them, nothing waits forever. -/

/-- An input from IP leaves what waits from a command, and the turn, as they
were. -/
theorem ipInput_keeps_pending (s : State) (i : IpInput) :
    (ipInput s i).pending = s.pending ∧ (ipInput s i).ipTurn = s.ipTurn := by
  cases i with
  | datagram p =>
    simp only [ipInput, receive]
    split
    · exact ⟨rfl, rfl⟩
    · split
      · split <;> exact ⟨rfl, rfl⟩
      · simp only [unreachable]
        split <;> exact ⟨rfl, rfl⟩
  | icmp e =>
    simp only [ipInput, receiveIcmp]
    split
    · exact ⟨rfl, rfl⟩
    · split
      · split <;> exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩

/-- Only a drain to IP takes a waiting verdict away: no input from IP is
taken while it waits. -/
theorem not_drainIp_keeps_verdict (s s' : State) (a : Action) (o : Observation) (v : Verdict)
    (t : Transition s a o s') (notIp : a.isDrainIp = false) (has : s.verdict = some v) :
    s'.verdict = some v ∧ s'.ipTurn = s.ipTurn := by
  cases t with
  | ipInput i room => simp [ipRoom, has] at room
  | userBind => simp [bind, has]
  | userUnbind => simp [unbind, has]
  | userSend => simp [send, has]
  | userSource => simp [querySource, has]
  | userMaxSizes => simp [queryMaxSizes, has]
  | userAdvise => simp [advise, has]
  | drainUser b =>
    simp only [userOutput]; split <;> simp [has]
  | drainAnswer => simp [answerOutput, has]
  | drainIp => simp [Action.isDrainIp] at notIp
  | setHost v =>
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hr, ht⟩ := setHost_keeps s v
    exact ⟨hr.trans has, ht⟩
  | _ => exact ⟨has, rfl⟩

/-- Only a drain to IP, or a new view under which it sends from an address
the host gave up, takes a waiting request away. -/
theorem not_drainIp_keeps_pending (s s' : State) (a : Action) (o : Observation)
    (out : Request) (t : Transition s a o s') (notIp : a.isDrainIp = false)
    (kept : a.withdraws out = false)
    (has : s.pending = some out) : s'.pending = some out ∧ s'.ipTurn = s.ipTurn := by
  have busy : userRoom s = false := by simp [userRoom, has]
  cases t with
  | ipInput i =>
    obtain ⟨hp, ht⟩ := ipInput_keeps_pending s i
    exact ⟨hp.trans has, ht⟩
  | userBind _ _ _ room => simp_all
  | userUnbind _ room => simp_all
  | userSend _ _ room => simp_all
  | userSource _ _ room => simp_all
  | userMaxSizes _ _ _ room => simp_all
  | userAdvise _ room => simp_all
  | drainUser b =>
    simp only [userOutput]; split <;> simp [has]
  | drainAnswer => simp [answerOutput, has]
  | drainIp => simp [Action.isDrainIp] at notIp
  | setHost v =>
    have hk : out.withdrawn v = false := by simpa [Action.withdraws] using kept
    refine ⟨?_, (setHost_keeps s v).2.2.2.2.2.2.2.2.2.2.2.2⟩
    rw [setHost_pending, has]
    simp [hk]
  | _ => exact ⟨has, rfl⟩

theorem countP_cons_false {p : Action → Bool} {a : Action} {«as» : List Action}
    (h : p a = false) : (a :: «as»).countP p = «as».countP p := by
  simp [h]

theorem countP_cons_true {p : Action → Bool} {a : Action} {«as» : List Action}
    (h : p a = true) : (a :: «as»).countP p = «as».countP p + 1 := by
  simp [h]

/-- A waiting verdict goes to IP within two `drainIp` steps, whatever else
happens in between. -/
theorem verdict_sent (s s' : State) (acts : List Action) (obs : List Observation)
    (v : Verdict) (run : Run s acts obs s') (has : s.verdict = some v)
    (drained : (if s.ipTurn = .verdict then 1 else 2) ≤ acts.countP Action.isDrainIp) :
    Observation.ip (some v.output) ∈ obs := by
  induction run with
  | nil s₀ =>
    simp only [List.countP_nil] at drained
    split at drained <;> omega
  | @cons s₀ s₁ s₂ a o «as» os t rest ih =>
    cases hA : a.isDrainIp with
    | false =>
      have ⟨h1, h2⟩ := not_drainIp_keeps_verdict s₀ s₁ a o v t hA has
      rw [countP_cons_false hA, ← h2] at drained
      exact List.mem_cons_of_mem _ (ih h1 drained)
    | true =>
      rw [countP_cons_true hA] at drained
      cases t with
      | drainIp =>
        cases hp : s₀.pending with
        | none =>
          have e : (ipOutput s₀).1 = some v.output := by simp [ipOutput, hp, has]
          rw [e]; exact List.mem_cons_self
        | some out =>
          cases ht : s₀.ipTurn with
          | verdict =>
            have e : (ipOutput s₀).1 = some v.output := by
              simp [ipOutput, hp, has, ht]
            rw [e]; exact List.mem_cons_self
          | send =>
            have e : (ipOutput s₀).2.verdict = some v ∧ (ipOutput s₀).2.ipTurn = .verdict := by
              simp [ipOutput, hp, has, ht]
            refine List.mem_cons_of_mem _ (ih e.1 ?_)
            rw [e.2, ite_eq_left rfl]
            rw [ht, ite_eq_right (by decide)] at drained
            omega
      | _ => simp [Action.isDrainIp] at hA

/-- An accepted send, or delivery advice, goes to IP within two `drainIp`
steps, however many verdicts come between, unless the host first gives up
the address it sends from (RFC 2131 4.4.5). -/
theorem send_sent (s s' : State) (acts : List Action) (obs : List Observation)
    (out : Request) (run : Run s acts obs s') (has : s.pending = some out)
    (kept : ∀ a ∈ acts, a.withdraws out = false)
    (drained : (if s.ipTurn = .send then 1 else 2) ≤ acts.countP Action.isDrainIp) :
    Observation.ip (some out.output) ∈ obs := by
  induction run with
  | nil s₀ =>
    simp only [List.countP_nil] at drained
    split at drained <;> omega
  | @cons s₀ s₁ s₂ a o «as» os t rest ih =>
    cases hA : a.isDrainIp with
    | false =>
      have ⟨h1, h2⟩ := not_drainIp_keeps_pending s₀ s₁ a o out t hA
        (kept a List.mem_cons_self) has
      rw [countP_cons_false hA, ← h2] at drained
      exact List.mem_cons_of_mem _ (ih h1 (fun x hx => kept x (List.mem_cons_of_mem _ hx))
        drained)
    | true =>
      rw [countP_cons_true hA] at drained
      cases t with
      | drainIp =>
        cases hr : s₀.verdict with
        | none =>
          have e : (ipOutput s₀).1 = some out.output := by simp [ipOutput, hr, has]
          rw [e]; exact List.mem_cons_self
        | some rep =>
          cases ht : s₀.ipTurn with
          | send =>
            have e : (ipOutput s₀).1 = some out.output := by simp [ipOutput, hr, has, ht]
            rw [e]; exact List.mem_cons_self
          | verdict =>
            have e : (ipOutput s₀).2.pending = some out ∧ (ipOutput s₀).2.ipTurn = .send := by
              simp [ipOutput, hr, has, ht]
            refine List.mem_cons_of_mem _
              (ih e.1 (fun x hx => kept x (List.mem_cons_of_mem _ hx)) ?_)
            rw [e.2, ite_eq_left rfl]
            rw [ht, ite_eq_right (by decide)] at drained
            omega
      | _ => simp [Action.isDrainIp] at hA


def Grows (s s' : State) (b : Binding) : Prop := ∃ extra, s'.inbox b = s.inbox b ++ extra

theorem grows_refl (s : State) (b : Binding) : Grows s s b := ⟨[], by simp⟩
theorem grows_drop (s : State) (b : Binding) (r : DropReason) : Grows s (drop s r) b :=
  ⟨[], by simp [drop]⟩
theorem grows_enqueue (s : State) (b k : Binding) (d : Delivery) : Grows s (enqueue s k d) b := by
  by_cases e : b = k
  · exact ⟨[d], by simp [enqueue, e]⟩
  · exact ⟨[], by simp [enqueue, e]⟩

theorem grows_release {s s' : State} {b : Binding} (h : Grows s s' b) : Grows s (release s') b := h

theorem ipInput_grows (s : State) (i : IpInput) (b : Binding) : Grows s (ipInput s i) b := by
  cases i with
  | datagram p =>
    simp only [ipInput, receive]
    split
    · exact grows_release (grows_drop _ _ _)
    · split
      · split
        · exact grows_release (grows_drop _ _ _)
        · exact grows_release (grows_enqueue _ _ _ _)
      · simp only [unreachable]
        split
        · exact ⟨[], by simp⟩
        · exact grows_release (grows_drop _ _ _)
  | icmp e =>
    simp only [ipInput, receiveIcmp]
    split
    · exact grows_drop _ _ _
    · split
      · split
        · exact grows_enqueue _ _ _ _
        · exact grows_drop _ _ _
      · exact grows_drop _ _ _

/-- Every step but reading or unbinding `b` only adds to the end of `b`'s
inbox. -/
theorem step_grows (s s' : State) (a : Action) (o : Observation) (b : Binding)
    (t : Transition s a o s') (notDrain : a.drains b = false)
    (notUnbind : a.unbinds b = false) : Grows s s' b := by
  cases t with
  | ipInput i => exact ipInput_grows s i b
  | userBind => exact ⟨[], by simp [bind]⟩
  | userUnbind x =>
    have : x ≠ b := by simpa [Action.unbinds] using notUnbind
    exact ⟨[], by simp [unbind, Ne.symm this]⟩
  | userSend => exact ⟨[], by simp [send]⟩
  | userSource => exact ⟨[], by simp [querySource]⟩
  | userMaxSizes => exact ⟨[], by simp [queryMaxSizes]⟩
  | userAdvise => exact ⟨[], by simp [advise]⟩
  | drainUser x =>
    have : x ≠ b := by simpa [Action.drains] using notDrain
    simp only [userOutput]
    split
    · exact ⟨[], by simp [Ne.symm this]⟩
    · exact grows_refl _ _
  | drainAnswer => exact ⟨[], by simp [answerOutput]⟩
  | drainIp =>
    simp only [ipOutput]
    split <;> exact ⟨[], by simp⟩
  | setHost v => exact ⟨[], by simp [(setHost_keeps s v).2.2.2.1]⟩
  | _ => exact grows_refl _ _

/-- A delivery waiting at position `i` of binding `b` reaches the application
within `i + 1` reads of `b`, unless the application unbinds `b`. Arrivals at
other bindings and other traffic cannot hold it back. -/
theorem delivery_read (s s' : State) (acts : List Action) (obs : List Observation)
    (b : Binding) (i : Nat) (d : Delivery) (run : Run s acts obs s')
    (at_ : (s.inbox b)[i]? = some d)
    (kept : ∀ a ∈ acts, a.unbinds b = false)
    (reads : i < acts.countP (Action.drains b)) :
    Observation.delivery b (some d) ∈ obs := by
  induction run generalizing i with
  | nil => simp at reads
  | @cons s₀ s₁ s₂ a o «as» os t rest ih =>
    have keptA : a.unbinds b = false := kept a (by simp)
    have keptAs : ∀ x ∈ «as», x.unbinds b = false := fun x m => kept x (by simp [m])
    cases hA : a.drains b with
    | false =>
      have ⟨extra, g⟩ := step_grows s₀ s₁ a o b t hA keptA
      have lt : i < (s₀.inbox b).length := by
        rcases List.getElem?_eq_some_iff.mp at_ with ⟨h, _⟩; exact h
      have at' : (s₁.inbox b)[i]? = some d := by
        rw [g, List.getElem?_append_left lt]; exact at_
      rw [countP_cons_false hA] at reads
      exact List.mem_cons_of_mem _ (ih i at' keptAs reads)
    | true =>
      cases t with
      | drainUser x =>
        have xb : x = b := by simpa [Action.drains] using hA
        subst xb
        cases hq : s₀.inbox x with
        | nil => simp [hq] at at_
        | cons d₀ tail =>
          cases i with
          | zero =>
            simp [hq] at at_
            simp [userOutput, hq, at_]
          | succ k =>
            refine List.mem_cons_of_mem _ (ih k ?_ keptAs ?_)
            · simp [userOutput, hq]; simpa [hq] using at_
            · rw [countP_cons_true hA] at reads; omega
      | _ => simp [Action.drains] at hA

/-! ## Theorems: ICMP errors reach the sender (RFC 1122 4.1.3.3)

Every send goes out from a bound endpoint, bindings never overlap, so an ICMP
error about a datagram this engine sent reaches the endpoint that sent it,
whole, as long as that endpoint is still bound. -/

theorem overlap_comm (x y : Binding) : overlap x y = overlap y x := by
  unfold overlap
  have h1 : (x.port == y.port) = (y.port == x.port) :=
    Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq]; exact eq_comm)
  have h2 : (x.address == y.address) = (y.address == x.address) :=
    Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq]; exact eq_comm)
  rw [h1, h2]
  cases x.address.isNone <;> cases y.address.isNone <;> simp

theorem bind_ok_free (s : State) (address : Option Address) (port : Word) (b : Binding)
    (allowed : BindResult s address port (.ok b)) : conflicts s b = false := by
  have room := Nat.not_le_of_lt (bind_ok_has_room s address port b allowed)
  unfold BindResult at allowed
  simp only [room, ite_false] at allowed
  split at allowed
  · cases allowed
  split at allowed
  · split at allowed
    · cases allowed
    · next free => cases allowed; simpa using free
  · rcases allowed with ⟨p, _, free, eq⟩ | ⟨_, bad⟩
    · cases eq; exact free
    · cases bad

theorem ipInput_bound (s : State) (i : IpInput) : (ipInput s i).bound = s.bound := by
  cases i with
  | datagram p =>
    simp only [ipInput, receive]
    split
    · rfl
    · split
      · split <;> rfl
      · simp only [unreachable]; split <;> rfl
  | icmp e =>
    simp only [ipInput, receiveIcmp]
    split
    · rfl
    · split
      · split <;> rfl
      · rfl

theorem bind_keeps_noOverlap (s : State) (address : Option Address) (port : Word)
    (result : Except BindError Binding) (inv : NoOverlap s)
    (allowed : BindResult s address port result) : NoOverlap (bind s address port result) := by
  cases result with
  | error e => intro x mx y my hxy; exact inv x mx y my hxy
  | ok b =>
    have free := bind_ok_free s address port b allowed
    have none : ∀ y ∈ s.bound, overlap y b = false := by
      intro y my
      cases h : overlap y b
      · rfl
      · have : conflicts s b = true := List.any_eq_true.mpr ⟨y, my, h⟩
        rw [free] at this; cases this
    intro x mx y my hxy
    simp only [bind, mem_orderedBindings, List.mem_cons] at mx my
    rcases mx with rfl | mx <;> rcases my with rfl | my
    · rfl
    · rw [overlap_comm] at hxy; rw [none y my] at hxy; cases hxy
    · rw [none x mx] at hxy; cases hxy
    · exact inv x mx y my hxy

/-- Bindings never overlap: every step keeps it. -/
theorem transition_keeps_noOverlap (s s' : State) (a : Action) (o : Observation)
    (inv : NoOverlap s) (t : Transition s a o s') : NoOverlap s' := by
  cases t with
  | ipInput i => intro x mx y my; rw [ipInput_bound] at mx my; exact inv x mx y my
  | userBind _ _ result _ allowed => exact bind_keeps_noOverlap s _ _ result inv allowed
  | userUnbind b =>
    intro x mx y my
    simp only [unbind, List.mem_filter] at mx my
    exact inv x mx.1 y my.1
  | userSend => exact inv
  | userSource => exact inv
  | userMaxSizes => exact inv
  | userAdvise => exact inv
  | drainUser b =>
    simp only [userOutput]; split
    · exact inv
    · exact inv
  | drainAnswer => exact inv
  | drainIp => simp only [ipOutput]; split <;> exact inv
  | setHost v => intro x mx y my; rw [(setHost_keeps s v).2.2.1] at mx my; exact inv x mx y my
  | _ => exact inv

theorem initial_noOverlap (addresses : List Address) (ip : IpServices) (n q : Nat)
    (e : PortRange) (r c : Bool) : NoOverlap (initial addresses ip n q e r c) := by
  intro x mx; simp [initial] at mx

/-- Canonical binding enumeration is preserved by every action. -/
theorem Transition.ordered {s s' : State} {a : Action} {o : Observation}
    (t : Transition s a o s') (h : orderedBindings s.bound = s.bound) :
    orderedBindings s'.bound = s'.bound := by
  cases t with
  | ipInput i => simpa only [ipInput_bound] using h
  | userBind _ _ result _ _ => cases result <;> simp only [bind, orderedBindings_idem, h]
  | userUnbind b =>
    simpa only [unbind, h] using orderedBindings_filter s.bound (fun x => x != b)
  | drainUser b => simp only [userOutput]; split <;> exact h
  | drainIp => simp only [ipOutput]; split <;> exact h
  | setHost v => rw [(setHost_keeps s v).2.2.1]; exact h
  | _ => exact h

theorem Run.ordered {s s' : State} {as_ : List Action} {os : List Observation}
    (run : Run s as_ os s') (h : orderedBindings s.bound = s.bound) :
    orderedBindings s'.bound = s'.bound := by
  induction run with
  | nil => exact h
  | cons t _ ih => exact ih (t.ordered h)

#print axioms Transition.ordered
#print axioms Run.ordered

/-- With no overlapping bindings, an address and port a binding covers are
looked up to that binding. -/
theorem lookup_finds (s : State) (inv : NoOverlap s) (k : Binding) (mem : k ∈ s.bound)
    (address : Address) (port : Nat) (p : k.port.val = port)
    (covers : k.address = none ∨ k.address = some address) :
    lookup s address port = some k := by
  have portEq : ∀ b : Binding, b.port.val = port → b.port = k.port := fun b h =>
    Fin.ext (by rw [h, p])
  unfold lookup
  rcases covers with wild | named
  · have exactNone : s.bound.find? (fun b => b.address == some address && b.port.val == port)
        = none := by
      cases h : s.bound.find? (fun b => b.address == some address && b.port.val == port) with
      | none => rfl
      | some b =>
        have pb := List.find?_some h
        have mb := List.mem_of_find?_eq_some h
        simp only [Bool.and_eq_true, beq_iff_eq] at pb
        have ov : overlap b k = true := by simp [overlap, portEq b pb.2, wild]
        have := inv b mb k mem ov
        subst this
        rw [wild] at pb; cases pb.1
    rw [exactNone]
    cases h : s.bound.find? (fun b => b.address.isNone && b.port.val == port) with
    | none =>
      have := List.find?_eq_none.mp h k mem
      simp [wild, p] at this
    | some b =>
      have pb := List.find?_some h
      have mb := List.mem_of_find?_eq_some h
      simp only [Bool.and_eq_true, beq_iff_eq] at pb
      have ov : overlap b k = true := by simp [overlap, portEq b pb.2, wild]
      simp [inv b mb k mem ov]
  · cases h : s.bound.find? (fun b => b.address == some address && b.port.val == port) with
    | none =>
      have := List.find?_eq_none.mp h k mem
      simp [named, p] at this
    | some b =>
      have pb := List.find?_some h
      have mb := List.mem_of_find?_eq_some h
      simp only [Bool.and_eq_true, beq_iff_eq] at pb
      have ov : overlap b k = true := by simp [overlap, portEq b pb.2, pb.1, named]
      simp [inv b mb k mem ov]

/-- RFC 1122 4.1.3.3: an ICMP error other than Source Quench about a datagram
sent from binding `k` (its source address is one `k` covers, and the quoted
UDP header starts with `k`'s port) is queued whole at `k`. -/
theorem icmp_reaches_sender (s : State) (e : IcmpError) (k : Binding) (inv : NoOverlap s)
    (mem : k ∈ s.bound) (covers : k.address = none ∨ k.address = some e.localAddress)
    (notQuench : sourceQuench e = false) (c d : Octet) (rest : List Octet)
    (quoted : e.quoted = octets k.port ++ c :: d :: rest) :
    receiveIcmp s e = enqueue s k (.icmpError
      { error := e, localPort := k.port.val, remotePort := word c d }) := by
  have wk : words (octets k.port) = k.port.val := by
    have := word_octets k.port []; simpa [words] using this
  cases ho : octets k.port with
  | nil => simp [octets] at ho
  | cons a tl =>
    cases tl with
    | nil => simp [octets] at ho
    | cons b tl' =>
      cases tl' with
      | cons _ _ => simp [octets] at ho
      | nil =>
        rw [ho] at quoted
        have hw : word a b = k.port.val := by rw [ho] at wk; simpa [words] using wk
        have found := lookup_finds s inv k mem e.localAddress (word a b) hw.symm covers
        have := icmp_passed_up s e a b c d rest k notQuench (by simpa using quoted) found
        rw [this, hw]

/-! ## RFC examples

The worked datagram of the protocol spec (`Udp` namespace): 192.0.2.1 port
1234 to 198.51.100.2 port 53 with data "abc", whose RFC 768 checksum is
0x4A37. Checks are by `decide`, or by `rfl` (kernel evaluation) for results
of type `Except`, which has no decidable equality. -/

-- Reading a header goes through the protocol spec's octets, which takes
-- more unfolding than the default depth allows for the `rfl` checks.
set_option maxRecDepth 4096

private def exHere : Address := .v4 [192, 0, 2, 1] rfl
private def exThere : Address := .v4 [198, 51, 100, 2] rfl
private def exHere6 : Address := .v6 (List.replicate 15 0 ++ [1]) rfl
private def exThere6 : Address := .v6 (List.replicate 15 0 ++ [2]) rfl
private def exSend : Send :=
  { binding := ⟨none, 1234⟩, destination := exThere, destinationPort := 53,
    payload := [97, 98, 99] }
private def exArrival (source destination : Address) (bytes : List Octet) : Datagram :=
  { source, destination, specificDestination := destination, bytes, options := [], tos := 0,
    replyAllowed := true, directedBroadcast := false }

/-- RFC 768 Fields: the header is source port, destination port, Length
(header plus data: 11) and the checksum 0x4A37, then the data. -/
example : datagramFor exSend exHere =
    [0x04, 0xD2, 0x00, 0x35, 0x00, 0x0B, 0x4A, 0x37, 97, 98, 99] := by decide

/-- RFC 768 and RFC 1122 4.1.3.4: the receiver validates it. -/
example : validate false (exArrival exHere exThere (datagramFor exSend exHere)) =
    .ok ⟨1234, 53, 11, 0x4A37⟩ := by rfl

/-- RFC 1122 4.1.3.4: one data octet changed is a bad checksum, silently
discarded (`bad_checksum_silent`). -/
example : validate false (exArrival exHere exThere
    [0x04, 0xD2, 0x00, 0x35, 0x00, 0x0B, 0x4A, 0x37, 97, 98, 100]) = .error .badChecksum := by rfl

/-- RFC 768 Fields and RFC 1122 4.1.3.4: a zero checksum over IPv4 means none
was sent; it is accepted unless the receiver requires checksums. -/
example : validate false (exArrival exHere exThere
    [0x04, 0xD2, 0x00, 0x35, 0x00, 0x0B, 0, 0, 97, 98, 99]) = .ok ⟨1234, 53, 11, 0⟩ := by rfl

example : validate true (exArrival exHere exThere
    [0x04, 0xD2, 0x00, 0x35, 0x00, 0x0B, 0, 0, 97, 98, 99]) = .error .noChecksum := by rfl

/-- RFC 8200 8.1: "IPv6 receivers must discard UDP packets containing a zero
checksum". -/
example : validate false (exArrival exHere6 exThere6
    [0x04, 0xD2, 0x00, 0x35, 0x00, 0x0B, 0, 0, 97, 98, 99]) = .error .ipv6ZeroChecksum := by rfl

/-- RFC 8200 8.1: an IPv6 send with checksums off is refused. -/
example (s : State) (bound : exSend.binding ∈ s.bound) :
    sendResult s { exSend with destination := exThere6, checksum := false } =
      .error .checksumRequired := by
  simp [sendResult, bound, exThere6, Address.isV4]

/-- RFC 768 Fields: "the minimum value of the length is eight". -/
example : validate false (exArrival exHere exThere [0x04, 0xD2, 0x00, 0x35, 0x00, 0x07, 0, 0]) =
    .error .badLength := by rfl

/-- RFC 1122 4.1.3.6: a broadcast or multicast source is discarded. -/
example : validate false (exArrival (.v4 [255, 255, 255, 255] rfl) exThere
    (datagramFor exSend exHere)) = .error .invalidSource := by rfl

example : validate false (exArrival (.v4 [224, 0, 0, 1] rfl) exThere
    (datagramFor exSend exHere)) = .error .invalidSource := by rfl

/-- RFC 1122 3.2.2: no Port Unreachable for a datagram to a multicast group
(`no_unreachable_for_group`). -/
example : broadcastOrMulticast (exArrival exHere (.v4 [224, 0, 0, 1] rfl) []) = true := by
  decide

/-- An ICMP error about the example datagram, as IP passes it up. -/
private def exIcmp (sender : Address) (type : Octet) : IcmpError :=
  { sender, destination := exHere, options := [], type, code := 0, rest := [0, 0, 0, 0],
    rest_four := rfl,
    originalHeader := [], localAddress := exHere, remote := exThere,
    quoted := datagramFor exSend exHere }

/-- RFC 6633 5: an ICMPv4 Source Quench (type 4) is discarded. ICMPv6 type 4
is Parameter Problem (RFC 4443 3.4) and Destination Unreachable is type 3
(RFC 792); neither is Source Quench. -/
example : sourceQuench (exIcmp exThere 4) = true := by decide
example : sourceQuench (exIcmp exThere6 4) = false := by decide
example : sourceQuench (exIcmp exThere 3) = false := by decide

/-- RFC 1122 4.1.3.3: with the binding's whole receive buffer taken by an
unread datagram, a Port Unreachable about the example datagram is still
queued behind it. -/
example (ip : IpServices) (r : Received) (fills : r.payload.length + 8 = 16) :
    let k : Binding := ⟨none, 1234⟩
    let s : State :=
      { initial [exHere] ip 16 1 ⟨⟨49152, by decide⟩, ⟨65535, by decide⟩, by decide, by decide⟩
          true false with
        bound := [k], inbox := fun x => if x = k then [.datagram r] else [] }
    used s k = s.receiveBuffer ∧
    receiveIcmp s (exIcmp exThere 3) = enqueue s k (.icmpError
      { error := exIcmp exThere 3, localPort := 1234, remotePort := 53 }) := by
  intro k s
  refine ⟨by simp [s, used, fills, initial], ?_⟩
  have found : lookup s exHere (word 0x04 0xD2) = some k := by
    simp [s, lookup, k, word_val]
  exact icmp_passed_up s (exIcmp exThere 3) 0x04 0xD2 0x00 0x35 _ k (by decide) rfl found

/-! ## Interface

The engine as its Rust API presents it (`engines/udp/src/lib.rs`): the
settings (`Config`), the facts it reads from IP (`IpBelow`), the inputs it
consumes (`IpInput` from IP, `Command` from applications) and the outputs it
produces (`IpOutput` to IP, a `Delivery` per binding, an `Answer` to the
commanding application). It takes one `Action` at a time and shows one
`Observation`. `Obligations`, last in this file, lists what an implementation
must prove. These definitions combine the rules above and add no requirement.

On the wire, the engine's outputs are the protocol spec's (`Udp`): the
spec-only file `ProtoBridge.lean` proves that every datagram the engine
queues for an application is a `Udp.Receive` acceptance with the meaning
delivered (`UdpBridge.accepts_allowed`), and that every datagram it hands IP
is a `Udp.Encodes` encoding (`UdpBridge.send_encodes`). -/

/-- The engine's settings: the choices the RFCs leave open ("Choices the RFCs
leave open, stated as choices"). The Rust `Config` has the same fields, with
the ephemeral range as two ports; its binding table size `N` is
`socketCapacity`. -/
structure Config where
  receiveBuffer : Nat
  reportCapacity : Nat
  ephemeralPorts : PortRange
  reportUnreachable : Bool
  requireChecksum : Bool
  socketCapacity : Nat := 65535

/-- Settings the spec admits: room for at least one unread report per
binding, so the engine can take an ICMP error from IP (RFC 1122 4.1.3.3,
`ipRoom`, `icmp_passed_up`). The ephemeral range's bounds are in
`PortRange`. -/
def Config.Valid (c : Config) : Prop := 0 < c.reportCapacity

/-- The state an engine with settings `c` starts in, on a host with unicast
addresses `addresses` and IP's calls `ip`. -/
def Config.start (c : Config) (addresses : List Address) (ip : IpServices) : State :=
  initial addresses ip c.receiveBuffer c.reportCapacity c.ephemeralPorts c.reportUnreachable
    c.requireChecksum c.socketCapacity

/-- What the engine assumes of IP's fixed facts ("What the IP layer
supplies"): the host's addresses are unicast (RFC 1122 3.2.1.3), and
GET_SRCADDR answers one of them, of the remote's family (`SourceSound`). The
Rust `Ip` trait gives these as `is_local` and `source`. -/
structure IpBelow (addresses : List Address) (ip : IpServices) : Prop where
  unicast : ∀ a ∈ addresses, groupDestination a = false
  sourceSound : SourceSound ip addresses

/-- What IP hands up with a datagram.
* RFC 1122 4.1.3.6: "A UDP datagram received with an invalid IP source
  address (e.g., a broadcast or multicast address) must be discarded by UDP
  or by the IP layer (see Section 3.2.1.3)". `invalid` is IP's
  classification of the sources UDP cannot recognize from the address alone:
  a directed broadcast (RFC 1122 3.2.1.3 (d), (e), (f), which need the
  address masks) and a loopback address from outside the host ((g), which
  needs the interface). IP has discarded those (3.2.1.3: "A host MUST
  silently discard an incoming datagram containing an IP source address that
  is invalid by the rules of this section. This validation could be done in
  either the IP layer or by each protocol in the transport layer"), so no
  datagram it hands up has one.
* RFC 1122 3.2.1.3: for an IPv4 broadcast or multicast destination, the
  specific destination is one of the host's IPv4 addresses (an address of
  the interface it came in on); for any other destination it is the header
  destination. IPv6 keeps the received destination (RFC 8200 8.1). -/
def FromIp (addresses : List Address) (invalid : Address → Bool) (p : Datagram) : Prop :=
  invalid p.source = false ∧
  if p.destination.isV4 && (groupDestination p.destination || p.directedBroadcast) then
    p.specificDestination ∈ addresses ∧ p.specificDestination.isV4 = true
  else p.specificDestination = p.destination

/-- RFC 1122 4.1.3.6: no datagram from an invalid source is accepted,
whichever layer recognizes the source as invalid: UDP from the address alone
(`invalidSource`), or IP (`invalid`, by `FromIp`). -/
theorem delivered_source_valid (addresses : List Address) (invalid : Address → Bool)
    (r : Bool) (p : Datagram) (h : Header) (handed : FromIp addresses invalid p)
    (ok : validate r p = .ok h) : invalidSource p.source = false ∧ invalid p.source = false := by
  refine ⟨?_, handed.1⟩
  cases bad : invalidSource p.source
  · rfl
  · exact absurd ok (invalid_source_never_accepted r p h bad)

/-- What IP hands up with an ICMP error (RFC 1122 3.4 RECV_ICMP, 4.1.3.3): it
is about a datagram this host sent, so the original source is one of the
host's addresses, of the original destination's family. -/
def IcmpFromIp (addresses : List Address) (e : IcmpError) : Prop :=
  e.localAddress ∈ addresses ∧ sameFamily e.localAddress e.remote = true

/-- What IP hands up, for each kind of input. -/
def IpInput.FromIp (addresses : List Address) (invalid : Address → Bool) : IpInput → Prop
  | .datagram p => UdpSpec.FromIp addresses invalid p
  | .icmp e => IcmpFromIp addresses e

/-- Guaranteed above, for datagrams: `r` is the meaning of datagram `p`,
which passed validation under the receive setting (RFC 768 User Interface,
RFC 1122 4.1.3.2, 4.1.3.5). -/
def Accepts (requireChecksum : Bool) (p : Datagram) (r : Received) : Prop :=
  ∃ h, validate requireChecksum p = .ok h ∧ r = received p h

/-- A datagram from IP adds at most one delivery: the meaning of the datagram,
at the binding `lookup` names for its specific destination and Destination
Port, behind the binding's earlier deliveries. -/
theorem receive_queues (s : State) (p : Datagram) (b : Binding) :
    (receive s p).inbox b = s.inbox b ∨
      ∃ r, Accepts s.requireChecksum p r ∧
        lookup s p.specificDestination r.destinationPort = some b ∧
        (receive s p).inbox b = s.inbox b ++ [.datagram r] := by
  unfold receive
  split
  · exact Or.inl rfl
  · rename_i h hv
    dsimp only
    split
    · rename_i k hk
      split
      · exact Or.inl rfl
      · by_cases hb : b = k
        · subst hb
          exact Or.inr ⟨_, ⟨h, hv, rfl⟩, hk, by simp [release, enqueue]⟩
        · exact Or.inl (by simp [release, enqueue, hb])
    · refine Or.inl ?_
      unfold unreachable
      split <;> rfl

/-- An ICMP error from IP adds at most one delivery: the error, whole, as a
report at the binding `lookup` names for its original source address and
port, and never for a Source Quench (RFC 1122 4.1.3.3, RFC 6633 5). -/
theorem receiveIcmp_queues (s : State) (e : IcmpError) (b : Binding) :
    (receiveIcmp s e).inbox b = s.inbox b ∨
      ∃ report : IcmpReport, report.error = e ∧ sourceQuench e = false ∧
        lookup s e.localAddress report.localPort = some b ∧
        (receiveIcmp s e).inbox b = s.inbox b ++ [.icmpError report] := by
  unfold receiveIcmp
  split
  · exact Or.inl rfl
  · rename_i hq
    split
    · rename_i o1 o2 o3 o4 _ _
      dsimp only
      split
      · rename_i k hk
        by_cases hb : b = k
        · subst hb
          exact Or.inr ⟨{ error := e, localPort := word o1 o2, remotePort := word o3 o4 }, rfl,
            by simpa using hq, hk,
            by simp [enqueue]⟩
        · exact Or.inl (by simp [enqueue, hb])
      · exact Or.inl rfl
    · exact Or.inl rfl

/-- A send that is allowed puts exactly its datagram up for IP: the
`outgoing` of the send from the source `sendResult` chose. -/
theorem send_queues (s : State) (c : Send) (o : Outgoing)
    (h : (send s c (sendResult s c)).pending = some (.send o)) :
    ∃ a, sendResult s c = .ok a ∧ o = outgoing c a := by
  unfold send at h
  split at h
  · rename_i a ha
    cases h
    exact ⟨a, ha, rfl⟩
  · cases h

/-- Every bind command has an answer `BindResult` allows. -/
theorem bindResult_exists (s : State) (address : Option Address) (port : Word) :
    ∃ r, BindResult s address port r := by
  unfold BindResult
  split
  · exact ⟨_, rfl⟩
  · split
    · exact ⟨_, rfl⟩
    · by_cases h : ∃ p, ephemeral s.ephemeralPorts p ∧ conflicts s ⟨address, p⟩ = false
      · obtain ⟨p, hp, hc⟩ := h
        exact ⟨_, Or.inl ⟨p, hp, hc, rfl⟩⟩
      · refine ⟨.error .noEphemeral, Or.inr ⟨fun p hp => ?_, rfl⟩⟩
        cases hc : conflicts s ⟨address, p⟩
        · exact absurd ⟨p, hp, hc⟩ h
        · rfl

/-- Every action can be taken in every state. -/
theorem transition_total (s : State) (a : Action) : ∃ o s', Transition s a o s' := by
  cases a with
  | ipStep i =>
    cases i with
    | none => exact ⟨_, _, .ipEmpty s⟩
    | some i =>
      cases hr : ipRoom s with
      | false => exact ⟨_, _, .ipFull s i hr⟩
      | true => exact ⟨_, _, .ipInput s i hr⟩
  | userStep c =>
    cases c with
    | none => exact ⟨_, _, .userEmpty s⟩
    | some c =>
      cases hr : userRoom s with
      | false => exact ⟨_, _, .userFull s c hr⟩
      | true =>
        cases c with
        | bind address port =>
          obtain ⟨r, hb⟩ := bindResult_exists s address port
          exact ⟨_, _, .userBind s address port r hr hb⟩
        | unbind b => exact ⟨_, _, .userUnbind s b hr⟩
        | send c => exact ⟨_, _, .userSend s c _ hr rfl⟩
        | sourceAddress remote tos => exact ⟨_, _, .userSource s remote tos hr⟩
        | maxSizes l remote tos => exact ⟨_, _, .userMaxSizes s l remote tos hr⟩
        | advise a => exact ⟨_, _, .userAdvise s a hr⟩
  | drainUser b => exact ⟨_, _, .drainUser s b⟩
  | drainAnswer => exact ⟨_, _, .drainAnswer s⟩
  | drainIp => exact ⟨_, _, .drainIp s⟩
  | setHost v => exact ⟨_, _, .setHost s v⟩

/-- The largest octet string IP hands up or takes, and the largest size IP
answers: the IPv4 Total Length, the IPv6 Payload Length and the UDP Length
are 16-bit fields (RFC 791 3.1, RFC 8200 3, RFC 768 Fields; jumbograms are
left out). -/
def ipOctets : Nat := 65535

/-- Every size GET_MAXSIZES answers is at most `limit`. -/
def IpServices.Within (ip : IpServices) (limit : Nat) : Prop :=
  ∀ l r t, (ip.maxSizes l r t).1 ≤ limit ∧ (ip.maxSizes l r t).2 ≤ limit

/-- Every octet string the action's input carries is at most `limit` octets
long, and every size a new host view's IP services answer is at most
`limit`. -/
def Action.Carries (limit : Nat) : Action → Prop
  | .ipStep (some (.datagram p)) => p.bytes.length ≤ limit ∧ p.options.length ≤ limit
  | .ipStep (some (.icmp e)) =>
      e.options.length ≤ limit ∧ e.originalHeader.length ≤ limit ∧ e.quoted.length ≤ limit
  | .userStep (some (.send c)) => c.payload.length ≤ limit ∧ c.options.length ≤ limit
  | .setHost v => v.services.Within limit
  | _ => True

/-- An implementation as the Rust API presents it.
* `start`: `Udp::new`, on a host with these addresses and IP calls; `none`
  when it refuses the settings.
* `step`: one action and the observation it shows. `ipStep` and `userStep`
  are the two `SM::step`s (on an IP input, a command), `drainUser` is `read`,
  `drainAnswer` and `drainIp` are the two `Source::next`s (answers, IP output),
  `setHost` is `set_ip`.
* `view`: the state this spec describes.
* `admits`: the settings the implementation's storage holds (the Rust engine:
  `receive_buffer / 8 + report_capacity ≤ M`).
* `hosts`: the IP services whose sizes the implementation's integers hold.
* `takes`: the actions whose octet strings the implementation's buffers
  hold. An implementation on a machine holds octet strings and sizes only up
  to its word size, so it is asked about these; `Obligations.hostsIp` and
  `Obligations.takesIp` keep both from leaving out anything IP can carry. -/
structure Engine (σ : Type) where
  start : Config → List Address → IpServices → Option σ
  step : σ → Action → Observation × σ
  view : σ → State
  admits : Config → Prop
  hosts : IpServices → Prop
  takes : Action → Prop

/-- The implementation states reachable from a start by actions it takes. -/
inductive Engine.Reachable {σ : Type} (e : Engine σ) : σ → Prop where
  | start {c : Config} {addresses : List Address} {ip : IpServices} {st : σ} :
      e.start c addresses ip = some st → e.Reachable st
  | step {st : σ} (a : Action) : e.takes a → e.Reachable st → e.Reachable (e.step st a).2

/-- Run actions in order: what each showed, and the state at the end. -/
def Engine.run {σ : Type} (e : Engine σ) : σ → List Action → List Observation × σ
  | st, [] => ([], st)
  | st, a :: «as» => ((e.step st a).1 :: (e.run (e.step st a).2 «as»).1,
      (e.run (e.step st a).2 «as»).2)

/-- What an implementation of the UDP engine must prove. The spec side owns
this structure; provers do not edit it.
* `startValid`, `startSome`: it starts exactly on the settings the spec admits
  that its storage holds, on the hosts whose sizes it holds.
* `admitsSome`, `admitsSmaller`: its storage holds some valid settings, and
  every valid setting with the same table size and no larger budgets.
* `hostsIp`, `takesIp`: it holds every host whose sizes are within
  `ipOctets`, and takes every action whose octet strings are: everything IP
  can hand up, and every send IP could carry.
* `start`: it starts in `Config.start`.
* `refines`: from every reachable state, each step it takes is a spec
  `Transition`, showing the observation the spec shows. With
  `transition_total` the spec never blocks an action; `BindResult` is the
  only choice. -/
structure Obligations {σ : Type} (impl : Engine σ) : Prop where
  startValid : ∀ c addresses ip st, impl.start c addresses ip = some st →
    c.Valid ∧ impl.admits c ∧ impl.hosts ip
  startSome : ∀ c addresses ip, c.Valid → impl.admits c → impl.hosts ip →
    (impl.start c addresses ip).isSome = true
  admitsSome : ∃ c, c.Valid ∧ impl.admits c
  admitsSmaller : ∀ c c', impl.admits c' → c.Valid → c.socketCapacity = c'.socketCapacity →
    c.receiveBuffer ≤ c'.receiveBuffer → c.reportCapacity ≤ c'.reportCapacity → impl.admits c
  hostsIp : ∀ ip, ip.Within ipOctets → impl.hosts ip
  takesIp : ∀ a, a.Carries ipOctets → impl.takes a
  start : ∀ c addresses ip st, impl.start c addresses ip = some st →
    impl.view st = c.start addresses ip
  refines : ∀ st a, impl.Reachable st → impl.takes a →
    Transition (impl.view st) a (impl.step st a).1 (impl.view (impl.step st a).2)

/-- From a reachable state, every list of actions the implementation takes
is a spec `Run`, showing what the implementation showed. -/
theorem Obligations.run_refines {σ : Type} {impl : Engine σ} (h : Obligations impl) :
    ∀ («as» : List Action) (st : σ), impl.Reachable st → (∀ a ∈ «as», impl.takes a) →
      Run (impl.view st) «as» (impl.run st «as»).1 (impl.view (impl.run st «as»).2)
  | [], _, _, _ => .nil _
  | a :: «as», st, hr, taken =>
    .cons (h.refines st a hr (taken a (List.mem_cons_self ..)))
      (h.run_refines «as» _ (.step a (taken a (List.mem_cons_self ..)) hr)
        (fun x hx => taken x (List.mem_cons_of_mem _ hx)))

/-- From a start, every list of actions the implementation takes is a spec
`Run` from `Config.start`. -/
theorem Obligations.start_run {σ : Type} {impl : Engine σ} (h : Obligations impl) {c : Config}
    {addresses : List Address} {ip : IpServices} {st : σ} (hs : impl.start c addresses ip = some st)
    («as» : List Action) (taken : ∀ a ∈ «as», impl.takes a) :
    Run (c.start addresses ip) «as» (impl.run st «as»).1 (impl.view (impl.run st «as»).2) := by
  rw [← h.start c addresses ip st hs]
  exact h.run_refines «as» st (.start hs) taken

/-- The obligations can be met together: an engine that runs the spec itself,
taking any allowed transition, meets them. -/
theorem obligations_satisfiable : ∃ impl : Engine State, Obligations impl := by
  classical
  refine ⟨{ start := fun c addresses ip => if c.Valid then some (c.start addresses ip) else none
            step := fun s a => (Classical.choose (transition_total s a),
              Classical.choose (Classical.choose_spec (transition_total s a)))
            view := id
            admits := fun _ => True
            hosts := fun _ => True
            takes := fun _ => True },
    ?_, ?_, ?_, fun _ _ _ _ _ _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial, ?_, ?_⟩
  · intro c addresses ip st h
    dsimp only at h
    split at h
    · rename_i hv; exact ⟨hv, trivial, trivial⟩
    · cases h
  · intro c addresses ip hv _ _
    simp [hv]
  · exact ⟨Config.mk 0 1 (PortRange.mk 49152 65535 (by decide) (by decide)) false false 65535,
      Nat.one_pos, trivial⟩
  · intro c addresses ip st h
    dsimp only at h
    split at h
    · cases h; rfl
    · cases h
  · intro st a _ _
    exact Classical.choose_spec (Classical.choose_spec (transition_total st a))

/-- The interface's IP facts on the example: a unicast datagram names its
header destination, and a datagram to group 224.0.0.1 names the receiving
host's own address. -/
example : FromIp [exThere] (fun _ => false) (exArrival exHere exThere []) := by
  unfold FromIp; decide

example : FromIp [exThere] (fun _ => false)
    { exArrival exHere (.v4 [224, 0, 0, 1] rfl) [] with specificDestination := exThere } := by
  unfold FromIp; decide

example : ¬ FromIp [exThere] (fun _ => false) (exArrival exHere (.v4 [224, 0, 0, 1] rfl) []) := by
  unfold FromIp; decide

/-- A datagram from a source IP finds invalid is not one IP hands up
(RFC 1122 4.1.3.6). -/
example : ¬ FromIp [exThere] (fun a => decide (a = exHere)) (exArrival exHere exThere []) := by
  unfold FromIp; decide

end UdpSpec
