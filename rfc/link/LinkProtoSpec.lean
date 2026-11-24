import LinkWireSpec

/-!
# Link layer: Neighbor Discovery in its IPv6 packet and Ethernet frame

The rules that bind an ND message to the IPv6 packet and the Ethernet frame
around it, and the sender's SHOULDs on which options and flags a message
carries. `LinkWireSpec` states each format alone: the Ethernet frame, the
ARP packet, and the ND message with its options, given the IPv6 fields
(`IpFields`) as input. The rules here compose them:

* the IPv6 packet carrying an ND message, with its extension chain, final
  destination and security processing (`Ipv6Layer`, `ExtensionChain`,
  `Ipv6PacketMatches`; RFC 8200 sections 3, 4, 8.1; RFC 6980 section 5;
  RFC 4861 section 11.2);
* that packet in an Ethernet frame (`EthFrameOk`, `Ipv6Encodes`; RFC 2464
  sections 2, 3 and 7);
* the whole send and receive (`EncodesInEthernet`, `ReceivesInEthernet`), and
  the Redirect quote under ESP (`SameEncapsulation`, `SameEnvelope`,
  `ProtectedRedirectMaximal`; RFC 4861 sections 4.6.3, 8.2);
* the sender's choices RFC 4861 recommends (`Recommended`; sections 4.1 to
  4.5, 7.2.4).

No codec decides these: the link codec takes the IPv6 fields, options and
frame request it is given. The link layer builds them (`layers/link`, its
top theorem `link_meets_rfc`).
-/

namespace Link
namespace Nd

/-! ### IPv6 byte composition

| Standard section | Obligation | Definition |
| --- | --- | --- |
| RFC 8200 section 3 | Actual version, length, source, destination, hop limit | `Ipv6PacketMatches` |
| RFC 8200 sections 4, 4.1 | Chained Next Header; any order and repetition; Hop-by-Hop first | `ExtensionChain` |
| RFC 8200 sections 4.3, 4.4, 4.6 | Actual extension lengths, no truncation | `ExtensionChain` |
| RFC 8200 section 8.1 | Final routing destination and upper-layer checksum length | `Ipv6PacketMatches`, `pseudoHeader` |
| RFC 6980 section 5 | No Fragment header, including atomic fragments | `ExtensionChain`, `ReceivesInEthernet` |
| RFC 4861 section 11.2 | Authenticate AH/ESP; failed authentication is silent discard | `Ipv6Layer`, `ExtensionChain`, `ReceivesInEthernet` |
| RFC 4861 sections 4.5, 4.6.3, 9 | Count every extension and security octet for MTU and Redirect | `IpFields.packetSize`, `Encodes` |

This is the binding between layers, not a second specification of IPv6
option actions or routing algorithms. The IP spec supplies those rules.
RFC 8200 section 4.4 deliberately leaves recognized Routing Type formats
to their own specifications; RFC 4861 sections 3.3 and 11.2 likewise leave
cryptographic mechanisms to their security protocols.
-/

/-- Operations of the actual IPv6 routing and IPsec providers. These are
fixed dependencies of the interface, never existential encoder choices.
`routingFinal` decodes the final destination of a supported active Routing
header from its concrete octets (RFC 8200 sections 4.4 and 8.1).
`openSecurity` takes the complete IPv6 packet, protocol 50 or 51 and the
actual protected suffix; it returns its authenticated Next Header and
plaintext suffix, or none on any authentication/format failure. It includes
ESP padding/trailer validation and removal (RFC 4303 sections 2 and 3.4),
or AH integrity verification and header removal (RFC 4302 section 3.4).
The complete packet is supplied because AH authenticates IPv6 fields too.
The default has no configured routing types or security associations. -/
structure Ipv6Layer where
  routingFinal : Bytes → Option Ip6 := fun _ => none
  openSecurity : Bytes → Nat → Bytes → Option (Nat × Bytes) := fun _ _ _ => none

/-- Byte binding for an arbitrary finite extension chain ending in this
ICMPv6 message. `headers` retains the exact extension octets, including
headers recovered inside ESP; `extra` counts ESP wire expansion. The route
result is the last active Routing header's final destination. On reception
the IPv6 destination is already the final destination (RFC 8200 8.1).

No constructor skips an unknown Next Header, No Next Header, or a Fragment
header. In particular an atomic Fragment header cannot reach ND (RFC 6980
5). AH and ESP cannot bypass authentication, even when repeated or nested.
The IP layer must additionally apply its option actions and routing rules
before delivering the result; this relation binds serialization and the
checksum context, not those type-specific computations. -/
inductive ExtensionChain (layer : Ipv6Layer) (packet icmp : Bytes) (sending : Bool) :
    Bool → Nat → Bytes → Bytes → Nat → Option Ip6 → Prop where
  | upper (first : Bool) : ExtensionChain layer packet icmp sending first 58 icmp [] 0 none
  | options (first : Bool) (kind : Nat) (h rest headers : Bytes) (extra : Nat)
      (route : Option Ip6)
      (kindOk : kind = 0 ∨ kind = 60)
      (hopFirst : kind = 0 → first = true)
      (size : h.length = 8 * (byteAt h 1 + 1))
      (tail : ExtensionChain layer packet icmp sending false (byteAt h 0)
        rest headers extra route) :
      ExtensionChain layer packet icmp sending first kind (h ++ rest) (h ++ headers) extra route
-- RFC 8200 section 4.4, verbatim:
--
--       Segments Left       8-bit unsigned integer.  Number of route
--                           segments remaining, i.e., number of explicitly
--                           listed intermediate nodes still to be visited
--                           before reaching the final destination.
--
  | routing (first : Bool) (h rest headers : Bytes) (extra : Nat)
      (route here : Option Ip6)
      (size : h.length = 8 * (byteAt h 1 + 1))
      (rcvZero : sending = false → byteAt h 3 = 0)
      (destination : if byteAt h 3 = 0 then here = none
        else byteAt h 2 ≠ 0 ∧
          ∃ final, layer.routingFinal h = some final ∧ here = some final)
      (tail : ExtensionChain layer packet icmp sending false (byteAt h 0)
        rest headers extra route) :
      ExtensionChain layer packet icmp sending first 43 (h ++ rest) (h ++ headers)
        extra (route.or here)
  | authentication (first : Bool) (h rest headers : Bytes) (extra : Nat)
      (route : Option Ip6)
      (size : h.length = 4 * (byteAt h 1 + 2))
      (minimum : h.length ≥ 12)
      (alignment : h.length % 8 = 0)
      (reserved : sending = true → be16At h 2 = 0)
      (authenticated : layer.openSecurity packet 51 (h ++ rest) = some (byteAt h 0, rest))
      (tail : ExtensionChain layer packet icmp sending false (byteAt h 0)
        rest headers extra route) :
      ExtensionChain layer packet icmp sending first 51 (h ++ rest) (h ++ headers) extra route
  | esp (first : Bool) (wire plain headers : Bytes) (next extra : Nat)
      (route : Option Ip6)
      (authenticated : layer.openSecurity packet 50 wire = some (next, plain))
      (nextByte : next < 256)
      (size : wire.length ≥ plain.length + 10)
      (tail : ExtensionChain layer packet icmp sending false next plain headers extra route) :
      ExtensionChain layer packet icmp sending first 50 wire headers
        (extra + (wire.length - plain.length)) route

/-- Exact IPv6 packet binding (RFC 8200 sections 3, 4 and 8.1). No bytes
are omitted or appended; the Payload Length counts the complete on-wire
chain, while ICMPv6's pseudo-header counts only `icmp`. Routing metadata
must equal the destination derived from the actual chain on send, and the
actual IPv6 destination at the recipient. Ethernet pad is outside `packet`.
`sending` also selects sender-only reserved-field rules. -/
def Ipv6PacketMatches (layer : Ipv6Layer) (sending : Bool)
    (ip : IpFields) (icmp packet : Bytes) : Prop :=
  ∃ h payload route, packet = h ++ payload ∧ h.length = 40
    ∧ byteAt h 0 / 16 = 6 ∧ be16At h 4 = payload.length
    ∧ byteAt h 7 = ip.hopLimit ∧ ip6At h 8 = ip.src ∧ ip6At h 24 = ip.dst
    ∧ ExtensionChain layer packet icmp sending true (byteAt h 6) payload
        ip.extensionHeaders ip.securityOverhead route
    ∧ payload.length = ip.extensionHeaders.length + ip.securityOverhead + icmp.length
    ∧ ip.checksumDestination = (if sending then route else none)

/-- Extension and security accounting is forced by the chain, rather than
an independent MTU assertion (RFC 8200 sections 3 and 8.1). -/
theorem ExtensionChain.length_eq (h : ExtensionChain layer packet icmp sending
    first next wire headers extra route) :
    wire.length = headers.length + extra + icmp.length := by
  induction h <;> simp_all [List.length_append] <;> omega

/-- RFC 6980 section 5 forbids even an atomic Fragment header. -/
theorem ExtensionChain.no_fragment :
    ¬ ExtensionChain layer packet icmp sending first 44 wire headers extra route := by
  intro h
  cases h; simp_all

/-- RFC 8200 section 4.7: No Next Header cannot carry ND. -/
example : ¬ ExtensionChain layer packet icmp sending first 59 wire headers extra route := by
  intro h
  cases h; simp_all

/-- RFC 8200 section 4.1: Hop-by-Hop cannot appear later in the chain. -/
example : ¬ ExtensionChain layer packet icmp sending false 0 wire headers extra route := by
  intro h
  cases h; simp_all

/-- RFC 4861 section 11.2: failed AH authentication cannot deliver ND. -/
example (failed : layer.openSecurity packet 51 wire = none) :
    ¬ ExtensionChain layer packet icmp sending first 51 wire headers extra route := by
  intro h
  cases h <;> simp_all

/-- RFC 4861 section 11.2: failed ESP authentication cannot deliver ND. -/
example (failed : layer.openSecurity packet 50 wire = none) :
    ¬ ExtensionChain layer packet icmp sending first 50 wire headers extra route := by
  intro h
  cases h <;> simp_all

/-- RFC 8200 section 4.1 permits repeated Destination Options headers. -/
example (layer : Ipv6Layer) (packet icmp : Bytes) (sending : Bool) :
    ExtensionChain layer packet icmp sending true 0
      ([60, 0, 0, 0, 0, 0, 0, 0] ++ [60, 0, 0, 0, 0, 0, 0, 0] ++
        [58, 0, 0, 0, 0, 0, 0, 0] ++ icmp)
      ([60, 0, 0, 0, 0, 0, 0, 0] ++ [60, 0, 0, 0, 0, 0, 0, 0] ++
        [58, 0, 0, 0, 0, 0, 0, 0]) 0 none := by
  have last := @ExtensionChain.options layer packet icmp sending false 60
    [58, 0, 0, 0, 0, 0, 0, 0] icmp [] 0 none (Or.inr rfl) (by decide) (by decide)
    (ExtensionChain.upper false)
  have middle := @ExtensionChain.options layer packet icmp sending false 60
    [60, 0, 0, 0, 0, 0, 0, 0] _ _ 0 none (Or.inr rfl) (by decide) (by decide) last
  simpa [List.append_assoc] using @ExtensionChain.options layer packet icmp sending true 0
    [60, 0, 0, 0, 0, 0, 0, 0] _ _ 0 none (Or.inl rfl) (by decide) (by decide) middle

/-- RFC 4861's SHOULDs on these fields, stated so that a stack can be held
to them separately. They are not part of `Encodes`. -/
def Recommended (cause : Cause) (anycastOrProxy : Bool) (body : Body)
    (opts : List RawOption) (ip : IpFields) : Prop :=
  let has (t : Nat) := hasOption opts t
  match body with
  -- SLLA SHOULD be included when the source is specified (4.1).
  | .rs => isUnspecified ip.src = false → has optSourceLinkAddr
  -- Prefix options SHOULD NOT advertise the link-local prefix (4.6.2).
  | .ra .. => ∀ o ∈ opts, NoLinkLocalPrefix o
  -- SLLA SHOULD be included in unicast solicitations (4.3).
  | .ns _ => isUnspecified ip.src = false → has optSourceLinkAddr
  | .na _ _ override _ =>
    match cause with
    | .answers _ _ =>
      -- "If the Target Address is either an anycast address or a unicast
      -- address for which the node is providing proxy service, or the
      -- Target Link-Layer Address option is not included, the Override
      -- flag SHOULD be set to zero. Otherwise, the Override flag SHOULD be
      -- set to one" (7.2.4).
      override = (!anycastOrProxy && has optTargetLinkAddr)
      -- TLLA: "When responding to a unicast Neighbor Solicitation this
      -- option SHOULD be included" (4.4); for a multicast solicitation it
      -- is a MUST, in `Encodes`. 7.2.4's "MAY be omitted" for unicast
      -- solicitations is the freedom a SHOULD leaves.
      ∧ has optTargetLinkAddr
    -- Unsolicited: 4.4 says O "SHOULD be set ... in unsolicited
    -- advertisements", but 7.2.6 says "The Override flag MAY be set to
    -- either zero or one", and 7.2.8 lets a proxy send them with O set to
    -- one. The sections conflict, so both values are allowed.
    | _ => override = true ∨ override = false
  -- TLLA SHOULD be included if known (4.5).
  | .redirect .. =>
    match cause with
    | .redirects _ _ (some _) => has optTargetLinkAddr
    | _ => True

/-- An IPv6 packet (ND included) is sent in a frame of type 0x86DD (RFC 2464
section 3); to a multicast destination, the frame goes to the mapped
address (section 7). -/
def EthFrameOk (dst : Ip6) (r : Eth.Request) : Prop :=
  (∃ d, r.body = .typed Eth.etherTypeIPv6 d)
  ∧ (isMulticast dst → r.dst = multicastMac dst)

/-- RFC 2464 sections 2, 3 and 7: an IPv6 packet to `dst` in an Ethernet
frame, on an interface whose link MTU is `linkMtu`. "The default MTU size
for IPv6 [IPV6] packets on an Ethernet is 1500 octets.  This size may be
reduced by a Router Advertisement [DISC] containing an MTU option which
specifies a smaller MTU, or by manual configuration of each node." (RFC
2464 section 2). The link MTU is therefore at most 1500, and no packet
longer than it is sent (RFC 8200 section 5). "The data field contains the
IPv6 header followed immediately by the payload, and possibly padding octets
to meet the minimum frame size" (RFC 2464 section 3). -/
def Ipv6Encodes (linkMtu : Nat) (dst : Ip6) (packet : Bytes) (r : Eth.Request)
    (wire : Bytes) : Prop :=
  linkMtu ≤ maxEthernetMtu ∧ packet.length ≤ linkMtu
  ∧ r.body = .typed Eth.etherTypeIPv6 packet ∧ EthFrameOk dst r ∧ Eth.Encodes r wire

/-- Two payloads use the same encapsulation choices while carrying different
ICMP bytes. Ordinary extension bytes stay fixed. AH retains its fixed
fields and header size but regenerates its integrity data. ESP retains
SPI and sequence number but regenerates encryption, padding and integrity
data through the actual security provider. This is a counterfactual size
comparison for one send event, not a second transmission of its sequence
number (RFC 4302 section 2; RFC 4303 section 2). -/
inductive SameEncapsulation (layer : Ipv6Layer) (packet candidate : Bytes) :
    Nat → Bytes → Bytes → Prop where
  | upper (a b : Bytes) : SameEncapsulation layer packet candidate 58 a b
  | extension (kind : Nat) (h a b : Bytes)
      (kindOk : kind = 0 ∨ kind = 43 ∨ kind = 60)
      (size : h.length = 8 * (byteAt h 1 + 1))
      (tail : SameEncapsulation layer packet candidate (byteAt h 0) a b) :
      SameEncapsulation layer packet candidate kind (h ++ a) (h ++ b)
  | authentication (h h' a b : Bytes)
      (fixed : h.take 12 = h'.take 12) (size : h.length = h'.length)
      (headerSize : h.length = 4 * (byteAt h 1 + 2))
      (minimum : h.length ≥ 12)
      (tail : SameEncapsulation layer packet candidate (byteAt h 0) a b) :
      SameEncapsulation layer packet candidate 51 (h ++ a) (h' ++ b)
  | esp (a b plain plain' : Bytes) (next : Nat)
      (fixed : a.take 8 = b.take 8)
      (opened : layer.openSecurity packet 50 a = some (next, plain))
      (opened' : layer.openSecurity candidate 50 b = some (next, plain'))
      (tail : SameEncapsulation layer packet candidate next plain plain') :
      SameEncapsulation layer packet candidate 50 a b

/-- The IPv6 base header stays fixed except for its Payload Length when
growing the quoted packet (RFC 8200 section 3). -/
def SameEnvelope (layer : Ipv6Layer) (packet candidate : Bytes) : Prop :=
  ∃ h h' a b, h.length = 40 ∧ h'.length = 40
    ∧ packet = h ++ a ∧ candidate = h' ++ b
    ∧ h.take 4 = h'.take 4 ∧ h.drop 6 = h'.drop 6
    ∧ SameEncapsulation layer packet candidate (byteAt h 6) a b

/-- RFC 4861 sections 4.6.3 and 8.2 require as much of the forwarded packet
as fits within 1280 octets. With ESP the padding can shrink or grow when
the quote grows, so adding a constant overhead to a candidate length is
incorrect. Each Redirected Header occurrence must be maximal among valid
re-encodings with the same other options and encapsulation choices.
`Encodes` bounds each candidate's actual packet size; `Ipv6PacketMatches`
binds that size to the actual authenticated wire representation. -/
def ProtectedRedirectMaximal (layer : Ipv6Layer) (s : Sender) (cause : Cause)
    (body : Body) (opts : List RawOption) (packet : Bytes) : Prop :=
  match body, cause with
  | .redirect .., .redirects trigger _ _ =>
    ∀ before o after, opts = before ++ o :: after → o.type = optRedirectedHeader →
      ∃ n, RedirectQuote o trigger n ∧
        ¬ ∃ o' ip' icmp' candidate n', n < n' ∧ RedirectQuote o' trigger n'
          ∧ o'.type = optRedirectedHeader
          ∧ Encodes s cause body (before ++ o' :: after) ip' icmp'
          ∧ Ipv6PacketMatches layer true ip' icmp' candidate
          ∧ SameEnvelope layer packet candidate
  | _, _ => True

/-- Closed Ethernet composition with any permitted IPv6 extension chain
(RFC 4861 sections 4 and 9; RFC 2464 sections 3 and 7; RFC 8200 sections
3, 4 and 8.1). The actual sender MAC, IPv6 fields, extension and security
octets, final destination and ICMP bytes are bound to the Ethernet payload.
Traffic Class and Flow Label remain the IPv6 layer's choices. -/
def EncodesInEthernet (s : Sender) (cause : Cause) (body : Body)
    (opts : List RawOption) (ip : IpFields) (icmp : Bytes)
    (r : Eth.Request) (wire : Bytes) (layer : Ipv6Layer := {}) : Prop :=
  Encodes s cause body opts ip icmp
  ∧ r.src = s.mac ∧ EthFrameOk ip.dst r ∧ Eth.Encodes r wire
  ∧ ∃ packet, r.body = .typed Eth.etherTypeIPv6 packet
      ∧ Ipv6PacketMatches layer true ip icmp packet
      ∧ (ip.securityOverhead = 0 ∨ ProtectedRedirectMaximal layer s cause body opts packet)

/-- Receive composition at the IPv6 delivery boundary. The IP layer first
applies its option actions and routing rules; `wire` is the actual Ethernet
frame and its payload length separates IPv6 from Ethernet padding (RFC
2464 section 3). Fragment headers, a broken chain, and failed AH/ESP
authentication have no `Ipv6PacketMatches` witness and are silently
discarded (RFC 6980 section 5; RFC 4861 section 11.2). Otherwise every ND
validation rule still applies to the exact recovered message. -/
def ReceivesInEthernet (rx : Receiver) (wire : Bytes) (out : Outcome)
    (layer : Ipv6Layer := {}) : Prop :=
  ∃ f data, Eth.Receives wire (.ok f) ∧ f.payload = .typed Eth.etherTypeIPv6 data
    ∧ let packet := data.take (40 + be16At data 4)
      let binding := fun ip icmp => Ipv6PacketMatches layer false ip icmp packet
      ((∃ ip icmp, binding ip icmp ∧ Receives rx ip icmp out)
        ∨ ((¬ ∃ ip icmp, binding ip icmp) ∧ out = .discard))

end Nd
end Link
