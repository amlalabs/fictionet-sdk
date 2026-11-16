import Std

/-!
DNS requirements for the Fictionet DNS engines, independently of an
implementation.

Two engines are specified.

* A stub resolver (RFC 1034 section 5.3.1). A caller asks for the
  records of one name, of type A, AAAA or PTR, from a list of recursive
  servers. A PTR lookup maps an address to a host name through the
  IN-ADDR.ARPA and IP6.ARPA domains (RFC 1035 section 3.5, RFC 3596
  section 2.5); `reverseName` builds the name. The resolver sends a
  standard query over UDP, moves through its servers and retransmits
  until the lookup's deadline, matches the reply, follows CNAME chains in
  the answer section and hands one terminal result to the caller.
* An application-driven authority. It receives standard queries over UDP
  on its own endpoint, shows each question to the application once, and
  sends the application's answer (addresses or PTR names, an alias with
  the records of its canonical name, no data, name error, refusal or
  server failure) as an authoritative reply.

The wire format is specified as a relation between octets and decoded
messages (`Decodes`). Decoding follows compression pointers (RFC 1035
section 4.1.4). Every message an engine sends is any octet string of at
most 512 octets that decodes to the required message: RFC 1035 section
4.1.4 leaves the use of compression to the sender. Every message an
engine reads must decode before any field of it is used.

Times are milliseconds on the engine's clock. A step at time `now` is
taken by the driver; the engine reports the next time it must be stepped
(`resolverWake`, `authorityWake`). The liveness lemmas at the end hold under
the assumption that the driver steps the engine at or after each reported
wake time. That assumption is about the clock and the driver, which the
environment supplies; it is not an assumption about the network.

Scope: RFC 1035 sections 2.3.2, 2.3.3, 2.3.4, 3.1, 3.2.1, 3.2.4, 3.3.12,
3.4.1, 3.5, 4.1 (all subsections), 4.2.1 and 7.3, and the server rotation
and timeout rules of section 7.2; RFC 1034 sections 3.1, 3.6.2, 3.7.1,
4.3.1, 4.3.2 step 3a and 5.3.1; RFC 2181 sections 4.1, 4.2, 5, 5.1, 5.2,
5.5, 8, 9, 10.1, 10.2 and 11; RFC 3596 sections 2.1, 2.2 and 2.5 for AAAA
records and IP6.ARPA; RFC 5452 section 9.1 for reply matching.

Left out, with the reason:
* Caching (RFC 1035 section 7.4, RFC 1034 section 5.3.3 step 1), with
  RFC 2181 section 5.4 (receiving RRsets into a cache) and 5.4.1 (ranking
  data for a cache). The stub keeps no data; its result carries the TTL
  the caller may cache for. The authority has no cache: its data is the
  application's answer.
* Record types other than A, AAAA, CNAME and PTR (RFC 1035 section 3.3:
  NS, MX, TXT, SOA, HINFO and the others; RFC 2181 section 10.3 on MX and
  NS). The stub serves a stock client's name-to-address and
  address-to-name calls, which ask only for A, AAAA and PTR; it ends any
  other type with `unsupported`. The authority answers a question of any
  other type with no data, a name error, a refusal or a server failure,
  as the application decides, and stock software handles each of those:
  a mail sender that finds no MX record uses the name's address records
  (RFC 5321 section 5.1, "the address is treated as if it was associated
  with an implicit MX RR"), and NS and SOA belong to zones, which are left
  out below. A question for another type is still answered, never
  dropped.
* Aliases of aliases on the authority side. The application answers an
  alias with one CNAME record and the addresses of its canonical name
  (RFC 1034 section 4.3.2 step 3a); it can always name the end of a chain
  directly, and RFC 1034 section 3.6.2 asks for canonical names in data.
* The full resolver algorithm: building SLIST from NS records, referrals
  and iteration (RFC 1034 section 5.3.3, RFC 1035 sections 7.1 and 7.2).
  A stub hands that work to a recursive server (RFC 1034 section 5.3.1);
  its server list is the caller's "set of default servers" (RFC 1035
  section 7.2). The stub does not follow a referral from a server that
  does not recurse: it may remove that server from its list and go on to
  the next one, as it may after a server error (RFC 1035 sections 7.2 and
  7.3; `ServerFault`). Response-time statistics per server (section 7.2)
  are the caller's: it chooses the timeouts in `ResolverConfig` and the
  order of the server list.
* TCP (RFC 1035 section 4.2.2). A truncated reply ends the lookup with
  `truncated`, which tells the caller to ask again over TCP (RFC 2181
  section 9); the TCP exchange is a separate engine.
* Zones, master files and zone transfer (RFC 1035 sections 5 and 4.2.2,
  RFC 1034 section 4.3.5), with zone cuts (RFC 2181 section 6) and SOA
  records (RFC 2181 section 7). The authority's data is the application's
  answer to each question; it has no zone, so it has no cut, no
  delegation and no SOA record to place or time.
* Inverse and status queries (RFC 1035 sections 6.4 and 4.1.1, OPCODE 1
  and 2). The authority replies Not Implemented to every OPCODE but 0.
* Recursion on the authority side. It never recurses and clears RA.
* Wildcards (RFC 1034 sections 4.3.2 and 4.3.3). The application decides
  each answer, so a name it answers for any label below a node is its
  choice, not a matching rule of the authority.
* Additional section processing (RFC 1034 section 4.3.2 step 6, RFC 2181
  section 10.3). Only A, AAAA, CNAME and PTR records are answered, and
  they cause none (RFC 1035 section 3.3.12: "PTR records cause no
  additional section processing").
* Checking that a PTR record's value is not an alias (RFC 2181 section
  10.2: "the value of a PTR record must not be an alias"). Whether a name
  is an alias is a fact about the world's data, which the application
  holds; the authority cannot see it and the stub does not look it up.
  The application must keep its PTR values canonical.
* EDNS (RFC 6891), DNSSEC (RFC 4033 to 4035, and RFC 2181 sections 5.3
  and 6.2, which cover the SIG, NXT and KEY records of RFC 2065) and
  negative-answer SOA records (RFC 2308). They are not part of RFC 1034,
  1035 or the rest of 2181. An OPT record in a query decodes as an
  ordinary additional record and is ignored, as a responder without EDNS
  does.
* RFC 2181 section 12 (Security Considerations) states no requirement:
  "This document does not consider security."
* Choosing IDs and ports (RFC 5452 sections 9.2 and 10). The caller
  supplies them in each lookup.
-/
namespace DnsSpec

/-! ## Octets and fixed-size fields -/

abbrev Bytes := List UInt8

/-- RFC 1035 section 2.3.2: fields are sent most significant octet first. -/
def u16At (m : Bytes) (pos : Nat) : Option Nat :=
  match m[pos]?, m[pos + 1]? with
  | some a, some b => some (a.toNat * 256 + b.toNat)
  | _, _ => none

/-- RFC 1035 section 2.3.2: a 32 bit field, most significant octet first. -/
def u32At (m : Bytes) (pos : Nat) : Option Nat :=
  match u16At m pos, u16At m (pos + 2) with
  | some a, some b => some (a * 65536 + b)
  | _, _ => none

/-- The octets `m[pos]` through `m[pos + len - 1]`. -/
def slice (m : Bytes) (pos len : Nat) : Bytes := (m.drop pos).take len

/-! ## Domain names -/

/-- RFC 1035 section 3.1: a label is a length octet and that many octets. -/
abbrev Label := Bytes

/-- RFC 1035 section 3.1: a name is a sequence of labels; the root label
(length zero) ends it and is not listed. `[]` is the root. -/
abbrev Name := List Label

/-- RFC 1035 section 3.1: the uncompressed length of a name on the wire,
counting every length octet and the terminating zero octet. -/
def Name.wireLength (n : Name) : Nat := (n.map fun l => l.length + 1).sum + 1

/-- RFC 2181 section 11: "The length of any one label is limited to
between 1 and 63 octets." Any octets may form a label. -/
def ValidLabel (l : Label) : Prop := 1 ≤ l.length ∧ l.length ≤ 63

/-- RFC 1035 section 2.3.4 and RFC 2181 section 11: "A full domain name
is limited to 255 octets (including the separators)." -/
def ValidName (n : Name) : Prop := (∀ l ∈ n, ValidLabel l) ∧ n.wireLength ≤ 255

/-- RFC 1034 section 3.1: comparisons assume ASCII; only A to Z fold. -/
def foldOctet (b : UInt8) : UInt8 :=
  if 65 ≤ b.toNat ∧ b.toNat ≤ 90 then b + 32 else b

/-- RFC 1035 section 2.3.3: "all comparisons between character strings
(e.g., labels, domain names, etc.) are done in a case-insensitive manner." -/
def sameName (a b : Name) : Bool :=
  a.map (·.map foldOctet) == b.map (·.map foldOctet)

/-- `NameAt m pos n next`: the octets of message `m` at `pos` spell the
name `n`, and `next` is the first position after the octets of the name
that sit at `pos` (after its zero octet or after its pointer).

RFC 1035 section 4.1.4: a name is labels ending in a zero octet, a pointer,
or labels ending in a pointer. A pointer is two octets whose first two bits
are ones; its other 14 bits are an offset from the start of the message to
"a prior occurance of the same name", so the offset is before the pointer.
A first octet whose top bits are 01 or 10 is reserved and spells no name.
A name with a pointer loop has no finite derivation and spells no name. -/
inductive NameAt (m : Bytes) : Nat → Name → Nat → Prop
  | root (pos : Nat) : m[pos]? = some 0 → NameAt m pos [] (pos + 1)
  | label (pos : Nat) (len : UInt8) (rest : Name) (next : Nat) :
      m[pos]? = some len → 1 ≤ len.toNat → len.toNat ≤ 63 →
      pos + 1 + len.toNat ≤ m.length →
      NameAt m (pos + 1 + len.toNat) rest next →
      NameAt m pos (slice m (pos + 1) len.toNat :: rest) next
  | pointer (pos : Nat) (hi lo : UInt8) (n : Name) (after : Nat) :
      m[pos]? = some hi → 192 ≤ hi.toNat → m[pos + 1]? = some lo →
      (hi.toNat - 192) * 256 + lo.toNat < pos →
      NameAt m ((hi.toNat - 192) * 256 + lo.toNat) n after →
      NameAt m pos n (pos + 2)

/-- RFC 1035 sections 2.3.4 and 4.1.4: a name read from a message must also
be valid once expanded. -/
def NameIn (m : Bytes) (pos : Nat) (n : Name) (next : Nat) : Prop :=
  NameAt m pos n next ∧ ValidName n

/-! ## Addresses, endpoints and datagrams -/

/-- RFC 1035 section 3.4.1 (A: a 32 bit Internet address) and RFC 3596
section 2.2 (AAAA: a 128 bit IPv6 address). -/
inductive Address where
  | v4 (octets : Bytes)
  | v6 (octets : Bytes)
  deriving DecidableEq, Repr

def Address.Valid : Address → Prop
  | .v4 o => o.length = 4
  | .v6 o => o.length = 16

/-- RFC 1035 section 3.2.2 (A = 1) and RFC 3596 section 2.1 (AAAA = 28). -/
def Address.rrType : Address → Nat
  | .v4 _ => 1
  | .v6 _ => 28

def Address.octets : Address → Bytes
  | .v4 o => o
  | .v6 o => o

/-- A label spelled by ASCII characters. -/
def asciiLabel (s : String) : Label := s.toList.map fun c => UInt8.ofNat c.toNat

/-- RFC 1035 section 3.5: an octet as "a character string for a decimal
value in the range 0-255 (with leading zeros omitted except in the case
of a zero octet which is represented by a single zero)". -/
def decimalLabel (v : Nat) : Label := (Nat.toDigits 10 v).map fun c => UInt8.ofNat c.toNat

/-- RFC 3596 section 2.5: "Each nibble is represented by a hexadecimal
digit." Lower case; names compare without case (RFC 1035 section 2.3.3). -/
def nibbleLabel (v : Nat) : Label := [UInt8.ofNat (Nat.digitChar v).toNat]

/-- The name an address-to-name lookup asks for, with QTYPE PTR.
RFC 1035 section 3.5: "Host addresses are represented by domain names that
have all four labels specified. Thus data for Internet address 10.2.0.52 is
located at domain name 52.0.2.10.IN-ADDR.ARPA." RFC 3596 section 2.5: an
IPv6 address is "a sequence of nibbles separated by dots with the suffix
".IP6.ARPA"", in reverse order, "the low-order nibble is encoded first". -/
def reverseName : Address → Name
  | .v4 o => o.reverse.map (fun b => decimalLabel b.toNat) ++
      [asciiLabel "in-addr", asciiLabel "arpa"]
  | .v6 o => (o.reverse.flatMap fun b => [nibbleLabel (b.toNat % 16), nibbleLabel (b.toNat / 16)]) ++
      [asciiLabel "ip6", asciiLabel "arpa"]

/-- One end of a UDP exchange: an IP address and a port. -/
structure Endpoint where
  address : Address
  port : Nat
  deriving DecidableEq, Repr

def Endpoint.Valid (e : Endpoint) : Prop := e.address.Valid ∧ e.port < 65536

/-- One UDP datagram as the transport hands it over or takes it. -/
structure Datagram where
  source : Endpoint
  destination : Endpoint
  payload : Bytes
  deriving DecidableEq, Repr

/-! ## Messages -/

/-- RFC 1035 section 4.1.1. -/
structure Header where
  id : Nat
  qr : Bool
  opcode : Nat
  aa : Bool
  tc : Bool
  rd : Bool
  ra : Bool
  z : Nat
  rcode : Nat
  deriving DecidableEq, Repr

/-- RFC 1035 section 4.1.1: field widths. ID 16 bits, OPCODE 4, Z 3,
RCODE 4. -/
def Header.Valid (h : Header) : Prop :=
  h.id < 65536 ∧ h.opcode < 16 ∧ h.z < 8 ∧ h.rcode < 16

def bit (b : Bool) : Nat := if b then 1 else 0

/-- RFC 1035 section 4.1.1: the second 16 bit word of the header,
`|QR| Opcode |AA|TC|RD|RA| Z |RCODE|` from the most significant bit. -/
def Header.flags (h : Header) : Nat :=
  bit h.qr * 32768 + h.opcode * 2048 + bit h.aa * 1024 + bit h.tc * 512 +
    bit h.rd * 256 + bit h.ra * 128 + h.z * 16 + h.rcode

/-- RFC 1035 section 4.1.2. -/
structure Question where
  name : Name
  qtype : Nat
  qclass : Nat
  deriving DecidableEq, Repr

/-- Record types and classes used here: RFC 1035 sections 3.2.2 and
3.2.4, RFC 3596 section 2.1, RFC 1035 section 3.2.5 (QTYPE * = 255). -/
def typeA : Nat := 1
def typeCNAME : Nat := 5
/-- RFC 1035 section 3.2.2: PTR = 12. -/
def typePTR : Nat := 12
def typeAAAA : Nat := 28
def qtypeAll : Nat := 255
def classIN : Nat := 1

/-- The decoded RDATA of a record.
RFC 1035 section 3.4.1 and RFC 3596 section 2.2: A and AAAA in class IN.
RFC 1035 section 3.3.1: CNAME holds a domain name, in any class.
RFC 1035 section 3.3.12: PTR holds a domain name ("PTRDNAME A
<domain-name> which points to some location in the domain name space"),
in any class.
Any other RDATA is kept as octets. -/
inductive RData where
  | address (a : Address)
  | alias (target : Name)
  | ptr (target : Name)
  | opaque (octets : Bytes)
  deriving DecidableEq, Repr

/-- RFC 1035 section 4.1.3. -/
structure Record where
  owner : Name
  rrType : Nat
  rrClass : Nat
  ttl : Nat
  data : RData
  deriving DecidableEq, Repr

/-- `RDataAt m pos len t c d`: the `len` octets at `pos` are the RDATA `d`
of a record of type `t` and class `c`.

RFC 1035 section 7.3: a reader must "insure that all RRs are correctly
formatted". An A record in class IN must have exactly 4 octets of RDATA
(RFC 1035 section 3.4.1) and an AAAA record exactly 16 (RFC 3596 section
2.2); otherwise the message does not decode. A CNAME's RDATA is one name,
possibly compressed, filling RDLENGTH exactly (RFC 1035 sections 3.3.1 and
4.1.4: "the length of the compressed name is used in the length
calculation"). A PTR's RDATA is likewise one name filling RDLENGTH
(RFC 1035 section 3.3.12). -/
inductive RDataAt (m : Bytes) : Nat → Nat → Nat → Nat → RData → Prop
  | v4 (pos : Nat) : RDataAt m pos 4 typeA classIN (.address (.v4 (slice m pos 4)))
  | v6 (pos : Nat) : RDataAt m pos 16 typeAAAA classIN (.address (.v6 (slice m pos 16)))
  | alias (pos len c : Nat) (target : Name) :
      NameIn m pos target (pos + len) →
      RDataAt m pos len typeCNAME c (.alias target)
  | ptr (pos len c : Nat) (target : Name) :
      NameIn m pos target (pos + len) →
      RDataAt m pos len typePTR c (.ptr target)
  | opaque (pos len t c : Nat) :
      ¬ (t = typeA ∧ c = classIN) → ¬ (t = typeAAAA ∧ c = classIN) → t ≠ typeCNAME →
      t ≠ typePTR →
      RDataAt m pos len t c (.opaque (slice m pos len))

/-- RFC 1035 section 4.1.2: QDCOUNT question entries from `pos`. -/
inductive QuestionsAt (m : Bytes) : Nat → Nat → List Question → Nat → Prop
  | nil (pos : Nat) : QuestionsAt m 0 pos [] pos
  | cons (count pos : Nat) (n : Name) (p t c : Nat) (rest : List Question) (next : Nat) :
      NameIn m pos n p → u16At m p = some t → u16At m (p + 2) = some c →
      QuestionsAt m count (p + 4) rest next →
      QuestionsAt m (count + 1) pos (⟨n, t, c⟩ :: rest) next

/-- RFC 1035 section 4.1.3: `count` resource records from `pos`. -/
inductive RecordsAt (m : Bytes) : Nat → Nat → List Record → Nat → Prop
  | nil (pos : Nat) : RecordsAt m 0 pos [] pos
  | cons (count pos : Nat) (owner : Name) (p t c ttl len : Nat) (d : RData)
      (rest : List Record) (next : Nat) :
      NameIn m pos owner p → u16At m p = some t → u16At m (p + 2) = some c →
      u32At m (p + 4) = some ttl → u16At m (p + 8) = some len →
      p + 10 + len ≤ m.length → RDataAt m (p + 10) len t c d →
      RecordsAt m count (p + 10 + len) rest next →
      RecordsAt m (count + 1) pos (⟨owner, t, c, ttl, d⟩ :: rest) next

/-- RFC 1035 section 4.1. -/
structure Message where
  header : Header
  question : List Question
  answer : List Record
  authority : List Record
  additional : List Record
  deriving DecidableEq, Repr

/-- RFC 1035 section 4.1.1: the first twelve octets are a header. -/
def HeaderAt (m : Bytes) (h : Header) : Prop :=
  u16At m 0 = some h.id ∧ u16At m 2 = some h.flags ∧ h.Valid

/-- RFC 1035 section 4.1: the octets `m` are exactly the message `msg`.
QDCOUNT, ANCOUNT, NSCOUNT and ARCOUNT (section 4.1.1) are the lengths of
the four sections, and the last section ends at the last octet. -/
def Decodes (m : Bytes) (msg : Message) : Prop :=
  HeaderAt m msg.header ∧
  ∃ p1 p2 p3,
    u16At m 4 = some msg.question.length ∧ u16At m 6 = some msg.answer.length ∧
    u16At m 8 = some msg.authority.length ∧ u16At m 10 = some msg.additional.length ∧
    QuestionsAt m msg.question.length 12 msg.question p1 ∧
    RecordsAt m msg.answer.length p1 msg.answer p2 ∧
    RecordsAt m msg.authority.length p2 msg.authority p3 ∧
    RecordsAt m msg.additional.length p3 msg.additional m.length

/-- RFC 1035 sections 2.3.4 and 4.2.1: "Messages carried by UDP are
restricted to 512 bytes (not counting the IP or UDP headers)." -/
def udpLimit : Nat := 512

/-- A UDP payload carrying `msg`. A sender may choose any such octets,
compressed or not (RFC 1035 section 4.1.4: "Programs are free to avoid
using pointers in messages they generate"). -/
def UdpMessage (m : Bytes) (msg : Message) : Prop :=
  m.length ≤ udpLimit ∧ Decodes m msg

/-- RFC 2181 section 8: a TTL is at most 2^31 - 1, sent with the sign bit
clear. -/
def maxTtl : Nat := 2 ^ 31 - 1

/-- RFC 2181 section 8: "Implementations should treat TTL values received
with the most significant bit set as if the entire value received was
zero." -/
def receivedTtl (t : Nat) : Nat := if t ≤ maxTtl then t else 0

/-! ## Stub resolver -/

/-- Retransmission timing, chosen by the caller. RFC 1035 section 4.2.1:
"Queries sent using UDP may be lost, and hence a retransmission strategy is
required." The values are left to the implementation, as the RFC leaves
them: "The optimal UDP retransmission policy will vary with performance of
the Internet and the needs of the client", and "The retransmission
interval should be based on prior statistics if possible."

* `minInterval`: no transmission follows the previous one sooner. It is
  positive, since a zero interval would allow any number of transmissions
  at one instant ("Too aggressive retransmission can easily slow responses
  for the community at large"). Its recommended range is `Recommended`.
* `firstInterval`: the timeout of the first transmission. The second
  transmission comes no later than this after the first. RFC 1035 section
  7.2 sizes it from the expected round trip: "an expected round trip time
  of 5-10 seconds should be the worst case, with lower estimates for the
  same local network", and "The timeout for each transmission should be
  50-100% greater than the average predicted value".
* `maxInterval`: the timeout of every later transmission, so a resolver
  may back off.

A strategy that never sends again is not a retransmission strategy, so a
timeout bounds every wait; its value is free above `minInterval`. -/
structure ResolverConfig where
  minInterval : Nat
  firstInterval : Nat
  maxInterval : Nat
  minInterval_pos : 0 < minInterval
  firstInterval_ge : minInterval ≤ firstInterval
  maxInterval_ge : minInterval ≤ maxInterval

/-- RFC 1035 section 4.2.1, among "the following are recommended":
"Depending on how well connected the client is to its expected servers,
the minimum retransmission interval should be 2-5 seconds." A
recommendation, not a requirement: a client on the same local link as its
server may use less. -/
def ResolverConfig.Recommended (c : ResolverConfig) : Prop :=
  2000 ≤ c.minInterval ∧ c.minInterval ≤ 5000

/-- The longest the resolver may wait after its latest transmission
before it sends the query again, when it has made `sent` transmissions:
`firstInterval` after the first, `maxInterval` after any later one. -/
def ResolverConfig.gap (c : ResolverConfig) (sent : Nat) : Nat :=
  if sent ≤ 1 then c.firstInterval else c.maxInterval

theorem ResolverConfig.minInterval_le_gap (c : ResolverConfig) (sent : Nat) :
    c.minInterval ≤ c.gap sent := by
  have := c.firstInterval_ge
  have := c.maxInterval_ge
  unfold ResolverConfig.gap
  split <;> omega

/-- One lookup as the caller gives it. The caller chooses the ID and the
client port (RFC 5452 section 9.2 and 10 are its concern), the servers in
their order of preference (each an address and port; RFC 1035 section
4.2.1 speaks of "other servers and server addresses", and section 7.2 of
"a set of default servers"), the RD bit (RFC 1035 section 4.1.1: "this
bit may be set in a query"; a stub sets it to ask its recursive server to
recurse, RFC 1034 section 5.3.1), and the deadline after which the lookup
fails. For an address-to-name lookup the name is `reverseName` of the
address and the type is PTR. -/
structure Lookup where
  id : Nat
  name : Name
  qtype : Nat
  recursion : Bool
  client : Endpoint
  servers : List Endpoint
  deadline : Nat
  deriving DecidableEq, Repr

/-- Typing of the caller's input: a 16 bit ID, real endpoints and at least
one server, each listed once. -/
def Lookup.WellTyped (l : Lookup) : Prop :=
  l.id < 65536 ∧ l.client.Valid ∧ l.servers ≠ [] ∧ (∀ e ∈ l.servers, e.Valid) ∧
    l.servers.Nodup

/-- The types this stub looks up: A and AAAA for name-to-address, PTR for
address-to-name (RFC 1035 sections 3.4.1, 3.3.12 and 3.5, RFC 3596
section 2). -/
def Lookup.TypeOk (l : Lookup) : Prop :=
  l.qtype = typeA ∨ l.qtype = typeAAAA ∨ l.qtype = typePTR

/-- Why a lookup ended without data. -/
inductive Failure where
  /-- The name breaks RFC 1035 section 2.3.4 or RFC 2181 section 11. -/
  | badName
  /-- The type is not A, AAAA or PTR. -/
  | unsupported
  /-- The deadline passed without an accepted reply (RFC 1035 section 7.2:
  the timeout "may be a temporary error to the client"). -/
  | timeout
  /-- The reply had TC set. RFC 2181 section 9: the client "should ignore
  that response, and query again, using a mechanism, such as a TCP
  connection, that will permit larger replies". The data is ignored and the
  caller asks again over TCP. -/
  | truncated
  /-- The reply's RCODE was not 0 (RFC 1035 section 4.1.1). Name Error is 3. -/
  | rcode (code : Nat)
  /-- RCODE 0 and no record of the type for the name after following
  aliases. -/
  | noData
  /-- RFC 1034 section 3.6.2: "CNAME loops signalled as an error." -/
  | aliasLoop
  deriving DecidableEq, Repr

inductive Outcome where
  /-- Every address of the RRset, in the order of the answer section, and
  the TTL the caller may keep them for: the lowest received TTL among the
  records used (RFC 2181 sections 5.2 and 8). -/
  | found (addresses : List Address) (ttl : Nat)
  /-- Every name of a PTR RRset, in the order of the answer section, with
  its TTL as for `found`. RFC 2181 section 10.2: a PTR RRset may hold more
  than one record ("No such restriction should be inferred"). -/
  | names (targets : List Name) (ttl : Nat)
  | failed (why : Failure)
  deriving DecidableEq, Repr

structure Resolution where
  lookup : Lookup
  outcome : Outcome
  deriving DecidableEq, Repr

/-- The resolver for one lookup at a time; a caller with several lookups
runs several resolvers. `lastSent` is the time of the latest transmission
of the query, or `none` when a transmission is due at once: before the
first, and after a server was removed with an immediate transmission to
the next one (RFC 1035 section 7.2). `sentTo` lists the server of every
transmission, the latest first. `removed` lists the servers taken out of
the lookup's server list after a server error or other bizarre response
(RFC 1035 sections 7.2 and 7.3: "remove it from SLIST"); no transmission
goes to them again. Every rule that removes a server leaves at least one
server not removed. Idle, waiting and complete are this engine's own
states, not states named by the RFC. -/
inductive ResolverState where
  | idle
  | waiting (lookup : Lookup) (lastSent : Option Nat) (sentTo : List Endpoint)
      (removed : List Endpoint)
  | complete (resolution : Resolution)
  deriving DecidableEq, Repr

/-- RFC 1035 sections 4.1.1 and 4.1.2, RFC 1034 section 3.7.1: a standard
query. QR 0, OPCODE 0 (QUERY), AA, TC and RA clear, RD as the caller chose,
Z 0 ("Must be zero in all queries and responses"), RCODE 0, one question
(QNAME, QTYPE, QCLASS IN) and no records. -/
def queryMessage (l : Lookup) : Message where
  header := { id := l.id, qr := false, opcode := 0, aa := false, tc := false,
              rd := l.recursion, ra := false, z := 0, rcode := 0 }
  question := [⟨l.name, l.qtype, classIN⟩]
  answer := []
  authority := []
  additional := []

/-- A transmission of the lookup's query from the client to the server
`e`. Every transmission of one lookup carries the same message, so a reply
to any of them matches (RFC 1035 section 7.3: "it should be able to use a
response from any of the transmissions"). -/
def QueryDatagram (l : Lookup) (e : Endpoint) (d : Datagram) : Prop :=
  d.source = l.client ∧ d.destination = e ∧ UdpMessage d.payload (queryMessage l)

/-- The servers of the lookup still in its server list: those not
removed. -/
def Lookup.live (l : Lookup) (removed : List Endpoint) : List Endpoint :=
  l.servers.filter fun e => e ∉ removed

/-- One transmission, to `x`, added to the round `acc`. Transmissions to
removed servers do not count. When every server still in the list has
been sent to, the round is over and the next one starts empty. -/
def roundStep (live : List Endpoint) (acc : List Endpoint) (x : Endpoint) : List Endpoint :=
  if x ∈ live then
    if live.all (· ∈ acc ++ [x]) then [] else acc ++ [x]
  else acc

/-- The servers sent to in the current round, oldest first. A round sends
to each server still in the list once. -/
def Lookup.round (l : Lookup) (sentTo removed : List Endpoint) : List Endpoint :=
  sentTo.reverse.foldl (roundStep (l.live removed)) []

/-- The servers the next transmission may go to: those not yet sent to in
this round. RFC 1035 section 4.2.1: "The client should try other servers
and server addresses before repeating a query to a specific address of a
server." Section 7.2: "Each time an address is chosen ... the state should
be altered to prevent its selection again until all other addresses have
been tried." Which of them comes next is the resolver's choice. A caller
that wants a query repeated to one server lists only that server. A
removed server is never chosen (RFC 1035 section 7.2: "remove it from
SLIST"). -/
def Lookup.NextServer (l : Lookup) (sentTo removed : List Endpoint) (e : Endpoint) : Prop :=
  e ∈ l.servers ∧ e ∉ removed ∧ e ∉ l.round sentTo removed

/-- A new lookup, accepted only by an idle resolver and only when well
typed. A lookup with an invalid name, a type other than A, AAAA or PTR, or
a deadline already passed completes at once and sends nothing. -/
inductive ResolverCommand (now : Nat) (l : Lookup) : ResolverState → ResolverState → Prop
  | start : l.WellTyped → ValidName l.name → l.TypeOk → now < l.deadline →
      ResolverCommand now l .idle (.waiting l none [] [])
  | badName : ¬ ValidName l.name →
      ResolverCommand now l .idle (.complete ⟨l, .failed .badName⟩)
  | unsupported : ValidName l.name → ¬ l.TypeOk →
      ResolverCommand now l .idle (.complete ⟨l, .failed .unsupported⟩)
  | late : ValidName l.name → l.TypeOk → l.deadline ≤ now →
      ResolverCommand now l .idle (.complete ⟨l, .failed .timeout⟩)

/-- A step of the clock: expiry, first transmission and retransmission.
At or after the deadline the lookup times out and sends nothing. Before it,
a query that is due at once (`lastSent` is `none`: the first transmission,
or the immediate transmission after a server was removed) must be sent; a
sent query may be sent again once `minInterval` has passed and must be
sent again once `cfg.gap` has (`firstInterval` after the first
transmission, `maxInterval` after a later one). Each transmission goes to
a server allowed by `Lookup.NextServer`. -/
inductive ResolverTick (cfg : ResolverConfig) (now : Nat) :
    ResolverState → Option Datagram → ResolverState → Prop
  | idle : ResolverTick cfg now .idle none .idle
  | complete (r : Resolution) : ResolverTick cfg now (.complete r) none (.complete r)
  | expire (l : Lookup) (s : Option Nat) (sent removed : List Endpoint) : l.deadline ≤ now →
      ResolverTick cfg now (.waiting l s sent removed) none (.complete ⟨l, .failed .timeout⟩)
  | send (l : Lookup) (sent removed : List Endpoint) (e : Endpoint) (d : Datagram) :
      now < l.deadline → l.NextServer sent removed e → QueryDatagram l e d →
      ResolverTick cfg now (.waiting l none sent removed) (some d)
        (.waiting l (some now) (e :: sent) removed)
  | resend (l : Lookup) (t : Nat) (sent removed : List Endpoint) (e : Endpoint) (d : Datagram) :
      now < l.deadline → t + cfg.minInterval ≤ now → l.NextServer sent removed e →
      QueryDatagram l e d →
      ResolverTick cfg now (.waiting l (some t) sent removed) (some d)
        (.waiting l (some now) (e :: sent) removed)
  | hold (l : Lookup) (t : Nat) (sent removed : List Endpoint) : now < l.deadline →
      now < t + cfg.gap sent.length →
      ResolverTick cfg now (.waiting l (some t) sent removed) none
        (.waiting l (some t) sent removed)

/-- The next time the resolver must be stepped. -/
def resolverWake (cfg : ResolverConfig) : ResolverState → Option Nat
  | .waiting _ none _ _ => some 0
  | .waiting l (some t) sent _ => some (min l.deadline (t + cfg.gap sent.length))
  | _ => none

/-- RFC 2181 section 4.1 (servers "must cause the reply to be sent with
the source address ... set to the address that was in the destination
address field" of the query) and RFC 5452 section 9.1 (destination address
and port against the query's source address and port). The source address
is that of a server the query was sent to. RFC 2181 section 4.2 only says
replies "should always be sent from the port to which they were directed",
so the source port is not part of this check; see
`ResolverReceive.otherPort`. -/
def FromServer (l : Lookup) (sentTo : List Endpoint) (d : Datagram) : Prop :=
  d.destination = l.client ∧ ∃ e ∈ sentTo, d.source.address = e.address

/-- RFC 1035 section 7.3: discard "datagrams which are queries when
responses are expected"; match "using the ID field in the domain header,
and then ... verify that the question section corresponds to the
information currently desired". RFC 1035 section 4.1.1: OPCODE is "copied
into the response". RFC 1034 section 3.7.1 example: "The question section
of the response matches the question section of the query." Names compare
without case (RFC 1035 section 2.3.3). AA and Z are not read: a stub
trusts its configured server (RFC 2181 section 5.2: "Clients that are
configured to send all queries to one, or more, particular servers should
treat those servers as authoritative"). RA is read only to tell a server
that did not recurse (`ServerFault`). -/
def Answers (l : Lookup) (msg : Message) : Prop :=
  msg.header.qr = true ∧ msg.header.opcode = 0 ∧ msg.header.id = l.id ∧
  ∃ q, msg.question = [q] ∧ sameName q.name l.name = true ∧ q.qtype = l.qtype ∧
    q.qclass = classIN

/-- A datagram the waiting lookup accepts as its reply. -/
def Accepts (l : Lookup) (sentTo : List Endpoint) (d : Datagram) (msg : Message) : Prop :=
  FromServer l sentTo d ∧ UdpMessage d.payload msg ∧ Answers l msg

/-- Address or PTR records at `n` of type `qtype`, class IN, in answer
order. -/
def answerRecords (rs : List Record) (qtype : Nat) (n : Name) : List Record :=
  rs.filter fun r =>
    sameName r.owner n && r.rrClass == classIN && r.rrType == qtype &&
      match r.data with
      | .address _ => true
      | .ptr _ => true
      | _ => false

def Record.address? (r : Record) : Option Address :=
  match r.data with
  | .address a => some a
  | _ => none

def Record.ptr? (r : Record) : Option Name :=
  match r.data with
  | .ptr n => some n
  | _ => none

/-- The alias target if `r` is a CNAME record of class IN owned by `n`. -/
def aliasOf (r : Record) (n : Name) : Option Name :=
  if sameName r.owner n && r.rrClass == classIN then
    match r.data with
    | .alias t => some t
    | _ => none
  else none

/-- RFC 2181 sections 5.2 and 8: the lowest received TTL of the records. -/
def lowestTtl : List Record → Nat
  | [] => 0
  | [r] => receivedTtl r.ttl
  | r :: rs => min (receivedTtl r.ttl) (lowestTtl rs)

def Outcome.capTtl (cap : Nat) : Outcome → Outcome
  | .found as ttl => .found as (min ttl cap)
  | .names ns ttl => .names ns (min ttl cap)
  | o => o

/-- The outcome for the matching records `rs` of a lookup of type
`qtype`: the PTR names for PTR, the addresses otherwise. -/
def foundOutcome (qtype : Nat) (rs : List Record) : Outcome :=
  if qtype = typePTR then .names (rs.filterMap Record.ptr?) (lowestTtl rs)
  else .found (rs.filterMap Record.address?) (lowestTtl rs)

/-- `Chase rs qtype n seen o`: looking up `n` in the answer section `rs`,
having passed through the aliases `seen`, gives `o`.

RFC 1034 section 3.6.2: "CNAME chains should be followed and CNAME loops
signalled as an error." A recursive server answers a query for an alias
with the CNAME record and then the records of the canonical name in the
answer section (RFC 1034 section 4.3.2 step 3a, section 3.6.2 example).
RFC 2181 section 10.1: an alias has one CNAME record; if a server sends
several, any of them may be followed. RFC 2181 section 5.1: a query
"will always return all records in the associated RRSet", so the result is
the whole RRset. Its TTL is lowered by every CNAME record used, since the
addresses are only reachable through them; RFC 2181 section 8 lets a
receiver lower any TTL. RFC 2181 section 10.2: a PTR lookup may pass
through aliases the same way ("The label that is being looked up for a PTR
value might have a CNAME record"). -/
inductive Chase (rs : List Record) (qtype : Nat) : Name → List Name → Outcome → Prop
  | found (n : Name) (seen : List Name) :
      answerRecords rs qtype n ≠ [] →
      Chase rs qtype n seen (foundOutcome qtype (answerRecords rs qtype n))
  | follow (n : Name) (seen : List Name) (r : Record) (t : Name) (o : Outcome) :
      answerRecords rs qtype n = [] → r ∈ rs → aliasOf r n = some t →
      (∀ s ∈ n :: seen, sameName s t = false) →
      Chase rs qtype t (n :: seen) o →
      Chase rs qtype n seen (o.capTtl (receivedTtl r.ttl))
  | loop (n : Name) (seen : List Name) (r : Record) (t : Name) :
      answerRecords rs qtype n = [] → r ∈ rs → aliasOf r n = some t →
      (∃ s ∈ n :: seen, sameName s t = true) →
      Chase rs qtype n seen (.failed .aliasLoop)
  | none (n : Name) (seen : List Name) :
      answerRecords rs qtype n = [] → (∀ r ∈ rs, aliasOf r n = Option.none) →
      Chase rs qtype n seen (.failed .noData)

/-- The result of an accepted reply, when the resolver ends the lookup with
it. TC set: RFC 2181 section 9, the data is ignored. RCODE other than 0:
the server's error (RFC 1035 section 4.1.1). RCODE 0: the answer section,
with aliases followed. A reply that is a `ServerFault` may instead have
its server removed (`ResolverReceive.removeServer`). -/
inductive ReplyOutcome (l : Lookup) (msg : Message) : Outcome → Prop
  | truncated : msg.header.tc = true → ReplyOutcome l msg (.failed .truncated)
  | rcode : msg.header.tc = false → msg.header.rcode ≠ 0 →
      ReplyOutcome l msg (.failed (.rcode msg.header.rcode))
  | answer (o : Outcome) : msg.header.tc = false → msg.header.rcode = 0 →
      Chase msg.answer l.qtype l.name [] o → ReplyOutcome l msg o

/-- A reply that does not answer the question, from a server the resolver
may drop. RFC 1035 section 7.2: "If a resolver gets a server error or other
bizarre response from a name server, it should remove it from SLIST, and
may wish to schedule an immediate transmission to the next candidate
server address."

* A server error: TC clear and an RCODE other than 0 and other than Name
  Error (3): Format error, Server failure, Not Implemented, Refused, or a
  value RFC 1035 reserves (section 4.1.1). Name Error is an answer about
  the name ("the domain name referenced in the query does not exist"), not
  a fault of the server.
* A server that did not recurse and did not answer: TC clear, RCODE 0, RA
  clear ("denotes whether recursive query support is available"), and no
  record of the type for the name after following aliases. RFC 1034
  section 4.3.1: "the non-recursive response will be ... A referral to
  name servers which have zones which are closer ancestors to the name
  than the server sending the reply"; such a reply is not an answer that
  the name has no data. RFC 1035 section 7.3: "A name server will
  occasionally not have a current copy of a zone which it should have
  according to some NS RRs. The resolver should simply remove the name
  server from the current SLIST, and continue." -/
def ServerFault (l : Lookup) (msg : Message) : Prop :=
  msg.header.tc = false ∧
    ((msg.header.rcode ≠ 0 ∧ msg.header.rcode ≠ 3) ∨
      (msg.header.rcode = 0 ∧ msg.header.ra = false ∧
        Chase msg.answer l.qtype l.name [] (.failed .noData)))

/-- A datagram arriving at the resolver.

A reply cannot answer a query not yet sent, so only a lookup with a
transmission accepts (`FromServer` needs a server in `sentTo`), and only
from the address of a server it has sent to. A reply to an earlier
transmission is accepted after the resolver has moved on to another server
(RFC 1035 section 7.3). Anything that is not an accepted reply leaves the
lookup waiting: other destinations, other source addresses, octets that do
not decode or exceed 512 octets (RFC 1035 section 4.2.1), queries (RFC
1035 section 7.3), other OPCODEs, IDs or questions (RFC 5452 section 9.1:
"A mismatch and the response MUST be considered invalid"). At or after the
deadline every arrival ends the lookup with `timeout`.

An accepted reply ends the lookup (`accept`). An accepted reply that is a
`ServerFault` may instead remove the server it came from and leave the
lookup waiting (`removeServer`), when a server not removed remains: RFC
1035 section 7.2, "it should remove it from SLIST, and may wish to
schedule an immediate transmission to the next candidate server address".
The resolver chooses whether the next transmission is due at once
(`lastSent` becomes `none`) or keeps its schedule. With no other server
left, the lookup ends with the reply's outcome.

A reply from a server's address but a source port other than any port the
query went to may be accepted or ignored (`otherPort`): RFC 2181 section
4.2 asks servers to reply from the query's destination port only with
"should", and RFC 5452 section 9.1 does not list the source port among the
checks. -/
inductive ResolverReceive (now : Nat) (d : Datagram) : ResolverState → ResolverState → Prop
  | idle : ResolverReceive now d .idle .idle
  | complete (r : Resolution) : ResolverReceive now d (.complete r) (.complete r)
  | late (l : Lookup) (s : Option Nat) (sent removed : List Endpoint) : l.deadline ≤ now →
      ResolverReceive now d (.waiting l s sent removed) (.complete ⟨l, .failed .timeout⟩)
  | accept (l : Lookup) (s : Option Nat) (sent removed : List Endpoint) (msg : Message)
      (o : Outcome) :
      now < l.deadline → Accepts l sent d msg → ReplyOutcome l msg o →
      ResolverReceive now d (.waiting l s sent removed) (.complete ⟨l, o⟩)
  | removeServer (l : Lookup) (s s' : Option Nat) (sent removed : List Endpoint)
      (msg : Message) (e : Endpoint) :
      now < l.deadline → Accepts l sent d msg → ServerFault l msg →
      e ∈ sent → e.address = d.source.address →
      (∃ e' ∈ l.servers, e' ∉ e :: removed) → (s' = none ∨ s' = s) →
      ResolverReceive now d (.waiting l s sent removed) (.waiting l s' sent (e :: removed))
  | ignore (l : Lookup) (s : Option Nat) (sent removed : List Endpoint) : now < l.deadline →
      (¬ ∃ msg, Accepts l sent d msg) →
      ResolverReceive now d (.waiting l s sent removed) (.waiting l s sent removed)
  | otherPort (l : Lookup) (s : Option Nat) (sent removed : List Endpoint) :
      now < l.deadline → d.source ∉ sent →
      ResolverReceive now d (.waiting l s sent removed) (.waiting l s sent removed)

/-- The caller takes the result; only a complete resolver has one. -/
inductive ResolverPublish : ResolverState → Resolution → ResolverState → Prop
  | result (r : Resolution) : ResolverPublish (.complete r) r .idle

/-! ## Authority -/

/-- The authority's own endpoint and how long it keeps a question for the
application. How many questions it keeps at once is the length of its slot
list: every rule keeps that length (`receive_length`, `expire_length`,
`answer_length`, `announce_length`), so the slot list the engine starts
with is its whole storage. RFC 1035 sets no such limit; a query that finds
no free slot is handled as `AuthorityReceive.full` or `fullServFail`
says. -/
structure AuthorityConfig where
  endpoint : Endpoint
  hold : Nat

/-- A question kept for the application, with what the reply needs: the
ID, OPCODE and RD to copy (RFC 1035 section 4.1.1), the question as
received, case included (RFC 1034 section 3.1: "When you receive a domain
name or label, you should preserve its case"), the client's address and
port (RFC 2181 section 4.2: "the server must take note of the source
port"), and the address and port the query was sent to (RFC 2181 sections
4.1 and 4.2). -/
structure Asked where
  id : Nat
  opcode : Nat
  rd : Bool
  question : Question
  client : Endpoint
  server : Endpoint
  deadline : Nat
  deriving DecidableEq, Repr

/-- One storage slot. `handle` names the question to the application. -/
inductive Slot where
  | empty
  | pending (handle : Nat) (asked : Asked) (announced : Bool)
  deriving DecidableEq, Repr

def Slot.handle? : Slot → Option Nat
  | .empty => none
  | .pending h _ _ => some h

def Slot.isEmpty : Slot → Bool
  | .empty => true
  | _ => false

/-- The header of every reply. QR 1 ("response (1)"); ID, OPCODE and RD
copied from the query; RA clear, since this server offers no recursion
("denotes whether recursive query support is available"); Z zero ("Must be
zero in all queries and responses"). RFC 1035 section 4.1.1. -/
def replyHeader (id opcode : Nat) (rd aa tc : Bool) (rcode : Nat) : Header :=
  { id := id, qr := true, opcode := opcode, aa := aa, tc := tc, rd := rd, ra := false,
    z := 0, rcode := rcode }

/-- RFC 1035 section 4.1.1 RCODE values used by the authority. -/
def rcodeNoError : Nat := 0
def rcodeFormErr : Nat := 1
def rcodeServFail : Nat := 2
def rcodeNameError : Nat := 3
def rcodeNotImp : Nat := 4
def rcodeRefused : Nat := 5

/-- RFC 2181 sections 4.1 and 4.2: a reply goes from the address and port
the query was sent to, to the address and port it came from. -/
def ReplyRoute (query reply : Datagram) : Prop :=
  reply.source = query.destination ∧ reply.destination = query.source

/-- An error reply with no answer, to a query whose header could be read.
If the query decoded, the question section echoes the query's: RFC 5452
section 9.1 has resolvers match the query name, class and type ("A
mismatch and the response MUST be considered invalid"), and RFC 1035
section 7.3 has them "verify that the question section corresponds", so a
reply without the question would be discarded and the error never learned.
If the query did not decode there is no question to echo and the section
is empty. AA is clear: the server is not answering as an authority for the
name. -/
def ErrorReply (query : Datagram) (h : Header) (rcode : Nat) (reply : Datagram) : Prop :=
  ReplyRoute query reply ∧
  ∃ qs, ((∃ m, Decodes query.payload m ∧ qs = m.question) ∨
      ((¬ ∃ m, Decodes query.payload m) ∧ qs = [])) ∧
    UdpMessage reply.payload ⟨replyHeader h.id h.opcode h.rd false false rcode, qs, [], [], []⟩

/-- A standard query the authority can keep: it decodes, is a query with
OPCODE 0, and has one question of class IN (RFC 1035 sections 4.1.1 and
4.1.2). The answer, authority and additional sections of a query are
ignored. -/
def KeepsQuery (m : Message) (q : Question) : Prop :=
  m.header.qr = false ∧ m.header.opcode = 0 ∧ m.question = [q] ∧ q.qclass = classIN

/-- A datagram arriving at the authority, and the reply it sends at once,
if any.

* Not addressed to the authority's endpoint, over 512 octets (RFC 1035
  section 4.2.1), or too short for a header: ignored.
* QR set: a response is not a question; ignored.
* OPCODE not 0: Not Implemented ("The name server does not support the
  requested kind of query", RFC 1035 section 4.1.1).
* OPCODE 0 that does not decode, or whose QDCOUNT is not 1: Format error
  ("unable to interpret the query"), or ignored. RFC 1035 does not require
  a reply.
* One question of a class other than IN: Refused ("for policy reasons");
  this authority serves only class IN.
* One question of class IN: kept in any empty slot under a handle no live
  slot uses. With no empty slot: ignored, or Server failure ("unable to
  process this query due to a problem with the name server"). The client
  retransmits (RFC 1035 section 4.2.1).
* TC set in a query: TC means "this message was truncated"; such a query
  may be processed as above or ignored. -/
inductive AuthorityReceive (cfg : AuthorityConfig) (now : Nat) (d : Datagram) :
    List Slot → Option Datagram → List Slot → Prop
  | elsewhere (s : List Slot) : d.destination ≠ cfg.endpoint →
      AuthorityReceive cfg now d s none s
  | oversize (s : List Slot) : udpLimit < d.payload.length →
      AuthorityReceive cfg now d s none s
  | noHeader (s : List Slot) : (¬ ∃ h, HeaderAt d.payload h) →
      AuthorityReceive cfg now d s none s
  | response (s : List Slot) (h : Header) : HeaderAt d.payload h → h.qr = true →
      AuthorityReceive cfg now d s none s
  | notImplemented (s : List Slot) (h : Header) (r : Datagram) :
      d.destination = cfg.endpoint → d.payload.length ≤ udpLimit →
      HeaderAt d.payload h → h.qr = false → h.opcode ≠ 0 →
      ErrorReply d h rcodeNotImp r →
      AuthorityReceive cfg now d s (some r) s
  | formatError (s : List Slot) (h : Header) (r : Datagram) :
      d.destination = cfg.endpoint → d.payload.length ≤ udpLimit →
      HeaderAt d.payload h → h.qr = false → h.opcode = 0 →
      (¬ ∃ m, Decodes d.payload m ∧ m.question.length = 1) →
      ErrorReply d h rcodeFormErr r →
      AuthorityReceive cfg now d s (some r) s
  | formatIgnored (s : List Slot) (h : Header) :
      HeaderAt d.payload h → h.qr = false → h.opcode = 0 →
      (¬ ∃ m, Decodes d.payload m ∧ m.question.length = 1) →
      AuthorityReceive cfg now d s none s
  | refused (s : List Slot) (m : Message) (q : Question) (r : Datagram) :
      d.destination = cfg.endpoint → d.payload.length ≤ udpLimit →
      Decodes d.payload m → m.header.qr = false → m.header.opcode = 0 →
      m.question = [q] → q.qclass ≠ classIN →
      ErrorReply d m.header rcodeRefused r →
      AuthorityReceive cfg now d s (some r) s
  | keep (s : List Slot) (m : Message) (q : Question) (i handle : Nat) :
      d.destination = cfg.endpoint → d.payload.length ≤ udpLimit →
      Decodes d.payload m → KeepsQuery m q →
      s[i]? = some .empty → (∀ x ∈ s, x.handle? ≠ some handle) →
      AuthorityReceive cfg now d s none
        (s.set i (.pending handle
          ⟨m.header.id, m.header.opcode, m.header.rd, q, d.source, d.destination,
            now + cfg.hold⟩ false))
  | full (s : List Slot) (m : Message) (q : Question) :
      Decodes d.payload m → KeepsQuery m q → (∀ x ∈ s, x.isEmpty = false) →
      AuthorityReceive cfg now d s none s
  | fullServFail (s : List Slot) (m : Message) (q : Question) (r : Datagram) :
      d.destination = cfg.endpoint → d.payload.length ≤ udpLimit →
      Decodes d.payload m → KeepsQuery m q → (∀ x ∈ s, x.isEmpty = false) →
      ErrorReply d m.header rcodeServFail r →
      AuthorityReceive cfg now d s (some r) s
  | truncatedIgnored (s : List Slot) (h : Header) :
      HeaderAt d.payload h → h.qr = false → h.tc = true →
      AuthorityReceive cfg now d s none s

/-- The application learns of each kept question exactly once. -/
inductive AuthorityAnnounce : List Slot → Option (Nat × Asked) → List Slot → Prop
  | question (s : List Slot) (i handle : Nat) (a : Asked) :
      s[i]? = some (.pending handle a false) →
      AuthorityAnnounce s (some (handle, a)) (s.set i (.pending handle a true))
  | quiet (s : List Slot) : (∀ x ∈ s, ∀ h a, x ≠ .pending h a false) →
      AuthorityAnnounce s none s

/-- The records the application gives for one name: addresses (A and
AAAA, RFC 1035 section 3.4.1, RFC 3596 section 2.2) and PTR names (RFC
1035 section 3.3.12). -/
structure RRData where
  addresses : List Address
  names : List Name
  deriving DecidableEq, Repr

def RRData.empty : RRData := ⟨[], []⟩

/-- The names of `ns` in order, without a name that matches an earlier one
without case (`sameName`); each kept name is its first copy. -/
def distinctNames (ns : List Name) : List Name :=
  ns.foldl (fun acc n => if acc.any (sameName · n) then acc else acc ++ [n]) []

/-- Records that may answer a question of type `qtype`: each address is a
real A or AAAA address whose type is the QTYPE, each name is a valid PTR
value for QTYPE PTR, or QTYPE is * (RFC 1034 section 3.7.1: "matches all
RR types"). -/
def RRData.Valid (qtype : Nat) (d : RRData) : Prop :=
  (∀ a ∈ d.addresses, a.Valid ∧ (a.rrType = qtype ∨ qtype = qtypeAll)) ∧
  (∀ n ∈ d.names, ValidName n ∧ (qtype = typePTR ∨ qtype = qtypeAll))

/-- The records of `d` owned by `owner`, in class IN, all with one TTL
("the TTLs of all RRs in an RRSet must be the same", RFC 2181 section 5.2),
with duplicates sent once (RFC 2181 section 5: "servers should suppress
such duplicates"). Addresses are equal when their octets are. PTR names
are equal when they match without case (RFC 1035 section 2.3.3: "all
comparisons between character strings (e.g., labels, domain names, etc.)
are done in a case-insensitive manner"); the first copy is sent, case
kept (RFC 1034 section 3.1: "you should preserve its case"). -/
def RRData.records (d : RRData) (owner : Name) (ttl : Nat) : List Record :=
  d.addresses.eraseDups.map (fun x => ⟨owner, x.rrType, classIN, ttl, .address x⟩) ++
    (distinctNames d.names).map (fun x => ⟨owner, typePTR, classIN, ttl, .ptr x⟩)

/-- The application's answer to one question. -/
inductive Decision where
  /-- RCODE 0 and AA set, with these records for the question's name. Empty
  records say the name exists with no record of this type. -/
  | data (d : RRData) (ttl : Nat)
  /-- RCODE 0 and AA set: the question's name is an alias of `target`.
  RFC 1034 section 4.3.2 step 3a: "If the data at the node is a CNAME, and
  QTYPE doesn't match CNAME, copy the CNAME RR into the answer section of
  the response, change QNAME to the canonical name in the CNAME RR, and go
  back to step 1." The CNAME record has TTL `ttl`; `d` are the records of
  the canonical name matching QTYPE, with TTL `targetTtl`, and are empty
  when the canonical name has none or the authority does not serve it.
  RFC 1035 section 4.1.1: AA covers the name in the question section,
  though "the contents of the answer section may have multiple owner names
  because of aliases". -/
  | alias (target : Name) (ttl : Nat) (d : RRData) (targetTtl : Nat)
  /-- RCODE 3 and AA set: "the domain name referenced in the query does not
  exist"; "Meaningful only for responses from an authoritative name
  server" (RFC 1035 section 4.1.1). -/
  | nameError
  /-- RCODE 5, AA clear. -/
  | refused
  /-- RCODE 2, AA clear. -/
  | serverFailure
  deriving DecidableEq, Repr

/-- An answer the authority may send for the question `q`. The records
are valid for QTYPE (`RRData.Valid`). The TTL is at most 2^31 - 1 (RFC
2181 section 8).

An alias names a valid canonical name other than the question's own (a
CNAME to itself is a loop, RFC 1034 section 3.6.2). When QTYPE is CNAME
or *, QTYPE matches the CNAME record itself, so step 3a's "Otherwise, copy
all RRs which match QTYPE" applies and no records of the canonical name
are added. -/
def Decision.Valid (q : Question) : Decision → Prop
  | .data d ttl => d.Valid q.qtype ∧ ttl ≤ maxTtl
  | .alias target ttl d targetTtl =>
      ValidName target ∧ sameName target q.name = false ∧ ttl ≤ maxTtl ∧
      targetTtl ≤ maxTtl ∧ d.Valid q.qtype ∧
      (q.qtype = typeCNAME ∨ q.qtype = qtypeAll → d = RRData.empty)
  | _ => True

/-- The complete reply for a decision. The question is echoed as received
(RFC 1034 section 3.7.1 example, RFC 1034 section 3.1 case). The answer
records are `RRData.records` of the question's name. AA marks
authoritative data (RFC 1035 section 4.1.1, RFC 1034 section 4.3.1). An
alias puts its one CNAME record first and the canonical name's records
after it, the order of RFC 1034 section 4.3.2 step 3a; each RRset appears
once (RFC 2181 section 5.5). -/
def fullReply (a : Asked) : Decision → Message
  | .data d ttl =>
      ⟨replyHeader a.id a.opcode a.rd true false rcodeNoError, [a.question],
        d.records a.question.name ttl, [], []⟩
  | .alias target ttl d targetTtl =>
      ⟨replyHeader a.id a.opcode a.rd true false rcodeNoError, [a.question],
        ⟨a.question.name, typeCNAME, classIN, ttl, .alias target⟩ ::
          d.records target targetTtl,
        [], []⟩
  | .nameError => ⟨replyHeader a.id a.opcode a.rd true false rcodeNameError, [a.question], [], [], []⟩
  | .refused => ⟨replyHeader a.id a.opcode a.rd false false rcodeRefused, [a.question], [], [], []⟩
  | .serverFailure =>
      ⟨replyHeader a.id a.opcode a.rd false false rcodeServFail, [a.question], [], [], []⟩

/-- The datagram sent for a decision. It goes from where the query was
sent to where it came from (RFC 2181 sections 4.1 and 4.2). If the
complete reply fits in 512 octets it is sent whole with TC clear. If no
encoding of it fits, it is sent with TC set ("Longer messages are truncated
and the TC bit is set", RFC 1035 section 4.2.1; "The response must be
marked as truncated if the entire RRSet will not fit", RFC 2181 section
5.1) and with any shorter prefix of the RRset that fits ("the partial
RRSet that would not completely fit may be left in the response", RFC 2181
section 9). -/
def DecisionDatagram (a : Asked) (dec : Decision) (r : Datagram) : Prop :=
  r.source = a.server ∧ r.destination = a.client ∧
  (UdpMessage r.payload (fullReply a dec) ∨
    ((¬ ∃ m, UdpMessage m (fullReply a dec)) ∧
      ∃ part, part <+: (fullReply a dec).answer ∧
        part.length < (fullReply a dec).answer.length ∧
        UdpMessage r.payload
          { fullReply a dec with
            header := { (fullReply a dec).header with tc := true }
            answer := part }))

/-- The application answers the announced question `handle`. A valid
answer sends its reply and frees the slot. An invalid one, or one for a
handle that names no announced question, changes nothing. -/
inductive AuthorityAnswer (handle : Nat) (dec : Decision) :
    List Slot → Option Datagram → List Slot → Prop
  | reply (s : List Slot) (i : Nat) (a : Asked) (r : Datagram) :
      s[i]? = some (.pending handle a true) → dec.Valid a.question →
      DecisionDatagram a dec r →
      AuthorityAnswer handle dec s (some r) (s.set i .empty)
  | discard (s : List Slot) :
      (∀ (i : Nat) (a : Asked), s[i]? = some (Slot.pending handle a true) →
        ¬ dec.Valid a.question) →
      AuthorityAnswer handle dec s none s

/-- One slot at a clock step. A question whose deadline has come is
dropped, silently or with Server failure; the client retransmits or gives
up (RFC 1035 section 4.2.1). -/
inductive SlotExpire (now : Nat) : Slot → Option Datagram → Slot → Prop
  | empty : SlotExpire now .empty none .empty
  | keep (h : Nat) (a : Asked) (shown : Bool) : now < a.deadline →
      SlotExpire now (.pending h a shown) none (.pending h a shown)
  | drop (h : Nat) (a : Asked) (shown : Bool) : a.deadline ≤ now →
      SlotExpire now (.pending h a shown) none .empty
  | servFail (h : Nat) (a : Asked) (shown : Bool) (r : Datagram) : a.deadline ≤ now →
      DecisionDatagram a .serverFailure r →
      SlotExpire now (.pending h a shown) (some r) .empty

/-- A clock step over all slots at once. -/
inductive AuthorityExpire (now : Nat) : List Slot → List Datagram → List Slot → Prop
  | nil : AuthorityExpire now [] [] []
  | cons (x x' : Slot) (o : Option Datagram) (s s' : List Slot) (out : List Datagram) :
      SlotExpire now x o x' → AuthorityExpire now s out s' →
      AuthorityExpire now (x :: s) (o.toList ++ out) (x' :: s')

/-- The next time the authority must be stepped: the earliest deadline of
a kept question. -/
def authorityWake : List Slot → Option Nat
  | [] => none
  | .empty :: s => authorityWake s
  | .pending _ a _ :: s =>
      match authorityWake s with
      | none => some a.deadline
      | some t => some (min a.deadline t)

/-- The number of kept questions. -/
def occupied (s : List Slot) : Nat := (s.filter fun x => !x.isEmpty).length

/-! ## Properties of the specification -/

/-- Every reply the authority builds answers with TTLs of at most
2^31 - 1 (RFC 2181 section 8). -/
theorem RRData.records_fields (d : RRData) (owner : Name) (ttl : Nat) :
    ∀ r ∈ d.records owner ttl, r.owner = owner ∧ r.rrClass = classIN ∧ r.ttl = ttl := by
  intro r hr
  simp only [RRData.records, List.mem_append, List.mem_map] at hr
  rcases hr with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact ⟨rfl, rfl, rfl⟩

/-- No two PTR names the authority sends for one RRset match without case
(RFC 2181 section 5 with RFC 1035 section 2.3.3). -/
theorem distinctNames_distinct (ns : List Name) :
    (distinctNames ns).Pairwise (fun a b => sameName a b = false) := by
  suffices h : ∀ (acc : List Name), acc.Pairwise (fun a b => sameName a b = false) →
      (ns.foldl (fun acc n => if acc.any (sameName · n) then acc else acc ++ [n]) acc).Pairwise
        (fun a b => sameName a b = false) from h [] List.Pairwise.nil
  induction ns with
  | nil => intro acc h; simpa using h
  | cons n ns ih =>
    intro acc h
    simp only [List.foldl_cons]
    apply ih
    split
    · exact h
    · rename_i hany
      rw [List.pairwise_append]
      refine ⟨h, List.pairwise_singleton _ _, ?_⟩
      intro a ha b hb
      simp only [List.mem_singleton] at hb
      subst hb
      simp only [List.any_eq_true, not_exists, not_and] at hany
      simpa using hany a ha

theorem fullReply_ttl (a : Asked) (dec : Decision) (h : dec.Valid a.question) :
    ∀ r ∈ (fullReply a dec).answer, r.ttl ≤ maxTtl := by
  cases dec with
  | data d ttl =>
    intro r hr
    simp only [fullReply] at hr
    rw [(RRData.records_fields d _ ttl r hr).2.2]
    exact h.2
  | alias target ttl d targetTtl =>
    intro r hr
    simp only [fullReply, List.mem_cons] at hr
    rcases hr with rfl | hr
    · exact h.2.2.1
    · rw [(RRData.records_fields d _ targetTtl r hr).2.2]
      exact h.2.2.2.1
  | nameError => simp [fullReply]
  | refused => simp [fullReply]
  | serverFailure => simp [fullReply]

/-- Every reply copies the query's ID, OPCODE and RD, sets QR, clears RA
and Z, and echoes the question (RFC 1035 section 4.1.1). -/
theorem fullReply_header (a : Asked) (dec : Decision) :
    (fullReply a dec).header.id = a.id ∧ (fullReply a dec).header.qr = true ∧
    (fullReply a dec).header.opcode = a.opcode ∧ (fullReply a dec).header.rd = a.rd ∧
    (fullReply a dec).header.ra = false ∧ (fullReply a dec).header.z = 0 ∧
    (fullReply a dec).question = [a.question] := by
  cases dec <;> simp [fullReply, replyHeader]

/-- Every answer record is owned by the question's name, in class IN, with
one TTL for the whole RRset (RFC 2181 section 5.2). -/
theorem fullReply_rrset (a : Asked) (d : RRData) (ttl : Nat) :
    ∀ r ∈ (fullReply a (.data d ttl)).answer,
      r.owner = a.question.name ∧ r.rrClass = classIN ∧ r.ttl = ttl :=
  RRData.records_fields d _ ttl

/-- A name error is sent with AA set (RFC 1035 section 4.1.1: "Meaningful
only for responses from an authoritative name server"). -/
theorem nameError_authoritative (a : Asked) :
    (fullReply a .nameError).header.aa = true ∧
    (fullReply a .nameError).header.rcode = rcodeNameError := by
  simp [fullReply, replyHeader]

/-- Every query the resolver sends is a standard query with QR, OPCODE, Z
and RCODE zero and one class IN question for the lookup (RFC 1035 sections
4.1.1 and 4.1.2). -/
theorem query_fields (l : Lookup) :
    (queryMessage l).header.qr = false ∧ (queryMessage l).header.opcode = 0 ∧
    (queryMessage l).header.z = 0 ∧ (queryMessage l).header.rcode = 0 ∧
    (queryMessage l).header.id = l.id ∧
    (queryMessage l).question = [⟨l.name, l.qtype, classIN⟩] := by
  simp [queryMessage]

/-- Liveness of a lookup, first half: at or after its deadline, every clock
step ends a waiting lookup with `timeout` and sends nothing. -/
theorem tick_after_deadline (cfg : ResolverConfig) (now : Nat) (l : Lookup)
    (s : Option Nat) (sent removed : List Endpoint) (o : Option Datagram)
    (s' : ResolverState)
    (h : ResolverTick cfg now (.waiting l s sent removed) o s') (late : l.deadline ≤ now) :
    o = none ∧ s' = .complete ⟨l, .failed .timeout⟩ := by
  cases h with
  | expire => exact ⟨rfl, rfl⟩
  | send _ _ _ hlt => omega
  | resend _ _ _ _ hlt => omega
  | hold hlt => omega

/-- Liveness of a lookup, second half: so does every arrival. -/
theorem receive_after_deadline (now : Nat) (d : Datagram) (l : Lookup)
    (s : Option Nat) (sent removed : List Endpoint) (s' : ResolverState)
    (h : ResolverReceive now d (.waiting l s sent removed) s') (late : l.deadline ≤ now) :
    s' = .complete ⟨l, .failed .timeout⟩ := by
  cases h with
  | late => rfl
  | accept _ _ _ hlt => omega
  | removeServer _ _ hlt => omega
  | ignore hlt => omega
  | otherPort hlt => omega

/-- The resolver's wake time is never after the lookup's deadline, so a
driver that steps at each wake time steps at the deadline at the latest,
and the lemmas above then end the lookup. -/
theorem wake_before_deadline (cfg : ResolverConfig) (l : Lookup) (s : Option Nat)
    (sent removed : List Endpoint) :
    ∃ t, resolverWake cfg (.waiting l s sent removed) = some t ∧ t ≤ l.deadline := by
  cases s with
  | none => exact ⟨0, rfl, Nat.zero_le _⟩
  | some t => exact ⟨_, rfl, Nat.min_le_left _ _⟩

/-- The resolver's wake time after a transmission is never later than the
time the next transmission is due, so a driver that steps at each wake
time steps the resolver when `tick_must_resend` applies. -/
theorem wake_before_resend (cfg : ResolverConfig) (l : Lookup) (t : Nat)
    (sent removed : List Endpoint) :
    resolverWake cfg (.waiting l (some t) sent removed) =
      some (min l.deadline (t + cfg.gap sent.length)) := rfl

/-- Retransmission is required (RFC 1035 section 4.2.1): a step at or after
`cfg.gap` past the last transmission, before the deadline, sends the query
again, to a server allowed by `Lookup.NextServer`. -/
theorem tick_must_resend (cfg : ResolverConfig) (now t : Nat) (l : Lookup)
    (sent removed : List Endpoint) (o : Option Datagram) (s' : ResolverState)
    (h : ResolverTick cfg now (.waiting l (some t) sent removed) o s')
    (early : now < l.deadline) (due : t + cfg.gap sent.length ≤ now) :
    ∃ e d, o = some d ∧ l.NextServer sent removed e ∧ QueryDatagram l e d ∧
      s' = .waiting l (some now) (e :: sent) removed := by
  cases h with
  | expire hle => omega
  | resend _ _ _ _ e d _ _ hn hq => exact ⟨e, d, rfl, hn, hq, rfl⟩
  | hold _ _ _ _ _ hlt => omega

/-- The first transmission's timeout is `firstInterval`: a step of a lookup
that has sent once, at least `firstInterval` after that transmission and
before the deadline, sends again. So every lookup whose deadline is more
than `firstInterval` after its first transmission, stepped at its wake
times, sends its query at least twice. -/
theorem first_retransmission_due (cfg : ResolverConfig) (now t : Nat) (l : Lookup)
    (e0 : Endpoint) (removed : List Endpoint) (o : Option Datagram) (s' : ResolverState)
    (h : ResolverTick cfg now (.waiting l (some t) [e0] removed) o s')
    (early : now < l.deadline) (due : t + cfg.firstInterval ≤ now) :
    ∃ e d, o = some d ∧ l.NextServer [e0] removed e ∧ QueryDatagram l e d ∧
      s' = .waiting l (some now) [e, e0] removed :=
  tick_must_resend cfg now t l [e0] removed o s' h early
    (by simpa [ResolverConfig.gap] using due)

/-- A transmission that is due at once is not optional: before the
deadline, a step of a lookup whose `lastSent` is `none` (no transmission
yet, or a server just removed with an immediate transmission chosen)
sends the query to a server allowed by `Lookup.NextServer`. -/
theorem tick_must_send (cfg : ResolverConfig) (now : Nat) (l : Lookup)
    (sent removed : List Endpoint) (o : Option Datagram) (s' : ResolverState)
    (h : ResolverTick cfg now (.waiting l none sent removed) o s')
    (early : now < l.deadline) :
    ∃ e d, o = some d ∧ l.NextServer sent removed e ∧ QueryDatagram l e d ∧
      s' = .waiting l (some now) (e :: sent) removed := by
  cases h with
  | expire hle => omega
  | send _ _ _ e d _ hn hq => exact ⟨e, d, rfl, hn, hq, rfl⟩

/-- Retransmission is never too aggressive (RFC 1035 section 4.2.1): a
transmission after an earlier one is at least `minInterval` after it. The
one exception is the immediate transmission RFC 1035 section 7.2 permits
after a server is removed, which starts from `lastSent = none` and so is
not a step from `some t`. -/
theorem resend_spacing (cfg : ResolverConfig) (now t : Nat) (l : Lookup)
    (sent removed : List Endpoint) (d : Datagram) (s' : ResolverState)
    (h : ResolverTick cfg now (.waiting l (some t) sent removed) (some d) s') :
    t + cfg.minInterval ≤ now := by
  cases h with
  | resend _ _ _ _ _ _ _ hmin _ _ => exact hmin

/-- With the recommended configuration, two transmissions are at least 2
seconds apart (RFC 1035 section 4.2.1: "the minimum retransmission
interval should be 2-5 seconds"). -/
theorem resend_spacing_recommended (cfg : ResolverConfig) (rec : cfg.Recommended)
    (now t : Nat) (l : Lookup) (sent removed : List Endpoint)
    (d : Datagram) (s' : ResolverState)
    (h : ResolverTick cfg now (.waiting l (some t) sent removed) (some d) s') :
    t + 2000 ≤ now := by
  have := resend_spacing cfg now t l sent removed d s' h
  have := rec.1
  omega

/-- Every transmission goes to a listed server that has not been removed
(RFC 1035 section 7.2: "remove it from SLIST") and that has not been sent
to in the current round (RFC 1035 section 4.2.1, section 7.2). -/
theorem send_other_server (cfg : ResolverConfig) (now : Nat) (l : Lookup) (s : Option Nat)
    (sent removed : List Endpoint) (d : Datagram) (s' : ResolverState)
    (h : ResolverTick cfg now (.waiting l s sent removed) (some d) s') :
    d.destination ∈ l.servers ∧ d.destination ∉ removed ∧
      d.destination ∉ l.round sent removed := by
  cases h with
  | send _ _ _ e _ _ hn hq => rw [hq.2.1]; exact hn
  | resend _ _ _ _ e _ _ _ hn hq => rw [hq.2.1]; exact hn

/-- A round never holds every server still in the list: each time the
last of them is sent to, the round starts again empty. -/
theorem round_not_full (live : List Endpoint) (hne : live ≠ []) (xs acc : List Endpoint)
    (h : live.all (· ∈ acc) = false) :
    live.all (· ∈ xs.foldl (roundStep live) acc) = false := by
  induction xs generalizing acc with
  | nil => exact h
  | cons x xs ih =>
    simp only [List.foldl_cons]
    apply ih
    unfold roundStep
    split
    · split
      · cases live with
        | nil => exact absurd rfl hne
        | cons y ys => simp
      · rename_i hc
        exact Bool.eq_false_iff.mpr hc
    · exact h

/-- A server for the next transmission always exists while a server is
still in the list: the round does not hold all of them. Every rule that
removes a server leaves one (`ResolverReceive.removeServer`), and a new
lookup has at least one server and none removed. With `send_possible`,
the transmission obligations can always be met. -/
theorem next_server_exists (l : Lookup) (sent removed : List Endpoint)
    (hlive : ∃ e ∈ l.servers, e ∉ removed) :
    ∃ e, l.NextServer sent removed e := by
  obtain ⟨e0, he0, hr0⟩ := hlive
  have hmem : e0 ∈ l.live removed := by
    simp [Lookup.live, List.mem_filter, he0, hr0]
  have hne : l.live removed ≠ [] := List.ne_nil_of_mem hmem
  have hfull := round_not_full (l.live removed) hne sent.reverse [] (by
    cases h : l.live removed with
    | nil => exact absurd h hne
    | cons y ys => simp)
  simp only [List.all_eq_false] at hfull
  obtain ⟨e, he, hnot⟩ := hfull
  simp only [Lookup.live, List.mem_filter] at he
  refine ⟨e, he.1, by simpa using he.2, ?_⟩
  simpa [Lookup.round, Lookup.live] using hnot

/-- Holding without a transmission is allowed only before the next
transmission is due, so a resolver that stays silent past it has no
step. -/
theorem hold_bounded (cfg : ResolverConfig) (now t : Nat) (l : Lookup)
    (sent removed : List Endpoint)
    (h : ResolverTick cfg now (.waiting l (some t) sent removed) none
      (.waiting l (some t) sent removed)) :
    now < t + cfg.gap sent.length := by
  cases h with
  | hold _ _ _ _ _ hlt => exact hlt

/-- An arrival that leaves the lookup waiting keeps a server in the list,
so `next_server_exists` applies after it. -/
theorem receive_keeps_server (now : Nat) (d : Datagram) (l : Lookup) (s s' : Option Nat)
    (sent removed sent' removed' : List Endpoint)
    (hlive : ∃ e ∈ l.servers, e ∉ removed)
    (h : ResolverReceive now d (.waiting l s sent removed) (.waiting l s' sent' removed')) :
    ∃ e ∈ l.servers, e ∉ removed' := by
  cases h with
  | removeServer _ _ _ _ _ _ _ _ _ _ _ _ hleft _ => exact hleft
  | ignore => exact hlive
  | otherPort => exact hlive

/-- A server error or a reply without an answer from a server that did not
recurse need not end the lookup: when another server is still in the
list, the resolver may remove the replying server and send to the next
one at once (RFC 1035 section 7.2). -/
theorem fault_may_skip (now : Nat) (d : Datagram) (l : Lookup) (s : Option Nat)
    (sent removed : List Endpoint) (msg : Message) (e : Endpoint)
    (early : now < l.deadline) (acc : Accepts l sent d msg) (fault : ServerFault l msg)
    (he : e ∈ sent) (ha : e.address = d.source.address)
    (left : ∃ e' ∈ l.servers, e' ∉ e :: removed) :
    ResolverReceive now d (.waiting l s sent removed) (.waiting l none sent (e :: removed)) :=
  .removeServer l s none sent removed msg e early acc fault he ha left (Or.inl rfl)

/-- A kept question is freed by its deadline: at or after it, a clock step
empties the slot. -/
theorem slot_expires (now h : Nat) (a : Asked) (shown : Bool) (o : Option Datagram)
    (x' : Slot) (step : SlotExpire now (.pending h a shown) o x') (late : a.deadline ≤ now) :
    x' = .empty := by
  cases step with
  | keep hlt => omega
  | drop => rfl
  | servFail => rfl

/-- The clock step keeps the number of slots. -/
theorem expire_length (now : Nat) (s s' : List Slot) (out : List Datagram)
    (h : AuthorityExpire now s out s') : s'.length = s.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ _ _ _ _ ih => simp [ih]

/-- Arrivals keep the number of slots. -/
theorem receive_length (cfg : AuthorityConfig) (now : Nat) (d : Datagram)
    (s s' : List Slot) (o : Option Datagram) (h : AuthorityReceive cfg now d s o s') :
    s'.length = s.length := by
  cases h <;> simp

/-- Announcing keeps the number of slots. -/
theorem announce_length (s s' : List Slot) (o : Option (Nat × Asked))
    (h : AuthorityAnnounce s o s') : s'.length = s.length := by
  cases h <;> simp

/-- Answering keeps the number of slots. -/
theorem answer_length (handle : Nat) (dec : Decision) (s s' : List Slot) (o : Option Datagram)
    (h : AuthorityAnswer handle dec s o s') : s'.length = s.length := by
  cases h <;> simp

/-- A kept question's deadline is the arrival time plus the hold time, so
the authority keeps a question no longer than `hold`. -/
theorem keep_deadline (cfg : AuthorityConfig) (now : Nat) (d : Datagram)
    (s s' : List Slot) (h : AuthorityReceive cfg now d s none s') (i handle : Nat)
    (a : Asked) (shown : Bool) (hi : s'[i]? = some (.pending handle a shown))
    (fresh : s[i]? = some .empty) : a.deadline = now + cfg.hold := by
  cases h with
  | elsewhere => simp [fresh] at hi
  | oversize => simp [fresh] at hi
  | noHeader => simp [fresh] at hi
  | response => simp [fresh] at hi
  | formatIgnored => simp [fresh] at hi
  | full => simp [fresh] at hi
  | truncatedIgnored => simp [fresh] at hi
  | keep m q j hd _ _ _ _ hj _ =>
    by_cases hij : j = i
    · subst hij
      have hlt : j < s.length := by
        cases hs : s[j]? with
        | none => simp [hs] at hj
        | some _ => exact (List.getElem?_eq_some_iff.mp hs).1
      simp [List.getElem?_set_self hlt] at hi
      obtain ⟨_, rfl, _⟩ := hi
      rfl
    · simp [hij, fresh] at hi

/-! ## The query obligation can always be met

An engine must send the query of every accepted lookup. The lemmas below
build an uncompressed encoding and show it decodes to the query and fits in
512 octets, so `ResolverTick` always has a step for an accepted lookup. -/

/-- A 16 bit field, most significant octet first (RFC 1035 section 2.3.2). -/
def be16 (v : Nat) : Bytes := [UInt8.ofNat (v / 256), UInt8.ofNat v]

/-- A name without compression (RFC 1035 section 3.1). -/
def encodeName : Name → Bytes
  | [] => [0]
  | l :: r => UInt8.ofNat l.length :: (l ++ encodeName r)

theorem u16At_append (pre post : Bytes) (v : Nat) (hv : v < 65536) :
    u16At (pre ++ (be16 v ++ post)) pre.length = some v := by
  have h1 : (pre ++ (be16 v ++ post))[pre.length]? = some (UInt8.ofNat (v / 256)) := by
    rw [List.getElem?_append_right (Nat.le_refl _)]
    simp [be16]
  have h2 : (pre ++ (be16 v ++ post))[pre.length + 1]? = some (UInt8.ofNat v) := by
    rw [List.getElem?_append_right (Nat.le_succ _)]
    simp [be16]
  simp only [u16At, h1, h2, UInt8.toNat_ofNat', Nat.reducePow, Option.some.injEq]
  omega

theorem encodeName_length (n : Name) : (encodeName n).length = n.wireLength := by
  induction n with
  | nil => simp [encodeName, Name.wireLength]
  | cons l r ih =>
    simp only [Name.wireLength] at ih
    simp only [encodeName, Name.wireLength, List.length_cons, List.length_append, ih,
      List.map_cons, List.sum_cons]
    omega

theorem nameAt_encode (n : Name) (hn : ∀ l ∈ n, ValidLabel l) (pre post : Bytes) :
    NameAt (pre ++ (encodeName n ++ post)) pre.length n
      (pre.length + (encodeName n).length) := by
  induction n generalizing pre with
  | nil =>
    have h0 : (pre ++ (encodeName [] ++ post))[pre.length]? = some 0 := by
      rw [List.getElem?_append_right (Nat.le_refl _)]
      simp [encodeName]
    have := NameAt.root (m := pre ++ (encodeName [] ++ post)) pre.length h0
    simpa [encodeName] using this
  | cons l r ih =>
    have hl := hn l (by simp)
    have hr : ∀ x ∈ r, ValidLabel x := fun x hx => hn x (by simp [hx])
    have hlen : (UInt8.ofNat l.length).toNat = l.length := by
      simp only [UInt8.toNat_ofNat']
      have := hl.2
      omega
    have hm : pre ++ (encodeName (l :: r) ++ post) =
        (pre ++ (UInt8.ofNat l.length :: l)) ++ (encodeName r ++ post) := by
      simp [encodeName]
    have hpos : (pre ++ (UInt8.ofNat l.length :: l)).length =
        pre.length + 1 + (UInt8.ofNat l.length).toNat := by
      simp only [List.length_append, List.length_cons, hlen]
      omega
    have key := ih hr (pre ++ (UInt8.ofNat l.length :: l))
    rw [hpos] at key
    have hfirst : ((pre ++ (UInt8.ofNat l.length :: l)) ++ (encodeName r ++ post))[pre.length]? =
        some (UInt8.ofNat l.length) := by
      rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _)]
      simp
    have hroom : pre.length + 1 + (UInt8.ofNat l.length).toNat ≤
        ((pre ++ (UInt8.ofNat l.length :: l)) ++ (encodeName r ++ post)).length := by
      rw [← hpos]
      simp only [List.length_append]
      omega
    have step := NameAt.label pre.length (UInt8.ofNat l.length) r _ hfirst
      (by rw [hlen]; exact hl.1) (by rw [hlen]; exact hl.2) hroom key
    rw [hlen] at step
    have hsplit : (pre ++ (UInt8.ofNat l.length :: l)) ++ (encodeName r ++ post) =
        (pre ++ [UInt8.ofNat l.length]) ++ (l ++ (encodeName r ++ post)) := by
      simp
    have hslice : slice ((pre ++ (UInt8.ofNat l.length :: l)) ++ (encodeName r ++ post))
        (pre.length + 1) l.length = l := by
      rw [hsplit, slice, List.drop_left' (by simp), List.take_left' rfl]
    rw [hslice] at step
    rw [hm]
    have hend : pre.length + 1 + l.length + (encodeName r).length =
        pre.length + (encodeName (l :: r)).length := by
      simp only [encodeName, List.length_cons, List.length_append]
      omega
    rw [hend] at step
    exact step

/-- The query's octets: header, then the question, nothing else. -/
def encodeQuery (l : Lookup) : Bytes :=
  be16 l.id ++ (be16 (queryMessage l).header.flags ++ (be16 1 ++ (be16 0 ++ (be16 0 ++
    (be16 0 ++ (encodeName l.name ++ (be16 l.qtype ++ (be16 classIN ++ []))))))))

theorem queryMessage_flags_lt (l : Lookup) : (queryMessage l).header.flags < 65536 := by
  unfold queryMessage Header.flags bit
  cases h : l.recursion <;> simp

/-- Every lookup the resolver accepts has a query of at most 512 octets
that decodes to its query message. -/
theorem query_encodable (l : Lookup) (hid : l.id < 65536) (hn : ValidName l.name)
    (ht : l.qtype < 65536) :
    UdpMessage (encodeQuery l) (queryMessage l) := by
  have hname := encodeName_length l.name
  have hwire := hn.2
  constructor
  · simp only [encodeQuery, be16, List.length_append, List.length_cons, List.length_nil, hname,
      udpLimit]
    omega
  · have hf := queryMessage_flags_lt l
    -- the header fields
    have h0 : u16At (encodeQuery l) 0 = some l.id := by
      simp [u16At, encodeQuery, be16] <;> omega
    have h2 : u16At (encodeQuery l) 2 = some (queryMessage l).header.flags := by
      simp [u16At, encodeQuery, be16] <;> omega
    have h4 : u16At (encodeQuery l) 4 = some 1 := by
      simp [u16At, encodeQuery, be16]
    have h6 : u16At (encodeQuery l) 6 = some 0 := by
      simp [u16At, encodeQuery, be16]
    have h8 : u16At (encodeQuery l) 8 = some 0 := by
      simp [u16At, encodeQuery, be16]
    have h10 : u16At (encodeQuery l) 10 = some 0 := by
      simp [u16At, encodeQuery, be16]
    -- the question
    let hdr : Bytes := be16 l.id ++ be16 (queryMessage l).header.flags ++ be16 1 ++ be16 0 ++
      be16 0 ++ be16 0
    have hhdr : hdr.length = 12 := by simp [hdr, be16]
    have hq : encodeQuery l = hdr ++ (encodeName l.name ++ (be16 l.qtype ++ (be16 classIN ++ []))) :=
      by simp [encodeQuery, hdr]
    have hnm := nameAt_encode l.name hn.1 hdr (be16 l.qtype ++ (be16 classIN ++ []))
    rw [← hq, hhdr] at hnm
    have hty : u16At (encodeQuery l) (12 + (encodeName l.name).length) = some l.qtype := by
      have := u16At_append (hdr ++ encodeName l.name) (be16 classIN ++ []) l.qtype ht
      rw [List.append_assoc, ← hq] at this
      simpa [hhdr] using this
    have hcl : u16At (encodeQuery l) (12 + (encodeName l.name).length + 2) = some classIN := by
      have := u16At_append (hdr ++ encodeName l.name ++ be16 l.qtype) [] classIN (by decide)
      rw [List.append_assoc, List.append_assoc, ← hq] at this
      simpa [hhdr, be16, Nat.add_assoc] using this
    have hend : (encodeQuery l).length = 12 + (encodeName l.name).length + 4 := by
      rw [hq]; simp [hhdr, be16]; omega
    refine ⟨⟨h0, h2, ?_⟩, 12 + (encodeName l.name).length + 4,
      (encodeQuery l).length, (encodeQuery l).length, ?_⟩
    · simp only [Header.Valid, queryMessage]
      exact ⟨hid, by decide, by decide, by decide⟩
    · simp only [queryMessage, List.length_cons, List.length_nil]
      refine ⟨h4, h6, h8, h10, ?_, ?_, ?_, ?_⟩
      · exact QuestionsAt.cons 0 12 l.name _ l.qtype classIN [] _ ⟨hnm, hn⟩ hty hcl
          (QuestionsAt.nil _)
      · rw [hend]; exact RecordsAt.nil _
      · exact RecordsAt.nil _
      · exact RecordsAt.nil _

/-- So a step of a lookup that has not sent its query always exists. -/
theorem send_possible (cfg : ResolverConfig) (now : Nat) (l : Lookup) (hl : l.WellTyped)
    (hn : ValidName l.name) (ht : l.TypeOk) (early : now < l.deadline) :
    ∃ e d, ResolverTick cfg now (.waiting l none [] []) (some d)
      (.waiting l (some now) [e] []) := by
  have hq : l.qtype < 65536 := by
    rcases ht with h | h | h <;> simp [h, typeA, typeAAAA, typePTR]
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil l.servers hl.2.2.1
  exact ⟨e, ⟨l.client, e, encodeQuery l⟩,
    .send l [] [] e _ early ⟨he, by simp, by simp [Lookup.round]⟩
      ⟨rfl, rfl, query_encodable l hl.1 hn hq⟩⟩

end DnsSpec
