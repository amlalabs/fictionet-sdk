/-!
# DHCP for IPv4: the specification

Written from RFC 2131 (Dynamic Host Configuration Protocol) and RFC 2132
(DHCP Options and BOOTP Vendor Extensions) alone, independent of any
implementation. Each definition cites the section it comes from.

## What the spec states

* Part 1, the wire format (RFC 2131 §2, §3, §4.1; RFC 2132 §2 to §9).
  `decode` is the reading the RFCs give a datagram: the fixed header, the
  magic cookie, the option scan of the 'options' field, the 'option
  overload' extension into 'file' and then 'sname', the concatenation of
  repeated options, and the meaning of every header field. Each input
  falls in exactly one of three classes:
  - `Conforms b m`: `b` obeys every format MUST, and it means `m`. A
    decoder MUST accept it as `m`; an encoder of `m` MUST produce such a
    `b`.
  - readable with deviations: `b` breaks a rule the RFCs put on the sender
    (missing 'end', length octet against the option's definition, value
    out of its legal range, repeated option, ...), but the RFCs still give
    it one meaning. A decoder MAY reject it, naming one of the broken
    rules, or accept it, and then only with that meaning.
  - unreadable: the RFCs give it no meaning (too short, bad cookie, an
    option running past its field, no valid 'DHCP message type', ...).
    A decoder MUST reject it, naming a rule it actually breaks.
  `DecoderCorrect` and `EncoderCorrect` state these contracts.
  Every option of RFC 2132 has its length rule and its value rule
  (`Kind`), and a typed value (`Value`).
* Part 2, what each message type must carry: RFC 2131 Table 3 (server),
  Table 4 and Table 5 (client), and the MUSTs of §3, §4.1, §4.3 and §4.4
  on header fields, as allowed sets (`ClientSendMust`, `ServerSendMust`),
  with the SHOULDs kept apart (`ClientSendShould`, `ServerSendShould`).
  Rules across a client's messages ('client identifier' and 'parameter
  request list' kept the same) are `ClientSessionMust`.
* Part 3, where messages go: IP and UDP destinations of client and server
  messages (§4.1, §4.3.2, §4.3.5, §4.4.4).
* Part 4, behavior: the server's response and binding updates per request
  (§3.1, §3.2, §4.3), and the client state machine of Figure 5 (§3.1,
  §3.2, §4.4), with T1, T2 and lease rules (§3.3, §4.4.5) and the
  retransmission recommendations (§4.1).

## Readings where the RFC text is loose or self-contradictory

* Repeated options (§4.1): the sender rule is "Options may appear only
  once, unless otherwise specified" and the receiver rule is "The client
  concatenates the values of multiple instances". `decode` concatenates
  the instances in interpretation order (options field, then 'file', then
  'sname', §4.1) and judges the joined value; a repeat is a `duplicate`
  deviation (RFC 2132 defines no option that may repeat).
* Length rules in RFC 2132 constrain each length octet, so they are
  checked per instance (`instanceShape`); value rules are checked on the
  joined value (`badValue`).
* Table 5 marks 'options' "(unused)" for DHCPDECLINE and DHCPRELEASE but
  then lists options those messages MUST carry; the option table wins.
  Likewise 'sname'/'file' "(unused)" there versus "Use 'file'/'sname'
  fields: MAY": the option table wins.
* §3.5 and §4.4.1 say a 'parameter request list' sent in DHCPDISCOVER
  MUST be in "all subsequent messages", while Table 5 forbids it in
  DHCPDECLINE and DHCPRELEASE. The rule is applied to the messages that
  may carry it (DHCPDISCOVER, DHCPREQUEST, DHCPINFORM).
* §4.3.2 says a server MUST set the broadcast bit in a DHCPNAK to an
  INIT-REBOOT request that came through a relay; Table 3 says 'flags' is
  copied. The §4.3.2 rule overrides the copy for that case only.
* DHCPACK to DHCPINFORM through a relay: §4.1 says send to the relay,
  §4.3.5 says send directly to 'ciaddr'. Both are allowed.
* Table 3 gives server 'htype' and 'hlen' only as "(From 'Assigned
  Numbers' RFC)" and "(Hardware address length in octets)", and DHCPNAK
  'sname'/'file' as "(unused)", with no value: they are left free (the
  NAK may not overload them, Table 3 options row).
* 'parameter request list' (RFC 2132 §9.8): "each octet is a valid DHCP
  option code". Read as a code from 1 to 254 (0 and 255 are pad and end,
  not parameters).
* Maximum DHCP message size (RFC 2132 §9.10) bounds the length of the
  DHCP message (Figure 1, from 'op' to the end of 'options').
* An infinite lease (0xffffffff, §3.3) may come with no T1 and T2 at all;
  otherwise T1 < T2 < expiry (§4.4.5).
* 'hlen' greater than 16 cannot describe an address held in the 16-octet
  'chaddr' (Figure 1), so such a datagram has no reading.
* 'sname' and 'file' not used for options are "null terminated" strings
  (Table 1); a field with no NUL is read as all its octets, with the
  deviation `textUnterminated`.

## Left out, and why

* BOOTP clients and servers (RFC 951, RFC 1542, RFC 1534): a datagram
  without the magic cookie or without a 'DHCP message type' option is not
  a DHCP message (RFC 2131 §3); serving BOOTP is the subject of RFC 1534.
* BOOTP relay agent behavior ('hops', 'giaddr' handling inside the relay):
  specified in RFC 1542, not in RFC 2131 or RFC 2132. The server-side
  handling of 'giaddr' is in scope and stated.
* The inside of option 43 (encapsulated vendor-specific options, RFC 2132
  §8.4): only SHOULD-level syntax, and its codes are vendor-defined; the
  option is carried as opaque octets.
* Character-set rules delegated to other documents: host name and NetBIOS
  scope (RFC 1035, RFC 1001/1002), legal broadcast addresses (RFC 1122
  §3.2.1.3), the Host Requirements default values a server returns
  (RFC 1122, RFC 1123). The server's resolved value of each parameter is
  an input (`param`) instead.
* Options defined after RFC 2132 (codes 77 to 127 not assigned there):
  carried as raw octets without length or value rules.
* Rules that cannot be judged from messages: uniqueness of 'xid' and
  'client identifier' across clients (§4.1, §4.2), choosing a 'server
  identifier' "reachable from the client" (§4.1), ICMP and ARP probing
  (§2.2, §3.1), notifying users and administrators. Address and lease
  choice policy (§4.3.1) is given only as the allowed set; the RFC leaves
  it to the server.
* Wall-clock jitter of retransmission is stated as a recommendation on
  each delay (`BackoffShould`), not as a probability law.
-/

namespace Dhcp

/-! ## Part 0: octets and numbers -/

abbrev Bytes := List UInt8

/-- An IPv4 address, as the 32-bit big-endian number on the wire. -/
abbrev IPv4 := UInt32

/-- RFC 2132 §2: "All multi-octet quantities are in network byte-order." -/
def be16 (a b : UInt8) : UInt16 := UInt16.ofNat (a.toNat * 256 + b.toNat)

def be32 (a b c d : UInt8) : UInt32 :=
  UInt32.ofNat (((a.toNat * 256 + b.toNat) * 256 + c.toNat) * 256 + d.toNat)

/-- Octets `off .. off+len-1` of `b`. -/
def slice (b : Bytes) (off len : Nat) : Bytes := (b.drop off).take len

def byteAt (b : Bytes) (i : Nat) : UInt8 := b.getD i 0

def word32 (b : Bytes) (off : Nat) : UInt32 :=
  be32 (byteAt b off) (byteAt b (off + 1)) (byteAt b (off + 2)) (byteAt b (off + 3))

/-- Consecutive 4-octet addresses; used only on lengths that are multiples of 4. -/
def addrsOf : Bytes → List IPv4
  | a :: b :: c :: d :: rest => be32 a b c d :: addrsOf rest
  | _ => []

def pairsOf : List IPv4 → List (IPv4 × IPv4)
  | x :: y :: rest => (x, y) :: pairsOf rest
  | _ => []

def u16sOf : Bytes → List UInt16
  | a :: b :: rest => be16 a b :: u16sOf rest
  | _ => []

/-- RFC 2132 §2: NVT ASCII receivers "MUST be prepared to delete trailing
nulls if they exist" and "MUST NOT require that a trailing null be
included". -/
def stripTrailingNul (s : Bytes) : Bytes := ((s.reverse).dropWhile (· == 0)).reverse

def sortedNondecreasing : List UInt16 → Bool
  | x :: y :: rest => x.toNat ≤ y.toNat && sortedNondecreasing (y :: rest)
  | _ => true

/-! ## Part 1: the wire format -/

/-- RFC 2131 Table 1, 'op': 1 = BOOTREQUEST, 2 = BOOTREPLY. -/
inductive Op
  | bootRequest
  | bootReply
  deriving DecidableEq, Repr

/-- RFC 2132 §9.6 values 1 to 8. -/
inductive MessageType
  | discover | offer | request | decline | ack | nak | release | inform
  deriving DecidableEq, Repr

def MessageType.code : MessageType → UInt8
  | .discover => 1 | .offer => 2 | .request => 3 | .decline => 4
  | .ack => 5 | .nak => 6 | .release => 7 | .inform => 8

def MessageType.ofCode (n : Nat) : Option MessageType :=
  match n with
  | 1 => some .discover | 2 => some .offer | 3 => some .request | 4 => some .decline
  | 5 => some .ack | 6 => some .nak | 7 => some .release | 8 => some .inform
  | _ => none

/-- RFC 2132 §9.3: 1 = 'file' holds options, 2 = 'sname', 3 = both. -/
inductive Overload
  | file | sname | both
  deriving DecidableEq, Repr

def Overload.usesFile : Overload → Bool
  | .file | .both => true
  | .sname => false

def Overload.usesSname : Overload → Bool
  | .sname | .both => true
  | .file => false

/-- RFC 2132 §8.7: B-node, P-node, M-node, H-node. -/
inductive NodeType
  | b | p | m | h
  deriving DecidableEq, Repr

/-- RFC 2131 §3.3: times are seconds; 0xffffffff is "infinity". -/
inductive Duration
  | seconds (n : Nat)
  | infinity
  deriving DecidableEq, Repr

def Duration.ofWord (w : UInt32) : Duration :=
  if w = 0xFFFFFFFF then .infinity else .seconds w.toNat

/-- The typed value of an option. -/
inductive Value
  | addr (a : IPv4)
  | addrs (l : List IPv4)
  | addrPairs (l : List (IPv4 × IPv4))
  | i32 (n : Int)
  | u32 (n : UInt32)
  | u16 (n : UInt16)
  | u8 (n : UInt8)
  | flag (on : Bool)
  | text (s : Bytes)
  | opaque (s : Bytes)
  | u16s (l : List UInt16)
  | duration (d : Duration)
  | messageType (t : MessageType)
  | overload (o : Overload)
  | nodeType (t : NodeType)
  | clientId (type : UInt8) (id : Bytes)
  | codes (l : List UInt8)
  deriving DecidableEq, Repr

/-- The length rule and value rule of an option (RFC 2132 §3 to §9). -/
inductive Kind
  /-- Exactly one address: length 4. -/
  | addr
  /-- A list of addresses: length a multiple of 4 and at least `min`. -/
  | addrs (min : Nat)
  /-- §4.3 policy filter: address/mask pairs, length ≥ 8 and a multiple of 8. -/
  | addrMaskPairs
  /-- §5.8 static routes: destination/router pairs, length ≥ 8 and a
  multiple of 8; "The default route (0.0.0.0) is an illegal destination". -/
  | staticRoutes
  /-- §3.4: two's complement 32-bit integer, length 4. -/
  | i32
  /-- 32-bit unsigned integer, length 4. -/
  | u32
  /-- §9.2, §9.11, §9.12 with RFC 2131 §3.3: seconds, 0xffffffff = infinity. -/
  | duration
  /-- 16-bit unsigned integer, length 2, value at least `lo`. -/
  | u16Min (lo : Nat)
  /-- One octet, value at least `lo`. -/
  | u8Min (lo : Nat)
  /-- One octet, "A value of 0 means ..., and a value of 1 means ...". -/
  | flag
  /-- A string, minimum length 1; `nvt` when the RFC says NVT ASCII. -/
  | text (nvt : Bool)
  /-- Opaque octets, length at least `min`. -/
  | opaque (min : Nat)
  /-- §4.7: 16-bit sizes, length ≥ 2 and a multiple of 2, "ordered from
  smallest to largest", none smaller than 68. -/
  | plateau
  | messageType
  | overload
  | nodeType
  /-- §9.14: type octet then identifier, minimum length 2. -/
  | clientId
  /-- §9.8: option codes, minimum length 1. -/
  | codes
  deriving DecidableEq, Repr

/-- The rule of each option code defined in RFC 2132. Codes 0 (pad) and 255
(end) are not tag-length-value options (§2). Codes 128 to 254 are
site-specific (§2): opaque, no length rule. Codes RFC 2132 does not define
have no rule. -/
def kindOf (c : UInt8) : Option Kind :=
  match c.toNat with
  | 1 => some .addr                        -- §3.3 subnet mask
  | 2 => some .i32                         -- §3.4 time offset
  | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => some (.addrs 4)  -- §3.5 to §3.13
  | 12 => some (.text false)               -- §3.14 host name
  | 13 => some (.u16Min 0)                 -- §3.15 boot file size
  | 14 => some (.text true)                -- §3.16 merit dump file
  | 15 => some (.text false)               -- §3.17 domain name
  | 16 => some .addr                       -- §3.18 swap server
  | 17 => some (.text true)                -- §3.19 root path
  | 18 => some (.text false)               -- §3.20 extensions path
  | 19 | 20 => some .flag                  -- §4.1, §4.2
  | 21 => some .addrMaskPairs              -- §4.3 policy filter
  | 22 => some (.u16Min 576)               -- §4.4 max datagram reassembly size
  | 23 => some (.u8Min 1)                  -- §4.5 default IP TTL, 1 to 255
  | 24 => some .u32                        -- §4.6 path MTU aging timeout
  | 25 => some .plateau                    -- §4.7 path MTU plateau table
  | 26 => some (.u16Min 68)                -- §5.1 interface MTU
  | 27 => some .flag                       -- §5.2 all subnets are local
  | 28 => some .addr                       -- §5.3 broadcast address
  | 29 | 30 | 31 => some .flag             -- §5.4 to §5.6
  | 32 => some .addr                       -- §5.7 router solicitation address
  | 33 => some .staticRoutes               -- §5.8 static route
  | 34 => some .flag                       -- §6.1 trailer encapsulation
  | 35 => some .u32                        -- §6.2 ARP cache timeout
  | 36 => some .flag                       -- §6.3 ethernet encapsulation
  | 37 => some (.u8Min 1)                  -- §7.1 TCP default TTL
  | 38 => some .u32                        -- §7.2 TCP keepalive interval
  | 39 => some .flag                       -- §7.3 TCP keepalive garbage
  | 40 => some (.text true)                -- §8.1 NIS domain
  | 41 | 42 => some (.addrs 4)             -- §8.2 NIS servers, §8.3 NTP servers
  | 43 => some (.opaque 1)                 -- §8.4 vendor specific information
  | 44 | 45 => some (.addrs 4)             -- §8.5, §8.6 NetBIOS NBNS, NBDD
  | 46 => some .nodeType                   -- §8.7 NetBIOS node type
  | 47 => some (.text false)               -- §8.8 NetBIOS scope
  | 48 | 49 => some (.addrs 4)             -- §8.9, §8.10 X font, X display manager
  | 50 => some .addr                       -- §9.1 requested IP address
  | 51 => some .duration                   -- §9.2 IP address lease time
  | 52 => some .overload                   -- §9.3 option overload
  | 53 => some .messageType                -- §9.6 DHCP message type
  | 54 => some .addr                       -- §9.7 server identifier
  | 55 => some .codes                      -- §9.8 parameter request list
  | 56 => some (.text true)                -- §9.9 message
  | 57 => some (.u16Min 576)               -- §9.10 maximum DHCP message size
  | 58 | 59 => some .duration              -- §9.11 T1, §9.12 T2
  | 60 => some (.opaque 1)                 -- §9.13 vendor class identifier
  | 61 => some .clientId                   -- §9.14 client identifier
  | 64 => some (.text true)                -- §8.11 NIS+ domain
  | 65 => some (.addrs 4)                  -- §8.12 NIS+ servers
  | 66 => some (.text false)               -- §9.4 TFTP server name
  | 67 => some (.text false)               -- §9.5 bootfile name
  | 68 => some (.addrs 0)                  -- §8.13 mobile IP home agent, min 0
  | 69 | 70 | 71 | 72 | 73 | 74 | 75 | 76 => some (.addrs 4)  -- §8.14 to §8.21
  | n => if 128 ≤ n ∧ n ≤ 254 then some (.opaque 0) else none

/-- The length rule on one length octet (RFC 2132 §3 to §9). -/
def Kind.lengthOk : Kind → Nat → Bool
  | .addr, n => n == 4
  | .addrs m, n => m ≤ n && n % 4 == 0
  | .addrMaskPairs, n => 8 ≤ n && n % 8 == 0
  | .staticRoutes, n => 8 ≤ n && n % 8 == 0
  | .i32, n => n == 4
  | .u32, n => n == 4
  | .duration, n => n == 4
  | .u16Min _, n => n == 2
  | .u8Min _, n => n == 1
  | .flag, n => n == 1
  | .text _, n => 1 ≤ n
  | .opaque m, n => m ≤ n
  | .plateau, n => 2 ≤ n && n % 2 == 0
  | .messageType, n => n == 1
  | .overload, n => n == 1
  | .nodeType, n => n == 1
  | .clientId, n => 2 ≤ n
  | .codes, n => 1 ≤ n

/-- The typed value of a (joined) option value, or `none` if it breaks the
option's length rule or value rule. -/
def Kind.decode (k : Kind) (v : Bytes) : Option Value :=
  if !(k.lengthOk v.length) then none else
  match k with
  | .addr => some (.addr (word32 v 0))
  | .addrs _ => some (.addrs (addrsOf v))
  | .addrMaskPairs => some (.addrPairs (pairsOf (addrsOf v)))
  | .staticRoutes =>
    let ps := pairsOf (addrsOf v)
    if ps.all (fun p => p.1 != 0) then some (.addrPairs ps) else none
  | .i32 =>
    let w := (word32 v 0).toNat
    some (.i32 (if w < 2 ^ 31 then (w : Int) else (w : Int) - 2 ^ 32))
  | .u32 => some (.u32 (word32 v 0))
  | .duration => some (.duration (Duration.ofWord (word32 v 0)))
  | .u16Min lo =>
    let x := be16 (byteAt v 0) (byteAt v 1)
    if lo ≤ x.toNat then some (.u16 x) else none
  | .u8Min lo =>
    let x := byteAt v 0
    if lo ≤ x.toNat then some (.u8 x) else none
  | .flag =>
    match (byteAt v 0).toNat with
    | 0 => some (.flag false)
    | 1 => some (.flag true)
    | _ => none
  | .text nvt =>
    if nvt && !(v.all (fun x => x.toNat < 128)) then none
    else some (.text (stripTrailingNul v))
  | .opaque _ => some (.opaque v)
  | .plateau =>
    let l := u16sOf v
    if l.all (fun x => 68 ≤ x.toNat) && sortedNondecreasing l then some (.u16s l) else none
  | .messageType => (MessageType.ofCode (byteAt v 0).toNat).map Value.messageType
  | .overload =>
    match (byteAt v 0).toNat with
    | 1 => some (.overload .file)
    | 2 => some (.overload .sname)
    | 3 => some (.overload .both)
    | _ => none
  | .nodeType =>
    match (byteAt v 0).toNat with
    | 1 => some (.nodeType .b)
    | 2 => some (.nodeType .p)
    | 4 => some (.nodeType .m)
    | 8 => some (.nodeType .h)
    | _ => none
  | .clientId => some (.clientId (byteAt v 0) (v.drop 1))
  | .codes =>
    if v.all (fun x => 1 ≤ x.toNat && x.toNat ≤ 254) then some (.codes v) else none

/-! ### Scanning an option area

RFC 2132 §2, §3.1, §3.2: pad (0) and end (255) are single octets; every
other option is tag, length octet, then that many data octets. RFC 2131
§4.1: "Any individual option in the 'options', 'sname' and 'file' fields
MUST be entirely contained in that field." -/

inductive ScanStop
  /-- An 'end' option was found; the octets after it. -/
  | ended (rest : Bytes)
  /-- The area ran out with no 'end' option. -/
  | unterminated
  /-- An option ran past the end of its area: no reading exists. -/
  | overrun
  deriving DecidableEq, Repr

structure ScanResult where
  /-- The options found, in order, pads dropped: (code, data). -/
  insts : List (UInt8 × Bytes)
  stop : ScanStop

def scan (b : Bytes) : ScanResult :=
  match b with
  | [] => ⟨[], .unterminated⟩
  | c :: rest =>
    if c = 0 then scan rest
    else if c = 255 then ⟨[], .ended rest⟩
    else
      match rest with
      | [] => ⟨[], .overrun⟩
      | l :: data =>
        if l.toNat ≤ data.length then
          let r := scan (data.drop l.toNat)
          ⟨(c, data.take l.toNat) :: r.insts, r.stop⟩
        else ⟨[], .overrun⟩
termination_by b.length
decreasing_by
  all_goals simp_wf
  all_goals (try simp [List.length_drop])
  all_goals omega

/-- RFC 2131 §4.1: "The client concatenates the values of multiple instances
of the same option into a single parameter list". The joined value of each
code, `none` if absent. -/
def collect (insts : List (UInt8 × Bytes)) (c : UInt8) : Option Bytes :=
  match insts.filter (fun p => p.1 == c) with
  | [] => none
  | l => some (l.foldr (fun p acc => p.2 ++ acc) [])

/-! ### The decoded message -/

/-- Which option area. -/
inductive Area
  | options | file | sname
  deriving DecidableEq, Repr

/-- What the 'sname' or 'file' header field means. -/
inductive FieldContent
  /-- Not overloaded: the "null terminated string" (RFC 2131 Table 1), i.e.
  the octets before the first NUL (all octets if there is none). -/
  | text (s : Bytes)
  /-- Overloaded (RFC 2132 §9.3): the field held options, which are part of
  `Message.opts`. -/
  | options
  deriving DecidableEq, Repr

/-- The meaning of a DHCP message: every header field (RFC 2131 Figure 1,
Table 1, Figure 2) and the joined value of every option. -/
structure Message where
  op : Op
  htype : UInt8
  /-- At most 16. -/
  hlen : UInt8
  hops : UInt8
  xid : UInt32
  secs : UInt16
  /-- Figure 2: the leftmost bit of 'flags'. -/
  broadcast : Bool
  /-- Figure 2: the other 15 bits of 'flags' (MBZ), as a number below 2^15. -/
  reservedFlags : UInt16
  ciaddr : IPv4
  yiaddr : IPv4
  siaddr : IPv4
  giaddr : IPv4
  /-- All 16 octets of 'chaddr'. -/
  chaddr : Bytes
  sname : FieldContent
  file : FieldContent
  /-- The joined value of each option code, in the order of interpretation
  (options field, then 'file', then 'sname'). Never defined at 0 or 255. -/
  opts : UInt8 → Option Bytes

/-- The client hardware address: the first 'hlen' octets of 'chaddr'. -/
def Message.hwAddr (m : Message) : Bytes := m.chaddr.take m.hlen.toNat

def Message.has (m : Message) (c : UInt8) : Bool := (m.opts c).isSome

/-- The typed value of option `c`, if present and valid. -/
def Message.value (m : Message) (c : UInt8) : Option Value :=
  match m.opts c, kindOf c with
  | some v, some k => k.decode v
  | _, _ => none

def Message.msgType (m : Message) : Option MessageType :=
  match m.value 53 with
  | some (.messageType t) => some t
  | _ => none

def Message.addrOpt (m : Message) (c : UInt8) : Option IPv4 :=
  match m.value c with
  | some (.addr a) => some a
  | _ => none

def Message.durationOpt (m : Message) (c : UInt8) : Option Duration :=
  match m.value c with
  | some (.duration d) => some d
  | _ => none

def Message.u16Opt (m : Message) (c : UInt8) : Option UInt16 :=
  match m.value c with
  | some (.u16 x) => some x
  | _ => none

/-- RFC 2132 §9.8: the requested codes. -/
def Message.prl (m : Message) : Option (List UInt8) :=
  match m.value 55 with
  | some (.codes l) => some l
  | _ => none

/-- RFC 2132 §9.7. -/
def Message.serverId (m : Message) : Option IPv4 := m.addrOpt 54

/-- RFC 2132 §9.1. -/
def Message.requestedIp (m : Message) : Option IPv4 := m.addrOpt 50

/-! ### Reject reasons and deviations -/

/-- Inputs the RFCs give no reading. -/
inductive Reject
  /-- Shorter than the 236-octet fixed header plus the 4-octet magic cookie
  (RFC 2131 Figure 1, §3). -/
  | tooShort
  /-- 'op' is neither 1 nor 2 (Table 1). -/
  | badOp
  /-- 'hlen' > 16: the address cannot be in 'chaddr' (Figure 1). -/
  | badHlen
  /-- The options field does not begin with 99, 130, 83, 99 (§3). -/
  | badCookie
  /-- An option runs past the end of the options field (§4.1). -/
  | optionsOverrun
  /-- Option 52 in the options field is not one octet of value 1, 2 or 3
  (RFC 2132 §9.3), so it is unknown which fields hold options. -/
  | badOverload
  /-- An option runs past the end of an overloaded 'file' field (§4.1). -/
  | fileOverrun
  /-- An option runs past the end of an overloaded 'sname' field (§4.1). -/
  | snameOverrun
  /-- Option 52 inside 'file' or 'sname': §4.1 "the 'option overload'
  option MUST appear in the 'options' field", which "MUST be interpreted
  first, so that any 'option overload' options may be interpreted". -/
  | overloadOutsideOptions
  /-- No option 53: §3, it "must be included in every DHCP message". -/
  | noMessageType
  /-- Option 53 is not one octet of value 1 to 8 (RFC 2132 §9.6). -/
  | badMessageType
  deriving DecidableEq, Repr

/-- Sender rules a readable input breaks. (The MBZ bits of 'flags' are not
one: "They MUST be set to zero by clients and ignored by servers and relay
agents" (RFC 2131 §2), so a receiver may not reject on them; the client
rule is in `ClientSendMust`.) -/
inductive Deviation
  /-- An area with no 'end' option: "The last option must always be the
  'end' option" (§4.1); overloaded fields "MUST be terminated by an 'end'
  option" (§4.1). -/
  | unterminated (a : Area)
  /-- Octets other than pad after 'end' in an overloaded field: it "MUST be
  followed by 'pad' options to fill the remainder of the field" (§4.1). -/
  | trailing (a : Area)
  /-- 'sname' or 'file' used as a string, with no NUL (Table 1). -/
  | textUnterminated (a : Area)
  /-- One instance's length octet breaks the option's length rule
  (RFC 2132 §3 to §9). -/
  | instanceShape (code : UInt8)
  /-- The joined value breaks the option's length or value rule. -/
  | badValue (code : UInt8)
  /-- The option appears more than once: "Options may appear only once,
  unless otherwise specified in the options document" (§4.1). -/
  | duplicate (code : UInt8)
  deriving DecidableEq, Repr

/-- RFC 2131 §3: the magic cookie. -/
def cookie : Bytes := [99, 130, 83, 99]

/-- The fixed header is 236 octets; the options field starts at 236. -/
def optionsOffset : Nat := 236
def snameOffset : Nat := 44
def fileOffset : Nat := 108

def overloadOf (insts : List (UInt8 × Bytes)) : Except Unit (Option Overload) :=
  match collect insts 52 with
  | none => .ok none
  | some v =>
    match Kind.overload.decode v with
    | some (.overload o) => .ok (some o)
    | _ => .error ()

def usesFile (o : Option Overload) : Bool := (o.map Overload.usesFile).getD false
def usesSname (o : Option Overload) : Bool := (o.map Overload.usesSname).getD false

structure AreaScan where
  insts : List (UInt8 × Bytes)
  devs : List Deviation

/-- An overloaded 'file' or 'sname' field (RFC 2131 §4.1): options "MUST
begin with the first octet of the field, MUST be terminated by an 'end'
option, and MUST be followed by 'pad' options". -/
def scanOverloaded (a : Area) (overrun : Reject) (bytes : Bytes) : Except Reject AreaScan :=
  let r := scan bytes
  match r.stop with
  | .overrun => .error overrun
  | .unterminated => .ok ⟨r.insts, [.unterminated a]⟩
  | .ended rest => .ok ⟨r.insts, if rest.all (· == 0) then [] else [.trailing a]⟩

def textField (a : Area) (raw : Bytes) : FieldContent × List Deviation :=
  (.text (raw.takeWhile (· != 0)), if raw.any (· == 0) then [] else [.textUnterminated a])

/-- All option codes that can carry a value (1 to 254). -/
def allCodes : List UInt8 := (List.range 254).map (fun i => UInt8.ofNat (i + 1))

/-- The option-level deviations of an instance list (RFC 2132 §3 to §9,
RFC 2131 §4.1). -/
def optionDeviations (insts : List (UInt8 × Bytes)) : List Deviation :=
  (insts.filterMap fun p =>
      match kindOf p.1 with
      | some k => if k.lengthOk p.2.length then none else some (Deviation.instanceShape p.1)
      | none => none) ++
  (allCodes.filterMap fun c =>
      match collect insts c, kindOf c with
      | some v, some k => if (k.decode v).isSome then none else some (Deviation.badValue c)
      | _, _ => none) ++
  (allCodes.filterMap fun c =>
      if 1 < (insts.filter (fun p => p.1 == c)).length then some (Deviation.duplicate c) else none)

/-- The reading of a datagram. -/
structure Reading where
  msg : Message
  /-- Every option instance, in interpretation order (needed for order rules). -/
  instances : List (UInt8 × Bytes)
  deviations : List Deviation

/-- The reading RFC 2131 and RFC 2132 give a DHCP message `b` (the UDP
payload). -/
def decode (b : Bytes) : Except Reject Reading := do
  if b.length < optionsOffset + 4 then throw .tooShort
  let op ← match (byteAt b 0).toNat with
    | 1 => pure Op.bootRequest
    | 2 => pure Op.bootReply
    | _ => throw Reject.badOp
  let hlen := byteAt b 2
  if 16 < hlen.toNat then throw .badHlen
  if slice b optionsOffset 4 ≠ cookie then throw .badCookie
  let os := scan (b.drop (optionsOffset + 4))
  let optDevs ← match os.stop with
    | .overrun => throw Reject.optionsOverrun
    | .unterminated => pure [Deviation.unterminated .options]
    -- RFC 2132 §3.2: octets after 'end' are not valid information; they
    -- "should be filled with pad options" (a SHOULD only).
    | .ended _ => pure []
  let ov ← match overloadOf os.insts with
    | .ok o => pure o
    | .error _ => throw Reject.badOverload
  let fileRaw := slice b fileOffset 128
  let snameRaw := slice b snameOffset 64
  -- §4.1: 'file' is interpreted next, then 'sname'.
  let fs ← if usesFile ov then scanOverloaded .file .fileOverrun fileRaw
    else pure ⟨[], []⟩
  let ss ← if usesSname ov then scanOverloaded .sname .snameOverrun snameRaw
    else pure ⟨[], []⟩
  if (fs.insts ++ ss.insts).any (fun p => p.1 == 52) then throw .overloadOutsideOptions
  let insts := os.insts ++ fs.insts ++ ss.insts
  let opts := collect insts
  match opts 53 with
  | none => throw .noMessageType
  | some v => if (Kind.messageType.decode v).isNone then throw .badMessageType
  let flagsHi := byteAt b 10
  let broadcast := decide (128 ≤ flagsHi.toNat)
  let reserved := UInt16.ofNat ((flagsHi.toNat % 128) * 256 + (byteAt b 11).toNat)
  let (fileC, fileDevs) :=
    if usesFile ov then (FieldContent.options, []) else textField .file fileRaw
  let (snameC, snameDevs) :=
    if usesSname ov then (FieldContent.options, []) else textField .sname snameRaw
  pure {
    msg := {
      op := op
      htype := byteAt b 1
      hlen := hlen
      hops := byteAt b 3
      xid := word32 b 4
      secs := be16 (byteAt b 8) (byteAt b 9)
      broadcast := broadcast
      reservedFlags := reserved
      ciaddr := word32 b 12
      yiaddr := word32 b 16
      siaddr := word32 b 20
      giaddr := word32 b 24
      chaddr := slice b 28 16
      sname := snameC
      file := fileC
      opts := opts }
    instances := insts
    deviations := optDevs ++ fs.devs ++ ss.devs ++ snameDevs ++ fileDevs ++
      optionDeviations insts }

/-! ### Which reject reasons an input actually has

Each reason is stated on its own, needing only the data it depends on, so
a decoder may check the rules in any order the data allows. -/

def lenOk (b : Bytes) : Prop := optionsOffset + 4 ≤ b.length
def optScan (b : Bytes) : ScanResult := scan (b.drop (optionsOffset + 4))

/-- The overload mode, when the options field scans without overrun and its
option 52 is valid. -/
def OverloadIs (b : Bytes) (o : Option Overload) : Prop :=
  lenOk b ∧ (optScan b).stop ≠ .overrun ∧ overloadOf (optScan b).insts = .ok o

/-- The instances of the overloaded fields, when they scan without overrun. -/
def ExtraInsts (b : Bytes) (fi si : List (UInt8 × Bytes)) : Prop :=
  ∃ o, OverloadIs b o ∧
    (if usesFile o then (∃ s, scanOverloaded .file .fileOverrun (slice b fileOffset 128) = .ok s
        ∧ s.insts = fi) else fi = []) ∧
    (if usesSname o then (∃ s, scanOverloaded .sname .snameOverrun (slice b snameOffset 64) = .ok s
        ∧ s.insts = si) else si = [])

def Violates (b : Bytes) : Reject → Prop
  | .tooShort => ¬ lenOk b
  | .badOp => lenOk b ∧ (byteAt b 0).toNat ≠ 1 ∧ (byteAt b 0).toNat ≠ 2
  | .badHlen => lenOk b ∧ 16 < (byteAt b 2).toNat
  | .badCookie => lenOk b ∧ slice b optionsOffset 4 ≠ cookie
  | .optionsOverrun => lenOk b ∧ (optScan b).stop = .overrun
  | .badOverload => lenOk b ∧ (optScan b).stop ≠ .overrun ∧
      ∃ e, overloadOf (optScan b).insts = .error e
  | .fileOverrun => ∃ o, OverloadIs b o ∧ usesFile o ∧
      (scan (slice b fileOffset 128)).stop = .overrun
  | .snameOverrun => ∃ o, OverloadIs b o ∧ usesSname o ∧
      (scan (slice b snameOffset 64)).stop = .overrun
  | .overloadOutsideOptions => ∃ fi si, ExtraInsts b fi si ∧ (fi ++ si).any (fun p => p.1 == 52)
  | .noMessageType => ∃ fi si, ExtraInsts b fi si ∧
      collect ((optScan b).insts ++ fi ++ si) 53 = none
  | .badMessageType => ∃ fi si v, ExtraInsts b fi si ∧
      collect ((optScan b).insts ++ fi ++ si) 53 = some v ∧ Kind.messageType.decode v = none

/-- `b` obeys every format rule and means `m`. -/
def Conforms (b : Bytes) (m : Message) : Prop :=
  ∃ rd, decode b = .ok rd ∧ rd.msg = m ∧ rd.deviations = []

/-- The error a decoder reports. -/
inductive DecodeError
  | reject (r : Reject)
  | deviation (d : Deviation)

/-- The decoder contract (Part 1). Accept only with the RFC reading; reject
an unreadable input naming a rule it breaks; reject a readable one only
for a deviation it has. A conforming input is therefore always accepted. -/
def DecoderCorrect (dec : Bytes → Except DecodeError Message) : Prop :=
  ∀ b, match dec b with
    | .ok m => ∃ rd, decode b = .ok rd ∧ rd.msg = m
    | .error (.reject r) => (∀ rd, decode b ≠ .ok rd) ∧ Violates b r
    | .error (.deviation d) => ∃ rd, decode b = .ok rd ∧ d ∈ rd.deviations

/-- The encoder contract (Part 1): whatever an encoder emits for `m`
conforms and means `m`. The free choices are the ones the format leaves
open: option order, pads, splitting nothing (no repeats), use of 'file'
and 'sname' for options, octets after 'end' in the options field and after
the NUL of 'sname'/'file' text. -/
def EncoderCorrect (enc : Message → Option Bytes) : Prop :=
  ∀ m b, enc m = some b → Conforms b m

/-- RFC 2132 §2 and §3.2, recommendations on an encoding: octets after the
options field's 'end' are pads, and NVT ASCII options carry no trailing
NUL. -/
def EncodingShould (b : Bytes) : Prop :=
  (∀ rest, (optScan b).stop = .ended rest → rest.all (· == 0)) ∧
  ∀ rd, decode b = .ok rd → ∀ p ∈ rd.instances,
    kindOf p.1 = some (.text true) → p.2.getLast? ≠ some 0

/-! ## Part 2: what each message must carry -/

/-- A requirement level from the tables of RFC 2131 §4.3 and §4.4. -/
inductive Req
  | must | mustNot | may | should | shouldNot
  deriving DecidableEq, Repr

def Req.mustHold : Req → Bool → Prop
  | .must, p => p = true
  | .mustNot, p => p = false
  | _, _ => True

def Req.shouldHold : Req → Bool → Prop
  | .should, p => p = true
  | .shouldNot, p => p = false
  | r, p => r.mustHold p

/-- A message a client sends, with the data its rules refer to
(RFC 2131 §4.3.2 Table 4, §4.4 Table 5). -/
inductive ClientSend
  | discover
  /-- §4.4.3: `addr` is the externally configured address. -/
  | inform (addr : IPv4)
  /-- §4.3.2 SELECTING: the chosen DHCPOFFER and the 'secs' of the
  DHCPDISCOVER (§3.1 step 3). -/
  | requestSelecting (offer : Message) (discoverSecs : UInt16)
  /-- §4.3.2 INIT-REBOOT: the remembered address. -/
  | requestInitReboot (known : IPv4)
  /-- §4.3.2 RENEWING (also a renewal from BOUND before T1, §4.4.5): the
  client address and the leasing server. -/
  | requestRenewing (addr server : IPv4)
  /-- §4.3.2 REBINDING. -/
  | requestRebinding (addr : IPv4)
  /-- §3.1 step 5, §4.4.1: the address found in use and its server. -/
  | decline (addr server : IPv4)
  /-- §3.1 step 6, §4.4.6. -/
  | release (addr server : IPv4)

def ClientSend.type : ClientSend → MessageType
  | .discover => .discover
  | .inform _ => .inform
  | .requestSelecting .. | .requestInitReboot _ | .requestRenewing .. | .requestRebinding _ => .request
  | .decline .. => .decline
  | .release .. => .release

def ClientSend.declineOrRelease : ClientSend → Bool
  | .decline .. | .release .. => true
  | _ => false

/-- RFC 2131 Table 5 'ciaddr', Table 4. -/
def ClientSend.ciaddr : ClientSend → IPv4
  | .discover => 0
  | .inform a => a
  | .requestSelecting .. => 0
  | .requestInitReboot _ => 0
  | .requestRenewing a _ => a
  | .requestRebinding a => a
  | .decline .. => 0
  | .release a _ => a

/-- RFC 2131 Table 5 (options), with Table 4 for the DHCPREQUEST states.
Codes 128 to 254 are the "Site-specific" row; codes not listed are "All
others". -/
def clientOptionRule (s : ClientSend) (c : UInt8) : Req :=
  let dr := s.declineOrRelease
  match c.toNat with
  | 50 =>
    match s with
    | .discover => .may
    | .inform _ => .mustNot
    | .requestSelecting .. => .must
    | .requestInitReboot _ => .must
    | .requestRenewing .. => .mustNot
    | .requestRebinding _ => .mustNot
    | .decline .. => .must
    | .release .. => .mustNot
  | 51 =>
    match s with
    | .inform _ => .mustNot
    | _ => if dr then .mustNot else .may
  | 52 => .may
  | 53 => .must
  | 54 =>
    match s with
    | .requestSelecting .. | .decline .. | .release .. => .must
    | _ => .mustNot
  | 55 => if dr then .mustNot else .may
  | 56 => if dr then .should else .shouldNot
  | 57 => if dr then .mustNot else .may
  | 60 => if dr then .mustNot else .may
  | 61 => .may
  | _ => if dr then .mustNot else .may

/-- The MUSTs on a message a client sends, as the allowed set. `hw` is the
client's hardware address and `htype` its type (Table 5 'chaddr', 'htype',
'hlen'; §4.4.1 "MUST include its hardware address in the 'chaddr'
field"). -/
def ClientSendMust (htype : UInt8) (hw : Bytes) (s : ClientSend) (m : Message) : Prop :=
  m.op = .bootRequest ∧                                   -- §3, Table 5
  m.htype = htype ∧ m.hlen.toNat = hw.length ∧ m.hwAddr = hw ∧
  m.hops = 0 ∧                                            -- Table 5
  m.yiaddr = 0 ∧ m.siaddr = 0 ∧ m.giaddr = 0 ∧            -- Table 5
  m.reservedFlags = 0 ∧                                   -- §2 MBZ
  m.ciaddr = s.ciaddr ∧                                   -- Table 4, Table 5
  m.msgType = some s.type ∧                               -- §3, Table 5
  (∀ c, (clientOptionRule s c).mustHold (m.has c)) ∧       -- Table 5
  (match s with
   | .requestSelecting offer secs =>
     -- §4.3.2, §4.4.1: server identifier of the chosen server, requested IP
     -- = its 'yiaddr', same 'xid' as the DHCPOFFER; §3.1 step 3: same 'secs'.
     m.serverId = offer.serverId ∧ m.serverId.isSome ∧
     m.requestedIp = some offer.yiaddr ∧ m.xid = offer.xid ∧ m.secs = secs
   | .requestInitReboot a => m.requestedIp = some a       -- §4.3.2, §4.4.2
   | .decline a srv =>
     -- Table 5: 'secs' 0, 'flags' 0; requested IP and server identifier MUST.
     m.requestedIp = some a ∧ m.serverId = some srv ∧ m.secs = 0 ∧ m.broadcast = false
   | .release _ srv =>
     m.serverId = some srv ∧ m.secs = 0 ∧ m.broadcast = false
   | _ => True)

/-- RFC 2131 SHOULDs on client messages: BROADCAST bit when the client
cannot receive unicast before configuration (§4.1, Table 5); 'message'
option per Table 5; 'maximum DHCP message size' in DHCPDISCOVER and
DHCPREQUEST (§3.5); no lease time in DHCPINFORM (§4.4.3). -/
def ClientSendShould (needsBroadcast : Bool) (s : ClientSend) (m : Message) : Prop :=
  (∀ c, (clientOptionRule s c).shouldHold (m.has c)) ∧
  (s.declineOrRelease = false → m.broadcast = needsBroadcast) ∧
  (s.type = .discover ∨ s.type = .request → m.has 57 = true) ∧
  -- §4.4.3: "The client SHOULD NOT request lease time parameters."
  (s.type = .inform → ∀ l, m.prl = some l → ¬ (51 ∈ l ∨ 58 ∈ l ∨ 59 ∈ l))

/-- Rules across all messages one client sends, in order (RFC 2131 §2,
§3.1 step 6, §3.2 step 1, §4.2, §4.3.2): once a 'client identifier' is
used, every later message carries the same one; once a DHCPDISCOVER
carries a 'parameter request list', every later DHCPDISCOVER, DHCPREQUEST
and DHCPINFORM carries the same list (§3.5, §4.3.2, §4.4.1). -/
def ClientSessionMust (msgs : List Message) : Prop :=
  ∀ i j, i < j → ∀ (hi : i < msgs.length) (hj : j < msgs.length),
    let a := msgs[i]
    let b := msgs[j]
    (∀ id, a.opts 61 = some id → b.opts 61 = some id) ∧
    (a.msgType = some .discover → ∀ l, a.opts 55 = some l →
      b.msgType = some .discover ∨ b.msgType = some .request ∨ b.msgType = some .inform →
      b.opts 55 = some l)

/-- A message a server sends, with the client message it answers. -/
inductive ServerSend
  | offer (req : Message)
  | ackRequest (req : Message)
  | ackInform (req : Message)
  | nak (req : Message)

def ServerSend.req : ServerSend → Message
  | .offer r | .ackRequest r | .ackInform r | .nak r => r

def ServerSend.type : ServerSend → MessageType
  | .offer _ => .offer
  | .ackRequest _ | .ackInform _ => .ack
  | .nak _ => .nak

/-- The client message type each reply answers (Table 3 'xid' row, §4.3.5). -/
def ServerSend.reqType : ServerSend → MessageType
  | .offer _ => .discover
  | .ackRequest _ | .nak _ => .request
  | .ackInform _ => .inform

/-- RFC 2131 Table 3 (options); §3.4 and §4.3.5 for DHCPACK to DHCPINFORM:
no lease time parameters (51, 58, 59). -/
def serverOptionRule (s : ServerSend) (c : UInt8) : Req :=
  let isNak := match s with | .nak _ => true | _ => false
  match c.toNat with
  | 50 => .mustNot
  | 51 =>
    match s with
    | .offer _ | .ackRequest _ => .must
    | _ => .mustNot
  | 52 => if isNak then .mustNot else .may
  | 53 => .must
  | 54 => .must
  | 55 => .mustNot
  | 56 => .should
  | 57 => .mustNot
  | 58 | 59 =>
    match s with
    | .ackInform _ | .nak _ => .mustNot
    | _ => .may
  | 60 => .may
  | 61 => if isNak then .may else .mustNot
  | _ => if isNak then .mustNot else .may

/-- A DHCPREQUEST from INIT-REBOOT (Table 4: no server identifier,
requested IP present, 'ciaddr' zero). -/
def Message.isInitRebootRequest (m : Message) : Bool :=
  m.msgType == some .request && !m.has 54 && m.has 50 && m.ciaddr == 0

/-- The MUSTs on a server reply (RFC 2131 Table 3, §4.1, §4.3), as the
allowed set. `self` holds the server's own addresses: §4.1 "A DHCP server
always returns its own address in the 'server identifier' option". -/
def ServerSendMust (self : IPv4 → Prop) (s : ServerSend) (m : Message) : Prop :=
  let req := s.req
  req.msgType = some s.reqType ∧
  m.op = .bootReply ∧
  m.hops = 0 ∧ m.xid = req.xid ∧ m.secs = 0 ∧
  (match s with
   | .offer _ => m.ciaddr = 0
   | .ackRequest _ | .ackInform _ => m.ciaddr = req.ciaddr ∨ m.ciaddr = 0
   | .nak _ => m.ciaddr = 0) ∧
  (match s with
   | .nak _ => m.yiaddr = 0 ∧ m.siaddr = 0
   | _ => True) ∧
  m.reservedFlags = req.reservedFlags ∧
  (if (match s with | .nak _ => true | _ => false) && req.giaddr != 0 && req.isInitRebootRequest
   then m.broadcast = true                               -- §4.3.2
   else m.broadcast = req.broadcast) ∧
  m.giaddr = req.giaddr ∧ m.chaddr = req.chaddr ∧
  m.msgType = some s.type ∧
  (∀ c, (serverOptionRule s c).mustHold (m.has c)) ∧
  (∃ a, m.serverId = some a ∧ self a) ∧
  (match s with
   | .offer _ | .ackRequest _ => (m.durationOpt 51).isSome
   | _ => True)

/-- Option codes that are configuration parameters for the 4.3.1 rule (not
the DHCP control options of RFC 2132 §9.1 to §9.3, §9.6 to §9.10, §9.13,
§9.14). -/
def isConfigParam (c : UInt8) : Bool :=
  !([50, 51, 52, 53, 54, 55, 56, 57, 60, 61] : List UInt8).contains c && c != 0 && c != 255

/-- RFC 2131 §4.3.1 (and §4.3.5 for DHCPINFORM): for each parameter the
client requested, a server with a value for it "MUST include that value",
and otherwise "MUST NOT return a value for that parameter". `param c` is
the server's resolved value for this client (explicit configuration, Host
Requirements default, client- or class-specific value, in the §4.3.1
order). -/
def ServerParamsMust (param : UInt8 → Option Bytes) (s : ServerSend) (m : Message) : Prop :=
  match s with
  | .nak _ => True
  | .ackInform _ =>
    -- §3.4: no lease time parameters in a DHCPACK to DHCPINFORM, even when
    -- requested.
    ∀ l, s.req.prl = some l → ∀ c ∈ l, isConfigParam c → c ≠ 58 → c ≠ 59 →
      m.opts c = param c
  | _ => ∀ l, s.req.prl = some l → ∀ c ∈ l, isConfigParam c → m.opts c = param c

/-- Byte-level MUSTs on a server reply: RFC 2132 §3.3 "If both the subnet
mask and the router option are specified in a DHCP reply, the subnet mask
option MUST be first"; RFC 2131 §3.5 and RFC 2132 §9.10, the reply is no
longer than the client's 'maximum DHCP message size'. -/
def ServerBytesMust (s : ServerSend) (b : Bytes) : Prop :=
  (∀ rd, decode b = .ok rd →
    ∀ i j (hi : i < rd.instances.length) (hj : j < rd.instances.length),
      rd.instances[i].1 = 1 → rd.instances[j].1 = 3 → i < j) ∧
  (∀ n, s.req.u16Opt 57 = some n → b.length ≤ n.toNat)

/-- All server MUSTs on one reply datagram. -/
def ServerEncodeMust (self : IPv4 → Prop) (param : UInt8 → Option Bytes)
    (s : ServerSend) (m : Message) (b : Bytes) : Prop :=
  Conforms b m ∧ ServerSendMust self s m ∧ ServerParamsMust param s m ∧ ServerBytesMust s b

/-- RFC 2131 SHOULDs on server replies: 'message' option (Table 3); no
'yiaddr' in DHCPACK to DHCPINFORM (§4.3.5); a DHCPACK's parameters do not
conflict with the DHCPOFFER it follows (§3.1 step 4, §4.3.2); requested
options in the client's order (RFC 2132 §9.8, "MUST try"). -/
def ServerSendShould (s : ServerSend) (priorOffer : Option Message) (m : Message)
    (instances : List (UInt8 × Bytes)) : Prop :=
  (∀ c, (serverOptionRule s c).shouldHold (m.has c)) ∧
  (match s with | .ackInform _ => m.yiaddr = 0 | _ => True) ∧
  (match s, priorOffer with
   | .ackRequest _, some o => ∀ c, isConfigParam c → o.has c → m.has c → m.opts c = o.opts c
   | _, _ => True) ∧
  (∀ l, s.req.prl = some l →
    let sent := (instances.map (·.1)).filter (fun c => l.contains c)
    let order := l.filter (fun c => sent.contains c)
    sent.eraseDups = order.eraseDups)

/-! ## Part 3: where messages go -/

/-- RFC 2131 §4.1: client to server messages go to UDP port 67. -/
def serverPort : Nat := 67
/-- RFC 2131 §4.1: server to client messages go to UDP port 68. -/
def clientPort : Nat := 68
def limitedBroadcast : IPv4 := 0xFFFFFFFF

/-- An IP datagram's addressing. `linkBroadcast`: sent to the link-layer
broadcast address; otherwise to `linkDst` when given. -/
structure Dest where
  srcIp : Option IPv4
  dstIp : IPv4
  dstPort : Nat
  linkBroadcast : Bool
  linkDst : Option Bytes

/-- Client message addressing (RFC 2131 §3.1 step 3, §4.1, §4.3.2, §4.4.1
to §4.4.4). `known` is a DHCP server address the client knows, if any.
"DHCP messages broadcast by a client prior to that client obtaining its IP
address must have the source address field in the IP header set to 0". -/
def ClientDestOk (s : ClientSend) (known : Option IPv4) (d : Dest) : Prop :=
  let bcast := d.dstIp = limitedBroadcast ∧ d.linkBroadcast = true
  let toKnown := ∃ a, known = some a ∧ d.dstIp = a
  d.dstPort = serverPort ∧
  match s with
  | .discover => (bcast ∨ toKnown) ∧ d.srcIp = some 0
  | .requestSelecting .. => bcast ∧ d.srcIp = some 0
  | .requestInitReboot _ => (bcast ∨ toKnown) ∧ d.srcIp = some 0
  | .requestRenewing _ srv => d.dstIp = srv          -- unicast to 'server identifier'
  | .requestRebinding _ => bcast                     -- "MUST be broadcast to 0xffffffff"
  | .decline .. => bcast ∧ d.srcIp = some 0
  | .release _ srv => d.dstIp = srv
  | .inform _ => bcast ∨ toKnown

/-- Server reply addressing (RFC 2131 §4.1, §3.2 step 2, §4.3.2, §4.3.5). -/
def ReplyDestOk (s : ServerSend) (reply : Message) (d : Dest) : Prop :=
  let req := s.req
  let toRelay := d.dstIp = req.giaddr ∧ d.dstPort = serverPort
  let bcast := d.dstIp = limitedBroadcast ∧ d.linkBroadcast = true ∧ d.dstPort = clientPort
  let toCiaddr := d.dstIp = req.ciaddr ∧ d.dstPort = clientPort
  let toHw := d.dstIp = reply.yiaddr ∧ d.linkBroadcast = false ∧
    d.linkDst = some req.hwAddr ∧ d.dstPort = clientPort
  match s with
  | .nak _ => if req.giaddr ≠ 0 then toRelay else bcast
  | .ackInform _ => (req.giaddr ≠ 0 ∧ toRelay) ∨ toCiaddr
  | _ =>
    if req.giaddr ≠ 0 then toRelay
    else if req.ciaddr ≠ 0 then toCiaddr
    else if req.broadcast then bcast
    -- "If unicasting is not possible, the message MAY be sent as an IP
    -- broadcast".
    else toHw ∨ bcast

/-! ## Part 4: behavior -/

/-! ### Server -/

/-- RFC 2131 §4.2: the client is identified by its 'client identifier' if
present, else by the contents of 'chaddr'. -/
inductive ClientKey
  | clientId (id : Bytes)
  | hw (htype : UInt8) (addr : Bytes)
  deriving DecidableEq

def Message.key (m : Message) : ClientKey :=
  match m.opts 61 with
  | some id => .clientId id
  | none => .hw m.htype m.hwAddr

/-- The server's binding database (RFC 2131 §2.1, §4). -/
structure ServerDb where
  binding : ClientKey → Option IPv4
  unavailable : IPv4 → Prop

/-- An address may be given to `k`: not marked unavailable (§4.3.3) and not
bound to another client (§1.6: "Guarantee that any specific network
address will not be in use by more than one DHCP client at a time"). -/
def ServerDb.mayGive (db : ServerDb) (k : ClientKey) (a : IPv4) : Prop :=
  ¬ db.unavailable a ∧ ∀ k', k' ≠ k → db.binding k' ≠ some a

/-- One server step on receiving `req` (RFC 2131 §3.1, §3.2, §3.4, §4.2,
§4.3): the reply it may send (or none) and the new database. The reply
must also satisfy `ServerEncodeMust` and `ReplyDestOk`. Servers "are not
required to respond to every DHCPDISCOVER and DHCPREQUEST" (§4.2). -/
def ServerStep (self : IPv4 → Prop) (db : ServerDb) (req : Message)
    (reply : Option (ServerSend × Message)) (db' : ServerDb) : Prop :=
  let k := req.key
  match req.op, req.msgType with
  | .bootRequest, some .discover =>
    -- §3.1 step 2, §4.3.1: an OFFER of an available address, or nothing.
    -- Offered addresses need not be reserved.
    db'.unavailable = db.unavailable ∧ db'.binding = db.binding ∧
    (reply = none ∨ ∃ m, reply = some (.offer req, m) ∧ db.mayGive k m.yiaddr)
  | .bootRequest, some .request =>
    db'.unavailable = db.unavailable ∧
    (match req.serverId with
     | some sid =>
       -- §3.1 step 4: the selected server commits the binding and ACKs,
       -- or NAKs if it cannot satisfy the request.
       (self sid →
         (reply = none ∧ db'.binding = db.binding) ∨
         (∃ m, reply = some (.nak req, m) ∧ db'.binding = db.binding) ∨
         (∃ m, reply = some (.ackRequest req, m) ∧ db.mayGive k m.yiaddr ∧
           db'.binding k = some m.yiaddr ∧ ∀ k', k' ≠ k → db'.binding k' = db.binding k')) ∧
       -- §3.1 step 4: a server not selected takes it as a decline of its
       -- offer and does not answer.
       (¬ self sid → reply = none ∧ db'.binding = db.binding)
     | none =>
       -- §4.3.2 INIT-REBOOT: "If the DHCP server has no record of this
       -- client, then it MUST remain silent".
       (req.isInitRebootRequest = true → db.binding k = none → reply = none) ∧
       ((reply = none ∧ db'.binding = db.binding) ∨
        (∃ m, reply = some (.nak req, m) ∧ db'.binding = db.binding) ∨
        (∃ m, reply = some (.ackRequest req, m) ∧ db.mayGive k m.yiaddr ∧
          db'.binding k = some m.yiaddr ∧ ∀ k', k' ≠ k → db'.binding k' = db.binding k')))
  | .bootRequest, some .decline =>
    -- §4.3.3: "The server MUST mark the network address as not available".
    reply = none ∧
    (∀ a, db'.unavailable a ↔ (db.unavailable a ∨ req.requestedIp = some a)) ∧
    (∀ k', k' ≠ k → db'.binding k' = db.binding k')
  | .bootRequest, some .release =>
    -- §4.3.4: "the server marks the network address as not allocated".
    reply = none ∧ db'.unavailable = db.unavailable ∧
    (db'.binding k = if db.binding k = some req.ciaddr then none else db.binding k) ∧
    (∀ k', k' ≠ k → db'.binding k' = db.binding k')
  | .bootRequest, some .inform =>
    -- §3.4, §4.3.5: an ACK with local parameters, no address allocation;
    -- the server "MUST NOT check for an existing lease" (the reply depends
    -- on nothing in `db`).
    db' = db ∧ (reply = none ∨ ∃ m, reply = some (.ackInform req, m))
  | _, _ =>
    -- §4.3: a server receives DHCPDISCOVER, DHCPREQUEST, DHCPDECLINE,
    -- DHCPRELEASE and DHCPINFORM from clients only.
    reply = none ∧ db' = db

/-! ### Client (RFC 2131 Figure 5, §3.1, §3.2, §4.4) -/

inductive ClientPhase
  | init | selecting | requesting | initReboot | rebooting | bound | renewing | rebinding
  | informing | informed
  deriving DecidableEq, Repr

/-- Times are seconds on the client's clock; `none` is never (infinity). -/
def ltT : Option Nat → Option Nat → Prop
  | some x, some y => x < y
  | some _, none => True
  | none, _ => False

structure Lease where
  addr : IPv4
  server : IPv4
  t1 : Option Nat
  t2 : Option Nat
  expiry : Option Nat

structure ClientState where
  phase : ClientPhase
  /-- 'xid' of the request now outstanding. -/
  xid : UInt32
  /-- When the request the lease will count from was sent (§4.4.1, §4.4.2,
  §4.4.5). -/
  sentAt : Nat
  /-- 'secs' of the DHCPDISCOVER (§3.1 step 3). -/
  discoverSecs : UInt16
  offers : List Message
  /-- The DHCPOFFER selected in SELECTING. -/
  chosen : Option Message
  lease : Option Lease

/-- §4.4.5: "T1 MUST be earlier than T2, which, in turn, MUST be earlier
than the time at which the client's lease will expire." -/
def LeaseTimesOk (t1 t2 expiry : Option Nat) : Prop :=
  (ltT t1 t2 ∧ ltT t2 expiry) ∨ (expiry = none ∧ t1 = none ∧ t2 = none)

/-- A lease the client may record from DHCPACK `ack` to a request sent at
`sentAt` (§3.3, §4.4.1, §4.4.2, §4.4.5): expiry = send time + lease time;
T1 and T2 any times obeying `LeaseTimesOk`. -/
def LeaseFrom (sentAt : Nat) (serverFallback : IPv4) (ack : Message) (l : Lease) : Prop :=
  l.addr = ack.yiaddr ∧
  l.server = (ack.serverId.getD serverFallback) ∧
  (match ack.durationOpt 51 with
   | some (.seconds n) => l.expiry = some (sentAt + n)
   | some .infinity => l.expiry = none
   | none => False) ∧
  LeaseTimesOk l.t1 l.t2 l.expiry

/-- §4.4.5: "T1 defaults to (0.5 * duration_of_lease). T2 defaults to
(0.875 * duration_of_lease)", server values when given; SHOULD be chosen
"with some random fuzz around a fixed value" (stated as within `fuzz`). -/
def LeaseTimesShould (fuzz sentAt : Nat) (ack : Message) (l : Lease) : Prop :=
  match ack.durationOpt 51 with
  | some (.seconds n) =>
    let base1 := match ack.durationOpt 58 with | some (.seconds x) => x | _ => n / 2
    let base2 := match ack.durationOpt 59 with | some (.seconds x) => x | _ => n * 7 / 8
    (∃ x, l.t1 = some x ∧ sentAt + base1 ≤ x + fuzz ∧ x ≤ sentAt + base1 + fuzz) ∧
    (∃ x, l.t2 = some x ∧ sentAt + base2 ≤ x + fuzz ∧ x ≤ sentAt + base2 + fuzz)
  | _ => True

/-- Messages the client is waiting for: BOOTREPLY with the outstanding
'xid' (§4.4.1, §4.4.2, §4.4.3, §4.4.5). -/
def ClientState.matches (s : ClientState) (m : Message) : Prop :=
  m.op = .bootReply ∧ m.xid = s.xid

inductive ClientEvent
  /-- Start, or restart from INIT, with no remembered address (INIT) or
  with one (INIT-REBOOT). -/
  | boot (remembered : Option IPv4) (now : Nat)
  /-- Start with an externally configured address (§4.4.3). -/
  | startInform (addr : IPv4) (now : Nat)
  /-- A message arrives. `inUse`: the client's check of the address in a
  DHCPACK found it in use (§3.1 step 5, §3.2 step 3, §4.4.1). -/
  | recv (m : Message) (inUse : Bool) (now : Nat)
  /-- The client picks a collected DHCPOFFER (§4.4.1). -/
  | select (offer : Message) (now : Nat)
  | timeT1 (now : Nat)
  | timeT2 (now : Nat)
  | expire (now : Nat)
  | retransmit (now : Nat)
  /-- Retransmissions gave no answer (§3.1 step 5, §3.2 step 3). -/
  | giveUp
  | release

/-- One client step: from `s` on event `e` to `s'`, sending `out` (each a
message with the data its rules refer to). Every sent message must also
satisfy `ClientSendMust` and `ClientDestOk`. `hw` and `htype` identify the
interface. -/
inductive ClientStep : ClientState → ClientEvent → ClientState → List (ClientSend × Message) → Prop
  /-- INIT: send DHCPDISCOVER with a fresh 'xid', go to SELECTING (§4.4.1). -/
  | discover (s : ClientState) (now : Nat) (m : Message) :
      ClientStep s (.boot none now)
        { s with phase := .selecting, xid := m.xid, sentAt := now, discoverSecs := m.secs,
                 offers := [], chosen := none, lease := none }
        [(.discover, m)]
  /-- INIT-REBOOT: send DHCPREQUEST with the remembered address, go to
  REBOOTING (§4.4.2). -/
  | reboot (s : ClientState) (a : IPv4) (now : Nat) (m : Message) :
      ClientStep s (.boot (some a) now)
        { s with phase := .rebooting, xid := m.xid, sentAt := now, offers := [], chosen := none,
                 lease := none }
        [(.requestInitReboot a, m)]
  /-- §4.4.3: send DHCPINFORM. -/
  | inform (s : ClientState) (a : IPv4) (now : Nat) (m : Message) :
      ClientStep s (.startInform a now)
        { s with phase := .informing, xid := m.xid, sentAt := now } [(.inform a, m)]
  /-- SELECTING: collect DHCPOFFERs with the DHCPDISCOVER's 'xid'. -/
  | collect (s : ClientState) (m : Message) (u : Bool) (now : Nat) :
      s.phase = .selecting → s.matches m → m.msgType = some .offer →
      ClientStep s (.recv m u now) { s with offers := s.offers ++ [m] } []
  /-- SELECTING: an offer with another 'xid' "must be silently discarded";
  "Any arriving DHCPACK messages must be silently discarded" (§4.4.1). -/
  | selectingDiscard (s : ClientState) (m : Message) (u : Bool) (now : Nat) :
      s.phase = .selecting → ¬ (s.matches m ∧ m.msgType = some .offer) →
      ClientStep s (.recv m u now) s []
  /-- SELECTING: pick an offer carrying a server identifier and broadcast
  the DHCPREQUEST, go to REQUESTING (§3.1 step 3, §4.4.1). -/
  | select (s : ClientState) (o : Message) (now : Nat) (m : Message) :
      s.phase = .selecting → o ∈ s.offers → o.serverId.isSome →
      ClientStep s (.select o now)
        { s with phase := .requesting, chosen := some o, xid := m.xid }
        [(.requestSelecting o s.discoverSecs, m)]
  /-- REQUESTING or REBOOTING: a matching DHCPACK whose address is not in
  use: record the lease, go to BOUND (§4.4.1, §4.4.2). -/
  | ackBound (s : ClientState) (m : Message) (now : Nat) (l : Lease) :
      (s.phase = .requesting ∨ s.phase = .rebooting) → s.matches m → m.msgType = some .ack →
      LeaseFrom s.sentAt ((s.chosen.bind Message.serverId).getD 0) m l →
      ClientStep s (.recv m false now) { s with phase := .bound, lease := some l } []
  /-- REQUESTING or REBOOTING: the DHCPACK's address is in use: the client
  "MUST send a DHCPDECLINE message to the server" and goes to INIT (§3.1
  step 5, §3.2 step 3, §4.4.1). -/
  | ackDecline (s : ClientState) (m : Message) (now : Nat) (srv : IPv4) (d : Message) :
      (s.phase = .requesting ∨ s.phase = .rebooting) → s.matches m → m.msgType = some .ack →
      m.serverId = some srv →
      ClientStep s (.recv m true now)
        { s with phase := .init, lease := none, chosen := none, offers := [] }
        [(.decline m.yiaddr srv, d)]
  /-- REQUESTING, REBOOTING, RENEWING, REBINDING: a matching DHCPNAK: go to
  INIT (Figure 5, §3.1 step 5, §3.2 step 3); stop using the address. -/
  | nak (s : ClientState) (m : Message) (u : Bool) (now : Nat) :
      (s.phase = .requesting ∨ s.phase = .rebooting ∨ s.phase = .renewing ∨
        s.phase = .rebinding) →
      s.matches m → m.msgType = some .nak →
      ClientStep s (.recv m u now)
        { s with phase := .init, lease := none, chosen := none, offers := [] } []
  /-- Messages a state does not act on are discarded: in REQUESTING and
  REBOOTING anything but a matching DHCPACK or DHCPNAK (Figure 5
  "DHCPOFFER/Discard"); in BOUND everything (Figure 5); in RENEWING and
  REBINDING anything but a matching DHCPACK or DHCPNAK (§4.4.5 "Any
  DHCPACK messages that arrive with an 'xid' that does not match ... are
  silently discarded"); in INFORMING anything but a matching DHCPACK. -/
  | discard (s : ClientState) (m : Message) (u : Bool) (now : Nat) :
      (s.phase = .bound ∨ s.phase = .informed ∨ s.phase = .init ∨ s.phase = .initReboot ∨
        ((s.phase = .requesting ∨ s.phase = .rebooting ∨ s.phase = .renewing ∨
          s.phase = .rebinding) ∧
          ¬ (s.matches m ∧ (m.msgType = some .ack ∨ m.msgType = some .nak))) ∨
        (s.phase = .informing ∧ ¬ (s.matches m ∧ m.msgType = some .ack))) →
      ClientStep s (.recv m u now) s []
  /-- INFORMING: a matching DHCPACK completes configuration (§4.4.3). -/
  | informAck (s : ClientState) (m : Message) (u : Bool) (now : Nat) :
      s.phase = .informing → s.matches m → m.msgType = some .ack →
      ClientStep s (.recv m u now) { s with phase := .informed } []
  /-- BOUND: at T1, unicast a DHCPREQUEST to the leasing server, go to
  RENEWING (§4.4.5). A renewal before T1 is allowed ("A client MAY choose
  to renew or extend its lease prior to T1"). -/
  | renew (s : ClientState) (l : Lease) (now : Nat) (m : Message) :
      s.phase = .bound → s.lease = some l → (l.t1 = some now ∨ ltT (some now) l.t1) →
      ClientStep s (.timeT1 now) { s with phase := .renewing, xid := m.xid, sentAt := now }
        [(.requestRenewing l.addr l.server, m)]
  /-- RENEWING: at T2, broadcast a DHCPREQUEST, go to REBINDING (§4.4.5). -/
  | rebind (s : ClientState) (l : Lease) (now : Nat) (m : Message) :
      s.phase = .renewing → s.lease = some l → l.t2 = some now →
      ClientStep s (.timeT2 now) { s with phase := .rebinding, xid := m.xid, sentAt := now }
        [(.requestRebinding l.addr, m)]
  /-- RENEWING or REBINDING: a matching DHCPACK: new lease counted from the
  time the DHCPREQUEST was sent, back to BOUND (§4.4.5). -/
  | reacquire (s : ClientState) (l l' : Lease) (m : Message) (now : Nat) :
      (s.phase = .renewing ∨ s.phase = .rebinding) → s.lease = some l → s.matches m →
      m.msgType = some .ack → LeaseFrom s.sentAt l.server m l' →
      ClientStep s (.recv m false now) { s with phase := .bound, lease := some l' } []
  /-- Lease expired before a DHCPACK: go to INIT and "MUST immediately stop
  any other network processing" (§4.4.5, §3.7). -/
  | expire (s : ClientState) (l : Lease) (now : Nat) :
      (s.phase = .bound ∨ s.phase = .renewing ∨ s.phase = .rebinding) → s.lease = some l →
      l.expiry = some now →
      ClientStep s (.expire now) { s with phase := .init, lease := none, chosen := none } []
  /-- Retransmission of the outstanding message (§4.1, §3.1 step 5, §4.4.5):
  same kind of message; a DHCPDISCOVER may take a new 'xid' (§4.1). -/
  | retransmitDiscover (s : ClientState) (now : Nat) (m : Message) :
      s.phase = .selecting →
      ClientStep s (.retransmit now) { s with xid := m.xid } [(.discover, m)]
  | retransmitRequest (s : ClientState) (o : Message) (now : Nat) (m : Message) :
      s.phase = .requesting → s.chosen = some o →
      ClientStep s (.retransmit now) s [(.requestSelecting o s.discoverSecs, m)]
  | retransmitReboot (s : ClientState) (a : IPv4) (now : Nat) (m : Message) :
      s.phase = .rebooting →
      ClientStep s (.retransmit now) { s with xid := m.xid } [(.requestInitReboot a, m)]
  | retransmitRenew (s : ClientState) (l : Lease) (now : Nat) (m : Message) :
      s.phase = .renewing → s.lease = some l →
      ClientStep s (.retransmit now) { s with xid := m.xid, sentAt := now }
        [(.requestRenewing l.addr l.server, m)]
  | retransmitRebind (s : ClientState) (l : Lease) (now : Nat) (m : Message) :
      s.phase = .rebinding → s.lease = some l →
      ClientStep s (.retransmit now) { s with xid := m.xid, sentAt := now }
        [(.requestRebinding l.addr, m)]
  | retransmitInform (s : ClientState) (a : IPv4) (now : Nat) (m : Message) :
      s.phase = .informing →
      ClientStep s (.retransmit now) { s with xid := m.xid } [(.inform a, m)]
  /-- No DHCPACK or DHCPNAK after retransmitting: back to INIT (§3.1 step 5,
  §3.2 step 3). -/
  | giveUp (s : ClientState) :
      (s.phase = .requesting ∨ s.phase = .rebooting) →
      ClientStep s .giveUp { s with phase := .init, lease := none, chosen := none, offers := [] } []
  /-- §3.2 step 3: after REBOOTING gets no answer, the client "MAY choose to
  use the previously allocated network address and configuration
  parameters for the remainder of the unexpired lease" (BOUND). -/
  | giveUpKeep (s : ClientState) (l : Lease) :
      s.phase = .rebooting → LeaseTimesOk l.t1 l.t2 l.expiry →
      ClientStep s .giveUp { s with phase := .bound, lease := some l } []
  /-- §3.1 step 6, §4.4.6: relinquish the lease with a DHCPRELEASE. -/
  | release (s : ClientState) (l : Lease) (m : Message) :
      (s.phase = .bound ∨ s.phase = .renewing ∨ s.phase = .rebinding) → s.lease = some l →
      ClientStep s .release { s with phase := .init, lease := none, chosen := none }
        [(.release l.addr l.server, m)]

/-- The client may use its leased address only in BOUND, RENEWING and
REBINDING (§3.7, §4.4.5). -/
def ClientState.usesAddress (s : ClientState) : Bool :=
  s.phase == .bound || s.phase == .renewing || s.phase == .rebinding

/-- A whole client step is correct when the step is allowed and every
message it sends meets its MUSTs and addressing rules. -/
def ClientStepOk (htype : UInt8) (hw : Bytes) (known : Option IPv4)
    (s : ClientState) (e : ClientEvent) (s' : ClientState)
    (out : List (ClientSend × Message × Bytes × Dest)) : Prop :=
  ClientStep s e s' (out.map fun x => (x.1, x.2.1)) ∧
  ∀ x ∈ out, ClientSendMust htype hw x.1 x.2.1 ∧ Conforms x.2.2.1 x.2.1 ∧
    ClientDestOk x.1 known x.2.2.2

/-- §4.1 retransmission recommendation: delay before retransmission `k`
(0-based) is 4 s doubled each time up to 64 s, randomized by ±1 s;
§4.4.5: in RENEWING and REBINDING, wait half the remaining time to T2 or
to expiry, at least 60 s. Delays in seconds. -/
def BackoffShould (k : Nat) (delay : Nat) : Prop :=
  let base := min (4 * 2 ^ k) 64
  base ≤ delay + 1 ∧ delay ≤ base + 1

def RenewWaitShould (now target : Nat) (delay : Nat) : Prop :=
  delay = max ((target - now) / 2) 60

/-- §4.1: "The client MUST adopt a retransmission strategy that
incorporates a randomized exponential backoff algorithm": delay `k` is a
base doubled `k` times, up to a cap, randomized by less than the base. -/
def BackoffMust (delays : List Nat) : Prop :=
  ∃ base cap, 0 < base ∧ base ≤ cap ∧
    ∀ k (hk : k < delays.length),
      let target := min (base * 2 ^ k) cap
      delays[k] < target + base ∧ target < delays[k] + base

/-- §3.1 step 5: after sending a DHCPDECLINE, "The client SHOULD wait a
minimum of ten seconds before restarting the configuration process". -/
def DeclineRestartShould (declineAt restartAt : Nat) : Prop :=
  declineAt + 10 ≤ restartAt

end Dhcp
