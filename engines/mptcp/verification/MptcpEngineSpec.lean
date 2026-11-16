import Std

/-!
MPTCP connection behavior from RFC 8684 sections 3, 4 and 5.

## MUST table

Wire lengths, bit requirements and malformed-option handling belong to
`MptcpProtoSpec` (`decode`, `Encodes`, `CapableErrorReaction`). This table
covers the stateful v1 endpoint. Random key quality is a duty of the entropy
service supplying `RandomSource`; this function-valued structure does not
prove unpredictability. Stateless key regeneration and obsolete v0 behavior
are outside this endpoint's scope.

| RFC section | MUST or MUST NOT obligation | Definition |
| --- | --- | --- |
| 3, 3.4.1, 4 | Do not count non-DSS signaling duplicate ACKs as congestion | `congestionEligible`, `TcpBinding.intercepted` |
| 3, 3.4.1, 3.4.2 | Validate TCP sequence and ACK before processing signals | `receive`, `tcpAcceptable`, `TcpBinding` |
| 3.1 | Reply with a version at most the offered version | `receiveSyn` |
| 3.1 | Keys are unique among live connections | `startOpen`, `receiveSyn`, `tick` |
| 3.1 | Send MP_CAPABLE on the first ACK even without data | `receiveCapable` |
| 3.1 | Compromised negotiation stops MPTCP and future options | `receiveCapable`, `Allowed`, `act`, `plain` |
| 3.1 | Do not establish new paths before DSS is received | `JoinAllowed`, `receiveJoinSyn` |
| 3.1 | Do not JOIN the first source endpoint when C is set | `JoinAllowed` |
| 3.1 | SHA256-only endpoints propose H alone; ignore unsupported crypto | `flags`, `usable`, `receiveSyn`, `receiveCapable` |
| 3.1 | Token is leading 32 digest bits | `token` |
| 3.1 | IDSN is trailing 64 digest bits | `idsn` |
| 3.1 | Hash network-order key bytes and take rightmost bits for IDSN | `be64`, `token`, `idsn` |
| 3.1 | Either checksum requirement enables checksums, including A=0 then A=1 | `receiveSyn`, `receiveCapable` |
| 3.1 | Reject a checksum requirement the host will not honor | `usable`, `receiveSyn`, `receiveCapable` |
| 3.1 | Unsupported proposals get no MP_CAPABLE response | `receiveSyn` |
| 3.1 | Missing capability on any handshake leg causes regular TCP | `receiveSyn`, `receiveCapable`, `plainEstablished` |
| 3.2 | Store Address ID to address mappings, including initial ID zero | `observe`, `receiveJoinSyn`, `receiveJoin`, `receiveAddress` |
| 3.2 | ACK the final JOIN packet | `receiveJoin` |
| 3.2 | Retransmit the final JOIN packet until ACK or TCP retry limit | `joinTimeout`, `TimersServiced` |
| 3.2 | Reset unknown-token or locally refused JOIN | `receiveJoinSyn` |
| 3.2 | Reset incorrect SYN/ACK HMAC | `receiveJoin` |
| 3.2 | Reset missing or incorrect final HMAC | `receiveJoin` |
| 3.2 | Reset on unexpected JOIN ACK | `receiveJoin`, `tcpAcceptable` |
| 3.2 | Reset SYN/ACK missing MP_JOIN | `receiveJoin` |
| 3.2 | Demultiplex SYNs by token | `receiveJoinSyn` (host token lookup is the interface duty below) |
| 3.3 | Reset when a mapping checksum is missing or unnegotiated | `mappingValid`, `receive` |
| 3.3.1 | Never change a declared mapping | `Compatible`, `DispatchAllowed`, `mappingValid` |
| 3.3.1 | Do not send Urgent Pointer over data outside one contiguous mapping | `DispatchAllowed`, `dispatch` |
| 3.3.1 | Keep full DSNs internally | `State`, `wire`, `resolve` |
| 3.3.1 | Receive both sequence-number widths | `resolve`, `declaration`, `receiveAck` |
| 3.3.1 | Send full DSNs when wrapping within MSL is possible | `dispatch`, `ackValue` (always full-width) |
| 3.3.1 | Promote short DSNs across wraps without false wraps on reordering | `promote`, `resolve` |
| 3.3.1 | Mapping overlaps its carrying segment | `DispatchAllowed`, `mappingFits` |
| 3.3.2 | Full-width data gets a full-width Data ACK | `ackValue` |
| 3.3.2 | Accept either Data ACK width for short-width data | `receiveAck`, `resolve` |
| 3.3.2 | Do not use a connection window without a Data ACK | `receiveAck`, `receive` |
| 3.3.2, 3.3.6 | Retain data until Data ACK and all relevant subflow ACKs or failure | `canFree`, `release`, `RetransmissionIntegrity` |
| 3.3.2 | Omission of unchanged Data ACK remains valid | `missingDataAck`, `receive` |
| 3.3.3 | Standalone DATA_FIN has SSN zero and length one | `DispatchAllowed`, `sendingDeclaration` |
| 3.3.3 | Do not close all functioning subflows with outstanding data | `DispatchAllowed`, `Allowed`, `closePaths` |
| 3.3.3 | Close all remaining subflows after DATA_FIN ACK, with queued-data exception | `receiveAck`, `closePaths` |
| 3.3.4 | Do not shrink the connection receive window's right edge | `deliver`, `TcpBinding.connectionWindow` |
| 3.3.5 | Remember each subflow receive window | `Path.window`, `receive` |
| 3.3.5 | Send capacity is at least receive capacity | `ValidConfig` |
| 3.3.6 | Retransmitting elsewhere preserves the original subflow queue | `dispatch`, `RetransmissionIntegrity`, `Progress` |
| 3.4.1 | An Address ID names the same address until removal | `Allowed`, `receiveAddress` |
| 3.4.1 | Advertisements are soft state | `receiveAddress` (retention is an input choice) |
| 3.4.1 | Refresh IDs with the same address; remove before reassigning | `Allowed`, `removeLocal`, `receiveRemove` |
| 3.4.2 | Close functioning subflows with FIN | `removeLocal`, `closePaths` |
| 3.7 | Include mapping until a Data ACK confirms the path | `DispatchAllowed` |
| 3.7 | Reset a new subflow that cannot pass Data ACKs | `missingDataAck`, `receive` |
| 3.7 | Drop out of MPTCP and fall back to regular TCP when data is ACKed without a DSS Data ACK on the first subflow before any additional subflow is added | `missingDataAck`, `receive` |
| 3.7 | Discard data at and beyond MP_FAIL and never Data ACK it | `checksumFailure`, `receiveFail`, `commitMapping` |
| 3.7 | Respond to MP_FAIL with MP_FAIL and revert to TCP | `receiveFail`, `dispatch` |
| 3.7 | Noncontiguous failed data causes RST with MP_FAIL and discard | `checksumFailure`, `receiveFail` |
| 3.7 | After infinite mapping use only subflow ACKs | `receiveSingle`, `canFree`, `dispatch` |
| 3.7 | Never return to MPTCP after fallback | `receive`, `Allowed`, `dispatch` |
| 3.8, 3.9.3 | Incorrect JOIN handshake resets the subflow | `receiveJoin`, `receiveJoinSyn` |

Sections 3.5 and 5 have no uppercase MUST or MUST NOT; fast-close
authentication, source quality and address authentication still have the
behavior and interface duties specified below.

INTERFACE

`Initial`, `Input`, `Output`, `Step` and `ConformsExecution` describe one
connection incarnation. Inputs are application open, listen, send, receive,
close and abort requests; local path/address policy; decoded TCP packets;
TCP progress, RTO, handshake-error and failure events; and millisecond ticks.
Only a tick advances the clock; other events use the current timestamp.
Outputs are FIFO TCP transmission/keepalive requests, congestion ACK
indications and application opened, data, urgent, EOF and failure events.
`drain` takes the output queue. Scheduling choices have checked premises;
complete executions must also satisfy `Progress`.

`FlagsV1`, `Capable`, `SeqField`, `Mapping`, `Dss`, `IpAddr`, `AddAddr`,
`TcpRstReason` and `MptcpOption` mirror the same named protocol types in
protocols/mptcp/verification/spec/MptcpProtoSpec.lean (`Capable` is its v1 projection).
The codec handles wire lengths, reserved bits, option placement and decoding
errors; an ignored MP_CAPABLE is absent from the decoded option list.

Subflows conform to engines/tcp/verification/Spec.lean. The adapter delivers
only TCP-validated packets, retaining MPTCP options before duplicate ACK
accounting. `Segment` projects the needed `TcpSpec.Segment` fields using
lifted relative sequence positions and scaled windows. Transmit outputs
request TCP operations; TCP owns actual header sequence/ACK values, including
the TCP FIN octet, window scaling, congestion admission and retransmission
timing. TCP ACKs in-window subflow data independently of mapping acceptance,
preserves every original retransmission queue, and suppresses congestion
accounting for non-DSS MPTCP duplicate ACKs. `tcpProgress` supplies actual
post-event TCP ACK, receive-next and effective send-window state before the
next dispatch; `tcpRto` supplies RTT/backoff changes before timer service.
`handshakeAckError` reports rejected unexpected handshake ACKs. The host
endpoint indexes actual live keys/tokens and demultiplexes JOIN SYNs by token,
established traffic by tuple. The entropy service supplies hard-to-guess keys
and nonce draws. Advertisements, priorities and the original application
tuple belong to this connection, even after its initial subflow disappears.

Scope and choices

This is a stateful v1 endpoint with SHA256, the version and algorithm defined
by RFC 8684. Stateless SYN-cookie key regeneration is the alternative server
architecture of section 3.1; this endpoint retains its key. Future extension
layouts and experimental semantics have no definition in this RFC. Optional
older-version attempts are separate incarnations. TCP behavior is the lower
service above; congestion coupling and nonprescriptive path heuristics remain
policy choices. Senders use full DSNs/ACKs, expressly permitted by section
3.3.1; receivers accept both widths, including reordered wraparound.
Sequence positions are unbounded offsets from the key-derived IDSN. Both
the initial SYN and DATA_FIN occupy one data-sequence octet; TCP SYN is
relative subflow position zero. SHOULD clauses are required, with explicit
RFC exceptions such as administrator-disabled checksums retained as settings.
MAY choices remain policy parameters or permitted transitions.
-/
namespace MptcpSpec
open Classical

/-- RFC 8684 section 3.3: application and subflow data are octet streams. -/
abbrev Bytes := List UInt8

/-- RFC 8684 sections 3.1 and 3.2: network order cryptographic integers. -/
def beNat (bs : Bytes) : Nat := bs.foldl (fun acc b => acc * 256 + b.toNat) 0

/-- RFC 8684 sections 3.1 and 3.2: fixed-width network order hash inputs. -/
def beBytes (w n : Nat) : Bytes :=
  (List.range w).reverse.map fun i => UInt8.ofNat (n / 256 ^ i % 256)

/-- RFC 8684 sections 3.3.1 and 3.4.1: length and port inputs. -/
def be16 (x : UInt16) : Bytes := beBytes 2 x.toNat
/-- RFC 8684 section 3.2: nonce and token inputs. -/
def be32 (x : UInt32) : Bytes := beBytes 4 x.toNat
/-- RFC 8684 section 3.1: key and full DSN inputs. -/
def be64 (x : UInt64) : Bytes := beBytes 8 x.toNat

/-- RFC 8684 section 3.1: most significant token digest bytes. -/
def u32 (bs : Bytes) : UInt32 := UInt32.ofNat (beNat bs)
/-- RFC 8684 sections 3.1, 3.2 and 3.4.1: digest truncation. -/
def u64 (bs : Bytes) : UInt64 := UInt64.ofNat (beNat bs)

/-! ## SHA-256 and HMAC-SHA256 (RFC 6234 §5.1, §6.2; RFC 2104 §2)

RFC 8684 §3.1 and §3.2 name SHA-256 [RFC6234] and HMAC [RFC2104]. They are
written out here so the token, IDSN and HMAC rules are complete statements. -/

namespace Sha256

/-- RFC 6234 section 4.2.2, used by RFC 8684 sections 3.1 and 3.2. -/
def K : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3, 0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

/-- RFC 6234 section 6.2.2: the eight working hash words. -/
structure State where
  a : UInt32
  b : UInt32
  c : UInt32
  d : UInt32
  e : UInt32
  f : UInt32
  g : UInt32
  h : UInt32

/-- RFC 6234 section 5.3.3: initial SHA256 hash value. -/
def H0 : State :=
  { a := 0x6a09e667, b := 0xbb67ae85, c := 0x3c6ef372, d := 0xa54ff53a, e := 0x510e527f, f := 0x9b05688c, g := 0x1f83d9ab, h := 0x5be0cd19 }

/-- RFC 6234 section 3: rotation in a word of thirty two bits. -/
def rotr (x : UInt32) (n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))

/-- RFC 6234 §4.1: append 0x80, zeros, and the 64-bit message length in bits,
so the padded length is a multiple of 64 octets. -/
def pad (msg : Bytes) : Bytes :=
  msg ++ [0x80] ++ List.replicate ((119 - msg.length % 64) % 64) 0 ++ beBytes 8 (msg.length * 8)

/-- RFC 6234 section 6.2.2: process the padded message in full blocks. -/
def blocks : Nat → Bytes → List Bytes
  | 0, _ => []
  | fuel + 1, l => if l.isEmpty then [] else l.take 64 :: blocks fuel (l.drop 64)

/-- RFC 6234 section 6.2.2: expand the message schedule. -/
def schedule (block : Bytes) : Array UInt32 :=
  let w16 := (List.range 16).map fun i => u32 ((block.drop (4 * i)).take 4)
  (List.range 48).foldl
    (fun (w : Array UInt32) t =>
      let i := t + 16
      let x := w.getD (i - 15) 0
      let y := w.getD (i - 2) 0
      let s0 := rotr x 7 ^^^ rotr x 18 ^^^ (x >>> 3)
      let s1 := rotr y 17 ^^^ rotr y 19 ^^^ (y >>> 10)
      w.push (w.getD (i - 16) 0 + s0 + w.getD (i - 7) 0 + s1))
    w16.toArray

/-- RFC 6234 section 6.2.2: one SHA256 working-state round. -/
def round (s : State) (kt wt : UInt32) : State :=
  let S1 := rotr s.e 6 ^^^ rotr s.e 11 ^^^ rotr s.e 25
  let ch := (s.e &&& s.f) ^^^ ((~~~ s.e) &&& s.g)
  let t1 := s.h + S1 + ch + kt + wt
  let S0 := rotr s.a 2 ^^^ rotr s.a 13 ^^^ rotr s.a 22
  let maj := (s.a &&& s.b) ^^^ (s.a &&& s.c) ^^^ (s.b &&& s.c)
  { a := t1 + S0 + maj, b := s.a, c := s.b, d := s.c, e := s.d + t1, f := s.e, g := s.f, h := s.g }

/-- RFC 6234 section 6.2.2: add the compressed block to the hash state. -/
def compress (s : State) (block : Bytes) : State :=
  let w := schedule block
  let r := (List.range 64).foldl (fun st t => round st (K.getD t 0) (w.getD t 0)) s
  { a := s.a + r.a, b := s.b + r.b, c := s.c + r.c, d := s.d + r.d, e := s.e + r.e, f := s.f + r.f, g := s.g + r.g, h := s.h + r.h }

end Sha256

/-- RFC 6234 section 6.2: full digest used by RFC 8684 sections 3.1 and 3.2. -/
def sha256 (msg : Bytes) : Bytes :=
  let p := Sha256.pad msg
  let s := (Sha256.blocks p.length p).foldl Sha256.compress Sha256.H0
  be32 s.a ++ be32 s.b ++ be32 s.c ++ be32 s.d ++ be32 s.e ++ be32 s.f ++ be32 s.g ++ be32 s.h

/-- HMAC-SHA256 (RFC 2104 §2, block size B = 64). -/
def hmacSha256 (key msg : Bytes) : Bytes :=
  let k := if key.length > 64 then sha256 key else key
  let k0 := k ++ List.replicate (64 - k.length) 0
  let ipad := k0.map (· ^^^ 0x36)
  let opad := k0.map (· ^^^ 0x5c)
  sha256 (opad ++ sha256 (ipad ++ msg))

/-- RFC 8684 section 3.1: network order key hashing and opposite digest ends. -/
def token (k : UInt64) : UInt32 := u32 ((sha256 (be64 k)).take 4)
/-- RFC 8684 section 3.1: IDSN is the least significant digest octets. -/
def idsn (k : UInt64) : UInt64 := u64 ((sha256 (be64 k)).drop 24)

/-- RFC 8684 section 3.2: sender key and nonce precede the peer's. -/
def joinMac (own peer : UInt64) (nonce other : UInt32) : Bytes :=
  hmacSha256 (be64 own ++ be64 peer) (be32 nonce ++ be32 other)

/-- RFC 8684 sections 3.1 and 3.3.1: connection wire residues. -/
def wire (k : UInt64) (offset : Nat) : UInt64 := idsn k + UInt64.ofNat offset

/-- RFC 8684 section 3.3.1: sequence field width remains observable. -/
inductive SeqField where
  | short (n : UInt32)
  | long (n : UInt64)
  deriving DecidableEq, Repr

/-- RFC 8684 section 3.3.1: choose the unique nearest serial value within
half a 32 bit space. Reordering around wrap cannot increment an epoch twice. -/
def promote (reference : Nat) (raw : Nat) (bits : Nat) : Nat :=
  let modulus := 2 ^ bits
  let base := reference / modulus * modulus + raw
  if base + modulus / 2 < reference then base + modulus
  else if reference + modulus / 2 < base then base - modulus else base

/-- RFC 8684 section 3.3.1: resolve against an unbounded connection offset. -/
def resolve (k : UInt64) (reference : Nat) : SeqField → Nat
  | .short n =>
      promote (idsn k |>.toNat |>.add reference) n.toNat 32 - (idsn k).toNat
  | .long n =>
      promote ((idsn k).toNat + reference) n.toNat 64 - (idsn k).toNat

/-- RFC 8684 sections 3.1 and 3.3: flag values for the specified algorithm. -/
structure FlagsV1 where
  checksumRequired : Bool := true
  noNewSubflowsToSource : Bool := false
  crypto : Nat := 1
  deriving DecidableEq, Repr

/-- RFC 8684 section 3.1: exact handshake option forms. -/
inductive Capable where
  | synV1 (version : Nat) (flags : FlagsV1)
  | synAckV1 (flags : FlagsV1) (key : UInt64)
  | ackV1 (flags : FlagsV1) (sender receiver : UInt64)
  | ackDataV1 (flags : FlagsV1) (sender receiver : UInt64) (length : UInt16)
      (checksum : Option UInt16)
  deriving DecidableEq, Repr

/-- RFC 8684 section 3.3: zero length denotes an infinite mapping. -/
structure Mapping where
  dsn : SeqField
  ssn : UInt32
  dataLevelLength : UInt16
  checksum : Option UInt16
  deriving DecidableEq, Repr

/-- RFC 8684 section 3.3: DATA_FIN is independent of TCP FIN. -/
structure Dss where
  dataAck : Option SeqField := none
  mapping : Option Mapping := none
  dataFin : Bool := false
  deriving DecidableEq, Repr

/-- RFC 8684 sections 3.2 and 3.4: the original tuple remains the API tuple. -/
inductive IpAddr where
  | v4 (octets : Bytes)
  | v6 (octets : Bytes)
  deriving DecidableEq, Repr

/-- RFC 8684 section 3.4.1: the address bytes authenticated by ADD_ADDR. -/
def IpAddr.bytes : IpAddr → Bytes
  | .v4 bytes => bytes
  | .v6 bytes => bytes

/-- RFC 8684 sections 3.2 and 3.4.1: an address and TCP port. -/
structure Endpoint where
  address : IpAddr
  port : UInt16
  deriving DecidableEq, Repr

/-- RFC 8684 sections 3.2 and 4: the TCP endpoint pair identifies a subflow. -/
structure Tuple where
  localEnd : Endpoint
  remoteEnd : Endpoint
  deriving DecidableEq, Repr

/-- RFC 8684 section 3.4.1: the echo has no HMAC. -/
structure AddAddr where
  addrId : UInt8
  addr : IpAddr
  port : Option UInt16
  echo : Bool := false
  truncHmac : Option UInt64 := none
  deriving DecidableEq, Repr

/-- RFC 8684 section 3.4.1: absent port is two zero octets in the HMAC. -/
def addressMac (own peer : UInt64) (a : AddAddr) : UInt64 :=
  u64 ((hmacSha256 (be64 own ++ be64 peer)
    ([a.addrId] ++ a.addr.bytes ++ be16 (a.port.getD 0))).drop 24)

/-- RFC 8684 sections 3.5 to 3.7: reset reasons are the assigned wire codes. -/
inductive TcpRstReason where
  | unspecified | mptcpSpecific | lackOfResources | adminProhibited
  | tooMuchOutstandingData | unacceptablePerformance | middleboxInterference
  | other (code : UInt8)
  deriving DecidableEq, Repr

/-- RFC 8684 section 3: decoded option shapes, including ignored extensions. -/
inductive MptcpOption where
  | capable (value : Capable)
  | joinSyn (backup : Bool) (id : UInt8) (receiverToken nonce : UInt32)
  | joinSynAck (backup : Bool) (id : UInt8) (mac : UInt64) (nonce : UInt32)
  | joinAck (mac : Bytes)
  | dss (value : Dss)
  | addAddr (value : AddAddr)
  | removeAddr (ids : List UInt8)
  | prio (backup : Bool)
  | fail (dsn : UInt64)
  | fastClose (receiverKey : UInt64)
  | tcpRst (transient : Bool) (reason : TcpRstReason)
  | experimental (lowNibble : Nat) (payload : Bytes)
  deriving DecidableEq, Repr

/-- RFC 8684 sections 3 and 4: a TCP service segment before MPTCP processing.
The adapter supplies lifted relative sequence positions and scaled windows;
no input field is an MPTCP accept, crypto, mapping or fallback verdict. -/
structure Segment where
  path : Nat
  tuple : Tuple
  syn : Bool := false
  ack : Bool := true
  rst : Bool := false
  fin : Bool := false
  seq : Nat := 1
  subAck : Nat := 1
  window : Nat := 0
  urgent : Option Nat := none
  data : Bytes := []
  options : List MptcpOption := []
  deriving DecidableEq, Repr

/-- RFC 8684 sections 3.3.1 and 3.3.3: immutable mapping declaration. -/
structure Declared where
  path : Nat
  dsn : Nat
  ssn : Nat
  dataLevelLength : Nat
  dataFin : Bool
  checksum : Option UInt16
  wide : Bool
  deriving DecidableEq, Repr

/-- RFC 8684 section 3.3.3: DATA_FIN is not a TCP payload octet. -/
def Declared.dataLength (d : Declared) : Nat := d.dataLevelLength - if d.dataFin then 1 else 0
/-- RFC 8684 section 3.3.1: a finite subflow mapping interval. -/
def Declared.covers (d : Declared) (n : Nat) : Bool :=
  d.ssn ≤ n && n < d.ssn + d.dataLength

/-- RFC 8684 section 3.3.1: overlap cannot change any bound sequence position. -/
def Compatible (a b : Declared) : Prop :=
  a.path = b.path → ∀ n, a.covers n = true → b.covers n = true →
    a.dsn + (n - a.ssn) = b.dsn + (n - b.ssn)

/-- RFC 8684 section 3.3.1: TCP checksum including the mapping pseudoheader. -/
def checksum (dsn : UInt64) (ssn : UInt32) (length : UInt16) (bytes : Bytes) : UInt16 :=
  let all := be64 dsn ++ be32 ssn ++ be16 length ++ [0, 0] ++ bytes
  let rec sum : Bytes → Nat
    | [] => 0
    | [x] => x.toNat * 256
    | a :: b :: rest => a.toNat * 256 + b.toNat + sum rest
  let n := sum all
  let folded := n % 65535
  UInt16.ofNat (65535 - folded)

/-- RFC 8684 section 3.3.1: verify the sum so both representations of zero
are accepted by the one's complement checksum. -/
def checksumValid (dsn : UInt64) (ssn : UInt32) (length : UInt16)
    (bytes : Bytes) (value : UInt16) : Bool :=
  (checksum dsn ssn length bytes).toNat % 65535 == value.toNat % 65535

/-- RFC 8684 section 3.2: the fourth ACK gates initiator data. -/
inductive PathPhase where
  | initial | joinSent | joinReceived | preEstablished | established | finSent | failed | closed
  deriving DecidableEq, Repr

/-- RFC 8684 sections 3.2 to 3.7: state belonging to one TCP subflow. -/
structure Path where
  id : Nat
  tuple : Tuple
  phase : PathPhase := .initial
  localId : UInt8 := 0
  remoteId : UInt8 := 0
  nonce : UInt32 := 0
  peerNonce : UInt32 := 0
  backup : Bool := false
  ownBackup : Bool := false
  sndNxt : Nat := 1
  sndUna : Nat := 1
  rcvNxt : Nat := 1
  window : Nat := 0
  connectionEdge : Nat := 0
  dataAckSeen : Bool := false
  rto : Nat := 1000
  due : Option Nat := none
  attempts : Nat := 0
  removeDue : Option Nat := none
  functioning : Bool := true
  retryAllowed : Bool := true
  deriving DecidableEq, Repr

/-- RFC 8684 section 3.4: advertised and NAT observed addresses are distinct. -/
structure KnownAddress where
  id : UInt8
  address : IpAddr
  port : UInt16
  permitted : Bool := true
  advertised : Bool := false
  observed : List Endpoint := []
  deriving DecidableEq, Repr

/-- RFC 8684 section 3.3.6: every original transmission is retained separately. -/
structure Sent where
  path : Nat
  ssn : Nat
  dsn : Nat
  data : Bytes
  fin : Bool
  sentAt : Nat
  deriving DecidableEq, Repr

/-- RFC 8684 section 3.3.1: first accepted octet wins, not the last duplicate. -/
structure Octet where
  offset : Nat
  byte : UInt8
  wide : Bool
  origin : Option (Nat × Nat) := none
  deriving DecidableEq, Repr

/-- RFC 8684 section 3.3.1: unmapped TCP octets stay distinct from data queue. -/
structure SubOctet where
  path : Nat
  offset : Nat
  byte : UInt8
  deriving DecidableEq, Repr

/-- RFC 8684 sections 3.1, 3.3.3 and 3.5: connection states. -/
inductive Phase where
  | closed | listen | synSent | synReceived | established | tcp | infinite
  | closing | timeWait | fastCloseWait
  deriving DecidableEq, Repr

/-- RFC 8684 sections 3.1, 3.3.6 and 3.5: policy values, never receive verdicts. -/
structure Config where
  receiveBuffer : Nat := 65535
  sendBuffer : Nat := 65535
  administratorNoChecksum : Bool := false
  acceptsChecksums : Bool := true
  acceptJoins : Bool := true
  noJoin : Bool := false
  resetTransient : Bool := false
  resetQueuedAfterDataFin : Bool := false
  retransmitLimit : Nat := 3
  fastCloseLimit : Nat := 3
  addressRetryMs : Nat := 1000
  keepaliveMs : Nat := 1000
  connectionTimeoutMs : Nat := 120000
  mslMs : Nat := 120000
  deriving DecidableEq, Repr

/-- RFC 8684 section 3.3.5 and timer policy: positive bounds and send capacity. -/
def ValidConfig (c : Config) : Prop :=
  c.receiveBuffer ≤ c.sendBuffer ∧
  0 < c.retransmitLimit ∧ 0 < c.fastCloseLimit ∧ 0 < c.addressRetryMs ∧
  0 < c.keepaliveMs ∧ 0 < c.connectionTimeoutMs ∧ 0 < c.mslMs

/-- RFC 8684 sections 3.1 and 3.2: randomness is supplied as independent
uniform key and nonce draws. Exact draws are consumed here and must be fresh;
an implementation binds this source to its cryptographic entropy service. -/
structure RandomSource where
  keys : Nat → UInt64
  nonces : Nat → UInt32

/-- RFC 8684 section 3: observable TCP requests and application deliveries. -/
inductive Output where
  | transmit (packet : Segment)
  | opened (original : Tuple) (multipath : Bool)
  | received (bytes : Bytes)
  | urgent (offset : Nat)
  | eof
  | closed
  | failed
  | keepalive (path : Nat)
  | congestionAck (path : Nat) (subAck : Nat)
  deriving DecidableEq, Repr

/-- RFC 8684 section 3.2: a local join command names its endpoint pair and
Address ID; routing can use any ports while the default retains first ports. -/
structure Join where
  path : Nat
  tuple : Tuple
  localId : UInt8
  remoteId : UInt8
  backup : Bool := false
  deriving DecidableEq, Repr

/-- RFC 8684 sections 3 and 4: one connection incarnation, ordered queues. -/
structure State where
  config : Config
  phase : Phase := .closed
  now : Nat := 0
  original : Option Tuple := none
  initialPath : Option Nat := none
  localKey : UInt64 := 0
  peerKey : UInt64 := 0
  keyDraw : Nat := 0
  nonceDraw : Nat := 0
  liveKeys : List UInt64 := []
  liveTokens : List UInt32 := []
  usedNonces : List UInt32 := []
  checksums : Bool := true
  peerNoJoin : Bool := false
  dssSeen : Bool := false
  dataAckSeen : Bool := false
  initiator : Bool := false
  sentInfinite : Bool := false
  outInfiniteDsn : Nat := 0
  outInfiniteSsn : Nat := 0
  failSent : Bool := false
  pendingSyn : Option Segment := none
  pendingOpen : Option Tuple := none
  pendingJoin : Option Segment := none
  pendingLocalJoin : Option Join := none
  everJoined : Bool := false
  paths : List Path := []
  localAddresses : List KnownAddress := []
  remoteAddresses : List KnownAddress := []
  failedEndpoints : List Endpoint := []
  joinRequired : List (Endpoint × UInt8) := []
  addressPending : List (AddAddr × Nat) := []
  sendQueue : Bytes := []
  sendBase : Nat := 1
  sndNxt : Nat := 1
  sndUna : Nat := 1
  peerEdge : Nat := 1
  held : List Octet := []
  subHeld : List SubOctet := []
  fallbackHeld : List SubOctet := []
  rcvNxt : Nat := 1
  delivered : Nat := 1
  receiveEdge : Nat := 1
  mappings : List Declared := []
  sentMappings : List Declared := []
  sent : List Sent := []
  fin : Option Nat := none
  peerFin : Option Nat := none
  finAcknowledged : Bool := false
  dataFinDue : Option Nat := none
  dataFinPath : Option Nat := none
  peerFinAcknowledged : Bool := false
  eofDelivered : Bool := false
  infinitePath : Option Nat := none
  receivedInfinite : Bool := false
  infiniteDsn : Nat := 0
  infiniteSsn : Nat := 0
  failureCut : Option Nat := none
  recoverFrom : Option Nat := none
  fastPath : Option Nat := none
  fastAttempts : Nat := 0
  due : Option Nat := none
  output : List Output := []
  pendingSignals : List Segment := []
  signalCounts : List (Nat × Nat × Nat) := []
  deriving DecidableEq, Repr

/-- RFC 8684 sections 3.1 and 3.3: initial empty incarnation. -/
def Initial (c : Config) (keys : List UInt64) : State :=
  { config := c, liveKeys := keys, liveTokens := keys.map token, receiveEdge := 1 + c.receiveBuffer }

/-- RFC 8684 sections 3.4.1 and 3.9.1: default JOIN ports are the initial
ports, with an explicit advertised destination port taking precedence. -/
def defaultJoin (s : State) (path : Nat) (localAddr remoteAddr : IpAddr)
    (localId remoteId : UInt8) (advertisedPort : Option UInt16 := none) : Option Join :=
  s.original.map fun original =>
    { path, tuple := { localEnd := { address := localAddr, port := original.localEnd.port }, remoteEnd := { address := remoteAddr, port := advertisedPort.getD original.remoteEnd.port } }, localId, remoteId }

/-- RFC 8684 section 3.1: own checksum requirement has one named exception. -/
def flags (s : State) : FlagsV1 :=
  { checksumRequired := !s.config.administratorNoChecksum, noNewSubflowsToSource := s.config.noJoin }

/-- RFC 8684 sections 3.1 and 3.3: update one subflow, preserving all others. -/
def putPath (s : State) (p : Path) : State :=
  { s with paths := if s.paths.any (·.id == p.id)
      then s.paths.map (fun old => if old.id == p.id then p else old)
      else s.paths ++ [p] }

/-- RFC 8684 section 3.2: local handle for an already demultiplexed subflow. -/
def getPath (s : State) (id : Nat) : Option Path := s.paths.find? (·.id == id)

/-- RFC 8684 section 3: append an observable transmission to the output queue. -/
def emit (s : State) (p : Segment) : State :=
  let path := getPath s p.path
  if path.any (fun p => p.phase == .failed || p.phase == .closed) && !p.rst then s else
  let p := { p with window := s.receiveEdge - s.rcvNxt, subAck := path.map (·.rcvNxt) |>.getD p.subAck, seq := (if p.data.isEmpty && !p.syn && !p.fin && !p.rst then (path.map (·.sndNxt)).getD p.seq else p.seq) }
  let signal := p.ack && !p.syn && !p.fin && !p.rst && p.data.isEmpty &&
    p.options.any (fun o => match o with | .addAddr _ | .removeAddr _ | .prio _ => true | _ => false)
  let old := s.signalCounts.find? (·.1 == p.path)
  let same := old.any (fun entry => entry.2.1 == p.subAck)
  let count := if same then old.map (·.2.2) |>.getD 0 else 0
  if signal && 2 ≤ count then
    { s with pendingSignals := if s.pendingSignals.contains p then s.pendingSignals
      else s.pendingSignals ++ [p] }
  else
    let count := if signal then count + 1 else
      if !p.data.isEmpty || p.syn || p.fin || p.rst || !same then 0 else count
    { s with output := s.output ++ [.transmit p], signalCounts := s.signalCounts.filter (·.1 != p.path) ++ [(p.path, p.subAck, count)] }

/-- RFC 8684 sections 3.2, 3.6 and 3.8: reset affects only this path. -/
def reset (s : State) (p : Path) (reason : TcpRstReason)
    (extra : List MptcpOption := []) : State :=
  let s := if p.phase == .joinSent || p.phase == .joinReceived || p.phase == .preEstablished then
    { s with failedEndpoints := s.failedEndpoints ++ [p.tuple.remoteEnd], joinRequired := s.joinRequired.filter (·.1 != p.tuple.remoteEnd) } else s
  let s := putPath s { p with phase := .failed, functioning := false, due := none }
  emit s { path := p.id, tuple := p.tuple, rst := true, ack := false, seq := p.sndNxt, options := if s.phase == .tcp || s.sentInfinite || s.receivedInfinite then [] else .tcpRst s.config.resetTransient reason :: extra }

/-- RFC 8684 section 3.1: fallback after corrupted or stripped negotiation is permanent. -/
def plain (s : State) : State :=
  { s with phase := .tcp, checksums := false, dssSeen := false, pendingSignals := [], addressPending := [], joinRequired := [], pendingLocalJoin := none, pendingJoin := none }

/-- RFC 8684 sections 3.1 and 3.7: fallback preserves TCP establishment;
the application is notified only when the TCP handshake has completed. -/
def plainEstablished (s : State) (p : Path) (r : Segment) : State :=
  let p := { p with phase := .established, window := r.window }
  let s := putPath (plain s) p
  let s := { s with output := s.output ++ [.opened p.tuple false] }
  if r.syn then emit s { path := p.id, tuple := p.tuple, seq := p.sndNxt }
  else s

/-- RFC 8684 section 3.1: no extension, supported version and SHA256 proposal. -/
def usable (s : State) (f : FlagsV1) : Bool :=
  f.crypto % 2 == 1 &&
    (!f.checksumRequired || s.config.acceptsChecksums)

/-- RFC 8684 section 3.3.2: contiguous cumulative ACK computed only from held data. -/
def advance (fuel : Nat) (held : List Octet) (start : Nat) : Nat :=
  match fuel with
  | 0 => start
  | n + 1 => if held.any (·.offset == start) then advance n held (start + 1) else start

/-- RFC 8684 section 3.3.1: retain the first accepted byte at every DSN. -/
def retain (held : List Octet) (o : Octet) : List Octet :=
  if held.any (·.offset == o.offset) then held else held ++ [o]

/-- RFC 8684 section 3.3.2: Data ACK needs 64 bits if any newly ACKed DSN had 64 bits. -/
def ackValue (s : State) : SeqField := .long (wire s.peerKey s.rcvNxt)

/-- RFC 8684 sections 3.3.2 and 3.3.4: shared nonshrinking receive window. -/
def acknowledge (s : State) (p : Path) : State :=
  let s := { s with peerFinAcknowledged := s.peerFinAcknowledged || s.peerFin.any (· < s.rcvNxt) }
  emit s { path := p.id, tuple := p.tuple, seq := p.sndNxt, subAck := p.rcvNxt, window := s.receiveEdge - s.rcvNxt, options := if s.sentInfinite || s.receivedInfinite || s.phase == .tcp then []
      else [.dss { dataAck := some (ackValue s) }] }

/-- RFC 8684 sections 3.3.2 and 3.3.6: both ACK levels release data; an
infinite sender uses TCP ACKs alone. A failed path has no surviving obligation. -/
def canFree (s : State) (offset : Nat) : Bool :=
  (s.sentInfinite || s.phase == .tcp || offset < s.sndUna) &&
    s.sent.all (fun t =>
      if t.dsn ≤ offset && offset < t.dsn + t.data.length then
        match getPath s t.path with
        | none => false
        | some p => p.phase == .failed || p.phase == .closed ||
            t.ssn + (offset - t.dsn) < p.sndUna
      else true)

/-- RFC 8684 sections 3.3.2 and 3.3.6: discard only the releasable queue prefix. -/
def release (s : State) : State :=
  let count := ((List.range s.sendQueue.length).takeWhile
    (fun i => canFree s (s.sendBase + i))).length
  { s with sendQueue := s.sendQueue.drop count, sendBase := s.sendBase + count }

/-- RFC 8684 sections 3.3.1 and 3.3.4: recover bytes independently of TCP
segment boundaries. This queue may contain unmapped and incomplete mappings. -/
def mapBytes (s : State) (d : Declared) : Option Bytes :=
  (List.range d.dataLength).mapM fun i =>
    (s.subHeld.find? (fun o => o.path == d.path && o.offset == d.ssn + i)).map (·.byte)

/-- RFC 8684 section 3.7: contiguous outstanding data permits safe fallback. -/
def contiguous (s : State) (path : Nat) : Bool :=
  let outstanding := s.sent.filter (fun t => s.sndUna < t.dsn + t.data.length)
  outstanding.all (fun a => a.path == path &&
    outstanding.all (fun b => (a.ssn : Int) - a.dsn == (b.ssn : Int) - b.dsn))

/-- RFC 8684 section 3.7: only one active path can receive an infinite mapping. -/
def onePath (s : State) (id : Nat) : Bool :=
  s.paths.all (fun p => p.id == id || p.phase == .failed || p.phase == .closed)

/-- RFC 8684 section 3.7: preserve the send queue and discard only untrusted
received octets. The failed incoming range cannot contribute to DATA_ACK. -/
def checksumFailure (s : State) (d : Declared) : State :=
  let quarantine := if onePath s d.path then
    s.subHeld.filter (fun x => x.path == d.path && d.ssn ≤ x.offset) else []
  let s := { s with held := s.held.filter (fun o =>
      o.offset < s.rcvNxt || o.offset < s.delivered ||
      !(o.origin.any (fun (path, ssn) => path == d.path &&
        (d.ssn ≤ ssn || d.dsn ≤ o.offset)))), subHeld := s.subHeld.filter (fun x => x.path != d.path || x.offset < d.ssn), mappings := s.mappings.filter (fun m => m.path != d.path ||
      (m.ssn < d.ssn && m.dsn < d.dsn)), fallbackHeld := s.fallbackHeld ++ quarantine }
  match getPath s d.path with
  | none => s
  | some p =>
    if onePath s p.id then
      emit { s with failSent := true } { path := p.id, tuple := p.tuple, seq := p.sndNxt, subAck := p.rcvNxt, options := [.fail (wire s.peerKey d.dsn)] }
    else reset s p .middleboxInterference [.fail (wire s.peerKey d.dsn)]

/-- RFC 8684 sections 3.3.1 and 3.3.3: commit only fully checksum-verified
mapping data. Without checksums, each arrived mapped byte can be committed. -/
def commitMapping (s : State) (d : Declared) : State :=
  if !s.mappings.contains d ||
      !((getPath s d.path).any (fun p => p.phase != .failed && p.phase != .closed)) then s else
  let full := mapBytes s d
  let good := match d.checksum, full with
    | none, _ => true
    | some c, some bytes => checksumValid (wire s.peerKey d.dsn)
        (UInt32.ofNat d.ssn) (UInt16.ofNat d.dataLevelLength) bytes c
    | _, _ => false
  if d.checksum.isSome && full.isSome && !good then checksumFailure s d
  else if !good then s
  else
    let held := (s.subHeld.filter (fun o => o.path == d.path && d.covers o.offset)).foldl
      (fun q o =>
        let offset := d.dsn + (o.offset - d.ssn)
        if s.delivered ≤ offset && offset < s.receiveEdge && !(s.peerFin.any (· ≤ offset)) then
          retain q ⟨offset, o.byte, d.wide, some (d.path, o.offset)⟩ else q) s.held
    let peerFin := if d.dataFin && full.isSome && d.dsn + d.dataLength < s.receiveEdge
      then some (d.dsn + d.dataLength) else s.peerFin
    let held := held.filter (fun o => !(peerFin.any (· ≤ o.offset)))
    let next := advance held.length held s.rcvNxt
    let next := if peerFin == some next then next + 1 else next
    { s with held := held, rcvNxt := next, peerFin := peerFin }

/-- RFC 8684 sections 3.3.1 and 3.3.4: a mapping can overlap segment edges,
but must overlap some carried data unless this is a standalone DATA_FIN. -/
def mappingFits (r : Segment) (d : Declared) : Bool :=
  if d.dataFin && r.data.isEmpty then d.ssn == 0 && d.dataLevelLength == 1
  else d.dataLength > 0 && d.ssn < r.seq + r.data.length && r.seq < d.ssn + d.dataLength

/-- RFC 8684 sections 3.3 and 3.3.1: construct the absolute declaration. -/
def declaration (s : State) (r : Segment) (m : Mapping) (fin : Bool) : Declared :=
  { path := r.path, dsn := resolve s.peerKey s.rcvNxt m.dsn, ssn := if fin && r.data.isEmpty then 0 else
      promote (((getPath s r.path).map (·.rcvNxt)).getD 1) m.ssn.toNat 32, dataLevelLength := m.dataLevelLength.toNat, dataFin := fin, checksum := m.checksum, wide := match m.dsn with | .long _ => true | _ => false }

/-- RFC 8684 sections 3.3.1 and 3.8: independently validate mapped serial
numbers, immutable mappings, DATA_FIN and the receive window. -/
def mappingValid (s : State) (r : Segment) (d : Declared) : Prop :=
  mappingFits r d = true ∧ d.dataLevelLength > 0 ∧
  s.delivered ≤ d.dsn + d.dataLevelLength ∧
  (∀ old ∈ s.mappings, Compatible old d) ∧
  (d.dataFin = true → ∀ n, s.peerFin = some n → n = d.dsn + d.dataLength) ∧
  (∀ p, getPath s r.path = some p →
    (d.ssn : Int) - p.rcvNxt ≤ (d.dsn : Int) - s.rcvNxt)

/-- RFC 8684 section 3.7: our last intact outgoing mapping anchors fallback. -/
def fallbackMapping (s : State) (p : Path) : Mapping :=
  let previous := (s.sent.filter (fun t =>
    t.path == p.id && t.dsn + t.data.length ≤ s.sndUna)).getLast?
  { dsn := .long (wire s.localKey (previous.map (·.dsn) |>.getD s.sndUna)), ssn := UInt32.ofNat (previous.map (·.ssn) |>.getD p.sndUna), dataLevelLength := 0, checksum := if s.checksums then some 0 else none }

/-- RFC 8684 section 3.7: infinite mapping is a final signal, using zero
checksum when checksums were negotiated. Never re-enter MPTCP afterward. -/
def receiveInfinite (s : State) (r : Segment) (m : Mapping) : State :=
  if onePath s r.path &&
      (m.checksum == (if s.checksums then some 0 else none)) then
    let ssn := promote (((getPath s r.path).map (·.rcvNxt)).getD 1) m.ssn.toNat 32
    let dsn := resolve s.peerKey s.rcvNxt m.dsn
    let copies := s.subHeld ++ s.fallbackHeld
    let held := copies.foldl (fun q o =>
      let offset := dsn + (o.offset - ssn)
      if o.path == r.path && ssn ≤ o.offset && s.delivered ≤ offset && offset < s.receiveEdge then
        retain q ⟨offset, o.byte, false, some (o.path, o.offset)⟩ else q) s.held
    let next := advance held.length held s.rcvNxt
    let s := { s with phase := .infinite, infinitePath := some r.path, receivedInfinite := true, infiniteDsn := dsn, infiniteSsn := ssn, held := held, rcvNxt := next, subHeld := copies, fallbackHeld := [], pendingSignals := [], addressPending := [], joinRequired := [], pendingLocalJoin := none, pendingJoin := none }
    if s.sentInfinite then s else
      match getPath s r.path with
      | none => s
      | some p =>
        let mapping := match s.recoverFrom with
          | none => fallbackMapping s p
          | some cut => { dsn := .long (wire s.localKey cut), ssn := UInt32.ofNat p.sndNxt, dataLevelLength := 0, checksum := if s.checksums then some 0 else none }
        let st := emit s { path := p.id, tuple := p.tuple, seq := p.sndNxt, options := [.dss { mapping := some mapping }] }
        { st with sentInfinite := true, recoverFrom := none, outInfiniteDsn := resolve s.localKey s.sndUna mapping.dsn, outInfiniteSsn := promote p.sndUna mapping.ssn.toNat 32 }
  else match getPath s r.path with
    | some p => reset s p .mptcpSpecific
    | none => s

/-- RFC 8684 sections 3.3 and 3.8: invalid mapping is ignored; checksum
presence disagreement resets the subflow. Out of window data earns no Data ACK. -/
noncomputable def receiveMapping (s : State) (r : Segment) (m : Mapping) (fin : Bool) : State :=
  if m.dataLevelLength == 0 then receiveInfinite s r m
  else if s.receivedInfinite then s
  else if m.checksum.isSome != s.checksums then
    match getPath s r.path with | some p => reset s p .mptcpSpecific | none => s
  else
    let d := declaration s r m fin
    if mappingValid s r d then
      commitMapping { s with mappings := s.mappings ++ [d] } d
    else s

/-- RFC 8684 sections 3.3.2, 3.3.5 and 3.7: process a bounded cumulative
Data ACK, update the connection window only when DSS carries that ACK. -/
def receiveAck (s : State) (r : Segment) (a : SeqField) : State :=
  if s.sentInfinite then s else
  let offset := resolve s.localKey s.sndUna a
  if offset < s.sndUna || s.sndNxt < offset then s
  else
    let s := { s with sndUna := offset, dataAckSeen := true, peerEdge := max s.peerEdge (offset + r.window), due := if offset == s.sndNxt then none else s.due, finAcknowledged := s.finAcknowledged || s.fin == some (offset - 1), dataFinDue := if s.fin == some (offset - 1) then none else s.dataFinDue }
    release <| match getPath s r.path with
      | none => s
      | some p => putPath s { p with dataAckSeen := true, connectionEdge := max p.connectionEdge (offset + r.window) }

/-- RFC 8684 section 3.3.3: an ACKed DATA_FIN closes every remaining path;
queued TCP data may use the explicitly permitted reset. -/
def closePaths (s : State) : State :=
  s.paths.foldl (fun (st : State) (p : Path) =>
    if p.phase == .closed || p.phase == .failed || p.phase == .finSent then st
    else if s.config.resetQueuedAfterDataFin && p.sndUna < p.sndNxt then
      reset st p .tooMuchOutstandingData
    else
      let st := putPath st { p with phase := .finSent, sndNxt := p.sndNxt + 1 }
      emit st { path := p.id, tuple := p.tuple, seq := p.sndNxt, subAck := p.rcvNxt, fin := true, window := s.receiveEdge - s.rcvNxt }) s

/-- RFC 8684 section 3.7: failure names our outgoing data. Retain it for
retransmission; the reverse MP_FAIL names the peer's incoming data space. -/
def receiveFail (s : State) (r : Segment) (raw : UInt64) : State :=
  let cut := resolve s.localKey s.sndUna (.long raw)
  if cut < s.sndUna || s.sndNxt < cut then s
  else match getPath s r.path with
    | none => s
    | some p =>
      let s := { s with failureCut := some cut }
      if onePath s p.id && contiguous s p.id then
        if s.sentInfinite then s else
        let m := fallbackMapping s p
        let options := (if s.failSent then [] else [.fail (wire s.peerKey s.rcvNxt)]) ++
          [.dss { mapping := some m }]
        let s := emit s { path := p.id, tuple := p.tuple, seq := p.sndNxt, subAck := p.rcvNxt, options := options }
        { s with phase := .infinite, infinitePath := some p.id, sentInfinite := true, outInfiniteDsn := resolve s.localKey s.sndUna m.dsn, outInfiniteSsn := promote p.sndUna m.ssn.toNat 32, failSent := true, pendingSignals := [], addressPending := [], joinRequired := [], pendingLocalJoin := none, pendingJoin := none }
      else
        let s := if onePath s p.id then { s with recoverFrom := some cut } else s
        if r.rst then s else reset s p .middleboxInterference [.fail (wire s.peerKey s.rcvNxt)]

/-- RFC 8684 section 3.7: a new authenticated sole subflow can resume a
noncontiguous failure at its failed DSN with an infinite mapping. The peer's
reverse-direction mapping remains inactive until it is received. -/
def recoverSingle (s : State) (p : Path) (cut : Nat) : State :=
  let mapping : Mapping := { dsn := .long (wire s.localKey cut), ssn := UInt32.ofNat p.sndNxt, dataLevelLength := 0, checksum := if s.checksums then some 0 else none }
  let s := emit s { path := p.id, tuple := p.tuple, seq := p.sndNxt, options := [.dss { mapping := some mapping }] }
  { s with phase := .infinite, infinitePath := some p.id, sentInfinite := true, outInfiniteDsn := cut, outInfiniteSsn := p.sndNxt, recoverFrom := none, pendingSignals := [], addressPending := [], joinRequired := [], pendingJoin := none, pendingLocalJoin := none }

/-- RFC 8684 section 3.5: valid peer-key proof tears down every subflow.
An invalid proof has no connection-level effect. -/
def receiveFastClose (s : State) (r : Segment) (key : UInt64) : State :=
  if key != s.localKey || !(r.ack || r.rst) then s
  else
    let st := s.paths.foldl (fun (st : State) (p : Path) =>
      if p.phase == .closed then st else reset st p .unspecified) s
    { st with phase := .closed, due := none, output := st.output ++ [.closed] }

/-- RFC 8684 section 3.4.1: advertisements are soft state, but every valid
non-echo advertisement is echoed even when local policy does not retain it. -/
def receiveAddress (s : State) (r : Segment) (a : AddAddr) (retainAddress : Bool) : State :=
  if a.echo then
    { s with addressPending := s.addressPending.filter (fun x =>
      x.1.addrId != a.addrId || x.1.addr != a.addr || x.1.port != a.port) }
  else if a.truncHmac != some (addressMac s.peerKey s.localKey a) then s
  else
    let echo := { a with echo := true, truncHmac := none }
    let s := emit s { path := r.path, tuple := r.tuple, options := [.addAddr echo], seq := (getPath s r.path).map (·.sndNxt) |>.getD 1 }
    let endpoint := { address := a.addr, port := a.port.getD r.tuple.remoteEnd.port }
    let old := s.remoteAddresses.find? (·.id == a.addrId)
    if old.any (fun o => o.advertised && o.permitted && o.address != a.addr) then s
    else
      { s with failedEndpoints := s.failedEndpoints.filter (· != endpoint), joinRequired := if old.any (fun o => o.port != endpoint.port) then
          s.joinRequired.filter (·.1 != endpoint) ++ [(endpoint, a.addrId)] else s.joinRequired, remoteAddresses := if !retainAddress then s.remoteAddresses else
          (s.remoteAddresses.filter (·.id != a.addrId)) ++
            [{ id := a.addrId, address := a.addr, port := endpoint.port, advertised := true, observed := old.map (·.observed) |>.getD [] }] }

/-- RFC 8684 section 3.4.2: remove permission for future joins, probe before
closing an existing path, and silently ignore unknown address identifiers. -/
def receiveRemove (s : State) (ids : List UInt8) : State :=
  let known := ids.filter (fun id => s.remoteAddresses.any (·.id == id))
  let s := { s with remoteAddresses := s.remoteAddresses.map (fun (a : KnownAddress) =>
    if known.contains a.id then { a with permitted := false } else a) }
  let s := { s with joinRequired := s.joinRequired.filter (fun required => !known.contains required.2) }
  s.paths.foldl (fun (st : State) (p : Path) =>
    if known.contains p.remoteId && p.functioning then
      let st := putPath st { p with removeDue := some (s.now + s.config.keepaliveMs) }
      { st with output := st.output ++ [.keepalive p.id] }
    else st) s

/-- RFC 8684 sections 3 and 4: non-DSS signaling duplicate ACKs are excluded
from TCP congestion indications. DSS-only duplicate ACKs remain eligible. -/
def congestionEligible (r : Segment) : Bool :=
  r.options.all fun o => match o with | .dss _ => true | _ => false

/-- RFC 8684 section 3: process each option's concrete meaning, not a verdict. -/
noncomputable def receiveOption (retainAddress : Bool) (r : Segment) (s : State) : MptcpOption → State
  | .dss d =>
      let s := { s with dssSeen := true }
      let s := d.dataAck.map (receiveAck s r) |>.getD s
      match d.mapping with
      | none => s
      | some m => receiveMapping s r m d.dataFin
  | .prio b => match getPath s r.path with
      | none => s
      | some p => if s.phase == .infinite then s else putPath s { p with backup := b }
  | .addAddr a => if s.phase == .infinite then s else receiveAddress s r a retainAddress
  | .removeAddr ids => if s.phase == .infinite then s else receiveRemove s ids
  | .fail d => receiveFail s r d
  | .fastClose k => receiveFastClose s r k
  | .tcpRst transient _ => match getPath s r.path with
      | none => s
      | some p => if r.rst then putPath s { p with retryAllowed := transient } else s
  | _ => s

/-- RFC 8684 section 3.1: identify MP_CAPABLE without treating absence as valid. -/
def capable? (r : Segment) : Option Capable :=
  r.options.findSome? fun o => match o with | .capable c => some c | _ => none

/-- RFC 8684 section 3.2: other options do not invalidate an MP_JOIN. -/
def joinOption? (r : Segment) : Option MptcpOption :=
  r.options.find? fun o => match o with
    | .joinSyn .. | .joinSynAck .. | .joinAck .. => true
    | _ => false

/-- RFC 8684 sections 3.2 and 3.4.1: local Address IDs stay unique on the
sending host; observed translated remote addresses never allocate local IDs. -/
def localAddressId (s : State) (endpoint : Endpoint) : Option UInt8 :=
  match s.localAddresses.find? (·.address == endpoint.address) with
  | some a => some a.id
  | none => (List.range 256).find? (fun n =>
      !(s.localAddresses.any (·.id == UInt8.ofNat n))) |>.map UInt8.ofNat

/-- RFC 8684 section 3.2: update the per-connection observed source binding. -/
def observe (s : State) (p : Path) : State :=
  let old := s.remoteAddresses.find? (·.id == p.remoteId)
  let a : KnownAddress := match old with
    | some a => { a with observed := a.observed ++ [p.tuple.remoteEnd] }
    | none => { id := p.remoteId, address := p.tuple.remoteEnd.address, port := p.tuple.remoteEnd.port, observed := [p.tuple.remoteEnd] }
  { s with remoteAddresses := s.remoteAddresses.filter (·.id != p.remoteId) ++ [a], localAddresses := if s.localAddresses.any (·.id == p.localId) then s.localAddresses
      else s.localAddresses ++ [{ id := p.localId, address := p.tuple.localEnd.address, port := p.tuple.localEnd.port }] }

/-- RFC 8684 section 3.2: MP_JOIN SYNs are demultiplexed by token, not port.
The nonce draw is consumed once; retransmission reuses the stored nonce. -/
def receiveJoinSyn (random : RandomSource) (s : State) (r : Segment)
    (backup : Bool) (id : UInt8) (receiverToken nonce : UInt32) : State :=
  let ownId := localAddressId s r.tuple.localEnd
  let p : Path := { id := r.path, tuple := r.tuple, remoteId := id, localId := ownId.getD 0, phase := .joinReceived, peerNonce := nonce, nonce := random.nonces s.nonceDraw, backup := backup, window := r.window, due := some (s.now + 1000) }
  if receiverToken != token s.localKey || !s.config.acceptJoins || !s.dssSeen ||
      !(s.phase == .established || s.phase == .closing) then reset s p .adminProhibited
  else if ownId.isNone then reset s p .lackOfResources
  else if s.usedNonces.contains p.nonce then
    { s with nonceDraw := s.nonceDraw + 1, pendingJoin := some r }
  else
    let s := observe (putPath s p) p
    let s := { s with nonceDraw := s.nonceDraw + 1, usedNonces := s.usedNonces ++ [p.nonce], pendingJoin := none }
    emit s { path := p.id, tuple := p.tuple, syn := true, seq := 0, options := [.joinSynAck p.ownBackup p.localId
        (u64 ((joinMac s.localKey s.peerKey p.nonce nonce).take 8)) p.nonce] }

/-- RFC 8684 section 3.2: HMAC mismatch or stripping resets only the new path. -/
def receiveJoin (s : State) (p : Path) (r : Segment) : State :=
  if (capable? r).isSome then reset s p .mptcpSpecific
  else if p.phase == .joinReceived && r.syn then
    match joinOption? r with
    | some (.joinSyn _ _ tok nonce) =>
      if tok != token s.localKey || nonce != p.peerNonce then reset s p .mptcpSpecific
      else emit s { path := p.id, tuple := p.tuple, syn := true, seq := 0, options := [.joinSynAck p.ownBackup p.localId
          (u64 ((joinMac s.localKey s.peerKey p.nonce p.peerNonce).take 8)) p.nonce] }
    | _ => reset s p .mptcpSpecific
  else if p.phase == .joinSent then
    match joinOption? r with
    | some (.joinSynAck backup id mac nonce) =>
      if !r.syn || !r.ack ||
          mac != u64 ((joinMac s.peerKey s.localKey nonce p.nonce).take 8) then
        reset s p .mptcpSpecific
      else
        let p := { p with phase := .preEstablished, remoteId := id, peerNonce := nonce, backup := backup, due := some (s.now + p.rto) }
        let s := observe (putPath s p) p
        emit s { path := p.id, tuple := p.tuple, options := [.joinAck ((joinMac s.localKey s.peerKey p.nonce nonce).take 20)] }
    | _ => reset s p .mptcpSpecific
  else if p.phase == .joinReceived then
    match joinOption? r with
    | some (.joinAck mac) =>
      if r.syn || !r.ack ||
          mac != (joinMac s.peerKey s.localKey p.peerNonce p.nonce).take 20 then
        reset s p .mptcpSpecific
      else
        let p := { p with phase := .established, due := none }
        let s := putPath { s with everJoined := true } p
        emit s { path := p.id, tuple := p.tuple }
    | _ => reset s p .mptcpSpecific
  else if p.phase == .preEstablished then
    if r.syn || !r.ack then s
    else putPath { s with everJoined := true } { p with phase := .established, due := none }
  else s

/-- RFC 8684 section 3.1: MP_CAPABLE data is the implicit first mapping. -/
noncomputable def capableMapping (s : State) (r : Segment) (length : UInt16)
    (check : Option UInt16) : State :=
  receiveMapping s r { dsn := .long (wire s.peerKey 1), ssn := 1, dataLevelLength := length, checksum := check } false

/-- RFC 8684 section 3.1: a listener selects SHA256 and an available key;
unsupported negotiation or stateless-key collision falls back to TCP. -/
def receiveSyn (random : RandomSource) (s : State) (r : Segment) : State :=
  let p : Path := { id := r.path, tuple := r.tuple, phase := .initial, window := r.window }
  let s := observe (putPath { s with original := some r.tuple, initialPath := some r.path } p) p
  match capable? r with
  | some (.synV1 version f) =>
    let key := random.keys s.keyDraw
    if version < 1 || !usable s f then
      emit (plain s) { path := r.path, tuple := r.tuple, syn := true, seq := 0 }
    else if s.liveKeys.contains key || s.liveTokens.contains (token key) then
      { s with keyDraw := s.keyDraw + 1, pendingSyn := some r }
    else
      let s := { s with phase := .synReceived, pendingSyn := none, localKey := key, keyDraw := s.keyDraw + 1, checksums := (flags s).checksumRequired || f.checksumRequired, peerNoJoin := f.noNewSubflowsToSource }
      emit s { path := r.path, tuple := r.tuple, syn := true, seq := 0, options := [.capable (.synAckV1 (flags s) key)] }
  | _ => emit (plain s) { path := r.path, tuple := r.tuple, syn := true, seq := 0 }

/-- RFC 8684 section 3.1: fixed result of the three-way capability handshake. -/
noncomputable def receiveCapable (s : State) (p : Path) (r : Segment) : State :=
  let p := (getPath s p.id).getD p
  if s.phase == .synSent then
    match capable? r with
    | some (.synAckV1 f key) =>
      if !r.syn || !r.ack || !usable s f || f.crypto != 1 then plainEstablished s p r
      else
        let s := { s with phase := .established, peerKey := key, peerNoJoin := f.noNewSubflowsToSource, checksums := s.checksums || f.checksumRequired, peerEdge := 1 + r.window, output := s.output ++ [.opened p.tuple true] }
        let p := { p with phase := .established, window := r.window }
        emit (putPath s p) { path := p.id, tuple := p.tuple, options := [.capable (.ackV1 { (flags s) with checksumRequired := s.checksums }
            s.localKey key)] }
    | _ => plainEstablished s p r
  else if s.phase == .synReceived then
    let finish (f : FlagsV1) (key echoed : UInt64) :=
      if r.syn || !r.ack || echoed != s.localKey || f.crypto != 1 ||
          f.checksumRequired != s.checksums then plainEstablished s p r
      else
        putPath { s with phase := .established, peerKey := key, peerEdge := 1 + r.window, output := s.output ++ [.opened p.tuple true] } { p with phase := .established, window := r.window }
    match capable? r with
    | some (.ackV1 f key echoed) => finish f key echoed
    | some (.ackDataV1 f key echoed length check) =>
      let st := finish f key echoed
      if st.phase == .established then
        let st := capableMapping st r length check
        if st.rcvNxt > s.rcvNxt &&
            (getPath st p.id).any (fun p => p.phase == .established) then
          acknowledge st ((getPath st p.id).getD p)
        else st
      else st
    | _ => plainEstablished s p r
  else
    if s.sentInfinite || s.receivedInfinite then s else
    match capable? r with
    | some (.ackDataV1 f key echoed length check) =>
      if key == s.peerKey && echoed == s.localKey && f.checksumRequired == s.checksums then
        capableMapping s r length check else plain s
    | _ => s

/-- RFC 8684 section 3.3.1: TCP ACK processing is independent of mapping;
unmapped data is retained up to the receive capacity and still TCP ACKed. -/
def bufferSubflow (s : State) (p : Path) (r : Segment) : State :=
  let incoming := r.data.zipIdx r.seq
  let held := incoming.foldl (fun q (byte, offset) =>
    if q.any (fun o => o.path == p.id && o.offset == offset) ||
        s.config.receiveBuffer ≤ q.length then q
    else q ++ [{ path := p.id, offset := offset, byte := byte }]) s.subHeld
  let offsets := held.filter (·.path == p.id) |>.map (fun o =>
    ({ offset := o.offset, byte := o.byte, wide := false } : Octet))
  let next := advance offsets.length offsets p.rcvNxt
  putPath { s with subHeld := held } { p with rcvNxt := next, sndUna := max p.sndUna (min p.sndNxt r.subAck), window := r.window, removeDue := none }

/-- RFC 8684 sections 3 and 3.4.2: input belongs to its established five tuple
and passes concrete TCP sequence and acknowledgment sanity checks. The wire
binding additionally requires normal TCP authentication and checksum checks. -/
def tcpAcceptable (s : State) (p : Path) (r : Segment) : Bool :=
  p.tuple == r.tuple && (!r.ack || r.subAck ≤ p.sndNxt) &&
  (r.syn || r.seq ≤ p.rcvNxt + s.config.receiveBuffer) &&
  (!r.rst || r.seq == p.rcvNxt)

/-- RFC 8684 section 3.7: option stripping is determined from a genuine
advance of a data ACK at the TCP level, never from a duplicate TCP ACK. -/
def missingDataAck (_s : State) (p : Path) (r : Segment) : Bool :=
  !p.dataAckSeen && p.sndUna < r.subAck && 1 < r.subAck &&
    !(r.options.any fun o => match o with | .dss d => d.dataAck.isSome | _ => false)

/-- RFC 8684 sections 3.3 and 3.7: plain and infinite modes retain TCP stream
ordering and duplicate suppression. Application reads use the same queue. -/
def receiveSingle (s : State) (p : Path) (r : Segment) : State :=
  let held := (r.data.zipIdx r.seq).foldl (fun q (byte, ssn) =>
    let offset := if s.phase == .tcp then ssn else s.infiniteDsn + (ssn - s.infiniteSsn)
    if (s.phase == .tcp || s.infiniteSsn ≤ ssn) && s.delivered ≤ offset && offset < s.receiveEdge &&
        !(s.peerFin.any (· ≤ offset)) then
      retain q ⟨offset, byte, false, some (p.id, ssn)⟩ else q) s.held
  let fin := if r.fin && (s.phase == .tcp || s.infiniteSsn ≤ r.seq + r.data.length) then
      some (if s.phase == .tcp then r.seq + r.data.length
        else s.infiniteDsn + (r.seq + r.data.length - s.infiniteSsn)) else s.peerFin
  let held := held.filter (fun o => !(fin.any (· ≤ o.offset)))
  let next := advance held.length held s.rcvNxt
  let next := if fin == some next then next + 1 else next
  let s := { s with held := held, peerFin := fin, rcvNxt := next }
  if r.rst then
    { s with phase := .closed, output := s.output ++ [.failed] }
  else if !r.data.isEmpty || r.fin then acknowledge s ((getPath s p.id).getD p)
  else release s

/-- RFC 8684 section 3.5: check the connection-wide authenticated close
before accepting payload or processing any other MPTCP option. -/
def fastCloseKey? (r : Segment) : Option UInt64 :=
  r.options.findSome? fun o => match o with | .fastClose k => some k | _ => none

/-- RFC 8684 sections 3 and 4: the complete fixed receive transition. -/
noncomputable def receive (random : RandomSource) (s : State) (r : Segment)
    (retainAddress : Bool) : State :=
  if s.phase == .closed then s
  else if s.phase == .listen && r.syn && !r.ack then
    match joinOption? r with
    | some (.joinSyn b id tok nonce) => receiveJoinSyn random s r b id tok nonce
    | _ => receiveSyn random s r
  else match getPath s r.path with
  | none =>
    match joinOption? r with
    | some (.joinSyn b id tok nonce) =>
      if r.syn && !r.ack then receiveJoinSyn random s r b id tok nonce else s
    | _ => s
  | some p =>
    if !tcpAcceptable s p r then s
    else if s.phase == .timeWait then
      if r.fin || r.options.any (fun o => match o with | .dss d => d.dataFin | _ => false) then
        acknowledge s p else s
    else if s.phase != .tcp && !s.sentInfinite && !s.receivedInfinite &&
        (fastCloseKey? r) == some s.localKey then receiveFastClose s r s.localKey
    else if s.phase == .fastCloseWait then
      if r.rst && s.fastPath == some p.id then
        { s with phase := .closed, due := none, output := s.output ++ [.closed] }
      else s
    else if p.phase == .joinSent || p.phase == .joinReceived || p.phase == .preEstablished then
      if r.rst then
        let s := putPath s { p with phase := .failed, functioning := false, due := none }
        { s with failedEndpoints := s.failedEndpoints ++ [p.tuple.remoteEnd], joinRequired := s.joinRequired.filter (·.1 != p.tuple.remoteEnd) }
      else receiveJoin s p r
    else
      let previousAck := s.rcvNxt
      let s := bufferSubflow s p r
      if s.phase == .synSent || s.phase == .synReceived then receiveCapable s p r
      else if s.phase == .tcp then
        let s := if p.phase == .initial && r.ack && r.subAck == 1 then
          plainEstablished s p r else s
        receiveSingle s p r
      else if (joinOption? r).isSome then
        match joinOption? r with
        | some (.joinAck mac) =>
          if mac == (joinMac s.peerKey s.localKey p.peerNonce p.nonce).take 20 then
            acknowledge s ((getPath s p.id).getD p)
          else reset s p .mptcpSpecific
        | _ => s
      else
        let s := receiveCapable s p r
        let s := r.options.foldl (receiveOption retainAddress r) s
        if s.receivedInfinite then receiveSingle s p r else
        let s := s.mappings.foldl commitMapping s
        let s := if congestionEligible r then
          { s with output := s.output ++ [.congestionAck r.path r.subAck] } else s
        let s := if r.rst then
          if s.phase == .fastCloseWait && s.fastPath == some p.id then
            { s with phase := .closed, due := none, output := s.output ++ [.closed] }
          else putPath s { ((getPath s p.id).getD p) with
            phase := .failed, functioning := false, due := none }
          else s
        let s := if missingDataAck s p r && !r.rst then
          if s.initialPath == some p.id && !s.everJoined then
            let m := fallbackMapping s p
            let s := emit s { path := p.id, tuple := p.tuple, seq := p.sndNxt, options := [.dss { mapping := some m }] }
            { s with phase := .infinite, infinitePath := some p.id, sentInfinite := true, outInfiniteDsn := resolve s.localKey s.sndUna m.dsn, outInfiniteSsn := promote p.sndUna m.ssn.toNat 32, pendingSignals := [], addressPending := [], joinRequired := [], pendingLocalJoin := none, pendingJoin := none }
          else reset s p .middleboxInterference
          else s
        let s := match r.urgent with
          | none => s
          | some n => match s.mappings.find? (fun d => d.path == r.path && d.covers n) with
            | none => s
            | some d => { s with output := s.output ++ [.urgent (d.dsn + (n - d.ssn))] }
        let s := if s.finAcknowledged then closePaths s else s
        let finReceived := s.peerFin.isSome && r.options.any (fun o =>
          match o with | .dss d => d.dataFin | _ => false)
        let unmapped := s.subHeld.filter (fun o => o.path == p.id &&
          !s.mappings.any (fun d => d.path == p.id && d.covers o.offset))
        if !s.receivedInfinite && !r.data.isEmpty && s.config.receiveBuffer ≤ unmapped.length then
          reset { s with subHeld := s.subHeld.filter (·.path != p.id), fallbackHeld := s.fallbackHeld.filter (·.path != p.id) }
            ((getPath s p.id).getD p) .middleboxInterference
        else if !((getPath s p.id).any (fun p => p.phase != .failed && p.phase != .closed)) ||
            (r.data.isEmpty && !finReceived) || r.rst then release s
        else if (!finReceived &&
            !(List.range r.data.length).any (fun i => s.mappings.any (fun d =>
              d.path == r.path && d.covers (r.seq + i) &&
              previousAck ≤ d.dsn + (r.seq + i - d.ssn) &&
              d.dsn + (r.seq + i - d.ssn) < s.receiveEdge))) then
          emit (release s) { path := p.id, tuple := p.tuple, seq := p.sndNxt }
        else acknowledge (release s) ((getPath s p.id).getD p)

/-- RFC 8684 sections 3.3 and 3.3.8: dispatch choices are byte count, path,
mapping extent, retransmission source and the optional ACK. Every choice is
checked against data and windows; it is never a protocol decision verdict. -/
structure Dispatch where
  path : Nat
  dsn : Nat
  ssn : Nat
  count : Nat
  mappingLength : Nat
  includeMapping : Bool := true
  includeAck : Bool := true
  dataFin : Bool := false
  tcpFin : Bool := false
  deriving DecidableEq, Repr

/-- RFC 8684 section 3.3.1: exact bytes of the queued application stream. -/
def dispatchData (s : State) (d : Dispatch) : Bytes :=
  s.sendQueue.drop (d.dsn - s.sendBase) |>.take d.count

/-- RFC 8684 sections 3.3.1 and 3.3.3: one declared mapping spans a
possibly multi-packet contiguous application range and its optional DATA_FIN. -/
def sendingDeclaration (s : State) (d : Dispatch) : Declared :=
  { path := d.path, dsn := d.dsn, ssn := d.ssn, dataLevelLength := d.mappingLength, dataFin := d.dataFin, wide := true, checksum := if s.checksums then some (checksum (wire s.localKey d.dsn)
      (UInt32.ofNat d.ssn) (UInt16.ofNat d.mappingLength)
      (s.sendQueue.drop (d.dsn - s.sendBase) |>.take
        (d.mappingLength - if d.dataFin then 1 else 0))) else none }

/-- RFC 8684 sections 3.3.1, 3.3.3, 3.3.5, 3.3.6, 3.3.8 and 3.7:
every byte is queued, within both windows, scheduled on an authenticated
usable nonbackup path if one exists, and covered by immutable mapping. -/
def DispatchAllowed (s : State) (d : Dispatch) : Prop :=
  ∃ p, getPath s d.path = some p ∧ p.phase = .established ∧ p.functioning = true ∧
    (s.phase = .established ∨ s.phase = .closing ∨ s.phase = .infinite ∨ s.phase = .tcp) ∧
    (s.phase = .infinite → s.infinitePath = some p.id) ∧
    (s.sentInfinite = true → s.outInfiniteSsn ≤ d.ssn ∧
      d.dsn = s.outInfiniteDsn + (d.ssn - s.outInfiniteSsn)) ∧
    (s.phase = .tcp → d.dsn = d.ssn) ∧
    (s.recoverFrom.isSome = true → onePath s p.id = false) ∧
    (p.backup = true → ∀ other ∈ s.paths, other.phase = .established → other.functioning = true → other.backup = true) ∧
    s.sendBase ≤ d.dsn ∧ d.dsn ≤ s.sndNxt ∧
    d.dsn + d.count ≤ s.sendBase + s.sendQueue.length ∧
    d.ssn ≤ p.sndNxt ∧ d.ssn + d.count ≤ p.sndUna + p.window ∧
    (s.phase ≠ .infinite → s.phase ≠ .tcp → d.dsn + d.count ≤ s.peerEdge) ∧
    (d.ssn < p.sndNxt → ∀ i < d.count, ∃ old ∈ s.sent, old.path = p.id ∧ old.ssn ≤ d.ssn + i ∧ d.ssn + i < old.ssn + old.data.length ∧
      old.dsn + (d.ssn + i - old.ssn) = d.dsn + i ∧
      old.data[d.ssn + i - old.ssn]? = (dispatchData s d)[i]?) ∧
    ((s.sentInfinite = true ∨ s.phase = .tcp) → d.dataFin = false) ∧
    (s.initialPath = some p.id → s.initiator = true → s.dataAckSeen = false →
      d.dsn = 1 → d.ssn = 1) ∧
    (d.dataFin = true → d.includeMapping = true) ∧
    (d.tcpFin = true → d.dataFin = true ∧
      ∀ copy ∈ s.sent, copy.path ≠ p.id →
        copy.dsn + copy.data.length ≤ s.sndUna) ∧
    (d.dataFin = true → s.fin = some (d.dsn + d.count)) ∧
    (s.fin.isSome = true → d.dsn + d.count ≤ s.fin.getD 0) ∧
    (0 < d.count ∨ d.dataFin = true) ∧
    (s.phase ≠ .infinite → s.phase ≠ .tcp →
      (!p.dataAckSeen = true → d.includeMapping = true) ∧
      (d.includeMapping = true →
        let m := sendingDeclaration s d
        0 < m.dataLevelLength ∧ m.dataLevelLength < 65536 ∧ d.count ≤ m.dataLength ∧
        m.dataLength ≤ (s.sendQueue.drop (d.dsn - s.sendBase)).length ∧
        (d.dataFin = true → m.dataLength = d.count) ∧
        (d.count = 0 → d.dataFin = true ∧ d.ssn = 0 ∧ m.dataLevelLength = 1) ∧
        (∀ old ∈ s.sentMappings, Compatible old m)) ∧
      (d.includeMapping = false → ∀ i < d.count, ∃ old ∈ s.sentMappings, old.path = p.id ∧ old.covers (d.ssn + i) = true ∧
          old.dsn + (d.ssn + i - old.ssn) = d.dsn + i))

/-- RFC 8684 sections 3.1, 3.3 and 3.7: fixed output for permitted scheduling.
The initiator repeats MP_CAPABLE on its first mapped data until confirmed. -/
def dispatch (s : State) (d : Dispatch) : State :=
  match getPath s d.path with
  | none => s
  | some p =>
    let m := sendingDeclaration s d
    let seq : SeqField := .long (wire s.localKey d.dsn)
    let map : Mapping := { dsn := seq, ssn := UInt32.ofNat d.ssn, dataLevelLength := UInt16.ofNat m.dataLevelLength, checksum := m.checksum }
    let options := if s.phase == .infinite || s.phase == .tcp then []
      else if s.initialPath == some p.id && !s.dataAckSeen && s.initiator && d.dsn == 1 && d.ssn == 1 && !d.dataFin then
        [.capable (.ackDataV1 { (flags s) with checksumRequired := s.checksums } s.localKey s.peerKey
          (UInt16.ofNat m.dataLevelLength) m.checksum)]
      else [.dss { dataAck := if d.includeAck then some (ackValue s) else none, mapping := if d.includeMapping then some map else none, dataFin := d.dataFin }]
    let plainFin := d.tcpFin ||
      ((s.phase == .tcp || s.sentInfinite) && s.fin == some (d.dsn + d.count))
    let packet : Segment := { path := p.id, tuple := p.tuple, seq := if d.count == 0 then p.sndNxt else d.ssn, subAck := p.rcvNxt, fin := plainFin, window := s.receiveEdge - s.rcvNxt, data := dispatchData s d, options := options }
    let p := { p with sndNxt := max p.sndNxt (d.ssn + d.count) + if plainFin then 1 else 0, phase := if plainFin then .finSent else p.phase }
    let s := putPath s p
    emit { s with sndNxt := max s.sndNxt (d.dsn + d.count + if d.dataFin then 1 else 0), sentMappings := if d.includeMapping then s.sentMappings ++ [m] else s.sentMappings, sent := s.sent ++ [{ path := d.path, ssn := d.ssn, dsn := d.dsn, data := packet.data, fin := d.dataFin, sentAt := s.now }], due := some (s.now + s.config.connectionTimeoutMs), dataFinDue := if d.dataFin then some (s.now + p.rto) else s.dataFinDue, dataFinPath := if d.dataFin then some p.id else s.dataFinPath } packet

/-- RFC 8684 sections 3.1, 3.2, 3.4 and 5: fresh nonce, confirmed DSS path,
permission and no failed address retry without refresh; no application accept. -/
def JoinAllowed (_random : RandomSource) (s : State) (j : Join) : Prop :=
  (s.phase = .established ∨ s.phase = .closing) ∧ s.dssSeen = true ∧
  getPath s j.path = none ∧ s.pendingLocalJoin = none ∧
  j.tuple.remoteEnd ∉ s.failedEndpoints ∧
  (∀ old ∈ s.paths, old.tuple = j.tuple → old.phase = .failed → old.retryAllowed = true) ∧
  (s.peerNoJoin = true → ∀ t, s.original = some t → j.tuple.remoteEnd ≠ t.remoteEnd) ∧
  (∀ a ∈ s.remoteAddresses, a.id = j.remoteId → a.permitted = true) ∧
  (∀ a ∈ s.localAddresses, a.id = j.localId → a.address = j.tuple.localEnd.address)

/-- RFC 8684 section 3.2: exact token and freshly drawn nonce on MP_JOIN SYN. -/
def startJoin (random : RandomSource) (s : State) (j : Join) : State :=
  let nonce := random.nonces s.nonceDraw
  if s.usedNonces.contains nonce then
    { s with nonceDraw := s.nonceDraw + 1, pendingLocalJoin := some j }
  else
  let p : Path := { id := j.path, tuple := j.tuple, phase := .joinSent, nonce := nonce, localId := j.localId, remoteId := j.remoteId, ownBackup := j.backup, due := some (s.now + 1000) }
  let s := putPath { s with nonceDraw := s.nonceDraw + 1, usedNonces := s.usedNonces ++ [nonce], pendingLocalJoin := none, joinRequired := s.joinRequired.filter (·.1 != j.tuple.remoteEnd) } p
  emit s { path := j.path, tuple := j.tuple, syn := true, ack := false, seq := 0, options := [.joinSyn j.backup j.localId (token s.peerKey) nonce] }

/-- RFC 8684 section 3.1: a colliding key or token is discarded and another
draw is consumed before any key is exposed on the wire. -/
def startOpen (random : RandomSource) (s : State) (tuple : Tuple) : State :=
  let key := random.keys s.keyDraw
  if s.liveKeys.contains key || s.liveTokens.contains (token key) then
    { s with keyDraw := s.keyDraw + 1, pendingOpen := some tuple }
  else
    let p : Path := { id := 0, tuple := tuple }
    let s := observe (putPath { s with phase := .synSent, original := some tuple, initialPath := some p.id, localKey := key, keyDraw := s.keyDraw + 1, initiator := true, pendingOpen := none, checksums := (flags s).checksumRequired } p) p
    emit s { path := 0, tuple := tuple, syn := true, ack := false, seq := 0, options := [.capable (.synV1 1 (flags s))] }

/-- RFC 8684 section 3.5: two allowed fast-close mechanisms. -/
inductive FastMode where
  | ack (path : Nat)
  | rst
  deriving DecidableEq, Repr

/-- RFC 8684 section 3.5: option A retains one retransmitted path, option R
resets all immediately. All other active subflows are explicitly reset. -/
def fastClose (s : State) (mode : FastMode) : State :=
  let s := s.paths.foldl (fun (st : State) (p : Path) =>
    match mode with
    | .ack id => if p.id == id then
        emit st { path := p.id, tuple := p.tuple, seq := p.sndNxt, options := [.fastClose s.peerKey] }
      else reset st p .unspecified
    | .rst => reset st p .unspecified [.fastClose s.peerKey]) s
  match mode with
  | .rst => { s with phase := .closed, due := none, output := s.output ++ [.closed] }
  | .ack id =>
    { s with phase := .fastCloseWait, fastPath := some id, fastAttempts := 0, due := some (s.now + ((getPath s id).map (·.rto) |>.getD 1000)) }

/-- RFC 8684 sections 3.1 to 3.7: timers store absolute millisecond deadlines. -/
def expired (now : Nat) (due : Option Nat) : Bool := due.any (· ≤ now)

/-- RFC 8684 section 3.3.3: DATA_FIN has FIN reliability even when its TCP
packet contains no data and no TCP FIN. Retransmit the same final DSN until
Data ACK, independently of TCP ACKs, or the connection-level send timeout. -/
def dataFinTimeout (s : State) : State :=
  if s.finAcknowledged || s.sentInfinite || s.phase == .tcp ||
      s.phase == .closed || s.phase == .fastCloseWait then { s with dataFinDue := none }
  else if !expired s.now s.dataFinDue then s
  else match s.fin, s.paths.find? (fun p => p.functioning &&
      (p.phase == .established || p.phase == .finSent)) with
    | some fin, some p =>
      let mapping : Mapping := { dsn := .long (wire s.localKey fin), ssn := 0, dataLevelLength := 1, checksum := if s.checksums then some (checksum (wire s.localKey fin) 0 1 []) else none }
      let s := emit s { path := p.id, tuple := p.tuple, seq := p.sndNxt, options := [.dss { dataAck := some (ackValue s), mapping := some mapping, dataFin := true }] }
      { s with dataFinDue := some (s.now + p.rto), dataFinPath := some p.id }
    | _, _ => { s with dataFinDue := some (s.now + 1000) }

/-- RFC 8684 section 3.2: retransmit the stored join proof, keeping nonces.
The fourth ACK makes the initiator's third ACK reliably delivered. -/
def joinTimeout (s : State) (p : Path) : State :=
  if !expired s.now p.due then s
  else if s.config.retransmitLimit ≤ p.attempts then reset s p .mptcpSpecific
  else
    let p := { p with attempts := p.attempts + 1, due := some (s.now + p.rto) }
    let s := putPath s p
    let options : List MptcpOption := match p.phase with
      | .joinSent => [.joinSyn p.ownBackup p.localId (token s.peerKey) p.nonce]
      | .joinReceived => [.joinSynAck p.ownBackup p.localId
          (u64 ((joinMac s.localKey s.peerKey p.nonce p.peerNonce).take 8)) p.nonce]
      | .preEstablished => [.joinAck ((joinMac s.localKey s.peerKey p.nonce p.peerNonce).take 20)]
      | _ => []
    if options.isEmpty then s
    else emit s { path := p.id, tuple := p.tuple, syn := p.phase != .preEstablished, ack := p.phase != .joinSent, seq := if p.phase == .preEstablished then 1 else 0, options := options }

/-- RFC 8684 sections 3.3.3, 3.4.1, 3.4.2 and 3.5: tick services every
due connection timer. TCP retransmission timing belongs to the TCP binding. -/
def tick (random : RandomSource) (s : State) : State :=
  let waiting := s.pendingSignals
  let s := waiting.foldl emit { s with pendingSignals := [] }
  if let some tuple := s.pendingOpen then startOpen random s tuple else
  match s.pendingSyn, s.pendingJoin, s.pendingLocalJoin with
  | some r, _, _ => receiveSyn random s r
  | _, some r, _ =>
    match joinOption? r with
    | some (.joinSyn b id tok nonce) => receiveJoinSyn random s r b id tok nonce
    | _ => { s with pendingJoin := none }
  | _, _, some j => startJoin random s j
  | _, _, _ => tickTimers s
where
 tickTimers (s : State) : State :=
  let s := dataFinTimeout s
  let s := s.paths.foldl (fun (st : State) (p : Path) =>
    if expired s.now p.removeDue then
      reset st { p with removeDue := none, functioning := false } .unspecified
    else joinTimeout st p) s
  let pending := s.addressPending
  let s := pending.foldl (fun st (a, due) =>
    if s.now < due then st else
      match st.paths.find? (·.phase == .established) with
      | none => st
      | some p => emit st { path := p.id, tuple := p.tuple, seq := p.sndNxt, options := [.addAddr a] }) s
  let s := { s with addressPending := pending.map (fun (a, due) =>
    (a, if due ≤ s.now then s.now + s.config.addressRetryMs else due)) }
  if !expired s.now s.due then s
  else if s.phase == .timeWait then
    { s with phase := .closed, due := none }
  else if s.phase == .fastCloseWait then
    match s.fastPath.bind (getPath s) with
    | none => { s with phase := .closed, due := none, output := s.output ++ [.closed] }
    | some p =>
      if s.config.fastCloseLimit ≤ s.fastAttempts then fastClose s .rst
      else
        let s := emit s { path := p.id, tuple := p.tuple, seq := p.sndNxt, options := [.fastClose s.peerKey] }
        { s with fastAttempts := s.fastAttempts + 1, due := some (s.now + p.rto) }
  else
    { s with phase := .closed, due := none, output := s.output ++ [.failed] }

/-- RFC 8684 section 3.3: application delivery is contiguous and exactly once. -/
def deliver (s : State) (count : Nat) : State :=
  let available := s.rcvNxt - s.delivered - if s.peerFin == some (s.rcvNxt - 1) then 1 else 0
  let count := min count available
  let bytes := (List.range count).filterMap (fun i =>
    s.held.find? (·.offset == s.delivered + i) |>.map (·.byte))
  let delivered := s.delivered + bytes.length
  let eof := s.peerFin == some delivered && !s.eofDelivered
  { s with held := s.held.filter (delivered ≤ ·.offset), subHeld := s.subHeld.filter (fun o =>
      if s.phase == .tcp then delivered ≤ o.offset
      else if s.phase == .infinite then delivered ≤ s.infiniteDsn + (o.offset - s.infiniteSsn)
      else !s.mappings.any (fun d => d.path == o.path && d.covers o.offset && d.dsn + (o.offset - d.ssn) < delivered)), delivered := delivered, receiveEdge := max s.receiveEdge (delivered + s.config.receiveBuffer), eofDelivered := s.eofDelivered || eof, output := s.output ++ (if bytes.isEmpty then [] else [.received bytes]) ++
      (if eof then [.eof] else []) }

/-- RFC 8684 sections 3, 3.3.4 and 3.3.5: actual post-event TCP state,
projected from TcpSpec.Tcb. These values come from the conforming lower run,
including FIN processing and the TCP window-update ordering tests. -/
structure TcpProgress where
  acknowledged : Nat
  receiveNext : Nat
  sendWindow : Nat
  deriving DecidableEq, Repr

/-- RFC 8684 section 3: supported application and TCP-service inputs. -/
inductive Input where
  | listen
  | open (tuple : Tuple)
  | packet (value : Segment) (retainAddress : Bool)
  | send (bytes : Bytes)
  | dispatch (choice : Dispatch)
  | join (value : Join)
  | receive (count : Nat)
  | close
  | fastClose (mode : FastMode)
  | advertise (path : Nat) (value : AddAddr)
  | remove (path : Nat) (ids : List UInt8)
  | priority (path : Nat) (backup : Bool)
  | handshakeAckError (observedAck : Nat)
  | tcpRto (path milliseconds : Nat)
  | tcpProgress (path : Nat) (progress : TcpProgress)
  | recoverSingle (path : Nat)
  | addressInvalid (path : Nat) (id : UInt8)
  | failed (path : Nat)
  | pathClosed (path : Nat)
  | tick
  | drain
  deriving DecidableEq, Repr

/-- RFC 8684 sections 3.1 and 3.4.1: local key and advertisement uniqueness. -/
def Allowed (random : RandomSource) (s : State) : Input → Prop
  | .listen => s.phase = .closed ∧ s.original = none ∧ s.pendingOpen = none
  | .open _ => s.phase = .closed ∧ s.original = none ∧ s.pendingOpen = none
  | .packet _ _ => s.phase ≠ .closed
  | .send bytes => s.fin = none ∧
      (s.phase = .established ∨ s.phase = .tcp ∨ s.phase = .infinite) ∧
      s.sendQueue.length + bytes.length ≤ s.config.sendBuffer
  | .dispatch d => DispatchAllowed s d
  | .join j => JoinAllowed random s j
  | .receive _ => True
  | .close => s.fin = none ∧ (s.phase = .established ∨ s.phase = .infinite ∨ s.phase = .tcp)
  | .fastClose (.ack id) => s.phase ≠ .infinite ∧ s.phase ≠ .tcp ∧
      ∃ p, getPath s id = some p ∧ p.phase = .established
  | .fastClose .rst => s.phase ≠ .closed ∧ s.phase ≠ .infinite ∧ s.phase ≠ .tcp
  | .advertise path a =>
      (s.phase = .established ∨ s.phase = .closing) ∧
      a.echo = false ∧ a.truncHmac = some (addressMac s.localKey s.peerKey a) ∧
      (∃ p, getPath s path = some p ∧ p.phase = .established) ∧
      (∀ old ∈ s.localAddresses, old.id = a.addrId → old.address = a.addr)
  | .remove path ids => ids ≠ [] ∧
      (s.phase = .established ∨ s.phase = .closing) ∧
      (∃ p, getPath s path = some p ∧ p.phase = .established) ∧
      ((∀ p ∈ s.paths, p.functioning = true → p.phase = .established → ids.contains p.localId = true) →
        ∀ t ∈ s.sent, t.dsn + t.data.length ≤ s.sndUna)
  | .addressInvalid path id =>
      (∃ p, getPath s path = some p ∧ p.phase = .established) ∧
      ((∀ p ∈ s.paths, p.functioning = true → p.phase = .established → p.localId = id) →
        ∀ t ∈ s.sent, t.dsn + t.data.length ≤ s.sndUna)
  | .priority path _ => (s.phase = .established ∨ s.phase = .closing) ∧
      ∃ p, getPath s path = some p ∧ p.phase = .established
  | .handshakeAckError ack =>
      (s.phase = .synSent ∨ s.phase = .synReceived) ∧ ack ≠ 1
  | .tcpRto path milliseconds => 0 < milliseconds ∧ ∃ p, getPath s path = some p
  | .tcpProgress path progress => ∃ p, getPath s path = some p ∧
      p.sndUna ≤ progress.acknowledged ∧ progress.acknowledged ≤ p.sndNxt ∧
      p.rcvNxt ≤ progress.receiveNext
  | .recoverSingle path => ∃ p cut, getPath s path = some p ∧
      p.phase = .established ∧ s.recoverFrom = some cut ∧ onePath s path = true
  | .failed path => ∃ p, getPath s path = some p
  | .pathClosed path => ∃ p, getPath s path = some p ∧ p.phase = .finSent
  | .tick => True
  | .drain => True

/-- RFC 8684 sections 3.3.3 and 3.4.2: remove a local advertisement and close
its functioning paths with FIN, retaining a path while data is outstanding. -/
def removeLocal (s : State) (id : Nat) (ids : List UInt8) : State :=
    match getPath s id with
    | none => s
    | some p =>
      let st := emit { s with localAddresses := s.localAddresses.filter (fun a => !ids.contains a.id) }
        { path := id, tuple := p.tuple, seq := p.sndNxt, options := if s.phase == .tcp || s.phase == .infinite then [] else [.removeAddr ids] }
      s.paths.foldl (fun st affected =>
        if !ids.contains affected.localId then st
        else if affected.functioning then
          emit (putPath st { affected with phase := .finSent, sndNxt := affected.sndNxt + 1 })
            { path := affected.id, tuple := affected.tuple, seq := affected.sndNxt, fin := true }
        else reset st affected .unspecified) st

/-- RFC 8684 section 3: every admitted input has one fixed result. -/
noncomputable def act (random : RandomSource) (s : State) : Input → State
  | .listen => { s with phase := .listen }
  | .open tuple =>
    startOpen random s tuple
  | .packet r keep => receive random s r keep
  | .send bytes => { s with sendQueue := s.sendQueue ++ bytes }
  | .dispatch d => dispatch s d
  | .join j => startJoin random s j
  | .receive count => deliver s count
  | .close =>
    if s.phase == .tcp || s.sentInfinite then
      match s.paths.find? (fun p => s.phase == .tcp || s.infinitePath == some p.id) with
      | none => s
      | some p =>
        let s := { s with fin := some (s.sendBase + s.sendQueue.length) }
        if s.sndNxt < s.sendBase + s.sendQueue.length then s
        else emit (putPath s { p with phase := .finSent, sndNxt := p.sndNxt + 1 })
          { path := p.id, tuple := p.tuple, seq := p.sndNxt, fin := true }
    else { s with phase := .closing, fin := some (s.sendBase + s.sendQueue.length) }
  | .fastClose mode => fastClose s mode
  | .advertise id a =>
    match getPath s id with
    | none => s
    | some p =>
      let s := { s with addressPending := s.addressPending ++
        [(a, s.now + s.config.addressRetryMs)], localAddresses := s.localAddresses.filter (·.id != a.addrId) ++
          [{ id := a.addrId, address := a.addr, port := a.port.getD p.tuple.localEnd.port }] }
      emit s { path := id, tuple := p.tuple, seq := p.sndNxt, options := [.addAddr a] }
  | .remove id ids => removeLocal s id ids
  | .addressInvalid path id => removeLocal s path [id]
  | .priority id backup =>
    match getPath s id with
    | none => s
    | some p =>
      let s := putPath s { p with ownBackup := backup }
      emit s { path := id, tuple := p.tuple, seq := p.sndNxt, options := [.prio backup] }
  | .handshakeAckError _ => plain s
  | .tcpRto id milliseconds =>
    match getPath s id with
    | none => s
    | some p =>
      let oldRto := p.rto
      let s := putPath s { p with rto := milliseconds, due := p.due.map (fun due => due - oldRto + milliseconds) }
      let s := if s.dataFinPath == some id then { s with dataFinDue := s.dataFinDue.map (fun due => due - oldRto + milliseconds) } else s
      if s.phase == .fastCloseWait && s.fastPath == some id then
        { s with due := s.due.map (fun due => due - oldRto + milliseconds) }
      else s
  | .tcpProgress id progress =>
    match getPath s id with
    | none => s
    | some p => release (putPath s { p with sndUna := progress.acknowledged, rcvNxt := progress.receiveNext, window := progress.sendWindow })
  | .recoverSingle id =>
    match getPath s id, s.recoverFrom with
    | some p, some cut => recoverSingle s p cut
    | _, _ => s
  | .failed id =>
    match getPath s id with
    | none => s
    | some p =>
      let s := reset s p .unacceptablePerformance
      { s with failedEndpoints := s.failedEndpoints ++ [p.tuple.remoteEnd] }
  | .pathClosed id =>
    match getPath s id with
    | none => s
    | some p =>
      let s := putPath s { p with phase := .closed, functioning := false }
      if s.phase == .tcp || s.receivedInfinite then
        { s with phase := .closed, output := s.output ++ [.closed] }
      else if s.finAcknowledged && s.peerFinAcknowledged &&
          s.paths.all (fun p => p.phase == .closed || p.phase == .failed) then
        { s with phase := .timeWait, due := some (s.now + 2 * s.config.mslMs) }
      else if s.paths.all (fun p => p.phase == .closed || p.phase == .failed) then
        { s with due := some (s.now + s.config.connectionTimeoutMs) }
      else s
  | .tick => tick random s
  | .drain => { s with output := [] }

/-- RFC 8684 section 3.3.3: the DATA_FIN exchange ends the connection even
when individual subflows are still completing their FIN exchanges. -/
def finish (s : State) : State :=
  if s.finAcknowledged && s.peerFinAcknowledged && s.phase != .timeWait && s.phase != .closed then
    { s with phase := .timeWait, due := some (s.now + 2 * s.config.mslMs), output := s.output ++ [.closed] }
  else s

/-- RFC 8684 sections 3.1 to 3.7: timed transition, outputs are queue suffix. -/
def Step (random : RandomSource) (before : State) (time : Nat) (input : Input)
    (after : State) : Prop :=
  before.now ≤ time ∧ (input ≠ .tick → time = before.now) ∧ Allowed random before input ∧
  after = finish (act random { before with now := time } input)

/-- RFC 8684 section 3: a finite state and input trace with exact transitions. -/
structure Event where
  time : Nat
  input : Input
  state : State

/-- RFC 8684 sections 3 to 5: every event obeys the transition relation. -/
def Run (random : RandomSource) (initial : State) : List Event → Prop
  | [] => True
  | e :: rest => Step random initial e.time e.input e.state ∧ Run random e.state rest

/-- RFC 8684 sections 3, 3.3.4, 3.3.7, 4 and 5: concrete adapter invariants.
The packet input is a TCP service event: its TCP segment has already passed
the RFC 9293 state, checksum and sequence tests. The adapter must establish
TCP engine conformance separately and intercept MPTCP options before TCP
ordinary duplicate ACK accounting. These obligations do not admit a caller
provided accept bit. The codec supplies exactly the mirrored decoded values.
-/
structure TcpBinding (trace : List Event) : Prop where
  intercepted : ∀ i before e r keep, trace[i]? = some before → trace[i + 1]? = some e →
    e.input = .packet r keep → congestionEligible r = false →
    .congestionAck r.path r.subAck ∉ e.state.output.drop before.state.output.length
  connectionWindow : ∀ e ∈ trace, e.state.rcvNxt ≤ e.state.receiveEdge
  originalTuple : ∀ i e next, trace[i]? = some e → trace[i + 1]? = some next →
    e.state.original.isSome = true → next.state.original = e.state.original

/-- RFC 8684 section 3.3.6: retransmission on another path never cancels
the original TCP retransmission queue. Acknowledgment or declared failure
is required before any outstanding original transmission can disappear. -/
def RetransmissionIntegrity (trace : List Event) : Prop :=
  ∀ e ∈ trace, ∀ t ∈ e.state.sent, ∀ p, getPath e.state t.path = some p → p.phase ≠ .failed → p.phase ≠ .closed →
    ∀ i, i < t.data.length → p.sndUna ≤ t.ssn + i →
      e.state.sendBase ≤ t.dsn + i ∧
      e.state.sendQueue[t.dsn + i - e.state.sendBase]? = t.data[i]?

/-- RFC 8684 sections 3.2, 3.3.3 and 3.5: a complete observed interval
cannot pass an unserviced deadline. Ticks themselves have no arbitrary grace. -/
def TimersServiced (trace : List Event) : Prop :=
  ∀ i e next, trace[i]? = some e → trace[i + 1]? = some next →
    (expired next.time e.state.due = true ∨ expired next.time e.state.dataFinDue = true ∨
      e.state.paths.any (fun p => expired next.time p.due || expired next.time p.removeDue) = true) →
    next.input = .tick

/-- RFC 8684 sections 3 to 5: protocol conformance is the exact transition
run, concrete lower-layer binding, queue integrity and timer service. -/
def Conforms (random : RandomSource) (c : Config) (keys : List UInt64)
    (trace : List Event) : Prop :=
  ValidConfig c ∧ Run random (Initial c keys) trace ∧
  TcpBinding trace ∧ RetransmissionIntegrity trace ∧ TimersServiced trace

/-- RFC 8684 sections 3.2, 3.3.3, 3.3.6 and 3.5: complete executions have
an advancing millisecond clock, dispatch every enabled queued prefix or end
the connection, and preserve original-path retransmission until ACK/failure.
Application RECEIVE calls return immediately through act; the environment
alone decides whether to issue those calls. Timer service is required by
every finite prefix, so no infinite sequence at one timestamp can hide a
missed deadline. -/
def Progress (random : RandomSource) (events : Nat → Event) : Prop :=
  (∀ time, ∃ n, time ≤ (events n).time) ∧
  (∀ i, (∃ d, DispatchAllowed (events i).state d ∧
      d.dsn = (events i).state.sndNxt ∧ (0 < d.count ∨ d.dataFin = true)) →
    ∃ j, i < j ∧ ((events i).state.sndNxt < (events j).state.sndNxt ∨
      (events j).state.phase = .closed)) ∧
  (∀ i t, t ∈ (events i).state.sent →
    (∃ p, getPath (events i).state t.path = some p ∧ p.phase = .established ∧
      p.sndUna < t.ssn + t.data.length) →
    ∃ j, i < j ∧
      ((events j).state.phase = .closed ∨
       (∃ p, getPath (events j).state t.path = some p ∧
         (p.phase = .failed ∨ p.phase = .closed ∨ t.ssn + t.data.length ≤ p.sndUna)) ∨
       (∃ sent ∈ (events j).state.sent, sent.path = t.path ∧ sent.ssn = t.ssn ∧ sent.data = t.data ∧ t.sentAt < sent.sentAt))) ∧
  (∀ i, ((events i).state.pendingSyn.isSome = true ∨
      (events i).state.pendingOpen.isSome = true ∨
      (events i).state.pendingJoin.isSome = true ∨
      (events i).state.pendingLocalJoin.isSome = true) →
    ∃ j, i < j ∧ (events j).input = .tick ∧
      Allowed random (events (j - 1)).state .tick) ∧
  (∀ i endpoint id, (endpoint, id) ∈ (events i).state.joinRequired →
    ∃ j, i ≤ j ∧
      ((∃ path ∈ (events j).state.paths, path.tuple.remoteEnd = endpoint ∧
          (path.phase = .joinSent ∨ path.phase = .preEstablished ∨ path.phase = .established)) ∨
       endpoint ∈ (events j).state.failedEndpoints ∨
       (∃ a ∈ (events j).state.remoteAddresses, a.id = id ∧ a.permitted = false) ∨
       (events j).state.phase = .closed ∨ (events j).state.phase = .infinite ∨
       (events j).state.phase = .tcp)) ∧
  (∀ i path cut, (events i).state.recoverFrom = some cut →
    (∃ p, getPath (events i).state path = some p ∧ p.phase = .established ∧
      onePath (events i).state path = true) →
    ∃ j, i < j ∧ ((events j).state.sentInfinite = true ∨
      (events j).state.phase = .closed))

/-- RFC 8684 sections 3 to 5: full behavior requires both safety and progress;
Conforms alone judges a finite observation, including an unfinished prefix. -/
def ConformsExecution (random : RandomSource) (c : Config) (keys : List UInt64)
    (events : Nat → Event) : Prop :=
  (∀ n, Conforms random c keys ((List.range n).map events)) ∧ Progress random events

-- RFC 8684 section 3.1 and RFC 6234: deterministic SHA256 known answer.
#guard sha256 "abc".toUTF8.toList ==
  [0xba, 0x78, 0x16, 0xbf, 0x8f, 0x01, 0xcf, 0xea, 0x41, 0x41, 0x40, 0xde, 0x5d, 0xae, 0x22, 0x23, 0xb0, 0x03, 0x61, 0xa3, 0x96, 0x17, 0x7a, 0x9c, 0xb4, 0x10, 0xff, 0x61, 0xf2, 0x00, 0x15, 0xad]

/-! ## RFC examples and rejected runs

Section 3.3.3's ten data octets and one DATA_FIN are represented here
at offsets 80 through 90. The protocol checks the absolute wire DSN
example; the engine closes the queued byte stream at its final offset.
The expected state is written explicitly, independently of `act`.
-/
namespace Examples

private def dataFinBefore : State :=
  { config := {}, phase := .established, sendBase := 80, sndNxt := 80,
    sendQueue := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] }

private def dataFinAfter : State :=
  { dataFinBefore with phase := .closing, fin := some 90 }

private def dataFinRun : List Event :=
  [⟨0, .close, dataFinAfter⟩]

private def badDataFinRun : List Event :=
  [⟨0, .close, { dataFinBefore with phase := .closing, fin := some 89 }⟩]

example (random : RandomSource) : Run random dataFinBefore dataFinRun := by
  simp [Run, Step, Allowed, act, finish, dataFinRun, dataFinBefore, dataFinAfter]

example (random : RandomSource) : ¬ Run random dataFinBefore badDataFinRun := by
  simp [Run, Step, Allowed, act, finish, badDataFinRun, dataFinBefore]

example (random : RandomSource) : ¬ Allowed random dataFinAfter (.send [10]) := by
  simp [Allowed, dataFinAfter, dataFinBefore]

-- Section 3.1's checksum negotiation example: A sends A=0, B sends
-- A=1, so A's final ACK must carry A=1 and both directions use checksums.
private def tuple : Tuple :=
  ⟨⟨.v4 [192, 0, 2, 1], 1234⟩, ⟨.v4 [192, 0, 2, 2], 443⟩⟩

private def synSent : State :=
  { config := { administratorNoChecksum := true }, phase := .synSent,
    localKey := 1, checksums := false,
    paths := [{ id := 0, tuple }] }

private def checksumSynAck : Segment :=
  { path := 0, tuple, syn := true,
    options := [.capable (.synAckV1 ⟨true, false, 1⟩ 2)] }

example : (receiveCapable synSent { id := 0, tuple } checksumSynAck).checksums = true ∧
    (receiveCapable synSent { id := 0, tuple } checksumSynAck).output =
      [.opened tuple true, .transmit
        { path := 0, tuple, options := [.capable (.ackV1 ⟨true, false, 1⟩ 1 2)] }] := by
  decide

-- Section 3.2 Figure 8: the sender's nonce and key precede the peer's.
example : joinMac 1 2 3 4 = hmacSha256
    [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 2]
    [0, 0, 0, 3, 0, 0, 0, 4] := by rfl

-- Section 3.3.1: reordered short DSNs near a wrap retain their era.
example : promote (2 ^ 32 + 2) (2 ^ 32 - 1) 32 = 2 ^ 32 - 1 ∧
    promote (2 ^ 32 - 2) 1 32 = 2 ^ 32 + 1 := by decide

-- Section 3.4.1's refreshed port takes precedence over the initial port.
example : (defaultJoin { dataFinBefore with original := some tuple } 1
    (.v4 [192, 0, 2, 1]) (.v4 [192, 0, 2, 3]) 0 1 (some 8443)).map
      (fun j => j.tuple.remoteEnd.port) = some 8443 := by decide

end Examples
end MptcpSpec
