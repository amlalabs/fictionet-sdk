/-!
# MPTCP option specification

## MUST table

RFC 8684 section 3 and the section 7 assignments are in scope, together
with the RFC 6824 section 3.1 MP_CAPABLE wire forms. Each row identifies
the existing definition stating the obligation; state predicates remain
here until a separate move. Random-source quality is an environment duty,
outside this byte-level specification, as explained below.

| RFC section | MUST or MUST NOT obligation | Definition |
| --- | --- | --- |
| 8684 3 | Do not count signaling duplicate ACKs as congestion; DSS has the section 4 exception | `DupAckCongestionOk` |
| 8684 3 | Validate TCP sequence and ACK before processing signals | `ProcessSignalsOk`, `tcpValid` |
| 8684 3.1 | Reply version does not exceed the offered version | `synAckAnswers`, `ResponderReply` |
| 8684 3.1 | Keep keys unique across current connections | `keyUniqueAcross` |
| 8684 3.1 | Stateless token collision without regeneration falls back without MP_CAPABLE | `statelessServerReply` |
| 8684 3.1 | Include MP_CAPABLE on the first ACK even without data | `InitiatorAck` |
| 8684 3.1 | Stop MPTCP and future options when negotiation is compromised | `StopMptcpWhenCompromised`, `NoMptcpAfterRegularHandshake` |
| 8684 3.1 | Do not establish further subflows until DSS traverses the path | `mayStartSubflows` |
| 8684 3.1 | Send the extensibility bit B as zero | `decodeCapable`, `Encodes` |
| 8684 3.1 | Ignore unrecognized B in a SYN | `CapableErrorReaction` |
| 8684 3.1 | Do not open toward the first source endpoint when C is set | `mayOpenSubflowTo` |
| 8684 3.1 | SHA256-only senders set H and clear D through G | `capableSenderOk` |
| 8684 3.1 | Specify a crypto algorithm; ignore the option if no crypto bit is set | `decodeCapable`, `CapableErrorReaction` |
| 8684 3.1 | Token is the leading 32 digest bits | `token` |
| 8684 3.1 | IDSN is the trailing 64 digest bits | `idsn` |
| 8684 3.1 | Hash keys in network order; trailing bits mean rightmost digest bits | `be64`, `token`, `idsn` |
| 8684 3.1 | Use checksums if either endpoint requires them, including A=0 then A=1 | `checksumsUsed`, `InitiatorAck` |
| 8684 3.1 | Fall back when unwilling to honor the peer's checksum requirement | `ResponderReply`, `InitiatorAck` |
| 8684 3.1 | Respond without MP_CAPABLE when no proposal is supported | `ResponderReply` |
| 8684 3.1 | Missing MP_CAPABLE in SYN/ACK makes a regular TCP session | `handshakeOutcome`, `InitiatorAck` |
| 8684 3.1 | A SYN without MP_CAPABLE gets no MP_CAPABLE in SYN/ACK | `ResponderReply` |
| 8684 3.1 | Missing MP_CAPABLE in the final ACK falls back | `handshakeOutcome` |
| 8684 3.2 | Store Address ID to address mappings, including the initial ID zero | `initialAddrTable`, `PeerAddrTableStored` |
| 8684 3.2 | Send JOIN SYN reserved bits as zero | `senderReservedZero` |
| 8684 3.2 | ACK the final JOIN packet and retransmit it if its ACK is absent | `ResponderJoinFinal`, `PreEstablishedTimeoutOk` |
| 8684 3.2 | Send JOIN ACK reserved bits as zero | `senderReservedZero` |
| 8684 3.2 | Reset unknown-token or refused JOIN | `ResponderJoinReply` |
| 8684 3.2 | Reset JOIN on an incorrect SYN/ACK HMAC | `InitiatorJoinAck` |
| 8684 3.2 | Reset JOIN on an incorrect or missing final HMAC | `ResponderJoinFinal` |
| 8684 3.2 | Reset JOIN when the final ACK is rejected as unexpected | `requiredReaction` |
| 8684 3.2 | Reset JOIN when its SYN/ACK lacks MP_JOIN | `InitiatorJoinAck` |
| 8684 3.2 | Demultiplex JOIN SYNs by token | `JoinDemultiplexed` |
| 8684 3.3 | Send DSS reserved bits as zero | `senderReservedZero` |
| 8684 3.3 | Reset a subflow for an unnegotiated checksum | `ReplyToChecksumPresence` |
| 8684 3.3 | Reset a subflow for a missing negotiated checksum | `ReplyToChecksumPresence` |
| 8684 3.3.1 | Never change a declared mapping | `MappingUnchanged` |
| 8684 3.3.1 | Do not send an Urgent Pointer over data outside one contiguous mapping | `UrgentOk` |
| 8684 3.3.1 | Maintain full 64-bit DSNs internally | `dsnAt`, `Declared` |
| 8684 3.3.1 | Receive both 32-bit and 64-bit DSNs | `seqField`, `decodeDss`, `PromoteDsn` |
| 8684 3.3.1 | Send full-width numbers when wrapping within MSL is possible | `WideWhenWrapRisk` |
| 8684 3.3.1 | Promote short DSNs across wraps | `PromoteDsn` |
| 8684 3.3.1 | Sanity-check wrap promotion against reordering | `PromoteDsn` |
| 8684 3.3.1 | A mapping covers some or all data in its carrying TCP segment | `MappingSenderOk` |
| 8684 3.3.2 | Reply to full-width data with a full-width Data ACK | `DataAckWidthOk` |
| 8684 3.3.2 | Accept either Data ACK width after short-width data | `PromoteDataAck`, `DataAckWidthOk` |
| 8684 3.3.2 | Do not use RCV.WND at connection level without a Data ACK | `UsesRcvWndOk` |
| 8684 3.3.2 | Retain data until acknowledged at connection and every relevant subflow level | `MayFree` |
| 8684 3.3.2 | Accept omission of Data ACK when it has not advanced | `ReactToAckWithoutDataAck` |
| 8684 3.3.3 | Standalone DATA_FIN uses SSN zero, length one and its own DSN | `MappingSenderOk`, `dataFinDsn` |
| 8684 3.3.3 | Do not close all functioning paths while other data is outstanding | `MayCloseAllSubflows` |
| 8684 3.3.3 | Close remaining subflows after DATA_FIN is acknowledged, with the queued-data exception | `ClosesAllAfterDataFinAck`, `CloseAfterDataFinOk` |
| 8684 3.3.4 | Do not shrink the right edge of the connection receive window | `RightEdgeOk` |
| 8684 3.3.5 | Remember each subflow's advertised receive window | `SubflowWindowsStored` |
| 8684 3.3.5 | Send buffer is at least as large as receive buffer | `SendBufferSizeOk` |
| 8684 3.3.6 | Still retransmit original data on its original subflow | `KeepsOriginalRetransmission` |
| 8684 3.3.6 | Keep data until every relevant subflow ACK or failure | `MayFree`, `KeepsOriginalRetransmission` |
| 8684 3.4.1 | Validate TCP before processing address signals | `ProcessSignalsOk` |
| 8684 3.4.1 | Address IDs identify one address for the connection lifetime until removal | `addrIdOk`, `addAddrIdOk` |
| 8684 3.4.1 | Treat advertisements as soft state | `AddAddrReceive`, `PeerAddrTableStored` |
| 8684 3.4.1 | Clear ADD_ADDR reserved bits when sending and ignore them when receiving | `senderReservedZero`, `decodeAddAddr` |
| 8684 3.4.1 | Refresh an existing ID only with the same address | `addAddrIdOk` |
| 8684 3.4.1 | Remove the old ID before replacing its address | `AddrTable.after`, `addAddrIdOk` |
| 8684 3.4.1 | Do not count non-DSS signaling duplicate ACKs as congestion | `DupAckCongestionOk` |
| 8684 3.4.2 | Validate TCP before REMOVE_ADDR | `ProcessSignalsOk` |
| 8684 3.4.2 | Close a functioning subflow using FIN | `CloseFunctioningOk`, `RemoveAddrCloseOk` |
| 8684 3.6 | Clear MP_TCPRST reserved flags when sending and ignore them when receiving | `senderReservedZero`, `decode` |
| 8684 3.7 | Include mappings until a Data ACK confirms the path | `MappingRequiredUntilDataAck` |
| 8684 3.7 | Reset a new subflow lacking Data ACK confirmation | `ReactToAckWithoutDataAck` |
| 8684 3.7 | Drop out of MPTCP and fall back to regular TCP when data is ACKed without a DSS Data ACK on the first subflow before any additional subflow is added | `ReactToAckWithoutDataAck` |
| 8684 3.7 | Discard data at and beyond an MP_FAIL sequence number | `FailedDataDiscarded` |
| 8684 3.7 | Never Data ACK failed data | `FailedDataDiscarded` |
| 8684 3.7 | Answer MP_FAIL with MP_FAIL and revert to regular TCP | `MustAnswerFail` |
| 8684 3.7 | For noncontiguous outstanding data, reset with MP_FAIL and discard failed-path data | `ChecksumFailureHandled`, `AcceptedFromKept` |
| 8684 3.7 | After infinite mapping use only subflow ACKs | `MayFree`, `InfiniteFallbackOk` |
| 8684 3.7 | Never return to MPTCP after fallback | `NoOptionsAfterFallback`, `InfiniteFallbackOk` |
| 8684 3.8, 3.9.3 | Incorrect JOIN handshake resets the subflow | `requiredReaction`, `InitiatorJoinAck`, `ResponderJoinFinal` |
| 6824 3.1 | Send B as zero; ignore a SYN with unknown B; specify a crypto algorithm | `decodeCapable`, `capableSenderOk`, `CapableErrorReaction` |
| 6824 3.1 | SHA1-only v0 wire senders set H and clear C through G | `capableSenderOk` |

The v0 stateful handshake, SHA1 negotiation, stateless key regeneration and
entropy requirements are excluded by the scope below; accepting its key
layouts does not claim v0 endpoint conformance. Sections 3.5 and 7 contain
no uppercase MUST or MUST NOT; their formats and behavior are still stated.

Written from the RFC text alone, independent of any implementation:

* RFC 8684 (Multipath TCP v1), Section 3 and the registries of Section 7.
* RFC 6824 (Multipath TCP v0), Section 3.1: the MP_CAPABLE key forms.

## What this file states

* `decode`: exactly which byte strings are valid MPTCP options (TCP option
  kind 30), what each one means (every field), and which inputs are rejected,
  with which `DecodeError`. Several option forms depend on the SYN and ACK
  flags of the segment that carries them (RFC 8684 §3.1, §3.2), so `decode`
  takes those flags.
* `Encodes`: what a sender may put on the wire for a given option value. It is
  a relation, because the RFC leaves some bits free (reserved bits it gives no
  sender rule for; the "a" and "m" flags of DSS when "A" or "M" is clear).
* The cryptography the options carry: SHA-256 and HMAC-SHA256 (RFC 6234 /
  RFC 2104), the token and IDSN of a key (§3.1), the MP_JOIN HMACs (§3.2), the
  ADD_ADDR HMAC (§3.4.1), and the DSS checksum (§3.3.1).
* The protocol rules that relate options to each other and to the segment
  that carries them: MP_CAPABLE negotiation (§3.1), MP_JOIN authentication and
  the replies it requires (§3.2), DSS mapping and Data ACK rules (§3.3),
  ADD_ADDR / REMOVE_ADDR (§3.4), MP_FASTCLOSE (§3.5), MP_TCPRST (§3.6),
  MP_FAIL and fallback (§3.7), and the error table (§3.8). Where the RFC gives
  the implementation a choice, the rule is a relation listing every allowed
  answer.
* The rules on host state over time, stated over explicit views of that state
  (offsets into the data sequence space, the declared mappings, the send
  buffer, the subflow list): DSN promotion (§3.3.1), mapping immutability
  (§3.3.1), the meaning of the Data ACK (§3.3.2), the connection-level window
  and send-buffer rules (§3.3.2, §3.3.4 to §3.3.6), the Urgent Pointer rule
  (§3.3.1), the DSS checksum check and what a failure obliges (§3.3.1,
  §3.7), closing (§3.3, §3.3.3, §3.5), the TCP validity checks and duplicate-ACK rule
  (§3, §3.4.1, §3.4.2), PRE_ESTABLISHED (§3.2), Address IDs (§3.2, §3.4),
  MP_FASTCLOSE exchanges (§3.5), and the fallback rules (§3.1, §3.7).

## Left out, with reasons

* MPTCP v0 (RFC 6824) beyond the MP_CAPABLE key forms: the task scope names
  only those forms. v0 MP_JOIN, DSS, ADD_ADDR (with its v0 IPVer field),
  MP_PRIO (with its v0 AddrID), the HMAC-SHA1 token and IDSN derivation of v0,
  and the v0 handshake are obsolete (RFC 8684 obsoletes RFC 6824) and outside
  that scope. The host this spec describes speaks v1 only, so it never
  completes a v0 negotiation: the v0 key forms are decoded so that they can be
  recognized and refused. RFC 8684 §3.1 makes this a complete choice. A
  responder that supports none of the proposals "MUST respond without an
  MP_CAPABLE option" (`ResponderReply` requires a v1 SYN/ACK, and a v0 SYN
  allows no reply version above 0). After a v1 SYN, an initiator "MAY choose
  to attempt a connection using MPTCP v0"; this host does not (`InitiatorAck`
  falls back on any SYN/ACK that is not v1). The independent wire encoder
  relation also covers the v0 key forms; choosing a v1 host does not make
  those RFC 6824 wire forms invalid.
* MP_CAPABLE layouts with B = 1: §3.1 says the length and the meaning of bits
  D through H "may be altered by setting B=1" by a future specification, so no
  layout exists to state. `decode` returns `capableExtensibility`, and
  `CapableErrorReaction` states what the receiver does (RFC 8684: ignore the
  option; RFC 6824: ignore the SYN).
* MP_EXPERIMENTAL (subtype 0xf) contents: §7.2 reserves it for private
  experiments and defines no layout; `decode` returns the raw payload.
* Congestion control (§3.3.7): the section has no requirement keyword; it
  names RFC 6356 as "One algorithm" and leaves the choice open. The one
  congestion MUST of the RFC (duplicate ACKs with MPTCP options other than
  DSS, §3 and §3.4.1) is stated.
* Subflow scheduling (§3.3.8): "a host may use any local policy it wishes";
  the only rules are SHOULDs (honour B = 1). The B flag and MP_PRIO are stated.
* The connection state machine of Appendix D: it is outside the scope this
  spec was given (RFC 8684 Section 3). The Section 3 rules that use its states
  (PRE_ESTABLISHED, FASTCLOSE_WAIT, closing, TIME_WAIT by timeout) are stated.
* Heuristics (§3.9): SHOULD and MAY only, except the RST on a failed MP_JOIN,
  which §3.9.3 takes from §3.8 and which is stated.
* Key generation quality (§3.1 "hard to guess", RFC 4086) and nonce quality
  (§3.2): these are properties of a random source, not of bytes on the wire.
  Key uniqueness across a host's current connections is stated
  (`keyUniqueAcross`).
* SHOULD-level advice (two duplicate ACKs, keepalive before REMOVE_ADDR, etc.)
  is not stated as a requirement, except where §3.8 or the text attaches a MUST.
  The MP_TCPRST reason codes the RFC recommends for each RST (§3.2, §3.3,
  §3.3.6, §3.7) are SHOULDs and §3.6 makes the option itself a MAY, so every
  RST rule allows any MP_TCPRST or none. `RstReasonRecommended` names the
  recommended code without making it a requirement.
-/

namespace MptcpSpec

/-! ## Bytes and integers -/

abbrev Bytes := List UInt8

/-- Big-endian (network byte order) value of a byte string. -/
def beNat (bs : Bytes) : Nat := bs.foldl (fun acc b => acc * 256 + b.toNat) 0

/-- The `w` low-order bytes of `n`, most significant first (network byte order). -/
def beBytes (w n : Nat) : Bytes :=
  (List.range w).reverse.map fun i => UInt8.ofNat (n / 256 ^ i % 256)

def be16 (x : UInt16) : Bytes := beBytes 2 x.toNat
def be32 (x : UInt32) : Bytes := beBytes 4 x.toNat
def be64 (x : UInt64) : Bytes := beBytes 8 x.toNat

def u16 (bs : Bytes) : UInt16 := UInt16.ofNat (beNat bs)
def u32 (bs : Bytes) : UInt32 := UInt32.ofNat (beNat bs)
def u64 (bs : Bytes) : UInt64 := UInt64.ofNat (beNat bs)

/-- Bit `i` of an octet, bit 0 being the least significant (rightmost in the
RFC figures). -/
def bit (b : UInt8) (i : Nat) : Bool := b.toNat / 2 ^ i % 2 == 1

/-! ## SHA-256 and HMAC-SHA256 (RFC 6234 §5.1, §6.2; RFC 2104 §2)

RFC 8684 §3.1 and §3.2 name SHA-256 [RFC6234] and HMAC [RFC2104]. They are
written out here so the token, IDSN and HMAC rules are complete statements. -/

namespace Sha256

def K : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

structure State where
  a : UInt32
  b : UInt32
  c : UInt32
  d : UInt32
  e : UInt32
  f : UInt32
  g : UInt32
  h : UInt32

def H0 : State :=
  { a := 0x6a09e667, b := 0xbb67ae85, c := 0x3c6ef372, d := 0xa54ff53a,
    e := 0x510e527f, f := 0x9b05688c, g := 0x1f83d9ab, h := 0x5be0cd19 }

def rotr (x : UInt32) (n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))

/-- RFC 6234 §4.1: append 0x80, zeros, and the 64-bit message length in bits,
so the padded length is a multiple of 64 octets. -/
def pad (msg : Bytes) : Bytes :=
  msg ++ [0x80] ++ List.replicate ((119 - msg.length % 64) % 64) 0 ++ beBytes 8 (msg.length * 8)

def blocks : Nat → Bytes → List Bytes
  | 0, _ => []
  | fuel + 1, l => if l.isEmpty then [] else l.take 64 :: blocks fuel (l.drop 64)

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

def round (s : State) (kt wt : UInt32) : State :=
  let S1 := rotr s.e 6 ^^^ rotr s.e 11 ^^^ rotr s.e 25
  let ch := (s.e &&& s.f) ^^^ ((~~~ s.e) &&& s.g)
  let t1 := s.h + S1 + ch + kt + wt
  let S0 := rotr s.a 2 ^^^ rotr s.a 13 ^^^ rotr s.a 22
  let maj := (s.a &&& s.b) ^^^ (s.a &&& s.c) ^^^ (s.b &&& s.c)
  { a := t1 + S0 + maj, b := s.a, c := s.b, d := s.c,
    e := s.d + t1, f := s.e, g := s.f, h := s.g }

def compress (s : State) (block : Bytes) : State :=
  let w := schedule block
  let r := (List.range 64).foldl (fun st t => round st (K.getD t 0) (w.getD t 0)) s
  { a := s.a + r.a, b := s.b + r.b, c := s.c + r.c, d := s.d + r.d,
    e := s.e + r.e, f := s.f + r.f, g := s.g + r.g, h := s.h + r.h }

end Sha256

/-- SHA-256 digest (32 octets) of a message. -/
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

/-! Known-answer checks of the two primitives (FIPS 180-2 / RFC 6234 and
RFC 4231 test case 1). They are evaluated when the file builds. -/

def hexOf (bs : Bytes) : String :=
  String.join (bs.map fun b =>
    let d := "0123456789abcdef".toList
    String.ofList [d.getD (b.toNat / 16) '0', d.getD (b.toNat % 16) '0'])

#guard hexOf (sha256 "abc".toUTF8.toList) ==
  "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
#guard hexOf (sha256 "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq".toUTF8.toList) ==
  "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
#guard hexOf (hmacSha256 (List.replicate 20 0x0b) "Hi There".toUTF8.toList) ==
  "b0344c61d8db38535ca8afceaf0bf12b881dc200c9833da726e9376c2e32cff7"

/-! ## Option framing (RFC 8684 §3, §7.1, §7.2) -/

/-- §7.1: the TCP option kind assigned to MPTCP. -/
def mptcpKind : Nat := 30

/-- §7.2 subtype values. 0x9 through 0xe are unassigned; 0xf is
MP_EXPERIMENTAL, reserved for private use. -/
def stCapable : Nat := 0x0
def stJoin : Nat := 0x1
def stDss : Nat := 0x2
def stAddAddr : Nat := 0x3
def stRemoveAddr : Nat := 0x4
def stPrio : Nat := 0x5
def stFail : Nat := 0x6
def stFastClose : Nat := 0x7
def stTcpRst : Nat := 0x8
def stExperimental : Nat := 0xf

/-- The TCP header flags of the segment that carries the option. MP_CAPABLE
(§3.1) and MP_JOIN (§3.2) have different forms on SYN, SYN/ACK and ACK. -/
structure SegFlags where
  syn : Bool
  ack : Bool
  rst : Bool
  deriving DecidableEq, Repr

/-! ## Decoded option values -/

/-- MP_CAPABLE v1 flags (RFC 8684 §3.1, Table 3). Bit "B" is not a field: a
decoded option always has B = 0 (B = 1 is `capableExtensibility`). -/
structure FlagsV1 where
  /-- "A": checksum required. -/
  checksumRequired : Bool
  /-- "C": the sender will not accept additional subflows to the source
  address and port; the receiver MUST NOT try to open any toward them. -/
  noNewSubflowsToSource : Bool
  /-- Bits "D" through "H" as a 5-bit number, "H" (HMAC-SHA256) being bit 0. -/
  crypto : Nat
  deriving DecidableEq, Repr

/-- MP_CAPABLE v0 flags (RFC 6824 §3.1). Bits "C" through "H" are the crypto
bits in v0, "H" (HMAC-SHA1) being bit 0. -/
structure FlagsV0 where
  checksumRequired : Bool
  crypto : Nat
  deriving DecidableEq, Repr

/-- The forms of MP_CAPABLE. "Sender" and "receiver" are the sender and
receiver of the segment (§3.1). -/
inductive Capable where
  /-- RFC 8684 §3.1, SYN (A->B), Length = 4. `version` is the requested
  version (≥ 1; a v1 responder answers with a version ≤ it). -/
  | synV1 (version : Nat) (flags : FlagsV1)
  /-- RFC 8684 §3.1, SYN/ACK (B->A), Length = 12: B's key. -/
  | synAckV1 (flags : FlagsV1) (senderKey : UInt64)
  /-- RFC 8684 §3.1, ACK without data (A->B), Length = 20: A's key, B's key. -/
  | ackV1 (flags : FlagsV1) (senderKey receiverKey : UInt64)
  /-- RFC 8684 §3.1, ACK with first data (A->B), Length = 22 (no checksum) or
  24 (checksum). -/
  | ackDataV1 (flags : FlagsV1) (senderKey receiverKey : UInt64)
      (dataLevelLength : UInt16) (checksum : Option UInt16)
  /-- RFC 6824 §3.1, SYN (A->B), Length = 12: A's key. -/
  | synV0 (flags : FlagsV0) (senderKey : UInt64)
  /-- RFC 6824 §3.1, SYN/ACK (B->A), Length = 12: B's key. -/
  | synAckV0 (flags : FlagsV0) (senderKey : UInt64)
  /-- RFC 6824 §3.1, ACK (A->B), Length = 20: A's key, B's key. -/
  | ackV0 (flags : FlagsV0) (senderKey receiverKey : UInt64)
  deriving DecidableEq, Repr

/-- A sequence number field that is either 4 or 8 octets on the wire
(§3.3: flags "a" and "m"). -/
inductive SeqField where
  | short (v : UInt32)
  | long (v : UInt64)
  deriving DecidableEq, Repr

/-- §3.3.1: the Data Sequence Mapping part of DSS. -/
structure Mapping where
  dsn : SeqField
  /-- Relative subflow sequence number (the SYN is 0). -/
  ssn : UInt32
  /-- 0 is the reserved value meaning an infinite mapping. -/
  dataLevelLength : UInt16
  /-- Present iff the option length says so (§3.3). -/
  checksum : Option UInt16
  deriving DecidableEq, Repr

/-- §3.3, Figure 9. -/
structure Dss where
  dataAck : Option SeqField
  mapping : Option Mapping
  /-- Flag "F": DATA_FIN. -/
  dataFin : Bool
  deriving DecidableEq, Repr

/-- §3.4.1: IPv4 (4 octets) or IPv6 (16 octets), told apart by the length. -/
inductive IpAddr where
  | v4 (octets : Bytes)
  | v6 (octets : Bytes)
  deriving DecidableEq, Repr

def IpAddr.bytes : IpAddr → Bytes
  | .v4 o => o
  | .v6 o => o

/-- §3.4.1, Figure 12. -/
structure AddAddr where
  /-- Flag "E": this is the echo of a received ADD_ADDR. -/
  echo : Bool
  addrId : UInt8
  addr : IpAddr
  port : Option UInt16
  /-- Present iff E = 0. -/
  truncHmac : Option UInt64
  deriving DecidableEq, Repr

/-- §3.6 and §7.4 (Table 4). The registry runs to 0xff; codes this RFC does
not define are carried as `other`. -/
inductive TcpRstReason where
  | unspecified
  | mptcpSpecific
  | lackOfResources
  | adminProhibited
  | tooMuchOutstandingData
  | unacceptablePerformance
  | middleboxInterference
  | other (code : UInt8)
  deriving DecidableEq, Repr

def TcpRstReason.ofCode (c : UInt8) : TcpRstReason :=
  match c.toNat with
  | 0 => .unspecified
  | 1 => .mptcpSpecific
  | 2 => .lackOfResources
  | 3 => .adminProhibited
  | 4 => .tooMuchOutstandingData
  | 5 => .unacceptablePerformance
  | 6 => .middleboxInterference
  | _ => .other c

def TcpRstReason.code : TcpRstReason → UInt8
  | .unspecified => 0
  | .mptcpSpecific => 1
  | .lackOfResources => 2
  | .adminProhibited => 3
  | .tooMuchOutstandingData => 4
  | .unacceptablePerformance => 5
  | .middleboxInterference => 6
  | .other c => c

/-- Every MPTCP option this spec decodes. -/
inductive MptcpOption where
  | capable (c : Capable)
  /-- §3.2 Figure 5 (SYN, Length = 12). -/
  | joinSyn (backup : Bool) (addrId : UInt8) (receiverToken : UInt32) (senderNonce : UInt32)
  /-- §3.2 Figure 6 (SYN/ACK, Length = 16): leftmost 64 bits of the HMAC. -/
  | joinSynAck (backup : Bool) (addrId : UInt8) (truncHmac : UInt64) (senderNonce : UInt32)
  /-- §3.2 Figure 7 (ACK, Length = 24): leftmost 160 bits (20 octets) of the
  HMAC. -/
  | joinAck (hmac : Bytes)
  | dss (d : Dss)
  | addAddr (a : AddAddr)
  /-- §3.4.2 Figure 13 (Length = 3 + n, n ≥ 1). -/
  | removeAddr (addrIds : Bytes)
  /-- §3.3.8 Figure 11 (Length = 3). -/
  | prio (backup : Bool)
  /-- §3.7 Figure 16 (Length = 12): always the 64-bit DSN. -/
  | fail (dsn : UInt64)
  /-- §3.5 Figure 14 (Length = 12). -/
  | fastClose (receiverKey : UInt64)
  /-- §3.6 Figure 15 (Length = 4). -/
  | tcpRst (transient : Bool) (reason : TcpRstReason)
  /-- §7.2 subtype 0xf: low nibble of the subtype octet and the octets after
  it; no layout is defined. -/
  | experimental (lowNibble : Nat) (payload : Bytes)
  deriving DecidableEq, Repr

/-! ## Rejections -/

inductive DecodeError where
  /-- Fewer than 3 octets: no Kind, Length and Subtype. -/
  | tooShort
  /-- Kind is not 30 (§7.1). -/
  | notMptcpKind
  /-- The Length octet does not equal the number of octets of the option
  (§3: Length counts Kind and Length). -/
  | lengthFieldMismatch
  /-- RFC 8684 §3 uses TCP options: at most 40 octets fit in the TCP header
  (RFC 9293 §3.1, four-bit Data Offset and 20-octet fixed header). -/
  | optionTooLong
  /-- Subtype 0x9 to 0xe: unassigned (§7.2). -/
  | unassignedSubtype (subtype : Nat)
  /-- MP_CAPABLE on a segment that is none of SYN, SYN/ACK, ACK (§3.1). -/
  | capableBadSegment
  /-- MP_CAPABLE with a version this spec defines no layout for on this
  segment (§3.1: only v1 and the v0 forms of RFC 6824). -/
  | capableUnsupportedVersion (version : Nat)
  /-- MP_CAPABLE with B = 1 (RFC 8684 §3.1, RFC 6824 §3.1): no layout is
  defined. `version` decides the reaction (`CapableErrorReaction`). -/
  | capableExtensibility (version : Nat)
  /-- MP_CAPABLE with all crypto bits 0 (§3.1: D..H in v1; RFC 6824: C..H in
  v0): MUST be treated as invalid and ignored. -/
  | capableNoCrypto
  /-- MP_CAPABLE whose length is not the one for its version and segment. -/
  | capableBadLength
  /-- MP_JOIN on a segment that is none of SYN, SYN/ACK, ACK (§3.2). -/
  | joinBadSegment
  | joinBadLength
  /-- DSS whose length does not match its flags (§3.3). -/
  | dssBadLength
  /-- ADD_ADDR whose length matches no address family and port choice for its
  E flag (§3.4.1). -/
  | addAddrBadLength
  /-- REMOVE_ADDR with no Address ID (§3.4.2: Length = 3 + n, n ≥ 1). -/
  | removeAddrBadLength
  | prioBadLength
  | failBadLength
  | fastCloseBadLength
  | tcpRstBadLength
  deriving DecidableEq, Repr

/-! ## Decoding -/

def flagsV1 (fl : UInt8) : FlagsV1 :=
  { checksumRequired := bit fl 7, noNewSubflowsToSource := bit fl 5, crypto := fl.toNat % 32 }

def flagsV0 (fl : UInt8) : FlagsV0 :=
  { checksumRequired := bit fl 7, crypto := fl.toNat % 64 }

/-- MP_CAPABLE (subtype 0x0). `version` is the low nibble of the subtype octet,
`rest` the octets after it (the flags octet first). Lengths: RFC 8684 §3.1
(v1: SYN 4, SYN/ACK 12, ACK 20, ACK with data 22 or 24) and RFC 6824 §3.1
(v0: SYN 12, SYN/ACK 12, ACK 20). -/
def decodeCapable (ctx : SegFlags) (version : Nat) (rest : Bytes) :
    Except DecodeError MptcpOption :=
  match rest with
  | [] => .error .capableBadLength
  | fl :: body =>
    if ¬(ctx.syn = true ∨ ctx.ack = true) then .error .capableBadSegment
    -- A version above 1 can only be a proposal in a SYN (the responder answers
    -- with a version ≤ the SYN's, §3.1); this host speaks v1 there.
    else if 2 ≤ version ∧ ¬(ctx.syn = true ∧ ctx.ack = false) then
      .error (.capableUnsupportedVersion version)
    else if bit fl 6 then .error (.capableExtensibility version)
    else if version = 0 then
      let f := flagsV0 fl
      if f.crypto = 0 then .error .capableNoCrypto
      else if body.length = 8 ∧ ctx.syn = true ∧ ctx.ack = false then
        .ok (.capable (.synV0 f (u64 body)))
      else if body.length = 8 ∧ ctx.syn = true ∧ ctx.ack = true then
        .ok (.capable (.synAckV0 f (u64 body)))
      else if body.length = 16 ∧ ctx.syn = false ∧ ctx.ack = true then
        .ok (.capable (.ackV0 f (u64 (body.take 8)) (u64 (body.drop 8))))
      else .error .capableBadLength
    else
      let f := flagsV1 fl
      if f.crypto = 0 then .error .capableNoCrypto
      else if body.length = 0 ∧ ctx.syn = true ∧ ctx.ack = false then
        .ok (.capable (.synV1 version f))
      else if body.length = 8 ∧ ctx.syn = true ∧ ctx.ack = true then
        .ok (.capable (.synAckV1 f (u64 body)))
      else if body.length = 16 ∧ ctx.syn = false ∧ ctx.ack = true then
        .ok (.capable (.ackV1 f (u64 (body.take 8)) (u64 ((body.drop 8).take 8))))
      else if body.length = 18 ∧ ctx.syn = false ∧ ctx.ack = true then
        .ok (.capable (.ackDataV1 f (u64 (body.take 8)) (u64 ((body.drop 8).take 8))
          (u16 ((body.drop 16).take 2)) none))
      else if body.length = 20 ∧ ctx.syn = false ∧ ctx.ack = true then
        .ok (.capable (.ackDataV1 f (u64 (body.take 8)) (u64 ((body.drop 8).take 8))
          (u16 ((body.drop 16).take 2)) (some (u16 ((body.drop 18).take 2)))))
      else .error .capableBadLength

/-- MP_JOIN (subtype 0x1), §3.2. `lo` is the low nibble of the subtype octet:
on SYN and SYN/ACK it is (rsv,rsv,rsv,B); on the ACK it starts the 12
reserved bits. -/
def decodeJoin (ctx : SegFlags) (lo : Nat) (rest : Bytes) : Except DecodeError MptcpOption :=
  if ctx.syn = true ∧ ctx.ack = false then
    match rest with
    | aid :: body =>
      if body.length = 8 then
        .ok (.joinSyn (lo % 2 == 1) aid (u32 (body.take 4)) (u32 (body.drop 4)))
      else .error .joinBadLength
    | [] => .error .joinBadLength
  else if ctx.syn = true ∧ ctx.ack = true then
    match rest with
    | aid :: body =>
      if body.length = 12 then
        .ok (.joinSynAck (lo % 2 == 1) aid (u64 (body.take 8)) (u32 (body.drop 8)))
      else .error .joinBadLength
    | [] => .error .joinBadLength
  else if ctx.syn = false ∧ ctx.ack = true then
    match rest with
    | _ :: body => if body.length = 20 then .ok (.joinAck body) else .error .joinBadLength
    | [] => .error .joinBadLength
  else .error .joinBadSegment

def seqField (wide : Bool) (bs : Bytes) : SeqField :=
  if wide then .long (u64 bs) else .short (u32 bs)

/-- DSS (subtype 0x2), §3.3 Figure 9. The flag octet is (rsv,rsv,rsv,F,m,M,a,A).
"a" and "m" only have meaning when "A" or "M" is set; otherwise they are
ignored. The checksum's presence is inferred from the length. Maximum length
is 28. -/
def decodeDss (rest : Bytes) : Except DecodeError MptcpOption :=
  match rest with
  | [] => .error .dssBadLength
  | fl :: body =>
    let fA := bit fl 0
    let fa := bit fl 1
    let fM := bit fl 2
    let fm := bit fl 3
    let fF := bit fl 4
    let ackLen := if fA then (if fa then 8 else 4) else 0
    let dsnLen := if fm then 8 else 4
    let ack := if fA then some (seqField fa (body.take ackLen)) else none
    let mb := body.drop ackLen
    if fM then
      let mapLen := dsnLen + 4 + 2
      let mk (cs : Option UInt16) : Mapping :=
        { dsn := seqField fm (mb.take dsnLen),
          ssn := u32 ((mb.drop dsnLen).take 4),
          dataLevelLength := u16 ((mb.drop (dsnLen + 4)).take 2),
          checksum := cs }
      if body.length = ackLen + mapLen then
        .ok (.dss { dataAck := ack, mapping := some (mk none), dataFin := fF })
      else if body.length = ackLen + mapLen + 2 then
        .ok (.dss { dataAck := ack, mapping := some (mk (some (u16 (mb.drop mapLen)))),
                    dataFin := fF })
      else .error .dssBadLength
    else if body.length = ackLen then
      .ok (.dss { dataAck := ack, mapping := none, dataFin := fF })
    else .error .dssBadLength

/-- ADD_ADDR (subtype 0x3), §3.4.1 Figure 12. `lo` = (rsv,rsv,rsv,E). The
unassigned bits MUST be ignored by the receiver. Address (4 or 16), optional
port (2), and the truncated HMAC (8) iff E = 0. -/
def decodeAddAddr (lo : Nat) (rest : Bytes) : Except DecodeError MptcpOption :=
  match rest with
  | [] => .error .addAddrBadLength
  | aid :: body =>
    let echo := lo % 2 == 1
    let hmacLen := if echo then 0 else 8
    if body.length < hmacLen then .error .addAddrBadLength
    else
      let ap := body.take (body.length - hmacLen)
      let hm := if echo then none else some (u64 (body.drop (body.length - hmacLen)))
      let mk (a : IpAddr) (p : Option UInt16) : MptcpOption :=
        .addAddr { echo := echo, addrId := aid, addr := a, port := p, truncHmac := hm }
      if ap.length = 4 then .ok (mk (.v4 ap) none)
      else if ap.length = 6 then .ok (mk (.v4 (ap.take 4)) (some (u16 (ap.drop 4))))
      else if ap.length = 16 then .ok (mk (.v6 ap) none)
      else if ap.length = 18 then .ok (mk (.v6 (ap.take 16)) (some (u16 (ap.drop 16))))
      else .error .addAddrBadLength

/-- Decode one MPTCP option: `opt` is the whole TCP option, Kind and Length
included (§3, Figure 3). -/
def decode (ctx : SegFlags) (opt : Bytes) : Except DecodeError MptcpOption :=
  match opt with
  | k :: len :: b2 :: rest =>
    if k.toNat ≠ mptcpKind then .error .notMptcpKind
    else if len.toNat ≠ opt.length then .error .lengthFieldMismatch
    else if opt.length > 40 then .error .optionTooLong
    else
      let st := b2.toNat / 16
      let lo := b2.toNat % 16
      if st = stCapable then decodeCapable ctx lo rest
      else if st = stJoin then decodeJoin ctx lo rest
      else if st = stDss then decodeDss rest
      else if st = stAddAddr then decodeAddAddr lo rest
      else if st = stRemoveAddr then
        -- (resvd) nibble: no rule is given; it carries no meaning.
        if rest.length ≥ 1 then .ok (.removeAddr rest) else .error .removeAddrBadLength
      else if st = stPrio then
        if rest.length = 0 then .ok (.prio (lo % 2 == 1)) else .error .prioBadLength
      else if st = stFail then
        match rest with
        | _ :: dsn => if dsn.length = 8 then .ok (.fail (u64 dsn)) else .error .failBadLength
        | [] => .error .failBadLength
      else if st = stFastClose then
        match rest with
        | _ :: key =>
          if key.length = 8 then .ok (.fastClose (u64 key)) else .error .fastCloseBadLength
        | [] => .error .fastCloseBadLength
      else if st = stTcpRst then
        match rest with
        | [r] => .ok (.tcpRst (lo % 2 == 1) (TcpRstReason.ofCode r))
        | _ => .error .tcpRstBadLength
      else if st = stExperimental then .ok (.experimental lo rest)
      else .error (.unassignedSubtype st)
  | _ => .error .tooShort

/-- The byte strings that are valid MPTCP options on a segment with these
flags. -/
def Valid (ctx : SegFlags) (opt : Bytes) : Prop := ∃ m, decode ctx opt = .ok m

/-! ## Sender obligations on the wire -/

/-- Reserved bits the RFC says a sender MUST set to 0. `opt` is the whole
option.

* MP_CAPABLE: B MUST be 0 (§3.1) — already forced by `decode`.
* MP_JOIN SYN and SYN/ACK: the 3 reserved flag bits (§3.2).
* MP_JOIN ACK: the 12 reserved bits (§3.2).
* DSS: the reserved bits (§3.3: "MUST be set to 0").
* ADD_ADDR: the 3 unassigned flag bits (§3.4.1).
* MP_TCPRST: U, V, W (§3.6).

REMOVE_ADDR, MP_PRIO, MP_FAIL and MP_FASTCLOSE mark bits "(resvd)" or
"(reserved)" with no sender rule, so they are free here. -/
def senderReservedZero (ctx : SegFlags) (opt : Bytes) : Prop :=
  match opt with
  | _ :: _ :: b2 :: rest =>
    let st := b2.toNat / 16
    let lo := b2.toNat % 16
    (st = stJoin → ctx.syn = true → lo / 2 = 0) ∧
    (st = stJoin → ctx.syn = false → lo = 0 ∧ rest.head? = some 0) ∧
    (st = stDss → lo = 0 ∧ ∃ fl, rest.head? = some fl ∧ fl.toNat / 32 = 0) ∧
    (st = stAddAddr → lo / 2 = 0) ∧
    (st = stTcpRst → lo / 2 = 0)
  | _ => True

/-- MP_CAPABLE sender rules on the flag octet (§3.1): this specification
defines only "H" (HMAC-SHA256), and "an implementation that only supports
this method MUST set bit H to 1 and bits D through G to 0"; the responder
"responds with only 1 bit set", which for this specification is H; the
version field is 1 for this specification. The v0 key forms use HMAC-SHA1
and crypto bit H alone (RFC 6824 §3.1). Host negotiation below remains v1. -/
def capableSenderOk : Capable → Prop
  | .synV1 v f => v = 1 ∧ f.crypto = 1
  | .synAckV1 f _ => f.crypto = 1
  | .ackV1 f _ _ => f.crypto = 1
  | .ackDataV1 f _ _ _ _ => f.crypto = 1
  | .synV0 f _ | .synAckV0 f _ | .ackV0 f _ _ => f.crypto = 1

/-- RFC 8684 §3.1, §3.3.3 and RFC 6824 §3.1: sender value restrictions
independent of negotiated connection state. -/
def senderValueOk : MptcpOption → Prop
  | .capable c => capableSenderOk c
  | .dss d => d.dataFin = true → ∃ m, d.mapping = some m ∧ m.dataLevelLength ≠ 0
  | _ => True

/-- RFC 8684 §3.1, §3.2, §3.5 to §3.7: segment flags required by the
handshake, reset and failure option forms, independently of connection state. -/
def senderSegmentOk (ctx : SegFlags) : MptcpOption → Prop
  | .capable _ | .joinSyn .. | .joinSynAck .. | .joinAck .. => ctx.rst = false
  | .tcpRst .. => ctx.rst = true
  | .fastClose _ | .fail _ => ctx.syn = false ∧ (ctx.ack = true ∨ ctx.rst = true)
  | _ => True

/-- What a sender may emit for option value `m` on a segment with flags
`ctx`: any byte string that decodes to `m` and keeps the sender rules. The
choices left open are exactly the RFC's: reserved bits with no sender rule,
and "a" / "m" when "A" / "M" is clear. -/
def Encodes (ctx : SegFlags) (m : MptcpOption) (opt : Bytes) : Prop :=
  decode ctx opt = .ok m ∧ senderReservedZero ctx opt ∧ senderValueOk m ∧ senderSegmentOk ctx m

/-- RFC 8684 §3: multiple options compete with regular TCP options for header
space. RFC 9293 §3.1 permits at most 40 option octets including padding.
The RFC specifies no generic ordering or uniqueness restriction on MPTCP
subtypes; the per-message and mapping consistency rules still apply. -/
def EncodesOptions (ctx : SegFlags) (values : List MptcpOption) (wire : List Bytes)
    (otherOptionsAndPadding : Bytes) : Prop :=
  values.length = wire.length ∧ (∀ p ∈ values.zip wire, Encodes ctx p.1 p.2) ∧
    (wire.map List.length).sum + otherOptionsAndPadding.length ≤ 40 ∧
    ((wire.map List.length).sum + otherOptionsAndPadding.length) % 4 = 0

/-! ## Keys, tokens and IDSNs (§3.1) -/

/-- §3.1: with HMAC-SHA256 selected, the token MUST be the most significant
32 bits of SHA-256 of the key, the key hashed in network byte order. -/
def token (key : UInt64) : UInt32 := u32 ((sha256 (be64 key)).take 4)

/-- §3.1, §3.3.1: the IDSN MUST be the least significant (rightmost) 64 bits
of SHA-256 of the key. -/
def idsn (key : UInt64) : UInt64 := u64 ((sha256 (be64 key)).drop 24)

/-- §3.1: a key MUST be unique for the sending host across all its current
MPTCP connections. -/
def keyUniqueAcross (current : List UInt64) (key : UInt64) : Prop := key ∉ current

/-- §3.1, stateless server: if its token is not unique and it has no way to
generate another verifiable key, the connection MUST fall back to regular
TCP by not sending MP_CAPABLE in the SYN/ACK. -/
def statelessServerReply (localTokens : List UInt32) (key : UInt64) (canRegenerate : Bool)
    (reply : Option Capable) : Prop :=
  (token key ∈ localTokens ∧ canRegenerate = false) → reply = none

/-- The segment a DSS (or MP_CAPABLE with data) arrives on or is sent on. -/
structure SegmentView where
  flags : SegFlags
  /-- Unwrapped relative subflow position of the first payload octet (the SYN
  is 0). Its low 32 bits are the relative TCP sequence number. Keeping the
  position distinguishes lawful sequence-number reuse (§3.3.1). -/
  relSeq : Nat
  payload : Bytes

/-! ## MP_CAPABLE negotiation (§3.1) -/

def Capable.version : Capable → Nat
  | .synV1 v _ => v
  | .synAckV1 .. | .ackV1 .. | .ackDataV1 .. => 1
  | .synV0 .. | .synAckV0 .. | .ackV0 .. => 0

def Capable.checksumRequired : Capable → Bool
  | .synV1 _ f | .synAckV1 f _ | .ackV1 f _ _ | .ackDataV1 f _ _ _ _ => f.checksumRequired
  | .synV0 f _ | .synAckV0 f _ | .ackV0 f _ _ => f.checksumRequired

def Capable.crypto : Capable → Nat
  | .synV1 _ f | .synAckV1 f _ | .ackV1 f _ _ | .ackDataV1 f _ _ _ _ => f.crypto
  | .synV0 f _ | .synAckV0 f _ | .ackV0 f _ _ => f.crypto

/-- Key a SYN/ACK form declares (B's key). -/
def Capable.synAckKey? : Capable → Option UInt64
  | .synAckV1 _ k | .synAckV0 _ k => some k
  | _ => none

/-- Keys a third-packet form carries: (A's key, echoed B's key). -/
def Capable.ackKeys? : Capable → Option (UInt64 × UInt64)
  | .ackV1 _ a b | .ackDataV1 _ a b _ _ | .ackV0 _ a b => some (a, b)
  | _ => none

def exactlyOneBit (n : Nat) : Bool := n != 0 && n &&& (n - 1) == 0

/-- §3.1: whether a SYN/ACK MP_CAPABLE `sa` is a valid answer to the SYN's
MP_CAPABLE `syn`, for this v1-only host.

* It is a SYN/ACK form (it carries B's key).
* Its version is 1 (this host completes only v1, see the header) and "MUST be
  equal to or lower than the version number indicated in the initial
  MP_CAPABLE".
* "The responder responds with only 1 bit set -- this is the chosen
  algorithm", chosen from the initiator's proposal: for the same version the
  bit is H, the only implemented algorithm, and is one the SYN set.
  (A SYN with a higher version may lay out its crypto
  bits differently, so the bit is not compared then.) -/
def synAckAnswers (syn sa : Capable) : Bool :=
  (match syn with | .synV1 .. => true | _ => false) &&
    sa.synAckKey?.isSome && sa.version == 1 && decide (sa.version ≤ syn.version) &&
    sa.crypto == 1 && (sa.version != syn.version || sa.crypto &&& syn.crypto == sa.crypto)

/-- A host's MPTCP policy, the inputs the RFC leaves to the host. -/
structure HostPolicy where
  /-- Versions it supports. -/
  versions : List Nat
  /-- Crypto bits it supports, per version, as a bit mask in that version's
  layout. -/
  crypto : Nat → Nat
  /-- Whether it sets A in its own SYN or SYN/ACK. -/
  wantsChecksum : Bool
  /-- Whether it will use checksums when the peer requires them. If not, a
  received A = 1 makes it fall back (§3.1). -/
  acceptsChecksum : Bool

/-- §3.1: the replies a responder may send on the SYN/ACK, given the
MP_CAPABLE (if any) in the SYN.

* No MP_CAPABLE in the SYN: the SYN/ACK MUST NOT contain one.
* A SYN/ACK MP_CAPABLE is a valid answer (`synAckAnswers`: v1, a version ≤
  the SYN's, exactly one crypto bit set and, for the same version, a bit the
  initiator proposed), and the responder supports that bit. A v0 SYN thus
  allows no MP_CAPABLE reply from this v1-only host.
* If the responder supports none of the proposals, it MUST respond without
  MP_CAPABLE.
* If A = 1 is received by a host that does not want checksums, it MUST fall
  back by ignoring the option: no MP_CAPABLE in the reply.
* Its own A bit is its own requirement (if either host requires checksums
  they are used).
* Omitting MP_CAPABLE (regular TCP) is always allowed. -/
def ResponderReply (p : HostPolicy) (syn : Option Capable) (reply : Option Capable) : Prop :=
  match syn, reply with
  | _, none => True
  | none, some _ => False
  | some s, some r =>
    synAckAnswers s r = true ∧ r.version ∈ p.versions ∧
    r.crypto &&& p.crypto r.version ≠ 0 ∧
    (s.checksumRequired = true → p.acceptsChecksum = true) ∧
    r.checksumRequired = p.wantsChecksum

/-- §3.1: checksums are used iff either host set A in its SYN or SYN/ACK. -/
def checksumsUsed (syn synAck : Capable) : Bool := syn.checksumRequired || synAck.checksumRequired

/-- §3.1: what the initiator may put on its third packet (the first ACK, or
the first ACK with data), given its SYN and the SYN/ACK.

* If the SYN/ACK has no MP_CAPABLE the session MUST operate as regular TCP:
  no MP_CAPABLE on the ACK.
* If the SYN/ACK's MP_CAPABLE is not a valid answer to the SYN
  (`synAckAnswers`: several crypto bits or none it can use, a bit A never
  proposed, a version above the SYN's, or a version this host does not
  complete), the negotiation has failed: the responder "responds with only 1
  bit set -- this is the chosen algorithm", and "If at any point in the
  handshake either party thinks the MPTCP negotiation is compromised ... the
  host MUST stop using MPTCP and no longer include MPTCP options in future TCP
  packets". No MP_CAPABLE on the ACK, so the session is regular TCP.
* If A = 1 arrives at a host that does not want checksums it MUST fall back,
  ignoring the option as invalid.
* Otherwise the third packet MUST carry MP_CAPABLE ("it MUST include the
  MP_CAPABLE on the first ACK"), in the negotiated version's ACK form, with
  A's key, B's key echoed, and A equal to the checksum decision ("the
  initiator will set A=1 in the ACK"). Data parameters (Length 22/24) are used
  iff the packet carries the first data, and the checksum is present iff
  checksums are used (§3.3: missing or unexpected checksums are a protocol
  violation). -/
def InitiatorAck (p : HostPolicy) (keyA : UInt64) (syn : Capable) (synAck : Option Capable)
    (carriesData : Bool) (ack : Option Capable) : Prop :=
  match synAck with
  | none => ack = none
  | some sa =>
    if synAckAnswers syn sa = false then ack = none
    else if sa.checksumRequired = true ∧ p.acceptsChecksum = false then ack = none
    else
      ∃ a, ack = some a ∧
        a.version = sa.version ∧
        a.crypto = sa.crypto ∧
        a.ackKeys? = (sa.synAckKey?.map fun kb => (keyA, kb)) ∧
        a.checksumRequired = checksumsUsed syn sa ∧
        (match a with
         | .ackV1 .. => carriesData = false
         | .ackDataV1 _ _ _ _ cs => carriesData = true ∧ (cs.isSome = checksumsUsed syn sa)
         | _ => False)

/-- §3.1: A's first data when its third packet carried no data. "If A does not
immediately have data to send, it MUST include the MP_CAPABLE on the first ACK,
but without the additional data parameters. When A does have data to send, it
must repeat the sending of the MP_CAPABLE option from the first ACK, with
additional data parameters. This MP_CAPABLE option is used in place of the
DSS". The repeat is what delivers A's key reliably. The one case where it is
not needed is when B's MPTCP data already confirms receipt: "If B has data to
send first, then the reliable delivery of the ACK + MP_CAPABLE is ensured by
the receipt of this data with an MPTCP Data Sequence Signal (DSS) option
(Section 3.3) containing a DATA_ACK for the MP_CAPABLE", and A uses MP_CAPABLE
with data "before it had received anything from B" (also Appendix E: "the
presence of the DSS option implicitly confirms the receipt of the
MP_CAPABLE").

`thirdPacket` is the MP_CAPABLE A sent on its first ACK, `dataAckFromB`
whether A has received a DSS with a Data ACK from B, and `seg` a data segment A
sends on the first subflow. A segment that starts at the first data octet
(relative subflow sequence number 1; this is the first data packet, its
retransmissions and its segmentation-offload copies) carries the MP_CAPABLE of
the first ACK again (same flags, so A equals the checksum decision, and the
same keys) with the data parameters, the checksum present iff checksums are
used. -/
def InitiatorFirstDataOk (thirdPacket : Capable) (dataAckFromB : Bool) (seg : SegmentView)
    (opts : List MptcpOption) : Prop :=
  match thirdPacket with
  | .ackV1 f ka kb =>
    dataAckFromB = false → seg.payload ≠ [] → seg.relSeq = 1 →
      ∃ len cs, MptcpOption.capable (.ackDataV1 f ka kb len cs) ∈ opts ∧
        cs.isSome = f.checksumRequired
  | _ => True

/-- The outcome of the first-subflow handshake. -/
inductive HandshakeOutcome where
  | regularTcp
  | mptcp (version : Nat) (checksums : Bool) (keyA keyB : UInt64)
  deriving DecidableEq, Repr

/-- §3.1, §3.7: MPTCP is in use only if all three packets carry MP_CAPABLE;
if the SYN/ACK lacks it the session MUST be regular TCP; if the third packet
lacks it the session MUST fall back. The keys come from the SYN/ACK and the
ACK.

The handshake also has to be consistent, or the negotiation is compromised and
"the host MUST stop using MPTCP" (§3.1):

* the SYN/ACK is a valid answer to the SYN (`synAckAnswers`: v1, one crypto
  bit, chosen from the proposal);
* the ACK echoes B's key and has B's version;
* the ACK's A bit is the checksum decision: "This decision is confirmed by the
  setting of the 'A' bit in the third packet (the ACK) of the handshake ...
  the initiator will set A=1 in the ACK". An A bit that does not confirm it
  is a corrupted option.

What a host sends once the outcome is regular TCP is
`NoMptcpAfterRegularHandshake`. -/
def handshakeOutcome (syn synAck ack : Option Capable) : HandshakeOutcome :=
  match syn, synAck, ack with
  | some s, some sa, some a =>
    match a.ackKeys?, sa.synAckKey? with
    | some (ka, kb), some kb' =>
      if synAckAnswers s sa = true ∧ kb = kb' ∧ a.version = sa.version ∧
          a.crypto = sa.crypto ∧ a.checksumRequired = checksumsUsed s sa then
        .mptcp a.version (checksumsUsed s sa) ka kb
      else .regularTcp
    | _, _ => .regularTcp
  | _, _, _ => .regularTcp

/-- Where an MP_CAPABLE is on the connection (§3.1). -/
inductive CapablePlace where
  /-- The SYN of the first subflow (and its retransmissions). -/
  | firstSyn
  /-- The SYN/ACK of the first subflow. -/
  | firstSynAck
  /-- The third packet of the first subflow's handshake (the first ACK). -/
  | firstAck
  /-- The initiator's first data packet, its retransmissions, and all its
  segmentation-offload copies (§3.1). A copy need not start at SSN 1: it can
  carry a later slice of the original mapping. -/
  | firstData
  /-- Any other segment: every segment of an MP_JOIN subflow, and every other
  segment of the first subflow. -/
  | other
  deriving DecidableEq, Repr

/-- §3.1: the MP_CAPABLE forms each place may carry. "The MP_CAPABLE option is
carried on the SYN, SYN/ACK, and ACK packets that start the first subflow of an
MPTCP connection, as well as the first packet that carries data, if the
initiator wishes to send first", and "The MP_CAPABLE option is only used in the
first subflow of a connection, in order to identify the connection; all
subsequent subflows will use the MP_JOIN option". -/
def capableFits : CapablePlace → Capable → Bool
  | .firstSyn, .synV1 .. | .firstSyn, .synV0 .. => true
  | .firstSynAck, .synAckV1 .. | .firstSynAck, .synAckV0 .. => true
  | .firstAck, .ackV1 .. | .firstAck, .ackDataV1 .. | .firstAck, .ackV0 .. => true
  | .firstData, .ackDataV1 .. => true
  | _, _ => false

def MptcpOption.isJoin : MptcpOption → Bool
  | .joinSyn .. | .joinSynAck .. | .joinAck .. => true
  | _ => false

/-- §3.1: a host sends MP_CAPABLE only in the places above, in the form for
the place, and never beside an MP_JOIN (a segment is on the first subflow or on
a joined one, not both). -/
def CapableSendOk (place : CapablePlace) (opts : List MptcpOption) : Prop :=
  ∀ c, MptcpOption.capable c ∈ opts →
    capableFits place c = true ∧ ∀ o ∈ opts, o.isJoin = false

/-- §3.1: an MP_CAPABLE has a use only in the places above; anywhere else
(on an MP_JOIN subflow, beside an MP_JOIN, or on a later segment of the first
subflow) the RFC gives it none, so the receiver does not act on it: it changes
no key, version, flag, mapping or negotiation state. -/
def CapableReceiveOk (place : CapablePlace) (opts : List MptcpOption) (c : Capable)
    (actedOn : Bool) : Prop :=
  actedOn = true → MptcpOption.capable c ∈ opts ∧
    capableFits place c = true ∧ ∀ o ∈ opts, o.isJoin = false

/-- §3.1 flag "C": if the peer set C in its MP_CAPABLE, this host MUST NOT try
to open additional subflows toward the peer's source address and port of the
first subflow. -/
def mayOpenSubflowTo (peerSetC : Bool) (towardFirstSubflowSource : Bool) : Prop :=
  peerSetC = true → towardFirstSubflowSource = false

/-- §3.1: the responder (B) checks that the echoed key is its own. What a host
must do when it is not, or the negotiation is otherwise compromised, is
`StopMptcpWhenCompromised`. -/
def responderAcceptsAck (keyB : UInt64) (ack : Capable) : Prop :=
  ∃ ka, ack.ackKeys? = some (ka, keyB)

/-- An echoed key that is not B's own: the options were corrupted on the path. -/
def echoMismatch (keyB : UInt64) (ack : Capable) : Bool :=
  match ack.ackKeys? with
  | some (_, kb) => kb != keyB
  | none => false

/-- §3.1 (last paragraph) and §3.3.1: the SYN with MP_CAPABLE occupies the
first octet of data sequence space, so the first data octet of a host has
DSN = IDSN + 1; the SYN has relative subflow sequence number 0, so that octet
has SSN 1. The data parameters of an MP_CAPABLE ACK are "semantically
equivalent to those in a DSS option": this is the mapping they declare. -/
def capableDataMapping (keyA : UInt64) : Capable → Option Mapping
  | .ackDataV1 _ ka _ len cs =>
    if ka = keyA then
      some { dsn := .long (idsn ka + 1), ssn := 1, dataLevelLength := len, checksum := cs }
    else none
  | _ => none

/-- §3.1: new subflows MUST NOT be established until a DSS option has been
received across the path. -/
def mayStartSubflows (dssReceivedOnPath : Bool) : Prop := dssReceivedOnPath = true

/-! ## MP_JOIN (§3.2) -/

/-- §3.2: HMAC with key (own key ++ peer key) over (own nonce ++ peer nonce).
HMAC-A = HMAC(Key-A + Key-B, R-A + R-B); HMAC-B = HMAC(Key-B + Key-A, R-B + R-A). -/
def joinHmac (ownKey peerKey : UInt64) (ownNonce peerNonce : UInt32) : Bytes :=
  hmacSha256 (be64 ownKey ++ be64 peerKey) (be32 ownNonce ++ be32 peerNonce)

/-- §3.2: the SYN/ACK carries the leftmost 64 bits of HMAC-B. -/
def joinSynAckHmac (keyB keyA : UInt64) (nonceB nonceA : UInt32) : UInt64 :=
  u64 ((joinHmac keyB keyA nonceB nonceA).take 8)

/-- §3.2: the ACK carries the leftmost 160 bits (20 octets) of HMAC-A. -/
def joinAckHmac (keyA keyB : UInt64) (nonceA nonceB : UInt32) : Bytes :=
  (joinHmac keyA keyB nonceA nonceB).take 20

/-- Connection state an MP_JOIN exchange is checked against. -/
structure JoinKeys where
  /-- The initiator of the new subflow (A). -/
  keyA : UInt64
  /-- The responder (B). -/
  keyB : UInt64

/-- RFC 8684 §3.2: MP_JOIN SYN demultiplexing selects an existing connection
by the receiving host's token, independently of the TCP destination port.
Colliding tokens may select a candidate, but its keys must then pass the
MP_JOIN HMAC exchange. Unknown tokens select no connection. -/
def JoinDemultiplexed (connections : List JoinKeys) (syn : MptcpOption)
    (selected : Option JoinKeys) : Prop :=
  match syn with
  | .joinSyn _ _ tok _ =>
    match selected with
    | none => ¬ ∃ k ∈ connections, token k.keyB = tok
    | some k => k ∈ connections ∧ token k.keyB = tok
  | _ => selected = none

/-- RFC 8684 §3.2: TCP's five-tuple, with the protocol fixed to TCP. -/
structure SubflowTuple where
  localAddress : IpAddr
  remoteAddress : IpAddr
  localPort : UInt16
  remotePort : UInt16
  deriving DecidableEq, Repr

/-- RFC 8684 §3.2: after authentication, the subflow tuple is bound to the
connection's local token. Established packets use that binding, not a new
lookup by destination port or a new token taken from the packet. `bindings`
contains the authenticated, live subflows and their local tokens. -/
def EstablishedDemultiplexed (bindings : List (SubflowTuple × UInt32))
    (flow : SubflowTuple) (selected : Option UInt32) : Prop :=
  match selected with
  | none => ¬ ∃ t, (flow, t) ∈ bindings
  | some t => (flow, t) ∈ bindings ∧ ∀ u, (flow, u) ∈ bindings → u = t

/-- §3.2: the MP_JOIN SYN that A sends carries Token-B (the token the receiver
uses for the connection). -/
def joinSynOk (k : JoinKeys) : MptcpOption → Prop
  | .joinSyn _ _ tok _ => tok = token k.keyB
  | _ => False

/-- §3.2: B's SYN/ACK carries the truncated HMAC-B over R-B, R-A. -/
def joinSynAckOk (k : JoinKeys) (nonceA : UInt32) : MptcpOption → Prop
  | .joinSynAck _ _ h nB => h = joinSynAckHmac k.keyB k.keyA nB nonceA
  | _ => False

/-- §3.2: A's ACK carries the truncated HMAC-A over R-A, R-B. -/
def joinAckOk (k : JoinKeys) (nonceA nonceB : UInt32) : MptcpOption → Prop
  | .joinAck h => h = joinAckHmac k.keyA k.keyB nonceA nonceB
  | _ => False

/-- The recommended reason code on a RST, a SHOULD and not a requirement:
§3.6 says "the TCP RST packet MAY include the MP_TCPRST option", and each
section that names a code says "should" or "SHOULD" (§3.2 "should be
included", "SHOULD send an MP_TCPRST option ... 'MPTCP-specific error'"; §3.3
"SHOULD be accompanied by"; §3.3.6 "SHOULD be accompanied by an 'Unacceptable
performance'"; §3.7 "SHOULD contain ... 'Middlebox interference'"). Every RST
rule in this file therefore allows any MP_TCPRST reason, or none. -/
def RstReasonRecommended (reason : TcpRstReason) (opts : List MptcpOption) : Prop :=
  ∃ t, MptcpOption.tcpRst t reason ∈ opts

/-- A reply segment: a RST with options, or a non-RST segment with options. -/
inductive Reply where
  | rst (opts : List MptcpOption)
  | segment (flags : SegFlags) (opts : List MptcpOption)
  deriving Repr

/-- §3.2, §3.8: B's reply to a SYN carrying MP_JOIN.

* Unknown token, or local policy refuses: B MUST reply with a RST. Any
  MP_TCPRST reason, or none, is allowed (an "Administratively prohibited" code
  "should be included", a SHOULD; "Lack of resources" fits a subflow limit).
* Known token: B SHOULD reply with a SYN/ACK carrying MP_JOIN with its nonce
  and the truncated HMAC-B; refusing with a RST stays allowed by local policy. -/
def ResponderJoinReply (knownTokens : List UInt32) (keysFor : UInt32 → Option JoinKeys)
    (syn : MptcpOption) (reply : Reply) (acceptByPolicy : Bool) : Prop :=
  (∀ tok, tok ∈ knownTokens ↔ ∃ k, keysFor tok = some k ∧ token k.keyB = tok) ∧
  match syn with
  | .joinSyn _ _ tok nA =>
    let refuse := match reply with
      | .rst _ => True
      | .segment .. => False
    if tok ∈ knownTokens ∧ acceptByPolicy = true then
      refuse ∨
      (match reply, keysFor tok with
       | .segment f opts, some k =>
         token k.keyB = tok ∧ f.syn = true ∧ f.ack = true ∧ f.rst = false ∧
           ∃ o ∈ opts, joinSynAckOk k nA o
       | _, _ => False)
    else refuse
  | _ => True

/-- §3.2, §3.8: A's reaction to the SYN/ACK of its MP_JOIN SYN. If the SYN/ACK
has no MP_JOIN, or its HMAC is not the expected one, A MUST close the subflow
with a RST (an MP_TCPRST "MPTCP-specific error" is a SHOULD). Otherwise A
sends the ACK with the 160-bit HMAC-A and no data. Sending it places the
subflow in PRE_ESTABLISHED; the rules for A's later segments until B's ACK
arrives are `joinInitiatorStep`, `PreEstablishedSendOk` and
`PreEstablishedTimeoutOk`. -/
def InitiatorJoinAck (k : JoinKeys) (nonceA : UInt32) (synAckOpts : List MptcpOption)
    (reply : Reply) (replyPayload : Bytes) : Prop :=
  match synAckOpts.find? (fun o => match o with | .joinSynAck .. => true | _ => false) with
  | some (.joinSynAck _ _ h nB) =>
    if joinSynAckHmac k.keyB k.keyA nB nonceA = h then
      match reply with
      | .segment f opts =>
        f.syn = false ∧ f.ack = true ∧ f.rst = false ∧ replyPayload = [] ∧
          ∃ x ∈ opts, joinAckOk k nonceA nB x
      | .rst _ => False
    else
      match reply with
      | .rst _ => True
      | .segment .. => False
  | _ =>
    match reply with
    | .rst _ => True
    | .segment .. => False

/-- §3.2, §3.8: B's reaction to the third packet. If the MP_JOIN is missing
from the ACK or the HMAC is not the expected one, B MUST close the subflow
with a RST. Otherwise receipt MUST trigger a regular TCP ACK. -/
def ResponderJoinFinal (k : JoinKeys) (nonceA nonceB : UInt32) (ackOpts : List MptcpOption)
    (reply : Reply) : Prop :=
  ((∃ o ∈ ackOpts, joinAckOk k nonceA nonceB o) →
    match reply with
    | .segment f _ => f.ack = true ∧ f.syn = false ∧ f.rst = false
    | .rst _ => False) ∧
  ((¬∃ o ∈ ackOpts, joinAckOk k nonceA nonceB o) →
    match reply with
    | .rst _ => True
    | .segment .. => False)

/-- §3.2: A's state on a new subflow after it sends the third packet
(ACK + MP_JOIN with HMAC-A). -/
inductive JoinInitiatorState where
  | preEstablished
  | established
  deriving DecidableEq, Repr

/-- §3.2: "sending the ACK/MP_JOIN packet places the subflow in the
PRE_ESTABLISHED state, and it moves to the ESTABLISHED state only on receipt
of an ACK from the receiver". `ackFromB` is whether the segment A just received
on the subflow is an acceptable ACK from B (it acknowledges the third packet). -/
def joinInitiatorStep (st : JoinInitiatorState) (ackFromB : Bool) : JoinInitiatorState :=
  match st with
  | .preEstablished => if ackFromB then .established else .preEstablished
  | .established => .established

/-- §3.2: "It is not permissible to send data while in the PRE_ESTABLISHED
state": every segment A sends on the subflow in that state has no payload. -/
def PreEstablishedSendOk (st : JoinInitiatorState) (payload : Bytes) : Prop :=
  st = .preEstablished → payload = []

/-- §3.2: the third packet "MUST be retransmitted if this ACK is not
received". When A's retransmission timer for it expires in PRE_ESTABLISHED,
what A sends is the third packet again: an ACK without SYN, without data, with
the MP_JOIN carrying the same HMAC-A. The one other allowed action is TCP's
own: aborting the subflow with a RST once the retransmission limit is reached
(RFC 9293 §3.8.3, threshold R2). -/
def PreEstablishedTimeoutOk (k : JoinKeys) (nonceA nonceB : UInt32) (action : Reply)
    (payload : Bytes) (retransmitLimitReached : Bool) : Prop :=
  match action with
  | .segment f opts =>
    f.syn = false ∧ f.ack = true ∧ f.rst = false ∧ payload = [] ∧
      ∃ o ∈ opts, joinAckOk k nonceA nonceB o
  | .rst _ => retransmitLimitReached = true

/-! ## DSS (§3.3) -/

/-- The octets of subflow data a mapping covers: the Data-Level Length minus
the DATA_FIN octet, which is in the Data-Level Length but not at the subflow
level (§3.3.3). -/
def subflowLength (m : Mapping) (dataFin : Bool) : Nat :=
  m.dataLevelLength.toNat - (if dataFin then 1 else 0)

def SeqField.wide : SeqField → Bool
  | .short _ => false
  | .long _ => true

def SeqField.low32 : SeqField → Nat
  | .short v => v.toNat
  | .long v => v.toNat % 2 ^ 32

/-- Ones'-complement sum of 16-bit big-endian words, an odd final octet padded
with zero (RFC 793 checksum arithmetic). The result is < 2^16. -/
def onesSum (bs : Bytes) : Nat :=
  let rec go : Bytes → Nat → Nat
    | [], acc => acc
    | [b], acc => let s := acc + b.toNat * 256; s % 65536 + s / 65536
    | b0 :: b1 :: t, acc =>
      let s := acc + b0.toNat * 256 + b1.toNat
      go t (s % 65536 + s / 65536)
  go bs 0

/-- §3.3.1 Figure 10: the pseudo-header, the DSN always as 64 bits. -/
def pseudoHeader (dsn64 : UInt64) (ssn : UInt32) (dll : UInt16) : Bytes :=
  be64 dsn64 ++ be32 ssn ++ be16 dll ++ [0, 0]

/-- §3.3.1: the DSS checksum is the standard TCP checksum (ones' complement of
the ones'-complement sum) over the pseudo-header and the data the mapping
covers. -/
def dssChecksum (dsn64 : UInt64) (ssn : UInt32) (dll : UInt16) (data : Bytes) : UInt16 :=
  UInt16.ofNat (65535 - onesSum (pseudoHeader dsn64 ssn dll ++ data))

/-- RFC 8684 §3.3.1: a receiver's checksum test is the ones'-complement sum
over pseudo-header, checksum and data. The checksum is an aligned 16-bit word;
only the final data octet is padded when the payload has odd length.
What a receiver must do when it fails is `ChecksumFailureHandled`. -/
def dssChecksumValid (dsn64 : UInt64) (ssn : UInt32) (dll : UInt16) (data : Bytes)
    (cs : UInt16) : Prop :=
  onesSum (pseudoHeader dsn64 ssn dll ++ be16 cs ++ data) = 65535

/-- RFC 8684 §3.3.1: checksum verification is a decidable arithmetic test. -/
instance (dsn64 : UInt64) (ssn : UInt32) (dll : UInt16) (data : Bytes) (cs : UInt16) :
    Decidable (dssChecksumValid dsn64 ssn dll data cs) :=
  inferInstanceAs (Decidable (onesSum (pseudoHeader dsn64 ssn dll ++ be16 cs ++ data) = 65535))

-- RFC 8684 §3.3.1: odd and even payloads verify, and corruption fails.
#guard decide (dssChecksumValid 0 1 1 [0x12] (dssChecksum 0 1 1 [0x12]))
#guard decide (dssChecksumValid 0 1 2 [0x12, 0x34] (dssChecksum 0 1 2 [0x12, 0x34]))
#guard !decide (dssChecksumValid 0 1 1 [0x13] (dssChecksum 0 1 1 [0x12]))

/-- §3.3: a checksum present without having been negotiated, or absent when
negotiated: the receiver MUST close the subflow with a RST (an MP_TCPRST
"MPTCP-specific error" is a SHOULD). Applies equally to MP_CAPABLE data parameters,
which are semantically equivalent (§3.1). Returns whether the mapping is
consistent with the negotiation. -/
def checksumPresenceOk (negotiated : Bool) (m : Mapping) : Bool :=
  m.checksum.isSome == negotiated

def ReplyToChecksumPresence (negotiated : Bool) (m : Mapping) (reply : Option Reply) : Prop :=
  checksumPresenceOk negotiated m = false →
    ∃ opts, reply = some (.rst opts)

/-- §3.3.1 sender rules for one DSS mapping on one segment, with `dsn64` the
mapping's full 64-bit data sequence number and `coveredData` the subflow data
the mapping covers (`subflowLength` octets, possibly spread over several
segments).

* "The mapping provided by a Data Sequence Mapping MUST apply to some or all
  of the subflow sequence space in the TCP segment that carries the option."
  Every finite mapping on a segment with payload covers at least one of its
  octets. The RFC's only exception is a DATA_FIN not attached to data, so a
  finite mapping on a segment without payload is that DATA_FIN mapping and
  nothing else (no finite mapping rides on a pure ACK).
* An infinite mapping has Data-Level Length 0 and checksum 0.
* A DATA_FIN not attached to data has SSN 0 and Data-Level Length 1, and its
  checksum covers only the pseudo-header (§3.3.3).
* Otherwise, when checksums are in use, the checksum is the TCP checksum over
  the pseudo-header and the covered data.
* Each payload octet in the mapping equals the corresponding covered octet;
  supplying unrelated bytes cannot satisfy the checksum obligation.
* The checksum is present iff checksums were negotiated (§3.3). -/
def MappingSenderOk (negotiated : Bool) (seg : SegmentView) (dataFin : Bool) (m : Mapping)
    (dsn64 : UInt64) (coveredData : Bytes) : Prop :=
  checksumPresenceOk negotiated m = true ∧
  (m.dsn.low32 = dsn64.toNat % 2 ^ 32) ∧
  (m.dsn.wide = true → m.dsn = .long dsn64) ∧
  (if m.dataLevelLength = 0 then
     m.checksum = none ∨ m.checksum = some 0
   else
     coveredData.length = subflowLength m dataFin ∧
     (seg.payload = [] → dataFin = true ∧ m.ssn = 0 ∧ m.dataLevelLength = 1) ∧
     (seg.payload ≠ [] →
       ∃ i, i < seg.payload.length ∧
         (seg.relSeq + i + 2 ^ 32 - m.ssn.toNat) % 2 ^ 32 < subflowLength m dataFin) ∧
     (∀ i, i < seg.payload.length →
       let j := (seg.relSeq + i + 2 ^ 32 - m.ssn.toNat) % 2 ^ 32
       j < subflowLength m dataFin → seg.payload[i]? = coveredData[j]?) ∧
     (∀ cs, m.checksum = some cs → cs = dssChecksum dsn64 m.ssn m.dataLevelLength coveredData))

/-- §3.1, §3.3.1: MP_CAPABLE data parameters declare the same mapping as DSS,
starting at the sender's IDSN + 1 and SSN 1. The declared mapping and checksum
cover the original first data, including when its option is copied onto a
later segmentation-offload slice. -/
def CapableDataSenderOk (negotiated : Bool) (seg : SegmentView) (coveredData : Bytes) :
    Capable → Prop
  | c@(.ackDataV1 _ ka _ len _) =>
    len ≠ 0 ∧ ∃ m, capableDataMapping ka c = some m ∧
      MappingSenderOk negotiated seg false m (idsn ka + 1) coveredData
  | _ => True

/-! ## The data sequence space (§3.1, §3.3.1)

DSNs are 64-bit quantities (§3.3.1) and wrap modulo 2^64. Offset `k` of a
host's data sequence space is the DSN (IDSN + k) mod 2^64. Offset 0 is the SYN:
the MP_CAPABLE "is the first octet of the data sequence space" (§3.1). Offset 1
is the first data octet. -/

def dsnAt (idsn : UInt64) (k : Nat) : UInt64 := UInt64.ofNat (idsn.toNat + k)

/-- The offset of DSN `d` modulo one traversal of the 64-bit space. Histories
use unwrapped offsets to distinguish subsequent traversals (§3.3.1). -/
def dsnOffset (idsn d : UInt64) : Nat := (d.toNat + 2 ^ 64 - idsn.toNat) % 2 ^ 64

/-- §3.3.3: DATA_FIN occupies the last octet of the mapping, so its DSN is
DSN + Data-Level Length − 1, and it is acknowledged by a Data ACK of
DSN + Data-Level Length (example: DSN 80, length 11 → DATA_FIN at 90, Data ACK
91). The DATA_FIN position is defined only through a mapping, so F is sent
with M. -/
def dataFinDsn (dsn64 : UInt64) (m : Mapping) : UInt64 :=
  dsn64 + UInt64.ofNat m.dataLevelLength.toNat - 1

def dataFinAck (dsn64 : UInt64) (m : Mapping) : UInt64 :=
  dsn64 + UInt64.ofNat m.dataLevelLength.toNat

/-- RFC 8684 §3.3.3: DATA_FIN occupies a real final octet of a finite
mapping; an infinite fallback mapping (§3.7) has no final octet. -/
def dssSenderFinOk (d : Dss) : Prop :=
  d.dataFin = true → ∃ m, d.mapping = some m ∧ m.dataLevelLength ≠ 0

/-- §3.3.3: "A DATA_FIN occupies 1 octet (the final octet) of the
connection-level sequence space." A host has one DATA_FIN: every DSS with F = 1
it sends names the same DATA_FIN DSN. `sent` lists the full DSN and the mapping
of each DSS with F = 1 the host sent. -/
def DataFinDsnFixed (sent : List (UInt64 × Mapping)) : Prop :=
  ∀ a ∈ sent, ∀ b ∈ sent, dataFinDsn a.1 a.2 = dataFinDsn b.1 b.2

/-- §3.3.1, §3.3.6: the data sequence space is one byte stream. `stream` is
the data the sender's application gave it, `stream[0]` at offset 1. A finite
mapping covers the slice of the stream at its DSN, so the same DSN carries the
same octet on whichever subflow it is sent or resent. A DATA_FIN is the octet
right after the last data octet (§3.3.3: "the final octet"). -/
def MappingCarriesStream (idsn : UInt64) (stream : Bytes) (dsn64 : UInt64) (m : Mapping)
    (dataFin : Bool) (coveredData : Bytes) (off : Nat) : Prop :=
  m.dataLevelLength ≠ 0 →
    dsnAt idsn off = dsn64 ∧ 1 ≤ off ∧
    coveredData = (stream.drop (off - 1)).take (subflowLength m dataFin) ∧
    coveredData.length = subflowLength m dataFin ∧
    (dataFin = true → off + m.dataLevelLength.toNat - 1 = stream.length + 1)

/-- A finite mapping as declared on one subflow, with its full 64-bit DSN. -/
structure Declared where
  dsn64 : UInt64
  ssn : UInt32
  /-- RFC 8684 §3.3.1: unwrapped position of SSN in this subflow. It
  distinguishes different traversals of the 32-bit sequence space. -/
  subflowOffset : Nat
  dataLevelLength : UInt16
  dataFin : Bool
  deriving DecidableEq, Repr

def Declared.ofMapping (dsn64 : UInt64) (m : Mapping) (dataFin : Bool)
    (subflowOffset : Nat) : Declared :=
  { dsn64 := dsn64, ssn := m.ssn, subflowOffset := subflowOffset,
    dataLevelLength := m.dataLevelLength, dataFin := dataFin }

/-- Subflow octets the mapping covers (the DATA_FIN octet is not on the
subflow, §3.3.3). -/
def Declared.subflowLen (d : Declared) : Nat :=
  d.dataLevelLength.toNat - (if d.dataFin then 1 else 0)

/-- RFC 8684 §3.3.1: the mapping covers unwrapped subflow position `s`. -/
def Declared.covers (d : Declared) (s : Nat) : Prop :=
  d.subflowOffset ≤ s ∧ s < d.subflowOffset + d.subflowLen

/-- RFC 8684 §3.3.1: an unwrapped declaration agrees with its wire SSN. -/
def Declared.wellFormed (d : Declared) : Prop :=
  d.subflowOffset % 2 ^ 32 = d.ssn.toNat

/-- §3.3.1: "A mapping is fixed, in that the subflow sequence number is bound
to the data sequence number after the mapping has been processed. A sender
MUST NOT change this mapping after it has been declared". `history` is every
finite mapping the sender has declared on this subflow (DSS or MP_CAPABLE data
parameters, which are "semantically equivalent", §3.1). A new finite mapping
that covers any subflow position an earlier one covers MUST preserve the
DSN of every shared octet. Declaration boundaries may differ. Unwrapped
positions distinguish different traversals of the TCP sequence space.
The same DSN may be
mapped again on a different subflow (§3.3.1), so the rule is per subflow. An
infinite mapping is excluded: §3.7 makes it act "retroactively" over data an
earlier mapping covered (`InfiniteMappingOk` ties its start to the earlier
binding). -/
def MappingUnchanged (history : List Declared) (m : Declared) : Prop :=
  m.wellFormed ∧ (∀ h ∈ history, h.wellFormed) ∧
  (m.dataLevelLength ≠ 0 →
    ∀ h ∈ history, h.dataLevelLength ≠ 0 → ∀ s, h.covers s → m.covers s →
      h.dsn64 + UInt64.ofNat (s - h.subflowOffset) =
        m.dsn64 + UInt64.ofNat (s - m.subflowOffset))

/-- §3.3.1: "Implementations MUST accept a 32-bit DSN and implicitly promote
it to a 64-bit quantity by incrementing the upper 32 bits of the sequence
number each time the lower 32 bits wrap. A sanity check MUST be implemented to
ensure that a wrap occurs at an expected time ... and is not triggered by
out-of-order packets."

The RFC fixes what the check must achieve and leaves the method open, so this
is a relation over the full DSN `d` the sender put in its mapping (the
receiver sees only its low 32 bits) and the value `v` the receiver promotes it
to. `ref` is the receiver's Data ACK (the next DSN it expects) and `rwnd` its
connection-level receive window (§3.3.4); `edge = ref + rwnd` (modulo 2^64) is
the right edge, which never shrinks (§3.3.4), and a sender only sends data
below a right edge it has received (§3.3.5).

* `v` has the received low 32 bits ("implicitly promote it").
* Data in the window is promoted to its true DSN: "a wrap occurs at an
  expected time" (a low half that wrapped past 2^32 inside the window gets
  upper half + 1), and in-window segments that arrive out of order still get
  their own DSN ("not triggered by out-of-order packets").
* Old data, below `ref` but within the last 2^32 values before the right edge
  (a reordered or retransmitted segment the receiver already has), is never
  promoted into the window, so it is never taken for new data. Which value
  outside the window it gets is the implementation's choice: such data is out
  of window and dropped either way (§3.8).
* Data more than 2^32 below the right edge is not distinguishable by 32 bits,
  and the RFC requires the full 64-bit DSN wherever the 32-bit value could wrap
  within the MSL (`WideWhenWrapRisk`), so no requirement is stated for it. -/
def PromoteDsn (ref : UInt64) (rwnd : Nat) (d v : UInt64) : Prop :=
  let edge := (ref.toNat + rwnd) % 2 ^ 64
  let back := (edge + 2 ^ 64 - d.toNat) % 2 ^ 64
  v.toNat % 2 ^ 32 = d.toNat % 2 ^ 32 ∧
  ((d.toNat + 2 ^ 64 - ref.toNat) % 2 ^ 64 < rwnd → v = d) ∧
  (rwnd < back → back ≤ 2 ^ 32 →
    ¬ ((v.toNat + 2 ^ 64 - ref.toNat) % 2 ^ 64 < rwnd))

/-- §3.3.2: a 32-bit Data ACK MUST be accepted (§3.3.2: "an implementation
MUST accept either"), promoted as a DSN is (§3.3.1). A Data ACK can only
acknowledge data already sent, so it is the value with the received low 32
bits among the 2^32 values ending at SND.NXT, inclusive (`sndNxt` is the DSN
of the sender's next new octet). -/
def PromoteDataAck (sndNxt : UInt64) (low : UInt32) (v : UInt64) : Prop :=
  v.toNat % 2 ^ 32 = low.toNat ∧ (sndNxt.toNat + 2 ^ 64 - v.toNat) % 2 ^ 64 < 2 ^ 32

/-- §3.3.2: "If data is received with a 64-bit DSN, it MUST be acknowledged
with a 64-bit Data ACK. If the DSN received is 32 bits, an implementation can
choose whether to send a 32-bit or 64-bit Data ACK".

Offsets are in the peer's data sequence space. `receivedWide k` holds when a
copy of the octet at offset `k` was received under a mapping with a 64-bit DSN
(DSS with "m" set; the MP_CAPABLE data parameters carry no DSN field and are
not 64-bit). `prevAckOff` is the offset of the highest Data ACK this host sent
before, `ackOff` the offset of the one it sends now. The Data ACK acknowledges
every octet from `prevAckOff` up to `ackOff`; if any one of them was received
with a 64-bit DSN, the Data ACK is 64 bits. When every newly acknowledged octet
came with a 32-bit DSN, either width is allowed unless this ACK responds to a
64-bit mapping (`replyTo`). That also covers repeated Data ACK values. -/
def DataAckWidthOk (receivedWide : Nat → Bool) (prevAckOff ackOff : Nat) (dataAck : SeqField)
    (replyTo : Option Dss) :
    Prop :=
  ((∃ k, prevAckOff ≤ k ∧ k < ackOff ∧ receivedWide k = true) ∨
    (∃ d m, replyTo = some d ∧ d.mapping = some m ∧ m.dsn.wide = true)) →
      dataAck.wide = true

/-- §3.3.1: an implementation MUST send the full 64-bit DSN if it transmits at
a rate where the 32-bit value could wrap within the MSL (applies to the
mapping DSN and the Data ACK). -/
def WideWhenWrapRisk (wrapRisk : Bool) (d : Dss) : Prop :=
  wrapRisk = true →
    (∀ a, d.dataAck = some a → a.wide = true) ∧ (∀ m, d.mapping = some m → m.dsn.wide = true)

/-- §3.7: until a segment it sent has been acknowledged with a DSS carrying a
Data ACK, every data segment carries a mapping. The MP_CAPABLE data form
substitutes for DSS on the first data and its copies (§3.1); `CapableSendOk`
restricts where it may be used. -/
def MappingRequiredUntilDataAck (dataAckSeen : Bool) (seg : SegmentView)
    (opts : List MptcpOption) : Prop :=
  dataAckSeen = false → seg.payload ≠ [] →
    (∃ d, MptcpOption.dss d ∈ opts ∧ d.mapping.isSome) ∨
    (∃ f ka kb len cs, MptcpOption.capable (.ackDataV1 f ka kb len cs) ∈ opts)

/-- §3.3.1: the mapping "does not need to be included in every MPTCP packet,
as long as the subflow sequence space in that packet is covered by a mapping
known at the receiver". So every subflow data octet a sender sends is covered
by a finite mapping known at the receiver or carried on this segment, unless
an infinite mapping is in effect on the subflow (§3.7). `declared` contains
only those mappings at this send event (DSS or MP_CAPABLE data parameters),
never a future declaration. The receiver's permission to buffer unmapped
arrivals accommodates reordering; it does not authorize the sender to omit
a mapping that is not yet known. -/
def DataCoveredByMapping (declared : List Declared) (infiniteInEffect : Bool) (seg : SegmentView) :
    Prop :=
  infiniteInEffect = false → ∀ i, i < seg.payload.length →
    ∃ d ∈ declared, d.wellFormed ∧ d.dataLevelLength ≠ 0 ∧ d.covers (seg.relSeq + i)

/-! ## What a Data ACK means (§3.3.2, §3.3.3) -/

/-- §3.3.2: the Data ACK is "a cumulative ACK for the connection as a whole",
"indicating how much data has been successfully received (with no holes)";
"The Data ACK specifies the next data sequence number it expects to receive."

`accepted k` holds when the octet at offset `k` of the peer's data sequence
space has been received and accepted at the connection level: offset 0 (the
SYN) once the MP_CAPABLE handshake is done, a data octet once it is in the
connection-level queue, the DATA_FIN octet once its DSS is. The Data ACK a host
sends is the DSN of the first offset not accepted, every offset before it
accepted. -/
def DataAckValue (peerIdsn : UInt64) (accepted : Nat → Prop) (ack : UInt64) : Prop :=
  ∃ n, 1 ≤ n ∧ ack = dsnAt peerIdsn n ∧ (∀ k, k < n → accepted k) ∧ ¬ accepted n

/-- §3.3.3: a DATA_FIN "is only DATA_ACKed once all data has been successfully
received at the connection level": a Data ACK beyond the DATA_FIN's offset
`finOffset` requires every offset up to it accepted. -/
def DataFinAckOk (peerIdsn : UInt64) (accepted : Nat → Prop) (finOffset : Nat)
    (ack : UInt64) (ackOffset : Nat) : Prop :=
  ack = dsnAt peerIdsn ackOffset ∧
    (finOffset < ackOffset → ∀ k, k ≤ finOffset → accepted k)

/-! ## Connection-level window and send buffer (§3.3.2, §3.3.4 to §3.3.6) -/

/-- §3.3.4: "The receive window is relative to the DATA_ACK": DSN `d` is in
the connection-level window iff DATA_ACK ≤ d < DATA_ACK + window, modulo
2^64. -/
def dsnInWindow (dataAck : UInt64) (rwnd : Nat) (d : UInt64) : Prop :=
  (d.toNat + 2 ^ 64 - dataAck.toNat) % 2 ^ 64 < rwnd

/-- §3.3.4: "a segment is placed in the connection-level in-order or
out-of-order queue if it is in-window at both the connection level and the
subflow level"; §3.8: "DSN out of window (during normal operation): drop the
data". An octet is accepted at the connection level only if it is in window
at both levels. -/
def AcceptOctetOk (connInWindow subflowInWindow accepted : Bool) : Prop :=
  accepted = true → connInWindow = true ∧ subflowInWindow = true

/-- §3.8: for a DSN out of window, "do not send Data ACKs": the reply to a
segment whose mapped data is all out of the connection-level window carries
no Data ACK. -/
def OutOfWindowReplyOk (allOutOfWindow : Bool) (reply : List MptcpOption) : Prop :=
  allOutOfWindow = true → ∀ d, MptcpOption.dss d ∈ reply → d.dataAck = none

/-- §3.3.4: "a receiver MUST NOT shrink the right edge of the receive window
(i.e., DATA_ACK + receive window)". Offsets in the peer's data space; `prev`
is the right edge last advertised. -/
def RightEdgeOk (prevAckOff prevWnd ackOff wnd : Nat) : Prop :=
  prevAckOff + prevWnd ≤ ackOff + wnd

/-- §3.3.2: "an implementation MUST NOT use the RCV.WND field of a TCP segment
at the connection level if it does not also carry a DSS option with a Data ACK
field." -/
def UsesRcvWndOk (opts : List MptcpOption) (usedAtConnectionLevel : Bool) : Prop :=
  usedAtConnectionLevel = true → ∃ d a, MptcpOption.dss d ∈ opts ∧ d.dataAck = some a

/-- §3.3.5: "The sender MUST also remember the receive windows advertised by
each subflow. The allowed window for subflow i is (ack_i, ack_i + rcv_wnd_i)",
and "a sender is allowed to send data segments with data-level sequence
numbers between (DATA_ACK, DATA_ACK + receive_window)". For each octet sent:
`dsnOff` its unwrapped offset, `dataAckOff` the received Data ACK's unwrapped
offset, `ssn` its relative subflow sequence number, `subAck` and
`subWnd` the subflow's cumulative ACK and window. `edges` are the
connection-level right edges (DATA_ACK + window, as offsets) the sender has
received; it may use any of them (using the largest is a SHOULD).
New data cannot precede the Data ACK. Previously sent data may still need
retransmission at its original SSN on this subflow (§3.3.6): `previous`
contains those earlier (data offset, subflow sequence number) pairs still
outstanding at the TCP level, not all historical transmissions. -/
def SendInWindowOk (edges : List Nat) (subAck : UInt32) (subWnd : Nat) (dsnOff : Nat)
    (ssn : UInt32) (dataAckOff : Nat) (previous : List (Nat × UInt32)) : Prop :=
  (dataAckOff ≤ dsnOff ∨ (dsnOff, ssn) ∈ previous) ∧
  (∃ e ∈ edges, dsnOff < e) ∧ (ssn.toNat + 2 ^ 32 - subAck.toNat) % 2 ^ 32 < subWnd

/-- RFC 8684 §3.3.5: retain each subflow's most recent advertised window,
even if a larger connection-level window is used for scheduling. -/
def SubflowWindowsStored (subflows : List Nat) (advertised stored : Nat → Nat) : Prop :=
  ∀ s ∈ subflows, stored s = advertised s

/-- §3.3.5: "The send buffer MUST, at a minimum, be as big as the receive
buffer". `receiveBuffer` is the receive buffer capacity, not merely a current
advertised window that may be reduced by occupancy or a middlebox. -/
def SendBufferSizeOk (sendBuffer receiveBuffer : Nat) : Prop := receiveBuffer ≤ sendBuffer

/-- A range of sent data in the send buffer. -/
structure SentChunk where
  /-- Covered by a Data ACK received on any subflow. -/
  dataAcked : Bool
  /-- The subflows it was sent on. -/
  sentOn : List Nat
  subflowAcked : Nat → Bool
  /-- Declared failed (§3.3.6: after the retransmission bound or an ICMP
  error). -/
  subflowFailed : Nat → Bool

/-- §3.3.2: "An MPTCP sender MUST NOT free data from the send buffer until it
has been acknowledged by both a Data ACK received on any subflow and at the
subflow level by all subflows on which the data was sent." §3.3.6 repeats it,
and lets the sender delete a failed subflow's outstanding segments once it has
declared the subflow failed. §3.7: "After a sender signals an infinite
mapping, it MUST only use subflow ACKs to clear its send buffer." -/
def MayFree (signalledInfinite : Bool) (c : SentChunk) (freed : Bool) : Prop :=
  freed = true →
    (signalledInfinite = false → c.dataAcked = true) ∧
    ∀ s ∈ c.sentOn, c.subflowAcked s = true ∨ c.subflowFailed s = true

/-- §3.3.6: when a host resends data on a different subflow, it "MUST still
retransmit the original data on the original subflow": data sent on a subflow
stays queued for retransmission on that subflow until it acknowledges the data
or is declared failed. -/
def KeepsOriginalRetransmission (subflowAcked failed queuedOnOriginal : Bool) : Prop :=
  subflowAcked = false → failed = false → queuedOnOriginal = true

/-- §3.3.1: "a TCP subflow MUST NOT use the Urgent Pointer to interrupt an
existing mapping". A segment with URG set designates an urgent point (the
relative subflow sequence number the Urgent Pointer gives) that is not
strictly inside any finite mapping declared on the subflow. -/
def UrgentOk (declared : List Declared) (urg : Bool) (urgentPoint : Nat) : Prop :=
  urg = true → ∀ d ∈ declared, d.dataLevelLength ≠ 0 →
    ¬ (d.subflowOffset < urgentPoint ∧ urgentPoint < d.subflowOffset + d.subflowLen)

/-! ## Closing (§3.3.3, §3.4.2) -/

/-- A segment a host has sent and not yet seen DATA_ACKed. -/
structure Outstanding where
  carriesDataFin : Bool

/-- §3.3.3: "a host MUST NOT close all functioning subflows unless it is safe
to do so, i.e., until all outstanding data has been DATA_ACKed or until the
segment with the DATA_FIN flag set is the only outstanding segment." -/
def MayCloseAllSubflows (outstanding : List Outstanding) (closesAll : Bool) : Prop :=
  closesAll = true → outstanding = [] ∨ ∃ o, outstanding = [o] ∧ o.carriesDataFin = true

/-- §3.3.3: "a DATA_FIN is decoupled from a subflow FIN. It is only
permissible to combine these signals on one subflow if there is no data
outstanding on other subflows. Otherwise, it may be necessary to retransmit
data on different subflows."

A segment the host sends on subflow `on` that carries both a DSS with F = 1
(`dataFin`) and the TCP FIN flag (`subflowFin`) is allowed only if no other
subflow of the connection has data outstanding. `outstandingOn s` holds when
data the host sent on subflow `s` has not yet been DATA_ACKed. -/
def CombineFinOk (subflows : List Nat) (on : Nat) (outstandingOn : Nat → Bool)
    (dataFin subflowFin : Bool) : Prop :=
  dataFin = true → subflowFin = true → ∀ s ∈ subflows, s ≠ on → outstandingOn s = false

/-- How a host closes a subflow. -/
inductive SubflowClose where
  | fin
  | rst (opts : List MptcpOption)
  /-- Asking the peer to close it by sending REMOVE_ADDR for its address. -/
  | removeAddr

/-- §3.3.3: "Once a DATA_FIN has been acknowledged, all remaining subflows MUST
be closed with standard FIN exchanges", except that "any subflows where there
is still outstanding data queued ... MAY be closed with a RST with an
MP_TCPRST (Section 3.6) error code for 'too much outstanding data'". The RFC
does not say whose DATA_FIN, so this holds for every subflow closed after
either host's DATA_FIN has been acknowledged. -/
def CloseAfterDataFinOk (queued : Bool) : SubflowClose → Prop
  | .fin => True
  | .rst opts =>
    queued = true ∧ ∃ t, MptcpOption.tcpRst t .tooMuchOutstandingData ∈ opts
  | .removeAddr => False

/-- §3.3.3: and they MUST all be closed. Once this host's own DATA_FIN has been
acknowledged, `plan s` (how it closes subflow s) is defined for every
remaining subflow and is one of the allowed closes. -/
def ClosesAllAfterDataFinAck (remaining : List Nat) (queued : Nat → Bool)
    (plan : Nat → Option SubflowClose) : Prop :=
  ∀ s ∈ remaining, ∃ c, plan s = some c ∧ CloseAfterDataFinOk (queued s) c

/-- What has happened on a connection that bears on whether it is closed. -/
structure CloseView where
  /-- This host's DATA_FIN has been acknowledged by a DATA_ACK. -/
  ownDataFinAcked : Bool
  /-- The peer's DATA_FIN has been acknowledged by this host's DATA_ACK. -/
  peerDataFinAcked : Bool
  /-- This host sent an MP_FASTCLOSE (§3.5). -/
  fastCloseSent : Bool
  /-- §3.5: the sent fast close used Option R (RSTs on all subflows). -/
  fastCloseUsedRst : Bool
  /-- §3.5: Option A's remaining subflow has received its terminating RST. -/
  fastCloseRstReceived : Bool
  /-- §3.5: Option A's retransmission policy has given up after timeouts. -/
  fastCloseTimedOut : Bool
  /-- This host received an MP_FASTCLOSE carrying its own key (§3.5,
  `fastCloseValid`). -/
  fastCloseReceived : Bool
  /-- An implementation-specific connection-level send timeout expired (§3.3);
  this includes the timeout after which a connection whose subflows have all
  been closed with FIN exchanges, with no DATA_FIN received and acknowledged,
  "is treated as closed" (§3.3.3). -/
  sendTimeoutExpired : Bool

/-- §3.3, §3.3.3, §3.5: when a connection is closed. `closed` is whether the
host treats the connection as closed.

* §3.3.3: "A connection is considered closed once both hosts' DATA_FINs have
  been acknowledged by DATA_ACKs": that makes it closed.
* §3.3: "A connection is not closed unless there has been a Data FIN exchange,
  an MP_FASTCLOSE (Section 3.5) message, or an implementation-specific
  connection-level send timeout." These are the only ways it becomes closed.
  §3.3.3 adds that with all subflows FIN-closed and no DATA_FIN received and
  acknowledged, it "is treated as closed only after a timeout".
* §3.5: an MP_FASTCLOSE closes it. Host B, on a valid MP_FASTCLOSE,
  "transitions directly to CLOSED state" (`FastCloseReceiveOk` requires it);
  Host A closes after Option R "immediately", or after Option A once the RST
  arrives or it gives up retransmitting. When Host A closes after Option A is
  its choice within these cases. Sending Option A alone does not permit
  leaving FASTCLOSE_WAIT before its response or timeout. -/
def ConnectionClosedOk (v : CloseView) (closed : Bool) : Prop :=
  (v.ownDataFinAcked = true ∧ v.peerDataFinAcked = true → closed = true) ∧
  (v.fastCloseReceived = true → closed = true) ∧
  (closed = true →
    (v.ownDataFinAcked = true ∧ v.peerDataFinAcked = true) ∨
    (v.fastCloseSent = true ∧
      (v.fastCloseUsedRst = true ∨ v.fastCloseRstReceived = true ∨ v.fastCloseTimedOut = true)) ∨
    v.fastCloseReceived = true ∨ v.sendTimeoutExpired = true)

/-- The cases in which the RFC lets a host reset a subflow that is still
functioning. -/
inductive RstCause where
  /-- §3.3.3: once a DATA_FIN has been acknowledged, "any subflows where there
  is still outstanding data queued ... MAY be closed with a RST" (the RST
  itself is `CloseAfterDataFinOk`). -/
  | outstandingAfterDataFin
  /-- §3.3.2: "if some data needs to be retransmitted multiple times over a
  subflow, there is a risk of blocking the send window. In this case, the
  MPTCP sender can decide to terminate the subflow that is behaving badly by
  sending a RST". -/
  | blockingRetransmissions
  /-- §3.3.6: "If multiple retransmissions that indicate that a subflow is
  performing badly are triggered, this MAY lead to a host resetting the
  subflow with a RST." -/
  | underperforming
  /-- §3.6, reason 0x02: "the sending host does not have enough resources to
  support the terminated subflow". -/
  | lackOfResources
  /-- §3.5: the connection is being closed with MP_FASTCLOSE (Host A's RSTs,
  Host B's RSTs in reply; `FastCloseSendOk`, `FastCloseReceiveOk`). -/
  | fastClose
  /-- §3.3: a DSS checksum present though not negotiated, or absent though
  negotiated (`ReplyToChecksumPresence`). -/
  | checksumPresence
  /-- §3.7: a DSS checksum failed (`ChecksumFailureReply`). -/
  | checksumFailure
  /-- §3.7: an ACK for data without a Data ACK on an MP_JOIN subflow
  (`ReactToAckWithoutDataAck`). -/
  | ackWithoutDataAck
  /-- §3.3.1, §3.7: "If a mapping for that subflow-level sequence space does
  not arrive within a receive window of data, that subflow SHOULD be treated as
  broken, closed with a RST". -/
  | noMapping
  deriving DecidableEq, Repr

/-- §3.4.2: "A subflow that is still functioning MUST be closed with a FIN
exchange as in regular TCP, rather than using this option. For more
information, see Section 3.3.3." A functioning subflow is closed with a FIN;
it is never closed through REMOVE_ADDR; a RST is allowed only in one of the
cases the RFC names (`RstCause`). `causes` are the cases that hold for the
subflow when the host closes it. A subflow that no longer functions (failed
MP_JOIN handshake, declared failed after the retransmission bound or an ICMP
error, §3.3.6) is not restricted by this rule. -/
def CloseFunctioningOk (functioning : Bool) (causes : List RstCause) : SubflowClose → Prop
  | .fin => True
  | .rst _ => functioning = true → causes ≠ []
  | .removeAddr => functioning = false

/-- §3.4.2: "if a host receives a REMOVE_ADDR option, it must ensure that the
affected path or paths are no longer in use before it instigates closure". -/
def RemoveAddrCloseOk (pathInUse closes : Bool) : Prop :=
  closes = true → pathInUse = false

/-! ## TCP validity checks (§3, §3.4.1, §3.4.2)

§3: "standard TCP validity checks (such as ensuring that the sequence number
and acknowledgment number are within the window) MUST be undertaken before
processing any MPTCP signals, as described in [RFC5961]". §3.4.1 repeats it for
ADD_ADDR ("the receiver MUST undertake standard TCP validity checks, e.g., per
[RFC5961], before acting upon it"), §3.4.2 for REMOVE_ADDR. The checks are
RFC 9293 §3.10.7 with RFC 5961's stricter RST (§3.2), SYN (§4.2) and ACK (§5.2)
tests. -/

inductive TcpState where
  | listen
  | synSent
  | synReceived
  /-- ESTABLISHED and every later state. -/
  | synchronized
  deriving DecidableEq, Repr

structure TcpView where
  state : TcpState
  sndUna : UInt32
  sndNxt : UInt32
  rcvNxt : UInt32
  rcvWnd : Nat
  maxSndWnd : Nat

structure TcpSegment where
  flags : SegFlags
  seq : UInt32
  ackNum : UInt32
  /-- SEG.LEN: payload octets, plus one for SYN, plus one for FIN. -/
  segLen : Nat

/-- `x` lies in [lo, lo + w) modulo 2^32. -/
def inWin32 (lo : UInt32) (w : Nat) (x : Nat) : Bool := (x + 2 ^ 32 - lo.toNat) % 2 ^ 32 < w

/-- RFC 9293 §3.10.7.4 (RFC 793 §3.3): the four acceptability cases. -/
def seqAcceptable (v : TcpView) (s : TcpSegment) : Bool :=
  if s.segLen = 0 then
    if v.rcvWnd = 0 then s.seq == v.rcvNxt else inWin32 v.rcvNxt v.rcvWnd s.seq.toNat
  else if v.rcvWnd = 0 then false
  else inWin32 v.rcvNxt v.rcvWnd s.seq.toNat ||
    inWin32 v.rcvNxt v.rcvWnd (s.seq.toNat + s.segLen - 1)

/-- RFC 9293: SND.UNA < SEG.ACK =< SND.NXT. -/
def ackNew (v : TcpView) (s : TcpSegment) : Bool :=
  let d := (s.ackNum.toNat + 2 ^ 32 - v.sndUna.toNat) % 2 ^ 32
  0 < d && d ≤ (v.sndNxt.toNat + 2 ^ 32 - v.sndUna.toNat) % 2 ^ 32

/-- RFC 5961 §5.2: (SND.UNA − MAX.SND.WND) =< SEG.ACK =< SND.NXT. -/
def ackAcceptable (v : TcpView) (s : TcpSegment) : Bool :=
  let lo := (v.sndUna.toNat + 2 ^ 32 - v.maxSndWnd % 2 ^ 32) % 2 ^ 32
  (s.ackNum.toNat + 2 ^ 32 - lo) % 2 ^ 32 ≤ (v.sndNxt.toNat + 2 ^ 32 - lo) % 2 ^ 32

/-- Whether a segment passes the TCP checks in the subflow's state.

* LISTEN: a SYN without ACK or RST (RFC 9293 §3.10.7.2).
* SYN-SENT: an ACK must acknowledge the SYN, a RST is acceptable only with
  such an ACK (RFC 9293 §3.10.7.3, RFC 5961 §3.2), and the segment carries SYN
  or RST.
* SYN-RECEIVED and synchronized: a RST must have SEG.SEQ = RCV.NXT exactly
  (RFC 5961 §3.2); a SYN is never acceptable (RFC 5961 §4.2, challenge ACK);
  otherwise the segment is acceptable, carries ACK, and the ACK is acceptable
  (SYN-RECEIVED: RFC 9293 §3.10.7.4; synchronized: RFC 5961 §5.2). -/
def tcpValid (v : TcpView) (s : TcpSegment) : Bool :=
  match v.state with
  | .listen => s.flags.syn && !s.flags.ack && !s.flags.rst
  | .synSent =>
    (!s.flags.ack || ackNew v s) && (!s.flags.rst || s.flags.ack) &&
      (s.flags.syn || s.flags.rst)
  | .synReceived =>
    if s.flags.rst then s.seq == v.rcvNxt
    else if s.flags.syn then false
    else seqAcceptable v s && s.flags.ack && ackNew v s
  | .synchronized =>
    if s.flags.rst then s.seq == v.rcvNxt
    else if s.flags.syn then false
    else seqAcceptable v s && s.flags.ack && ackAcceptable v s

/-- §3, §3.4.1, §3.4.2: a host acts on the MPTCP options of a segment only if
the segment passes the TCP checks. -/
def ProcessSignalsOk (v : TcpView) (s : TcpSegment) (processed : Bool) : Prop :=
  processed = true → tcpValid v s = true

/-- §3: "an MPTCP implementation receiving a duplicate ACK that contains an
MPTCP option MUST NOT treat it as a signal of congestion". §3.4.1: "an MPTCP
implementation MUST NOT treat duplicate ACKs with any MPTCP option, with the
exception of the DSS option, as indications of congestion". `isDupAck` is
RFC 5681 §2's duplicate ACK.

The §3.4.1 sentence opens with "As discussed earlier", so it restates the §3
rule and its DSS exception says what that rule means. The §3 rule exists
because "an implementation may choose to send duplicate ACKs containing the
additional signaling information" (Appendix A: "this is the reason for
mandating that duplicate ACKs with MPTCP options not be taken as a signal of
congestion"); the DSS, with its Data ACK, is on nearly every segment of an
MPTCP subflow, including the duplicate ACKs a receiver sends for a lost
segment. So a duplicate ACK whose only MPTCP options are DSS may count toward
congestion (RFC 5681 fast retransmit); one carrying any other MPTCP option MUST
NOT. Not counting is always allowed. -/
def DupAckCongestionOk (isDupAck : Bool) (opts : List MptcpOption)
    (countedAsCongestion : Bool) : Prop :=
  countedAsCongestion = true → isDupAck = true →
    ∀ o ∈ opts, ∃ d, o = MptcpOption.dss d

/-! ## ADD_ADDR, REMOVE_ADDR and Address IDs (§3.2, §3.4) -/

/-- §3.4.1: the ADD_ADDR HMAC is the rightmost 64 bits of HMAC-SHA256 with key
(sender's key ++ receiver's key) over Address ID, address and port; with no
port, the message still has 2 zero octets. -/
def addAddrHmac (senderKey receiverKey : UInt64) (addrId : UInt8) (addr : IpAddr)
    (port : Option UInt16) : UInt64 :=
  let msg := [addrId] ++ addr.bytes ++ (match port with | some p => be16 p | none => [0, 0])
  u64 ((hmacSha256 (be64 senderKey ++ be64 receiverKey) msg).drop 24)

/-- §3.4.1: a fresh ADD_ADDR (E = 0) carries the correct truncated HMAC. -/
def addAddrSenderOk (senderKey receiverKey : UInt64) (a : AddAddr) : Prop :=
  a.echo = false → a.truncHmac = some (addAddrHmac senderKey receiverKey a.addrId a.addr a.port)

/-- §3.4.1: a receiver of a fresh ADD_ADDR echoes the same option back with
E = 1 and no HMAC. -/
def addAddrEcho (a : AddAddr) : AddAddr := { a with echo := true, truncHmac := none }

/-- §3.4.1: what a receiver does with an ADD_ADDR. -/
inductive AddAddrAction where
  | ignore
  | acceptAndEcho (echo : AddAddr)
  deriving Repr

/-- §3.4.1: "an implementation MAY discard incoming address advertisements at
will", so ignoring is always allowed. A host that accepts a fresh ADD_ADDR
"will send the same option back to the sender, but not including the HMAC and
with E=1". "If a host receives an ADD_ADDR option for which it cannot validate
the HMAC, it SHOULD silently ignore the option": a SHOULD, so accepting it
stays allowed. The TCP checks come first (`ProcessSignalsOk`). -/
def AddAddrReceive (a : AddAddr) (act : AddAddrAction) : Prop :=
  match act with
  | .ignore => True
  | .acceptAndEcho e => a.echo = false ∧ e = addAddrEcho a

/-- A host's own Address IDs and the addresses they stand for. -/
abbrev AddrTable := List (UInt8 × IpAddr)

/-- §3.2: "The Address IDs of the subflow used in the initial SYN exchange of
the first subflow in the connection are implicit and have the value zero."
A host's table starts with ID 0 for its address on the first subflow. -/
def initialAddrTable (firstSubflowAddr : IpAddr) : AddrTable := [(0, firstSubflowAddr)]

/-- §3.2: an MP_JOIN Address ID "must map uniquely to a source IP address for
the sending host"; §3.4.1: "The Address ID MUST uniquely identify the address
for the sender of the option (within the scope of the connection)", one ID
space for MP_JOIN and ADD_ADDR. An ID already in the table MUST stand for the
same address. -/
def addrIdOk (t : AddrTable) (addrId : UInt8) (addr : IpAddr) : Prop :=
  ∀ a, (addrId, a) ∈ t → a = addr

/-- §3.2: the Address ID in an MP_JOIN SYN or SYN/ACK sent from source address
`src`. -/
def joinAddrIdOk (t : AddrTable) (src : IpAddr) : MptcpOption → Prop
  | .joinSyn _ aid _ _ | .joinSynAck _ aid _ _ => addrIdOk t aid src
  | _ => True

/-- §3.4.1: "A host can therefore send an ADD_ADDR message with an
already-assigned Address ID, but the address MUST be the same as the address
previously assigned to this Address ID" (the port may differ). "A host wishing
to replace an existing Address ID MUST first remove the existing one": the
table drops an ID only through REMOVE_ADDR (`AddrTable.after`). An echo
(E = 1) carries the peer's ID, not the sender's. -/
def addAddrIdOk (t : AddrTable) (a : AddAddr) : Prop :=
  a.echo = false → addrIdOk t a.addrId a.addr

/-- The sender's table after it sends an option: an MP_JOIN SYN or SYN/ACK
from `src` and a fresh ADD_ADDR assign their ID; a REMOVE_ADDR removes its
IDs. -/
def AddrTable.after (t : AddrTable) (src : IpAddr) : MptcpOption → AddrTable
  | .joinSyn _ aid _ _ | .joinSynAck _ aid _ _ => (aid, src) :: t
  | .addAddr a => if a.echo then t else (a.addrId, a.addr) :: t
  | .removeAddr ids => t.filter fun e => e.1 ∉ ids
  | _ => t

/-- §3.2: "A host MUST store the mappings between Address IDs and addresses
both for itself and the remote host." The remote host's table, as the
receiver sees it, after it receives an option on a segment from source address
`src`. `accepted` is whether the host accepted the option (an MP_JOIN SYN or
SYN/ACK that passed the checks and was not refused; an ADD_ADDR it did not
discard, §3.4.1 "MAY discard incoming address advertisements at will"; a
REMOVE_ADDR that passed the TCP checks).

* An MP_JOIN SYN or SYN/ACK binds the peer's Address ID to the source address
  of the packet ("used to identify the source address of this packet", §3.2).
* A fresh ADD_ADDR (E = 0) binds the advertised ID to the advertised address.
  An echo (E = 1) carries this host's own ID and changes nothing here.
* A REMOVE_ADDR removes the IDs it lists. -/
def AddrTable.afterReceived (t : AddrTable) (src : IpAddr) (accepted : Bool) :
    MptcpOption → AddrTable
  | .joinSyn _ aid _ _ | .joinSynAck _ aid _ _ => if accepted then (aid, src) :: t else t
  | .addAddr a => if accepted && !a.echo then (a.addrId, a.addr) :: t else t
  | .removeAddr ids => if accepted then t.filter (fun e => e.1 ∉ ids) else t
  | _ => t

/-- §3.2: the peer's table starts with the implicit ID 0 for the peer's
address on the first subflow; `received` lists, in order, each MPTCP option
the host received with the packet's source address and whether it accepted
it. -/
def peerAddrTable (firstSubflowPeerAddr : IpAddr) (received : List (IpAddr × Bool × MptcpOption)) :
    AddrTable :=
  received.foldl (fun t r => t.afterReceived r.1 r.2.1 r.2.2) (initialAddrTable firstSubflowPeerAddr)

/-- The part of the remote host's table that comes from MP_JOIN packets and the
implicit ID 0: `peerAddrTable` with every ADD_ADDR left out. -/
def peerJoinTable (firstSubflowPeerAddr : IpAddr) (received : List (IpAddr × Bool × MptcpOption)) :
    AddrTable :=
  peerAddrTable firstSubflowPeerAddr
    (received.filter fun r => match r.2.2 with | .addAddr _ => false | _ => true)

/-- §3.2, §3.4.1: the host's stored table of the remote host's Address IDs.

* §3.2: "A host MUST store the mappings between Address IDs and addresses both
  for itself and the remote host." The bindings from MP_JOIN packets and the
  implicit ID 0 are stored (`peerJoinTable`), until a REMOVE_ADDR removes them.
* §3.4.1: "a host MUST treat address advertisements as soft state". An
  advertised binding is never a commitment: the receiver "MAY discard incoming
  address advertisements at will" on arrival (`accepted` false in
  `AddrTable.afterReceived`), and as soft state it may also drop one it stored
  at any later time, without telling the advertiser (the echo with E = 1
  confirms receipt, not retention). So the stored table holds every MP_JOIN
  binding, and each advertised binding in it is optional.
* Nothing else is stored: every entry is one the received options define.

The advertiser's side of soft state follows: since the peer's table need not
hold any advertised address, an advertiser cannot take an ADD_ADDR as known to
the peer, and it "MAY choose to refresh advertisements periodically" by
sending the same Address ID with the same address again, which `addAddrIdOk`
allows and which the receiver handles as any fresh ADD_ADDR. -/
def PeerAddrTableStored (firstSubflowPeerAddr : IpAddr)
    (received : List (IpAddr × Bool × MptcpOption)) (stored : AddrTable) : Prop :=
  (∀ e ∈ peerJoinTable firstSubflowPeerAddr received, e ∈ stored) ∧
  (∀ e ∈ stored, e ∈ peerAddrTable firstSubflowPeerAddr received)

/-- §3.4.2, §3.8: a REMOVE_ADDR for an unknown Address ID is silently ignored.
"Known" is the stored table of the remote host's Address IDs
(`PeerAddrTableStored`), which holds the IDs learned from the peer's MP_JOIN
packets and ADD_ADDR options, and the implicit ID 0. The IDs it removes are
those listed that are in that table. -/
def removedIds (peer : AddrTable) : MptcpOption → List UInt8
  | .removeAddr ids => ids.filter (fun i => i ∈ peer.map Prod.fst)
  | _ => []

/-! ## MP_PRIO (§3.3.8) -/

/-- §3.3.8: MP_PRIO sets the backup flag of the subflow it is sent on, as a
request from the data receiver to the data sender for one direction. -/
def prioApply (current : Bool) : MptcpOption → Bool
  | .prio b => b
  | _ => current

/-! ## MP_FASTCLOSE (§3.5) -/

/-- §3.5: MP_FASTCLOSE carries the key of the receiving host as declared in
the initial handshake, on an ACK (option A) or a RST (option R). -/
def fastCloseSenderOk (peerKey : UInt64) (seg : SegFlags) : MptcpOption → Prop
  | .fastClose k => k = peerKey ∧ senderSegmentOk seg (.fastClose k)
  | _ => True

/-- §3.5: a receiver accepts MP_FASTCLOSE only with its own key ("containing
the valid key"). -/
def fastCloseValid (ownKey : UInt64) : MptcpOption → Prop
  | .fastClose k => k = ownKey
  | _ => False

/-- A RST whose MPTCP options are at most MP_TCPRST (a "regular TCP RST";
§3.6 lets any RST carry MP_TCPRST). -/
def RegularRst (opts : List MptcpOption) : Prop :=
  ∀ o ∈ opts, ∃ t r, o = .tcpRst t r

/-- §3.5: how Host A forces the closure of the connection. `plan s` is what A
sends on subflow s.

* Option A: "Host A sends an ACK containing the MP_FASTCLOSE option on one
  subflow, containing the key of Host B ... On all the other subflows, Host A
  sends a regular TCP RST".
* Option R: "Host A sends a RST containing the MP_FASTCLOSE option on all
  subflows, containing the key of Host B". -/
def FastCloseSendOk (peerKey : UInt64) (subflows : List Nat) (plan : Nat → Reply) : Prop :=
  (∃ s ∈ subflows,
    (match plan s with
     | .segment f opts =>
       f.ack = true ∧ f.rst = false ∧ f.syn = false ∧ MptcpOption.fastClose peerKey ∈ opts
     | .rst _ => False) ∧
    ∀ t ∈ subflows, t ≠ s → ∃ opts, plan t = .rst opts ∧ RegularRst opts) ∨
  (∀ t ∈ subflows, ∃ opts, plan t = .rst opts ∧ MptcpOption.fastClose peerKey ∈ opts)

/-- §3.5: Host B's reaction to an MP_FASTCLOSE carrying its own key, received
on subflow `on`. `resp s` is what B sends on subflow s, and `closes` whether B
closes the whole connection.

* On an ACK: "Host B answers on the same subflow with a TCP RST and tears down
  all subflows also through sending TCP RST signals. Host B can now close the
  whole MPTCP connection (it transitions directly to CLOSED state)."
* On a RST: "Host B tears down all subflows by sending a TCP RST" and goes to
  CLOSED. The subflow the RST arrived on is already reset, and TCP sends a
  reset "in response to any incoming segment except another reset"
  (RFC 9293 §3.5.2), so B's RSTs go on the other subflows.

An MP_FASTCLOSE with another key is not valid and §3.5 gives it no effect. -/
def FastCloseReceiveOk (ownKey : UInt64) (subflows : List Nat) (on : Nat) (received : Reply)
    (resp : Nat → Option Reply) (closes : Bool) : Prop :=
  match received with
  | .segment f opts =>
    (f.ack = true ∧ MptcpOption.fastClose ownKey ∈ opts) →
      closes = true ∧ (∃ o, resp on = some (.rst o)) ∧
        ∀ s ∈ subflows, ∃ o, resp s = some (.rst o)
  | .rst opts =>
    MptcpOption.fastClose ownKey ∈ opts →
      closes = true ∧ ∀ s ∈ subflows, s ≠ on → ∃ o, resp s = some (.rst o)

/-- §3.5: "MP_FASTCLOSE is used to indicate to the peer that the connection
will be abruptly closed and no data will be accepted anymore": once a host has
sent MP_FASTCLOSE, or received one with its own key, it accepts no more data
on the connection. -/
def NoDataAfterFastClose (sentFastClose acceptsData : Bool) (receivedValidFastClose : Bool) : Prop :=
  sentFastClose = true ∨ receivedValidFastClose = true → acceptsData = false

/-! ## MP_TCPRST (§3.6) -/

/-- §3.6: MP_TCPRST is carried on a TCP RST. U, V, W MUST be 0 on send
(`senderReservedZero`) and are ignored on receipt (`decode`). -/
def tcpRstSenderOk (seg : SegFlags) : MptcpOption → Prop
  | .tcpRst .. => seg.rst = true
  | _ => True

/-! ## MP_FAIL and fallback (§3.1, §3.7) -/

/-- Segments that carry no MPTCP option: what a host sends once it has fallen
back to regular TCP. §3.7: "Once MPTCP falls back to regular TCP, it MUST NOT
revert to MPTCP later in the connection." -/
def NoOptionsAfterFallback (after : List (List MptcpOption)) : Prop :=
  ∀ opts ∈ after, opts = []

/-- §3.1, §3.7: a handshake whose outcome is regular TCP leaves the connection
regular TCP for good. §3.1: when the SYN/ACK has no MP_CAPABLE "the MPTCP
session MUST operate as a regular, single-path TCP session"; when the third
packet has none "the session MUST fall back to operating as a regular,
single-path TCP session"; a compromised negotiation means "no longer include
MPTCP options in future TCP packets". §3.7: "Once MPTCP falls back to regular
TCP, it MUST NOT revert to MPTCP later in the connection."

`outcome` is `handshakeOutcome` of the first subflow as this host saw it (the
initiator once it has the SYN/ACK, its own ACK being `InitiatorAck`'s; the
responder once it has the third packet). `later` is every segment the host
sends on the connection after that: none carries an MPTCP option (no DSS,
ADD_ADDR, MP_JOIN, MP_PRIO, MP_FASTCLOSE, MP_TCPRST, MP_FAIL or MP_CAPABLE),
and in particular no MP_JOIN subflow is opened. -/
def NoMptcpAfterRegularHandshake (outcome : HandshakeOutcome) (later : List (List MptcpOption)) :
    Prop :=
  outcome = .regularTcp → NoOptionsAfterFallback later

/-- §3.1: "If at any point in the handshake either party thinks the MPTCP
negotiation is compromised -- for example, by a middlebox corrupting the TCP
options or by unexpected ACK numbers being present -- the host MUST stop using
MPTCP and no longer include MPTCP options in future TCP packets." `echoBad`
is an echoed key that is not the host's own (`echoMismatch`: the options were
corrupted), `unexpectedAck` an ACK number in the handshake that the host did
not expect, `otherJudgment` any other reason the host has. `future` is every
later segment of the connection. -/
def StopMptcpWhenCompromised (echoBad unexpectedAck otherJudgment : Bool)
    (future : List (List MptcpOption)) : Prop :=
  (echoBad || unexpectedAck || otherJudgment) = true → NoOptionsAfterFallback future

/-- §3.7: MP_FAIL is sent on a RST (multiple subflows, or non-contiguous data)
or on the subflow-level ACK (single subflow, contiguous data). Its DSN is the
DSN at the start of the mapping whose checksum failed. -/
def failSenderOk (seg : SegFlags) (failedMappingDsn : UInt64) : MptcpOption → Prop
  | .fail d => d = failedMappingDsn ∧ senderSegmentOk seg (.fail d)
  | _ => True

/-- RFC 8684 §3.7: outstanding (subflow position, data position) bindings
form one contiguous interval with a single linear mapping. A hole-free set
of DSNs alone is insufficient: reinjected data may occur in a different
order on the subflow. Repeated copies of the same binding are harmless. -/
def outstandingContiguous : List (Nat × Nat) → Bool
  | [] => true
  | p :: ps =>
    let lo := ps.foldl (fun n q => min n q.1) p.1
    let hi := ps.foldl (fun n q => max n q.1) p.1
    ps.all (fun q => q.1 + p.2 == p.1 + q.2) &&
      (List.range (hi - lo + 1)).all (fun i => (p :: ps).any (fun q => q.1 == lo + i))

/-- RFC 8684 §3.7: the state determining whether checksum fallback can keep
the current subflow. `outstandingOffsets` lists the unwrapped subflow and data
positions of every unacknowledged data octet in flight on that subflow,
including reinjected data from subflows that have already closed. -/
structure FallbackView where
  activeSubflows : List Nat
  outstandingOffsets : List (Nat × Nat)

/-- RFC 8684 §3.7: retaining a checksum-failed path requires that it be the
only active subflow and all data in flight be contiguous. -/
def FallbackView.canKeep (v : FallbackView) (subflow : Nat) : Bool :=
  v.activeSubflows == [subflow] && outstandingContiguous v.outstandingOffsets

-- RFC 8684 §3.7: contiguous DSNs in the wrong subflow order cannot fall back.
#guard outstandingContiguous [(1, 100), (2, 101), (1, 100)]
#guard !outstandingContiguous [(1, 101), (2, 100)]
#guard !outstandingContiguous [(1, 100), (3, 102)]

/-- §3.7: the allowed reactions of a receiver to a DSS checksum failure on a
mapping starting at `dsn`.

* With several subflows, or non-contiguous data in flight: close the subflow
  with a RST that includes MP_FAIL(dsn).
* With a single subflow and contiguous data: send MP_FAIL(dsn) on the
  subflow-level ACK. -/
def ChecksumFailureReply (singleSubflowContiguous : Bool) (dsn : UInt64) (reply : Reply) : Prop :=
  match reply with
  | .rst opts => MptcpOption.fail dsn ∈ opts
  | .segment f opts => singleSubflowContiguous = true ∧ f.ack = true ∧ f.rst = false ∧
      MptcpOption.fail dsn ∈ opts

/-- RFC 8684 §3.3.1, §3.3.3: one received data-sequence octet. A DATA_FIN
is represented by receipt of its mapping, rather than by a TCP payload byte. -/
structure Reception where
  /-- Offset of the octet in the peer's data sequence space. -/
  offset : Nat
  subflow : Nat
  /-- RFC 8684 §3.7: unwrapped position of the copy on its TCP subflow.
  DSNs need not increase in the order data is sent on a subflow. -/
  subflowOffset : Nat
  /-- The octet was mapped through a finite mapping (DSS or MP_CAPABLE data
  parameters), not through an infinite mapping in effect on the subflow. -/
  finiteMapping : Bool
  deriving DecidableEq, Repr

/-- §3.7: "The receiver of this option MUST discard all data following the
data sequence number specified. Failed data MUST NOT be DATA_ACKed and so will
be retransmitted on other subflows (Section 3.3.6)." §3.7 also says why: "all
data from the start of the segment that failed the checksum onward is not
trustworthy".

The failed data is what arrived on the failed subflow through its finite
mappings at or after the failed DSN, or physically at or after the failed
mapping's subflow position. The latter also catches later subflow bytes with
earlier DSNs when the stream is not contiguous. Offsets are unwrapped and the
failed data offset is tied to the wire DSN. `receptions` is the receiver's
current data copies, not a log of already-delivered application data.

This is the receiving side of the affected data direction. For a locally
detected checksum error, its IDSN is the peer's IDSN. An MP_FAIL received from
the peer instead names this host's outgoing data direction: it must never
be applied to the unrelated incoming stream using the peer's IDSN. Nor does
it authorize deleting the sender's retained payload: §3.3.2 and §3.3.6 still
require retaining that data for retransmission on other subflows (`MayFree`).

The bound lifts by itself: the same octets resent on another subflow, or
under the infinite mapping that restarts the subflow in the single-subflow case
(§3.7), are other copies and may be kept. -/
def FailedDataDiscarded (peerIdsn failDsn : UInt64) (failedSubflow : Nat)
    (receptions : List Reception) (kept : Reception → Bool)
    (failOffset failedSubflowStart : Nat) : Prop :=
  dsnAt peerIdsn failOffset = failDsn ∧
    ∀ r ∈ receptions, r.subflow = failedSubflow → r.finiteMapping = true →
      (failOffset ≤ r.offset ∨ failedSubflowStart ≤ r.subflowOffset) → kept r = false

/-- RFC 8684 §3.3.2, §3.7: bytes already covered by the previous cumulative
Data ACK or already delivered to the application remain accepted after their
copies are released. Delivery can precede a delayed Data ACK. Every other
newly accepted data-sequence octet requires a kept copy.
With `DataAckValue`, the Data ACK passes failed data only after replacement
copies arrive; choosing to discard current copies cannot revoke a past ACK. -/
def AcceptedFromKept (receptions : List Reception) (kept : Reception → Bool)
    (accepted : Nat → Prop) (previousAckOffset deliveredPrefix : Nat) : Prop :=
  let retainedBoundary := max previousAckOffset deliveredPrefix
  1 ≤ previousAckOffset ∧ 1 ≤ deliveredPrefix ∧ (∀ k, k < retainedBoundary → accepted k) ∧
    ∀ k, retainedBoundary ≤ k → accepted k →
      ∃ r ∈ receptions, r.offset = k ∧ kept r = true

/-- §3.3.1: the assembled mapping bytes come from received TCP payloads,
with every covered subflow position present. The list may be out of order and
contain duplicates; one copy at each position supplies the assembled octet.
No checksum verdict is made merely because some TCP segments are still absent.
`start` is the mapping's unwrapped subflow position. -/
def MappingAssembled (start : Nat) (m : Mapping) (dataFin : Bool)
    (segments : List SegmentView) (assembled : Bytes) : Prop :=
  start % 2 ^ 32 = m.ssn.toNat ∧ assembled.length = subflowLength m dataFin ∧
  ∀ j, j < assembled.length →
    ∃ s ∈ segments, ∃ i, i < s.payload.length ∧ s.relSeq + i = start + j ∧
      s.payload[i]? = assembled[j]?

/-- §3.3.1, §3.3.3: accepting an entire finite mapping at connection level requires
complete mapped bytes and a successful checksum when negotiated. A pure
DATA_FIN supplies no payload bytes. Presence errors still require the RST in
`ReplyToChecksumPresence`, and complete checksum failures use
`ChecksumFailureHandled`. Partial acceptance without checksums is separately
permitted by `MappingOctetAcceptedOk`. -/
def MappingAcceptedOk (negotiated : Bool) (start : Nat) (dsn64 : UInt64)
    (m : Mapping) (dataFin : Bool) (segments : List SegmentView)
    (assembled : Bytes) (accepted : Bool) : Prop :=
  accepted = true → m.dataLevelLength ≠ 0 ∧
    m.dsn.low32 = dsn64.toNat % 2 ^ 32 ∧
    (m.dsn.wide = true → m.dsn = .long dsn64) ∧
    MappingAssembled start m dataFin segments assembled ∧
    checksumPresenceOk negotiated m = true ∧
    ∀ cs, m.checksum = some cs → dssChecksumValid dsn64 m.ssn m.dataLevelLength assembled cs

/-- RFC 8684 §3.3.1: an arriving mapped payload octet may be accepted before
the rest of its mapping when checksums are disabled. With checksums enabled,
the entire mapping must first verify. `j` is the octet's index in the mapping. -/
def MappingOctetAcceptedOk (negotiated : Bool) (start : Nat) (dsn64 : UInt64)
    (m : Mapping) (dataFin : Bool) (segments : List SegmentView)
    (assembled : Bytes) (j : Nat) (accepted : Bool) : Prop :=
  accepted = true → m.dataLevelLength ≠ 0 ∧ j < subflowLength m dataFin ∧
    m.dsn.low32 = dsn64.toNat % 2 ^ 32 ∧
    (m.dsn.wide = true → m.dsn = .long dsn64) ∧
    start % 2 ^ 32 = m.ssn.toNat ∧ checksumPresenceOk negotiated m = true ∧
    (∃ s ∈ segments, ∃ i, i < s.payload.length ∧ s.relSeq + i = start + j) ∧
    (negotiated = true → MappingAcceptedOk negotiated start dsn64 m dataFin segments assembled true)

/-- §3.3.1, §3.7: a complete finite mapping whose checksum does not verify. `received`
is the subflow data the receiver got in the subflow sequence space the mapping
covers (`subflowLength` octets; none for a DATA_FIN not attached to data, whose
checksum covers only the pseudo-header, §3.3.3), and `dsn64` the mapping's full
DSN. "A checksum will fail if the data has been changed in any way." -/
def ChecksumFails (dsn64 : UInt64) (m : Mapping) (received : Bytes) (dataFin : Bool) : Prop :=
  m.dataLevelLength ≠ 0 ∧ received.length = subflowLength m dataFin ∧
    ∃ cs, m.checksum = some cs ∧ ¬ dssChecksumValid dsn64 m.ssn m.dataLevelLength received cs

/-- §3.3.1, §3.7: what a receiver must do when a mapping's checksum fails.
"If this checksum fails, it will trigger a failure of the subflow, or a
fallback to regular TCP, as documented in Section 3.7."

* The data is not trusted: "all data from the start of the segment that failed
  the checksum onward is not trustworthy", and "Failed data MUST NOT be
  DATA_ACKed". Every copy that arrived on this subflow through its finite
  mappings at or after the mapping's DSN is discarded (`FailedDataDiscarded`
  with the mapping's DSN; with `AcceptedFromKept` and `DataAckValue` it is
  never accepted or DATA_ACKed). A receiver therefore cannot accept or
  DATA_ACK a mapping's data before its checksum has verified.
* A reply is sent: with several subflows "the affected subflow must be
  immediately closed with a RST that includes an MP_FAIL option", and with
  non-contiguous data "the receiver MUST close the subflow with a RST with
  MP_FAIL"; with a single subflow and contiguous data "it will send back an
  MP_FAIL option on the subflow-level ACK" (or closes with the RST). The
  MP_FAIL carries the DSN at the start of the mapping (`ChecksumFailureReply`).

`receptions` and `kept` are as in `FailedDataDiscarded`; `reply` is what the
receiver sends on the subflow in response. -/
def ChecksumFailureHandled (peerIdsn dsn64 : UInt64) (m : Mapping) (received : Bytes)
    (subflow : Nat) (receptions : List Reception) (kept : Reception → Bool)
    (state : FallbackView) (reply : Option Reply) (dataFin : Bool)
    (failOffset subflowStart : Nat) (segments : List SegmentView) : Prop :=
  MappingAssembled subflowStart m dataFin segments received →
  ChecksumFails dsn64 m received dataFin →
    FailedDataDiscarded peerIdsn dsn64 subflow receptions kept failOffset subflowStart ∧
    ∃ r, reply = some r ∧ ChecksumFailureReply (state.canKeep subflow) dsn64 r

/-- §3.7: falling back on the first subflow, the sender sends one final DSS
mapping with Data-Level Length 0 (infinite mapping) and then no MPTCP
options. -/
def isInfiniteMapping : MptcpOption → Prop
  | .dss d => ∃ m, d.mapping = some m ∧ m.dataLevelLength = 0
  | _ => False

/-- Why a host sends an infinite mapping (§3.7). -/
inductive InfiniteCause where
  /-- An MP_FAIL on the subflow-level ACK, with all unacknowledged data in
  flight contiguous. `intactDsn` and `intactSsn` start the most recent segment
  known to be delivered intact (DATA_ACKed). -/
  | failContiguous (intactDsn : UInt64) (intactSsn : UInt32)
  /-- After a RST with MP_FAIL(failDsn), on the one remaining subflow. -/
  | failNonContiguous (failDsn : UInt64)
  /-- An ACK for data without a Data ACK on the first subflow. -/
  | noDataAck
  deriving DecidableEq, Repr

/-- §3.7: what an infinite mapping states.

* Data-Level Length 0 and checksum 0 (§3.3.1), the checksum present iff
  checksums were negotiated (§3.3).
* Contiguous MP_FAIL case: it "acts retroactively, referring to the start of
  the subflow sequence number of the most recent segment that was known to be
  delivered intact (i.e., was successfully DATA_ACKed)".
* Non-contiguous case: "This mapping will begin from the data-level sequence
  number that was declared in the MP_FAIL."
* Every case: its start keeps the binding of any finite mapping already
  declared on the subflow that covers that subflow sequence number (§3.3.1, a
  mapping is fixed). -/
def InfiniteMappingOk (negotiated : Bool) (history : List Declared) (cause : InfiniteCause)
    (dsn64 : UInt64) (m : Mapping) (subflowOffset : Nat) : Prop :=
  m.dataLevelLength = 0 ∧ checksumPresenceOk negotiated m = true ∧
  subflowOffset % 2 ^ 32 = m.ssn.toNat ∧ (∀ h ∈ history, h.wellFormed) ∧
  (∀ cs, m.checksum = some cs → cs = 0) ∧
  m.dsn.low32 = dsn64.toNat % 2 ^ 32 ∧ (m.dsn.wide = true → m.dsn = .long dsn64) ∧
  (∀ h ∈ history, h.dataLevelLength ≠ 0 → h.covers subflowOffset →
    dsn64 = h.dsn64 + UInt64.ofNat (subflowOffset - h.subflowOffset)) ∧
  (match cause with
   | .failContiguous d s => dsn64 = d ∧ m.ssn = s
   | .failNonContiguous d => dsn64 = d
   | .noDataAck => True)

/-- §3.7: "When a connection has fallen back with an infinite mapping, only one
subflow can send data". `dataSubflows` lists the subflow of every data segment
the host sends after its infinite mapping. -/
def SingleSendingSubflow (dataSubflows : List Nat) : Prop :=
  ∀ a ∈ dataSubflows, ∀ b ∈ dataSubflows, a = b

/-- RFC 8684 §3.7: after the final infinite mapping, subsequent new data uses
that subflow alone and no further MPTCP options are sent. `later` excludes
retransmitted copies of the final infinite-mapping segment. This applies to
every infinite-mapping cause, including recovery on a new single subflow
after a non-contiguous failure. -/
def InfiniteFallbackOk (on : Nat) (later : List (Nat × SegmentView × List MptcpOption)) : Prop :=
  ∀ s ∈ later, (s.2.1.payload ≠ [] → s.1 = on) ∧ s.2.2 = []

/-- §3.7: "the receiver of an MP_FAIL MUST also respond with an MP_FAIL in the
reverse direction and entirely revert to a regular TCP session". `received`
is the segment that carried the MP_FAIL (on the subflow-level ACK, not a RST);
`after` is every new segment the host sends on the connection from then on
(retransmitted copies do not delay the first new packet). They
are a first part, each segment of which carries only MP_FAIL and the infinite
mapping (which the host, as data sender with contiguous data in flight, "will
signal" on "the first new packet"), with at least one MP_FAIL; then segments
with no MPTCP option at all. The RFC does not fix the DSN of the reply
MP_FAIL. -/
def MustAnswerFail (received : Reply) (state : FallbackView) (after : List (List MptcpOption)) :
    Prop :=
  match received with
  | .segment _ opts =>
    (∃ d, MptcpOption.fail d ∈ opts) →
      ∃ pre post, after = pre ++ post ∧
        (∃ o ∈ pre, ∃ d, MptcpOption.fail d ∈ o) ∧
        (∀ o ∈ pre, o ≠ [] ∧ ∀ x ∈ o, (∃ d, x = .fail d) ∨ isInfiniteMapping x) ∧
        (outstandingContiguous state.outstandingOffsets = true → ∃ first rest, pre = first :: rest ∧
          ∃ x ∈ first, isInfiniteMapping x) ∧
        NoOptionsAfterFallback post
  | .rst _ => True

/-- §3.7: an ACK for data (not just the SYN) arriving without a DSS Data ACK
means the path is not MPTCP capable, in the corner case §3.7 sets up: the
sender includes a mapping in every segment "until one of the sent segments has
been acknowledged with a DSS option containing a Data ACK. Upon reception of
the acknowledgment, the sender has the confirmation that the DSS option passes
in both directions". `dataAckSeen` is whether such an acknowledgment has
arrived on the subflow.

* Once it has, §3.3.2 governs: the Data ACK may be "present in segments only
  when the Data ACK value advances, and this behavior MUST be treated as
  valid". An ACK without a Data ACK then triggers no reaction (`r = none`):
  no RST and no fallback for that reason.

Before it has:

* On an MP_JOIN subflow: "the host MUST close the subflow with a RST" (an
  MP_TCPRST "Middlebox interference" is a SHOULD).
* On the first subflow, "before any additional subflows are added, the
  implementation MUST drop out of MPTCP mode and fall back to regular TCP. The
  sender will send one final Data Sequence Mapping, with the Data-Level Length
  value of 0 ... and then revert to sending data on the single subflow without
  any MPTCP options."
* On the first subflow once other subflows exist, §3.7 gives no reaction. -/
inductive NoDataAckReaction where
  | resetSubflow (opts : List MptcpOption)
  | fallBack (finalDss : MptcpOption)
  deriving Repr

def ReactToAckWithoutDataAck (dataAckSeen isJoinSubflow otherSubflows : Bool)
    (r : Option NoDataAckReaction) (after : List (List MptcpOption)) : Prop :=
  if dataAckSeen = true then r = none
  else if isJoinSubflow = true then
    match r with
    | some (.resetSubflow _) => True
    | _ => False
  else if otherSubflows = false then
    match r with
    | some (.fallBack d) => isInfiniteMapping d ∧ NoOptionsAfterFallback after
    | _ => False
  else True

/-! ## Error table (§3.8) -/

/-- §3.8: the required reactions it lists.

* Unknown token in MP_JOIN, HMAC failure in the MP_JOIN ACK, or missing
  MP_JOIN in the SYN/ACK: send RST (`ResponderJoinReply`, `InitiatorJoinAck`,
  `ResponderJoinFinal`).
* DSN out of window: drop the data, send no Data ACK (`dsnInWindow`,
  `AcceptOctetOk`, `OutOfWindowReplyOk`).
* Remove request for an unknown Address ID: silently ignore (`removedIds`). -/
inductive ErrorCase where
  | joinUnknownToken
  | joinHmacFailure
  | joinMissingInSynAck
  | dsnOutOfWindow
  | removeUnknownAddrId
  deriving DecidableEq, Repr

inductive Reaction where
  | sendRst
  | dropNoDataAck
  | ignore
  deriving DecidableEq, Repr

def requiredReaction : ErrorCase → Reaction
  | .joinUnknownToken | .joinHmacFailure | .joinMissingInSynAck => .sendRst
  | .dsnOutOfWindow => .dropNoDataAck
  | .removeUnknownAddrId => .ignore

/-- What a receiver does with a rejected MP_CAPABLE. -/
inductive CapableRejectReaction where
  /-- Ignore the option; the handshake is a regular TCP handshake. -/
  | ignoreOption
  /-- Ignore the whole segment. -/
  | ignoreSegment
  deriving DecidableEq, Repr

/-- The reactions the RFCs require for a rejected MP_CAPABLE on a segment with
flags `ctx`.

* B = 1, v1 (RFC 8684 §3.1): "the MP_CAPABLE in this SYN MUST be silently
  ignored, which triggers a fallback to regular TCP". This host speaks v1, so
  this also covers a SYN proposing a version above 1.
* B = 1, v0 (RFC 6824 §3.1): "this SYN MUST be silently ignored".
* No crypto bit (RFC 8684 §3.1, RFC 6824 §3.1): "the MP_CAPABLE option MUST be
  treated as invalid and ignored (that is, it must be treated as a regular TCP
  handshake)".
* Both B rules speak of a SYN; for a segment without SYN, and for the other
  rejections, the RFCs state no reaction. -/
def CapableErrorReaction (ctx : SegFlags) : DecodeError → CapableRejectReaction → Prop
  | .capableExtensibility v, r =>
    ctx.syn = true → r = (if v = 0 then .ignoreSegment else .ignoreOption)
  | .capableNoCrypto, r => r = .ignoreOption
  | _, _ => True

/-! ## RFC examples and rejected inputs

Section 3.1's checksum example has A=0 in the SYN and A=1 in the
SYN/ACK. The ACK confirms A=1. Keys below instantiate the symbolic keys
in the RFC; they are fixtures, not cryptographic known-answer vectors.
-/
namespace Examples

private def noChecksum : FlagsV1 := ⟨false, false, 1⟩
private def withChecksum : FlagsV1 := ⟨true, false, 1⟩
private def policy : HostPolicy := ⟨[1], fun _ => 1, false, true⟩

example : checksumsUsed (.synV1 1 noChecksum) (.synAckV1 withChecksum 2) = true := by
  decide

example : InitiatorAck policy 1 (.synV1 1 noChecksum)
    (some (.synAckV1 withChecksum 2)) false (some (.ackV1 withChecksum 1 2)) := by
  refine ⟨.ackV1 withChecksum 1 2, rfl, rfl, rfl, rfl, rfl, rfl⟩

example : ¬ InitiatorAck policy 1 (.synV1 1 noChecksum)
    (some (.synAckV1 withChecksum 2)) false (some (.ackV1 noChecksum 1 2)) := by
  simp [InitiatorAck, synAckAnswers, policy, noChecksum, withChecksum,
    Capable.version, Capable.crypto, Capable.synAckKey?, Capable.ackKeys?,
    Capable.checksumRequired, checksumsUsed]

-- Section 3.2 Figure 8: each side authenticates its own nonce first,
-- using its own key first. The two wire forms truncate different lengths.
example (keyA keyB : UInt64) (nonceA nonceB : UInt32) :
    joinSynAckHmac keyB keyA nonceB nonceA =
      u64 ((hmacSha256 (be64 keyB ++ be64 keyA)
        (be32 nonceB ++ be32 nonceA)).take 8) := by rfl

example (keyA keyB : UInt64) (nonceA nonceB : UInt32) :
    joinAckHmac keyA keyB nonceA nonceB =
      (hmacSha256 (be64 keyA ++ be64 keyB)
        (be32 nonceA ++ be32 nonceB)).take 20 := by rfl

example (keyA keyB : UInt64) (nonceA nonceB : UInt32) :
    ResponderJoinFinal ⟨keyA, keyB⟩ nonceA nonceB
      [.joinAck (joinAckHmac keyA keyB nonceA nonceB)]
      (.segment ⟨false, true, false⟩ []) := by
  constructor
  · intro _; exact ⟨rfl, rfl, rfl⟩
  · intro h
    exact False.elim (h ⟨.joinAck (joinAckHmac keyA keyB nonceA nonceB), by simp,
      rfl⟩)

example : ResponderJoinFinal ⟨1, 2⟩ 3 4 [] (.rst []) := by
  simp [ResponderJoinFinal]

example : ¬ ResponderJoinFinal ⟨1, 2⟩ 3 4 [] (.segment ⟨false, true, false⟩ []) := by
  simp [ResponderJoinFinal]

example : joinInitiatorStep .preEstablished false = .preEstablished ∧
    joinInitiatorStep .preEstablished true = .established := by decide

example : ¬ PreEstablishedSendOk .preEstablished [0x41] := by
  unfold PreEstablishedSendOk
  decide

-- Section 3.3.3: DSN 80, length 11 maps ten data octets, FIN at 90,
-- and Data ACK 91. Figure 9 carries a full DSN and no checksum here.
private def finMapping : Mapping := ⟨.long 80, 1, 11, none⟩

example : decode ⟨false, true, false⟩
    [30, 18, 0x20, 0x1c, 0, 0, 0, 0, 0, 0, 0, 80, 0, 0, 0, 1, 0, 11] =
    .ok (.dss ⟨none, some finMapping, true⟩) := by rfl

example : subflowLength finMapping true = 10 ∧ dataFinDsn 80 finMapping = 90 ∧
    dataFinAck 80 finMapping = 91 := by decide

-- A standalone DATA_FIN consumes sequence space without subflow data.
example : MappingSenderOk false ⟨⟨false, true, false⟩, 0, []⟩ true
    ⟨.long 90, 0, 1, none⟩ 90 [] := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro _; rfl
  · refine ⟨by decide, ?_, ?_, ?_, ?_⟩
    · intro _; exact ⟨rfl, rfl, rfl⟩
    · intro h; exact False.elim (h rfl)
    · intro i hi; exact False.elim (Nat.not_lt_zero i hi)
    · intro cs h; cases h

example : ¬ MappingSenderOk false ⟨⟨false, true, false⟩, 0, []⟩ true
    ⟨.long 90, 1, 1, none⟩ 90 [] := by
  intro h
  have bad : (1 : UInt32) = 0 := (h.2.2.2.2.1 rfl).2.1
  exact (by decide : ¬ (1 : UInt32) = 0) bad

-- Sections 3.4.1 and 3.4.2: an ID may refresh its port but cannot
-- change address before removal. The RFC leaves the address values open.
example : addAddrIdOk [(1, .v4 [192, 0, 2, 1])]
    { addrId := 1, addr := .v4 [192, 0, 2, 1], port := some 443,
      echo := false, truncHmac := none } := by
  simp [addAddrIdOk, addrIdOk]

example : ¬ addAddrIdOk [(1, .v4 [192, 0, 2, 1])]
    { addrId := 1, addr := .v4 [192, 0, 2, 2], port := some 443,
      echo := false, truncHmac := none } := by
  simp [addAddrIdOk, addrIdOk]

-- RFC 6824 section 3.1 Figure 4: the SYN carries one key in v0;
-- RFC 8684 section 3.1 Figure 4: the v1 SYN carries no key.
example : decode ⟨true, false, false⟩
    [30, 12, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1] =
    .ok (.capable (.synV0 ⟨false, 1⟩ 1)) := by rfl

example : decode ⟨true, false, false⟩ [30, 4, 1, 1] =
    .ok (.capable (.synV1 1 noChecksum)) := by rfl

-- Rejected inputs: wrong kind, truncated option, no crypto proposal,
-- unsupported extensibility, JOIN on the wrong handshake leg, and
-- checksum corruption. These exercise the real decoder and checksum.
example : decode ⟨true, false, false⟩ [29, 4, 1, 1] = .error .notMptcpKind := by rfl
example : decode ⟨true, false, false⟩ [30, 5, 1, 1] = .error .lengthFieldMismatch := by rfl
example : decode ⟨true, false, false⟩ [30, 4, 1, 0] = .error .capableNoCrypto := by rfl
example : decode ⟨true, false, false⟩ [30, 4, 1, 0x41] =
    .error (.capableExtensibility 1) := by rfl
example : decode ⟨false, true, false⟩
    [30, 12, 0x10, 0, 0, 0, 0, 2, 0, 0, 0, 3] = .error .joinBadLength := by rfl
example : dssChecksumValid 0 1 1 [0x12] (dssChecksum 0 1 1 [0x12]) := by decide
example : ¬ dssChecksumValid 0 1 1 [0x13] (dssChecksum 0 1 1 [0x12]) := by decide

end Examples
end MptcpSpec
