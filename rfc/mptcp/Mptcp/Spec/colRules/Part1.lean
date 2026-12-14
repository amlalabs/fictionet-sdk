import Mptcp.Spec.Core
import Mptcp.Spec.Core.Crypto
import TcpProtoSpec

section

/-!
# MPTCP connection rules

RFC 8684 connection state, negotiation histories, mapping histories,
address tables, close and fallback obligations. Wire types, codecs, hash
primitives and checksums are imported from the protocol specification.
The host completes v1 negotiation; v0 wire forms remain decodable.
Each rule quotes the sentence of the RFC it states; the RFC texts are in
`Rfc8684.lean` and `Rfc6182.lean` beside this file.

## MUST table

| RFC section | MUST or MUST NOT obligation | Definition |
| --- | --- | --- |
| 8684 3 | Do not count signaling duplicate ACKs as congestion; DSS has the section 4 exception | `DupAckCongestionOk` |
| 8684 3 | Validate TCP sequence and ACK before processing signals | `ProcessSignalsOk`, `tcpValid`; TCP's own verdict (`TcpProtoSpec.RxDecision`): `TcpTook`, `ProcessSignalsAfterTcpOk` |
| 8684 3.1 | Reply version does not exceed the offered version | `synAckAnswers`, `ResponderReply` |
| 8684 3.1 | Keep keys unique across current connections | `keyUniqueAcross` |
| 8684 3.1 | Keys are hard to guess | `keysHardToGuess` |
| 8684 3.1 | Stateless token collision without regeneration falls back without MP_CAPABLE | `statelessServerReply` |
| 8684 3.1 | Include MP_CAPABLE on the first ACK even without data | `InitiatorAck` |
| 8684 3.1 | Stop MPTCP and future options when negotiation is compromised | `StopMptcpWhenCompromised`, `NoMptcpAfterRegularHandshake` |
| 8684 3.1 | Do not establish further subflows until DSS traverses the path | `mayStartSubflows` |
| 8684 3.1 | Ignore unrecognized B in a SYN | `CapableErrorReaction` |
| 8684 3.1 | Do not open toward the first source endpoint when C is set | `mayOpenSubflowTo` |
| 8684 3.1 | Specify a crypto algorithm; ignore the option if no crypto bit is set | `decodeCapable`, `CapableErrorReaction` |
| 8684 3.1 | Use checksums if either endpoint requires them, including A=0 then A=1 | `checksumsUsed`, `InitiatorAck` |
| 8684 3.1 | Fall back when unwilling to honor the peer's checksum requirement | `ResponderReply`, `InitiatorAck`, `ReceivedChecksumRequirementOk` |
| 8684 3.1 | Respond without MP_CAPABLE when no proposal is supported | `ResponderReply` |
| 8684 3.1 | Missing MP_CAPABLE in SYN/ACK makes a regular TCP session | `handshakeOutcome`, `InitiatorAck` |
| 8684 3.1 | A SYN without MP_CAPABLE gets no MP_CAPABLE in SYN/ACK | `ResponderReply` |
| 8684 3.1 | Missing MP_CAPABLE in the final ACK falls back | `handshakeOutcome` |
| 8684 3.2 | Store Address ID to address mappings, including the initial ID zero | `initialAddrTable`, `PeerAddrTableStored` |
| 8684 3.2 | ACK the final JOIN packet and retransmit it if its ACK is absent | `ResponderJoinFinal`, `PreEstablishedTimeoutOk`, `r2MinMs`; the JOIN SYN and SYN/ACK under RFC 9293 3.8.3 (MUST-23): `r2SynMinMs` |
| 8684 3.2 | Reset unknown-token or refused JOIN | `ResponderJoinReply` |
| 8684 3.2 | Reset JOIN on an incorrect SYN/ACK HMAC | `InitiatorJoinAck` |
| 8684 3.2 | Reset JOIN on an incorrect or missing final HMAC | `ResponderJoinFinal` |
| 8684 3.2 | Reset JOIN when its SYN/ACK lacks MP_JOIN | `InitiatorJoinAck` |
| 8684 3.2 | Demultiplex JOIN SYNs by token | `JoinDemultiplexed` |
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
| 6182 2.2.3, 8684 3.3.7 | Do not unduly harm single-path users or other MPTCP flows at a shared bottleneck | `SharedBottleneckOk` |
| 8684 3.4.1 | Validate TCP before processing address signals | `ProcessSignalsOk` |
| 8684 3.4.1 | Address IDs identify one address for the connection lifetime until removal | `addrIdOk`, `addAddrIdOk` |
| 8684 3.4.1 | Treat advertisements as soft state | `AddAddrReceive`, `PeerAddrTableStored` |
| 8684 3.4.1 | Refresh an existing ID only with the same address | `addAddrIdOk` |
| 8684 3.4.1 | Remove the old ID before replacing its address | `AddrTable.after`, `addAddrIdOk` |
| 8684 3.4.1 | Do not count non-DSS signaling duplicate ACKs as congestion | `DupAckCongestionOk` |
| 8684 3.4.2 | Validate TCP before REMOVE_ADDR | `ProcessSignalsOk` |
| 8684 3.4.2 | Close a functioning subflow using FIN | `CloseFunctioningOk`, `RemoveAddrCloseOk` |
| 8684 3.7 | Include mappings until a Data ACK confirms the path | `MappingRequiredUntilDataAck` |
| 8684 3.7 | Reset a new subflow lacking Data ACK confirmation | `ReactToAckWithoutDataAck` |
| 8684 3.7 | Drop out of MPTCP and fall back to regular TCP when data is ACKed without a DSS Data ACK on the first subflow before any additional subflow is added | `ReactToAckWithoutDataAck` |
| 8684 3.7 | Discard data at and beyond an MP_FAIL sequence number | `FailedDataDiscarded` |
| 8684 3.7 | Never Data ACK failed data | `FailedDataDiscarded` |
| 8684 3.7 | Answer MP_FAIL with MP_FAIL and revert to regular TCP | `MustAnswerFail` |
| 8684 3.7 | For noncontiguous outstanding data, reset with MP_FAIL and discard failed-path data | `ChecksumFailureHandled`, `AcceptedFromKept` |
| 8684 3.7 | After infinite mapping use only subflow ACKs | `MayFree`, `InfiniteFallbackOk` |
| 8684 3.7 | Never return to MPTCP after fallback | `NoOptionsAfterFallback`, `InfiniteFallbackOk` |
| 8684 3.8, 3.9.3 | Reset JOIN for an unknown token, failed HMAC authentication, or missing MP_JOIN in SYN/ACK | `requiredReaction`, `ResponderJoinReply` (an unknown token), `InitiatorJoinAck`, `ResponderJoinFinal` |
| 6824 3.1 | Send B as zero; ignore a SYN with unknown B; specify a crypto algorithm | `decodeCapable`, `capableSenderOk`, `CapableErrorReaction`, `SegmentIgnored` (the whole SYN) |
-/

namespace MptcpSpec

/- RFC 8684 §3.1, verbatim:

   Upon reception of the initial SYN segment, a stateful server
   generates a random key and replies with a SYN/ACK.  The key's method
   of generation is implementation specific.  The key MUST be hard to
   guess, and it MUST be unique for the sending host across all its
   current MPTCP connections.  Recommendations for generating random
   numbers for use in keys are given in [RFC4086].  Connections will be
   indexed at each host by the token (a one-way hash of the key).
   Therefore, an implementation will require a mapping from each token
   to the corresponding connection, and in turn to the keys for the
   connection.
-/
/-- §3.1: a key MUST be unique for the sending host across all its current
MPTCP connections. -/
def keyUniqueAcross (current : List UInt64) (key : UInt64) : Prop := key ∉ current

/- RFC 8684 §3.1, verbatim:

   There is a risk that two different keys will hash to the same token.
   The risk of hash collisions is usually small, unless the host is
   handling many tens of thousands of connections.  Therefore, an
   implementation SHOULD check its list of connection tokens to ensure
   that there is no collision before sending its key, and if there is,
   then it should generate a new key.  This would, however, be costly
   for a server with thousands of connections.  The subflow handshake
   mechanism (Section 3.2) will ensure that new subflows only join the
   correct connection, however, through the cryptographic handshake, as
   well as checking the connection tokens in both directions, and
   ensuring that sequence numbers are in-window.  So, in the worst case,
   if there was a token collision, the new subflow would not succeed,
   but the MPTCP connection would continue to provide a regular TCP
   service.
-/
/-- §3.1: "There is a risk that two different keys will hash to the same
token ... Therefore, an implementation SHOULD check its list of connection
tokens to ensure that there is no collision before sending its key, and if
there is, then it should generate a new key." `current` lists the tokens of
the host's current connections. -/
def tokenUniqueAcross (current : List UInt32) (key : UInt64) : Prop := token key ∉ current

/- RFC 8684 §3.1, verbatim:

   Upon reception of the initial SYN segment, a stateful server
   generates a random key and replies with a SYN/ACK.  The key's method
   of generation is implementation specific.  The key MUST be hard to
   guess, and it MUST be unique for the sending host across all its
   current MPTCP connections.  Recommendations for generating random
   numbers for use in keys are given in [RFC4086].  Connections will be
   indexed at each host by the token (a one-way hash of the key).
   Therefore, an implementation will require a mapping from each token
   to the corresponding connection, and in turn to the keys for the
   connection.
-/
/-- §3.1: "The key MUST be hard to guess." The entropy service is a family of
key streams over a nonempty list of equally likely seeds, of which the first
`draws` keys are used. A guesser sees every key drawn before draw `n` and the
public view (the nonces, which go on the wire). The key is hard to guess when
no guesser does better than a blind guess: it is right on at most one seed in
2^64. A finite seed list can meet this only for finitely many draws, hence
the bound. -/
def keysHardToGuess {Seed Pub : Type} (seeds : List Seed) (draws : Nat)
    (keys : Seed → Nat → UInt64) (view : Seed → Pub) : Prop :=
  seeds ≠ [] ∧
  ∀ n < draws, ∀ (guess : (Nat → Option UInt64) → Pub → UInt64),
    (seeds.filter fun x =>
      guess (fun i => if i < n then some (keys x i) else none) (view x) == keys x n).length
      * 2 ^ 64 ≤ seeds.length

/- RFC 8684 §3.1, verbatim:

   If the server behaves in a stateless manner, it has to generate its
   own key in a verifiable fashion.  This verifiable way of generating
   the key can be done by using a hash of the 4-tuple, sequence number,
   and a local secret (similar to what is done for the TCP sequence
   number [RFC4987]).  It will thus be able to verify whether it is
   indeed the originator of the key echoed back in the subsequent
   MP_CAPABLE option.  As for a stateful server, the tokens SHOULD be
   checked for uniqueness; however, if uniqueness is not met and there
   is no way to generate an alternative verifiable key, then the
   connection MUST fall back to using regular TCP by not sending an
   MP_CAPABLE in the SYN/ACK.
-/
/-- §3.1, stateless server: if its token is not unique and it has no way to
generate another verifiable key, the connection MUST fall back to regular
TCP by not sending MP_CAPABLE in the SYN/ACK. -/
def statelessServerReply (localTokens : List UInt32) (key : UInt64) (canRegenerate : Bool)
    (reply : Option Capable) : Prop :=
  (token key ∈ localTokens ∧ canRegenerate = false) → reply = none

/- RFC 8684 §3.3.1, verbatim:

   The mapping provided by a Data Sequence Mapping MUST apply to some or
   all of the subflow sequence space in the TCP segment that carries the
   option.  It does not need to be included in every MPTCP packet, as
   long as the subflow sequence space in that packet is covered by a
   mapping known at the receiver.  This can be used to reduce overhead
   in cases where the mapping is known in advance.  One such case is
   when there is a single subflow between the hosts, and another is when
   segments of data are scheduled in larger-than-packet-sized chunks.
-/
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

/- RFC 8684 §3.1, verbatim:

   *  SYN/ACK (B->A): B's key for this connection (Length = 12).
-/
/-- Key a SYN/ACK form declares (B's key). -/
def Capable.synAckKey? : Capable → Option UInt64
  | .synAckV1 _ k | .synAckV0 _ k => some k
  | _ => none

/- RFC 8684 §3.1, verbatim:

   *  ACK (no data) (A->B): A's key followed by B's key (Length = 20).

   *  ACK (with first data) (A->B): A's key followed by B's key followed
      by Data-Level Length, and optional Checksum (Length = 22 or 24).
-/
/-- Keys a third-packet form carries: (A's key, echoed B's key). -/
def Capable.ackKeys? : Capable → Option (UInt64 × UInt64)
  | .ackV1 _ a b | .ackDataV1 _ a b _ _ | .ackV0 _ a b => some (a, b)
  | _ => none

def exactlyOneBit (n : Nat) : Bool := n != 0 && n &&& (n - 1) == 0

/- RFC 8684 §3.1, verbatim:

   The MP_CAPABLE exchange in this specification (v1) is different than
   that specified in v0.  If a host supports multiple versions of MPTCP,
   the sender of the MP_CAPABLE option SHOULD signal the highest version
   number it supports.  In return, in its MP_CAPABLE option, the
   receiver will signal the version number it wishes to use, which MUST
   be equal to or lower than the version number indicated in the initial
   MP_CAPABLE.  There is a caveat, though, with respect to this version
   negotiation with old listeners that only support v0.  A listener that
   supports v0 expects that the MP_CAPABLE option in the SYN segment
   will include the initiator's key.  If, however, the initiator already
   upgraded to v1, it won't include the key in the SYN segment.  Thus,
   the listener will ignore the MP_CAPABLE of this SYN segment and reply
   with a SYN/ACK that does not include an MP_CAPABLE.  The initiator
   MAY choose to immediately fall back to TCP or MAY choose to attempt a
   connection using MPTCP v0 (if the initiator supports v0), in order to
   discover whether the listener supports the earlier version of MPTCP.
   In general, an MPTCP v0 connection will likely be preferred over a
   TCP connection; however, in a particular deployment scenario, it may
   be known that the listener is unlikely to support MPTCP v0 and so the
   initiator may prefer not to attempt a v0 connection.  An initiator
   MAY cache information for a peer about what version of MPTCP it
   supports, if any, and use this information for future connection
   attempts.

   For crypto negotiation, the responder has the choice.  The initiator
   creates a proposal setting a bit for each algorithm it supports to 1
   (in this version of the specification, there is only one proposal, so
   bit "H" will always be set to 1).  The responder responds with only
   1 bit set -- this is the chosen algorithm.  The rationale for this
   behavior is that the responder will typically be a server with
   potentially many thousands of connections, so it may wish to choose
   an algorithm with minimal computational complexity, depending on the
   load.  If a responder does not support (or does not want to support)
   any of the initiator's proposals, it MUST respond without an
   MP_CAPABLE option, thus forcing a fallback to regular TCP.
-/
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

/- RFC 8684 §3.1, verbatim:

   For crypto negotiation, the responder has the choice.  The initiator
   creates a proposal setting a bit for each algorithm it supports to 1
   (in this version of the specification, there is only one proposal, so
   bit "H" will always be set to 1).  The responder responds with only
   1 bit set -- this is the chosen algorithm.  The rationale for this
   behavior is that the responder will typically be a server with
   potentially many thousands of connections, so it may wish to choose
   an algorithm with minimal computational complexity, depending on the
   load.  If a responder does not support (or does not want to support)
   any of the initiator's proposals, it MUST respond without an
   MP_CAPABLE option, thus forcing a fallback to regular TCP.
-/
/-- A host's MPTCP policy, the inputs the RFC leaves to the host. -/
structure HostPolicy where
  /-- Versions it supports. -/
  versions : List Nat
  /-- Crypto bits it supports, per version, as a bit mask in that version's
  layout. -/
  crypto : Nat → Nat
  /-- §3.1, flag A: "the system administrator has decided that checksums are
  not required (for example, if the environment is controlled and no
  middleboxes exist that might adjust the payload)". -/
  administratorNoChecksum : Bool
  /-- Whether it will use checksums when the peer requires them. If not, a
  received A = 1 makes it fall back (§3.1). -/
  acceptsChecksum : Bool

/- RFC 8684 §3.1, verbatim:

   A:            The leftmost bit, labeled "A", SHOULD be set to 1 to
                 indicate "Checksum required", unless the system
                 administrator has decided that checksums are not
                 required (for example, if the environment is controlled
                 and no middleboxes exist that might adjust the
                 payload).
-/
/-- §3.1, flag A: "The leftmost bit, labeled 'A', SHOULD be set to 1 to
indicate 'Checksum required', unless the system administrator has decided that checksums are not
required". The A bit a host sets in its own SYN or SYN/ACK. -/
def HostPolicy.wantsChecksum (p : HostPolicy) : Bool := !p.administratorNoChecksum

/- RFC 8684 §3.1, verbatim:

   The MP_CAPABLE exchange in this specification (v1) is different than
   that specified in v0.  If a host supports multiple versions of MPTCP,
   the sender of the MP_CAPABLE option SHOULD signal the highest version
   number it supports.  In return, in its MP_CAPABLE option, the
   receiver will signal the version number it wishes to use, which MUST
   be equal to or lower than the version number indicated in the initial
   MP_CAPABLE.  There is a caveat, though, with respect to this version
   negotiation with old listeners that only support v0.  A listener that
   supports v0 expects that the MP_CAPABLE option in the SYN segment
   will include the initiator's key.  If, however, the initiator already
   upgraded to v1, it won't include the key in the SYN segment.  Thus,
   the listener will ignore the MP_CAPABLE of this SYN segment and reply
   with a SYN/ACK that does not include an MP_CAPABLE.  The initiator
   MAY choose to immediately fall back to TCP or MAY choose to attempt a
   connection using MPTCP v0 (if the initiator supports v0), in order to
   discover whether the listener supports the earlier version of MPTCP.
   In general, an MPTCP v0 connection will likely be preferred over a
   TCP connection; however, in a particular deployment scenario, it may
   be known that the listener is unlikely to support MPTCP v0 and so the
   initiator may prefer not to attempt a v0 connection.  An initiator
   MAY cache information for a peer about what version of MPTCP it
   supports, if any, and use this information for future connection
   attempts.

   For crypto negotiation, the responder has the choice.  The initiator
   creates a proposal setting a bit for each algorithm it supports to 1
   (in this version of the specification, there is only one proposal, so
   bit "H" will always be set to 1).  The responder responds with only
   1 bit set -- this is the chosen algorithm.  The rationale for this
   behavior is that the responder will typically be a server with
   potentially many thousands of connections, so it may wish to choose
   an algorithm with minimal computational complexity, depending on the
   load.  If a responder does not support (or does not want to support)
   any of the initiator's proposals, it MUST respond without an
   MP_CAPABLE option, thus forcing a fallback to regular TCP.
-/
/-- §3.1: the MP_CAPABLE an initiator puts on its SYN. "If a host supports
multiple versions of MPTCP, the sender of the MP_CAPABLE option SHOULD signal
the highest version number it supports"; its A bit is its own requirement
(`HostPolicy.wantsChecksum`); its crypto bits are a proposal of algorithms it
supports ("setting a bit for each algorithm it supports to 1"). -/
def InitiatorSyn (p : HostPolicy) (syn : Capable) : Prop :=
  (match syn with | .synV1 .. | .synV0 .. => True | _ => False) ∧
  syn.version ∈ p.versions ∧ (∀ v ∈ p.versions, v ≤ syn.version) ∧
  syn.crypto ≠ 0 ∧ syn.crypto &&& p.crypto syn.version = syn.crypto ∧
  syn.checksumRequired = p.wantsChecksum

/- RFC 8684 §3.1, verbatim:

   Both the crypto and checksum bits negotiate capabilities in similar
   ways.  For the "Checksum required" bit (labeled "A"), if either host
   requires the use of checksums, checksums MUST be used.  In other
   words, the only way for checksums not to be used is if both hosts in
   their SYNs set A=0.  This decision is confirmed by the setting of the
   "A" bit in the third packet (the ACK) of the handshake.  For example,
   if the initiator sets A=0 in the SYN but the responder sets A=1 in
   the SYN/ACK, checksums MUST be used in both directions, and the
   initiator will set A=1 in the ACK.  The decision regarding whether to
   use checksums will be stored by an implementation in a per-connection
   binary state variable.  If A=1 is received by a host that does not
   want to use checksums, it MUST fall back to regular TCP by ignoring
   the MP_CAPABLE option as if it was invalid.

   If a SYN contains an MP_CAPABLE option but the SYN/ACK does not, it
   is assumed that the sender of the SYN/ACK is not multipath capable;
   thus, the MPTCP session MUST operate as a regular, single-path TCP
   session.  If a SYN does not contain an MP_CAPABLE option, the SYN/ACK
   MUST NOT contain one in response.  If the third packet (the ACK) does
   not contain the MP_CAPABLE option, then the session MUST fall back to
   operating as a regular, single-path TCP session.  This is done to
   maintain compatibility with middleboxes on the path that drop some or
   all TCP options.  Note that an implementation MAY choose to attempt
   sending MPTCP options more than one time before making this decision
   to operate as regular TCP (see Section 3.9).
-/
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

/- RFC 8684 §3.1, verbatim:

   Both the crypto and checksum bits negotiate capabilities in similar
   ways.  For the "Checksum required" bit (labeled "A"), if either host
   requires the use of checksums, checksums MUST be used.  In other
   words, the only way for checksums not to be used is if both hosts in
   their SYNs set A=0.  This decision is confirmed by the setting of the
   "A" bit in the third packet (the ACK) of the handshake.  For example,
   if the initiator sets A=0 in the SYN but the responder sets A=1 in
   the SYN/ACK, checksums MUST be used in both directions, and the
   initiator will set A=1 in the ACK.  The decision regarding whether to
   use checksums will be stored by an implementation in a per-connection
   binary state variable.  If A=1 is received by a host that does not
   want to use checksums, it MUST fall back to regular TCP by ignoring
   the MP_CAPABLE option as if it was invalid.
-/
/-- §3.1: checksums are used iff either host set A in its SYN or SYN/ACK. -/
def checksumsUsed (syn synAck : Capable) : Bool := syn.checksumRequired || synAck.checksumRequired

/- RFC 8684 §3.1, verbatim:

   If B has data to send first, then the reliable delivery of the
   ACK + MP_CAPABLE is ensured by the receipt of this data with an MPTCP
   Data Sequence Signal (DSS) option (Section 3.3) containing a DATA_ACK
   for the MP_CAPABLE (which is the first octet of the data sequence
   space).  If, however, A wishes to send data first, it has two options
   to ensure the reliable delivery of the ACK + MP_CAPABLE.  If it
   immediately has data to send, then the first ACK (with data) would
   also contain an MP_CAPABLE option with additional data parameters
   (the Data-Level Length and optional Checksum as shown in Figure 4).
   If A does not immediately have data to send, it MUST include the
   MP_CAPABLE on the first ACK, but without the additional data
   parameters.  When A does have data to send, it must repeat the
   sending of the MP_CAPABLE option from the first ACK, with additional
   data parameters.  This MP_CAPABLE option is used in place of the DSS
   and simply specifies (1) the Data-Level Length of the payload and
   (2) the checksum (if the use of checksums is negotiated).  This is
   the minimal data required to establish an MPTCP connection -- it
   allows validation of the payload, and given that it is the first
   data, the Initial Data Sequence Number (IDSN) is also known (as it is
   generated from the key, as described below).  Conveying the keys on
   the first data packet allows the TCP reliability mechanisms to ensure
   that the packet is successfully delivered.  The receiver will
   acknowledge this data at the connection level with a Data ACK, as if
   a DSS option has been received.

   Additionally, the MP_CAPABLE exchange allows the safe passage of
   MPTCP options on SYN packets to be determined.  If any of these
   options are dropped, MPTCP will gracefully fall back to regular
   single-path TCP, as documented in Section 3.7.  If at any point in
   the handshake either party thinks the MPTCP negotiation is
   compromised -- for example, by a middlebox corrupting the TCP options
   or by unexpected ACK numbers being present -- the host MUST stop
   using MPTCP and no longer include MPTCP options in future TCP
   packets.  The other host will then also fall back to regular TCP
   using the fallback mechanism.  Note that new subflows MUST NOT be
   established (using the process documented in Section 3.2) until a DSS
   option has been successfully received across the path (as documented
   in Section 3.3).

   Both the crypto and checksum bits negotiate capabilities in similar
   ways.  For the "Checksum required" bit (labeled "A"), if either host
   requires the use of checksums, checksums MUST be used.  In other
   words, the only way for checksums not to be used is if both hosts in
   their SYNs set A=0.  This decision is confirmed by the setting of the
   "A" bit in the third packet (the ACK) of the handshake.  For example,
   if the initiator sets A=0 in the SYN but the responder sets A=1 in
   the SYN/ACK, checksums MUST be used in both directions, and the
   initiator will set A=1 in the ACK.  The decision regarding whether to
   use checksums will be stored by an implementation in a per-connection
   binary state variable.  If A=1 is received by a host that does not
   want to use checksums, it MUST fall back to regular TCP by ignoring
   the MP_CAPABLE option as if it was invalid.

   For crypto negotiation, the responder has the choice.  The initiator
   creates a proposal setting a bit for each algorithm it supports to 1
   (in this version of the specification, there is only one proposal, so
   bit "H" will always be set to 1).  The responder responds with only
   1 bit set -- this is the chosen algorithm.  The rationale for this
   behavior is that the responder will typically be a server with
   potentially many thousands of connections, so it may wish to choose
   an algorithm with minimal computational complexity, depending on the
   load.  If a responder does not support (or does not want to support)
   any of the initiator's proposals, it MUST respond without an
   MP_CAPABLE option, thus forcing a fallback to regular TCP.
-/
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

/- RFC 8684 §3.1, verbatim:

   If B has data to send first, then the reliable delivery of the
   ACK + MP_CAPABLE is ensured by the receipt of this data with an MPTCP
   Data Sequence Signal (DSS) option (Section 3.3) containing a DATA_ACK
   for the MP_CAPABLE (which is the first octet of the data sequence
   space).  If, however, A wishes to send data first, it has two options
   to ensure the reliable delivery of the ACK + MP_CAPABLE.  If it
   immediately has data to send, then the first ACK (with data) would
   also contain an MP_CAPABLE option with additional data parameters
   (the Data-Level Length and optional Checksum as shown in Figure 4).
   If A does not immediately have data to send, it MUST include the
   MP_CAPABLE on the first ACK, but without the additional data
   parameters.  When A does have data to send, it must repeat the
   sending of the MP_CAPABLE option from the first ACK, with additional
   data parameters.  This MP_CAPABLE option is used in place of the DSS
   and simply specifies (1) the Data-Level Length of the payload and
   (2) the checksum (if the use of checksums is negotiated).  This is
   the minimal data required to establish an MPTCP connection -- it
   allows validation of the payload, and given that it is the first
   data, the Initial Data Sequence Number (IDSN) is also known (as it is
   generated from the key, as described below).  Conveying the keys on
   the first data packet allows the TCP reliability mechanisms to ensure
   that the packet is successfully delivered.  The receiver will
   acknowledge this data at the connection level with a Data ACK, as if
   a DSS option has been received.

   There could be situations where both A and B attempt to transmit
   initial data at the same time.  For example, if A did not initially
   have data to send but then needed to transmit data before it had
   received anything from B, it would use an MP_CAPABLE option with data
   parameters (since it would not know if the MP_CAPABLE on the ACK was
   received).  In such a situation, B may also have transmitted data
   with a DSS option, but it had not yet been received at A.  Therefore,
   B has received data with an MP_CAPABLE mapping after it has sent data
   with a DSS option.  To ensure that these situations can be handled,
   it follows that the data parameters in an MP_CAPABLE are semantically
   equivalent to those in a DSS option and can be used interchangeably.
   Similar situations could occur when the MP_CAPABLE with data is lost
   and retransmitted.  Furthermore, in the case of TCP segmentation
   offloading, the MP_CAPABLE with data parameters may be duplicated
   across multiple packets, and implementations must also be able to
   cope with duplicate MP_CAPABLE mappings as well as duplicate DSS
   mappings.
-/
/- RFC 8684 Appendix E, verbatim:

   *  This also ensures reliable delivery of the key on the MP_CAPABLE
      option by allowing its transmission to be combined with data and
      thus using TCP's built-in reliability mechanism.  If the initiator
      does not immediately have data to send, the MP_CAPABLE option with
      the keys will be repeated on the first data packet.  If the other
      end is the first to send, then the presence of the DSS option
      implicitly confirms the receipt of the MP_CAPABLE.
-/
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

/- RFC 8684 §3.1, verbatim:

   If a SYN contains an MP_CAPABLE option but the SYN/ACK does not, it
   is assumed that the sender of the SYN/ACK is not multipath capable;
   thus, the MPTCP session MUST operate as a regular, single-path TCP
   session.  If a SYN does not contain an MP_CAPABLE option, the SYN/ACK
   MUST NOT contain one in response.  If the third packet (the ACK) does
   not contain the MP_CAPABLE option, then the session MUST fall back to
   operating as a regular, single-path TCP session.  This is done to
   maintain compatibility with middleboxes on the path that drop some or
   all TCP options.  Note that an implementation MAY choose to attempt
   sending MPTCP options more than one time before making this decision
   to operate as regular TCP (see Section 3.9).
-/
/-- The outcome of the first-subflow handshake. -/
inductive HandshakeOutcome where
  | regularTcp
  | mptcp (version : Nat) (checksums : Bool) (keyA keyB : UInt64)
  deriving DecidableEq, Repr

/- RFC 8684 §3.1, verbatim:

   Additionally, the MP_CAPABLE exchange allows the safe passage of
   MPTCP options on SYN packets to be determined.  If any of these
   options are dropped, MPTCP will gracefully fall back to regular
   single-path TCP, as documented in Section 3.7.  If at any point in
   the handshake either party thinks the MPTCP negotiation is
   compromised -- for example, by a middlebox corrupting the TCP options
   or by unexpected ACK numbers being present -- the host MUST stop
   using MPTCP and no longer include MPTCP options in future TCP
   packets.  The other host will then also fall back to regular TCP
   using the fallback mechanism.  Note that new subflows MUST NOT be
   established (using the process documented in Section 3.2) until a DSS
   option has been successfully received across the path (as documented
   in Section 3.3).

   Both the crypto and checksum bits negotiate capabilities in similar
   ways.  For the "Checksum required" bit (labeled "A"), if either host
   requires the use of checksums, checksums MUST be used.  In other
   words, the only way for checksums not to be used is if both hosts in
   their SYNs set A=0.  This decision is confirmed by the setting of the
   "A" bit in the third packet (the ACK) of the handshake.  For example,
   if the initiator sets A=0 in the SYN but the responder sets A=1 in
   the SYN/ACK, checksums MUST be used in both directions, and the
   initiator will set A=1 in the ACK.  The decision regarding whether to
   use checksums will be stored by an implementation in a per-connection
   binary state variable.  If A=1 is received by a host that does not
   want to use checksums, it MUST fall back to regular TCP by ignoring
   the MP_CAPABLE option as if it was invalid.
-/
/-- §3.1, §3.7: MPTCP is in use only if all three packets carry MP_CAPABLE;
if the SYN/ACK lacks it the session MUST be regular TCP; if the third packet
lacks it the session MUST fall back. The keys come from the SYN/ACK and the
ACK.

The handshake also has to be consistent, or the negotiation is compromised and
"the host MUST stop using MPTCP" (§3.1):

* the SYN/ACK is a valid answer to the SYN (`synAckAnswers`: v1, one crypto
  bit, chosen from the proposal);
* the ACK echoes B's key and has B's version.

The A bits: "if either host requires the use of checksums, checksums MUST be
used. In other words, the only way for checksums not to be used is if both
hosts in their SYNs set A=0. This decision is confirmed by the setting of the
'A' bit in the third packet (the ACK) of the handshake." The RFC gives the
initiator's A bit in the ACK as the decision ("the initiator will set A=1 in
the ACK", `InitiatorAck`) and states no outcome for an ACK whose A bit differs,
so a differing A bit does not by itself end MPTCP. Checksums are used when
either SYN set A, and when the ACK sets A ("if either host requires the use of
checksums"). A host that receives A = 1 and does not want checksums falls back
(`ReceivedChecksumRequirementOk`). What a host sends once the outcome is regular
TCP is `NoMptcpAfterRegularHandshake`. -/
def handshakeOutcome (syn synAck ack : Option Capable) : HandshakeOutcome :=
  match syn, synAck, ack with
  | some s, some sa, some a =>
    match a.ackKeys?, sa.synAckKey? with
    | some (ka, kb), some kb' =>
      if synAckAnswers s sa = true ∧ kb = kb' ∧ a.version = sa.version ∧
          a.crypto = sa.crypto then
        .mptcp a.version (checksumsUsed s sa || a.checksumRequired) ka kb
      else .regularTcp
    | _, _ => .regularTcp
  | _, _, _ => .regularTcp

/-- §3.1: "If A=1 is received by a host that does not want to use checksums,
it MUST fall back to regular TCP by ignoring the MP_CAPABLE option as if it was
invalid." This holds for every MP_CAPABLE the host receives, the third packet
included: `received` is the MP_CAPABLE, `p` the receiving host's policy and
`fallsBack` whether the host treats the connection as regular TCP. -/
def ReceivedChecksumRequirementOk (p : HostPolicy) (received : Capable) (fallsBack : Bool) :
    Prop :=
  received.checksumRequired = true → p.acceptsChecksum = false → fallsBack = true

/- RFC 8684 §3.1, verbatim:

   The MP_CAPABLE option is carried on the SYN, SYN/ACK, and ACK packets
   that start the first subflow of an MPTCP connection, as well as the
   first packet that carries data, if the initiator wishes to send
   first.  The data carried by each option is as follows, where
   A = initiator and B = listener.
-/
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

/- RFC 8684 §3.1, verbatim:

   The MP_CAPABLE option is carried on the SYN, SYN/ACK, and ACK packets
   that start the first subflow of an MPTCP connection, as well as the
   first packet that carries data, if the initiator wishes to send
   first.  The data carried by each option is as follows, where
   A = initiator and B = listener.

   The MP_CAPABLE option is only used in the first subflow of a
   connection, in order to identify the connection; all subsequent
   subflows will use the MP_JOIN option (see Section 3.2) to join the
   existing connection.
-/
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

/- RFC 8684 §3.1, verbatim:

   The MP_CAPABLE option is carried on the SYN, SYN/ACK, and ACK packets
   that start the first subflow of an MPTCP connection, as well as the
   first packet that carries data, if the initiator wishes to send
   first.  The data carried by each option is as follows, where
   A = initiator and B = listener.

   The MP_CAPABLE option is only used in the first subflow of a
   connection, in order to identify the connection; all subsequent
   subflows will use the MP_JOIN option (see Section 3.2) to join the
   existing connection.
-/
/-- §3.1: a host sends MP_CAPABLE only in the places above, in the form for
the place, and never beside an MP_JOIN (a segment is on the first subflow or on
a joined one, not both). -/
def CapableSendOk (place : CapablePlace) (opts : List MptcpOption) : Prop :=
  ∀ c, MptcpOption.capable c ∈ opts →
    capableFits place c = true ∧ ∀ o ∈ opts, o.isJoin = false

/- RFC 8684 §3.1, verbatim:

   The MP_CAPABLE option is only used in the first subflow of a
   connection, in order to identify the connection; all subsequent
   subflows will use the MP_JOIN option (see Section 3.2) to join the
   existing connection.
-/
/-- §3.1: an MP_CAPABLE has a use only in the places above; anywhere else
(on an MP_JOIN subflow, beside an MP_JOIN, or on a later segment of the first
subflow) the RFC gives it none, so the receiver does not act on it: it changes
no key, version, flag, mapping or negotiation state. -/
def CapableReceiveOk (place : CapablePlace) (opts : List MptcpOption) (c : Capable)
    (actedOn : Bool) : Prop :=
  actedOn = true → MptcpOption.capable c ∈ opts ∧
    capableFits place c = true ∧ ∀ o ∈ opts, o.isJoin = false

/- RFC 8684 §3.1, verbatim:

   C:            The third bit, labeled "C", is set to 1 to indicate
                 that the sender of this option will not accept
                 additional MPTCP subflows to the source address and
                 port, and therefore the receiver MUST NOT try to open
                 any additional subflows toward this address and port.
                 This improves efficiency in situations where the sender
                 knows a restriction is in place -- for example, if the
                 sender is behind a strict NAT or operating behind a
                 legacy Layer 4 load balancer.
-/
/-- §3.1 flag "C": if the peer set C in its MP_CAPABLE, this host MUST NOT try
to open additional subflows toward the peer's source address and port of the
first subflow. -/
def mayOpenSubflowTo (peerSetC : Bool) (towardFirstSubflowSource : Bool) : Prop :=
  peerSetC = true → towardFirstSubflowSource = false

/- RFC 8684 §3.1, verbatim:

   The ACK carries both A's key and B's key.  This is the first time
   that A's key is seen on the wire, although it is expected that A will
   have generated a key locally before the initial SYN.  The echoing of
   B's key allows B to operate statelessly, as described above.
   Therefore, A's key must be delivered reliably to B, and in order to
   do this, the transmission of this packet must be made reliable.
-/
/-- §3.1: the responder (B) checks that the echoed key is its own. What a host
must do when it is not, or the negotiation is otherwise compromised, is
`StopMptcpWhenCompromised`. -/
def responderAcceptsAck (keyB : UInt64) (ack : Capable) : Prop :=
  ∃ ka, ack.ackKeys? = some (ka, keyB)

end MptcpSpec

end
