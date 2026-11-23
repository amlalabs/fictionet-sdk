import MptcpProtoSpec
import TcpProtoSpec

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
-/
/-- An echoed key that is not B's own: the options were corrupted on the path. -/
def echoMismatch (keyB : UInt64) (ack : Capable) : Bool :=
  match ack.ackKeys? with
  | some (_, kb) => kb != keyB
  | none => false

/- RFC 8684 §3.1, verbatim:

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
-/
/-- §3.1: new subflows MUST NOT be established until a DSS option has been
received across the path. -/
def mayStartSubflows (dssReceivedOnPath : Bool) : Prop := dssReceivedOnPath = true

/-! ## MP_JOIN (§3.2) -/

/- RFC 8684 §3.2, verbatim:

   The key for the HMAC algorithm, in the case of the message
   transmitted by Host A, will be Key-A followed by Key-B; and in the
   case of Host B, Key-B followed by Key-A.  These are the keys that
   were exchanged in the original MP_CAPABLE handshake.  The "message"
   for the HMAC algorithm in each case is the concatenations of random
   numbers for each host (denoted by R): for Host A, R-A followed by
   R-B; and for Host B, R-B followed by R-A.
-/
/-- Connection state an MP_JOIN exchange is checked against. -/
structure JoinKeys where
  /-- The initiator of the new subflow (A). -/
  keyA : UInt64
  /-- The responder (B). -/
  keyB : UInt64

/- RFC 8684 §3.2, verbatim:

   Demultiplexing subflow SYNs MUST be done using the token; this is
   unlike traditional TCP, where the destination port is used for
   demultiplexing SYN packets.  Once a subflow is set up, demultiplexing
   packets is done using the 5-tuple, as in traditional TCP.  The
   5-tuples will be mapped to the local connection identifier (token).
   Note that Host A will know its local token for the subflow even
   though it is not sent on the wire -- only the responder's token is
   sent.
-/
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

/- RFC 8684 §3.2, verbatim:

   Demultiplexing subflow SYNs MUST be done using the token; this is
   unlike traditional TCP, where the destination port is used for
   demultiplexing SYN packets.  Once a subflow is set up, demultiplexing
   packets is done using the 5-tuple, as in traditional TCP.  The
   5-tuples will be mapped to the local connection identifier (token).
   Note that Host A will know its local token for the subflow even
   though it is not sent on the wire -- only the responder's token is
   sent.
-/
/-- RFC 8684 §3.2: after authentication, the subflow tuple is bound to the
connection's local token. Established packets use that binding, not a new
lookup by destination port or a new token taken from the packet. `bindings`
contains the authenticated, live subflows and their local tokens. -/
def EstablishedDemultiplexed (bindings : List (SubflowTuple × UInt32))
    (flow : SubflowTuple) (selected : Option UInt32) : Prop :=
  match selected with
  | none => ¬ ∃ t, (flow, t) ∈ bindings
  | some t => (flow, t) ∈ bindings ∧ ∀ u, (flow, u) ∈ bindings → u = t

/- RFC 8684 §3.2, verbatim:

   The token is used to identify the MPTCP connection and is a
   cryptographic hash of the receiver's key, as exchanged in the initial
   MP_CAPABLE handshake (Section 3.1).  In this specification, the
   tokens presented in this option are generated by the SHA-256
   algorithm [RFC6234], truncated to the most significant 32 bits.  The
   token included in the MP_JOIN option is the token that the receiver
   of the packet uses to identify this connection; i.e., Host A will
   send Token-B (which is generated from Key-B).  Note that the hash
   generation algorithm can be overridden by the choice of cryptographic
   handshake algorithm, as defined in Section 3.1.
-/
/-- §3.2: the MP_JOIN SYN that A sends carries Token-B (the token the receiver
uses for the connection). -/
def joinSynOk (k : JoinKeys) : MptcpOption → Prop
  | .joinSyn _ _ tok _ => tok = token k.keyB
  | _ => False

/- RFC 8684 §3.2, verbatim:

                          1                   2                   3
      0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1
     +---------------+---------------+-------+-----+-+---------------+
     |     Kind      |  Length = 16  |Subtype|(rsv)|B|   Address ID  |
     +---------------+---------------+-------+-----+-+---------------+
     |                                                               |
     |                Sender's Truncated HMAC (64 bits)              |
     |                                                               |
     +---------------------------------------------------------------+
     |                Sender's Random Number (32 bits)               |
     +---------------------------------------------------------------+

   An HMAC is sent by both hosts -- by the initiator (Host A) in the
   third packet (the ACK) and by the responder (Host B) in the second
   packet (the SYN/ACK).  Doing the HMAC exchange at this stage allows
   both hosts to have first exchanged random data (in the first two SYN
   packets) that is used as the "message".  This specification defines
   that HMAC as defined in [RFC2104] is used, along with the SHA-256
   hash algorithm [RFC6234], and that the output is truncated to the
   leftmost 160 bits (20 octets).  Due to option space limitations, the
   HMAC included in the SYN/ACK is truncated to the leftmost 64 bits,
   but this is acceptable, since random numbers are used; thus, an
   attacker only has one chance to correctly guess the HMAC that matches
   the random number previously sent by the peer (if the HMAC is
   incorrect, the TCP connection is closed, so a new MP_JOIN negotiation
   with a new random number is required).
-/
/-- §3.2: B's SYN/ACK carries the truncated HMAC-B over R-B, R-A. -/
def joinSynAckOk (k : JoinKeys) (nonceA : UInt32) : MptcpOption → Prop
  | .joinSynAck _ _ h nB => h = joinSynAckHmac k.keyB k.keyA nB nonceA
  | _ => False

/- RFC 8684 §3.2, verbatim:

   The initiator's authentication information is sent in its first ACK
   (the third packet of the handshake), as shown in Figure 7.  This data
   needs to be sent reliably, since it is the only time this HMAC is
   sent; therefore, receipt of this packet MUST trigger a regular TCP
   ACK in response, and the packet MUST be retransmitted if this ACK is
   not received.  In other words, sending the ACK/MP_JOIN packet places
   the subflow in the PRE_ESTABLISHED state, and it moves to the
   ESTABLISHED state only on receipt of an ACK from the receiver.  It is
   not permissible to send data while in the PRE_ESTABLISHED state.  The
   reserved bits in this option MUST be set to 0 by the sender.

                          1                   2                   3
      0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1
     +---------------+---------------+-------+-----------------------+
     |     Kind      |  Length = 24  |Subtype|      (reserved)       |
     +---------------+---------------+-------+-----------------------+
     |                                                               |
     |                                                               |
     |              Sender's Truncated HMAC (160 bits)               |
     |                                                               |
     |                                                               |
     +---------------------------------------------------------------+
-/
/-- §3.2: A's ACK carries the truncated HMAC-A over R-A, R-B. -/
def joinAckOk (k : JoinKeys) (nonceA nonceB : UInt32) : MptcpOption → Prop
  | .joinAck h => h = joinAckHmac k.keyA k.keyB nonceA nonceB
  | _ => False

/- RFC 8684 §3.2, verbatim:

   If the token received at Host B is unknown or local policy prohibits
   the acceptance of the new subflow, the recipient MUST respond with a
   TCP RST for the subflow.  If appropriate, an MP_TCPRST option with an
   "Administratively prohibited" reason code (Section 3.6) should be
   included.

   If the token is accepted at Host B but the HMAC returned to Host A
   does not match the one expected, Host A MUST close the subflow with a
   TCP RST.  In this and all subsequent cases of sending a RST as
   described in this section, the sender SHOULD send an MP_TCPRST option
   (Section 3.6) on this RST packet with the reason code for an "MPTCP-
   specific error".
-/
/- RFC 8684 §3.3, verbatim:

   Note that the checksum is only present in this option if the use of
   MPTCP checksumming has been negotiated at the MP_CAPABLE handshake
   (see Section 3.1).  The presence of the checksum can be inferred from
   the length of the option.  If a checksum is present but its use had
   not been negotiated in the MP_CAPABLE handshake, the receiver MUST
   close the subflow with a RST, as it is not behaving as negotiated.
   If a checksum is not present when its use has been negotiated, the
   receiver MUST close the subflow with a RST, as it is considered
   broken.  In both cases, this RST SHOULD be accompanied by an
   MP_TCPRST option (Section 3.6) with the reason code for an "MPTCP-
   specific error".
-/
/- RFC 8684 §3.3.6, verbatim:

   If multiple retransmissions that indicate that a subflow is
   performing badly are triggered, this MAY lead to a host resetting the
   subflow with a RST.  However, additional research is required to
   understand the heuristics of how and when to reset underperforming
   subflows.  For example, a highly asymmetric path may be misdiagnosed
   as underperforming.  A RST for this purpose SHOULD be accompanied by
   an "Unacceptable performance" MP_TCPRST option (Section 3.6).
-/
/- RFC 8684 §3.6, verbatim:

   An implementation of MPTCP may also need to send a regular TCP RST to
   force the closure of a subflow.  A host sends a TCP RST in order to
   close a subflow or reject an attempt to open a subflow (MP_JOIN).  In
   order to let the receiving host know why a subflow is being closed or
   rejected, the TCP RST packet MAY include the MP_TCPRST option
   (Figure 15).  The host MAY use this information to decide, for
   example, whether it tries to re-establish the subflow immediately,
   later, or never.
-/
/- RFC 8684 §3.7, verbatim:

   *  If, however, an ACK is received for data (not just for the SYN)
      without a DSS option containing a Data ACK, the sender determines
      that the path is not MPTCP capable.  In the case of this occurring
      on an additional subflow (i.e., one started with MP_JOIN), the
      host MUST close the subflow with a RST, which SHOULD contain an
      MP_TCPRST option (Section 3.6) with a "Middlebox interference"
      reason code.
-/
/-- The reason code on a RST. §3.6 lets any RST carry MP_TCPRST ("the TCP RST
packet MAY include the MP_TCPRST option"), and each section that names a code
for a case says the RST should carry it: §3.2 "an MP_TCPRST option with an
'Administratively prohibited' reason code (Section 3.6) should be included"
and "the sender SHOULD send an MP_TCPRST option (Section 3.6) on this RST
packet with the reason code for an 'MPTCP-specific error'"; §3.3 "this RST
SHOULD be accompanied by an MP_TCPRST option (Section 3.6) with the reason
code for an 'MPTCP-specific error'"; §3.3.6 "SHOULD be accompanied by an
'Unacceptable performance' MP_TCPRST option"; §3.7 "SHOULD contain an
MP_TCPRST option (Section 3.6) with a 'Middlebox interference' reason code".
The RFC names no case in which the code is left out, so every RST rule in
this file requires the code its section names.

The one exception is the RFC's own. A connection that has fallen back to
regular TCP sends no MPTCP option at all (§3.7, `NoOptionsAfterFallback`), so
its RSTs carry none. `fallenBack` says whether the connection has. -/
def RstReasonOk (fallenBack : Bool) (reason : TcpRstReason) (opts : List MptcpOption) : Prop :=
  if fallenBack = true then opts = [] else ∃ t, MptcpOption.tcpRst t reason ∈ opts

/-- A reply segment: a RST with options, or a non-RST segment with options. -/
inductive Reply where
  | rst (opts : List MptcpOption)
  | segment (flags : SegFlags) (opts : List MptcpOption)
  deriving Repr

/- RFC 8684 §3.2, verbatim:

   If the token received at Host B is unknown or local policy prohibits
   the acceptance of the new subflow, the recipient MUST respond with a
   TCP RST for the subflow.  If appropriate, an MP_TCPRST option with an
   "Administratively prohibited" reason code (Section 3.6) should be
   included.

   If the token is accepted at Host B but the HMAC returned to Host A
   does not match the one expected, Host A MUST close the subflow with a
   TCP RST.  In this and all subsequent cases of sending a RST as
   described in this section, the sender SHOULD send an MP_TCPRST option
   (Section 3.6) on this RST packet with the reason code for an "MPTCP-
   specific error".
-/
/- RFC 8684 §3.6, verbatim:

   *  Lack of resources (code 0x02).  This code indicates that the
      sending host does not have enough resources to support the
      terminated subflow.
-/
/-- §3.2, §3.8: B's reply to a SYN carrying MP_JOIN.

* Unknown token, or local policy refuses: B MUST reply with a RST. "If
  appropriate, an MP_TCPRST option with an 'Administratively prohibited'
  reason code (Section 3.6) should be included": where local policy
  prohibits the subflow the RST carries that code; for an unknown token it
  carries an MP_TCPRST with the code that fits (`RstReasonOk`).
* Known token and policy accepts: B SHOULD reply with a SYN/ACK carrying
  MP_JOIN with its nonce and the truncated HMAC-B. The other reply is a RST
  for a reason §3.6 gives ("Lack of resources", or an "MPTCP-specific error"
  for a subflow limit); it carries that MP_TCPRST reason.

`fallenBack` is whether the connection the token names has fallen back to
regular TCP (false for an unknown token: there is no connection). -/
def ResponderJoinReply (knownTokens : List UInt32) (keysFor : UInt32 → Option JoinKeys)
    (syn : MptcpOption) (reply : Reply) (acceptByPolicy fallenBack : Bool) : Prop :=
  (∀ tok, tok ∈ knownTokens ↔ ∃ k, keysFor tok = some k ∧ token k.keyB = tok) ∧
  match syn with
  | .joinSyn _ _ tok nA =>
    if tok ∈ knownTokens ∧ acceptByPolicy = true then
      (match reply with
       | .rst opts => ∃ reason, RstReasonOk fallenBack reason opts
       | .segment .. => False) ∨
      (match reply, keysFor tok with
       | .segment f opts, some k =>
         token k.keyB = tok ∧ f.syn = true ∧ f.ack = true ∧ f.rst = false ∧
           ∃ o ∈ opts, joinSynAckOk k nA o
       | _, _ => False)
    else
      match reply with
      | .rst opts =>
        if tok ∈ knownTokens then RstReasonOk fallenBack .adminProhibited opts
        else ∃ reason, RstReasonOk fallenBack reason opts
      | .segment .. => False
  | _ => True

/- RFC 8684 §3.2, verbatim:

   If the token is accepted at Host B but the HMAC returned to Host A
   does not match the one expected, Host A MUST close the subflow with a
   TCP RST.  In this and all subsequent cases of sending a RST as
   described in this section, the sender SHOULD send an MP_TCPRST option
   (Section 3.6) on this RST packet with the reason code for an "MPTCP-
   specific error".
-/
/-- §3.2, §3.8: A's reaction to the SYN/ACK of its MP_JOIN SYN. If the SYN/ACK
has no MP_JOIN, or its HMAC is not the expected one, A MUST close the subflow
with a RST, which carries an MP_TCPRST "MPTCP-specific error" ("In this and
all subsequent cases of sending a RST as described in this section, the
sender SHOULD send an MP_TCPRST option", `RstReasonOk`). Otherwise A
sends the ACK with the 160-bit HMAC-A and no data. Sending it places the
subflow in PRE_ESTABLISHED; the rules for A's later segments until B's ACK
arrives are `joinInitiatorStep`, `PreEstablishedSendOk` and
`PreEstablishedTimeoutOk`. -/
def InitiatorJoinAck (k : JoinKeys) (nonceA : UInt32) (synAckOpts : List MptcpOption)
    (reply : Reply) (replyPayload : Bytes) (fallenBack : Bool) : Prop :=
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
      | .rst opts => RstReasonOk fallenBack .mptcpSpecific opts
      | .segment .. => False
  | _ =>
    match reply with
    | .rst opts => RstReasonOk fallenBack .mptcpSpecific opts
    | .segment .. => False

/- RFC 8684 §3.2, verbatim:

   If the token is accepted at Host B but the HMAC returned to Host A
   does not match the one expected, Host A MUST close the subflow with a
   TCP RST.  In this and all subsequent cases of sending a RST as
   described in this section, the sender SHOULD send an MP_TCPRST option
   (Section 3.6) on this RST packet with the reason code for an "MPTCP-
   specific error".
-/
/-- §3.2, §3.8: B's reaction to the third packet. If the MP_JOIN is missing
from the ACK or the HMAC is not the expected one, B MUST close the subflow
with a RST, which carries an MP_TCPRST "MPTCP-specific error" (`RstReasonOk`).
Otherwise receipt MUST trigger a regular TCP ACK. -/
def ResponderJoinFinal (k : JoinKeys) (nonceA nonceB : UInt32) (ackOpts : List MptcpOption)
    (reply : Reply) (fallenBack : Bool) : Prop :=
  ((∃ o ∈ ackOpts, joinAckOk k nonceA nonceB o) →
    match reply with
    | .segment f _ => f.ack = true ∧ f.syn = false ∧ f.rst = false
    | .rst _ => False) ∧
  ((¬∃ o ∈ ackOpts, joinAckOk k nonceA nonceB o) →
    match reply with
    | .rst opts => RstReasonOk fallenBack .mptcpSpecific opts
    | .segment .. => False)

/- RFC 8684 §3.2, verbatim:

   The initiator's authentication information is sent in its first ACK
   (the third packet of the handshake), as shown in Figure 7.  This data
   needs to be sent reliably, since it is the only time this HMAC is
   sent; therefore, receipt of this packet MUST trigger a regular TCP
   ACK in response, and the packet MUST be retransmitted if this ACK is
   not received.  In other words, sending the ACK/MP_JOIN packet places
   the subflow in the PRE_ESTABLISHED state, and it moves to the
   ESTABLISHED state only on receipt of an ACK from the receiver.  It is
   not permissible to send data while in the PRE_ESTABLISHED state.  The
   reserved bits in this option MUST be set to 0 by the sender.
-/
/-- §3.2: A's state on a new subflow after it sends the third packet
(ACK + MP_JOIN with HMAC-A). -/
inductive JoinInitiatorState where
  | preEstablished
  | established
  deriving DecidableEq, Repr

/- RFC 8684 §3.2, verbatim:

   The initiator's authentication information is sent in its first ACK
   (the third packet of the handshake), as shown in Figure 7.  This data
   needs to be sent reliably, since it is the only time this HMAC is
   sent; therefore, receipt of this packet MUST trigger a regular TCP
   ACK in response, and the packet MUST be retransmitted if this ACK is
   not received.  In other words, sending the ACK/MP_JOIN packet places
   the subflow in the PRE_ESTABLISHED state, and it moves to the
   ESTABLISHED state only on receipt of an ACK from the receiver.  It is
   not permissible to send data while in the PRE_ESTABLISHED state.  The
   reserved bits in this option MUST be set to 0 by the sender.
-/
/-- §3.2: "sending the ACK/MP_JOIN packet places the subflow in the
PRE_ESTABLISHED state, and it moves to the ESTABLISHED state only on receipt
of an ACK from the receiver". `ackFromB` is whether the segment A just received
on the subflow is an acceptable ACK from B (it acknowledges the third packet). -/
def joinInitiatorStep (st : JoinInitiatorState) (ackFromB : Bool) : JoinInitiatorState :=
  match st with
  | .preEstablished => if ackFromB then .established else .preEstablished
  | .established => .established

/- RFC 8684 §3.2, verbatim:

   The initiator's authentication information is sent in its first ACK
   (the third packet of the handshake), as shown in Figure 7.  This data
   needs to be sent reliably, since it is the only time this HMAC is
   sent; therefore, receipt of this packet MUST trigger a regular TCP
   ACK in response, and the packet MUST be retransmitted if this ACK is
   not received.  In other words, sending the ACK/MP_JOIN packet places
   the subflow in the PRE_ESTABLISHED state, and it moves to the
   ESTABLISHED state only on receipt of an ACK from the receiver.  It is
   not permissible to send data while in the PRE_ESTABLISHED state.  The
   reserved bits in this option MUST be set to 0 by the sender.
-/
/-- §3.2: "It is not permissible to send data while in the PRE_ESTABLISHED
state": every segment A sends on the subflow in that state has no payload. -/
def PreEstablishedSendOk (st : JoinInitiatorState) (payload : Bytes) : Prop :=
  st = .preEstablished → payload = []

/- RFC 9293 §3.8.3, verbatim:

   The value of R1 SHOULD correspond to at least 3 retransmissions, at
   the current RTO (SHLD-10).  The value of R2 SHOULD correspond to at
   least 100 seconds (SHLD-11).
-/
/-- RFC 9293 §3.8.3: the least time TCP keeps retransmitting a segment that
is not a SYN before it gives up. "The value of R2 SHOULD correspond to at
least 100 seconds." -/
def r2MinMs : Nat := 100000

/- RFC 9293 §3.8.3, verbatim:

   However, the values of R1 and R2 may be different for SYN and data
   segments.  In particular, R2 for a SYN segment MUST be set large
   enough to provide retransmission of the segment for at least 3
   minutes (MUST-23).  The application can close the connection (i.e.,
   give up on the open attempt) sooner, of course.
-/
/-- RFC 9293 §3.8.3: "R2 for a SYN segment MUST be set large enough to provide
retransmission of the segment for at least 3 minutes" (MUST-23). The MP_JOIN
SYN and SYN/ACK of §3.2 are SYN segments of the new subflow's TCP
connection, so TCP keeps retransmitting them for at least this long before it
gives up. -/
def r2SynMinMs : Nat := 180000

/- RFC 9293 §3.8.3, verbatim:

   However, the values of R1 and R2 may be different for SYN and data
   segments.  In particular, R2 for a SYN segment MUST be set large
   enough to provide retransmission of the segment for at least 3
   minutes (MUST-23).  The application can close the connection (i.e.,
   give up on the open attempt) sooner, of course.
-/
/-- The SYN floor is above the floor for other segments. -/
theorem r2MinMs_le_r2SynMinMs : r2MinMs ≤ r2SynMinMs := by decide

/- RFC 8684 §3.2, verbatim:

   The initiator's authentication information is sent in its first ACK
   (the third packet of the handshake), as shown in Figure 7.  This data
   needs to be sent reliably, since it is the only time this HMAC is
   sent; therefore, receipt of this packet MUST trigger a regular TCP
   ACK in response, and the packet MUST be retransmitted if this ACK is
   not received.  In other words, sending the ACK/MP_JOIN packet places
   the subflow in the PRE_ESTABLISHED state, and it moves to the
   ESTABLISHED state only on receipt of an ACK from the receiver.  It is
   not permissible to send data while in the PRE_ESTABLISHED state.  The
   reserved bits in this option MUST be set to 0 by the sender.
-/
/- RFC 9293 §3.8.3, verbatim:

   (a)  There are two thresholds R1 and R2 measuring the amount of
        retransmission that has occurred for the same segment.  R1 and
        R2 might be measured in time units or as a count of
        retransmissions (with the current RTO and corresponding backoffs
        as a conversion factor, if needed).

   (c)  When the number of transmissions of the same segment reaches a
        threshold R2 greater than R1, close the connection.

   The value of R1 SHOULD correspond to at least 3 retransmissions, at
   the current RTO (SHLD-10).  The value of R2 SHOULD correspond to at
   least 100 seconds (SHLD-11).
-/
/-- §3.2: the third packet "MUST be retransmitted if this ACK is not
received". When A's retransmission timer for it expires in PRE_ESTABLISHED,
what A sends is the third packet again: an ACK without SYN, without data, with
the MP_JOIN carrying the same HMAC-A. The one other allowed action is TCP's
own: aborting the subflow with a RST once it has retransmitted for threshold
R2 (RFC 9293 §3.8.3: "When the number of transmissions of the same segment
reaches a threshold R2 greater than R1, close the connection"; R2 "might be
measured in time units or as a count of retransmissions" and "SHOULD
correspond to at least 100 seconds"). `r2Ms` is the host's R2 as a time and
`elapsedMs` the time since the third packet was first sent. -/
def PreEstablishedTimeoutOk (k : JoinKeys) (nonceA nonceB : UInt32) (action : Reply)
    (payload : Bytes) (r2Ms elapsedMs : Nat) : Prop :=
  match action with
  | .segment f opts =>
    f.syn = false ∧ f.ack = true ∧ f.rst = false ∧ payload = [] ∧
      ∃ o ∈ opts, joinAckOk k nonceA nonceB o
  | .rst _ => r2MinMs ≤ r2Ms ∧ r2Ms ≤ elapsedMs

/- RFC 8684 §3.3, verbatim:

   Note that the checksum is only present in this option if the use of
   MPTCP checksumming has been negotiated at the MP_CAPABLE handshake
   (see Section 3.1).  The presence of the checksum can be inferred from
   the length of the option.  If a checksum is present but its use had
   not been negotiated in the MP_CAPABLE handshake, the receiver MUST
   close the subflow with a RST, as it is not behaving as negotiated.
   If a checksum is not present when its use has been negotiated, the
   receiver MUST close the subflow with a RST, as it is considered
   broken.  In both cases, this RST SHOULD be accompanied by an
   MP_TCPRST option (Section 3.6) with the reason code for an "MPTCP-
   specific error".
-/
/-- §3.3: "If a checksum is present but its use had not been negotiated in the
MP_CAPABLE handshake, the receiver MUST close the subflow with a RST, as it is
not behaving as negotiated. If a checksum is not present when its use has been
negotiated, the receiver MUST close the subflow with a RST, as it is
considered broken. In both cases, this RST SHOULD be accompanied by an
MP_TCPRST option (Section 3.6) with the reason code for an 'MPTCP-specific
error'" (`RstReasonOk`). -/
def ReplyToChecksumPresence (negotiated : Bool) (m : Mapping) (reply : Option Reply)
    (fallenBack : Bool) : Prop :=
  checksumPresenceOk negotiated m = false →
    ∃ opts, reply = some (.rst opts) ∧ RstReasonOk fallenBack .mptcpSpecific opts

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

/- RFC 8684 §3.1, verbatim:

   *  ACK (with first data) (A->B): A's key followed by B's key followed
      by Data-Level Length, and optional Checksum (Length = 22 or 24).

   The IDSN on an MPTCP connection is generated from the key.  The
   algorithm for IDSN generation is also determined from the negotiated
   authentication algorithm.  In this specification, with only the
   SHA-256 algorithm specified and selected, the IDSN of a host MUST be
   the least significant 64 bits of the SHA-256 hash of its key, i.e.,
   IDSN-A = Hash(Key-A) and IDSN-B = Hash(Key-B).  This deterministic
   generation of the IDSN allows a receiver to ensure that there are no
   gaps in sequence space at the start of the connection.  The SYN with
   MP_CAPABLE occupies the first octet of data sequence space, although
   this does not need to be acknowledged at the connection level until
   the first data is sent (see Section 3.3).
-/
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

/- RFC 8684 §3.3.1, verbatim:

   Data sequence numbers are always 64-bit quantities and MUST be
   maintained as such in implementations.  If a connection is
   progressing at a slow rate, so protection against wrapped sequence
   numbers is not required, then an implementation MAY include just the
   lower 32 bits of the data sequence number in the Data Sequence
   Mapping and/or Data ACK as an optimization, and an implementation can
   make this choice independently for each packet.  An implementation
   MUST be able to receive and process both 64-bit and 32-bit sequence
   number values, but it is not required that an implementation be able
   to send both.
-/
/-- The offset of DSN `d` modulo one traversal of the 64-bit space. Histories
use unwrapped offsets to distinguish subsequent traversals (§3.3.1). -/
def dsnOffset (idsn d : UInt64) : Nat := (d.toNat + 2 ^ 64 - idsn.toNat) % 2 ^ 64

/- RFC 8684 §3.3.3, verbatim:

   The DATA_FIN is signaled by setting the "F" flag in the DSS option
   (Figure 9) to 1.  A DATA_FIN occupies 1 octet (the final octet) of
   the connection-level sequence space.  Note that the DATA_FIN is
   included in the Data-Level Length but not at the subflow level: for
   example, a segment with a DSN value of 80 and a Data-Level Length of
   11, with DATA_FIN set, would map 10 octets from the subflow into data
   sequence space 80-89, and the DATA_FIN would be DSN 90; therefore,
   this segment, including DATA_FIN, would be acknowledged with a
   DATA_ACK of 91.
-/
/-- §3.3.3: DATA_FIN occupies the last octet of the mapping, so its DSN is
DSN + Data-Level Length − 1, and it is acknowledged by a Data ACK of
DSN + Data-Level Length (example: DSN 80, length 11 → DATA_FIN at 90, Data ACK
91). The DATA_FIN position is defined only through a mapping, so F is sent
with M. -/
def dataFinDsn (dsn64 : UInt64) (m : Mapping) : UInt64 :=
  dsn64 + UInt64.ofNat m.dataLevelLength.toNat - 1

def dataFinAck (dsn64 : UInt64) (m : Mapping) : UInt64 :=
  dsn64 + UInt64.ofNat m.dataLevelLength.toNat

/- RFC 8684 §3.3.3, verbatim:

   The DATA_FIN is signaled by setting the "F" flag in the DSS option
   (Figure 9) to 1.  A DATA_FIN occupies 1 octet (the final octet) of
   the connection-level sequence space.  Note that the DATA_FIN is
   included in the Data-Level Length but not at the subflow level: for
   example, a segment with a DSN value of 80 and a Data-Level Length of
   11, with DATA_FIN set, would map 10 octets from the subflow into data
   sequence space 80-89, and the DATA_FIN would be DSN 90; therefore,
   this segment, including DATA_FIN, would be acknowledged with a
   DATA_ACK of 91.
-/
/-- RFC 8684 §3.3.3: DATA_FIN occupies a real final octet of a finite
mapping; an infinite fallback mapping (§3.7) has no final octet. -/
def dssSenderFinOk (d : Dss) : Prop :=
  d.dataFin = true → ∃ m, d.mapping = some m ∧ m.dataLevelLength ≠ 0

/- RFC 8684 §3.3.3, verbatim:

   The DATA_FIN is signaled by setting the "F" flag in the DSS option
   (Figure 9) to 1.  A DATA_FIN occupies 1 octet (the final octet) of
   the connection-level sequence space.  Note that the DATA_FIN is
   included in the Data-Level Length but not at the subflow level: for
   example, a segment with a DSN value of 80 and a Data-Level Length of
   11, with DATA_FIN set, would map 10 octets from the subflow into data
   sequence space 80-89, and the DATA_FIN would be DSN 90; therefore,
   this segment, including DATA_FIN, would be acknowledged with a
   DATA_ACK of 91.
-/
/-- §3.3.3: "A DATA_FIN occupies 1 octet (the final octet) of the
connection-level sequence space." A host has one DATA_FIN: every DSS with F = 1
it sends names the same DATA_FIN DSN. `sent` lists the full DSN and the mapping
of each DSS with F = 1 the host sent. -/
def DataFinDsnFixed (sent : List (UInt64 × Mapping)) : Prop :=
  ∀ a ∈ sent, ∀ b ∈ sent, dataFinDsn a.1 a.2 = dataFinDsn b.1 b.2

/- RFC 8684 §3.3.3, verbatim:

   The DATA_FIN is signaled by setting the "F" flag in the DSS option
   (Figure 9) to 1.  A DATA_FIN occupies 1 octet (the final octet) of
   the connection-level sequence space.  Note that the DATA_FIN is
   included in the Data-Level Length but not at the subflow level: for
   example, a segment with a DSN value of 80 and a Data-Level Length of
   11, with DATA_FIN set, would map 10 octets from the subflow into data
   sequence space 80-89, and the DATA_FIN would be DSN 90; therefore,
   this segment, including DATA_FIN, would be acknowledged with a
   DATA_ACK of 91.
-/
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

/- RFC 8684 §3.3.1, verbatim:

   A mapping is fixed, in that the subflow sequence number is bound to
   the data sequence number after the mapping has been processed.  A
   sender MUST NOT change this mapping after it has been declared;
   however, the same data sequence number can be mapped to by different
   subflows for retransmission purposes (see Section 3.3.6).  This would
   also permit the same data to be sent simultaneously on multiple
   subflows for resilience or efficiency purposes, especially in the
   case of lossy links.  Although the detailed specification of such
   operation is outside the scope of this document, an implementation
   SHOULD treat the first data that is received at a subflow for the
   data sequence space as the data that should be delivered to the
   application, and any subsequent data for that sequence space SHOULD
   be ignored.
-/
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

/- RFC 8684 §3.3.3, verbatim:

   The DATA_FIN is signaled by setting the "F" flag in the DSS option
   (Figure 9) to 1.  A DATA_FIN occupies 1 octet (the final octet) of
   the connection-level sequence space.  Note that the DATA_FIN is
   included in the Data-Level Length but not at the subflow level: for
   example, a segment with a DSN value of 80 and a Data-Level Length of
   11, with DATA_FIN set, would map 10 octets from the subflow into data
   sequence space 80-89, and the DATA_FIN would be DSN 90; therefore,
   this segment, including DATA_FIN, would be acknowledged with a
   DATA_ACK of 91.
-/
/-- Subflow octets the mapping covers (the DATA_FIN octet is not on the
subflow, §3.3.3). -/
def Declared.subflowLen (d : Declared) : Nat :=
  d.dataLevelLength.toNat - (if d.dataFin then 1 else 0)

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
/-- RFC 8684 §3.3.1: the mapping covers unwrapped subflow position `s`. -/
def Declared.covers (d : Declared) (s : Nat) : Prop :=
  d.subflowOffset ≤ s ∧ s < d.subflowOffset + d.subflowLen

/- RFC 8684 §3.3.1, verbatim:

   A mapping is fixed, in that the subflow sequence number is bound to
   the data sequence number after the mapping has been processed.  A
   sender MUST NOT change this mapping after it has been declared;
   however, the same data sequence number can be mapped to by different
   subflows for retransmission purposes (see Section 3.3.6).  This would
   also permit the same data to be sent simultaneously on multiple
   subflows for resilience or efficiency purposes, especially in the
   case of lossy links.  Although the detailed specification of such
   operation is outside the scope of this document, an implementation
   SHOULD treat the first data that is received at a subflow for the
   data sequence space as the data that should be delivered to the
   application, and any subsequent data for that sequence space SHOULD
   be ignored.
-/
/-- RFC 8684 §3.3.1: an unwrapped declaration agrees with its wire SSN. -/
def Declared.wellFormed (d : Declared) : Prop :=
  d.subflowOffset % 2 ^ 32 = d.ssn.toNat

/- RFC 8684 §3.1, verbatim:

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
/- RFC 8684 §3.3.1, verbatim:

   A mapping is fixed, in that the subflow sequence number is bound to
   the data sequence number after the mapping has been processed.  A
   sender MUST NOT change this mapping after it has been declared;
   however, the same data sequence number can be mapped to by different
   subflows for retransmission purposes (see Section 3.3.6).  This would
   also permit the same data to be sent simultaneously on multiple
   subflows for resilience or efficiency purposes, especially in the
   case of lossy links.  Although the detailed specification of such
   operation is outside the scope of this document, an implementation
   SHOULD treat the first data that is received at a subflow for the
   data sequence space as the data that should be delivered to the
   application, and any subsequent data for that sequence space SHOULD
   be ignored.
-/
/- RFC 8684 §3.7, verbatim:

   A special case is when there is a single subflow and it fails with a
   checksum error.  If it is known that all unacknowledged data in
   flight is contiguous (which will usually be the case with a single
   subflow), an infinite mapping can be applied to the subflow without
   the need to close it first, essentially turning off all further MPTCP
   signaling.  In this case, if a receiver identifies a checksum failure
   when there is only one path, it will send back an MP_FAIL option on
   the subflow-level ACK, referring to the data-level sequence number of
   the start of the segment on which the checksum error was detected.
   The sender will receive this information and, if all unacknowledged
   data in flight is contiguous, will signal an infinite mapping.  This
   infinite mapping will be a DSS option (Section 3.3) on the first new
   packet, containing a Data Sequence Mapping that acts retroactively,
   referring to the start of the subflow sequence number of the most
   recent segment that was known to be delivered intact (i.e., was
   successfully DATA_ACKed).  From that point onward, data can be
   altered by a middlebox without affecting MPTCP, as the data stream is
   equivalent to a regular, legacy TCP session.  While in theory paths
   may only be damaged in one direction -- and the MP_FAIL signal
   affects only one direction of traffic -- for simplicity of
   implementation, the receiver of an MP_FAIL MUST also respond with an
   MP_FAIL in the reverse direction and entirely revert to a regular TCP
   session.
-/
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

/- RFC 8684 §3.3.1, verbatim:

   An implementation MUST send the full 64-bit data sequence number if
   it is transmitting at a sufficiently high rate that the 32-bit value
   could wrap within the Maximum Segment Lifetime (MSL) [RFC7323].  The
   lengths of the DSNs used in these values (which may be different) are
   declared with flags in the DSS option.  Implementations MUST accept a
   32-bit DSN and implicitly promote it to a 64-bit quantity by
   incrementing the upper 32 bits of the sequence number each time the
   lower 32 bits wrap.  A sanity check MUST be implemented to ensure
   that a wrap occurs at an expected time (e.g., the sequence number
   jumps from a very high number to a very low number) and is not
   triggered by out-of-order packets.
-/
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

/- RFC 8684 §3.3.2, verbatim:

   The Data ACK, as for the DSN, can be sent as the full 64-bit value or
   as the lower 32 bits.  If data is received with a 64-bit DSN, it MUST
   be acknowledged with a 64-bit Data ACK.  If the DSN received is
   32 bits, an implementation can choose whether to send a 32-bit or
   64-bit Data ACK, and an implementation MUST accept either in this
   situation.
-/
/-- §3.3.2: a 32-bit Data ACK MUST be accepted (§3.3.2: "an implementation
MUST accept either"), promoted as a DSN is (§3.3.1). A Data ACK can only
acknowledge data already sent, so it is the value with the received low 32
bits among the 2^32 values ending at SND.NXT, inclusive (`sndNxt` is the DSN
of the sender's next new octet). -/
def PromoteDataAck (sndNxt : UInt64) (low : UInt32) (v : UInt64) : Prop :=
  v.toNat % 2 ^ 32 = low.toNat ∧ (sndNxt.toNat + 2 ^ 64 - v.toNat) % 2 ^ 64 < 2 ^ 32

/- RFC 8684 §3.3.2, verbatim:

   The Data ACK, as for the DSN, can be sent as the full 64-bit value or
   as the lower 32 bits.  If data is received with a 64-bit DSN, it MUST
   be acknowledged with a 64-bit Data ACK.  If the DSN received is
   32 bits, an implementation can choose whether to send a 32-bit or
   64-bit Data ACK, and an implementation MUST accept either in this
   situation.
-/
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

/- RFC 8684 §3.3.1, verbatim:

   An implementation MUST send the full 64-bit data sequence number if
   it is transmitting at a sufficiently high rate that the 32-bit value
   could wrap within the Maximum Segment Lifetime (MSL) [RFC7323].  The
   lengths of the DSNs used in these values (which may be different) are
   declared with flags in the DSS option.  Implementations MUST accept a
   32-bit DSN and implicitly promote it to a 64-bit quantity by
   incrementing the upper 32 bits of the sequence number each time the
   lower 32 bits wrap.  A sanity check MUST be implemented to ensure
   that a wrap occurs at an expected time (e.g., the sequence number
   jumps from a very high number to a very low number) and is not
   triggered by out-of-order packets.
-/
/-- §3.3.1: "An implementation MUST send the full 64-bit data sequence number
if it is transmitting at a sufficiently high rate that the 32-bit value could
wrap within the Maximum Segment Lifetime (MSL)" (applies to the mapping DSN
and the Data ACK). `octetsPerMsl` is the most data sequence space the
connection moves through within one MSL at its sending rate. The 32-bit value
could wrap once that reaches 2^32. -/
def WideWhenWrapRisk (octetsPerMsl : Nat) (d : Dss) : Prop :=
  2 ^ 32 ≤ octetsPerMsl →
    (∀ a, d.dataAck = some a → a.wide = true) ∧ (∀ m, d.mapping = some m → m.dsn.wide = true)

/- RFC 8684 §3.7, verbatim:

   *  A sender MUST include a DSS option with Data Sequence Mapping in
      every segment until one of the sent segments has been acknowledged
      with a DSS option containing a Data ACK.  Upon reception of the
      acknowledgment, the sender has the confirmation that the DSS
      option passes in both directions and may choose to send fewer DSS
      options than once per segment.
-/
/-- §3.7: until a segment it sent has been acknowledged with a DSS carrying a
Data ACK, every data segment carries a mapping. The MP_CAPABLE data form
substitutes for DSS on the first data and its copies (§3.1); `CapableSendOk`
restricts where it may be used. -/
def MappingRequiredUntilDataAck (dataAckSeen : Bool) (seg : SegmentView)
    (opts : List MptcpOption) : Prop :=
  dataAckSeen = false → seg.payload ≠ [] →
    (∃ d, MptcpOption.dss d ∈ opts ∧ d.mapping.isSome) ∨
    (∃ f ka kb len cs, MptcpOption.capable (.ackDataV1 f ka kb len cs) ∈ opts)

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

/-! ## Receiving mapped data (§3.3.1, §3.3.4) -/

/- RFC 8684 §3.3.1, verbatim:

   A mapping is fixed, in that the subflow sequence number is bound to
   the data sequence number after the mapping has been processed.  A
   sender MUST NOT change this mapping after it has been declared;
   however, the same data sequence number can be mapped to by different
   subflows for retransmission purposes (see Section 3.3.6).  This would
   also permit the same data to be sent simultaneously on multiple
   subflows for resilience or efficiency purposes, especially in the
   case of lossy links.  Although the detailed specification of such
   operation is outside the scope of this document, an implementation
   SHOULD treat the first data that is received at a subflow for the
   data sequence space as the data that should be delivered to the
   application, and any subsequent data for that sequence space SHOULD
   be ignored.
-/
/-- §3.3.1: "an implementation SHOULD treat the first data that is received at
a subflow for the data sequence space as the data that should be delivered to
the application, and any subsequent data for that sequence space SHOULD be
ignored." `arrivals` is every octet received and accepted for one data
sequence number, in order of arrival; `delivered` is the octet the application
is given for it. -/
def FirstDataDelivered (arrivals : List UInt8) (delivered : Option UInt8) : Prop :=
  ∀ b, delivered = some b → arrivals.head? = some b

/- RFC 8684 §3.3.1, verbatim:

   Note that checksumming relies on the TCP subflow containing
   contiguous data; therefore, a TCP subflow MUST NOT use the Urgent
   Pointer to interrupt an existing mapping.  Further note, however,
   that if Urgent data is received on a subflow, it SHOULD be mapped to
   the data sequence space and delivered to the application, analogous
   to Urgent data in regular TCP.
-/
/-- §3.3.1: "if Urgent data is received on a subflow, it SHOULD be mapped to
the data sequence space and delivered to the application, analogous to Urgent
data in regular TCP." `urgentPoint` is the unwrapped subflow position the
Urgent Pointer of a received segment gives and `reported` the data sequence
number the application is told. Where a finite mapping declared on the subflow
covers the point, the application is told the DSN it maps to. -/
def UrgentDeliveredOk (declared : List Declared) (urgentPoint : Nat)
    (reported : Option UInt64) : Prop :=
  ∀ d ∈ declared, d.dataLevelLength ≠ 0 → d.covers urgentPoint →
    reported = some (d.dsn64 + UInt64.ofNat (urgentPoint - d.subflowOffset))

/- RFC 8684 §3.3.1, verbatim:

   To avoid possible deadlock scenarios, subflow-level processing should
   be undertaken separately from processing at the connection level.
   Therefore, even if a mapping does not exist from the subflow space to
   the data-level space, the data SHOULD still be ACKed at the subflow
   (if it is in-window).  This data cannot, however, be acknowledged at
   the data level (Section 3.3.2) because its data sequence numbers are
   unknown.  Implementations MAY hold onto such unmapped data for a
   short while, in the expectation that a mapping will arrive shortly.
   Such unmapped data cannot be counted as being within the connection-
   level receive window because this is relative to the data sequence
   numbers, so if the receiver runs out of memory to hold this data, it
   will have to be discarded.  If a mapping for that subflow-level
   sequence space does not arrive within a receive window of data, that
   subflow SHOULD be treated as broken, closed with a RST, and any
   unmapped data silently discarded.
-/
/-- §3.3.1: "even if a mapping does not exist from the subflow space to the
data-level space, the data SHOULD still be ACKed at the subflow (if it is
in-window)". -/
def UnmappedDataAckedOk (inSubflowWindow mapped subflowAcked : Bool) : Prop :=
  inSubflowWindow = true → mapped = false → subflowAcked = true

/- RFC 8684 §3.3.1, verbatim:

   To avoid possible deadlock scenarios, subflow-level processing should
   be undertaken separately from processing at the connection level.
   Therefore, even if a mapping does not exist from the subflow space to
   the data-level space, the data SHOULD still be ACKed at the subflow
   (if it is in-window).  This data cannot, however, be acknowledged at
   the data level (Section 3.3.2) because its data sequence numbers are
   unknown.  Implementations MAY hold onto such unmapped data for a
   short while, in the expectation that a mapping will arrive shortly.
   Such unmapped data cannot be counted as being within the connection-
   level receive window because this is relative to the data sequence
   numbers, so if the receiver runs out of memory to hold this data, it
   will have to be discarded.  If a mapping for that subflow-level
   sequence space does not arrive within a receive window of data, that
   subflow SHOULD be treated as broken, closed with a RST, and any
   unmapped data silently discarded.
-/
/- RFC 8684 §3.7, verbatim:

   *  If a subflow breaks during operation, e.g., if it is rerouted and
      MPTCP options are no longer permitted, then once this is detected
      (by the subflow-level receive buffer filling up, since there is no
      mapping available in order to DATA_ACK this data), the subflow
      SHOULD be treated as broken and closed with a RST, since no data
      can be delivered to the application layer and no fallback signal
      can be reliably sent.  This RST SHOULD include the MP_TCPRST
      option (Section 3.6) with a "Middlebox interference" reason code.
-/
/-- §3.3.1: "If a mapping for that subflow-level sequence space does not
arrive within a receive window of data, that subflow SHOULD be treated as
broken, closed with a RST, and any unmapped data silently discarded." §3.7
says the same of a subflow that stops carrying options: "the subflow SHOULD be
treated as broken and closed with a RST ... This RST SHOULD include the
MP_TCPRST option (Section 3.6) with a 'Middlebox interference' reason code."
`unmapped` counts the octets held on the subflow with no mapping and
`receiveWindow` is the receive window; `keptUnmapped` is whether any of that
data is kept. -/
def NoMappingReply (unmapped receiveWindow : Nat) (reply : Option Reply)
    (keptUnmapped fallenBack : Bool) : Prop :=
  receiveWindow ≤ unmapped →
    keptUnmapped = false ∧
      ∃ opts, reply = some (.rst opts) ∧ RstReasonOk fallenBack .middleboxInterference opts

/- RFC 8684 §3.3.4, verbatim:

   When deciding to accept packets at the subflow level, regular TCP
   checks the sequence number in the packet against the allowed receive
   window.  With MPTCP, such a check is done using only the connection-
   level window.  A sanity check SHOULD be performed at the subflow
   level to ensure that the subflow and mapped sequence numbers meet the
   following test: SSN - SUBFLOW_ACK <= DSN - DATA_ACK, where SSN is the
   subflow sequence number of the received packet and SUBFLOW_ACK is the
   RCV.NXT (next expected sequence number) of the subflow (with the
   equivalent connection-level definitions for DSN and DATA_ACK).
-/
/-- §3.3.4: "A sanity check SHOULD be performed at the subflow level to ensure
that the subflow and mapped sequence numbers meet the following test:
SSN - SUBFLOW_ACK <= DSN - DATA_ACK, where SSN is the subflow sequence number
of the received packet and SUBFLOW_ACK is the RCV.NXT (next expected sequence
number) of the subflow (with the equivalent connection-level definitions for
DSN and DATA_ACK)." All four are unwrapped positions. A mapping is accepted
only if it meets the test. -/
def SubflowSanityOk (ssn subflowAck dsn dataAck : Nat) (accepted : Bool) : Prop :=
  accepted = true → (ssn : Int) - subflowAck ≤ (dsn : Int) - dataAck

/- RFC 8684 §3.7, verbatim:

   After a sender signals an infinite mapping, it MUST only use subflow
   ACKs to clear its send buffer.  This is because Data ACKs may become
   misaligned with the subflow ACKs when middleboxes insert or delete
   data.  The receiver SHOULD stop generating Data ACKs after it
   receives an infinite mapping.
-/
/- RFC 8684 §4, verbatim:

   ACK:  The ACK field in the TCP header acknowledges only the subflow
      sequence number -- not the data-level sequence space.
      Implementations SHOULD NOT attempt to infer a data-level
      acknowledgment from the subflow ACKs.  This separates subflow-
      level and connection-level processing at an end host.
-/
/-- §4: "Implementations SHOULD NOT attempt to infer a data-level
acknowledgment from the subflow ACKs." §3.7 gives the one case where subflow
ACKs clear the send buffer: "After a sender signals an infinite mapping, it
MUST only use subflow ACKs". `advancedBy` is what moved the sender's
connection-level acknowledgment point. -/
inductive DataAckSource where
  | dataAck
  | subflowAck
  deriving DecidableEq, Repr

def DataAckInferenceOk (signalledInfinite : Bool) (advancedBy : DataAckSource) : Prop :=
  advancedBy = .subflowAck → signalledInfinite = true

/-! ## What a Data ACK means (§3.3.2, §3.3.3) -/

/- RFC 8684 §3.3.2, verbatim:

   To provide full end-to-end resilience, MPTCP provides a connection-
   level acknowledgment, to act as a cumulative ACK for the connection
   as a whole.  This is done via the "Data ACK" field of the DSS option
   (Figure 9).  The Data ACK is analogous to the behavior of the
   standard TCP cumulative ACK -- indicating how much data has been
   successfully received (with no holes).  This can be compared to the
   subflow-level ACK, which acts in a fashion analogous to TCP SACK,
   given that there may still be holes in the data stream at the
   connection level.  The Data ACK specifies the next data sequence
   number it expects to receive.
-/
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

/- RFC 8684 §3.3.3, verbatim:

   A DATA_FIN has the same semantics and behavior as a regular TCP FIN,
   but at the connection level.  Notably, it is only DATA_ACKed once all
   data has been successfully received at the connection level.  Note,
   therefore, that a DATA_FIN is decoupled from a subflow FIN.  It is
   only permissible to combine these signals on one subflow if there is
   no data outstanding on other subflows.  Otherwise, it may be
   necessary to retransmit data on different subflows.  Essentially, a
   host MUST NOT close all functioning subflows unless it is safe to do
   so, i.e., until all outstanding data has been DATA_ACKed or until the
   segment with the DATA_FIN flag set is the only outstanding segment.
-/
/-- §3.3.3: a DATA_FIN "is only DATA_ACKed once all data has been successfully
received at the connection level": a Data ACK beyond the DATA_FIN's offset
`finOffset` requires every offset up to it accepted. -/
def DataFinAckOk (peerIdsn : UInt64) (accepted : Nat → Prop) (finOffset : Nat)
    (ack : UInt64) (ackOffset : Nat) : Prop :=
  ack = dsnAt peerIdsn ackOffset ∧
    (finOffset < ackOffset → ∀ k, k ≤ finOffset → accepted k)

/-! ## Connection-level window and send buffer (§3.3.2, §3.3.4 to §3.3.6) -/

/- RFC 8684 §3.3.4, verbatim:

   The receive window is relative to the DATA_ACK.  As in TCP, a
   receiver MUST NOT shrink the right edge of the receive window (i.e.,
   DATA_ACK + receive window).  The receiver will use the data sequence
   number to tell if a packet should be accepted at the connection
   level.
-/
/-- §3.3.4: "The receive window is relative to the DATA_ACK": DSN `d` is in
the connection-level window iff DATA_ACK ≤ d < DATA_ACK + window, modulo
2^64. -/
def dsnInWindow (dataAck : UInt64) (rwnd : Nat) (d : UInt64) : Prop :=
  (d.toNat + 2 ^ 64 - dataAck.toNat) % 2 ^ 64 < rwnd

/- RFC 8684 §3.3.4, verbatim:

   In regular TCP, once a segment is deemed in-window, it is put in
   either the in-order receive queue or the out-of-order queue.  In
   Multipath TCP, the same thing happens, but at the connection level: a
   segment is placed in the connection-level in-order or out-of-order
   queue if it is in-window at both the connection level and the subflow
   level.  The stack still has to remember, for each subflow, which
   segments were received successfully so that it can ACK them at the
   subflow level appropriately.  Typically, this will be implemented by
   keeping per-subflow out-of-order queues (containing only message
   headers -- not the payloads) and remembering the value of the
   cumulative ACK.
-/
/- RFC 8684 §3.8, verbatim:

   *  DSN out of window (during normal operation): drop the data; do not
      send Data ACKs
-/
/-- §3.3.4: "a segment is placed in the connection-level in-order or
out-of-order queue if it is in-window at both the connection level and the
subflow level"; §3.8: "DSN out of window (during normal operation): drop the
data". An octet is accepted at the connection level only if it is in window
at both levels. -/
def AcceptOctetOk (connInWindow subflowInWindow accepted : Bool) : Prop :=
  accepted = true → connInWindow = true ∧ subflowInWindow = true

/- RFC 8684 §3.8, verbatim:

   *  DSN out of window (during normal operation): drop the data; do not
      send Data ACKs
-/
/-- §3.8: for a DSN out of window, "do not send Data ACKs": the reply to a
segment whose mapped data is all out of the connection-level window carries
no Data ACK. -/
def OutOfWindowReplyOk (allOutOfWindow : Bool) (reply : List MptcpOption) : Prop :=
  allOutOfWindow = true → ∀ d, MptcpOption.dss d ∈ reply → d.dataAck = none

/- RFC 8684 §3.3.4, verbatim:

   The receive window is relative to the DATA_ACK.  As in TCP, a
   receiver MUST NOT shrink the right edge of the receive window (i.e.,
   DATA_ACK + receive window).  The receiver will use the data sequence
   number to tell if a packet should be accepted at the connection
   level.
-/
/-- §3.3.4: "a receiver MUST NOT shrink the right edge of the receive window
(i.e., DATA_ACK + receive window)". Offsets in the peer's data space; `prev`
is the right edge last advertised. -/
def RightEdgeOk (prevAckOff prevWnd ackOff wnd : Nat) : Prop :=
  prevAckOff + prevWnd ≤ ackOff + wnd

/- RFC 8684 §3.3.2, verbatim:

   The Data ACK proves that the data, and all required MPTCP signaling,
   have been received and accepted by the remote end.  One key use of
   the Data ACK signal is that it is used to indicate the left edge of
   the advertised receive window.  As explained in Section 3.3.4, the
   receive window is shared by all subflows and is relative to the Data
   ACK.  Because of this, an implementation MUST NOT use the RCV.WND
   field of a TCP segment at the connection level if it does not also
   carry a DSS option with a Data ACK field.  Furthermore, separating
   the connection-level acknowledgments from the subflow level allows
   processing to be done separately, and a receiver has the freedom to
   drop segments after acknowledgment at the subflow level -- for
   example, due to memory constraints when many segments arrive out of
   order.
-/
/-- §3.3.2: "an implementation MUST NOT use the RCV.WND field of a TCP segment
at the connection level if it does not also carry a DSS option with a Data ACK
field." -/
def UsesRcvWndOk (opts : List MptcpOption) (usedAtConnectionLevel : Bool) : Prop :=
  usedAtConnectionLevel = true → ∃ d a, MptcpOption.dss d ∈ opts ∧ d.dataAck = some a

/- RFC 8684 §3.3.5, verbatim:

   MPTCP uses a single receive window across all subflows, and if the
   receive window was guaranteed to be unchanged end to end, a host
   could always read the most recent receive window value.  However,
   some classes of middleboxes may alter the TCP-level receive window.
   Typically, these will shrink the offered window, although for short
   periods of time it may be possible for the window to be larger
   (however, note that this would not continue for long periods, since
   ultimately the middlebox must keep up with delivering data to the
   receiver).  Therefore, if receive window sizes differ on multiple
   subflows, when sending data MPTCP SHOULD take the largest of the most
   recent window sizes as the one to use in calculations.  This rule is
   implicit in the requirement not to reduce the right edge of the
   window.

   The sender MUST also remember the receive windows advertised by each
   subflow.  The allowed window for subflow i is (ack_i, ack_i +
   rcv_wnd_i), where ack_i is the subflow-level cumulative ACK of
   subflow i.  This ensures that data will not be sent to a middlebox
   unless there is enough buffering for the data.

   Putting the two rules together, we get the following: a sender is
   allowed to send data segments with data-level sequence numbers
   between (DATA_ACK, DATA_ACK + receive_window).  Each of these
   segments will be mapped onto subflows, as long as subflow sequence
   numbers are in the allowed windows for those subflows.  Note that
   subflow sequence numbers do not generally affect flow control if the
   same receive window is advertised across all subflows.  They will
   perform flow control for those subflows with a smaller advertised
   receive window.
-/
/-- §3.3.5: "The sender MUST also remember the receive windows advertised by
each subflow. The allowed window for subflow i is (ack_i, ack_i + rcv_wnd_i)",
and "a sender is allowed to send data segments with data-level sequence
numbers between (DATA_ACK, DATA_ACK + receive_window)". For each octet sent:
`dsnOff` its unwrapped offset, `dataAckOff` the received Data ACK's unwrapped
offset, `ssn` its relative subflow sequence number, `subAck` and
`subWnd` the subflow's cumulative ACK and window. `edges` are the
connection-level right edges (DATA_ACK + window, as offsets) the sender has
received. "MPTCP SHOULD take the largest of the most recent window sizes as
the one to use in calculations. This rule is implicit in the requirement not
to reduce the right edge of the window": an octet may be sent when it lies
below the largest edge received, which is to say below some edge received.
New data cannot precede the Data ACK. Previously sent data may still need
retransmission at its original SSN on this subflow (§3.3.6): `previous`
contains those earlier (data offset, subflow sequence number) pairs still
outstanding at the TCP level, not all historical transmissions. -/
def SendInWindowOk (edges : List Nat) (subAck : UInt32) (subWnd : Nat) (dsnOff : Nat)
    (ssn : UInt32) (dataAckOff : Nat) (previous : List (Nat × UInt32)) : Prop :=
  (dataAckOff ≤ dsnOff ∨ (dsnOff, ssn) ∈ previous) ∧
  (∃ e ∈ edges, dsnOff < e) ∧ (ssn.toNat + 2 ^ 32 - subAck.toNat) % 2 ^ 32 < subWnd

/- RFC 8684 §3.3.5, verbatim:

   The sender MUST also remember the receive windows advertised by each
   subflow.  The allowed window for subflow i is (ack_i, ack_i +
   rcv_wnd_i), where ack_i is the subflow-level cumulative ACK of
   subflow i.  This ensures that data will not be sent to a middlebox
   unless there is enough buffering for the data.
-/
/-- RFC 8684 §3.3.5: retain each subflow's most recent advertised window,
even if a larger connection-level window is used for scheduling. -/
def SubflowWindowsStored (subflows : List Nat) (advertised stored : Nat → Nat) : Prop :=
  ∀ s ∈ subflows, stored s = advertised s

/- RFC 8684 §3.3.5, verbatim:

   The send buffer MUST, at a minimum, be as big as the receive buffer,
   to enable the sender to reach maximum throughput.
-/
/-- §3.3.5: "The send buffer MUST, at a minimum, be as big as the receive
buffer". `receiveBuffer` is the receive buffer capacity, not merely a current
advertised window that may be reduced by occupancy or a middlebox. -/
def SendBufferSizeOk (sendBuffer receiveBuffer : Nat) : Prop := receiveBuffer ≤ sendBuffer

/- RFC 8684 §3.3.2, verbatim:

   An MPTCP sender MUST NOT free data from the send buffer until it has
   been acknowledged by both a Data ACK received on any subflow and at
   the subflow level by all subflows on which the data was sent.  The
   former condition ensures liveness of the connection, and the latter
   condition ensures liveness and self-consistence of a subflow when
   data needs to be retransmitted.  Note, however, that if some data
   needs to be retransmitted multiple times over a subflow, there is a
   risk of blocking the send window.  In this case, the MPTCP sender can
   decide to terminate the subflow that is behaving badly by sending a
   RST, using an appropriate MP_TCPRST (Section 3.6) error code.
-/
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

/- RFC 8684 §3.3.2, verbatim:

   An MPTCP sender MUST NOT free data from the send buffer until it has
   been acknowledged by both a Data ACK received on any subflow and at
   the subflow level by all subflows on which the data was sent.  The
   former condition ensures liveness of the connection, and the latter
   condition ensures liveness and self-consistence of a subflow when
   data needs to be retransmitted.  Note, however, that if some data
   needs to be retransmitted multiple times over a subflow, there is a
   risk of blocking the send window.  In this case, the MPTCP sender can
   decide to terminate the subflow that is behaving badly by sending a
   RST, using an appropriate MP_TCPRST (Section 3.6) error code.
-/
/- RFC 8684 §3.7, verbatim:

   After a sender signals an infinite mapping, it MUST only use subflow
   ACKs to clear its send buffer.  This is because Data ACKs may become
   misaligned with the subflow ACKs when middleboxes insert or delete
   data.  The receiver SHOULD stop generating Data ACKs after it
   receives an infinite mapping.
-/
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

/- RFC 8684 §3.3.6, verbatim:

   The Data Sequence Mapping allows senders to resend data with the same
   data sequence number on a different subflow.  When doing this, a host
   MUST still retransmit the original data on the original subflow, in
   order to preserve the subflow's integrity (middleboxes could replay
   old data and/or could reject holes in subflows), and a receiver will
   ignore these retransmissions.  While this is clearly suboptimal, for
   compatibility reasons this is sensible behavior.  Optimizations could
   be negotiated in future versions of this protocol.  Note also that
   this property would also permit a sender to always send the same
   data, with the same data sequence number, on multiple subflows, if
   desired for reliability reasons.
-/
/-- §3.3.6: when a host resends data on a different subflow, it "MUST still
retransmit the original data on the original subflow": data sent on a subflow
stays queued for retransmission on that subflow until it acknowledges the data
or is declared failed. -/
def KeepsOriginalRetransmission (subflowAcked failed queuedOnOriginal : Bool) : Prop :=
  subflowAcked = false → failed = false → queuedOnOriginal = true

/- RFC 8684 §3.3.1, verbatim:

   Note that checksumming relies on the TCP subflow containing
   contiguous data; therefore, a TCP subflow MUST NOT use the Urgent
   Pointer to interrupt an existing mapping.  Further note, however,
   that if Urgent data is received on a subflow, it SHOULD be mapped to
   the data sequence space and delivered to the application, analogous
   to Urgent data in regular TCP.
-/
/-- §3.3.1: "a TCP subflow MUST NOT use the Urgent Pointer to interrupt an
existing mapping". A segment with URG set designates an urgent point (the
relative subflow sequence number the Urgent Pointer gives) that is not
strictly inside any finite mapping declared on the subflow. -/
def UrgentOk (declared : List Declared) (urg : Bool) (urgentPoint : Nat) : Prop :=
  urg = true → ∀ d ∈ declared, d.dataLevelLength ≠ 0 →
    ¬ (d.subflowOffset < urgentPoint ∧ urgentPoint < d.subflowOffset + d.subflowLen)

/-! ## Closing (§3.3.3, §3.4.2) -/

/- RFC 8684 §3.3.3, verbatim:

   A DATA_FIN has the same semantics and behavior as a regular TCP FIN,
   but at the connection level.  Notably, it is only DATA_ACKed once all
   data has been successfully received at the connection level.  Note,
   therefore, that a DATA_FIN is decoupled from a subflow FIN.  It is
   only permissible to combine these signals on one subflow if there is
   no data outstanding on other subflows.  Otherwise, it may be
   necessary to retransmit data on different subflows.  Essentially, a
   host MUST NOT close all functioning subflows unless it is safe to do
   so, i.e., until all outstanding data has been DATA_ACKed or until the
   segment with the DATA_FIN flag set is the only outstanding segment.
-/
/-- A segment a host has sent and not yet seen DATA_ACKed. -/
structure Outstanding where
  carriesDataFin : Bool

/- RFC 8684 §3.3.3, verbatim:

   A DATA_FIN has the same semantics and behavior as a regular TCP FIN,
   but at the connection level.  Notably, it is only DATA_ACKed once all
   data has been successfully received at the connection level.  Note,
   therefore, that a DATA_FIN is decoupled from a subflow FIN.  It is
   only permissible to combine these signals on one subflow if there is
   no data outstanding on other subflows.  Otherwise, it may be
   necessary to retransmit data on different subflows.  Essentially, a
   host MUST NOT close all functioning subflows unless it is safe to do
   so, i.e., until all outstanding data has been DATA_ACKed or until the
   segment with the DATA_FIN flag set is the only outstanding segment.
-/
/-- §3.3.3: "a host MUST NOT close all functioning subflows unless it is safe
to do so, i.e., until all outstanding data has been DATA_ACKed or until the
segment with the DATA_FIN flag set is the only outstanding segment." -/
def MayCloseAllSubflows (outstanding : List Outstanding) (closesAll : Bool) : Prop :=
  closesAll = true → outstanding = [] ∨ ∃ o, outstanding = [o] ∧ o.carriesDataFin = true

/- RFC 8684 §3.3.3, verbatim:

   A DATA_FIN has the same semantics and behavior as a regular TCP FIN,
   but at the connection level.  Notably, it is only DATA_ACKed once all
   data has been successfully received at the connection level.  Note,
   therefore, that a DATA_FIN is decoupled from a subflow FIN.  It is
   only permissible to combine these signals on one subflow if there is
   no data outstanding on other subflows.  Otherwise, it may be
   necessary to retransmit data on different subflows.  Essentially, a
   host MUST NOT close all functioning subflows unless it is safe to do
   so, i.e., until all outstanding data has been DATA_ACKed or until the
   segment with the DATA_FIN flag set is the only outstanding segment.
-/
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

/- RFC 8684 §3.3.3, verbatim:

   Once a DATA_FIN has been acknowledged, all remaining subflows MUST be
   closed with standard FIN exchanges.  Both hosts SHOULD send FINs on
   all subflows, as a courtesy, to allow middleboxes to clean up state
   even if an individual subflow has failed.  Reducing the timeouts
   (MSL) on subflows at end hosts after receiving a DATA_FIN is also
   encouraged.  In particular, any subflows where there is still
   outstanding data queued (which has been retransmitted on other
   subflows in order to get the DATA_FIN acknowledged) MAY be closed
   with a RST with an MP_TCPRST (Section 3.6) error code for "too much
   outstanding data".
-/
/-- How a host closes a subflow. -/
inductive SubflowClose where
  | fin
  | rst (opts : List MptcpOption)
  /-- Asking the peer to close it by sending REMOVE_ADDR for its address. -/
  | removeAddr

/- RFC 8684 §3.3.3, verbatim:

   Once a DATA_FIN has been acknowledged, all remaining subflows MUST be
   closed with standard FIN exchanges.  Both hosts SHOULD send FINs on
   all subflows, as a courtesy, to allow middleboxes to clean up state
   even if an individual subflow has failed.  Reducing the timeouts
   (MSL) on subflows at end hosts after receiving a DATA_FIN is also
   encouraged.  In particular, any subflows where there is still
   outstanding data queued (which has been retransmitted on other
   subflows in order to get the DATA_FIN acknowledged) MAY be closed
   with a RST with an MP_TCPRST (Section 3.6) error code for "too much
   outstanding data".
-/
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

/- RFC 8684 §3.3.3, verbatim:

   Once a DATA_FIN has been acknowledged, all remaining subflows MUST be
   closed with standard FIN exchanges.  Both hosts SHOULD send FINs on
   all subflows, as a courtesy, to allow middleboxes to clean up state
   even if an individual subflow has failed.  Reducing the timeouts
   (MSL) on subflows at end hosts after receiving a DATA_FIN is also
   encouraged.  In particular, any subflows where there is still
   outstanding data queued (which has been retransmitted on other
   subflows in order to get the DATA_FIN acknowledged) MAY be closed
   with a RST with an MP_TCPRST (Section 3.6) error code for "too much
   outstanding data".
-/
/-- §3.3.3: and they MUST all be closed. Once this host's own DATA_FIN has been
acknowledged, `plan s` (how it closes subflow s) is defined for every
remaining subflow and is one of the allowed closes. -/
def ClosesAllAfterDataFinAck (remaining : List Nat) (queued : Nat → Bool)
    (plan : Nat → Option SubflowClose) : Prop :=
  ∀ s ∈ remaining, ∃ c, plan s = some c ∧ CloseAfterDataFinOk (queued s) c

/- RFC 8684 §3.3.3, verbatim:

   A connection is considered closed once both hosts' DATA_FINs have
   been acknowledged by DATA_ACKs.
-/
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

/- RFC 8684 §3.3, verbatim:

   The "F" flag indicates "Data FIN".  If present, this means that this
   mapping covers the final data from the sender.  This is the
   connection-level equivalent of the FIN flag in single-path TCP.  A
   connection is not closed unless there has been a Data FIN exchange,
   an MP_FASTCLOSE (Section 3.5) message, or an implementation-specific
   connection-level send timeout.  The purpose of the Data FIN and the
   interactions between this flag, the subflow-level FIN flag, and the
   Data Sequence Mapping are described in Section 3.3.3.  The remaining
   reserved bits MUST be set to 0 by an implementation of this
   specification.
-/
/- RFC 8684 §3.3.3, verbatim:

   A connection is considered closed once both hosts' DATA_FINs have
   been acknowledged by DATA_ACKs.

   As specified above, a standard TCP FIN on an individual subflow only
   shuts down the subflow on which it was sent.  If all subflows have
   been closed with a FIN exchange but no DATA_FIN has been received and
   acknowledged, the MPTCP connection is treated as closed only after a
   timeout.  This implies that an implementation will have TIME_WAIT
   states at both the subflow level and the connection level (see
   Appendix D).  This permits "break-before-make" scenarios where
   connectivity is lost on all subflows before a new one can be
   re-established.
-/
/- RFC 8684 §3.5, verbatim:

   *  Upon receipt of an ACK with MP_FASTCLOSE by Host B, containing the
      valid key, Host B answers on the same subflow with a TCP RST and
      tears down all subflows also through sending TCP RST signals.
      Host B can now close the whole MPTCP connection (it transitions
      directly to CLOSED state).
-/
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

/- RFC 8684 §3.4.2, verbatim:

   A subflow that is still functioning MUST be closed with a FIN
   exchange as in regular TCP, rather than using this option.  For more
   information, see Section 3.3.3.
-/
/-- The cases in which RFC 8684 and RFC 9293 let a host reset a subflow that is still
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
  /-- RFC 9293 §3.10.5: the user's ABORT call on the subflow's TCP connection.
  In SYN-RECEIVED, ESTABLISHED, FIN-WAIT-1, FIN-WAIT-2 and CLOSE-WAIT, "Send a
  reset segment: <SEQ=SND.NXT><CTL=RST>". RFC 8684 §3.6: "A host sends a TCP
  RST in order to close a subflow or reject an attempt to open a subflow
  (MP_JOIN)." -/
  | userAbort
  /-- RFC 9293 §3.8.3 (MUST-20): "When the number of transmissions of the same
  segment reaches a threshold R2 greater than R1, close the connection." -/
  | retransmissionGiveUp
  deriving DecidableEq, Repr

/- RFC 9293 §3.10.5, verbatim:

   SYN-RECEIVED STATE

   ESTABLISHED STATE

   FIN-WAIT-1 STATE

   FIN-WAIT-2 STATE

   CLOSE-WAIT STATE

   *  Send a reset segment:

      <SEQ=SND.NXT><CTL=RST>

   *  All queued SENDs and RECEIVEs should be given "connection reset"
      notification; all segments queued for transmission (except for the
      RST formed above) or retransmission should be flushed.  Delete the
      TCB, enter CLOSED state, and return.
-/
/- RFC 9293 §3.8.3, verbatim:

   Excessive retransmission of the same segment by a TCP endpoint
   indicates some failure of the remote host or the internetwork path.
   This failure may be of short or long duration.  The following
   procedure MUST be used to handle excessive retransmissions of data
   segments (MUST-20):

   (c)  When the number of transmissions of the same segment reaches a
        threshold R2 greater than R1, close the connection.
-/

/- RFC 8684 §3.2, verbatim:

   If the token is accepted at Host B but the HMAC returned to Host A
   does not match the one expected, Host A MUST close the subflow with a
   TCP RST.  In this and all subsequent cases of sending a RST as
   described in this section, the sender SHOULD send an MP_TCPRST option
   (Section 3.6) on this RST packet with the reason code for an "MPTCP-
   specific error".
-/
/- RFC 8684 §3.3.3, verbatim:

   Once a DATA_FIN has been acknowledged, all remaining subflows MUST be
   closed with standard FIN exchanges.  Both hosts SHOULD send FINs on
   all subflows, as a courtesy, to allow middleboxes to clean up state
   even if an individual subflow has failed.  Reducing the timeouts
   (MSL) on subflows at end hosts after receiving a DATA_FIN is also
   encouraged.  In particular, any subflows where there is still
   outstanding data queued (which has been retransmitted on other
   subflows in order to get the DATA_FIN acknowledged) MAY be closed
   with a RST with an MP_TCPRST (Section 3.6) error code for "too much
   outstanding data".
-/
/- RFC 8684 §3.3.6, verbatim:

   If multiple retransmissions that indicate that a subflow is
   performing badly are triggered, this MAY lead to a host resetting the
   subflow with a RST.  However, additional research is required to
   understand the heuristics of how and when to reset underperforming
   subflows.  For example, a highly asymmetric path may be misdiagnosed
   as underperforming.  A RST for this purpose SHOULD be accompanied by
   an "Unacceptable performance" MP_TCPRST option (Section 3.6).
-/
/- RFC 8684 §3.6, verbatim:

   *  Lack of resources (code 0x02).  This code indicates that the
      sending host does not have enough resources to support the
      terminated subflow.
-/
/- RFC 8684 §3.7, verbatim:

   *  If, however, an ACK is received for data (not just for the SYN)
      without a DSS option containing a Data ACK, the sender determines
      that the path is not MPTCP capable.  In the case of this occurring
      on an additional subflow (i.e., one started with MP_JOIN), the
      host MUST close the subflow with a RST, which SHOULD contain an
      MP_TCPRST option (Section 3.6) with a "Middlebox interference"
      reason code.
-/
/-- The MP_TCPRST reason code the RFC names for a cause, where it names one.
RFC 8684 §3.3.3: “an MP_TCPRST (Section 3.6) error code for "too much
outstanding data"”. RFC 8684 §3.3.6: “A RST for this purpose SHOULD be
accompanied by an "Unacceptable performance" MP_TCPRST option”. RFC 8684 §3.6:
"Lack of resources". RFC 8684 §3.3: “the reason code for an "MPTCP-
specific error"”. RFC 8684 §3.7: “a "Middlebox interference" reason code”, for
an ACK without a Data ACK and for a subflow with no mapping. §3.3.2, §3.5 and §3.7's checksum failure (a RST with
MP_FAIL) name none, and so do RFC 9293's ABORT call and R2 give-up. -/
def RstCause.reason? : RstCause → Option TcpRstReason
  | .outstandingAfterDataFin => some .tooMuchOutstandingData
  | .blockingRetransmissions => none
  | .underperforming => some .unacceptablePerformance
  | .lackOfResources => some .lackOfResources
  | .fastClose => none
  | .checksumPresence => some .mptcpSpecific
  | .checksumFailure => none
  | .ackWithoutDataAck => some .middleboxInterference
  | .noMapping => some .middleboxInterference
  | .userAbort => none
  | .retransmissionGiveUp => none

/- RFC 8684 §3.4.2, verbatim:

   A subflow that is still functioning MUST be closed with a FIN
   exchange as in regular TCP, rather than using this option.  For more
   information, see Section 3.3.3.
-/
/-- §3.4.2: "A subflow that is still functioning MUST be closed with a FIN
exchange as in regular TCP, rather than using this option. For more
information, see Section 3.3.3." A functioning subflow is closed with a FIN;
it is never closed through REMOVE_ADDR; a RST is allowed only in one of the
cases the RFC names (`RstCause`), and it carries the reason code the RFC
names for that case (`RstCause.reason?`, `RstReasonOk`). `causes` are the
cases that hold for the subflow when the host closes it. A subflow that no
longer functions (failed MP_JOIN handshake, declared failed after the
retransmission bound or an ICMP error, §3.3.6) is not restricted by this
rule. -/
def CloseFunctioningOk (functioning : Bool) (causes : List RstCause) (fallenBack : Bool) :
    SubflowClose → Prop
  | .fin => True
  | .rst opts => functioning = true →
      ∃ c ∈ causes, ∀ reason, c.reason? = some reason → RstReasonOk fallenBack reason opts
  | .removeAddr => functioning = false

/- RFC 8684 §3.4.2, verbatim:

   For security purposes, if a host receives a REMOVE_ADDR option, it
   must ensure that the affected path or paths are no longer in use
   before it instigates closure.  The receipt of REMOVE_ADDR SHOULD
   first trigger the sending of a TCP keepalive [RFC1122] on the path,
   and if a response is received, the path SHOULD NOT be removed.  If
   the path is found to still be alive, the receiving host SHOULD no
   longer use the specified address for future connections, but it is
   the responsibility of the host that sent the REMOVE_ADDR to shut down
   the subflow.  Before the address is removed, the requesting host MAY
   also use MP_PRIO (Section 3.3.8) to request that a path no longer be
   used.  Typical TCP validity tests on the subflow (e.g., ensuring that
   sequence and ACK numbers are correct) MUST also be undertaken.  An
   implementation can use indications of these test failures as part of
   intrusion detection or error logging.
-/
/-- §3.4.2: "if a host receives a REMOVE_ADDR option, it must ensure that the
affected path or paths are no longer in use before it instigates closure". -/
def RemoveAddrCloseOk (pathInUse closes : Bool) : Prop :=
  closes = true → pathInUse = false

/-! ## TCP validity checks (§3, §3.4.1, §3.4.2)

RFC 8684 §3: "standard TCP validity checks (such as ensuring that the sequence
number and acknowledgment number are within the window) MUST be undertaken
before processing any MPTCP signals, as described in [RFC5961]". RFC 8684
§3.4.1 repeats it for ADD_ADDR ("the receiver MUST undertake standard TCP validity checks, e.g., per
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

/- RFC 9293 §3.10.7.4, verbatim:

         o  There are four cases for the acceptability test for an
            incoming segment:
-/
/-- RFC 9293 §3.10.7.4 (RFC 793 §3.3): the four acceptability cases. -/
def seqAcceptable (v : TcpView) (s : TcpSegment) : Bool :=
  if s.segLen = 0 then
    if v.rcvWnd = 0 then s.seq == v.rcvNxt else inWin32 v.rcvNxt v.rcvWnd s.seq.toNat
  else if v.rcvWnd = 0 then false
  else inWin32 v.rcvNxt v.rcvWnd s.seq.toNat ||
    inWin32 v.rcvNxt v.rcvWnd (s.seq.toNat + s.segLen - 1)

/- RFC 9293 §3.10.7.3, verbatim:

         o  If SND.UNA < SEG.ACK =< SND.NXT, then the ACK is acceptable.
            Some deployed TCP code has used the check SEG.ACK == SND.NXT
            (using "==" rather than "=<"), but this is not appropriate
            when the stack is capable of sending data on the SYN because
            the TCP peer may not accept and acknowledge all of the data
            on the SYN.
-/
/- RFC 9293 §3.10.7.4, verbatim:

         o  If the RCV.WND is zero, no segments will be acceptable, but
            special allowance should be made to accept valid ACKs, URGs,
            and RSTs.
-/
/- RFC 9293 §3.4, verbatim:

   Note that when the receive window is zero no segments should be
   acceptable except ACK segments.  Thus, it is possible for a TCP
   implementation to maintain a zero receive window while transmitting
   data and receiving ACKs.  A TCP receiver MUST process the RST and URG
   fields of all incoming segments, even when the receive window is zero
   (MUST-66).
-/
/-- RFC 9293 §3.10.7.4: at a zero receive window, "special allowance should be
made to accept valid ACKs, URGs, and RSTs". RFC 9293 §3.4: "A TCP receiver
MUST process the RST and URG fields of all incoming segments, even when the
receive window is zero (MUST-66)". A segment without SYN that starts at RCV.NXT carries those
fields even when its data does not fit the zero window: TCP processes its ACK
and URG and drops the data, as `TcpProtoSpec.ActionOk` reads it, so its MPTCP
options pass the TCP checks too (§3 of RFC 8684: the checks come before the
signals, they do not drop what TCP processes). A RST is checked on its own
(`tcpValid`). -/
def zeroWindowAllowed (v : TcpView) (s : TcpSegment) : Bool :=
  v.rcvWnd == 0 && s.seq == v.rcvNxt && !s.flags.syn

/-- RFC 9293: SND.UNA < SEG.ACK =< SND.NXT. -/
def ackNew (v : TcpView) (s : TcpSegment) : Bool :=
  let d := (s.ackNum.toNat + 2 ^ 32 - v.sndUna.toNat) % 2 ^ 32
  0 < d && d ≤ (v.sndNxt.toNat + 2 ^ 32 - v.sndUna.toNat) % 2 ^ 32

/- RFC 5961 §5.2, verbatim:

   All TCP stacks MAY implement the following mitigation.  TCP stacks
   that implement this mitigation MUST add an additional input check to
   any incoming segment.  The ACK value is considered acceptable only if
   it is in the range of ((SND.UNA - MAX.SND.WND) <= SEG.ACK <=
   SND.NXT).  All incoming segments whose ACK value doesn't satisfy the
   above condition MUST be discarded and an ACK sent back.  It needs to
   be noted that RFC 793 on page 72 (fifth check) says: "If the ACK is a
   duplicate (SEG.ACK < SND.UNA), it can be ignored.  If the ACK
   acknowledges something not yet sent (SEG.ACK > SND.NXT) then send an
   ACK, drop the segment, and return".  The "ignored" above implies that
   the processing of the incoming data segment continues, which means
   the ACK value is treated as acceptable.  This mitigation makes the
   ACK check more stringent since any ACK < SND.UNA wouldn't be
   accepted, instead only ACKs that are in the range ((SND.UNA -
   MAX.SND.WND) <= SEG.ACK <= SND.NXT) get through.
-/
/-- RFC 5961 §5.2: (SND.UNA − MAX.SND.WND) =< SEG.ACK =< SND.NXT. -/
def ackAcceptable (v : TcpView) (s : TcpSegment) : Bool :=
  let lo := (v.sndUna.toNat + 2 ^ 32 - v.maxSndWnd % 2 ^ 32) % 2 ^ 32
  (s.ackNum.toNat + 2 ^ 32 - lo) % 2 ^ 32 ≤ (v.sndNxt.toNat + 2 ^ 32 - lo) % 2 ^ 32

/- RFC 8684 §3, verbatim:

   Furthermore, standard TCP validity checks (such as ensuring that the
   sequence number and acknowledgment number are within the window) MUST
   be undertaken before processing any MPTCP signals, as described in
   [RFC5961], and initial subflow sequence numbers SHOULD be generated
   according to the recommendations in [RFC6528].
-/
/- RFC 5961 §3.2, verbatim:

   2) If the RST bit is set and the sequence number exactly matches the
      next expected sequence number (RCV.NXT), then TCP MUST reset the
      connection.
-/
/-- Whether a segment passes the TCP checks in the subflow's state.

* LISTEN: a SYN without ACK or RST (RFC 9293 §3.10.7.2).
* SYN-SENT: an ACK must acknowledge the SYN, a RST is acceptable only with
  such an ACK (RFC 9293 §3.10.7.3, RFC 5961 §3.2), and the segment carries SYN
  or RST.
* SYN-RECEIVED and synchronized: a RST must have SEG.SEQ = RCV.NXT exactly
  (RFC 5961 §3.2); a SYN is never acceptable (RFC 5961 §4.2, challenge ACK);
  otherwise the segment is acceptable (at a zero window, one that starts at
  RCV.NXT, `zeroWindowAllowed`), carries ACK, and the ACK is acceptable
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
    else (seqAcceptable v s || zeroWindowAllowed v s) && s.flags.ack && ackNew v s
  | .synchronized =>
    if s.flags.rst then s.seq == v.rcvNxt
    else if s.flags.syn then false
    else (seqAcceptable v s || zeroWindowAllowed v s) && s.flags.ack && ackAcceptable v s

/- RFC 8684 §3, verbatim:

   Furthermore, standard TCP validity checks (such as ensuring that the
   sequence number and acknowledgment number are within the window) MUST
   be undertaken before processing any MPTCP signals, as described in
   [RFC5961], and initial subflow sequence numbers SHOULD be generated
   according to the recommendations in [RFC6528].
-/
/- RFC 8684 §3.4.1, verbatim:

   The ADD_ADDR MPTCP option announces additional addresses (and,
   optionally, ports) on which a host can be reached (Figure 12).  This
   option can be used at any time during a connection, depending on when
   the sender wishes to enable multiple paths and/or when paths become
   available.  As with all MPTCP signals, the receiver MUST undertake
   standard TCP validity checks, e.g., per [RFC5961], before acting
   upon it.
-/
/- RFC 8684 §3.4.2, verbatim:

   For security purposes, if a host receives a REMOVE_ADDR option, it
   must ensure that the affected path or paths are no longer in use
   before it instigates closure.  The receipt of REMOVE_ADDR SHOULD
   first trigger the sending of a TCP keepalive [RFC1122] on the path,
   and if a response is received, the path SHOULD NOT be removed.  If
   the path is found to still be alive, the receiving host SHOULD no
   longer use the specified address for future connections, but it is
   the responsibility of the host that sent the REMOVE_ADDR to shut down
   the subflow.  Before the address is removed, the requesting host MAY
   also use MP_PRIO (Section 3.3.8) to request that a path no longer be
   used.  Typical TCP validity tests on the subflow (e.g., ensuring that
   sequence and ACK numbers are correct) MUST also be undertaken.  An
   implementation can use indications of these test failures as part of
   intrusion detection or error logging.
-/
/-- §3, §3.4.1, §3.4.2: a host acts on the MPTCP options of a segment only if
the segment passes the TCP checks. -/
def ProcessSignalsOk (v : TcpView) (s : TcpSegment) (processed : Bool) : Prop :=
  processed = true → tcpValid v s = true

/- RFC 8684 §2.7, verbatim:

   *  To address the threats identified in [RFC6181], the following
      steps are taken: keys are sent in the clear in the MP_CAPABLE
      messages; MP_JOIN messages are secured with HMAC-SHA256 ([RFC2104]
      using the algorithm in [RFC6234]) using those keys; and standard
      TCP validity checks are made on the other messages (ensuring that
      sequence numbers are in-window [RFC5961]).  Residual threats to
      MPTCP v0 were identified in [RFC7430], and those affecting the
      protocol (i.e., modifications to ADD_ADDR) have been incorporated
      in this document.  Further discussion of security can be found in
      Section 5.
-/
/- RFC 8684 §3, verbatim:

   Furthermore, standard TCP validity checks (such as ensuring that the
   sequence number and acknowledgment number are within the window) MUST
   be undertaken before processing any MPTCP signals, as described in
   [RFC5961], and initial subflow sequence numbers SHOULD be generated
   according to the recommendations in [RFC6528].
-/
/-- RFC 8684 §3: the "standard TCP validity checks" are TCP's own (RFC 9293 §3.10.7
with RFC 5961, and RFC 7323's PAWS and missing-TSopt checks where timestamps
are in use), as the TCP specification states them: the action TCP takes on
an arriving segment (`TcpProtoSpec.RxDecision.action`, allowed by
`TcpProtoSpec.ActionOk`). TCP has taken the segment when it processes it
(its ACK, URG, data and FIN), resets the connection by it, returns a passive
SYN-RECEIVED to LISTEN by it, or reopens TIME-WAIT with it. Every other
action drops the segment, with or without an ACK or RST in reply. -/
def TcpTook (d : TcpProtoSpec.RxDecision) : Bool :=
  match d.action with
  | .process | .reset | .toListen | .reopen => true
  | .dropSilent | .replyAck | .replyRst | .rstClose => false

/- RFC 8684 §2.7, verbatim:

   *  To address the threats identified in [RFC6181], the following
      steps are taken: keys are sent in the clear in the MP_CAPABLE
      messages; MP_JOIN messages are secured with HMAC-SHA256 ([RFC2104]
      using the algorithm in [RFC6234]) using those keys; and standard
      TCP validity checks are made on the other messages (ensuring that
      sequence numbers are in-window [RFC5961]).  Residual threats to
      MPTCP v0 were identified in [RFC7430], and those affecting the
      protocol (i.e., modifications to ADD_ADDR) have been incorporated
      in this document.  Further discussion of security can be found in
      Section 5.
-/
/- RFC 8684 §3, verbatim:

   Furthermore, standard TCP validity checks (such as ensuring that the
   sequence number and acknowledgment number are within the window) MUST
   be undertaken before processing any MPTCP signals, as described in
   [RFC5961], and initial subflow sequence numbers SHOULD be generated
   according to the recommendations in [RFC6528].
-/
/- RFC 8684 §3.4.1, verbatim:

   The ADD_ADDR MPTCP option announces additional addresses (and,
   optionally, ports) on which a host can be reached (Figure 12).  This
   option can be used at any time during a connection, depending on when
   the sender wishes to enable multiple paths and/or when paths become
   available.  As with all MPTCP signals, the receiver MUST undertake
   standard TCP validity checks, e.g., per [RFC5961], before acting
   upon it.
-/
/- RFC 8684 §3.4.2, verbatim:

   For security purposes, if a host receives a REMOVE_ADDR option, it
   must ensure that the affected path or paths are no longer in use
   before it instigates closure.  The receipt of REMOVE_ADDR SHOULD
   first trigger the sending of a TCP keepalive [RFC1122] on the path,
   and if a response is received, the path SHOULD NOT be removed.  If
   the path is found to still be alive, the receiving host SHOULD no
   longer use the specified address for future connections, but it is
   the responsibility of the host that sent the REMOVE_ADDR to shut down
   the subflow.  Before the address is removed, the requesting host MAY
   also use MP_PRIO (Section 3.3.8) to request that a path no longer be
   used.  Typical TCP validity tests on the subflow (e.g., ensuring that
   sequence and ACK numbers are correct) MUST also be undertaken.  An
   implementation can use indications of these test failures as part of
   intrusion detection or error logging.
-/
/-- §3, §3.4.1, §3.4.2: a host acts on the MPTCP options of a segment only if
TCP took the segment (`TcpTook`): "standard TCP validity checks ... MUST be
undertaken before processing any MPTCP signals". `d` is TCP's decision for
the segment. -/
def ProcessSignalsAfterTcpOk (d : TcpProtoSpec.RxDecision) (processed : Bool) : Prop :=
  processed = true → TcpTook d = true

/- RFC 8684 §3, verbatim:

   The remaining options, however, are signals that do not need to be on
   a specific packet, such as those for signaling additional addresses.
   While an implementation may desire to send MPTCP options as soon as
   possible, it may not be possible to combine all desired options (both
   those for MPTCP and for regular TCP, such as SACK (selective
   acknowledgment) [RFC2018]) on a single packet.  Therefore, an
   implementation may choose to send duplicate ACKs containing the
   additional signaling information.  This changes the semantics of a
   duplicate ACK; these are usually only sent as a signal of a lost
   segment [RFC5681] in regular TCP.  Therefore, an MPTCP implementation
   receiving a duplicate ACK that contains an MPTCP option MUST NOT
   treat it as a signal of congestion.  Additionally, an MPTCP
   implementation SHOULD NOT send more than two duplicate ACKs in a row
   for the purposes of sending MPTCP options alone, in order to ensure
   that no middleboxes misinterpret this as a sign of congestion.
-/
/- RFC 8684 §3.4.1, verbatim:

   During normal MPTCP operation, it is unlikely that there will be
   sufficient TCP option space for ADD_ADDR to be included along with
   those for data sequence numbering (Section 3.3.1).  Therefore, it is
   expected that an MPTCP implementation will send the ADD_ADDR option
   on separate ACKs.  As discussed earlier, however, an MPTCP
   implementation MUST NOT treat duplicate ACKs with any MPTCP option,
   with the exception of the DSS option, as indications of congestion
   [RFC5681], and an MPTCP implementation SHOULD NOT send more than two
   duplicate ACKs in a row for signaling purposes.
-/
/- RFC 8684 Appendix A, verbatim:

   The ADD_ADDR option can be between 16 and 30 bytes, depending on
   (1) whether IPv4 or IPv6 is used and (2) whether or not the port
   number is present.  It is unlikely that such signaling would fit in a
   data packet (although if there is space, it is fine to include it).
   It is recommended that duplicate ACKs not be used with any other
   payload or options, in order to transmit these rare signals.  Note
   that this is the reason for mandating that duplicate ACKs with MPTCP
   options not be taken as a signal of congestion.
-/
/-- RFC 8684 §3: "an MPTCP implementation receiving a duplicate ACK that contains
an MPTCP option MUST NOT treat it as a signal of congestion". RFC 8684 §3.4.1:
"an MPTCP implementation MUST NOT treat duplicate ACKs with any MPTCP option,
with the exception of the DSS option, as indications of congestion". `isDupAck` is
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

/- RFC 8684 §3, verbatim:

   The remaining options, however, are signals that do not need to be on
   a specific packet, such as those for signaling additional addresses.
   While an implementation may desire to send MPTCP options as soon as
   possible, it may not be possible to combine all desired options (both
   those for MPTCP and for regular TCP, such as SACK (selective
   acknowledgment) [RFC2018]) on a single packet.  Therefore, an
   implementation may choose to send duplicate ACKs containing the
   additional signaling information.  This changes the semantics of a
   duplicate ACK; these are usually only sent as a signal of a lost
   segment [RFC5681] in regular TCP.  Therefore, an MPTCP implementation
   receiving a duplicate ACK that contains an MPTCP option MUST NOT
   treat it as a signal of congestion.  Additionally, an MPTCP
   implementation SHOULD NOT send more than two duplicate ACKs in a row
   for the purposes of sending MPTCP options alone, in order to ensure
   that no middleboxes misinterpret this as a sign of congestion.
-/
/- RFC 8684 §3.4.1, verbatim:

   During normal MPTCP operation, it is unlikely that there will be
   sufficient TCP option space for ADD_ADDR to be included along with
   those for data sequence numbering (Section 3.3.1).  Therefore, it is
   expected that an MPTCP implementation will send the ADD_ADDR option
   on separate ACKs.  As discussed earlier, however, an MPTCP
   implementation MUST NOT treat duplicate ACKs with any MPTCP option,
   with the exception of the DSS option, as indications of congestion
   [RFC5681], and an MPTCP implementation SHOULD NOT send more than two
   duplicate ACKs in a row for signaling purposes.
-/
/-- RFC 8684 §3: "an MPTCP implementation SHOULD NOT send more than two duplicate
ACKs in a row for the purposes of sending MPTCP options alone, in order to
ensure that no middleboxes misinterpret this as a sign of congestion". RFC 8684
§3.4.1 repeats it "for signaling purposes". `run` is the segments a host sends on a
subflow, in order; an entry is true when the segment is a duplicate ACK
(RFC 5681 §2) sent only to carry MPTCP signaling options. No three in a row
are. The handshake ACKs of §3.1 and §3.2 and the retransmitted MP_FASTCLOSE
of §3.5 are sent under their own rules and are not such segments. -/
def SignalDupAcksOk (run : List Bool) : Prop :=
  ∀ i, run[i]? = some true → run[i + 1]? = some true → run[i + 2]? ≠ some true

/-! ## ADD_ADDR, REMOVE_ADDR and Address IDs (§3.2, §3.4) -/

/- RFC 8684 §3.4.1, verbatim:

   The Truncated HMAC parameter present in this option is the rightmost
   64 bits of an HMAC, negotiated and calculated in the same way as for
   MP_JOIN as described in Section 3.2.  For this specification of
   MPTCP, as there is only one hash algorithm option specified, this
   will be HMAC as defined in [RFC2104], using the SHA-256 hash
   algorithm [RFC6234].  In the same way as for MP_JOIN, the key for the
   HMAC algorithm, in the case of the message transmitted by Host A,
   will be Key-A followed by Key-B, and in the case of Host B, Key-B
   followed by Key-A.  These are the keys that were exchanged in the
   original MP_CAPABLE handshake.  The message for the HMAC is the
   Address ID, IP address, and port that precede the HMAC in the
   ADD_ADDR option.  If the port is not present in the ADD_ADDR option,
   the HMAC message will nevertheless include 2 octets of value zero.
   The rationale for the HMAC is to prevent unauthorized entities from
   injecting ADD_ADDR signals in an attempt to hijack a connection.
   Note that, additionally, the presence of this HMAC prevents the
   address from being changed in flight unless the key is known by an
   intermediary.  If a host receives an ADD_ADDR option for which it
   cannot validate the HMAC, it SHOULD silently ignore the option.
-/
/-- §3.4.1: a fresh ADD_ADDR (E = 0) carries the correct truncated HMAC. -/
def addAddrSenderOk (senderKey receiverKey : UInt64) (a : AddAddr) : Prop :=
  a.echo = false → a.truncHmac = some (addAddrHmac senderKey receiverKey a.addrId a.addr a.port)

/- RFC 8684 §3.4.1, verbatim:

   The "E" flag exists to provide reliability for this option.  Because
   this option will often be sent on pure ACKs, there is no guarantee of
   reliability.  Therefore, a receiver receiving a fresh ADD_ADDR option
   (where E=0) will send the same option back to the sender, but not
   including the HMAC and with E=1, to indicate receipt.  According to
   local policy, the lack of this type of "echo" can indicate to the
   initial ADD_ADDR sender that the ADD_ADDR needs to be retransmitted.
-/
/-- §3.4.1: a receiver of a fresh ADD_ADDR echoes the same option back with
E = 1 and no HMAC. -/
def addAddrEcho (a : AddAddr) : AddAddr := { a with echo := true, truncHmac := none }

/- RFC 8684 §3.4.1, verbatim:

   All Address IDs learned via either MP_JOIN or ADD_ADDR SHOULD be
   stored by the receiver in a data structure that gathers all the
   Address-ID-to-address mappings for a connection (identified by a
   token pair).  In this way, there is a stored mapping between the
   Address ID, observed source address, and token pair for future
   processing of control information for a connection.  Note that an
   implementation MAY discard incoming address advertisements at will --
   for example, to avoid updating mapping state or because advertised
   addresses are of no use to it (for example, IPv6 addresses when it
   has IPv4 only).  Therefore, a host MUST treat address advertisements
   as soft state, and it MAY choose to refresh advertisements
   periodically.  Note also that an implementation MAY choose to cache
   these address advertisements even if they are not currently relevant
   but may be relevant in the future, such as IPv4 addresses when IPv6
   connectivity is available but IPv4 is awaiting DHCP.
-/
/-- §3.4.1: what a receiver does with an ADD_ADDR. -/
inductive AddAddrAction where
  | ignore
  | acceptAndEcho (echo : AddAddr)
  deriving Repr

/- RFC 8684 §3.4.1, verbatim:

   All Address IDs learned via either MP_JOIN or ADD_ADDR SHOULD be
   stored by the receiver in a data structure that gathers all the
   Address-ID-to-address mappings for a connection (identified by a
   token pair).  In this way, there is a stored mapping between the
   Address ID, observed source address, and token pair for future
   processing of control information for a connection.  Note that an
   implementation MAY discard incoming address advertisements at will --
   for example, to avoid updating mapping state or because advertised
   addresses are of no use to it (for example, IPv6 addresses when it
   has IPv4 only).  Therefore, a host MUST treat address advertisements
   as soft state, and it MAY choose to refresh advertisements
   periodically.  Note also that an implementation MAY choose to cache
   these address advertisements even if they are not currently relevant
   but may be relevant in the future, such as IPv4 addresses when IPv6
   connectivity is available but IPv4 is awaiting DHCP.

   The Truncated HMAC parameter present in this option is the rightmost
   64 bits of an HMAC, negotiated and calculated in the same way as for
   MP_JOIN as described in Section 3.2.  For this specification of
   MPTCP, as there is only one hash algorithm option specified, this
   will be HMAC as defined in [RFC2104], using the SHA-256 hash
   algorithm [RFC6234].  In the same way as for MP_JOIN, the key for the
   HMAC algorithm, in the case of the message transmitted by Host A,
   will be Key-A followed by Key-B, and in the case of Host B, Key-B
   followed by Key-A.  These are the keys that were exchanged in the
   original MP_CAPABLE handshake.  The message for the HMAC is the
   Address ID, IP address, and port that precede the HMAC in the
   ADD_ADDR option.  If the port is not present in the ADD_ADDR option,
   the HMAC message will nevertheless include 2 octets of value zero.
   The rationale for the HMAC is to prevent unauthorized entities from
   injecting ADD_ADDR signals in an attempt to hijack a connection.
   Note that, additionally, the presence of this HMAC prevents the
   address from being changed in flight unless the key is known by an
   intermediary.  If a host receives an ADD_ADDR option for which it
   cannot validate the HMAC, it SHOULD silently ignore the option.

   The "E" flag exists to provide reliability for this option.  Because
   this option will often be sent on pure ACKs, there is no guarantee of
   reliability.  Therefore, a receiver receiving a fresh ADD_ADDR option
   (where E=0) will send the same option back to the sender, but not
   including the HMAC and with E=1, to indicate receipt.  According to
   local policy, the lack of this type of "echo" can indicate to the
   initial ADD_ADDR sender that the ADD_ADDR needs to be retransmitted.
-/
/-- §3.4.1: "an implementation MAY discard incoming address advertisements at
will", so ignoring is always allowed. A host that accepts a fresh ADD_ADDR
"will send the same option back to the sender, but not including the HMAC and
with E=1". "If a host receives an ADD_ADDR option for which it cannot validate
the HMAC, it SHOULD silently ignore the option": "The rationale for the HMAC
is to prevent unauthorized entities from injecting ADD_ADDR signals in an
attempt to hijack a connection", and the RFC names no case for accepting an
unauthenticated one. So a host accepts and echoes only an ADD_ADDR whose HMAC
is the one its sender computes (`addAddrSenderOk`): the peer's key first,
then this host's. The TCP checks come first (`ProcessSignalsOk`). -/
def AddAddrReceive (peerKey ownKey : UInt64) (a : AddAddr) (act : AddAddrAction) : Prop :=
  match act with
  | .ignore => True
  | .acceptAndEcho e =>
    a.echo = false ∧
      a.truncHmac = some (addAddrHmac peerKey ownKey a.addrId a.addr a.port) ∧
      e = addAddrEcho a

/- RFC 8684 §3.4.1, verbatim:

   Every address has an Address ID that can be used for uniquely
   identifying the address within a connection for address removal.  The
   Address ID is also used to identify MP_JOIN options (see Section 3.2)
   relating to the same address, even when address translators are in
   use.  The Address ID MUST uniquely identify the address for the
   sender of the option (within the scope of the connection); the
   mechanism for allocating such IDs is implementation specific.
-/
/-- A host's own Address IDs and the addresses they stand for. -/
abbrev AddrTable := List (UInt8 × IpAddr)

/- RFC 8684 §3.2, verbatim:

   The Address IDs of the subflow used in the initial SYN exchange of
   the first subflow in the connection are implicit and have the value
   zero.  A host MUST store the mappings between Address IDs and
   addresses both for itself and the remote host.  An implementation
   will also need to know which local and remote Address IDs are
   associated with which established subflows, for when addresses are
   removed from a local or remote host.
-/
/-- §3.2: "The Address IDs of the subflow used in the initial SYN exchange of
the first subflow in the connection are implicit and have the value zero."
A host's table starts with ID 0 for its address on the first subflow. -/
def initialAddrTable (firstSubflowAddr : IpAddr) : AddrTable := [(0, firstSubflowAddr)]

/- RFC 8684 §3.2, verbatim:

   The MP_JOIN option includes an "Address ID".  This is an identifier
   generated by the sender of the option, used to identify the source
   address of this packet, even if the IP header has been changed in
   transit by a middlebox.  The numeric value of this field is generated
   by the sender and must map uniquely to a source IP address for the
   sending host.  The Address ID allows address removal (Section 3.4.2)
   without needing to know what the source address at the receiver is,
   thus allowing address removal through NATs.  The Address ID also
   allows correlation between new subflow setup attempts and address
   signaling (Section 3.4.1), to prevent setting up duplicate subflows
   on the same path, if an MP_JOIN and ADD_ADDR are sent at the same
   time.
-/
/- RFC 8684 §3.4.1, verbatim:

   Every address has an Address ID that can be used for uniquely
   identifying the address within a connection for address removal.  The
   Address ID is also used to identify MP_JOIN options (see Section 3.2)
   relating to the same address, even when address translators are in
   use.  The Address ID MUST uniquely identify the address for the
   sender of the option (within the scope of the connection); the
   mechanism for allocating such IDs is implementation specific.
-/
/-- §3.2: an MP_JOIN Address ID "must map uniquely to a source IP address for
the sending host"; §3.4.1: "The Address ID MUST uniquely identify the address
for the sender of the option (within the scope of the connection)", one ID
space for MP_JOIN and ADD_ADDR. An ID already in the table MUST stand for the
same address. -/
def addrIdOk (t : AddrTable) (addrId : UInt8) (addr : IpAddr) : Prop :=
  ∀ a, (addrId, a) ∈ t → a = addr

/- RFC 8684 §3.2, verbatim:

   The MP_JOIN option includes an "Address ID".  This is an identifier
   generated by the sender of the option, used to identify the source
   address of this packet, even if the IP header has been changed in
   transit by a middlebox.  The numeric value of this field is generated
   by the sender and must map uniquely to a source IP address for the
   sending host.  The Address ID allows address removal (Section 3.4.2)
   without needing to know what the source address at the receiver is,
   thus allowing address removal through NATs.  The Address ID also
   allows correlation between new subflow setup attempts and address
   signaling (Section 3.4.1), to prevent setting up duplicate subflows
   on the same path, if an MP_JOIN and ADD_ADDR are sent at the same
   time.
-/
/-- §3.2: the Address ID in an MP_JOIN SYN or SYN/ACK sent from source address
`src`. -/
def joinAddrIdOk (t : AddrTable) (src : IpAddr) : MptcpOption → Prop
  | .joinSyn _ aid _ _ | .joinSynAck _ aid _ _ => addrIdOk t aid src
  | _ => True

/- RFC 8684 §3.4.1, verbatim:

   A host can therefore send an ADD_ADDR message with an already-
   assigned Address ID, but the address MUST be the same as the address
   previously assigned to this Address ID.  A new ADD_ADDR may have the
   same port number or a different port number.  If the port number is
   different, the receiving host SHOULD try to set up a new subflow to
   this new address/port combination.

   A host wishing to replace an existing Address ID MUST first remove
   the existing one (Section 3.4.2).
-/
/-- §3.4.1: "A host can therefore send an ADD_ADDR message with an
already-assigned Address ID, but the address MUST be the same as the address
previously assigned to this Address ID" (the port may differ). "A host wishing
to replace an existing Address ID MUST first remove the existing one": the
table drops an ID only through REMOVE_ADDR (`AddrTable.after`). An echo
(E = 1) carries the peer's ID, not the sender's. -/
def addAddrIdOk (t : AddrTable) (a : AddAddr) : Prop :=
  a.echo = false → addrIdOk t a.addrId a.addr

/- RFC 8684 §3.4.1, verbatim:

   A host wishing to replace an existing Address ID MUST first remove
   the existing one (Section 3.4.2).
-/
/-- The sender's table after it sends an option: an MP_JOIN SYN or SYN/ACK
from `src` and a fresh ADD_ADDR assign their ID; a REMOVE_ADDR removes its
IDs. -/
def AddrTable.after (t : AddrTable) (src : IpAddr) : MptcpOption → AddrTable
  | .joinSyn _ aid _ _ | .joinSynAck _ aid _ _ => (aid, src) :: t
  | .addAddr a => if a.echo then t else (a.addrId, a.addr) :: t
  | .removeAddr ids => t.filter fun e => e.1 ∉ ids
  | _ => t

/- RFC 8684 §3.2, verbatim:

   The MP_JOIN option includes an "Address ID".  This is an identifier
   generated by the sender of the option, used to identify the source
   address of this packet, even if the IP header has been changed in
   transit by a middlebox.  The numeric value of this field is generated
   by the sender and must map uniquely to a source IP address for the
   sending host.  The Address ID allows address removal (Section 3.4.2)
   without needing to know what the source address at the receiver is,
   thus allowing address removal through NATs.  The Address ID also
   allows correlation between new subflow setup attempts and address
   signaling (Section 3.4.1), to prevent setting up duplicate subflows
   on the same path, if an MP_JOIN and ADD_ADDR are sent at the same
   time.

   The Address IDs of the subflow used in the initial SYN exchange of
   the first subflow in the connection are implicit and have the value
   zero.  A host MUST store the mappings between Address IDs and
   addresses both for itself and the remote host.  An implementation
   will also need to know which local and remote Address IDs are
   associated with which established subflows, for when addresses are
   removed from a local or remote host.
-/
/- RFC 8684 §3.4.1, verbatim:

   All Address IDs learned via either MP_JOIN or ADD_ADDR SHOULD be
   stored by the receiver in a data structure that gathers all the
   Address-ID-to-address mappings for a connection (identified by a
   token pair).  In this way, there is a stored mapping between the
   Address ID, observed source address, and token pair for future
   processing of control information for a connection.  Note that an
   implementation MAY discard incoming address advertisements at will --
   for example, to avoid updating mapping state or because advertised
   addresses are of no use to it (for example, IPv6 addresses when it
   has IPv4 only).  Therefore, a host MUST treat address advertisements
   as soft state, and it MAY choose to refresh advertisements
   periodically.  Note also that an implementation MAY choose to cache
   these address advertisements even if they are not currently relevant
   but may be relevant in the future, such as IPv4 addresses when IPv6
   connectivity is available but IPv4 is awaiting DHCP.
-/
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

/- RFC 8684 §3.2, verbatim:

   The Address IDs of the subflow used in the initial SYN exchange of
   the first subflow in the connection are implicit and have the value
   zero.  A host MUST store the mappings between Address IDs and
   addresses both for itself and the remote host.  An implementation
   will also need to know which local and remote Address IDs are
   associated with which established subflows, for when addresses are
   removed from a local or remote host.
-/
/-- §3.2: the peer's table starts with the implicit ID 0 for the peer's
address on the first subflow; `received` lists, in order, each MPTCP option
the host received with the packet's source address and whether it accepted
it. -/
def peerAddrTable (firstSubflowPeerAddr : IpAddr) (received : List (IpAddr × Bool × MptcpOption)) :
    AddrTable :=
  received.foldl (fun t r => t.afterReceived r.1 r.2.1 r.2.2) (initialAddrTable firstSubflowPeerAddr)

/- RFC 8684 §3.2, verbatim:

   The Address IDs of the subflow used in the initial SYN exchange of
   the first subflow in the connection are implicit and have the value
   zero.  A host MUST store the mappings between Address IDs and
   addresses both for itself and the remote host.  An implementation
   will also need to know which local and remote Address IDs are
   associated with which established subflows, for when addresses are
   removed from a local or remote host.
-/
/-- The part of the remote host's table that comes from MP_JOIN packets and the
implicit ID 0: `peerAddrTable` with every ADD_ADDR left out. -/
def peerJoinTable (firstSubflowPeerAddr : IpAddr) (received : List (IpAddr × Bool × MptcpOption)) :
    AddrTable :=
  peerAddrTable firstSubflowPeerAddr
    (received.filter fun r => match r.2.2 with | .addAddr _ => false | _ => true)

/- RFC 8684 §3.2, verbatim:

   The Address IDs of the subflow used in the initial SYN exchange of
   the first subflow in the connection are implicit and have the value
   zero.  A host MUST store the mappings between Address IDs and
   addresses both for itself and the remote host.  An implementation
   will also need to know which local and remote Address IDs are
   associated with which established subflows, for when addresses are
   removed from a local or remote host.
-/
/- RFC 8684 §3.4.1, verbatim:

   All Address IDs learned via either MP_JOIN or ADD_ADDR SHOULD be
   stored by the receiver in a data structure that gathers all the
   Address-ID-to-address mappings for a connection (identified by a
   token pair).  In this way, there is a stored mapping between the
   Address ID, observed source address, and token pair for future
   processing of control information for a connection.  Note that an
   implementation MAY discard incoming address advertisements at will --
   for example, to avoid updating mapping state or because advertised
   addresses are of no use to it (for example, IPv6 addresses when it
   has IPv4 only).  Therefore, a host MUST treat address advertisements
   as soft state, and it MAY choose to refresh advertisements
   periodically.  Note also that an implementation MAY choose to cache
   these address advertisements even if they are not currently relevant
   but may be relevant in the future, such as IPv4 addresses when IPv6
   connectivity is available but IPv4 is awaiting DHCP.
-/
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

/- RFC 8684 §3.4.2, verbatim:

   Address removal is undertaken according to the Address ID, so as to
   permit the use of NATs and other middleboxes that rewrite source
   addresses.  If an Address ID is not known, the receiver will silently
   ignore the request.
-/
/- RFC 8684 §3.8, verbatim:

   *  Remove request for unknown Address ID: silently ignore
-/
/-- §3.4.2, §3.8: a REMOVE_ADDR for an unknown Address ID is silently ignored.
"Known" is the stored table of the remote host's Address IDs
(`PeerAddrTableStored`), which holds the IDs learned from the peer's MP_JOIN
packets and ADD_ADDR options, and the implicit ID 0. The IDs it removes are
those listed that are in that table. -/
def removedIds (peer : AddrTable) : MptcpOption → List UInt8
  | .removeAddr ids => ids.filter (fun i => i ∈ peer.map Prod.fst)
  | _ => []

/- RFC 8684 §3.4.1, verbatim:

   The 2 octets that specify the TCP port number to use are optional,
   and their presence can be inferred from the length of the option.
   Although it is expected that the majority of use cases will use the
   same port pairs as those used for the initial subflow (e.g., port 80
   remains port 80 on all subflows, as does the ephemeral port at the
   client), there may be cases (such as port-based load balancing) where
   the explicit specification of a different port is required.  If no
   port is specified, MPTCP SHOULD attempt to connect to the specified
   address on the same port as the port that is already in use by the
   subflow on which the ADD_ADDR signal was sent; this is discussed in
   more detail in Section 3.9.
-/
/-- §3.4.1: "If no port is specified, MPTCP SHOULD attempt to connect to the
specified address on the same port as the port that is already in use by the
subflow on which the ADD_ADDR signal was sent". `portInUse` is that port and
`destination` the port of the subflow the host opens to the advertised
address. An advertised port is the one to use. -/
def AddAddrConnectPortOk (a : AddAddr) (portInUse destination : UInt16) : Prop :=
  destination = a.port.getD portInUse

/- RFC 8684 §3.4.1, verbatim:

   A host that receives an ADD_ADDR but finds that a connection set up
   to that IP address and port number is unsuccessful SHOULD NOT perform
   further connection attempts to this address/port combination for this
   connection.  A sender that wants to trigger a new incoming connection
   attempt on a previously advertised address/port combination can
   therefore refresh ADD_ADDR information by sending the option again.
-/
/- RFC 8684 §3.9.3, verbatim:

   Another failure could occur when the MP_JOIN handshake fails.
   Section 3.8 specifies that an incorrect handshake MUST lead to the
   subflow being closed with a RST.  A host operating an active
   intrusion-detection system may choose to start blocking MP_JOIN
   packets from the source host if multiple failed MP_JOIN attempts are
   seen.  From the connection initiator's point of view, if an MP_JOIN
   fails, it SHOULD NOT attempt to connect to the same IP address and
   port during the lifetime of the connection, unless the other host
   refreshes the information with another ADD_ADDR option.  Note that
   the ADD_ADDR option is informational only and does not guarantee that
   the other host will attempt a connection.
-/
/-- §3.4.1: "A host that receives an ADD_ADDR but finds that a connection set
up to that IP address and port number is unsuccessful SHOULD NOT perform
further connection attempts to this address/port combination for this
connection. A sender that wants to trigger a new incoming connection attempt
on a previously advertised address/port combination can therefore refresh
ADD_ADDR information by sending the option again." §3.9.3 repeats it: "if an
MP_JOIN fails, it SHOULD NOT attempt to connect to the same IP address and
port during the lifetime of the connection, unless the other host refreshes
the information with another ADD_ADDR option". -/
def RetryAfterFailureOk (failedSinceLastAdvertisement attempts : Bool) : Prop :=
  failedSinceLastAdvertisement = true → attempts = false

/- RFC 8684 §3.4.1, verbatim:

   All Address IDs learned via either MP_JOIN or ADD_ADDR SHOULD be
   stored by the receiver in a data structure that gathers all the
   Address-ID-to-address mappings for a connection (identified by a
   token pair).  In this way, there is a stored mapping between the
   Address ID, observed source address, and token pair for future
   processing of control information for a connection.  Note that an
   implementation MAY discard incoming address advertisements at will --
   for example, to avoid updating mapping state or because advertised
   addresses are of no use to it (for example, IPv6 addresses when it
   has IPv4 only).  Therefore, a host MUST treat address advertisements
   as soft state, and it MAY choose to refresh advertisements
   periodically.  Note also that an implementation MAY choose to cache
   these address advertisements even if they are not currently relevant
   but may be relevant in the future, such as IPv4 addresses when IPv6
   connectivity is available but IPv4 is awaiting DHCP.

   A host can therefore send an ADD_ADDR message with an already-
   assigned Address ID, but the address MUST be the same as the address
   previously assigned to this Address ID.  A new ADD_ADDR may have the
   same port number or a different port number.  If the port number is
   different, the receiving host SHOULD try to set up a new subflow to
   this new address/port combination.
-/
/-- §3.4.1: an ADD_ADDR for an Address ID already assigned, with the same
address. "A new ADD_ADDR may have the same port number or a different port
number. If the port number is different, the receiving host SHOULD try
to set up a new subflow to this new address/port combination." `knownPort` is
the port stored for the ID, and `accepted` whether the host kept the
advertisement ("MAY discard incoming address advertisements at will"). -/
def NewPortJoinOk (knownPort : Option UInt16) (a : AddAddr) (accepted attemptsJoin : Bool) :
    Prop :=
  accepted = true → ∀ old new, knownPort = some old → a.port = some new → old ≠ new →
    attemptsJoin = true

/- RFC 8684 §3.4.2, verbatim:

   If, during the lifetime of an MPTCP connection, a previously
   announced address becomes invalid (e.g., if the interface disappears
   or an IPv6 address is no longer preferred), the affected host SHOULD
   announce this situation so that the peer can remove subflows related
   to this address.  Even if an address is not in use by an MPTCP
   connection, if it has been previously announced, an implementation
   SHOULD announce its removal.  A host MAY also choose to announce that
   a valid IP address should not be used any longer -- for example, for
   make-before-break session continuity.
-/
/-- §3.4.2: "If, during the lifetime of an MPTCP connection, a previously
announced address becomes invalid (e.g., if the interface disappears or an
IPv6 address is no longer preferred), the affected host SHOULD announce this
situation so that the peer can remove subflows related to this address. Even
if an address is not in use by an MPTCP connection, if it has been previously
announced, an implementation SHOULD announce its removal." `announced` lists
the Address IDs the host has announced and not removed, `invalid` those whose
address has become invalid, and `removed` the IDs of the REMOVE_ADDR options
it then sends. -/
def RemovalAnnouncedOk (announced invalid removed : List UInt8) : Prop :=
  ∀ id ∈ announced, id ∈ invalid → id ∈ removed

/- RFC 8684 §3.4.2, verbatim:

   For security purposes, if a host receives a REMOVE_ADDR option, it
   must ensure that the affected path or paths are no longer in use
   before it instigates closure.  The receipt of REMOVE_ADDR SHOULD
   first trigger the sending of a TCP keepalive [RFC1122] on the path,
   and if a response is received, the path SHOULD NOT be removed.  If
   the path is found to still be alive, the receiving host SHOULD no
   longer use the specified address for future connections, but it is
   the responsibility of the host that sent the REMOVE_ADDR to shut down
   the subflow.  Before the address is removed, the requesting host MAY
   also use MP_PRIO (Section 3.3.8) to request that a path no longer be
   used.  Typical TCP validity tests on the subflow (e.g., ensuring that
   sequence and ACK numbers are correct) MUST also be undertaken.  An
   implementation can use indications of these test failures as part of
   intrusion detection or error logging.
-/
/-- §3.4.2: "The receipt of REMOVE_ADDR SHOULD first trigger the sending of a
TCP keepalive [RFC1122] on the path, and if a response is received, the path
SHOULD NOT be removed." A host closes a subflow because of a REMOVE_ADDR only
after a keepalive that got no response. -/
def RemoveAddrKeepaliveOk (keepaliveSent responseReceived closes : Bool) : Prop :=
  closes = true → keepaliveSent = true ∧ responseReceived = false

/- RFC 8684 §3.4.2, verbatim:

   The sending and receipt (if no keepalive response was received) of
   this message SHOULD trigger the sending of RSTs by both hosts on the
   affected subflow(s) (if possible), as a courtesy, to allow the
   cleanup of middlebox state before cleaning up any local state.
-/
/-- §3.4.2: "The sending and receipt (if no keepalive response was received)
of this message SHOULD trigger the sending of RSTs by both hosts on the
affected subflow(s) (if possible), as a courtesy, to allow the cleanup of
middlebox state before cleaning up any local state." This is for a subflow
that no longer functions; one that still does is closed with a FIN
(`CloseFunctioningOk`). `affected` is whether the subflow uses a removed
address and, at the receiver, got no keepalive response. -/
def RemoveAddrRstOk (affected functioning : Bool) (close : Option SubflowClose) : Prop :=
  affected = true → functioning = false → ∃ opts, close = some (.rst opts)

/-! ## MP_PRIO (§3.3.8) -/

/- RFC 8684 §3.3.8, verbatim:

   In the event that the available set of paths changes, a host may wish
   to signal a change in priority of subflows to the peer (e.g., a
   subflow that was previously set as a backup should now take priority
   over all remaining subflows).  Therefore, the MP_PRIO option, shown
   in Figure 11, can be used to change the "B" flag of the subflow on
   which it is sent.
-/
/-- §3.3.8: MP_PRIO sets the backup flag of the subflow it is sent on, as a
request from the data receiver to the data sender for one direction. -/
def prioApply (current : Bool) : MptcpOption → Bool
  | .prio b => b
  | _ => current

/- RFC 8684 §3.3.8, verbatim:

   To enable this behavior, the MP_JOIN option (see Section 3.2)
   contains the "B" bit, which allows a host to indicate to its peer
   that this path should be treated as a backup path to use only in the
   event of failure of other working subflows (i.e., a subflow where the
   receiver has indicated that B=1 SHOULD NOT be used to send data
   unless there are no usable subflows where B=0).

   It should be noted that the backup flag is a request from a data
   receiver to a data sender only, and the data sender SHOULD adhere to
   these requests.  A host cannot assume that the data sender will do
   so, however, since local policies -- or technical difficulties -- may
   override MP_PRIO requests.  Note also that this signal applies to a
   single direction, and so the sender of this option could choose to
   continue using the subflow to send data even if it has signaled B=1
   to the other host.
-/
/-- §3.3.8: "a subflow where the receiver has indicated that B=1 SHOULD NOT
be used to send data unless there are no usable subflows where B=0", and of
MP_PRIO "the data sender SHOULD adhere to these requests". `backup s` is
whether the peer asked that subflow `s` be a backup, `usable s` whether data
can be sent on it now, and `on` the subflow a data segment is sent on. -/
def BackupUseOk (subflows : List Nat) (backup usable : Nat → Bool) (on : Nat) : Prop :=
  backup on = true → ∀ s ∈ subflows, usable s = true → backup s = true

/-! ## Shared bottlenecks (RFC 6182 §2.2.3, RFC 8684 §3.3.7) -/

/- RFC 6182 §2.2.3, verbatim:

   As a corollary to both network and application compatibility, the
   architecture must enable new Multipath TCP flows to coexist
   gracefully with existing single-path TCP flows, competing for
   bandwidth neither unduly aggressively nor unduly timidly (unless low-
   precedence operation is specifically requested by the application,
   such as with LEDBAT).  The use of multiple paths MUST NOT unduly harm
   users using single-path TCP at shared bottlenecks, beyond the impact
   that would occur from another single-path TCP flow.  Multiple
   Multipath TCP flows on a shared bottleneck MUST share bandwidth
   between each other with similar fairness to that which occurs at a
   shared bottleneck with single-path TCP.
-/
/- RFC 8684 §3.3.7, verbatim:

   Different subflows in an MPTCP connection have different congestion
   windows.  To achieve fairness at bottlenecks and resource pooling, it
   is necessary to couple the congestion windows in use on each subflow,
   in order to push most traffic to uncongested links.  One algorithm
   for achieving this is presented in [RFC6356]; the algorithm does not
   achieve perfect resource pooling but is "safe" in that it is readily
   deployable in the current Internet.  By this we mean that it does not
   take up more capacity on any one path than if it was a single path
   flow using only that route, so this ensures fair coexistence with
   single-path TCP at shared bottlenecks.
-/
/-- RFC 6182 §2.2.3: "The use of multiple paths MUST NOT unduly harm users
using single-path TCP at shared bottlenecks, beyond the impact that would
occur from another single-path TCP flow. Multiple Multipath TCP flows on a
shared bottleneck MUST share bandwidth between each other with similar
fairness to that which occurs at a shared bottleneck with single-path TCP".
RFC 8684 §3.3.7 gives the measure: a coupled congestion control is "safe" when
"it does not take up more capacity on any one path than if it was a single
path flow using only that route". Both MUSTs are this bound at every shared
bottleneck: other single-path users see the impact of one more single-path
flow, and other MPTCP flows meet a competitor that takes what a single-path
flow takes.

`bottlenecks` are the bottlenecks the connection's subflows cross, `taken b`
the capacity all its subflows through bottleneck `b` take together, and
`singlePath b` the capacity a single-path TCP flow using only that route would
take there under the same conditions. -/
def SharedBottleneckOk {Bottleneck : Type} (bottlenecks : List Bottleneck)
    (taken singlePath : Bottleneck → Nat) : Prop :=
  ∀ b ∈ bottlenecks, taken b ≤ singlePath b

/-! ## MP_FASTCLOSE (§3.5) -/

/- RFC 8684 §3.5, verbatim:

   *  Option A (ACK): Host A sends an ACK containing the MP_FASTCLOSE
      option on one subflow, containing the key of Host B as declared in
      the initial connection handshake.  On all the other subflows,
      Host A sends a regular TCP RST to close these subflows and tears
      them down.  Host A now enters FASTCLOSE_WAIT state.

   *  Option R (RST): Host A sends a RST containing the MP_FASTCLOSE
      option on all subflows, containing the key of Host B as declared
      in the initial connection handshake.  Host A can tear down the
      subflows and the connection immediately.
-/
/-- §3.5: MP_FASTCLOSE carries the key of the receiving host as declared in
the initial handshake, on an ACK (option A) or a RST (option R). -/
def fastCloseSenderOk (peerKey : UInt64) (seg : SegFlags) : MptcpOption → Prop
  | .fastClose k => k = peerKey ∧ senderSegmentOk seg (.fastClose k)
  | _ => True

/- RFC 8684 §3.5, verbatim:

   *  Upon receipt of an ACK with MP_FASTCLOSE by Host B, containing the
      valid key, Host B answers on the same subflow with a TCP RST and
      tears down all subflows also through sending TCP RST signals.
      Host B can now close the whole MPTCP connection (it transitions
      directly to CLOSED state).
-/
/-- §3.5: a receiver accepts MP_FASTCLOSE only with its own key ("containing
the valid key"). -/
def fastCloseValid (ownKey : UInt64) : MptcpOption → Prop
  | .fastClose k => k = ownKey
  | _ => False

/- RFC 8684 §3.5, verbatim:

   *  Option A (ACK): Host A sends an ACK containing the MP_FASTCLOSE
      option on one subflow, containing the key of Host B as declared in
      the initial connection handshake.  On all the other subflows,
      Host A sends a regular TCP RST to close these subflows and tears
      them down.  Host A now enters FASTCLOSE_WAIT state.
-/
/-- A RST whose MPTCP options are at most MP_TCPRST (a "regular TCP RST";
§3.6 lets any RST carry MP_TCPRST). -/
def RegularRst (opts : List MptcpOption) : Prop :=
  ∀ o ∈ opts, ∃ t r, o = .tcpRst t r

/- RFC 8684 §3.5, verbatim:

   *  Option A (ACK): Host A sends an ACK containing the MP_FASTCLOSE
      option on one subflow, containing the key of Host B as declared in
      the initial connection handshake.  On all the other subflows,
      Host A sends a regular TCP RST to close these subflows and tears
      them down.  Host A now enters FASTCLOSE_WAIT state.

   *  Option R (RST): Host A sends a RST containing the MP_FASTCLOSE
      option on all subflows, containing the key of Host B as declared
      in the initial connection handshake.  Host A can tear down the
      subflows and the connection immediately.
-/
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

/- RFC 8684 §3.5, verbatim:

   *  Upon receipt of an ACK with MP_FASTCLOSE by Host B, containing the
      valid key, Host B answers on the same subflow with a TCP RST and
      tears down all subflows also through sending TCP RST signals.
      Host B can now close the whole MPTCP connection (it transitions
      directly to CLOSED state).

   If, however, Host A decides to force the closure by using Option R
   and sending a RST with the MP_FASTCLOSE option, Host B will act as
   follows: upon receipt of a RST with MP_FASTCLOSE, containing the
   valid key, Host B tears down all subflows by sending a TCP RST.
   Host B can now close the whole MPTCP connection (it transitions
   directly to CLOSED state).
-/
/- RFC 9293 §3.5.2, verbatim:

   1.  If the connection does not exist (CLOSED), then a reset is sent
       in response to any incoming segment except another reset.  A SYN
       segment that does not match an existing connection is rejected by
       this means.
-/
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

/- RFC 8684 §3.5, verbatim:

   MP_FASTCLOSE is used to indicate to the peer that the connection will
   be abruptly closed and no data will be accepted anymore.  The reasons
   for triggering an MP_FASTCLOSE are implementation specific.  Regular
   TCP does not allow the sending of a RST while the connection is in a
   synchronized state [RFC0793].  Nevertheless, implementations allow
   the sending of a RST in this state if, for example, the operating
   system is running out of resources.  In these cases, MPTCP should
   send the MP_FASTCLOSE.  This option is illustrated in Figure 14.
-/
/-- §3.5: "MP_FASTCLOSE is used to indicate to the peer that the connection
will be abruptly closed and no data will be accepted anymore": once a host has
sent MP_FASTCLOSE, or received one with its own key, it accepts no more data
on the connection. -/
def NoDataAfterFastClose (sentFastClose acceptsData : Bool) (receivedValidFastClose : Bool) : Prop :=
  sentFastClose = true ∨ receivedValidFastClose = true → acceptsData = false

/- RFC 8684 §3.5, verbatim:

   *  If Host A does not receive a TCP RST in reply to its MP_FASTCLOSE
      after one retransmission timeout (RTO) (the RTO of the subflow
      where the MP_FASTCLOSE has been sent), it SHOULD retransmit the
      MP_FASTCLOSE.  To keep this connection from being retained for a
      long time, the number of retransmissions SHOULD be limited; this
      limit is implementation specific.  A RECOMMENDED number is 3.  If
      no TCP RST is received in response, Host A SHOULD send a TCP RST
      with the MP_FASTCLOSE option itself when it releases state in
      order to clear any remaining state at middleboxes.
-/
/-- §3.5, Option A: "If Host A does not receive a TCP RST in reply to its
MP_FASTCLOSE after one retransmission timeout (RTO) (the RTO of the subflow
where the MP_FASTCLOSE has been sent), it SHOULD retransmit the MP_FASTCLOSE.
To keep this connection from being retained for a long time, the number of
retransmissions SHOULD be limited; this limit is implementation specific. A
RECOMMENDED number is 3. If no TCP RST is received in response, Host A SHOULD
send a TCP RST with the MP_FASTCLOSE option itself when it releases state in
order to clear any remaining state at middleboxes." `retransmissions` counts the
ones already sent, `limit` is the host's limit, and `action` is what Host A
sends when the RTO expires in FASTCLOSE_WAIT. -/
def FastCloseTimeoutOk (peerKey : UInt64) (retransmissions limit : Nat) (action : Reply) :
    Prop :=
  match action with
  | .segment f opts =>
    retransmissions < limit ∧ f.ack = true ∧ f.rst = false ∧ f.syn = false ∧
      MptcpOption.fastClose peerKey ∈ opts
  | .rst opts => limit ≤ retransmissions ∧ MptcpOption.fastClose peerKey ∈ opts

/- RFC 8684 §3.5, verbatim:

   *  If Host A does not receive a TCP RST in reply to its MP_FASTCLOSE
      after one retransmission timeout (RTO) (the RTO of the subflow
      where the MP_FASTCLOSE has been sent), it SHOULD retransmit the
      MP_FASTCLOSE.  To keep this connection from being retained for a
      long time, the number of retransmissions SHOULD be limited; this
      limit is implementation specific.  A RECOMMENDED number is 3.  If
      no TCP RST is received in response, Host A SHOULD send a TCP RST
      with the MP_FASTCLOSE option itself when it releases state in
      order to clear any remaining state at middleboxes.
-/
/-- §3.5: the limit on MP_FASTCLOSE retransmissions "is implementation
specific. A RECOMMENDED number is 3." -/
def fastCloseRetransmissions : Nat := 3

/-! ## MP_TCPRST (§3.6) -/

/- RFC 8684 §3.6, verbatim:

   An implementation of MPTCP may also need to send a regular TCP RST to
   force the closure of a subflow.  A host sends a TCP RST in order to
   close a subflow or reject an attempt to open a subflow (MP_JOIN).  In
   order to let the receiving host know why a subflow is being closed or
   rejected, the TCP RST packet MAY include the MP_TCPRST option
   (Figure 15).  The host MAY use this information to decide, for
   example, whether it tries to re-establish the subflow immediately,
   later, or never.

   The "T" flag is used by the sender to indicate whether the error
   condition that is reported is Transient ("T" bit set to 1) or
   Permanent ("T" bit set to 0).  If the error condition is considered
   to be Transient by the sender of the RST segment, the recipient of
   this segment MAY try to re-establish a subflow for this connection
   over the failed path.  The time at which a receiver may try to
   re-establish this subflow is implementation specific but SHOULD take
   into account the properties of the failure as defined by the provided
   reason code.  If the error condition is considered to be Permanent,
   the receiver of the RST segment SHOULD NOT try to re-establish a
   subflow for this connection over this path.  The "U", "V", and "W"
   flags are not defined by this specification and are reserved for
   future use.  An implementation of this specification MUST set these
   flags to 0, and a receiver MUST ignore them.
-/
/-- §3.6: MP_TCPRST is carried on a TCP RST. U, V, W MUST be 0 on send
(`senderReservedZero`) and are ignored on receipt (`decode`). -/
def tcpRstSenderOk (seg : SegFlags) : MptcpOption → Prop
  | .tcpRst .. => seg.rst = true
  | _ => True

/- RFC 8684 §3.6, verbatim:

   The "T" flag is used by the sender to indicate whether the error
   condition that is reported is Transient ("T" bit set to 1) or
   Permanent ("T" bit set to 0).  If the error condition is considered
   to be Transient by the sender of the RST segment, the recipient of
   this segment MAY try to re-establish a subflow for this connection
   over the failed path.  The time at which a receiver may try to
   re-establish this subflow is implementation specific but SHOULD take
   into account the properties of the failure as defined by the provided
   reason code.  If the error condition is considered to be Permanent,
   the receiver of the RST segment SHOULD NOT try to re-establish a
   subflow for this connection over this path.  The "U", "V", and "W"
   flags are not defined by this specification and are reserved for
   future use.  An implementation of this specification MUST set these
   flags to 0, and a receiver MUST ignore them.
-/
/-- §3.6, flag T: "The 'T' flag is used by the sender to indicate whether the
error condition that is reported is Transient ('T' bit set to 1) or Permanent
('T' bit set to 0). If the error condition is considered to be Transient by
the sender of the RST segment, the recipient of this segment MAY try to
re-establish a subflow for this connection over the failed path. ... If the
error condition is considered to be Permanent, the receiver of the RST segment
SHOULD NOT try to re-establish a subflow for this connection over this path."
`received` is the MP_TCPRST on the RST that closed a subflow this
host opened, and `reopens` whether the host opens a subflow for the connection
over the same path again. -/
def ReestablishAfterRstOk (received : Option MptcpOption) (reopens : Bool) : Prop :=
  ∀ reason, received = some (.tcpRst false reason) → reopens = false

/- RFC 6182 §6.1, verbatim:

   In the case of applications that have used an existing API call to
   bind to a specific address or interface, the MPTCP extension MUST NOT
   be used.  This is because the applications are indicating a clear
   choice of path to use and thus will have expectations of behavior
   that must be maintained, in order to adhere to the application
   compatibility goals.
-/
/-- RFC 6182 §6.1: "In the case of applications that have used an existing API
call to bind to a specific address or interface, the MPTCP extension MUST NOT
be used. This is because the applications are indicating a clear choice of
path to use". `bound` is whether the application bound its socket so, and
`sent` every segment's MPTCP options on the connection: none carries any. -/
def BoundApplicationOk (bound : Bool) (sent : List (List MptcpOption)) : Prop :=
  bound = true → ∀ opts ∈ sent, opts = []

/-! ## MP_FAIL and fallback (§3.1, §3.7) -/

/- RFC 8684 §3.7, verbatim:

   When a connection has fallen back with an infinite mapping, only one
   subflow can send data; otherwise, the receiver would not know how to
   reorder the data.  In practice, this means that all MPTCP subflows
   will have to be terminated except one.  Once MPTCP falls back to
   regular TCP, it MUST NOT revert to MPTCP later in the connection.
-/
/-- Segments that carry no MPTCP option: what a host sends once it has fallen
back to regular TCP. §3.7: "Once MPTCP falls back to regular TCP, it MUST NOT
revert to MPTCP later in the connection." -/
def NoOptionsAfterFallback (after : List (List MptcpOption)) : Prop :=
  ∀ opts ∈ after, opts = []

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
/- RFC 8684 §3.7, verbatim:

   When a connection has fallen back with an infinite mapping, only one
   subflow can send data; otherwise, the receiver would not know how to
   reorder the data.  In practice, this means that all MPTCP subflows
   will have to be terminated except one.  Once MPTCP falls back to
   regular TCP, it MUST NOT revert to MPTCP later in the connection.
-/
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
-/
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

/- RFC 8684 §3.7, verbatim:

   When multiple subflows are in use, the data in flight on a subflow
   will likely involve data that is not contiguously part of the
   connection-level stream, since segments will be spread across the
   multiple subflows.  Due to the problems identified above, it is not
   possible to determine what adjustments have been done to the data
   (notably, any changes to the subflow sequence numbering).  Therefore,
   it is not possible to recover the subflow, and the affected subflow
   must be immediately closed with a RST that includes an MP_FAIL option
   (Figure 16), which defines the data sequence number at the start of
   the segment (defined by the Data Sequence Mapping) that had the
   checksum failure.  Note that the MP_FAIL option requires the use of
   the full 64-bit sequence number, even if 32-bit sequence numbers are
   normally in use in the DSS signals on the path.

   A special case is when there is a single subflow and it fails with a
   checksum error.  If it is known that all unacknowledged data in
   flight is contiguous (which will usually be the case with a single
   subflow), an infinite mapping can be applied to the subflow without
   the need to close it first, essentially turning off all further MPTCP
   signaling.  In this case, if a receiver identifies a checksum failure
   when there is only one path, it will send back an MP_FAIL option on
   the subflow-level ACK, referring to the data-level sequence number of
   the start of the segment on which the checksum error was detected.
   The sender will receive this information and, if all unacknowledged
   data in flight is contiguous, will signal an infinite mapping.  This
   infinite mapping will be a DSS option (Section 3.3) on the first new
   packet, containing a Data Sequence Mapping that acts retroactively,
   referring to the start of the subflow sequence number of the most
   recent segment that was known to be delivered intact (i.e., was
   successfully DATA_ACKed).  From that point onward, data can be
   altered by a middlebox without affecting MPTCP, as the data stream is
   equivalent to a regular, legacy TCP session.  While in theory paths
   may only be damaged in one direction -- and the MP_FAIL signal
   affects only one direction of traffic -- for simplicity of
   implementation, the receiver of an MP_FAIL MUST also respond with an
   MP_FAIL in the reverse direction and entirely revert to a regular TCP
   session.
-/
/-- §3.7: MP_FAIL is sent on a RST (multiple subflows, or non-contiguous data)
or on the subflow-level ACK (single subflow, contiguous data). Its DSN is the
DSN at the start of the mapping whose checksum failed. -/
def failSenderOk (seg : SegFlags) (failedMappingDsn : UInt64) : MptcpOption → Prop
  | .fail d => d = failedMappingDsn ∧ senderSegmentOk seg (.fail d)
  | _ => True

/- RFC 8684 §3.7, verbatim:

   A special case is when there is a single subflow and it fails with a
   checksum error.  If it is known that all unacknowledged data in
   flight is contiguous (which will usually be the case with a single
   subflow), an infinite mapping can be applied to the subflow without
   the need to close it first, essentially turning off all further MPTCP
   signaling.  In this case, if a receiver identifies a checksum failure
   when there is only one path, it will send back an MP_FAIL option on
   the subflow-level ACK, referring to the data-level sequence number of
   the start of the segment on which the checksum error was detected.
   The sender will receive this information and, if all unacknowledged
   data in flight is contiguous, will signal an infinite mapping.  This
   infinite mapping will be a DSS option (Section 3.3) on the first new
   packet, containing a Data Sequence Mapping that acts retroactively,
   referring to the start of the subflow sequence number of the most
   recent segment that was known to be delivered intact (i.e., was
   successfully DATA_ACKed).  From that point onward, data can be
   altered by a middlebox without affecting MPTCP, as the data stream is
   equivalent to a regular, legacy TCP session.  While in theory paths
   may only be damaged in one direction -- and the MP_FAIL signal
   affects only one direction of traffic -- for simplicity of
   implementation, the receiver of an MP_FAIL MUST also respond with an
   MP_FAIL in the reverse direction and entirely revert to a regular TCP
   session.
-/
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

/- RFC 8684 §3.7, verbatim:

   A special case is when there is a single subflow and it fails with a
   checksum error.  If it is known that all unacknowledged data in
   flight is contiguous (which will usually be the case with a single
   subflow), an infinite mapping can be applied to the subflow without
   the need to close it first, essentially turning off all further MPTCP
   signaling.  In this case, if a receiver identifies a checksum failure
   when there is only one path, it will send back an MP_FAIL option on
   the subflow-level ACK, referring to the data-level sequence number of
   the start of the segment on which the checksum error was detected.
   The sender will receive this information and, if all unacknowledged
   data in flight is contiguous, will signal an infinite mapping.  This
   infinite mapping will be a DSS option (Section 3.3) on the first new
   packet, containing a Data Sequence Mapping that acts retroactively,
   referring to the start of the subflow sequence number of the most
   recent segment that was known to be delivered intact (i.e., was
   successfully DATA_ACKed).  From that point onward, data can be
   altered by a middlebox without affecting MPTCP, as the data stream is
   equivalent to a regular, legacy TCP session.  While in theory paths
   may only be damaged in one direction -- and the MP_FAIL signal
   affects only one direction of traffic -- for simplicity of
   implementation, the receiver of an MP_FAIL MUST also respond with an
   MP_FAIL in the reverse direction and entirely revert to a regular TCP
   session.
-/
/-- RFC 8684 §3.7: the state determining whether checksum fallback can keep
the current subflow. `outstandingOffsets` lists the unwrapped subflow and data
positions of every unacknowledged data octet in flight on that subflow,
including reinjected data from subflows that have already closed. -/
structure FallbackView where
  activeSubflows : List Nat
  outstandingOffsets : List (Nat × Nat)

/- RFC 8684 §3.7, verbatim:

   A special case is when there is a single subflow and it fails with a
   checksum error.  If it is known that all unacknowledged data in
   flight is contiguous (which will usually be the case with a single
   subflow), an infinite mapping can be applied to the subflow without
   the need to close it first, essentially turning off all further MPTCP
   signaling.  In this case, if a receiver identifies a checksum failure
   when there is only one path, it will send back an MP_FAIL option on
   the subflow-level ACK, referring to the data-level sequence number of
   the start of the segment on which the checksum error was detected.
   The sender will receive this information and, if all unacknowledged
   data in flight is contiguous, will signal an infinite mapping.  This
   infinite mapping will be a DSS option (Section 3.3) on the first new
   packet, containing a Data Sequence Mapping that acts retroactively,
   referring to the start of the subflow sequence number of the most
   recent segment that was known to be delivered intact (i.e., was
   successfully DATA_ACKed).  From that point onward, data can be
   altered by a middlebox without affecting MPTCP, as the data stream is
   equivalent to a regular, legacy TCP session.  While in theory paths
   may only be damaged in one direction -- and the MP_FAIL signal
   affects only one direction of traffic -- for simplicity of
   implementation, the receiver of an MP_FAIL MUST also respond with an
   MP_FAIL in the reverse direction and entirely revert to a regular TCP
   session.
-/
/-- RFC 8684 §3.7: retaining a checksum-failed path requires that it be the
only active subflow and all data in flight be contiguous. -/
def FallbackView.canKeep (v : FallbackView) (subflow : Nat) : Bool :=
  v.activeSubflows == [subflow] && outstandingContiguous v.outstandingOffsets

-- RFC 8684 §3.7: contiguous DSNs in the wrong subflow order cannot fall back.
#guard outstandingContiguous [(1, 100), (2, 101), (1, 100)]
#guard !outstandingContiguous [(1, 101), (2, 100)]
#guard !outstandingContiguous [(1, 100), (3, 102)]

/- RFC 8684 §3.7, verbatim:

   When multiple subflows are in use, the data in flight on a subflow
   will likely involve data that is not contiguously part of the
   connection-level stream, since segments will be spread across the
   multiple subflows.  Due to the problems identified above, it is not
   possible to determine what adjustments have been done to the data
   (notably, any changes to the subflow sequence numbering).  Therefore,
   it is not possible to recover the subflow, and the affected subflow
   must be immediately closed with a RST that includes an MP_FAIL option
   (Figure 16), which defines the data sequence number at the start of
   the segment (defined by the Data Sequence Mapping) that had the
   checksum failure.  Note that the MP_FAIL option requires the use of
   the full 64-bit sequence number, even if 32-bit sequence numbers are
   normally in use in the DSS signals on the path.

   A special case is when there is a single subflow and it fails with a
   checksum error.  If it is known that all unacknowledged data in
   flight is contiguous (which will usually be the case with a single
   subflow), an infinite mapping can be applied to the subflow without
   the need to close it first, essentially turning off all further MPTCP
   signaling.  In this case, if a receiver identifies a checksum failure
   when there is only one path, it will send back an MP_FAIL option on
   the subflow-level ACK, referring to the data-level sequence number of
   the start of the segment on which the checksum error was detected.
   The sender will receive this information and, if all unacknowledged
   data in flight is contiguous, will signal an infinite mapping.  This
   infinite mapping will be a DSS option (Section 3.3) on the first new
   packet, containing a Data Sequence Mapping that acts retroactively,
   referring to the start of the subflow sequence number of the most
   recent segment that was known to be delivered intact (i.e., was
   successfully DATA_ACKed).  From that point onward, data can be
   altered by a middlebox without affecting MPTCP, as the data stream is
   equivalent to a regular, legacy TCP session.  While in theory paths
   may only be damaged in one direction -- and the MP_FAIL signal
   affects only one direction of traffic -- for simplicity of
   implementation, the receiver of an MP_FAIL MUST also respond with an
   MP_FAIL in the reverse direction and entirely revert to a regular TCP
   session.
-/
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

/- RFC 8684 §3.3.3, verbatim:

   The DATA_FIN is signaled by setting the "F" flag in the DSS option
   (Figure 9) to 1.  A DATA_FIN occupies 1 octet (the final octet) of
   the connection-level sequence space.  Note that the DATA_FIN is
   included in the Data-Level Length but not at the subflow level: for
   example, a segment with a DSN value of 80 and a Data-Level Length of
   11, with DATA_FIN set, would map 10 octets from the subflow into data
   sequence space 80-89, and the DATA_FIN would be DSN 90; therefore,
   this segment, including DATA_FIN, would be acknowledged with a
   DATA_ACK of 91.
-/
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

/- RFC 8684 §3.7, verbatim:

   So far, this section has discussed the loss of MPTCP options, either
   initially or during the course of the connection.  As described in
   Section 3.3, each portion of data for which there is a mapping is
   protected by a checksum, if checksums have been negotiated.  This
   mechanism is used to detect if middleboxes have made any adjustments
   to the payload (added, removed, or changed data).  A checksum will
   fail if the data has been changed in any way.  The use of a checksum
   will also detect whether the length of data on the subflow is
   increased or decreased, and this means the Data Sequence Mapping is
   no longer valid.  The sender no longer knows what subflow-level
   sequence number the receiver is genuinely operating at (the middlebox
   will be faking ACKs in return), and it cannot signal any further
   mappings.  Furthermore, in addition to the possibility of payload
   modifications that are valid at the application layer, it is possible
   that such modifications could be triggered across MPTCP segment
   boundaries, corrupting the data.  Therefore, all data from the start
   of the segment that failed the checksum onward is not trustworthy.

   The receiver of this option MUST discard all data following the data
   sequence number specified.  Failed data MUST NOT be DATA_ACKed and so
   will be retransmitted on other subflows (Section 3.3.6).
-/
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

/- RFC 8684 §3.7, verbatim:

   The receiver of this option MUST discard all data following the data
   sequence number specified.  Failed data MUST NOT be DATA_ACKed and so
   will be retransmitted on other subflows (Section 3.3.6).
-/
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

/- RFC 8684 §3.3.1, verbatim:

   The checksum algorithm used is the standard TCP checksum [RFC0793],
   operating over the data covered by this mapping, along with a
   pseudo-header as shown in Figure 10.
-/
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

/- RFC 8684 §3.3.1, verbatim:

   The checksum algorithm used is the standard TCP checksum [RFC0793],
   operating over the data covered by this mapping, along with a
   pseudo-header as shown in Figure 10.
-/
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

/- RFC 8684 §3.3.1, verbatim:

   The checksum algorithm used is the standard TCP checksum [RFC0793],
   operating over the data covered by this mapping, along with a
   pseudo-header as shown in Figure 10.
-/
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

/- RFC 8684 §3.7, verbatim:

   So far, this section has discussed the loss of MPTCP options, either
   initially or during the course of the connection.  As described in
   Section 3.3, each portion of data for which there is a mapping is
   protected by a checksum, if checksums have been negotiated.  This
   mechanism is used to detect if middleboxes have made any adjustments
   to the payload (added, removed, or changed data).  A checksum will
   fail if the data has been changed in any way.  The use of a checksum
   will also detect whether the length of data on the subflow is
   increased or decreased, and this means the Data Sequence Mapping is
   no longer valid.  The sender no longer knows what subflow-level
   sequence number the receiver is genuinely operating at (the middlebox
   will be faking ACKs in return), and it cannot signal any further
   mappings.  Furthermore, in addition to the possibility of payload
   modifications that are valid at the application layer, it is possible
   that such modifications could be triggered across MPTCP segment
   boundaries, corrupting the data.  Therefore, all data from the start
   of the segment that failed the checksum onward is not trustworthy.
-/
/-- §3.3.1, §3.7: a complete finite mapping whose checksum does not verify. `received`
is the subflow data the receiver got in the subflow sequence space the mapping
covers (`subflowLength` octets; none for a DATA_FIN not attached to data, whose
checksum covers only the pseudo-header, §3.3.3), and `dsn64` the mapping's full
DSN. "A checksum will fail if the data has been changed in any way." -/
def ChecksumFails (dsn64 : UInt64) (m : Mapping) (received : Bytes) (dataFin : Bool) : Prop :=
  m.dataLevelLength ≠ 0 ∧ received.length = subflowLength m dataFin ∧
    ∃ cs, m.checksum = some cs ∧ ¬ dssChecksumValid dsn64 m.ssn m.dataLevelLength received cs

/- RFC 8684 §3.3.1, verbatim:

   The Data Sequence Mapping also contains a checksum of the data that
   this mapping covers, if the use of checksums has been negotiated at
   the MP_CAPABLE exchange.  Checksums are used to detect if the payload
   has been adjusted in any way by a non-MPTCP-aware middlebox.  If this
   checksum fails, it will trigger a failure of the subflow, or a
   fallback to regular TCP, as documented in Section 3.7, since MPTCP
   can no longer reliably know the subflow sequence space at the
   receiver to build Data Sequence Mappings.  Without checksumming
   enabled, corrupt data may be delivered to the application if a
   middlebox alters segment boundaries, alters content, or does not
   deliver all segments covered by a Data Sequence Mapping.  It is
   therefore RECOMMENDED that checksumming be used, unless it is known
   that the network path contains no such devices.
-/
/- RFC 8684 §3.7, verbatim:

   So far, this section has discussed the loss of MPTCP options, either
   initially or during the course of the connection.  As described in
   Section 3.3, each portion of data for which there is a mapping is
   protected by a checksum, if checksums have been negotiated.  This
   mechanism is used to detect if middleboxes have made any adjustments
   to the payload (added, removed, or changed data).  A checksum will
   fail if the data has been changed in any way.  The use of a checksum
   will also detect whether the length of data on the subflow is
   increased or decreased, and this means the Data Sequence Mapping is
   no longer valid.  The sender no longer knows what subflow-level
   sequence number the receiver is genuinely operating at (the middlebox
   will be faking ACKs in return), and it cannot signal any further
   mappings.  Furthermore, in addition to the possibility of payload
   modifications that are valid at the application layer, it is possible
   that such modifications could be triggered across MPTCP segment
   boundaries, corrupting the data.  Therefore, all data from the start
   of the segment that failed the checksum onward is not trustworthy.

   When multiple subflows are in use, the data in flight on a subflow
   will likely involve data that is not contiguously part of the
   connection-level stream, since segments will be spread across the
   multiple subflows.  Due to the problems identified above, it is not
   possible to determine what adjustments have been done to the data
   (notably, any changes to the subflow sequence numbering).  Therefore,
   it is not possible to recover the subflow, and the affected subflow
   must be immediately closed with a RST that includes an MP_FAIL option
   (Figure 16), which defines the data sequence number at the start of
   the segment (defined by the Data Sequence Mapping) that had the
   checksum failure.  Note that the MP_FAIL option requires the use of
   the full 64-bit sequence number, even if 32-bit sequence numbers are
   normally in use in the DSS signals on the path.

   The receiver of this option MUST discard all data following the data
   sequence number specified.  Failed data MUST NOT be DATA_ACKed and so
   will be retransmitted on other subflows (Section 3.3.6).

   A special case is when there is a single subflow and it fails with a
   checksum error.  If it is known that all unacknowledged data in
   flight is contiguous (which will usually be the case with a single
   subflow), an infinite mapping can be applied to the subflow without
   the need to close it first, essentially turning off all further MPTCP
   signaling.  In this case, if a receiver identifies a checksum failure
   when there is only one path, it will send back an MP_FAIL option on
   the subflow-level ACK, referring to the data-level sequence number of
   the start of the segment on which the checksum error was detected.
   The sender will receive this information and, if all unacknowledged
   data in flight is contiguous, will signal an infinite mapping.  This
   infinite mapping will be a DSS option (Section 3.3) on the first new
   packet, containing a Data Sequence Mapping that acts retroactively,
   referring to the start of the subflow sequence number of the most
   recent segment that was known to be delivered intact (i.e., was
   successfully DATA_ACKed).  From that point onward, data can be
   altered by a middlebox without affecting MPTCP, as the data stream is
   equivalent to a regular, legacy TCP session.  While in theory paths
   may only be damaged in one direction -- and the MP_FAIL signal
   affects only one direction of traffic -- for simplicity of
   implementation, the receiver of an MP_FAIL MUST also respond with an
   MP_FAIL in the reverse direction and entirely revert to a regular TCP
   session.

   In the rare case that the data is not contiguous (which could happen
   when there is only one subflow but it is retransmitting data from a
   subflow that has recently been uncleanly closed), the receiver MUST
   close the subflow with a RST with MP_FAIL.  The receiver MUST discard
   all data that follows the data sequence number specified.  The sender
   MAY attempt to create a new subflow belonging to the same connection
   and, if it chooses to do so, SHOULD immediately place the single
   subflow in single-path mode by setting an infinite Data Sequence
   Mapping.  This mapping will begin from the data-level sequence number
   that was declared in the MP_FAIL.
-/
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

/- RFC 8684 §3.7, verbatim:

   *  In the case of such an ACK being received on the first subflow
      (i.e., that started with MP_CAPABLE), before any additional
      subflows are added, the implementation MUST drop out of MPTCP mode
      and fall back to regular TCP.  The sender will send one final Data
      Sequence Mapping, with the Data-Level Length value of 0 indicating
      an infinite mapping (to inform the other end in case the path
      drops options in one direction only), and then revert to sending
      data on the single subflow without any MPTCP options.
-/
/-- §3.7: falling back on the first subflow, the sender sends one final DSS
mapping with Data-Level Length 0 (infinite mapping) and then no MPTCP
options. -/
def isInfiniteMapping : MptcpOption → Prop
  | .dss d => ∃ m, d.mapping = some m ∧ m.dataLevelLength = 0
  | _ => False

/- RFC 8684 §3.7, verbatim:

   *  In the case of such an ACK being received on the first subflow
      (i.e., that started with MP_CAPABLE), before any additional
      subflows are added, the implementation MUST drop out of MPTCP mode
      and fall back to regular TCP.  The sender will send one final Data
      Sequence Mapping, with the Data-Level Length value of 0 indicating
      an infinite mapping (to inform the other end in case the path
      drops options in one direction only), and then revert to sending
      data on the single subflow without any MPTCP options.

   A special case is when there is a single subflow and it fails with a
   checksum error.  If it is known that all unacknowledged data in
   flight is contiguous (which will usually be the case with a single
   subflow), an infinite mapping can be applied to the subflow without
   the need to close it first, essentially turning off all further MPTCP
   signaling.  In this case, if a receiver identifies a checksum failure
   when there is only one path, it will send back an MP_FAIL option on
   the subflow-level ACK, referring to the data-level sequence number of
   the start of the segment on which the checksum error was detected.
   The sender will receive this information and, if all unacknowledged
   data in flight is contiguous, will signal an infinite mapping.  This
   infinite mapping will be a DSS option (Section 3.3) on the first new
   packet, containing a Data Sequence Mapping that acts retroactively,
   referring to the start of the subflow sequence number of the most
   recent segment that was known to be delivered intact (i.e., was
   successfully DATA_ACKed).  From that point onward, data can be
   altered by a middlebox without affecting MPTCP, as the data stream is
   equivalent to a regular, legacy TCP session.  While in theory paths
   may only be damaged in one direction -- and the MP_FAIL signal
   affects only one direction of traffic -- for simplicity of
   implementation, the receiver of an MP_FAIL MUST also respond with an
   MP_FAIL in the reverse direction and entirely revert to a regular TCP
   session.
-/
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

/- RFC 8684 §3.7, verbatim:

   A special case is when there is a single subflow and it fails with a
   checksum error.  If it is known that all unacknowledged data in
   flight is contiguous (which will usually be the case with a single
   subflow), an infinite mapping can be applied to the subflow without
   the need to close it first, essentially turning off all further MPTCP
   signaling.  In this case, if a receiver identifies a checksum failure
   when there is only one path, it will send back an MP_FAIL option on
   the subflow-level ACK, referring to the data-level sequence number of
   the start of the segment on which the checksum error was detected.
   The sender will receive this information and, if all unacknowledged
   data in flight is contiguous, will signal an infinite mapping.  This
   infinite mapping will be a DSS option (Section 3.3) on the first new
   packet, containing a Data Sequence Mapping that acts retroactively,
   referring to the start of the subflow sequence number of the most
   recent segment that was known to be delivered intact (i.e., was
   successfully DATA_ACKed).  From that point onward, data can be
   altered by a middlebox without affecting MPTCP, as the data stream is
   equivalent to a regular, legacy TCP session.  While in theory paths
   may only be damaged in one direction -- and the MP_FAIL signal
   affects only one direction of traffic -- for simplicity of
   implementation, the receiver of an MP_FAIL MUST also respond with an
   MP_FAIL in the reverse direction and entirely revert to a regular TCP
   session.

   In the rare case that the data is not contiguous (which could happen
   when there is only one subflow but it is retransmitting data from a
   subflow that has recently been uncleanly closed), the receiver MUST
   close the subflow with a RST with MP_FAIL.  The receiver MUST discard
   all data that follows the data sequence number specified.  The sender
   MAY attempt to create a new subflow belonging to the same connection
   and, if it chooses to do so, SHOULD immediately place the single
   subflow in single-path mode by setting an infinite Data Sequence
   Mapping.  This mapping will begin from the data-level sequence number
   that was declared in the MP_FAIL.
-/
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

/- RFC 8684 §3.7, verbatim:

   After a sender signals an infinite mapping, it MUST only use subflow
   ACKs to clear its send buffer.  This is because Data ACKs may become
   misaligned with the subflow ACKs when middleboxes insert or delete
   data.  The receiver SHOULD stop generating Data ACKs after it
   receives an infinite mapping.
-/
/-- §3.7: "The receiver SHOULD stop generating Data ACKs after it receives an
infinite mapping." `after` is the MPTCP options of every segment the host
sends once it has received one. -/
def NoDataAckAfterInfinite (after : List (List MptcpOption)) : Prop :=
  ∀ opts ∈ after, ∀ d, MptcpOption.dss d ∈ opts → d.dataAck = none

/- RFC 8684 §3.7, verbatim:

   When a connection has fallen back with an infinite mapping, only one
   subflow can send data; otherwise, the receiver would not know how to
   reorder the data.  In practice, this means that all MPTCP subflows
   will have to be terminated except one.  Once MPTCP falls back to
   regular TCP, it MUST NOT revert to MPTCP later in the connection.
-/
/-- §3.7: "When a connection has fallen back with an infinite mapping, only one
subflow can send data". `dataSubflows` lists the subflow of every data segment
the host sends after its infinite mapping. -/
def SingleSendingSubflow (dataSubflows : List Nat) : Prop :=
  ∀ a ∈ dataSubflows, ∀ b ∈ dataSubflows, a = b

/- RFC 8684 §3.7, verbatim:

   When a connection has fallen back with an infinite mapping, only one
   subflow can send data; otherwise, the receiver would not know how to
   reorder the data.  In practice, this means that all MPTCP subflows
   will have to be terminated except one.  Once MPTCP falls back to
   regular TCP, it MUST NOT revert to MPTCP later in the connection.
-/
/-- RFC 8684 §3.7: after the final infinite mapping, subsequent new data uses
that subflow alone and no further MPTCP options are sent. `later` excludes
retransmitted copies of the final infinite-mapping segment. This applies to
every infinite-mapping cause, including recovery on a new single subflow
after a non-contiguous failure. -/
def InfiniteFallbackOk (on : Nat) (later : List (Nat × SegmentView × List MptcpOption)) : Prop :=
  ∀ s ∈ later, (s.2.1.payload ≠ [] → s.1 = on) ∧ s.2.2 = []

/- RFC 8684 §3.7, verbatim:

   A special case is when there is a single subflow and it fails with a
   checksum error.  If it is known that all unacknowledged data in
   flight is contiguous (which will usually be the case with a single
   subflow), an infinite mapping can be applied to the subflow without
   the need to close it first, essentially turning off all further MPTCP
   signaling.  In this case, if a receiver identifies a checksum failure
   when there is only one path, it will send back an MP_FAIL option on
   the subflow-level ACK, referring to the data-level sequence number of
   the start of the segment on which the checksum error was detected.
   The sender will receive this information and, if all unacknowledged
   data in flight is contiguous, will signal an infinite mapping.  This
   infinite mapping will be a DSS option (Section 3.3) on the first new
   packet, containing a Data Sequence Mapping that acts retroactively,
   referring to the start of the subflow sequence number of the most
   recent segment that was known to be delivered intact (i.e., was
   successfully DATA_ACKed).  From that point onward, data can be
   altered by a middlebox without affecting MPTCP, as the data stream is
   equivalent to a regular, legacy TCP session.  While in theory paths
   may only be damaged in one direction -- and the MP_FAIL signal
   affects only one direction of traffic -- for simplicity of
   implementation, the receiver of an MP_FAIL MUST also respond with an
   MP_FAIL in the reverse direction and entirely revert to a regular TCP
   session.

   When a connection has fallen back with an infinite mapping, only one
   subflow can send data; otherwise, the receiver would not know how to
   reorder the data.  In practice, this means that all MPTCP subflows
   will have to be terminated except one.  Once MPTCP falls back to
   regular TCP, it MUST NOT revert to MPTCP later in the connection.
-/
/-- §3.7: "the receiver of an MP_FAIL MUST also respond with an MP_FAIL in the
reverse direction and entirely revert to a regular TCP session". `received`
is the segment that carried the MP_FAIL (on the subflow-level ACK, not a RST);
`after` is every new segment the host sends on the connection from then on
(retransmitted copies do not delay the first new packet). They
are a first part, each segment of which carries only MP_FAIL and the infinite
mapping (which the host, as data sender with contiguous data in flight, "will
signal" on "the first new packet"), with at least one MP_FAIL; then segments
with no MPTCP option at all. Where the data in flight is not contiguous the
MP_FAIL goes on a RST that closes the subflow, and a RST may carry its
MP_TCPRST reason (§3.6). The RFC does not fix the DSN of the reply
MP_FAIL. A host that sent an MP_FAIL of its own for a checksum failure it
detected still answers the one it receives. `reverted` is whether the host
had already reverted to regular TCP when the segment arrived; then it stays
there: "Once MPTCP falls back to regular TCP, it MUST NOT revert to MPTCP
later in the connection", so it sends no option. -/
def MustAnswerFail (received : Reply) (state : FallbackView) (after : List (List MptcpOption))
    (reverted : Bool) : Prop :=
  match received with
  | .segment _ opts =>
    (∃ d, MptcpOption.fail d ∈ opts) →
      if reverted = true then NoOptionsAfterFallback after else
      ∃ pre post, after = pre ++ post ∧
        (∃ o ∈ pre, ∃ d, MptcpOption.fail d ∈ o) ∧
        (∀ o ∈ pre, o ≠ [] ∧
          ∀ x ∈ o, (∃ d, x = .fail d) ∨ isInfiniteMapping x ∨ ∃ t reason, x = .tcpRst t reason) ∧
        (outstandingContiguous state.outstandingOffsets = true → ∃ first rest, pre = first :: rest ∧
          ∃ x ∈ first, isInfiniteMapping x) ∧
        NoOptionsAfterFallback post
  | .rst _ => True

/- RFC 8684 §3.3.2, verbatim:

   The Data ACK MAY be included in all segments; however, optimizations
   SHOULD be considered in more advanced implementations, where the Data
   ACK is present in segments only when the Data ACK value advances, and
   this behavior MUST be treated as valid.  This behavior ensures that
   the send buffer is freed, while reducing overhead when the data
   transfer is unidirectional.
-/
/- RFC 8684 §3.7, verbatim:

   *  A sender MUST include a DSS option with Data Sequence Mapping in
      every segment until one of the sent segments has been acknowledged
      with a DSS option containing a Data ACK.  Upon reception of the
      acknowledgment, the sender has the confirmation that the DSS
      option passes in both directions and may choose to send fewer DSS
      options than once per segment.

   *  If, however, an ACK is received for data (not just for the SYN)
      without a DSS option containing a Data ACK, the sender determines
      that the path is not MPTCP capable.  In the case of this occurring
      on an additional subflow (i.e., one started with MP_JOIN), the
      host MUST close the subflow with a RST, which SHOULD contain an
      MP_TCPRST option (Section 3.6) with a "Middlebox interference"
      reason code.

   *  In the case of such an ACK being received on the first subflow
      (i.e., that started with MP_CAPABLE), before any additional
      subflows are added, the implementation MUST drop out of MPTCP mode
      and fall back to regular TCP.  The sender will send one final Data
      Sequence Mapping, with the Data-Level Length value of 0 indicating
      an infinite mapping (to inform the other end in case the path
      drops options in one direction only), and then revert to sending
      data on the single subflow without any MPTCP options.
-/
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

* On an MP_JOIN subflow: "the host MUST close the subflow with a RST, which
  SHOULD contain an MP_TCPRST option (Section 3.6) with a 'Middlebox
  interference' reason code" (`RstReasonOk`).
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
    (r : Option NoDataAckReaction) (after : List (List MptcpOption)) (fallenBack : Bool) : Prop :=
  if dataAckSeen = true then r = none
  else if isJoinSubflow = true then
    match r with
    | some (.resetSubflow opts) => RstReasonOk fallenBack .middleboxInterference opts
    | _ => False
  else if otherSubflows = false then
    match r with
    | some (.fallBack d) => isInfiniteMapping d ∧ NoOptionsAfterFallback after
    | _ => False
  else True

/-! ## Error table (§3.8) -/

/- RFC 8684 §3.8, verbatim:

   The following list covers possible errors and the appropriate MPTCP
   behavior:

   *  Unknown token in MP_JOIN (or HMAC failure in MP_JOIN ACK, or
      missing MP_JOIN in SYN/ACK response): send RST (analogous to TCP's
      behavior on an unknown port)

   *  DSN out of window (during normal operation): drop the data; do not
      send Data ACKs

   *  Remove request for unknown Address ID: silently ignore
-/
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

/- RFC 8684 §3.1, verbatim:

   B:            The second bit, labeled "B", is an extensibility flag.
                 It MUST be set to 0 for current implementations.  This
                 flag will be used for an extensibility mechanism in a
                 future specification, and the impact of this flag will
                 be defined at a later date.  It is expected, but not
                 mandated, that this flag would be used as part of an
                 alternative security mechanism that does not require a
                 full version upgrade of the protocol but does require
                 redefining some elements of the handshake.  If
                 receiving a message with the "B" flag set to 1 and this
                 is not understood, then the MP_CAPABLE in this SYN MUST
                 be silently ignored, which triggers a fallback to
                 regular TCP; the sender is expected to retry with a
                 format compatible with this legacy specification.  Note
                 that the length of the MP_CAPABLE option, and the
                 meanings of bits "D" through "H", may be altered by
                 setting B=1.

   A crypto algorithm MUST be specified.  If flag bits "D" through "H"
   are all 0, the MP_CAPABLE option MUST be treated as invalid and
   ignored (that is, it must be treated as a regular TCP handshake).
-/
/-- What a receiver does with a rejected MP_CAPABLE. -/
inductive CapableRejectReaction where
  /-- Ignore the option; the handshake is a regular TCP handshake. -/
  | ignoreOption
  /-- Ignore the whole segment. -/
  | ignoreSegment
  deriving DecidableEq, Repr

/- RFC 8684 §3.1, verbatim:

   B:            The second bit, labeled "B", is an extensibility flag.
                 It MUST be set to 0 for current implementations.  This
                 flag will be used for an extensibility mechanism in a
                 future specification, and the impact of this flag will
                 be defined at a later date.  It is expected, but not
                 mandated, that this flag would be used as part of an
                 alternative security mechanism that does not require a
                 full version upgrade of the protocol but does require
                 redefining some elements of the handshake.  If
                 receiving a message with the "B" flag set to 1 and this
                 is not understood, then the MP_CAPABLE in this SYN MUST
                 be silently ignored, which triggers a fallback to
                 regular TCP; the sender is expected to retry with a
                 format compatible with this legacy specification.  Note
                 that the length of the MP_CAPABLE option, and the
                 meanings of bits "D" through "H", may be altered by
                 setting B=1.

   A crypto algorithm MUST be specified.  If flag bits "D" through "H"
   are all 0, the MP_CAPABLE option MUST be treated as invalid and
   ignored (that is, it must be treated as a regular TCP handshake).
-/
/- RFC 6824 §3.1, verbatim:

   B: The second bit, labeled "B", is an extensibility flag, and MUST be
      set to 0 for current implementations.  This will be used for an
      extensibility mechanism in a future specification, and the impact
      of this flag will be defined at a later date.  If receiving a
      message with the 'B' flag set to 1, and this is not understood,
      then this SYN MUST be silently ignored; the sender is expected to
      retry with a format compatible with this legacy specification.
      Note that the length of the MP_CAPABLE option, and the meanings of
      bits "C" through "H", may be altered by setting B=1.

   A crypto algorithm MUST be specified.  If flag bits C through H are
   all 0, the MP_CAPABLE option MUST be treated as invalid and ignored
   (that is, it must be treated as a regular TCP handshake).
-/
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

/- RFC 6824 §3.1, verbatim:

   B: The second bit, labeled "B", is an extensibility flag, and MUST be
      set to 0 for current implementations.  This will be used for an
      extensibility mechanism in a future specification, and the impact
      of this flag will be defined at a later date.  If receiving a
      message with the 'B' flag set to 1, and this is not understood,
      then this SYN MUST be silently ignored; the sender is expected to
      retry with a format compatible with this legacy specification.
      Note that the length of the MP_CAPABLE option, and the meanings of
      bits "C" through "H", may be altered by setting B=1.
-/
/-- The segment whose MPTCP options `raw` (each option's octets, Kind and
Length included) include one the RFCs require the whole segment to be ignored
for: a rejected MP_CAPABLE whose reaction is not `.ignoreOption`
(`CapableErrorReaction`: a v0 SYN with B = 1, RFC 6824 §3.1, "this SYN MUST
be silently ignored"). -/
def SegmentIgnored (ctx : SegFlags) (raw : List Bytes) : Prop :=
  ∃ b ∈ raw, ∃ e, decode ctx b = .error e ∧ ¬ CapableErrorReaction ctx e .ignoreOption

/-! ## RFC examples and rejected inputs

Section 3.1's checksum example has A=0 in the SYN and A=1 in the
SYN/ACK. The ACK confirms A=1. Keys below instantiate the symbolic keys
in the RFC; they are fixtures, not cryptographic known-answer vectors.
-/
namespace Examples

private def noChecksum : FlagsV1 := ⟨false, false, 1⟩
private def withChecksum : FlagsV1 := ⟨true, false, 1⟩
private def policy : HostPolicy := ⟨[1], fun _ => 1, true, true⟩

example : InitiatorSyn policy (.synV1 1 noChecksum) := by
  refine ⟨trivial, by decide, ?_, by decide, by decide, rfl⟩
  intro v hv
  simp only [policy, List.mem_singleton] at hv
  subst hv
  decide

-- Section 3.1: without the administrator's decision, A is set.
example : ¬ InitiatorSyn ⟨[1], fun _ => 1, false, true⟩ (.synV1 1 noChecksum) := by
  rintro ⟨_, _, _, _, _, a⟩
  revert a
  decide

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
      (.segment ⟨false, true, false⟩ []) false := by
  constructor
  · intro _; exact ⟨rfl, rfl, rfl⟩
  · intro h
    exact False.elim (h ⟨.joinAck (joinAckHmac keyA keyB nonceA nonceB), by simp,
      rfl⟩)

-- A missing MP_JOIN on the third packet: a RST with the "MPTCP-specific
-- error" reason. A RST without the reason, or an ACK, does not meet the rule.
example : ResponderJoinFinal ⟨1, 2⟩ 3 4 [] (.rst [.tcpRst false .mptcpSpecific]) false := by
  simp [ResponderJoinFinal, RstReasonOk]

example : ¬ ResponderJoinFinal ⟨1, 2⟩ 3 4 [] (.rst []) false := by
  simp [ResponderJoinFinal, RstReasonOk]

example : ¬ ResponderJoinFinal ⟨1, 2⟩ 3 4 [] (.segment ⟨false, true, false⟩ []) false := by
  simp [ResponderJoinFinal]

-- After fallback to regular TCP no MPTCP option is sent, the reason included.
example : ResponderJoinFinal ⟨1, 2⟩ 3 4 [] (.rst []) true := by
  simp [ResponderJoinFinal, RstReasonOk]

-- Section 3.2 and RFC 9293 section 3.8.3: the third packet is retransmitted;
-- a RST before R2, or with an R2 under 100 seconds, does not meet the rule.
example : ¬ PreEstablishedTimeoutOk ⟨1, 2⟩ 3 4 (.rst []) [] 100000 3000 := by
  simp [PreEstablishedTimeoutOk, r2MinMs]

example : ¬ PreEstablishedTimeoutOk ⟨1, 2⟩ 3 4 (.rst []) [] 3000 3000 := by
  simp [PreEstablishedTimeoutOk, r2MinMs]

example : PreEstablishedTimeoutOk ⟨1, 2⟩ 3 4 (.rst []) [] 100000 100000 := by
  simp [PreEstablishedTimeoutOk, r2MinMs]

-- Section 3.4.1: an ADD_ADDR whose HMAC is not the sender's is not accepted.
example : ¬ AddAddrReceive 1 2
    { addrId := 1, addr := .v4 [192, 0, 2, 1], port := none, echo := false, truncHmac := none }
    (.acceptAndEcho
      { addrId := 1, addr := .v4 [192, 0, 2, 1], port := none, echo := true, truncHmac := none }) := by
  simp [AddAddrReceive]

example : joinInitiatorStep .preEstablished false = .preEstablished ∧
    joinInitiatorStep .preEstablished true = .established := by decide

example : ¬ PreEstablishedSendOk .preEstablished [0x41] := by
  unfold PreEstablishedSendOk
  decide

-- Section 3.3.3: DSN 80, length 11 maps ten data octets, FIN at 90,
-- and Data ACK 91. MptcpProtoSpec checks the decode of this DSS.
private def finMapping : Mapping := ⟨.long 80, 1, 11, none⟩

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

-- Section 3.1: a key source that always draws the same key is not hard
-- to guess; guessing that key is right on every seed.
example : ¬ keysHardToGuess [()] 1 (fun _ _ => (7 : UInt64)) (fun _ => ()) := by
  intro h
  have bad := h.2 0 (by decide) (fun _ _ => 7)
  revert bad
  decide

-- The requirement can be met: one key drawn uniformly from every 64-bit
-- value is hard to guess, since any guess names one value and each value
-- is one seed.
private theorem allKeys_nodup (N : Nat) (hN : N ≤ 2 ^ 64) :
    ((List.range N).map UInt64.ofNat).Nodup := by
  refine List.Nodup.map_on ?_ List.nodup_range
  intro a ha b hb hab
  have ha' : a < 2 ^ 64 := Nat.lt_of_lt_of_le (List.mem_range.mp ha) hN
  have hb' : b < 2 ^ 64 := Nat.lt_of_lt_of_le (List.mem_range.mp hb) hN
  have := congrArg UInt64.toNat hab
  rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat'] at this
  rwa [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at this

example : keysHardToGuess ((List.range (2 ^ 64)).map UInt64.ofNat) 1
    (fun x _ => x) (fun _ => ()) := by
  generalize hN : 2 ^ 64 = N
  have nodup := allKeys_nodup N (Nat.le_of_eq hN.symm)
  refine ⟨?_, ?_⟩
  · subst hN; simp
  intro n hn guess
  have hn0 : n = 0 := by omega
  subst hn0
  have := (List.nodup_iff_count_le_one.mp nodup) (guess (fun _ => none) ())
  rw [List.count_eq_length_filter] at this
  have h2 : ((List.range N).map UInt64.ofNat).length = N := by simp
  rw [h2]
  have h3 : (((List.range N).map UInt64.ofNat).filter fun x =>
      guess (fun i => if i < 0 then some x else none) () == x) =
      ((List.range N).map UInt64.ofNat).filter (fun x => x == guess (fun _ => none) ()) := by
    congr 1; funext x; simp [eq_comm]
  rw [h3, hN]
  calc _ ≤ 1 * N := Nat.mul_le_mul_right _ this
    _ = N := Nat.one_mul N

end Examples
end MptcpSpec
