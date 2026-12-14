import Mptcp.Spec.colRules.Part1

section

namespace MptcpSpec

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

end MptcpSpec

end
