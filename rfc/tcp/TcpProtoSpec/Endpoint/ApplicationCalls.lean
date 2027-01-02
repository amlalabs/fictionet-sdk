import TcpProtoSpec.Endpoint.ReceiveAfterEnd

namespace TcpProtoSpec

variable {Message : Type}

/-! ### SEND, RECEIVE, CLOSE and ABORT -/

/- RFC 9293 §3.10.2, verbatim:

     ESTABLISHED STATE

     CLOSE-WAIT STATE

     *  Segmentize the buffer and send it with a piggybacked
        acknowledgment (acknowledgment value = RCV.NXT).  If there is
        insufficient space to remember this buffer, simply return "error:
        insufficient resources".
-/

/-- Which of a segment's new octets the `i`th data octet is: how many octets
before it in the segment were never sent before. -/
def newIndex (a : Agreed) (p : List Event) (s : Segment) (i : Nat) : Nat :=
  ((List.range i).filter fun j => !sentBefore a p (s.firstDataSeq + UInt32.ofNat j)).length

/-- RFC 9293 §3.9.1.2: "This call causes the data contained in the indicated
user buffer to be sent on the indicated connection", and "Multiple SENDs are
served in first come, first served order". Every data octet a segment sends
for the first time is the next octet of what the application gave SEND: the
new octets sent so far are the start of `sendStream`, in order. A
retransmitted octet repeats the octet first sent at its position
(`TcpProtoSpec.SendSequenceOk`). -/
def SendDataOk (a : Agreed) (tr : List (Entry Message)) : Prop :=
  ∀ pe ∈ prefixes tr, match pe.2 with
    | .sent x _ =>
      let p := proj pe.1
      streamSend a p x.seg = true →
      ∀ i < x.seg.data.length, sentBefore a p (x.seg.firstDataSeq + UInt32.ofNat i) = false →
        (sendStream pe.1)[sentNew a pe.1 + newIndex a p x.seg i]? = some (x.seg.data.getD i 0)
    | _ => True

/- RFC 9293 §3.9.1.4, verbatim:

  Thus, it should be acceptable
  to make several SEND calls, followed by a CLOSE, and expect all the
  data to be sent to the destination.  It should also be clear that
  users should continue to RECEIVE on CLOSING connections since the
  remote peer may be trying to transmit the last of its data.  Thus,
  CLOSE means "I have no more to send" but does not mean "I will not
  receive any more."
-/

/- RFC 9293 §3.10.2, verbatim:

     FIN-WAIT-1 STATE

     FIN-WAIT-2 STATE

     CLOSING STATE

     LAST-ACK STATE

     TIME-WAIT STATE

     *  Return "error: connection closing" and do not service request.
-/

/-- CLOSE means "I have no more to send" (RFC 9293 §3.9.1.4), and a
SEND once the connection is closing is answered "error: connection closing"
(RFC 9293 §3.10.2) and not serviced. No SEND is accepted after the application's CLOSE. -/
def SendAfterCloseOk (tr : List (Entry Message)) : Prop :=
  ∀ pe ∈ prefixes tr, match pe.2 with
    | .user _ (.send _ _ _) => pe.1.any Entry.closeCall = false
    | _ => True

/-- An application call that opens the connection. -/
def Entry.openCall : Entry Message → Bool
  | .user _ (.openActive ..) | .user _ (.openPassive ..) => true
  | _ => false

/- RFC 4291 §2.5.2, verbatim:

  The unspecified address must not be used as the destination address
  of IPv6 packets or in IPv6 Routing headers.
-/

/- RFC 9293 §3.9.1.1, verbatim:

  A TCP implementation MUST reject as an error a local OPEN call for an
  invalid remote IP address (e.g., a broadcast or multicast address)
  (MUST-46).
-/

/-- The remote address is a multicast address or the IPv4 limited broadcast
address (as `Network.localGroup` for the local one). -/
def Network.remoteGroup : Network → Bool
  | .ipv4 _ dst =>
    decide ((0xE0000000 ≤ dst.toNat ∧ dst.toNat < 0xF0000000) ∨ dst.toNat = 0xFFFFFFFF)
  | .ipv6 _ dst => decide (dst.toNat / 2 ^ 120 = 0xFF)

/-- The remote address is the unspecified address (`0.0.0.0` or `::`,
RFC 9293 §3.10.1, §3.9.1.1 MUST-46, RFC 4291 §2.5.2). -/
def Network.remoteUnspecified : Network → Bool
  | .ipv4 _ dst => decide (dst.toNat = 0)
  | .ipv6 _ dst => decide (dst.toNat = 0)

/-- The remote address is invalid for an active OPEN: multicast, limited
broadcast, or unspecified (RFC 9293 §3.9.1.1 MUST-46, RFC 4291 §2.5.2). -/
def Network.remoteInvalid (net : Network) : Bool :=
  net.remoteGroup || net.remoteUnspecified

/-- The connection is in LISTEN: the last OPEN was passive, it has not
ended, and it has sent and processed no SYN (`phase` `.start`). Its remote
socket is unspecified: this interface's passive OPEN names no remote
(`UserCall.openPassive`). -/
def listening (tr : List (Entry Message)) : Bool :=
  lastCall tr (fun c => match c with
    | .openPassive _ => some true
    | .openActive .. => some false
    | _ => none) == some true &&
  !ended (proj tr) && (peerSyn (proj tr)).isNone && (ourSyns (proj tr)).isEmpty

/- RFC 9293 §3.10.3, verbatim:

     ESTABLISHED STATE

     FIN-WAIT-1 STATE

     FIN-WAIT-2 STATE

     *  If insufficient incoming segments are queued to satisfy the
        request, queue the request.  If there is no queue space to
        remember the RECEIVE, respond with "error: insufficient
        resources".
     [...]
     CLOSE-WAIT STATE

     *  Since the remote side has already sent FIN, RECEIVEs must be
        satisfied by data already on hand, but not yet delivered to the
        user.  If no text is awaiting delivery, the RECEIVE will get an
        "error: connection closing" response.  Otherwise, any remaining
        data can be used to satisfy the RECEIVE.

     CLOSING STATE

     LAST-ACK STATE

     TIME-WAIT STATE

     *  Return "error: connection closing".
-/

/- RFC 9293 §3.6.1, verbatim:

   However, it MAY accept a new SYN from the remote TCP endpoint to
   reopen the connection directly from TIME-WAIT state (MAY-2), if it:

   (1)  assigns its initial sequence number for the new connection to be
        larger than the largest sequence number it used on the previous
        connection incarnation, and

   (2)  returns to TIME-WAIT state if the SYN turns out to be an old
        duplicate.
-/

/- RFC 6191 §2, verbatim:

      *  If TCP Timestamps would be enabled for the new incarnation of
         the connection, honor the incoming connection request (creating
         a connection in the SYN-RECEIVED state).
-/

/-- Whether a connection is live (has an active TCB or listening record):
either opened by a local `OPEN` call or explicitly marked as reopened directly
into `SYN-RECEIVED` from `TIME-WAIT` (`reopened = true`, RFC 9293 §3.6.1 MAY-2,
RFC 6191 §2), and not yet ended. A fresh log with no `OPEN` is never live. -/
def connectionLive (a : Agreed) (pre : List (Entry Message)) (reopened : Bool := false) : Bool :=
  (pre.any Entry.openCall || (reopened && phase a (proj pre) != .start)) && !ended (proj pre)

/- RFC 9293 §3.10.7.1, verbatim:

   3.10.7.1.  CLOSED STATE

      If the state is CLOSED (i.e., TCB does not exist), then

         all data in the incoming segment is discarded.  An incoming
         segment containing a RST is discarded.  An incoming segment not
         containing a RST causes a RST to be sent in response.
-/

/- RFC 9293 §3.10.1 (OPEN Call, CLOSED STATE), verbatim:

      if active and the remote
      socket is specified, issue a SYN segment.  An initial send
      sequence number (ISS) is selected.  A SYN segment of the form
      <SEQ=ISS><CTL=SYN> is sent.  Set SND.UNA to ISS, SND.NXT to ISS+1,
      enter SYN-SENT state, and return.

   RFC 9293 §3.10.7.3 (SYN-SENT STATE), verbatim:

      -  Otherwise, enter SYN-RECEIVED, form a SYN,ACK segment

            <SEQ=ISS><ACK=RCV.NXT><CTL=SYN,ACK>
-/

/-- Whether the connection was opened actively (the last `OPEN` call was
`openActive`; a passive `OPEN` or `TIME-WAIT` reopen is `false`, RFC 9293
§3.5 MUST-11, §3.10.1). -/
def openedActively (tr : List (Entry Message)) : Bool :=
  lastCall tr (fun c => match c with
    | .openActive .. => some true
    | .openPassive _ => some false
    | _ => none) == some true

/-- The connection is in SYN-SENT before sending its initial `<SYN>`: the last
OPEN was active, it has not ended, and it has sent and processed no SYN
(`phase` `.start`, RFC 9293 §3.10.1). -/
def activeOpening (tr : List (Entry Message)) : Bool :=
  openedActively tr &&
  !ended (proj tr) && (peerSyn (proj tr)).isNone && (ourSyns (proj tr)).isEmpty

/-- RFC 9293 §3.10.7.1 (CLOSED STATE), §3.10.1 / §3.10.7.3 (active OPEN in
SYN-SENT), §3.5 (MUST-11), and §3.6.1 (MAY-2): sending an initial `<SYN>`
requires an active `OPEN` (`openedActively`), processing an incoming `<SYN>` at
`Phase.start` requires an open passive `LISTEN` (`listening`), a direct
`TIME-WAIT` reopen (`reopened = true` after its carried setting calls), or a
live active-OPEN TCB before its initial `<SYN>` is sent (`activeOpening`), and
the processed peer `SYN` records `openedActively` (with `TIME-WAIT` reopen
counted as passive) as the sole source for `passiveOpen`. -/
def SynRequiresOpenOk (a : Agreed) (tr : List (Entry Message)) (reopened : Bool := false) : Prop :=
  ∀ pe ∈ prefixes tr, match pe.2 with
    | .sent x _ =>
      x.seg.isInitialSyn = true → openedActively pe.1 = true
    | .received x _ =>
      (phase a (proj pe.1) = .start → x.d.action = .process →
        listening pe.1 = true ∨ (reopened = true ∧ pe.1.all Entry.setting = true) ∨
        activeOpening pe.1 = true) ∧
      ((peerSyn (proj pe.1)).isNone = true → x.seg.isSyn = true → x.d.action = .process →
        x.d.activeOpen = openedActively pe.1 ∧ x.d.reopen = (reopened && pe.1.all Entry.setting))
    | _ => True

/- RFC 9293 §3.10.1 (LISTEN STATE), verbatim:

      If there is no room to queue the request, respond with "error:
      insufficient resources".
-/

/-- RFC 9293 §3.10: when TCP may answer the application's call with an
error and not service it, by the RFC's text for each call.

* "insufficient resources": an OPEN with no room for a new connection
  (§3.10.1, CLOSED STATE: not while the connection is open; and active OPEN in
  LISTEN STATE when there is no room to queue the request), a SEND with no
  space to queue or remember its buffer, in SYN-SENT, SYN-RECEIVED,
  ESTABLISHED or CLOSE-WAIT (§3.10.2), a RECEIVE with no queue space to
  remember it, in LISTEN, SYN-SENT, SYN-RECEIVED, ESTABLISHED, FIN-WAIT-1,
  or FIN-WAIT-2 (§3.10.3: before the peer's FIN).
* "connection closing": a SEND once the application has called CLOSE
  (§3.10.2 in FIN-WAIT-1, FIN-WAIT-2, CLOSING, LAST-ACK and TIME-WAIT, and
  `SendAfterCloseOk`), a second CLOSE (§3.10.4), and a RECEIVE after the
  peer's FIN when either all received data has been delivered (drained
  CLOSE-WAIT) or the local side has also closed (CLOSING, LAST-ACK,
  TIME-WAIT; §3.10.3). After the end too, however the connection ended
  (§3.6, MUST-12: it closed normally).
* "connection does not exist": any call but OPEN before the connection
  was opened or after it ended (§§3.10.2 to 3.10.6, CLOSED STATE). A RECEIVE
  after the end gets it only when nothing is left to say (`NothingLeft`):
  octets acknowledged and not yet read are given first (§3.6.1), and then
  how the connection ended.
* "connection reset", "connection refused", "connection aborted due to user
  timeout": a RECEIVE after the last octet of a connection that ended so,
  without the peer's FIN, the same one every time (`EndReportOk`).
* "connection already exists": an OPEN while the connection is open, in
  any state but CLOSED and LISTEN (§3.10.1, SYN-SENT to TIME-WAIT).
* "remote socket unspecified": in LISTEN, whose remote socket a passive
  OPEN leaves unspecified (`listening`), a SEND (§3.10.2) or passive OPEN
  (§3.10.1), or an active OPEN to an unspecified remote address (`0.0.0.0`
  or `::`, §3.10.1).
* The rejection of MUST-46 (§3.9.1.1): an active OPEN for an invalid remote
  IP address: a broadcast address (the call's `remoteBroadcast`), or a
  multicast, limited broadcast, or unspecified address
  (`Network.remoteInvalid`). -/
/- RFC 9293 §3.10.4, verbatim:

   CLOSE-WAIT STATE

   *  Queue this request until all preceding SENDs have been
      segmentized; then send a FIN segment, enter LAST-ACK state.
-/

/- RFC 9293 §3.6, verbatim:

   CLOSE is an operation meaning "I have no more data to send."  The
   notion of closing a full-duplex connection is subject to ambiguous
   interpretation, of course, since it may not be obvious how to treat
   the receiving side of the connection.  We have chosen to treat CLOSE
   in a simplex fashion.  The user who CLOSEs may continue to RECEIVE
   until the TCP receiver is told that the remote peer has CLOSED also.
   Thus, a program could initiate several SENDs followed by a CLOSE, and
   then continue to RECEIVE until signaled that a RECEIVE failed because
   the remote peer has CLOSED.
-/

def RefusedOk (net : Network) (a : Agreed) (tr : List (Entry Message)) (reopened : Bool := false) : Prop :=
  ∀ pe ∈ prefixes tr, match pe.2 with
    | .refused _ c e =>
      let live := connectionLive a pe.1 reopened = true
      let closeCalled := pe.1.any Entry.closeCall = true
      match e, c with
      | .insufficientResources, .openActive .. => ¬ live ∨ listening pe.1 = true
      | .insufficientResources, .openPassive .. => ¬ live
      | .insufficientResources, .send .. => live ∧ ¬ closeCalled ∧ listening pe.1 = false
      | .insufficientResources, .receive .. =>
        live ∧ (peerFinSeq a (proj pe.1)).isNone = true ∧ allReceived a pe.1
      | .connectionClosing, .send .. | .connectionClosing, .close => live ∧ closeCalled
      | .connectionClosing, .receive .. =>
        (live ∨ heldAfterEnd pe.1 = true) ∧ (peerFinSeq a (proj pe.1)).isSome = true ∧
        allReceived a pe.1
      | .connectionReset, .receive .. | .connectionRefused, .receive ..
      | .connectionTimedOut, .receive .. => EndReportOk a pe.1 e
      | .connectionDoesNotExist, .openActive .. | .connectionDoesNotExist, .openPassive .. => False
      | .connectionDoesNotExist, .receive .. => ¬ live ∧ NothingLeft a pe.1
      | .connectionDoesNotExist, _ => ¬ live
      | .connectionAlreadyExists, .openActive .. => live ∧ listening pe.1 = false
      | .connectionAlreadyExists, .openPassive .. => live ∧ listening pe.1 = false
      | .remoteSocketUnspecified, .send .. | .remoteSocketUnspecified, .openPassive .. =>
        listening pe.1 = true
      | .remoteSocketUnspecified, .openActive .. => net.remoteUnspecified = true
      | .invalidRemote, .openActive _ b _ => b = true ∨ net.remoteInvalid = true
      | _, _ => False
    | _ => True

/- RFC 9293 §3.10.1, verbatim:

   ESTABLISHED STATE

   FIN-WAIT-1 STATE

   FIN-WAIT-2 STATE

   CLOSE-WAIT STATE

   CLOSING STATE

   LAST-ACK STATE

   TIME-WAIT STATE

   *  Return "error: connection already exists".
-/

/- RFC 9293 §3.10.2, verbatim:

   CLOSED STATE (i.e., TCB does not exist)

   *  If the user does not have access to such a connection, then return
      "error: connection illegal for this process".

   *  Otherwise, return "error: connection does not exist".
-/

/- RFC 9293 §3.10.3, verbatim:

   *  Since the remote side has already sent FIN, RECEIVEs must be
      satisfied by data already on hand, but not yet delivered to the
      user.  If no text is awaiting delivery, the RECEIVE will get an
      "error: connection closing" response.  Otherwise, any remaining
      data can be used to satisfy the RECEIVE.
-/

/- RFC 9293 §3.10.4, verbatim:

   CLOSING STATE

   LAST-ACK STATE

   TIME-WAIT STATE

   *  Respond with "error: connection closing".
-/

/-- RFC 9293 §§3.10.1–3.10.6: accepted `.user` calls must occur only in states
where the RFC permits servicing them rather than returning an error (OPEN on a
non-live connection, or active OPEN on LISTEN; SEND only while live, before
CLOSE, and not in LISTEN; RECEIVE while live, and after peer FIN only while
unread data remains, or after the end while the application holds the
connection and unread data remains (`heldAfterEnd`); CLOSE only while live and
not in CLOSING/LAST-ACK/TIME-WAIT; ABORT/STATUS only while live). -/
def UserCallsStateOk (a : Agreed) (tr : List (Entry Message)) (reopened : Bool := false) : Prop :=
  ∀ pe ∈ prefixes tr, match pe.2 with
    | .user _ c =>
      let live := connectionLive a pe.1 reopened = true
      let closeCalled := pe.1.any Entry.closeCall = true
      match c with
      | .openActive .. => ¬ live ∨ listening pe.1 = true
      | .openPassive .. => ¬ live
      | .send .. => live ∧ ¬ closeCalled ∧ listening pe.1 = false
      | .receive _ =>
        (live ∧ ((peerFinSeq a (proj pe.1)).isNone = true ∨
          (receivedStream pe.1).length < rcvdData a (proj pe.1))) ∨
        (heldAfterEnd pe.1 = true ∧ (receivedStream pe.1).length < rcvdData a (proj pe.1))
      | .close => live ∧ ¬ (closeCalled ∧ (peerFinSeq a (proj pe.1)).isSome = true)
      | .abort | .status => live
      | _ => True
    | _ => True

/- RFC 9293 §3.10.4, verbatim:

     SYN-RECEIVED STATE

     *  If no SENDs have been issued and there is no pending data to send,
        then form a FIN segment and send it, and enter FIN-WAIT-1 state;
        otherwise, queue for processing after entering ESTABLISHED state.

     ESTABLISHED STATE

     *  Queue this until all preceding SENDs have been segmentized, then
        form a FIN segment and send it.  In any case, enter FIN-WAIT-1
        state.

     FIN-WAIT-1 STATE

     FIN-WAIT-2 STATE

     *  Strictly speaking, this is an error and should receive an "error:
        connection closing" response.  An "ok" response would be
        acceptable, too, as long as a second FIN is not emitted (the first
        FIN may be retransmitted, though).

     CLOSE-WAIT STATE

     *  Queue this request until all preceding SENDs have been
        segmentized; then send a FIN segment, enter LAST-ACK state.
-/

/-- RFC 9293 §3.10.4: the FIN is formed for the application's CLOSE, "until
all preceding SENDs have been segmentized, then form a FIN segment and send
it". A FIN this side sends comes after a CLOSE, and with it every octet the
application gave SEND has been sent. -/
def FinAfterCloseOk (a : Agreed) (tr : List (Entry Message)) : Prop :=
  ∀ pe ∈ prefixes tr, match pe.2 with
    | .sent x _ =>
      x.seg.header.flags.fin = true → x.seg.header.flags.rst = false →
        pe.1.any Entry.closeCall = true ∧
        sentNew a pe.1 + newOctets a (proj pe.1) x.seg = written pe.1
    | _ => True

/- RFC 9293 §3.10.4, verbatim:

   LISTEN STATE

   *  Any outstanding RECEIVEs are returned with "error: closing"
      responses.  Delete TCB, enter CLOSED state, and return.

   SYN-SENT STATE

   *  Delete the TCB and return "error: closing" responses to any queued
      SENDs, or RECEIVEs.
-/

/-- RFC 9293 §3.10.4: a CLOSE in LISTEN ("Delete TCB, enter CLOSED state,
and return") or SYN-SENT ("Delete the TCB and return "error: closing"
responses to any queued SENDs"), the phases before this side processed a
SYN (`phase` `.start` or `.synSent`), deletes the connection: the response
to the CLOSE (`inResponse`) holds the deletion (`CloseCause.userClose`),
and when octets the application gave SEND are still queued, a report that
answers them "error: closing". A deletion for the user's CLOSE is in the
response to a CLOSE of an open connection. (A RECEIVE here returns octets
read in place, so no RECEIVE is outstanding to answer.) -/
def CloseCallOk (a : Agreed) (tr : List (Entry Message)) (reopened : Bool := false) : Prop :=
  (∀ i t, tr[i]? = some (.wire (.closed t .userClose)) →
    ∃ j t', i = j + 1 ∧ tr[j]? = some (.user t' .close) ∧ connectionLive a (tr.take j) reopened = true) ∧
  (∀ i t, tr[i]? = some (.user t .close) →
    connectionLive a (tr.take i) reopened = true →
    (phase a (proj (tr.take i)) = .start ∨ phase a (proj (tr.take i)) = .synSent) →
    (i + 1 < tr.length → ∃ k t', inResponse tr i k = true ∧ tr[k]? = some (.wire (.closed t' .userClose))) ∧
    (0 < queued a (tr.take i) → i + 2 < tr.length →
      ∃ k t', inResponse tr i k = true ∧ tr[k]? = some (.report t' .closing)))

/- RFC 9293 §3.9.1.6, verbatim:

  This command causes all pending SENDs and RECEIVES to be aborted, the
  TCB to be removed, and a special RST message to be sent to the remote
  TCP peer of the connection.
-/

/-- The application's ABORT call, or resource management's request that the
connection be aborted (`Entry.reclaimed`), which TCP carries out as an
ABORT (RFC 6429 §1: "The TCP implementation needs to, of course, comply by
aborting such connections"). -/
def Entry.abortCall : Entry Message → Bool
  | .user _ .abort => true
  | .reclaimed _ => true
  | _ => false

/-- RFC 9293 §3.10.5 (quoted at `TcpProtoSpec.abortMayRst`): on ABORT, in
SYN-RECEIVED, ESTABLISHED, FIN-WAIT-1, FIN-WAIT-2 and CLOSE-WAIT "Send a
reset segment: <SEQ=SND.NXT><CTL=RST>", "all segments queued for
transmission (except for the RST formed above) or retransmission should be
flushed. Delete the TCB, enter CLOSED state, and return"; in the other
states delete the TCB. After the application's ABORT, this side sends
nothing but that reset (whose form `TcpProtoSpec.SendRules` fixes, and
which `TcpProtoSpec.CloseOk` requires in those states), takes no more
segments, and the deletion is the abort's. -/
def AbortCallOk (tr : List (Entry Message)) : Prop :=
  ∀ pe ∈ prefixes tr, pe.1.any Entry.abortCall = true → match pe.2 with
    | .sent x _ => x.seg.header.flags.rst = true
    | .received _ _ => False
    | .wire (.closed _ c) => c = .abort
    | _ => True

end TcpProtoSpec
