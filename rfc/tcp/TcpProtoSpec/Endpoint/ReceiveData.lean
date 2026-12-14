import TcpProtoSpec.Endpoint.ApplicationReports

namespace TcpProtoSpec

variable {Message : Type}

/- RFC 9293 §3.10.3, verbatim:

     ESTABLISHED STATE

     FIN-WAIT-1 STATE

     FIN-WAIT-2 STATE

     *  If insufficient incoming segments are queued to satisfy the
        request, queue the request.  If there is no queue space to
        remember the RECEIVE, respond with "error: insufficient
        resources".

     *  Reassemble queued incoming segments into receive buffer and return
        to user.  Mark "push seen" (PUSH) if this is the case.
-/

/- RFC 9293 §3.10.7.4, verbatim:

     o  Once the TCP endpoint takes responsibility for the data, it
        advances RCV.NXT over the data accepted, and adjusts RCV.WND
        as appropriate to the current buffer availability.  The
        total of RCV.NXT and RCV.WND should not be reduced.
-/

/- RFC 9293 §3.10.7.4, verbatim:

     o  Segments are processed in sequence.  Initial tests on
        arrival are used to discard old duplicates, but further
        processing is done in SEG.SEQ order.  If a segment's
        contents straddle the boundary between old and new, only the
        new parts are processed.
-/

/-- Stream-offset receive byte table: maps each accepted stream offset
(0-based from `IRS + 1`, unbounded `Nat` across 4 GiB sequence wraparound)
to the bytes legitimately accepted at that offset from `receivePositions` of
taken segments, excluding trimmed out-of-window overlap bytes and bytes
already consumed below `old.next` (RFC 9293 §3.10.7.4 First and Seventh
Checks). -/
def acceptedBytes (a : Agreed) (p : List Event) : List (Nat × UInt8) :=
  ((withPrefix p).foldl (fun (acc : Nat × List (Nat × UInt8)) pe =>
    match pe.2 with
    | .received r =>
      let base := acc.1
      let stBefore := receiveState a pe.1
      let stAfter := receiveState a (pe.1 ++ [pe.2])
      let adv := match stBefore, stAfter with
        | some b, some c => (c.next - b.next).toNat - (if !b.finDone && c.finDone then 1 else 0)
        | none, some c => (c.next - (r.seg.header.seq + 1)).toNat - (if c.finDone then 1 else 0)
        | _, none => 0
      let added :=
        if !r.taken then []
        else
          let oldNext := match stBefore with
            | some b => b.next
            | none => r.seg.header.seq + 1
          let finDone := match stBefore with
            | some b => b.finDone
            | none => false
          if finDone then []
          else
            let pos := receivePositions a pe.1 r
            let finBound := match stAfter.bind (·.fin) with
              | some f => some f
              | none => stBefore.bind (·.fin)
            (List.range r.seg.data.length).filterMap fun j =>
              let y := r.seg.firstDataSeq + UInt32.ofNat j
              if pos.contains y && le32 oldNext y &&
                  (match finBound with | none => true | some f => lt32 y f) then
                some (base + (y - oldNext).toNat, r.seg.data.getD j 0)
              else none
      (base + adv, acc.2 ++ added)
    | _ => acc) (0, [])).2

/- RFC 9293 §3.10, verbatim:

  A natural way to think about processing incoming segments is to
  imagine that they are first tested for proper sequence number (i.e.,
  that their contents lie in the range of the expected "receive window"
  in the sequence number space) and then that they are generally queued
  and processed in sequence number order.

  When a segment overlaps other already received segments, we
  reconstruct the segment to contain just the new data and adjust the
  header fields to be consistent.
-/

/- RFC 9293 §3.10.7.4, verbatim:

  o  Segments are processed in sequence.  Initial tests on
     arrival are used to discard old duplicates, but further
     processing is done in SEG.SEQ order.  If a segment's
     contents straddle the boundary between old and new, only the
     new parts are processed.
-/

/- RFC 2018 §8, verbatim:

  Note that the data receiver is permitted to discard data in its queue
  that has not been acknowledged to the data sender, even if the data
  has already been reported in a SACK option.  Such discarding of
  SACKed packets is discouraged, but may be used if the receiver runs
  out of buffer space.
-/

/-- The octet a segment carries at the sequence number `y`, if `y` is one
of its data octets. -/
def octetAt (s : Segment) (y : UInt32) : Option UInt8 :=
  s.data[(y - s.firstDataSeq).toNat]?

/-- The receiver's octets: those it holds above RCV.NXT, by sequence
number, and the stream RCV.NXT has advanced over, one entry per data
octet. -/
structure RecvOctets where
  held : List (UInt32 × UInt8)
  stream : List (Option UInt8)

/-- One event of the log updates the receiver's octets, following
`receiveStep`.

* A segment taken brings in the octets at its positions in the window
  (`receivePositions`) that are new: not yet passed by RCV.NXT and not
  already held. RFC 9293 §3.10: "When a segment overlaps other already
  received segments, we reconstruct the segment to contain just the new
  data"; §3.10.7.4: "If a segment's contents straddle the boundary between
  old and new, only the new parts are processed."
* RCV.NXT then advances (`receiveState`): the stream takes the octet held at
  each position it passes, except the FIN's.
* Only the positions still queued stay held (`ReceiveState.queued`, which
  the arrival's `queued` and a send's `held` set): a position discarded
  (RFC 2018 §8) is new again when a segment brings it once more. -/
def recvOctetStep (a : Agreed) (o : RecvOctets) (pe : List Event × Event) : RecvOctets :=
  match pe.2 with
  | .received r =>
    match receiveState a (pe.1 ++ [pe.2]) with
    | none => o
    | some c =>
      let old := (receiveState a pe.1).getD
        { next := r.seg.header.seq + 1, queued := [], fin := none, finDone := false }
      let fresh := if r.taken && !old.finDone then
          (receivePositions a pe.1 r).filterMap fun y =>
            if le32 old.next y && !old.queued.contains y then (octetAt r.seg y).map (y, ·) else none
        else []
      let held := o.held ++ fresh
      let got := (List.range (c.next - old.next).toNat).filterMap fun k =>
        let y := old.next + UInt32.ofNat k
        if c.fin == some y then none else some (held.lookup y)
      ⟨held.filter (fun h => c.queued.contains h.1), o.stream ++ got⟩
  | .sent _ =>
    match receiveState a (pe.1 ++ [pe.2]) with
    | none => o
    | some c => { o with held := o.held.filter (fun h => c.queued.contains h.1) }
  | _ => o

/-- The receiver's octets after the log `p`. -/
def recvOctets (a : Agreed) (p : List Event) : RecvOctets :=
  (withPrefix p).foldl (recvOctetStep a) ⟨[], []⟩

/-- The peer's data in sequence order, from the octet after its SYN, as far
as RCV.NXT has advanced: at each sequence number the octet the receiver
took there while it was new. -/
def peerOctets (a : Agreed) (p : List Event) : List (Option UInt8) := (recvOctets a p).stream

/-- RFC 9293 §3.10.3: RECEIVE returns the incoming segments reassembled,
"Reassemble queued incoming segments into receive buffer and return to
user", and the receiver takes responsibility for data as RCV.NXT advances
over it (§3.10.7.4). What RECEIVE returns is the peer's data in sequence
order, from the octet after the peer's SYN (`peerOctets`): never more than
RCV.NXT has advanced over, and each octet the one the receiver took at that
sequence number while it was new, not one a later segment carried there
(§3.10: "we reconstruct the segment to contain just the new data"); and
each octet is one legitimately accepted at that exact unbounded stream
offset (`acceptedBytes`: never a trimmed overlap byte or a 4 GiB stale
byte). -/
def ReceiveDataOk (a : Agreed) (tr : List (Entry Message)) : Prop :=
  ∀ pe ∈ prefixes tr, match pe.2 with
    | .user _ (.receive d) =>
      let p := proj pe.1
      let before := (receivedStream pe.1).length
      before + d.length ≤ rcvdData a p ∧
      ∀ i < d.length, (peerOctets a p)[before + i]? = some (some (d.getD i 0)) ∧
        (before + i, d.getD i 0) ∈ acceptedBytes a p
    | _ => True

/- RFC 9293 §3.1, verbatim:

     TCP implementations MUST be prepared to handle
     an illegal option length (e.g., zero); a suggested procedure is to
     reset the connection and log the error cause (MUST-7).
-/

/- RFC 9293 §3.6, verbatim:

   A host MAY implement a "half-duplex" TCP close sequence, so that an
   application that has called CLOSE cannot continue to read data from
   the connection (MAY-1).  If such a host issues a CLOSE call while
   received data is still pending in the TCP connection, or if new data
   is received after CLOSE is called, its TCP implementation SHOULD send
   a RST to show that data was lost (SHLD-3).
-/

end TcpProtoSpec
