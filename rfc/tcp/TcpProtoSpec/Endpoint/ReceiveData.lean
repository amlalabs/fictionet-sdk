import TcpProtoSpec.Core.RecvOctets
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
