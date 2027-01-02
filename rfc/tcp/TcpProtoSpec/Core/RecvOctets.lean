import TcpProtoSpec.Core.RecvState

/-! # The octets a receiver has taken -/

namespace TcpProtoSpec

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

end TcpProtoSpec
