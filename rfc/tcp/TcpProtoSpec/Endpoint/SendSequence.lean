import TcpProtoSpec.Endpoint.Settings

namespace TcpProtoSpec

variable {Message : Type}

/-! ## Sequence positions -/

/- RFC 9293 §3.4.3, verbatim:

  which data is new and which is old.  Remember that each segment is
  bound to as many consecutive sequence numbers as there are octets of
  data and SYN or FIN flags in the segment.
-/

/-- A sent segment occupies position `y`: its SYN, data octets and FIN
(RFC 9293 §3.4, "each segment is bound to as many consecutive sequence
numbers as there are octets of data and SYN or FIN flags in the segment"). -/
def occupies (s : Segment) (y : UInt32) : Bool := inRange32 s.header.seq s.segLen y

/-- Position `y` was sent and not yet acknowledged: SND.UNA =< y < SND.NXT. -/
def outstanding (st : SndState) (y : UInt32) : Bool :=
  st.iss.isSome && inRange32 st.una (st.nxt - st.una).toNat y

/-- A segment that counts as a transmission of the stream: not an <RST> and
not a keep-alive (§3.8.4: a keep-alive "generally contains SEG.SEQ =
SND.NXT-1", outside the stream). -/
def streamSend (a : Agreed) (p : List Event) (s : Segment) : Bool :=
  !s.header.flags.rst && !keepAliveForm (sndState a p) s

/-- The segment retransmits position `y`: it occupies a position already
sent and not yet acknowledged. -/
def retransmits (a : Agreed) (p : List Event) (s : Segment) (y : UInt32) : Bool :=
  streamSend a p s && occupies s y && outstanding (sndState a p) y

/-- A retransmission occupies a position already outstanding in the stream. -/
theorem retransmits_eq_true_iff (a : Agreed) (p : List Event) (s : Segment) (y : UInt32) :
    retransmits a p s y = true ↔
      streamSend a p s = true ∧ occupies s y = true ∧ outstanding (sndState a p) y = true := by
  simp only [retransmits, Bool.and_eq_true, and_assoc]

/-- The earliest position not yet acknowledged, SND.UNA, if anything is
outstanding. -/
def earliestOutstanding (a : Agreed) (p : List Event) : Option UInt32 :=
  let st := sndState a p
  if st.iss.isSome && st.una != st.nxt then some st.una else none

/- RFC 9293 §3.8.6.2.1, verbatim:

  The "usable window" is:

     U = SND.UNA + SND.WND - SND.NXT

  i.e., the offered window less the amount of data sent but not
  acknowledged.  If D is the amount of data queued in the sending TCP
  endpoint but not yet sent, then the following set of rules is
  recommended.
-/

/- RFC 9293 §3.9.1.2, verbatim:

  This call causes the data contained in the indicated user buffer to
  be sent on the indicated connection.
-/

/- RFC 9293 §3.9.1.2, verbatim:

  A more sophisticated
  implementation would return immediately to allow the process to run
  concurrently with network I/O, and, furthermore, to allow multiple
  SENDs to be in progress.  Multiple SENDs are served in first come,
  first served order, so the TCP endpoint will queue those it cannot
  service immediately.
-/

/-- The application's CLOSE call. -/
def Entry.closeCall : Entry Message → Bool
  | .user _ .close => true
  | _ => false

/-- The octets the application gave SEND, in the order of the calls: "Multiple
SENDs are served in first come, first served order" (§3.9.1.2). -/
def sendStream (tr : List (Entry Message)) : Bytes :=
  (tr.filterMap fun e => match e with
    | .user _ (.send d _ _) => some d
    | _ => none).flatten

/-- Data octets the application gave SEND (RFC 9293 §3.8.6.2.1, "D is the
amount of data queued in the sending TCP endpoint but not yet sent", is
these less the octets sent, `queued`). -/
def written (tr : List (Entry Message)) : Nat := (sendStream tr).length

/-- New data octets the segment sends: octets never sent before in this
sequence cycle. -/
def newOctets (a : Agreed) (p : List Event) (s : Segment) : Nat :=
  if streamSend a p s then
    ((List.range s.data.length).filter fun i => !sentBefore a p (s.firstDataSeq + UInt32.ofNat i)).length
  else 0

/-- New data octets sent in the log. -/
def sentNew (a : Agreed) (tr : List (Entry Message)) : Nat :=
  ((prefixes tr).map fun pe => match pe.2 with
    | .sent x _ => newOctets a (proj pe.1) x.seg
    | _ => 0).sum

def queued (a : Agreed) (tr : List (Entry Message)) : Nat := written tr - sentNew a tr

end TcpProtoSpec
