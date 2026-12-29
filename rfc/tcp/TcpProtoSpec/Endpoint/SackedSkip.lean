import TcpProtoSpec.Endpoint.LossDetection

/-! # Text the peer has reported is not sent again

RFC 2018 §5, verbatim:

   After the SACKed bit is turned on (as the result of processing a
   received SACK option), the data sender will skip that segment during
   any later retransmission.  Any segment that has the SACKed bit turned
   off and is less than the highest SACKed segment is available for
   retransmission.

RFC 6675 §4, `NextSeg ()`, picks only unSACKed text: rule (1) "a smallest
unSACKed sequence number 'S2'", rule (3) "an unSACKed sequence number 'S3'",
and rule (2) text not sent before.

RFC 6675 §4, `Update ()`, verbatim:

      Given the information provided in an ACK, each octet that is
      cumulatively ACKed or SACKed should be marked accordingly in the
      scoreboard data structure, and the total number of octets SACKed
      should be recorded.

Three things neither RFC settles.

How much a sender can hold. A host holds a number of runs of reported text
for each connection. A block that touches no run it holds, when every place
is taken, is not held, and its text may go again; a block that comes when a
place is free is held, whatever was not held before it.

A block that begins at or below the SND.UNA its own ACK sets. It marks
nothing, as in Linux 6.12, which moves `snd_una` first and then accepts a
block only if it begins above it (`tcp_is_sackblock_valid`).

SND.UNA stops inside a run the sender holds, or at its first octet. The
peer's own ACK then says it lacks an octet it had reported: the report is
void (RFC 2018 §8: "The data receiver MAY elect not to keep data which it
has reported in a SACK option"), that run is no longer held,
and its text may go again. No other run is touched. RFC 2018 §5 meets
reneging by the timeout alone, and Linux 6.12 keeps its marks until a timer
of max(RTT/2, 10 ms) and clears them then (`tcp_check_sack_reneging`,
`tcp_timeout_mark_lost`); sending at once is this stack's own choice
(`DEVIATIONS.md`). -/

namespace TcpProtoSpec

variable {Message : Type}

/-- Whether two blocks neither overlap nor touch. -/
def SackBlock.apart (b c : SackBlock) : Bool := lt32 b.right c.left || lt32 c.right b.left

/-- The least block that holds both. -/
def SackBlock.join (b c : SackBlock) : SackBlock :=
  ⟨if lt32 c.left b.left then c.left else b.left, if lt32 b.right c.right then c.right else b.right⟩

/-- A sender with `places` places takes the block `b` into the runs it holds: `b` becomes one
run with every run it overlaps or touches; a block that touches none takes a free place; with
no place free it is not held. -/
def sackRunsAdd (places : Nat) (runs : List SackBlock) (b : SackBlock) : List SackBlock :=
  let near := runs.filter fun r => !b.apart r
  if near.isEmpty && places ≤ runs.length then runs
  else near.foldl SackBlock.join b :: runs.filter b.apart

/-- One entry of `sackedRuns`. A retransmission timeout clears the runs (RFC 2018 §5). A
processed ACK first moves SND.UNA: only the runs that begin above it stay. A run that ends at
or below it is acknowledged, and one it stops inside, or at the first octet of, is void.
Then the ACK's valid blocks (`validSackBlocks`, which begin above the new SND.UNA) are added
one by one, in the order the ACK carries them (`sackRunsAdd`), so a place the ACK has freed
is free for its own blocks. -/
def sackRunsStep (places : Nat) (a : Agreed) (runs : List SackBlock)
    (pe : List (Entry Message) × Entry Message) : List SackBlock :=
  match pe.2 with
  | .timerExpired _ => []
  | .received r _ =>
    if r.d.action == .process && r.seg.header.flags.ack then
      let una := (sndState a (proj pe.1 ++ [.received r])).una
      (validSackBlocks a pe.1 r).foldl (sackRunsAdd places)
        (runs.filter fun run => lt32 una run.left)
    else runs
  | _ => runs

/-- The runs of text the peer has reported since the last retransmission timeout that a sender
with `places` places for them holds after the log `tr`. -/
def sackedRuns (places : Nat) (a : Agreed) (tr : List (Entry Message)) : List SackBlock :=
  (prefixes tr).foldl (sackRunsStep places a) []

theorem sackedRuns_snoc (places : Nat) (a : Agreed) (tr : List (Entry Message)) (e : Entry Message) :
    sackedRuns places a (tr ++ [e]) = sackRunsStep places a (sackedRuns places a tr) (tr, e) := by
  unfold sackedRuns
  rw [prefixes_append_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- RFC 2018 §5: "the data sender will skip that segment during any later retransmission".
The segment `x`, sent after the log `tr`, carries no octet of a run the sender holds then
(`sackedRuns`). This is asked of every segment, in loss recovery and outside it. A FIN is no
text: it may go again, with the text before it. -/
def SackedSkipAtSend (places : Nat) (a : Agreed) (tr : List (Entry Message)) (x : Tx) : Prop :=
  ∀ run ∈ sackedRuns places a tr, ∀ y,
    inRange32 x.seg.firstDataSeq x.seg.data.length y = true → (le32 run.left y && lt32 y run.right) = false

/-- `SackedSkipAtSend` for every segment of a connection's log. -/
def SackedSkipOk (places : Nat) (a : Agreed) (tr : List (Entry Message)) : Prop :=
  ∀ pre x m, (pre, Entry.sent x m) ∈ prefixes tr → SackedSkipAtSend places a pre x

end TcpProtoSpec
