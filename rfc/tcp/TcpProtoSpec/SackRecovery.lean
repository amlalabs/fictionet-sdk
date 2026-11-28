module

@[expose] public section

/-!
# RFC 6675: loss recovery from the SACK scoreboard

The sender's routines of RFC 6675 §4 (`IsLost`, `SetPipe`, `NextSeg` rule 1)
and the steps of §5 that use them (step C and its parts C.2 and C.4), each
as a definition or a rule over the scoreboard, with a positive and a
negative witness for each.

Sequence numbers are counted without wrapping (`Nat`). RFC 6675 names the
highest octet of each kind; this module names the next one, which needs no
subtraction:

* `una` is HighACK + 1 ("HighACK is the sequence number of the highest byte
  of data that has been cumulatively ACKed"),
* `max` is HighData + 1 ("HighData is the highest sequence number
  transmitted"),
* `rxt` is HighRxt + 1 ("HighRxt is the highest sequence number which has
  been retransmitted during the current loss recovery phase"), and `una`
  when nothing was ("Set HighRxt to HighACK", §5 step 3.1).

So "the sequence space between HighACK and HighData" is `una ≤ s < max`, and
"S1 <= HighRxt" is `s < rxt`.

The bounds RFC 5681 sets on cwnd and ssthresh in the same events are
`TcpProtoSpec.CongestionStepOk` and `TcpProtoSpec.CwndBoundOk`; RFC 6582's
`recover` and the end of fast recovery are `TcpProtoSpec.NewReno`.

| RFC section | Requirement | Definition |
| --- | --- | --- |
| 6675 §3 | The scoreboard: which octets were SACKed | `Board`, `sacked`, `Apart` |
| 6675 §4 `IsLost` | Lost: 3 discontiguous SACKed sequences above, or more than 2 * SMSS octets SACKed above | `runsAbove`, `octetsAbove`, `isLost` |
| 6675 §4 `SetPipe` | Each octet not SACKed counts once unless lost, and once more when retransmitted | `pipe`, `PipeOk` |
| 6675 §4 `NextSeg` (1) | The smallest octet not SACKed that is past HighRxt, below the highest SACKed octet, and lost; a segment of up to SMSS from it | `Rule1`, `NextSeg1Ok` |
| 6675 §5 (C) | Transmit only when cwnd - pipe >= 1 SMSS | `RoomOk` |
| 6675 §5 (C.2) | HighRxt follows a retransmitted segment | `RetransmittedOk` |
| 6675 §5 (C.4) | pipe grows by the octets transmitted | `PipeSentOk` |
-/

namespace TcpProtoSpec.SackRecovery

/-! ## The scoreboard (RFC 6675 §3) -/

/- RFC 6675 §3, verbatim:

   Note that this document refers to keeping account of (marking)
   individual octets of data transferred across a TCP connection.  A
   real-world implementation of the scoreboard would likely prefer to
   manage this data as sequence number ranges.  The algorithms presented
   here allow this, but require the ability to mark arbitrary sequence
   number ranges as having been selectively acknowledged.
-/

/-- The scoreboard as sequence number ranges: each `(start, stop)` marks
the octets `start ≤ s < stop` as selectively acknowledged. -/
abbrev Board := List (Nat × Nat)

/-- Whether octet `s` is marked SACKed. -/
def sacked (b : Board) (s : Nat) : Bool :=
  b.any fun r => decide (r.1 ≤ s) && decide (s < r.2)

/-- The ranges are "discontiguous SACKed sequences" (RFC 6675 §4): none is
empty, they are in order, and an octet that is not SACKed lies between each
two. -/
def Apart : Board → Prop
  | [] => True
  | [r] => r.1 < r.2
  | r :: q :: rest => r.1 < r.2 ∧ r.2 < q.1 ∧ Apart (q :: rest)

instance : (b : Board) → Decidable (Apart b)
  | [] => isTrue trivial
  | [r] => inferInstanceAs (Decidable (r.1 < r.2))
  | r :: q :: rest =>
    have := instDecidableApart (q :: rest)
    inferInstanceAs (Decidable (r.1 < r.2 ∧ r.2 < q.1 ∧ Apart (q :: rest)))

/-! ## `IsLost` (RFC 6675 §4) -/

/- RFC 6675 §4, verbatim:

   IsLost (SeqNum):

      This routine returns whether the given sequence number is
      considered to be lost.  The routine returns true when either
      DupThresh discontiguous SACKed sequences have arrived above
      'SeqNum' or more than (DupThresh - 1) * SMSS bytes with sequence
      numbers greater than 'SeqNum' have been SACKed.  Otherwise, the
      routine returns false.
-/

/- RFC 6675 §2, verbatim:

   We define a variable "DupThresh" that holds the number of duplicate
   acknowledgments required to trigger a retransmission.  Per [RFC5681],
   this threshold is defined to be 3 duplicate acknowledgments.
-/

/-- RFC 6675 §2: "Per [RFC5681], this threshold is defined to be 3
duplicate acknowledgments." -/
def dupThresh : Nat := 3

/-- The "discontiguous SACKed sequences" that "have arrived above" `s`:
the ranges with an octet greater than `s`. -/
def runsAbove (b : Board) (s : Nat) : Nat :=
  (b.filter fun r => decide (max r.1 (s + 1) < r.2)).length

/-- The "bytes with sequence numbers greater than" `s` that "have been
SACKed". -/
def octetsAbove (b : Board) (s : Nat) : Nat :=
  (b.map fun r => r.2 - max r.1 (s + 1)).sum

/-- RFC 6675 §4 `IsLost (SeqNum)`: "true when either DupThresh
discontiguous SACKed sequences have arrived above 'SeqNum' or more than
(DupThresh - 1) * SMSS bytes with sequence numbers greater than 'SeqNum'
have been SACKed. Otherwise, the routine returns false." The octet rule
counts only with a positive SMSS, as the endpoint's `sackIsLost` (with an
SMSS of zero no segment fits, and "(DupThresh - 1) * SMSS bytes" measures
nothing). -/
def isLost (b : Board) (smss s : Nat) : Bool :=
  decide (dupThresh ≤ runsAbove b s) ||
    (decide (0 < smss) && decide ((dupThresh - 1) * smss < octetsAbove b s))

/-! ## `SetPipe` (RFC 6675 §4) -/

/- RFC 6675 §4, verbatim:

   SetPipe ():

      This routine traverses the sequence space from HighACK to HighData
      and MUST set the "pipe" variable to an estimate of the number of
      octets that are currently in transit between the TCP sender and
      the TCP receiver.  After initializing pipe to zero, the following
      steps are taken for each octet 'S1' in the sequence space between
      HighACK and HighData that has not been SACKed:

      (a) If IsLost (S1) returns false:

         Pipe is incremented by 1 octet.
-/

/- RFC 6675 §4, verbatim:

      (b) If S1 <= HighRxt:

         Pipe is incremented by 1 octet.
-/

/-- What one octet `s` that "has not been SACKed" adds to pipe: "(a) If
IsLost (S1) returns false: Pipe is incremented by 1 octet", and "(b) If S1
<= HighRxt: Pipe is incremented by 1 octet". -/
def octetPipe (b : Board) (smss rxt s : Nat) : Nat :=
  (if isLost b smss s then 0 else 1) + (if s < rxt then 1 else 0)

/-- RFC 6675 §4 `SetPipe ()`: "After initializing pipe to zero, the
following steps are taken for each octet 'S1' in the sequence space between
HighACK and HighData that has not been SACKed". -/
def pipe (b : Board) (smss una max rxt : Nat) : Nat :=
  (((List.range' una (max - una)).filter fun s => !sacked b s).map (octetPipe b smss rxt)).sum

/-- The pipe variable holds what `SetPipe ()` "MUST set" it to. -/
def PipeOk (b : Board) (smss una max rxt p : Nat) : Prop := p = pipe b smss una max rxt

instance (b : Board) (smss una max rxt p : Nat) : Decidable (PipeOk b smss una max rxt p) :=
  inferInstanceAs (Decidable (p = pipe b smss una max rxt))

/-! ## `NextSeg` rule 1 (RFC 6675 §4) -/

/- RFC 6675 §4, verbatim:

      (1) If there exists a smallest unSACKed sequence number 'S2' that
          meets the following three criteria for determining loss, the
          sequence range of one segment of up to SMSS octets starting
          with S2 MUST be returned.

          (1.a) S2 is greater than HighRxt.

          (1.b) S2 is less than the highest octet covered by any
                received SACK.

          (1.c) IsLost (S2) returns true.
-/

/-- "the highest octet covered by any received SACK", plus one (zero with
no SACK). -/
def highestSacked (b : Board) : Nat := (b.map (·.2)).foldl max 0

/-- An outstanding "unSACKed sequence number" that "meets the following
three criteria for determining loss": "(1.a) S2 is greater than HighRxt",
"(1.b) S2 is less than the highest octet covered by any received SACK",
"(1.c) IsLost (S2) returns true". -/
def Rule1 (b : Board) (smss una max rxt s : Nat) : Prop :=
  una ≤ s ∧ s < max ∧ sacked b s = false ∧
  rxt ≤ s ∧ s + 1 < highestSacked b ∧ isLost b smss s = true

instance (b : Board) (smss una max rxt s : Nat) : Decidable (Rule1 b smss una max rxt s) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

/-- RFC 6675 §4 `NextSeg ()` rule (1): a segment of `len` octets from
`start` is "one segment of up to SMSS octets starting with S2", "a smallest
unSACKed sequence number 'S2' that meets the following three criteria". -/
def NextSeg1Ok (b : Board) (smss una max rxt start len : Nat) : Prop :=
  Rule1 b smss una max rxt start ∧
  (∀ s, s < start → ¬ Rule1 b smss una max rxt s) ∧
  0 < len ∧ len ≤ smss

/-! ## Step C (RFC 6675 §5) -/

/- RFC 6675 §5, verbatim:

   (C) If cwnd - pipe >= 1 SMSS, the sender SHOULD transmit one or more
       segments as follows:
-/

/- RFC 6675 §5, verbatim:

       (4.2) ssthresh = cwnd = (FlightSize / 2)
-/

/-- RFC 6675 §5 step (C): "If cwnd - pipe >= 1 SMSS", with the cwnd of
loss recovery, which step (4.2) sets with ssthresh ("ssthresh = cwnd =
(FlightSize / 2)") and no later step changes. -/
def RoomOk (cwnd p smss : Nat) : Prop := smss ≤ cwnd - p

instance (cwnd p smss : Nat) : Decidable (RoomOk cwnd p smss) :=
  inferInstanceAs (Decidable (smss ≤ cwnd - p))

/- RFC 6675 §5, verbatim:

       (C.2) If any of the data octets sent in (C.1) are below HighData,
             HighRxt MUST be set to the highest sequence number of the
             retransmitted segment unless NextSeg () rule (4) was
             invoked for this retransmission.
-/

/-- RFC 6675 §5 step (C.2): after a retransmission of `len` octets from
`start`, "HighRxt MUST be set to the highest sequence number of the
retransmitted segment". -/
def RetransmittedOk (start len rxt' : Nat) : Prop := rxt' = start + len

/- RFC 6675 §5, verbatim:

       (C.4) The estimate of the amount of data outstanding in the
             network must be updated by incrementing pipe by the number
             of octets transmitted in (C.1).
-/

/-- RFC 6675 §5 step (C.4): pipe is updated "by incrementing pipe by the
number of octets transmitted". -/
def PipeSentOk (p len p' : Nat) : Prop := p' = p + len

/-! ## Witnesses -/

section Witnesses

/-- An example scoreboard with `una = 10` and `max = 24`: three runs,
`[12, 14)`, `[16, 18)` and `[20, 22)`. The holes are `[10, 12)`,
`[14, 16)`, `[18, 20)` and `[22, 24)`. With SMSS 2 every run and hole is
one segment. -/
def exBoard : Board := [(12, 14), (16, 18), (20, 22)]

/-- Positive witness: the example's ranges are discontiguous SACKed
sequences. -/
theorem witness_apart_pos : Apart exBoard := by decide

/-- Negative witness: two ranges that touch are one SACKed sequence, not
two. -/
theorem witness_apart_neg : ¬ Apart [(12, 14), (14, 16)] := by decide

/-- Positive witness: octet 13 is SACKed; 15 is not. -/
theorem witness_sacked_pos : sacked exBoard 13 = true ∧ sacked exBoard 15 = false := by decide

/-- Negative witness: the octet at a range's end is not SACKed. -/
theorem witness_sacked_neg : ¬ (sacked exBoard 14 = true) := by decide

/-- Positive witness (first disjunct): octet 11 has three discontiguous
SACKed sequences above it, so it is lost, though only 6 octets are SACKed
above it when SMSS is 8. -/
theorem witness_is_lost_runs_pos :
    runsAbove exBoard 11 = 3 ∧ octetsAbove exBoard 11 = 6 ∧ isLost exBoard 8 11 = true := by
  decide

/-- Positive witness (second disjunct): octet 15 has only two sequences
above it, and is lost with SMSS 1 because more than 2 octets (4) are SACKed
above it. -/
theorem witness_is_lost_octets_pos :
    runsAbove exBoard 15 = 2 ∧ octetsAbove exBoard 15 = 4 ∧ isLost exBoard 1 15 = true := by
  decide

/-- Negative witness: with SMSS 2, octet 15 has two sequences and exactly
2 * SMSS octets above it, which is not "more than (DupThresh - 1) * SMSS":
it is not lost. Octet 23, with nothing above it, is not lost either. -/
theorem witness_is_lost_neg : isLost exBoard 2 15 = false ∧ isLost exBoard 2 23 = false := by
  decide

/-- Negative witness: with SMSS 0, octet 15 has two sequences and 4 octets
SACKed above it; the octet rule does not count, so it is not lost. -/
theorem witness_is_lost_zero_smss : isLost exBoard 0 15 = false := by
  decide

/-- Positive witness: `SetPipe` on the example with SMSS 2 and the first
hole retransmitted (`rxt = 12`). The hole `[10, 12)` is lost and
retransmitted (2); `[14, 16)`, `[18, 20)` and `[22, 24)` are not lost (6):
pipe is 8. -/
theorem witness_pipe_pos : PipeOk exBoard 2 10 24 12 8 := by decide

/-- Positive witness: nothing retransmitted (`rxt = una`): the lost hole
`[10, 12)` adds nothing, pipe is 6. -/
theorem witness_pipe_none_retransmitted_pos : PipeOk exBoard 2 10 24 10 6 := by decide

/-- Negative witness: counting the SACKed octets with the rest (14, the
whole flight), or the lost hole that was not retransmitted (8), is not
`SetPipe`. -/
theorem witness_pipe_neg :
    ¬ PipeOk exBoard 2 10 24 10 14 ∧ ¬ PipeOk exBoard 2 10 24 10 8 := by decide

/-- Positive witness: with nothing retransmitted, the next segment by rule
(1) starts at octet 10, the smallest lost one, and is up to SMSS long. -/
theorem witness_next_seg_pos : NextSeg1Ok exBoard 2 10 24 10 10 2 := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  intro s hs h
  have := h.1
  omega

/-- Positive witness: once `[10, 12)` was retransmitted (`rxt = 12`), no
octet meets rule (1): the hole `[14, 16)` is past HighRxt and below the
highest SACKed octet but is not lost with SMSS 2. -/
theorem witness_next_seg_none_pos : ¬ ∃ s, Rule1 exBoard 2 10 24 12 s := by
  rintro ⟨s, h⟩
  have hb : s < 24 := h.2.1
  have all : ∀ t, t < 24 → ¬ Rule1 exBoard 2 10 24 12 t := by decide
  exact all s hb h

/-- Negative witness (1.a): a segment at octet 10 again after it was
retransmitted is rejected. -/
theorem witness_next_seg_retransmitted_neg : ¬ NextSeg1Ok exBoard 2 10 24 12 10 2 := by
  intro h
  have := h.1.2.2.2.1
  omega

/-- Negative witness (1.c): a segment at octet 14, which is not lost with
SMSS 2, is rejected. -/
theorem witness_next_seg_not_lost_neg : ¬ NextSeg1Ok exBoard 2 10 24 10 14 2 := by
  intro h
  exact absurd h.1.2.2.2.2.2 (by decide)

/-- Negative witness (smallest): with SMSS 1 the holes at 10 and 14 are
both lost; a segment at 14 while 10 was not retransmitted is rejected. -/
theorem witness_next_seg_smallest_neg : ¬ NextSeg1Ok exBoard 1 10 24 10 14 1 := by
  intro h
  exact h.2.1 10 (by omega) (by decide)

/-- Negative witness (length): a segment of more than SMSS octets is
rejected. -/
theorem witness_next_seg_length_neg : ¬ NextSeg1Ok exBoard 2 10 24 10 10 3 := by
  intro h
  have := h.2.2.2
  omega

/-- Positive witness: cwnd 10 and pipe 8 leave one SMSS of 2. -/
theorem witness_room_pos : RoomOk 10 8 2 := by decide

/-- Negative witness: cwnd 10 and pipe 9 leave less than one SMSS; and a
pipe above cwnd leaves none. -/
theorem witness_room_neg : ¬ RoomOk 10 9 2 ∧ ¬ RoomOk 10 14 2 := by decide

/-- Positive witness: after retransmitting `[10, 12)`, HighRxt + 1 is 12. -/
theorem witness_retransmitted_pos : RetransmittedOk 10 2 12 := by
  unfold RetransmittedOk; rfl

/-- Negative witness: leaving HighRxt where it was is rejected. -/
theorem witness_retransmitted_neg : ¬ RetransmittedOk 10 2 10 := by
  unfold RetransmittedOk; omega

/-- Positive witness: pipe 6 and 2 octets sent make pipe 8, which is what
`SetPipe` then computes (`witness_pipe_pos`). -/
theorem witness_pipe_sent_pos : PipeSentOk 6 2 8 := by
  unfold PipeSentOk; rfl

/-- Negative witness: a pipe left unchanged after sending is rejected. -/
theorem witness_pipe_sent_neg : ¬ PipeSentOk 6 2 6 := by
  unfold PipeSentOk; omega

end Witnesses

end TcpProtoSpec.SackRecovery
