import TcpEngineSpec.Inner

/-!
# Two bounds no step keeps (T0 07:44, ruling 5 (b))

Ruling 5 (b) placed two bounds in `Tcb.SendFacts`, which every step keeps
from a state with `Tcb.Wf` and `Tcb.Carried` alone: `ssthresh < 2 ^ 61` and
`limitedSent ≤ limitedAllowance`, and said that if a step breaks either,
that word is tested by `Engine.Spent` exactly as `bytesAcked` is. Both
break, so `Engine.Spent` (Room.lean) and the Rust `Tcb::spent` test both.

- The threshold: a retransmission timeout sets ssthresh to half the flight
  (RFC 5681 section 3.1, equation (4)), and neither `Tcb.Wf` nor
  `Tcb.Carried` bounds the flight. `thresholdWitness` has a flight of
  `2 ^ 63`, and its poll sets ssthresh to `2 ^ 62`.
- The limited-transmit count: `dispatch` adds the octets beyond cwnd
  (`beyondCwnd`), which the form does not tie to the flight.
  `limitedWitness` is `Inner` (margin and window bounds included), has
  sent one octet by limited transmit with an allowance of one, and is
  inside cwnd again; a send of eleven octets puts one more beyond cwnd.
-/

namespace TcpSpec

set_option autoImplicit false
set_option pp.structureInstances false

private def thresholdWitness : Tcb :=
  { state := .established, iss := 2 ^ 32, sndUna := 2 ^ 32 + 1,
    sndNext := 2 ^ 32 + 1 + 2 ^ 63,
    outstanding := [{ start := 2 ^ 32 + 1, data := [0] }],
    retransmitAt := some 0 }

example : thresholdWitness.Wf ∧ thresholdWitness.Carried ∧
    thresholdWitness.congestion.ssthresh < 2 ^ 61 ∧
    ¬ (poll thresholdWitness {}).1.congestion.ssthresh < 2 ^ 61 := by
  refine ⟨?_, ?_, by decide, by decide⟩
  · norm_num [thresholdWitness, Tcb.Wf, Tcb.SentFits, Tcb.SequenceWf, Sent.length,
      Tcb.WindowWf, Tcb.WindowFits, Tcb.HeldWf, Tcb.PhaseWf, beforeEstablished,
      honoredWindow, largestWindow]
  · norm_num [thresholdWitness, Tcb.Carried, Tcb.Opened, Tcb.Unacked, holdsSequence,
      Tcb.IssBelow, Tcb.SackSafe, Tcb.HistOk, Tcb.DeferredNoSack, Tcb.DeferredMore,
      Tcb.ScaleWord, Tcb.SynText, Tcb.PendingSyn, Tcb.SendFacts, Tcb.SendOut, Tcb.MssWord,
      Tcb.TextShort, Tcb.SendHigh, Tcb.SacksSep, Tcb.AllowanceWord, Tcb.SentOrder, Tcb.UpQueued, beforeEstablished, Scoreboard.Sep]

private def limitedWitness : Tcb :=
  { state := .established, iss := 2 ^ 32, sndUna := 2 ^ 32 + 1, sndNext := 2 ^ 32 + 1,
    sndWindow := 100, unsent := List.replicate 11 0,
    congestion := { cwnd := 10, duplicateAcks := 1, limitedAllowance := 1, limitedSent := 1 } }

example : Inner ({} : Choice) 0 limitedWitness ∧
    limitedWitness.congestion.limitedSent ≤ limitedWitness.congestion.limitedAllowance ∧
    ¬ (dispatch limitedWitness {} 11).1.congestion.limitedSent ≤
      (dispatch limitedWitness {} 11).1.congestion.limitedAllowance := by
  refine ⟨?_, by decide, by decide⟩
  constructor <;>
    norm_num [limitedWitness, Tcb.Wf, Tcb.SentFits, Tcb.SequenceWf, Sent.length,
      Tcb.WindowWf, Tcb.WindowFits, Tcb.HeldWf, Tcb.PhaseWf, beforeEstablished,
      honoredWindow, largestWindow, Allowed, Tcb.Within, innerSlack, horizon,
      Tcb.Carried, Tcb.Opened, Tcb.Unacked, holdsSequence, Tcb.IssBelow,
      Tcb.SackSafe, Tcb.HistOk, Tcb.DeferredNoSack, Tcb.DeferredMore, Tcb.ScaleWord,
      Tcb.SynText, Tcb.PendingSyn, Tcb.SendFacts, Tcb.SendOut, Tcb.MssWord, Tcb.TextShort,
      Tcb.SendHigh, Tcb.SacksSep, Tcb.AllowanceWord, Tcb.SentOrder, Tcb.UpQueued, beforeEstablished, Scoreboard.Sep]

end TcpSpec
