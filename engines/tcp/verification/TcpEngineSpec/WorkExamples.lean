import TcpEngineSpec.WorkStep

/-!
# The counter moves (check 5)

Closed examples of `stepW`'s exact work on a small connection, checked by
the kernel. They show that the count follows what a step walks: arrivals
that wait in the reassembly queue cost more as it grows, the arrival that
fills the gap and moves the held text costs more still, and an ACK with two
SACK blocks against a queue of four entries has its own exact count.
-/

namespace TcpSpec.Work

set_option autoImplicit false

/-- A one-octet arrival at `seq`, acknowledging 10. -/
private def exArrival (seq : Seq) : Arrival :=
  ⟨message (seq := seq) (ack := some 10) (data := [1]) (window := 1000), false, true, false, false,
    none⟩

/-- An established connection that expects octet 100 next. -/
private def exStart : Tcb :=
  { state := .established, now := 1000, sndUna := 10, sndNext := 10, rcvNext := 100,
    sndWindow := 1000, maxWindow := 1000, rcvWindow := 1000 }

private def exAfter1 : Tcb := (step exStart {} 1000 (.segment (exArrival 103) 0)).1
private def exAfter2 : Tcb := (step exAfter1 {} 1000 (.segment (exArrival 101) 0)).1
private def exAfter3 : Tcb := (step exAfter2 {} 1000 (.segment (exArrival 102) 0)).1

/-- Octets 103, 101 and 102 arrive out of order and are held; octet 100
    fills the gap and moves all four to the reader. Each step's exact work,
    the last larger than the first. -/
example :
    (stepW exStart {} 1000 (.segment (exArrival 103) 0)).2 = 634 ∧
    (stepW exAfter1 {} 1000 (.segment (exArrival 101) 0)).2 = 640 ∧
    (stepW exAfter2 {} 1000 (.segment (exArrival 102) 0)).2 = 646 ∧
    (stepW exAfter3 {} 1000 (.segment (exArrival 100) 0)).2 = 682 ∧
    exAfter3.held.length = 3 ∧
    (step exAfter3 {} 1000 (.segment (exArrival 100) 0)).1.ready.length = 4 := by
  decide +kernel

/-- A sender with four one-octet entries in flight, from 10 to 14. -/
private def exSender : Tcb :=
  { state := .established, now := 1000, sndUna := 10, sndNext := 14, rcvNext := 100,
    sndWindow := 1000, maxWindow := 1000, rcvWindow := 1000, sackPeer := true,
    outstanding := [{ start := 10, data := [1] }, { start := 11, data := [2] },
      { start := 12, data := [3] }, { start := 13, data := [4] }] }

/-- A duplicate ACK of 10 with SACK blocks 11-12 and 13-14. -/
private def exSackAck : Arrival :=
  ⟨message (seq := 100) (ack := some 10) (window := 1000)
    (options := [.sack [⟨11, 12⟩, ⟨13, 14⟩]]), false, true, false, false, none⟩

/-- The ACK's exact work, and the scoreboard it leaves. -/
example :
    (stepW exSender {} 1000 (.segment exSackAck 0)).2 = 894 ∧
    (step exSender {} 1000 (.segment exSackAck 0)).1.peerSacks = [(11, 12), (13, 14)] := by
  decide +kernel

end TcpSpec.Work
