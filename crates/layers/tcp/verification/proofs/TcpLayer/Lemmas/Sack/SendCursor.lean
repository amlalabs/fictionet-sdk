import TcpLayer.Lemmas.Sack.SkipSacked

/-! # Where the next segment starts (`SendCursor`)

HighRxt (RFC 6675 section 2) is never past SND.NXT, and SND.NXT is never on text that the peer reported since the
timeout: "the data sender will skip that segment during any later retransmission" (RFC 2018 section 5). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec.SackRecovery (sacked)

set_option autoImplicit false

namespace TcpLayerSackInv

variable {B E : Type} {eR : core.convert.AsRef E (Slice assemble.Run)}
  {eM : core.convert.AsMut E (Slice assemble.Run)} {lw : PoolProofs.Lawful eR eM} {row next : conn.Conn B E}

/-- The peer has not acknowledged our SYN: no text has gone. -/
def Unanswered (row : conn.Conn B E) : Prop := row.state = .SynSent ∨ row.state = .SynReceived

/-- HighRxt is at or below SND.NXT, and at or below ISS until the peer acknowledges our SYN: a repeated SYN takes
SND.NXT back to ISS. It is not set before our SYN goes: the ISS is chosen then. -/
structure SendMark (row : conn.Conn B E) : Prop where
  mark : row.send_cold.rxt.val ≤ row.send.next.val
  unanswered : Unanswered row → row.send_cold.rxt.val ≤ row.send.iss.val
  unsent : Unanswered row → row.send.max = row.send.iss → row.send_cold.rxt = 0#u64

/-- `SendMark`, and the scoreboard does not hold the octet at SND.NXT. -/
structure SendCursor (lw : PoolProofs.Lawful eR eM) (row : conn.Conn B E) : Prop extends SendMark row where
  free : row.send.next.val < row.send.max.val →
    sacked (boardOf (lw.view row.sacked.rows) row.sacked.len) row.send.next.val = false

theorem Unanswered.of_state (state : next.state = row.state) (unanswered : Unanswered next) : Unanswered row := by
  rwa [Unanswered, state] at unanswered

theorem SendMark.of_same (old : SendMark row) (state : Unanswered next → Unanswered row)
    (iss : next.send.iss = row.send.iss) (sndNext : row.send.next.val ≤ next.send.next.val)
    (sent : next.send.max = next.send.iss → row.send.max = row.send.iss)
    (rxt : next.send_cold.rxt = row.send_cold.rxt) : SendMark next where
  mark := by rw [rxt]; exact old.mark.trans sndNext
  unanswered syn := by rw [rxt, iss]; exact old.unanswered (state syn)
  unsent syn none := by rw [rxt]; exact old.unsent (state syn) (sent none)

/-- A retransmission timeout takes HighRxt to SND.UNA. -/
theorem SendMark.of_una (rxt : row.send_cold.rxt = row.send.una) (sndNext : row.send.una.val ≤ row.send.next.val)
    (outstanding : row.send.una.val < row.send.max.val) (syn : Unanswered row → row.send.una = row.send.iss) :
    SendMark row where
  mark := by rwa [rxt]
  unanswered unanswered := by rw [rxt, syn unanswered]
  unsent unanswered none := by rw [none, syn unanswered] at outstanding; exact absurd outstanding (Nat.lt_irrefl _)

/-- Nothing was sent again yet. -/
theorem SendMark.of_zero (rxt : row.send_cold.rxt = 0#u64) : SendMark row where
  mark := by rw [rxt]; exact Nat.zero_le _
  unanswered _ := by rw [rxt]; exact Nat.zero_le _
  unsent _ _ := rxt

/-- The peer has acknowledged our SYN. -/
theorem SendMark.of_answered (answered : ¬ Unanswered row) (mark : row.send_cold.rxt.val ≤ row.send.next.val) :
    SendMark row :=
  ⟨mark, (absurd · answered), (absurd · answered)⟩

/-- The scoreboard holds no octet at SND.MAX or past it. -/
theorem SackBoardInv.unsacked_at_max (board : SackBoardInv lw row) {position : Nat}
    (past : row.incarnation.send.max.val ≤ position) :
    sacked (boardOf (lw.view row.sacked.rows) row.sacked.len) position = false :=
  List.any_eq_false.mpr fun run member inside => by
    have within := (board.within run member).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at inside
    omega

/-- The scoreboard never holds the octet at SND.UNA. -/
theorem SackBoardInv.unsacked_at_una (board : SackBoardInv lw row) :
    sacked (boardOf (lw.view row.sacked.rows) row.sacked.len) row.incarnation.send.una.val = false :=
  List.any_eq_false.mpr fun run member inside => by
    have above := board.above run member
    simp only [Bool.and_eq_true, decide_eq_true_eq] at inside
    omega

/-- An empty scoreboard holds no octet. -/
theorem sacked_empty (empty : row.sacked.len.val = 0) (position : Nat) :
    sacked (boardOf (lw.view row.sacked.rows) row.sacked.len) position = false := by
  simp [boardOf, empty, sacked]

theorem SendCursor.of_empty (empty : row.sacked.len.val = 0) (mark : SendMark row) : SendCursor lw row :=
  ⟨mark, fun _ => sacked_empty empty _⟩

/-- SND.NXT at SND.MAX, or past it. -/
theorem SendCursor.of_max (atMax : row.send.max.val ≤ row.send.next.val)
    (mark : SendMark row) : SendCursor lw row :=
  ⟨mark, fun inside => absurd inside (Nat.not_lt.mpr atMax)⟩

/-- A step that keeps ISS, SND.NXT, SND.MAX, HighRxt and the scoreboard. -/
theorem SendCursor.of_positions (old : SendCursor lw row) (state : Unanswered next → Unanswered row)
    (iss : next.send.iss = row.send.iss) (sndNext : next.send.next = row.send.next)
    (max : next.send.max = row.send.max) (rxt : next.send_cold.rxt = row.send_cold.rxt)
    (board : next.sacked = row.sacked) : SendCursor lw next :=
  ⟨old.toSendMark.of_same state iss (by rw [sndNext]) (by rw [max, iss]; exact id) rxt,
    by rw [sndNext, max, board]; exact old.free⟩

theorem SendCursor.of_same (old : SendCursor lw row) (state : Unanswered next → Unanswered row)
    (send : next.send = row.send) (rxt : next.send_cold.rxt = row.send_cold.rxt)
    (board : next.sacked = row.sacked) : SendCursor lw next :=
  old.of_positions state (congrArg (·.iss) send) (congrArg (·.next) send) (congrArg (·.max) send) rxt board

/-- Our SYN goes again: SND.NXT is back at ISS. -/
theorem SendCursor.of_repeated_syn (old : SendCursor lw row) (board : SackBoardInv lw row) (syn : Unanswered row)
    (una : row.send.una = row.send.iss) (sndNext : next.send.next = row.send.iss) (iss : next.send.iss = row.send.iss)
    (max : next.send.max = row.send.max) (rxt : next.send_cold.rxt = row.send_cold.rxt)
    (sackedSame : next.sacked = row.sacked) : SendCursor lw next where
  mark := by rw [rxt, sndNext]; exact old.unanswered syn
  unanswered _ := by rw [rxt, iss]; exact old.unanswered syn
  unsent _ none := by rw [rxt]; exact old.unsent syn (by rw [← max, none, iss])
  free _ := by rw [sackedSame, sndNext, ← una]; exact board.unsacked_at_una

end TcpLayerSackInv
