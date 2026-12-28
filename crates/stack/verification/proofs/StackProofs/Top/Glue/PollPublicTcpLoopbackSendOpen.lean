import Library
import TcpLayer.Effect.Output.FinGoes
import TcpLayer.Effect.Seq.Constants

/-! # A loopback send window that is open

Between two loopback endpoints no segment past the handshake raises the highest right edge offered:
each new offer is what the octets taken left of the one before. So a row of the exchange has some
SND.WND, and what is left of its window ends at or before that edge. A FIN of such a row goes at once. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace StackGlue.Poll

variable {B E : Type}

/-- SND.WND is not zero, and what is left of the window ends at or before the highest edge offered. -/
def LoopbackSendOpen (send : conn.Sending) : Prop :=
  send.taken ≠ 0#u64 ∧ send.una.val + send.window.val ≤ send.edge.val

namespace LoopbackSendOpen

/-- An offer that is taken opens the window. -/
theorem offer {send : conn.Sending} {ack offered : U64} (taken : send.taken = offered)
    (edge : (core.num.U64.saturating_add ack offered).val ≤ send.edge.val) (window : send.window = offered)
    (una : send.una.val ≤ ack.val) (live : offered ≠ 0#u64) (fits : ack.val + offered.val ≤ U64.max) :
    LoopbackSendOpen send := by
  rw [Library.u64_saturating_add_val, Nat.min_eq_right fits] at edge
  exact ⟨taken ▸ live, by rw [window]; exact Nat.le_trans (Nat.add_le_add_right una _) edge⟩

/-- The offer of the SYN,ACK, 8192 octets from the octet after our SYN, opens the window. -/
theorem first {send : conn.Sending} {ack start offered : U64} {iss : U32} (taken : send.taken = offered)
    (edge : (core.num.U64.saturating_add ack offered).val ≤ send.edge.val) (window : send.window = offered)
    (una : send.una = ack) (next : ack.val = start.val + 1) (place : start.val = seq.CYCLE.val + iss.val)
    (width : offered = 8192#u64) : LoopbackSendOpen send := by
  refine .offer taken edge window (Nat.le_of_eq (congrArg UScalar.val una)) (by rw [width]; decide) ?_
  have small := iss.hBounds
  change iss.val < 4294967296 at small
  rw [width, next, place, seq.CYCLE_val, U64.max_eq]
  change 4294967296 + iss.val + 1 + 8192 ≤ _
  omega

/-- An ACK of octets sent that offers no more than what is left keeps it open. -/
theorem acked {before after : conn.Sending} (opened : LoopbackSendOpen before)
    (edge : after.edge = before.edge) (taken : after.taken ≠ 0#u64)
    (room : after.una.val + after.window.val ≤ before.una.val + before.window.val) :
    LoopbackSendOpen after :=
  ⟨taken, by rw [edge]; exact Nat.le_trans room opened.2⟩

/-- A step that keeps SND.UNA, the window and the offers keeps it open. -/
theorem kept {before after : conn.Sending} {window : U64}
    (opened : before.window = window ∧ LoopbackSendOpen before) (una : after.una = before.una)
    (same : after.window = before.window ∧ after.taken = before.taken ∧ after.edge = before.edge) :
    after.window = window ∧ LoopbackSendOpen after :=
  ⟨same.1.trans opened.1, opened.2.acked same.2.2 (by rw [same.2.1]; exact opened.2.1)
    (Nat.le_of_eq (by rw [una, same.1]))⟩

/-- The FIN of a drained row may go at SND.UNA. -/
theorem fin_due {row : conn.Conn B E} (opened : LoopbackSendOpen row.incarnation.send)
    (window : row.incarnation.send.window ≠ 0#u64) :
    TcpEffect.finDue row row.incarnation.send.una = true := by
  have live : 0 < row.incarnation.send.window.val :=
    Nat.pos_of_ne_zero fun zero => window (UScalar.eq_of_val_eq zero)
  have some_ : 0 < row.incarnation.send.taken.val :=
    Nat.pos_of_ne_zero fun zero => opened.1 (UScalar.eq_of_val_eq zero)
  have edge := opened.2
  have top : row.incarnation.send.edge.val ≤ U64.max := by scalar_tac
  have inWindow : row.incarnation.send.una <
      core.num.U64.saturating_add row.incarnation.send.una row.incarnation.send.taken := by
    rw [UScalar.lt_equiv, Library.u64_saturating_add_val]
    omega
  have inEdge : row.incarnation.send.una < row.incarnation.send.edge := by
    rw [UScalar.lt_equiv]
    omega
  unfold TcpEffect.finDue
  rw [decide_eq_true inWindow, decide_eq_true inEdge]
  rfl

/-- The FIN of a drained row goes with no text before it. -/
theorem fin_goes {row : conn.Conn B E} (opened : LoopbackSendOpen row.incarnation.send)
    (window : row.incarnation.send.window ≠ 0#u64) (fin : row.incarnation.send.fin = .Queued)
    (drained : row.incarnation.send.una = row.incarnation.send.next) :
    TcpEffect.finGoesValue row 0#u64 0#u64 = true := by
  have place : core.num.U64.saturating_add row.incarnation.send.next 0#u64 = row.incarnation.send.una := by
    refine UScalar.eq_of_val_eq ?_
    rw [Library.u64_saturating_add_val, drained]
    exact Nat.min_eq_right (by have := row.incarnation.send.next.hBounds; scalar_tac)
  simp only [TcpEffect.finGoesValue, fin, place, opened.fin_due window, decide_true, Bool.and_self]

end LoopbackSendOpen

/-- The highest edge after an offer is at or after the right edge of that offer. -/
theorem loopback_offer_le_edge (offer edge : U64) :
    offer.val ≤ (if offer > edge then offer else edge : U64).val := by
  split
  next => exact Nat.le_refl _
  next below => exact Nat.le_of_not_lt below

/-- SND.WND after a segment at `position` acknowledging `ack` that offers `offered`, when it leaves the
window line `line`: the offer if the segment set that line, else what it was. -/
def loopbackTakenAfter (taken position ack offered : U64) (line : U64 × U64) : U64 :=
  if line = (position, ack) then offered else taken

theorem loopbackTakenAfter_ne {taken position ack offered : U64} {line : U64 × U64}
    (before : taken ≠ 0#u64) (offer : offered ≠ 0#u64) :
    loopbackTakenAfter taken position ack offered line ≠ 0#u64 := by
  unfold loopbackTakenAfter
  split
  · exact offer
  · exact before

#print axioms LoopbackSendOpen.offer
#print axioms LoopbackSendOpen.first
#print axioms LoopbackSendOpen.kept
#print axioms LoopbackSendOpen.fin_due
#print axioms loopbackTakenAfter_ne

end StackGlue.Poll
