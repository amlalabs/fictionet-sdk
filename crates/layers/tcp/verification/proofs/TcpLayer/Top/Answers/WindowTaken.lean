import TcpLayer.Effect.Arrive.RecordWindow
import TcpLayer.Effect.Arrive.UpdateWindowScaled
import TcpLayer.Effect.Seq.Sub0
import TcpLayer.Top.Answers.NothingToSend

/-! # The send window after a segment, when nothing waits to go out

The peer took octets off the window it offered before and offers what is left of it. SND.WND is then the new offer
whether or not the segment is the newest (RFC 9293 3.10.7.4, SND.WL1 and SND.WL2), and no timer starts. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpEffect

set_option autoImplicit false

namespace TcpLayerAnswers

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- SND.WND is `offered`; a segment that is not older than the last one that set the window sets SND.WL1, SND.WL2 and
the offer taken. -/
def windowTaken (row : conn.Conn B E) (position ack offered : U64) : conn.Conn B E :=
  { row with
    incarnation.send :=
      if updateWindowNewer row position ack then
        { row.incarnation.send with window := offered, wl1 := position, wl2 := ack, taken := offered }
      else { row.incarnation.send with window := offered } }

variable {row : conn.Conn B E} {position una ack offered : U64}

private theorem edge_kept (room : ack.val + offered.val ≤ row.incarnation.send.edge.val) :
    offeredEdge row ack offered = row.incarnation.send.edge := by
  refine UScalar.eq_of_val_eq ?_
  rw [offeredEdge_val]
  exact max_eq_left ((min_le_right _ _).trans room)

private theorem record_newer (newer : updateWindowNewer row position ack = true)
    (room : ack.val + offered.val ≤ row.incarnation.send.edge.val)
    (narrows : offered.val ≤ row.incarnation.send.window.val) :
    recordWindow row position ack offered = windowTaken row position ack offered := by
  unfold recordWindow windowTaken
  rw [ite_eq_left newer, ite_eq_left newer, edge_kept room,
    ite_eq_right (show ¬ offered > row.incarnation.send.window from Nat.not_lt.mpr narrows)]

private theorem record_older (older : ¬ updateWindowNewer row position ack = true)
    (room : ack.val + offered.val ≤ row.incarnation.send.edge.val) :
    recordWindow row position ack offered = row := by
  unfold recordWindow
  rw [ite_eq_right older, edge_kept room]

private theorem FinSent.taken (fin : FinSent row) : FinSent (windowTaken row position ack offered) := by
  unfold FinSent windowTaken
  dsimp only
  split <;> exact fin

/-- As `Conn::take_window` leaves it, for the segment that sets the window. -/
theorem take_window_newer (newer : updateWindowNewer row position ack = true)
    (room : ack.val + offered.val ≤ row.incarnation.send.edge.val)
    (narrows : offered.val ≤ row.incarnation.send.window.val)
    (opened : row.incarnation.send.window ≠ 0#u64 ∨ ack ≠ una → offered ≠ 0#u64)
    (text : row.send_buffer.len = 0#usize) (fin : FinSent row) :
    arrive.Conn.take_window iR iM eR eM row position una ack offered = ok (windowTaken row position ack offered) := by
  have window : (windowTaken row position ack offered).incarnation.send.window = offered := by
    unfold windowTaken; rw [ite_eq_left newer]
  refine (take_window_effect iR iM eR eM _ _ _ _ _ _).mpr
    ⟨.matched ((record_window_eq iR iM eR eM _ _ _ _).trans (congrArg ok (record_newer newer room narrows))) ?_ ?_,
      (no_wait_taken (taken := windowTaken row position ack offered) (fun closed => opened closed.1 (window ▸ closed.2.1)) text fin.taken).symm⟩ <;>
  · unfold windowTaken; rw [ite_eq_left newer]

/-- A segment that says again what the newest one said changes nothing. -/
theorem take_window_again (position_ : row.incarnation.send.wl1 = position) (ack_ : row.incarnation.send.wl2 = ack)
    (same : row.incarnation.send.window = offered) (taken : row.incarnation.send.taken = offered)
    (room : ack.val + offered.val ≤ row.incarnation.send.edge.val) (still : ack ≠ una → offered ≠ 0#u64)
    (text : row.send_buffer.len = 0#usize) (fin : FinSent row) :
    arrive.Conn.take_window iR iM eR eM row position una ack offered = ok row := by
  have newer : updateWindowNewer row position ack = true := by
    rw [updateWindowNewer_iff, position_, ack_]
    exact .inl ⟨rfl, by omega⟩
  rw [take_window_newer iR iM eR eM newer room (by rw [same]) (fun moved => moved.elim (same ▸ ·) still) text fin]
  subst position_ ack_ same
  unfold windowTaken
  rw [ite_eq_left newer]
  exact congrArg (fun offer => ok { row with incarnation.send.taken := offer }) taken.symm

/-- As `Conn::take_window` leaves it, for a segment that offers what its ACK leaves of the window. -/
theorem take_window_rest (left : row.incarnation.send.window.val = offered.val + (ack.val - una.val))
    (forward : una.val ≤ ack.val) (opened : offered ≠ 0#u64)
    (room : ack.val + offered.val ≤ row.incarnation.send.edge.val)
    (text : row.send_buffer.len = 0#usize) (fin : FinSent row) :
    arrive.Conn.take_window iR iM eR eM row position una ack offered = ok (windowTaken row position ack offered) := by
  by_cases newer : updateWindowNewer row position ack = true
  · exact take_window_newer iR iM eR eM newer room (by omega) (fun _ => opened) text fin
  have shrunk : takeWindowWithWindow row offered = windowTaken row position ack offered := by
    unfold windowTaken; rw [ite_eq_right newer]
  have stale : row.incarnation.send.wl1 ≠ position ∨ row.incarnation.send.wl2 ≠ ack := by
    refine Decidable.not_and_iff_or_not.mp fun same => newer ?_
    rw [updateWindowNewer_iff, same.1, same.2]
    exact .inl ⟨rfl, by omega⟩
  obtain ⟨diff, minus, value, -⟩ := Library.ok_of_spec (UScalar.sub_spec (x := ack) (y := una) forward)
  have rest : seq.sub0 row.incarnation.send.window diff = ok offered := by
    rw [sub0_eq]
    exact congrArg ok (UScalar.eq_of_val_eq (by rw [Library.u64_saturating_sub_val]; omega))
  rw [← shrunk]
  exact (take_window_effect iR iM eR eM _ _ _ _ _ _).mpr
    ⟨.shrunk_nonzero ((record_window_eq iR iM eR eM _ _ _ _).trans (congrArg ok (record_older newer room))) stale
        minus rest opened,
      (no_wait_taken (taken := takeWindowWithWindow row offered) (fun closed => opened closed.2.1) text fin).symm⟩

/-- As `Conn::update_window_scaled` leaves it, for a segment that offers the window there is. -/
theorem update_window_scaled_same (same : row.incarnation.send.window = offered)
    (room : ack.val + offered.val ≤ row.incarnation.send.edge.val)
    (text : row.send_buffer.len = 0#usize) (fin : FinSent row) :
    arrive.Conn.update_window_scaled iR iM eR eM row position ack offered =
      ok (windowTaken row position ack offered) := by
  have recorded : recordWindow row position ack offered = windowTaken row position ack offered := by
    by_cases newer : updateWindowNewer row position ack = true
    · exact record_newer newer room (by rw [same])
    · rw [record_older newer room]
      unfold windowTaken
      rw [ite_eq_right newer, ← same]
  rw [update_window_scaled_eq, recorded, no_wait_row (row := windowTaken row position ack offered) text fin.taken]

#print axioms take_window_newer
#print axioms take_window_again
#print axioms take_window_rest
#print axioms update_window_scaled_same

end TcpLayerAnswers
