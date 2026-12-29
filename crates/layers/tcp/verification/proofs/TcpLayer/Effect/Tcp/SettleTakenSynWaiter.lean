import TcpLayer.Effect.Conn.RefreshColdMask
import TcpLayer.Effect.Tcp.PlanRowWaiter
import TcpLayer.Effect.Tcp.SettleTakenSyn

/-! # What settling a taken SYN leaves of the row

`settle_taken_syn` writes only a row in SYN-SENT or SYN-RECEIVED, and keeps its state and the record's lower-layer
waiter. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {row out : conn.Conn B E} {before : conn.State} {floor : Option U64} {key : Array U8 32#usize} {micros now : U64}

private theorem handed_over_kept (run : handedOver iR iM eR eM row floor = ok out) :
    Keeps out row ∧ out.incarnation.state = row.incarnation.state ∧
      out.incarnation.wait_v6 = row.incarnation.wait_v6 ∧ (out = row ∨ row.incarnation.state = .SynReceived) := by
  cases floor with
  | none => exact Library.ok_inj run ▸ ⟨.refl _, rfl, rfl, .inl rfl⟩
  | some previousMax =>
    by_cases opening : TcpLayerStateRead.synReceived row.incarnation.state
    · simp only [handedOver, opening, ↓reduceIte] at run
      obtain ⟨_, shaped⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM
        { row with reopen := { from_tw := true, prev_max := previousMax } }
      rw [shaped] at run
      obtain rfl := Library.ok_inj run
      exact ⟨by keeps_row, rfl, rfl, .inr (TcpLayerStateRead.synReceived_of opening)⟩
    · simp only [handedOver, opening, Bool.false_eq_true, ↓reduceIte] at run
      exact Library.ok_inj run ▸ ⟨.refl _, rfl, rfl, .inl rfl⟩

theorem settle_taken_syn_waiter (run : settle_taken_syn iR iM eR eM row before floor key micros now = ok out) :
    Keeps out row := by
  obtain ⟨_, handed, rfl | ⟨_, _, seat⟩⟩ := settle_taken_syn_run run
  · exact (handed_over_kept handed).1
  · exact (seat_syn_iss_waiter seat).trans (handed_over_kept handed).1

/-- Settling a taken SYN neither ends the row nor changes its lookup marker. -/
theorem settle_taken_syn_marker (run : settle_taken_syn iR iM eR eM row before floor key micros now = ok out) :
    out.incarnation.state = row.incarnation.state ∧ out.incarnation.wait_v6 = row.incarnation.wait_v6 := by
  obtain ⟨_, handed, rfl | ⟨_, _, seat⟩⟩ := settle_taken_syn_run run
  · exact ⟨(handed_over_kept handed).2.1, (handed_over_kept handed).2.2.1⟩
  · obtain ⟨_, state, marker, _⟩ := handed_over_kept handed
    exact ⟨(seat_syn_iss_state seat).trans state, (seat_syn_iss_marker seat).trans marker⟩

/-- The row stays, or it is one whose handshake is under way and keeps its state. -/
theorem settle_taken_syn_opening (run : settle_taken_syn iR iM eR eM row before floor key micros now = ok out) :
    out = row ∨ out.incarnation.state = .SynSent ∨ out.incarnation.state = .SynReceived := by
  obtain ⟨_, handed, rfl | ⟨_, unsent, seat⟩⟩ := settle_taken_syn_run run
  · obtain ⟨_, state, _, same⟩ := handed_over_kept handed
    exact same.imp_right fun opening => .inr (state.trans opening)
  · rw [seat_syn_iss_state seat]
    exact .inr ((synUnsent_true _).mp unsent).2.1

end TcpEffect
