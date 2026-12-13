import FictionetLayerTcp
import TcpLayer.Lemmas.Timers.Burst.TakeOwedBurstLt

/-! # What a size refusal's segment limit writes on a row

`icmp.Conn.limit_segment (Limit::Segment cap)` (the row step of
`Tcp::too_large_chosen`) writes only the row's send MSS, its congestion
state other than the recovery phase, its path MSS and its `owes` flag
(`lower_send_mss`; the state and the timestamp agreement are written back
as they were). The send MSS does not grow. So every count the retry
burst reads of a row is as it was, and so is the row's flight.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerScoreboard (ok_inj bind_ok_inv)

set_option autoImplicit false

namespace TcpLayerTopTimersBurst

/-- The row `limit_segment (Limit::Segment cap)` leaves: `old` with its send MSS,
its congestion state, its path MSS and `owes` written. -/
def segmentWritten {B E : Type} (old : conn.Conn B E) (send_mss : U64)
    (cong : congestion.Congestion) (path_mss : U64) (owes : Bool) : conn.Conn B E :=
  { old with
    incarnation := { old.incarnation with
      agreed := { old.incarnation.agreed with send_mss := send_mss }
      congestion := cong
      send_cold := { old.incarnation.send_cold with path_mss := path_mss } }
    owes := owes }

private theorem state_match_eq (st : conn.State) {s : conn.State} {b : Bool}
    (run : (match st with
      | conn.State.Closed => ok (conn.State.Closed, false)
      | conn.State.Listen => ok (conn.State.Listen, false)
      | conn.State.SynSent => ok (conn.State.SynSent, false)
      | conn.State.SynReceived => ok (conn.State.SynReceived, true)
      | conn.State.Established => ok (conn.State.Established, false)
      | conn.State.FinWait1 => ok (conn.State.FinWait1, false)
      | conn.State.FinWait2 => ok (conn.State.FinWait2, false)
      | conn.State.CloseWait => ok (conn.State.CloseWait, false)
      | conn.State.Closing => ok (conn.State.Closing, false)
      | conn.State.LastAck => ok (conn.State.LastAck, false)
      | conn.State.TimeWait => ok (conn.State.TimeWait, false) : Result (conn.State × Bool)) =
      ok (s, b)) : s = st := by
  cases st <;> simp only [ok.injEq, Prod.mk.injEq] at run <;> exact run.1.symm

theorem lowered_before_data_recovery {k c : congestion.Congestion} {m : U64}
    (run : congestion.Congestion.lowered_before_data k m = ok c) : c.recovery = k.recovery := by
  unfold congestion.Congestion.lowered_before_data at run
  split at run
  · obtain ⟨_, _, run⟩ := bind_ok_inv run
    obtain rfl := (ok_inj run).symm; rfl
  · obtain ⟨_, _, run⟩ := bind_ok_inv run
    obtain ⟨_, _, run⟩ := bind_ok_inv run
    split at run
    · obtain ⟨_, _, run⟩ := bind_ok_inv run
      obtain rfl := (ok_inj run).symm; rfl
    · obtain rfl := (ok_inj run).symm; rfl

theorem lowered_after_syn_recovery {k c : congestion.Congestion} {m : U64}
    (run : congestion.Congestion.lowered_after_syn k m = ok c) : c.recovery = k.recovery := by
  unfold congestion.Congestion.lowered_after_syn at run
  simp only [lift, bind_ok] at run
  obtain ⟨_, _, run⟩ := bind_ok_inv run
  obtain ⟨_, _, run⟩ := bind_ok_inv run
  obtain rfl := (ok_inj run).symm; rfl

/-- `limit_segment (Limit::Segment cap)` writes only the send MSS (never up), the
congestion state other than its recovery phase, the path MSS and `owes`. -/
theorem segment_limit_written {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {old new : conn.Conn B E} {cap : U32} {total header : U16}
    (run : icmp.Conn.limit_segment bR bM eR eM old (.Segment cap) total header = ok new) :
    ∃ send_mss cong path_mss owes,
      new = segmentWritten old send_mss cong path_mss owes ∧
      send_mss.val ≤ old.incarnation.agreed.send_mss.val ∧
      cong.recovery = old.incarnation.congestion.recovery ∧
      (send_mss = old.incarnation.agreed.send_mss → owes = old.owes) := by
  unfold icmp.Conn.limit_segment at run
  simp only [lift, bind_ok] at run
  split at run
  · obtain rfl := (ok_inj run).symm
    exact ⟨_, _, _, _, rfl, le_refl _, rfl, fun _ => rfl⟩
  · obtain ⟨⟨st, options⟩, hst, run⟩ := bind_ok_inv run
    have stamps : st = old.incarnation.agreed.stamps := by
      cases h : old.incarnation.agreed.stamps <;> rw [h] at hst <;>
        simp only [ok.injEq, Prod.mk.injEq] at hst <;> exact hst.1.symm
    subst stamps
    simp only [uncurry_apply_pair] at run
    unfold icmp.Conn.lower_send_mss at run
    obtain ⟨i, hi, run⟩ := bind_ok_inv run
    obtain ⟨mss, _, run⟩ := bind_ok_inv run
    obtain ⟨⟨i1, b⟩, hib, run⟩ := bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    have sendLe : i1.val ≤ old.incarnation.agreed.send_mss.val := by
      split at hib <;> simp only [ok.injEq, Prod.mk.injEq] at hib
      · rename_i lower; rw [← hib.1]; exact Nat.le_of_lt lower
      · rw [← hib.1]
    have owesKept : i1 = old.incarnation.agreed.send_mss → b = old.owes := by
      intro same
      split at hib <;> simp only [ok.injEq, Prod.mk.injEq] at hib
      · rename_i lower
        have : mss = old.incarnation.agreed.send_mss := hib.1.trans same
        rw [this] at lower; exact absurd lower (lt_irrefl _)
      · exact hib.2.symm
    split at run
    · obtain ⟨⟨st2, b1⟩, hs, run⟩ := bind_ok_inv run
      have stateEq := state_match_eq _ hs
      subst stateEq
      simp only [uncurry_apply_pair] at run
      split at run
      · obtain ⟨c, hc, run⟩ := bind_ok_inv run
        obtain rfl := (ok_inj run).symm
        exact ⟨i1, c, i, b, rfl, sendLe, lowered_before_data_recovery hc, owesKept⟩
      · obtain ⟨_, _, run⟩ := bind_ok_inv run
        split at run
        · obtain ⟨c, hc, run⟩ := bind_ok_inv run
          obtain rfl := (ok_inj run).symm
          exact ⟨i1, c, i, b, rfl, sendLe, lowered_after_syn_recovery hc, owesKept⟩
        · obtain rfl := (ok_inj run).symm
          exact ⟨i1, _, i, b, rfl, sendLe, rfl, owesKept⟩
    · obtain rfl := (ok_inj run).symm
      exact ⟨i1, _, i, b, rfl, sendLe, rfl, owesKept⟩

end TcpLayerTopTimersBurst
