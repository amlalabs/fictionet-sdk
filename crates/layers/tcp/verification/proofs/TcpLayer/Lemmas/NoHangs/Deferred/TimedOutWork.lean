import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.NoHangs.Deferred.RowWork
import TcpLayer.Lemmas.Timers.Burst.Rows.CloseRowTicking
import TcpLayer.Lemmas.Timers.Deferred.ClosedRowWf

/-! # A row closed at its user timeout has no more to do -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopTimersBurst TcpLayerTopTimersBurstRows TcpLayerTopTimersBurstHost

set_option autoImplicit false

namespace TcpLayerNoHangs

theorem timed_out_work_le {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM} {clk : U64} {row left : conn.Conn B E} {report : conn.CloseReport}
    (wf : BurstRowWf lwE clk row) (run : alive.Conn.delete_timed_out iR iM eR eM row report = ok left) :
    BurstRowWf lwE clk left ∧ RowWorkLe clk row left ∧ coldOwesBit left = 0 := by
  obtain ⟨send, early, sacked, -, -, -, close⟩ := (TcpEffect.delete_timed_out_effect iR iM eR eM row report left).mp run
  obtain ⟨probe, ticking, reset, mask, -, -⟩ := close_row_ticking_zero iR iM eR eM clk _ left close
  have unmarked : coldOwesBit left = 0 := ite_eq_right fun marked => marked.1 mask
  obtain rfl := Library.ok_inj ((TcpLayerTopCloseSpec.close_row_spec iR iM eR eM _).symm.trans close)
  refine ⟨wf.of_closed rfl rfl rfl rfl rfl rfl rfl, ⟨?_, Nat.zero_le _,
    (TcpLayerFlight.flightRetryWork_cancelled _).trans_le (Nat.zero_le _), .inl (unmarked ▸ Nat.zero_le _)⟩, unmarked⟩
  rcases Nat.lt_or_eq_of_le probe with less | same
  · exact .inl less
  refine .inr ⟨same, (Nat.eq_zero_or_pos (tickingCount clk row)).elim (fun none_ => .inr ⟨ticking.trans none_.symm,
    .inr ⟨reset, ?_⟩⟩) fun some_ => .inl (ticking ▸ some_)⟩
  unfold rowSendProgress
  have hsyn : synUnsentBit (TcpLayerTopCloseSpec.closedRow (TcpEffect.timedOutRow row report send early sacked)) = 0 := by
    unfold synUnsentBit
    cases (TcpEffect.timedOutRow row report send early sacked).incarnation.isn <;> rfl
  have hnext : (TcpLayerTopCloseSpec.closedRow (TcpEffect.timedOutRow row report send early sacked)).incarnation.send.next =
      row.incarnation.send.next := rfl
  have hres : resendRank (TcpLayerTopCloseSpec.closedRow (TcpEffect.timedOutRow row report send early sacked)) =
      resendRank row := rfl
  have owed : (TcpEffect.timedOutRow row report send early sacked).incarnation.retrans.probe_owed =
      row.incarnation.retrans.probe_owed := rfl
  rw [hsyn, hnext, hres]
  simp only [owed, Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
  omega

end TcpLayerNoHangs
