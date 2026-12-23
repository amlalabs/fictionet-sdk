import TcpLayer.Effect.Arrive.CapSuccessiveLoss
import TcpLayer.Effect.Arrive.Duplicate
import TcpLayer.Effect.Arrive.InitRecoveryBudget
import TcpLayer.Effect.Conn.ClearLimitedTransmit
import TcpLayer.Effect.Conn.EndLimitedCredit
import TcpLayer.Effect.Ring.Clear
import TcpLayer.Lemmas.Arrive.UnaStepReceiveStorage

/-! # The send buffer in the ACK check

A duplicate ACK leaves the send buffer as it was, and an ACK that moves SND.UNA leaves an empty one empty. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerArrive

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

theorem init_recovery_budget_send_buffer {row next : conn.Conn B E} {flight una high : U64}
    (run : arrive.Conn.init_recovery_budget iR iM eR eM row flight una high = ok next) :
    next.send_buffer = row.send_buffer := by
  rw [init_recovery_budget_eq] at run
  obtain rfl := Library.ok_inj run
  rfl

theorem cap_successive_loss_send_buffer {row next : conn.Conn B E} {una cwnd thresh : U64}
    (run : arrive.Conn.cap_successive_loss iR iM eR eM row una cwnd thresh = ok next) :
    next.send_buffer = row.send_buffer := by
  cases (cap_successive_loss_effect iR iM eR eM row una cwnd thresh next).mp run <;> rfl

private theorem sack_tail_send_buffer {rec : congestion.Recovery} {row next : conn.Conn B E}
    (tail : DuplicateSackTail iR iM eR eM rec row next) : next.send_buffer = row.send_buffer := by
  cases tail with
  | keep => rfl
  | sack _ _ run =>
    obtain ⟨_, _, _, rfl, -⟩ := sack_recovery_changes iR iM eR eM row next run
    rfl

private theorem ep_check_send_buffer {row next : conn.Conn B E}
    (check : DuplicateEpCheck iR iM eR eM row next) : next.send_buffer = row.send_buffer := by
  cases check with
  | not_fast => rfl
  | fast _ run =>
    obtain ⟨_, rfl⟩ := ep_round_check_result iR iM eR eM row next false run
    rfl

private theorem limited_send_buffer {row next : conn.Conn B E} {eceBlock newSack : Bool}
    {c : congestion.Congestion} {cc : conn.Cc}
    (limited : DuplicateLimited iR iM eR eM row eceBlock newSack c cc next) :
    next.send_buffer = row.send_buffer := by
  cases limited with
  | end_credit _ run =>
    rw [conn.Conn.end_limited_credit_eq] at run
    obtain rfl := Library.ok_inj run
    rfl
  | grant | no_grant => rfl

private theorem resend_send_buffer {row mid next : conn.Conn B E} {flight : U64} {eceBlock : Bool}
    {resend : conn.Resend} (step : DuplicateResend iR iM eR eM row mid flight eceBlock resend next) :
    next.send_buffer = mid.send_buffer := by
  cases step with
  | keep => rfl
  | first _ clear entry cwnd refresh =>
    obtain ⟨_, shaped⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM _
    obtain rfl := Library.ok_inj (refresh.symm.trans shaped)
    have cleared := (clear_limited_storage_frame iR iM eR eM true _ _ clear).sendBuffer
    refine Eq.trans ?_ cleared
    have entered : ∀ {a b : conn.Conn B E}, DuplicateRecoveryEntry iR iM eR eM row a flight b →
        b.send_buffer = a.send_buffer := by
      intro _ _ entry
      cases entry with
      | fast => rfl
      | enter _ budget cap =>
        exact (cap_successive_loss_send_buffer cap).trans ((init_recovery_budget_send_buffer budget).trans rfl)
    refine Eq.trans ?_ (entered entry)
    cases cwnd <;> rfl

/-- A duplicate ACK leaves the send buffer. -/
theorem duplicate_send_buffer {row next : conn.Conn B E} {window : U16} {eceBlock newSack : Bool}
    (run : arrive.Conn.duplicate iR iM eR eM row window eceBlock newSack = ok next) :
    next.send_buffer = row.send_buffer := by
  cases (duplicate_effect iR iM eR eM row window eceBlock newSack next).mp run with
  | window_update ep _ tail => exact (sack_tail_send_buffer tail).trans (ep_check_send_buffer ep)
  | duplicate ep _ _ _ _ _ limited resend tail =>
    exact (sack_tail_send_buffer tail).trans ((resend_send_buffer resend).trans
      ((limited_send_buffer limited).trans (ep_check_send_buffer ep)))

/-- An ACK that moves SND.UNA leaves an empty send buffer empty. -/
theorem advance_una_inner_unsent {row next : conn.Conn B E} {ack : U64}
    {stamps : Option (U32 × U32)} {eceBlock : Bool}
    (run : arrive.Conn.advance_una_inner iR iM eR eM row ack stamps eceBlock = ok next)
    (empty : row.send_buffer.len = 0#usize) : next.send_buffer.len = 0#usize := by
  obtain ⟨_, _, _, buffer, _⟩ := (advance_una_inner_flight_post iR iM eR eM row next ack stamps eceBlock run).updates
  generalize next.send_buffer = left at buffer
  cases buffer with
  | clear _ run =>
    rw [ring_clear_eq] at run
    obtain rfl := Library.ok_inj run
    rfl
  | consume _ run =>
    have length := consume_len run
    rw [empty] at length
    exact UScalar.eq_of_val_eq (length.trans (Nat.zero_sub _))

end TcpEffect
