import TcpLayer.Effect.Output.Plan
import TcpLayer.Effect.Output.PlanAsk
import TcpLayer.Effect.Output.PlanEcnHold
import TcpLayer.Effect.Output.PlanLimitedTransmit
import TcpLayer.Effect.Output.PlanNewCold
import TcpLayer.Effect.Output.PlanNewInitial
import TcpLayer.Effect.Output.PlanNewText
import TcpLayer.Effect.Output.PlanNewTx
import TcpLayer.Effect.Output.PlanNoResend
import TcpLayer.Effect.Output.PlanOpen
import TcpLayer.Effect.Output.PlanOwed
import TcpLayer.Effect.Output.PlanResend
import TcpLayer.Effect.Output.PlanSyn
import TcpLayer.Effect.Output.PlanSynReceived
import TcpLayer.Effect.Output.SegmentOrNothing
import TcpLayer.Lemmas.Segment.Out.BeginEstablishedTotal
import TcpLayer.Lemmas.Segment.Out.NextMss

/-! # Where the text of a planned segment comes from (`plan_text_source`)

Text goes again as a lost segment, as the first one outstanding or as a retry after the path MTU fell. New text goes at
SND.NXT: within `next_mss`, by Limited Transmit within `data_mss_cold`, and with `COLD_TX` clear within SendMSS. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerSegmentOut (fits_bounds sendable_unsent_val sendable_counted_val sendable_pick_val)

set_option autoImplicit false

namespace TcpLayerTopEmitPlanText

variable {B E : Type}

/-- Where the text of the planned segment `pl` comes from. -/
inductive TextSource (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (pl : output.Plan) : Prop
  | empty (no_text : pl.text.val = 0)
  | lost (planned : output.Conn.plan_lost iR iM eR eM row = ok (some pl))
  | first (owed : row.incarnation.resend = .First)
      (planned : output.Conn.plan_first iR iM eR eM row = ok (some pl))
  | retry (planned : output.Conn.plan_path_retry iR iM eR eM row = ok (some pl))
  | limited {mss : U64} (at_max : pl.seq = row.incarnation.send.max)
      (size : output.Conn.data_mss_cold iR iM eR eM row = ok mss) (le : pl.text.val ≤ mss.val)
  | hot (clear : (row.incarnation.cold_mask &&& conn.COLD_TX) = 0#u8)
      (le : pl.text.val ≤ row.incarnation.agreed.send_mss.val)
  | new {mss : U64} (at_next : pl.seq = row.incarnation.send.next)
      (size : output.Conn.next_mss iR iM eR eM row = ok mss) (le : pl.text.val ≤ mss.val)

variable {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {row : conn.Conn B E} {pl : output.Plan} {unsent : U64}

private theorem cold_tx_clear (clear : (row.incarnation.cold_mask &&&
    ((conn.COLD_TX ||| conn.COLD_IW) ||| conn.COLD_LIMITED)) = 0#u8) :
    (row.incarnation.cold_mask &&& conn.COLD_TX) = 0#u8 := by
  have low := congrArg (·.val &&& 1) clear
  simp only [UScalar.val_and, UScalar.val_or, conn.COLD_TX_val, conn.COLD_IW_val, conn.COLD_LIMITED_val,
    Nat.and_assoc] at low
  exact UScalar.eq_of_val_eq (by rw [UScalar.val_and, conn.COLD_TX_val]; exact low)

private theorem ack_source (planned : output.Conn.plan_ack iR iM eR eM row = ok (some pl)) :
    TextSource iR iM eR eM row pl := by
  obtain rfl := TcpEffect.plan_ack_some _ _ _ _ planned
  exact .empty rfl

private theorem ask_source (planned : output.Conn.plan_ask iR iM eR eM row = ok (some pl)) :
    TextSource iR iM eR eM row pl := by
  obtain ⟨-, -, none_, -⟩ := TcpEffect.plan_ask_some iR iM eR eM planned
  exact .empty (by rw [none_]; rfl)

private theorem syn_source {flags : U8} (planned : output.Conn.plan_syn iR iM eR eM row flags = ok (some pl)) :
    TextSource iR iM eR eM row pl := by
  cases (TcpEffect.plan_syn_effect iR iM eR eM row flags _).mp planned with
  | syn _ => exact .empty rfl
  | ack _ ack => exact ack_source ack

private theorem limited_source
    (planned : output.Conn.plan_limited_transmit iR iM eR eM row unsent = ok (some pl)) :
    TextSource iR iM eR eM row pl := by
  match (TcpEffect.plan_limited_transmit_effect iR iM eR eM row unsent (some pl)).mp planned with
  | .planned (no_skip := goes) (mss_ok := size) (umin_ok := least) (text_ok := text) .. =>
    simp only [TcpEffect.planLimitedTransmitSkipped, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at goes
    have := TcpEffect.min64_val least
    have := TcpEffect.min64_val text
    exact .limited goes.1.1.2 size (by dsimp only; omega)

private theorem ecn_hold_source (planned : output.Conn.plan_ecn_hold iR iM eR eM row unsent = ok (.Segment pl)) :
    TextSource iR iM eR eM row pl := by
  have tail {out : output.Planned} (run : TcpEffect.PlanEcnHoldTail iR iM eR eM row unsent out)
      (same : out = .Segment pl) : TextSource iR iM eR eM row pl := by
    match run with
    | .bare_fin .. => cases same; exact .empty rfl
    | .ask (ask_ok := ask) .. => cases same; exact ask_source ask
    | .ack (ack_ok := ack) .. => cases same; exact ack_source ack
    | .no_ack .. => split at same <;> cases same
  match (TcpEffect.plan_ecn_hold_effect iR iM eR eM row unsent (.Segment pl)).mp planned with
  | .data (mss_ok := size) (avail_ok := avail) (min1_ok := least) (min2_ok := text) .. =>
    have := sendable_unsent_val iR iM eR eM row unsent _ _ avail
    have := TcpEffect.min64_val least
    have := TcpEffect.min64_val text
    exact .new rfl size (by dsimp only; omega)
  | .zero_text (tail_run := run) .. | .no_room (tail_run := run) .. => exact tail run rfl

private theorem new_tx_source {counted : Bool}
    (planned : output.Conn.plan_new_tx iR iM eR eM row unsent counted = ok (.Segment pl)) :
    TextSource iR iM eR eM row pl := by
  have tail {mss room : U64} {holds : Bool} {out : output.Planned}
      (size : output.Conn.next_mss iR iM eR eM row = ok mss)
      (run : TcpEffect.PlanNewTxTail iR iM eR eM row unsent mss room holds out) (same : out = .Segment pl) :
      TextSource iR iM eR eM row pl := by
    match run with
    | .persist_text (fits_ok := fits) (min_ok := least) .. =>
      cases same
      have := TcpEffect.min64_val least
      have := (fits_bounds iR iM eR eM row unsent mss _ fits).2.1
      exact .new rfl size (by dsimp only; omega)
    | .ask (ask_ok := ask) .. => cases same; exact ask_source ask
    | .ack (ack_ok := ack) .. => cases same; exact ack_source ack
    | .no_ack .. => split at same <;> cases same
  have goes {out : output.Planned} (run : TcpEffect.PlanNewTxRun iR iM eR eM row unsent counted out)
      (same : out = .Segment pl) : TextSource iR iM eR eM row pl := by
    match run with
    | .ecn_hold (ecn_ok := hold) .. => exact ecn_hold_source (same ▸ hold)
    | .send (mss_ok := size) (text_run := text) .. =>
      cases same
      refine .new rfl size ?_
      dsimp only
      cases text with
      | no_room | sack_cwnd_full => exact Nat.zero_le _
      | direct _ avail least _ =>
        have := sendable_pick_val iR iM eR eM row counted unsent _ _ avail
        have := TcpEffect.min64_val least
        omega
      | sack_capped _ avail least _ _ _ _ _ _ cap =>
        have := sendable_pick_val iR iM eR eM row counted unsent _ _ avail
        have := TcpEffect.min64_val least
        have := TcpEffect.min64_val cap
        omega
    | .zero_text (mss_ok := size) (tail_run := run) .. | .held_by_ep (mss_ok := size) (tail_run := run) .. =>
      exact tail size run same
  exact goes ((TcpEffect.plan_new_tx_effect iR iM eR eM row unsent counted (.Segment pl)).mp planned) rfl

private theorem new_text_source {text : U64} (clear : (row.incarnation.cold_mask &&& conn.COLD_TX) = 0#u8)
    (le : text.val ≤ row.incarnation.agreed.send_mss.val)
    (planned : output.Conn.plan_new_text iR iM eR eM row unsent text = ok (.Segment pl)) :
    TextSource iR iM eR eM row pl := by
  have goes {out : output.Planned} (run : TcpEffect.PlanNewTextRun iR iM eR eM row unsent text out)
      (same : out = .Segment pl) : TextSource iR iM eR eM row pl := by
    match run with
    | .segment .. => cases same; exact .hot clear le
    | .persist (fits_ok := fits) .. => cases same; exact .hot clear (fits_bounds iR iM eR eM _ _ _ _ fits).2.1
    | .keep_alive .. => cases same; exact .empty rfl
    | .ack (ack_ok := ack) .. => cases same; exact ack_source ack
    | .no_ack .. => split at same <;> cases same
  exact goes ((TcpEffect.plan_new_text_effect iR iM eR eM row unsent text (.Segment pl)).mp planned) rfl

private theorem new_cold_source (planned : output.Conn.plan_new_cold iR iM eR eM row unsent = ok (.Segment pl)) :
    TextSource iR iM eR eM row pl := by
  match (TcpEffect.plan_new_cold_effect iR iM eR eM row unsent (.Segment pl)).mp planned with
  | .awaits_ack (ack_ok := ack) .. => exact ack_source ack
  | .limited_transmit (lt_ok := limited) .. => exact limited_source limited
  | .initial (initial_ok := initial) .. =>
    match (TcpEffect.plan_new_initial_effect iR iM eR eM row unsent (.Segment pl)).mp initial with
    | .cold_tx (tx_ok := tx) .. => exact new_tx_source tx
    | .hot_pos (clear := clear) (counted_ok := counted) (text_ok := text) .. =>
      have := sendable_counted_val iR iM eR eM row unsent _ _ counted
      exact new_text_source clear (by omega) text
    | .hot_zero (clear := clear) (text_ok := text) .. => exact new_text_source clear (Nat.zero_le _) text
  | .tx (tx_ok := tx) .. => exact new_tx_source tx

private theorem no_resend_source (planned : output.Conn.plan_no_resend iR iM eR eM row = ok (.Segment pl)) :
    TextSource iR iM eR eM row pl := by
  match (TcpEffect.plan_no_resend_effect iR iM eR eM row (.Segment pl)).mp planned with
  | .ack_only (ack_ok := ack) (seg_ok := seg) .. =>
    obtain rfl := TcpEffect.segment_or_nothing_segment.mp seg
    exact ack_source ack
  | .cold (cold_ok := cold) .. => exact new_cold_source cold
  | .warm_zero (not_cold := clear) (text_ok := text) .. =>
    exact new_text_source (cold_tx_clear clear) (Nat.zero_le _) text
  | .warm_pos (not_cold := clear) (sendable_ok := sendable) (text_ok := text) .. =>
    have := sendable_unsent_val iR iM eR eM row _ _ _ sendable
    exact new_text_source (cold_tx_clear clear) (by omega) text

private theorem open_source (planned : output.Conn.plan_open iR iM eR eM row = ok (.Segment pl)) :
    TextSource iR iM eR eM row pl := by
  cases (TcpEffect.plan_open_effect iR iM eR eM row _).mp planned with
  | syn _ syn seg =>
    obtain rfl := TcpEffect.segment_or_nothing_segment.mp seg
    exact syn_source syn
  | pathRetry _ _ _ retry _ => exact .retry retry
  | pathRetryAck _ _ _ _ _ ack => exact ack_source ack
  | fresh _ _ _ new => exact no_resend_source new
  | owed _ resend owed =>
    match (TcpEffect.plan_owed_effect iR iM eR eM row (.Segment pl)).mp owed with
    | .none (new_ok := new) .. => exact no_resend_source new
    | .held_ack (ack_some := ack) .. => exact ack_source ack
    | .direct (resend_some := again) .. =>
      match (TcpEffect.plan_resend_effect iR iM eR eM row (some pl)).mp again with
      | .lost (lost_ok := lost) .. => exact .lost lost
      | .first (not_lost := other) (first_ok := first) .. =>
        refine .first ?_ first
        cases kind : row.incarnation.resend with
        | First => rfl
        | No => exact absurd kind resend
        | Lost => exact absurd kind other

/-- The text of a planned segment comes from one of the planners. -/
theorem plan_text_source (planned : output.Conn.plan iR iM eR eM row = ok (.Segment pl)) :
    TextSource iR iM eR eM row pl := by
  cases (TcpEffect.plan_effect iR iM eR eM row _).mp planned with
  | ack _ ack seg =>
    obtain rfl := TcpEffect.segment_or_nothing_segment.mp seg
    exact ack_source ack
  | syn _ syn seg =>
    obtain rfl := TcpEffect.segment_or_nothing_segment.mp seg
    exact syn_source syn
  | opened _ run => exact open_source run
  | synReceived _ run =>
    cases (TcpEffect.plan_syn_received_effect iR iM eR eM row _).mp run with
    | syn _ syn seg =>
      obtain rfl := TcpEffect.segment_or_nothing_segment.mp seg
      exact syn_source syn
    | fin _ _ _ => exact .empty rfl
    | ack _ _ ack seg =>
      obtain rfl := TcpEffect.segment_or_nothing_segment.mp seg
      exact ack_source ack

end TcpLayerTopEmitPlanText
