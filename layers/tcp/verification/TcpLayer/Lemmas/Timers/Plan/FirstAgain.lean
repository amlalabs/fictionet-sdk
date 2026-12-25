import TcpLayer.Effect.Output.PlanResend
import TcpLayer.Effect.Output.ResendWaits
import TcpLayer.Lemmas.Sack.Recovery
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Walk
import TcpLayer.Lemmas.Timers.Plan.ClosedOctet
import TcpLayer.Lemmas.Timers.Plan.PlanFirstTotal

/-! # The text at SND.UNA, owed again

After an expiry the text at SND.UNA is owed again, and the planner has it whether the window is open or closed
(`plan_first_text`). An acknowledgment that goes alone leaves it owed (`sent_ack_keeps_first`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerScoreboard (ok_inj sub0_val)

set_option autoImplicit false

namespace TcpLayerTopTimersPlan

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
  {row : conn.Conn B E}

/-- The text at SND.UNA is owed again: SND.NXT is back there, outside fast recovery, and no octet of it went again. -/
structure FirstText (row : conn.Conn B E) : Prop where
  next : row.incarnation.send.next = row.incarnation.send.una
  out : row.incarnation.send.una.val < row.incarnation.send.max.val
  slow : row.incarnation.congestion.recovery ≠ .Fast
  text : row.send_buffer.len ≠ 0#usize
  mss : 0 < row.incarnation.agreed.send_mss.val
  rxt : row.incarnation.send_cold.rxt.val ≤ row.incarnation.send.una.val

/-- The planner has text for it. -/
theorem plan_first_text (owed : FirstText row) {lw : PoolProofs.Lawful eR eM}
    (board : TcpLayerSackInv.SackBoardInv lw row) (limit : row.incarnation.send.max.val < seq.LIMIT.val) :
    ∃ plan, output.Conn.plan_first iR iM eR eM row = ok (some plan) ∧ 0 < plan.text.val := by
  have out := owed.out
  by_cases closed : row.incarnation.send.window = 0#u64
  · exact ⟨_, plan_first_closed iR iM eR eM ⟨owed.next, out, closed, owed.slow, owed.text, owed.mss⟩, Nat.one_pos⟩
  have some_ : row.send_buffer.len.val ≠ (0#usize : Usize).val := fun same => owed.text (UScalar.eq_of_val_eq same)
  have open_ : row.incarnation.send.window.val ≠ (0#u64 : U64).val := fun same => closed (UScalar.eq_of_val_eq same)
  have zero : (0#usize : Usize).val = 0 := rfl
  have zero' : (0#u64 : U64).val = 0 := rfl
  have wide := seq.LIMIT_val
  have most : UScalar.max .U64 = 18446744073709551615 := by scalar_tac
  have spans {size clamped from_ first last start avail room fits text : U64}
      (mss : output.Conn.data_mss iR iM eR eM row = ok size)
      (rxt : seq.min64 row.incarnation.send_cold.rxt row.incarnation.send.max = ok clamped)
      (starts : seq.max64 row.incarnation.send.una clamped = ok from_)
      (hole : assemble.Runs.first_hole eR eM row.sacked from_ row.incarnation.send.max = ok (first, last))
      (span : TcpEffect.PlanFirstSpan row first last start avail)
      (room_ : seq.sub0 (core.num.U64.saturating_add row.incarnation.send.una row.incarnation.send.window) start =
        ok room)
      (fit : seq.min64 avail size = ok fits) (least : seq.min64 fits room = ok text) :
      start = row.incarnation.send.una ∧ 0 < text.val := by
    have positive := (TcpLayerSackRecovery.data_mss_bounds iR iM eR eM row size mss).2 owed.mss
    have := TcpEffect.min64_val rxt
    have := TcpEffect.max64_val starts
    have := owed.rxt
    have := sub0_val room_
    have := core.num.U64.saturating_add_val_eq row.incarnation.send.una row.incarnation.send.window
    have := TcpEffect.min64_val fit
    have := TcpEffect.min64_val least
    have length := Library.cast_usize_u64_val row.send_buffer.len
    have same : from_ = row.incarnation.send.una := UScalar.eq_of_val_eq (by omega)
    subst same
    cases span with
    | hole _ off held size_ avail_ =>
      rw [TcpLayerScoreboard.runs_first_hole_eq eR eM lw] at hole
      obtain ⟨past, -, -⟩ | ⟨-, least_, skipped, inside⟩ :=
        TcpLayerScoreboard.first_hole_rfc _ _ _ _ first last hole board.apart
      · omega
      have here : first.val = row.incarnation.send.una.val := by
        by_contra past
        obtain ⟨run, member, within⟩ := List.any_eq_true.mp (skipped _ le_rfl (by omega))
        have := board.above run member
        simp only [Bool.and_eq_true, decide_eq_true_eq] at within
        omega
      have := sub0_val off
      have := sub0_val held
      have := (TcpLayerScoreboard.sub_ok _ _ _ size_).2
      have := TcpEffect.min64_val avail_
      exact ⟨UScalar.eq_of_val_eq here, by omega⟩
    | no_hole _ sent avail_ =>
      have := sub0_val sent
      have := TcpEffect.min64_val avail_
      exact ⟨rfl, by omega⟩
  obtain ⟨planned, run⟩ := plan_first_total iR iM eR eM lw row board limit out.le
  cases (TcpEffect.plan_first_effect iR iM eR eM row _).mp run with
  | probe => exact ⟨_, run, Nat.one_pos⟩
  | planned _ mss _ rxt starts hole span room fit least again _ =>
    refine ⟨_, run, ?_⟩
    rw [(TcpEffect.plan_again_fields iR iM eR eM again).2]
    exact (spans mss rxt starts hole span room fit least).2
  | dropped _ mss _ rxt starts hole span room fit least again dropped =>
    obtain ⟨here, some_⟩ := spans mss rxt starts hole span room fit least
    unfold TcpEffect.planFirstDropped at dropped
    rw [(TcpEffect.plan_again_fields iR iM eR eM again).2, here] at dropped
    simp only [gt_iff_lt, UScalar.lt_equiv, lt_irrefl, decide_false, Bool.false_and, Bool.or_false, Bool.and_eq_true,
      decide_eq_true_eq] at dropped
    exact absurd (congrArg UScalar.val dropped.1) (by omega)

/-- An acknowledgment that goes alone leaves the text owed. -/
theorem sent_ack_keeps_first (owed : FirstText row) {lw : PoolProofs.Lawful eR eM}
    (board : TcpLayerSackInv.SackBoardInv lw row) (limit : row.incarnation.send.max.val < seq.LIMIT.val)
    {now : U64} {after : conn.Conn B E} {built : output.Built}
    (run : output.Conn.sent iR iM eR eM row built now = ok after) (rto : 1000 ≤ row.incarnation.rtt.rto.val)
    (state : TcpEffect.resendWaitsState row.incarnation.state = true) (first : row.incarnation.resend = .First)
    (text : built.plan.text = 0#u64) (ack : built.plan.flags = arrive.ACK)
    (sequence : built.plan.seq = TcpEffect.emptySeqOf row.incarnation.send)
    (reply : row.incarnation.ack_owed = true) : after.incarnation.resend = .First := by
  obtain ⟨again, planned, some_⟩ := plan_first_text iR iM eR eM owed board limit
  have waits : TcpEffect.resendWaitsPlanned (some again) = true := decide_eq_true some_
  refine TcpLayerTopTimersBurstSent.sent_keeps_first iR iM eR eM now row after built run rto text
    ((TcpEffect.resend_waits_effect iR iM eR eM row built.plan true).mpr ?_) first
  rw [← waits]
  refine .planned ?_ ?_ ((TcpEffect.plan_resend_effect iR iM eR eM row _).mpr
    (.first (by rw [first]; nofun) planned))
  · simp [TcpEffect.resendWaitsEligible, ack, sequence, reply, state]
  · have := owed.slow
    unfold TcpEffect.resendWaitsFastFirst
    split <;> simp_all

end TcpLayerTopTimersPlan
