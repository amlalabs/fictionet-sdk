import TcpLayer.Lemmas.Sack.SendCursor
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Facts.SentCursorTimeout
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Walk.Kept

/-! # Where the next segment starts after one went (`SendCursor.after_sent`) -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpEffect
open TcpProtoSpec.SackRecovery (sacked)
open TcpLayerTopTimersBurstSent (sent_karn_fields after_fin_sent_fields offered_fields offered_syn_fields
  sent_retrans_frame sent_control_frame sent_tail_frame)

set_option autoImplicit false

namespace TcpLayerSackInv

variable {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {lw : PoolProofs.Lawful eR eM} {row out : conn.Conn B E} {built : output.Built} {now : U64}

/-- The scoreboard and the positions it is read with. -/
private abbrev places (row : conn.Conn B E) : U64 × U64 × U64 × assemble.Runs E :=
  (row.incarnation.send.una, row.incarnation.send.next, row.incarnation.send.max, row.sacked)

/-- Only the skip and the step to the segment's end move SND.NXT and SND.MAX. -/
private theorem sent_places (run : output.Conn.sent iR iM eR eM row built now = ok out) :
    ∃ (before moved : conn.Conn B E) (endSeq : U64) (flight : flight.Flight E), places before = places row ∧
      SentSkipRun iR iM eR eM (sentWithSend before built.plan endSeq flight) built.plan endSeq moved ∧
      places out = places moved := by
  obtain @⟨_, flight, s1, s2, s3, s4, moved, s5, s6, s7, _, _, endSeq, _, _, _,
    _, resend, idled, ends, karn, _, skip, ack, retrans, cold, tail⟩ := (sent_effect iR iM eR eM row built now out).mp run
  have e1 : places s1 = places row := by
    cases resend with
    | no_resend | waits => rfl
    | resent_text _ _ run | resent_empty _ _ _ run => cases (resent_effect iR iM eR eM _ _ _ _ _).mp run <;> rfl
  have e2 : places s2 = places s1 := by
    cases idled with
    | off => rfl
    | on _ run => rw [idle_sent_eq] at run; obtain rfl := Library.ok_inj run; rfl
  have e3 : places s3 = places s2 := by
    cases ends with
    | plain | syn_only => rfl
    | with_fin _ _ _ _ _ run => rw [(after_fin_sent_fields iR iM eR eM _ _ run).1]
  have e4 : places s4 = places s3 := by
    cases karn with
    | skip => rfl
    | karn _ run => rw [sent_karn_fields iR iM eR eM _ _ _ _ _ _ run]
  have e5 : places s5 = places moved := by
    cases ack with
    | no_ack => rfl
    | ack_syn _ _ run => rw [offered_syn_fields iR iM eR eM _ _ _ run]
    | ack _ _ run => rw [offered_fields iR iM eR eM _ _ _ run]
  have e6 : places s6 = places s5 := by rw [sent_retrans_frame retrans]
  have e7 : places s7 = places s6 := by rw [sent_control_frame cold]
  have e8 : places out = places s7 := by rw [sent_tail_frame tail]
  exact ⟨s4, moved, endSeq, flight, e4.trans (e3.trans (e2.trans e1)), skip, e8.trans (e7.trans (e6.trans e5))⟩

/-- A segment that went leaves SND.NXT on an octet that the peer did not report. -/
private theorem sent_next_free (board : SackBoardInv lw row) (old : SendCursor lw row)
    (run : output.Conn.sent iR iM eR eM row built now = ok out)
    (inside : out.incarnation.send.next.val < out.incarnation.send.max.val) :
    sacked (boardOf (lw.view out.sacked.rows) out.sacked.len) out.incarnation.send.next.val = false := by
  obtain ⟨before, moved, endSeq, flight, start, skip, finish⟩ := sent_places run
  simp only [places, Prod.mk.injEq] at start finish
  obtain ⟨una, next, max, sackedSame⟩ := start
  obtain ⟨-, next', max', sacked'⟩ := finish
  rw [next', max'] at inside
  rw [next', sacked']
  have grown := TcpLayerTopTimersBurstSent.sentMaxSeq_val before endSeq
  have board' : SackBoardInv lw (sentWithSend before built.plan endSeq flight) := by
    simp only [SackBoardInv, una, sackedSame]
    exact runsInv_mono board (Nat.le_refl _) (by rw [grown, max]; exact Nat.le_max_right _ _)
  cases skip with
  | skips _ run =>
    obtain ⟨_, rfl, first⟩ := skip_sacked_rfc board' run
    exact first.free inside
  | stays stays =>
    by_cases used : endSeq = built.plan.seq
    · simp only [sentNextSeq, used, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, next, sackedSame]
      by_cases flying : row.incarnation.send.next.val < row.incarnation.send.max.val
      · exact old.free flying
      · exact board.unsacked_at_max (Nat.not_lt.mp flying)
    · exact absurd inside (of_decide_eq_false ((Bool.and_eq_false_iff.mp stays).resolve_left (by simpa using used)))

/-- A segment that went leaves SND.NXT at or past HighRxt, on an octet that the peer did not report. -/
theorem SendCursor.after_sent (old : SendCursor lw row) (board : SackBoardInv lw row)
    (noText : Unanswered row → built.plan.text = 0#u64)
    (state : Unanswered out → Unanswered row) (iss : out.send.iss = row.send.iss)
    (started : row.send.iss.val ≤ row.send.max.val) (run : output.Conn.sent iR iM eR eM row built now = ok out) :
    SendCursor lw out := by
  have sent := TcpLayerTopTimersBurstSent.sent_rxt_frame iR iM eR eM now row out built run
  obtain ⟨endSeq, cursor⟩ := TcpLayerTopTimersBurstSent.sent_cursor iR iM eR eM now row out built run
  rcases sent with ⟨same, -⟩ | ⟨end_, -, text, -⟩
  · refine ⟨old.toSendMark.of_same state iss cursor.next_sent.from_ (fun none => ?_) same, sent_next_free board old run⟩
    have grown := cursor.max_val
    have none := congrArg UScalar.val (none.trans iss)
    change out.incarnation.send.max.val = _ at none
    exact UScalar.eq_of_val_eq (Nat.le_antisymm (by rw [← none, grown]; exact Nat.le_max_right _ _) started)
  · refine ⟨.of_answered (fun unanswered => text (noText (state unanswered))) ?_, sent_next_free board old run⟩
    change out.incarnation.send_cold.rxt.val ≤ out.incarnation.send.next.val
    have far := cursor.next_sent.past (cursor.end_ne.mpr (.inl (Nat.pos_of_ne_zero fun none_ =>
      text (UScalar.eq_of_val_eq none_))))
    have := cursor.end_val
    omega

end TcpLayerSackInv
