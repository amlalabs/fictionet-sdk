import TcpLayer.Effect.Output.Sent
import TcpLayer.Effect.Output.SkipSacked
import TcpLayer.Lemmas.Scoreboard.FirstHoleBetween
import TcpLayer.Lemmas.Scoreboard.FirstHoleTotal

/-! # SND.NXT after a segment went

A segment that uses sequence space moves SND.NXT to its end, and past the text there that the peer reported since the
timeout (RFC 2018 section 5). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopTimersBurstSent

variable {B E : Type}

/-- `next` is SND.NXT after the row `old` sent the sequence space from `seqNo` to `endSeq`. -/
structure NextSent (old : conn.Conn B E) (seqNo endSeq next : U64) : Prop where
  from_ : old.incarnation.send.next.val ≤ next.val
  stays : endSeq = seqNo → next = old.incarnation.send.next
  past : endSeq ≠ seqNo → endSeq.val ≤ next.val
  within : next.val ≤ max (max endSeq.val old.incarnation.send.next.val) old.incarnation.send.max.val
  unreported : old.sacked.len.val = 0 → endSeq ≠ seqNo → next.val = max endSeq.val old.incarnation.send.next.val

theorem NextSent.of_same {old before : conn.Conn B E} {seqNo endSeq next : U64} (sent : NextSent old seqNo endSeq next)
    (same : old.incarnation.send.next = before.incarnation.send.next)
    (max : old.incarnation.send.max = before.incarnation.send.max) (sacked : old.sacked = before.sacked) :
    NextSent before seqNo endSeq next := by
  obtain ⟨from_, stays, past, within, unreported⟩ := sent
  rw [same] at from_ stays within unreported
  rw [max] at within
  rw [sacked] at unreported
  exact ⟨from_, stays, past, within, unreported⟩

theorem sentMaxSeq_val (row : conn.Conn B E) (endSeq : U64) :
    (TcpEffect.sentMaxSeq row endSeq).val = max endSeq.val row.incarnation.send.max.val := by
  unfold TcpEffect.sentMaxSeq
  split <;> scalar_tac

private theorem nextSent_end (old : conn.Conn B E) (plan : output.Plan) (endSeq : U64) :
    NextSent old plan.seq endSeq (TcpEffect.sentNextSeq old plan endSeq) := by
  unfold TcpEffect.sentNextSeq
  split
  · rename_i moves
    obtain ⟨used, ahead⟩ := (Bool.and_eq_true _ _).mp moves
    have ahead : old.incarnation.send.next.val < endSeq.val := of_decide_eq_true ahead
    exact ⟨ahead.le, fun same => absurd same (bne_iff_ne.mp used), fun _ => Nat.le_refl _, by omega, fun _ _ => by omega⟩
  · rename_i stays
    have low : endSeq ≠ plan.seq → endSeq.val ≤ old.incarnation.send.next.val := fun used =>
      Nat.not_lt.mp fun ahead => stays ((Bool.and_eq_true _ _).mpr ⟨bne_iff_ne.mpr used, decide_eq_true ahead⟩)
    exact ⟨Nat.le_refl _, fun _ => rfl, low, by omega, fun _ used => by have := low used; omega⟩

variable {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- The skip changes SND.NXT alone. -/
theorem sent_skip_next {old moved : conn.Conn B E} {plan : output.Plan} {endSeq : U64} {flight : flight.Flight E}
    (run : TcpEffect.SentSkipRun iR iM eR eM (TcpEffect.sentWithSend old plan endSeq flight) plan endSeq moved) :
    ∃ next, moved = { TcpEffect.sentWithSend old plan endSeq flight with incarnation.send.next := next } ∧
      NextSent old plan.seq endSeq next := by
  have sent := nextSent_end old plan endSeq
  cases run with
  | stays => exact ⟨_, rfl, sent⟩
  | skips skips run =>
    have used : endSeq ≠ plan.seq := bne_iff_ne.mp ((Bool.and_eq_true _ _).mp skips).1
    obtain ⟨hole⟩ := (TcpEffect.skip_sacked_effect iR iM eR eM _ _).mp run
    obtain ⟨from_, within, empty⟩ := TcpLayerScoreboard.runs_first_hole_between hole
    have most := sentMaxSeq_val old endSeq
    have moved := sent.within
    change _ ≤ max (TcpEffect.sentNextSeq old plan endSeq).val (TcpEffect.sentMaxSeq old endSeq).val at within
    exact ⟨_, rfl, sent.from_.trans from_, fun same => absurd same used, fun _ => (sent.past used).trans from_,
      by omega, fun none_ _ => (congrArg UScalar.val (empty none_)).trans (sent.unreported none_ used)⟩

/-- The skip always answers on a scoreboard within its storage. -/
theorem sent_skip_total (lw : PoolProofs.Lawful eR eM) (row : conn.Conn B E) (plan : output.Plan) (endSeq : U64)
    (room : row.sacked.len.val ≤ (lw.view row.sacked.rows).length) :
    ∃ next, TcpEffect.SentSkipRun iR iM eR eM row plan endSeq { row with incarnation.send.next := next } := by
  cases skips : TcpEffect.sentSkips row plan endSeq with
  | false => exact ⟨_, .stays skips⟩
  | true =>
    obtain ⟨next, _, hole, -⟩ := TcpLayerScoreboard.runs_first_hole_total lw row.sacked room
      row.incarnation.send.next row.incarnation.send.max
    exact ⟨next, .skips skips ((TcpEffect.skip_sacked_effect iR iM eR eM _ _).mpr (.mk hole))⟩

end TcpLayerTopTimersBurstSent
