import TcpLayer.Effect.Alive.ZwpAcked
import TcpLayer.Effect.Arrive.DuplicateSteps
import TcpLayer.Effect.Arrive.EnterSackRecovery
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskSpec

/-! # The mark of a row that the layer below put off, through the receipt of a segment

The mark is a bit of the cold mask. The receive path writes the mask at its other bits: it computes the mask again
(`refresh_mark`), or starts and ends Limited Transmit. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {row next : conn.Conn B E}

/-- The mark, in a cold mask, of a row that the layer below put off. -/
def deferralMark (mask : U8) : Nat := mask.val &&& conn.COLD_DEFERRED.val

/-- `next` is marked as `row` is. -/
abbrev MarkKept (next row : conn.Conn B E) : Prop := deferralMark next.cold_mask = deferralMark row.cold_mask

private theorem limited_apart : conn.COLD_LIMITED.val &&& conn.COLD_DEFERRED.val = 0 := by
  rw [conn.COLD_LIMITED_eq, conn.COLD_DEFERRED_eq]
  decide

private theorem mark_without_limited (mask : U8) :
    deferralMark (mask &&& ~~~conn.COLD_LIMITED) = deferralMark mask := by
  unfold deferralMark
  rw [UScalar.val_and, Nat.and_assoc, conn.COLD_LIMITED_eq, conn.COLD_DEFERRED_eq]
  exact congrArg _ (by decide)

theorem refresh_mark (run : conn.Conn.refresh_cold_mask iR iM eR eM row = ok next) : MarkKept next row := by
  obtain ⟨_, shaped, kept⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec iR iM eR eM row
  obtain rfl := Library.ok_inj (run.symm.trans shaped)
  exact kept

theorem clear_limited_mark (row : conn.Conn B E) :
    MarkKept (TcpLayerTopTimersTickRto.clearLimitedTransmit row) row := by
  refine (apply_ite deferralMark _ _ _).trans ?_
  split
  · exact mark_without_limited _
  · rfl

theorem zwp_acked_mark (run : alive.Conn.zwp_acked iR iM eR eM row = ok next) : MarkKept next row := by
  cases (zwp_acked_effect iR iM eR eM row next).mp run with
  | beforeSyn _ refresh | afterSyn _ refresh => exact (refresh_mark refresh).trans (congrArg deferralMark rfl)

theorem EnterSackDupStep.mark {eceBlock newSack : Bool}
    (step : EnterSackDupStep iR iM eR eM row eceBlock newSack next) : MarkKept next row := by
  cases step with
  | counted _ _ _ _ refresh =>
    exact (refresh_mark refresh).trans (enterSackDupRow_mask row eceBlock limited_apart)
  | unseen | keep => rfl

theorem duplicate_mark {seg : arrive.Seg} {eceBlock newSack : Bool}
    (run : arrive.Conn.duplicate iR iM eR eM row seg eceBlock newSack = ok next) : MarkKept next row := by
  have counted {out : conn.Conn B E} (ep : DuplicateEpCheck iR iM eR eM row out) : MarkKept out row := by
    obtain ⟨_, rfl, -⟩ := ep.writes
    rfl
  have ended {recovery : congestion.Recovery} {before out : conn.Conn B E}
      (tail : DuplicateSackTail iR iM eR eM recovery before out) : MarkKept out before := by
    obtain ⟨_, _, _, _, rfl, -⟩ := tail.writes
    rfl
  cases duplicate_to_run iR iM eR eM run with
  | uncounted ep _ tail => exact (ended tail).trans (counted ep)
  | @duplicate _ _ _ _ _ first second third _ ep _ _ _ _ limited resend tail =>
    have credited : MarkKept second first := by
      rw [limited]
      unfold duplicateLimited
      dsimp only
      split
      · rfl
      · split
        · split <;> rfl
        · rfl
        · split
          · exact allowLimited_mask _ eceBlock limited_apart
          · rfl
    have resent : MarkKept third second := by
      cases resend with
      | keep => rfl
      | first _ cleared entry ece refresh =>
        rw [conn.Conn.clear_limited_transmit_eq] at cleared
        obtain rfl := Library.ok_inj cleared
        refine (refresh_mark refresh).trans (.trans ?_ (clear_limited_mark second))
        cases ece <;> cases entry with
        | fast => rfl
        | enter _ budget cap =>
          rw [init_recovery_budget_eq] at budget
          obtain rfl := Library.ok_inj budget
          obtain ⟨_, _, rfl⟩ := cap_successive_loss_writes iR iM eR eM cap
          rfl
    exact (ended tail).trans (resent.trans (credited.trans (counted ep)))

end TcpEffect
