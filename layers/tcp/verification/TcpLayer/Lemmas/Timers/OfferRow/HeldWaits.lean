import TcpLayer.Effect.Output.Constants
import TcpLayer.Effect.Output.ResumeWait
import TcpLayer.Inv.TopInv.RowDefs.WindowWaits
import TcpLayer.Lemmas.Timers.Emit.Row.PersistLeft
import TcpLayer.Lemmas.Timers.Plan.HeldDue

/-! # The persist timer of a row the offer holds runs out in time

Nothing is in flight and something waits. Before the planner ran, `resume_wait` brought the persist timer to the time
of what waits, and `hold` moves it to a later time only when it has run out. The planner answers `Held` to a timer that
ran out, and to text that fits the window, only when the octets of this millisecond are used up; then the timer runs
out in the next one. So `ClosedDue` and `TextWaitsFrom` stand on the row that is left. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv
open TcpLayerTopTimersPlan (StampSpent ProbeDue TextFits)
open TcpLayerTopTimersEmitRow (PersistLeft)

set_option autoImplicit false

namespace TcpLayerTopTimersOfferRow

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- The SYN is acknowledged, nothing is in flight, text or a FIN waits, and no loss is being repaired. -/
structure IdleWaits (row : conn.Conn B E) : Prop where
  acked : row.incarnation.send.iss.val < row.incarnation.send.una.val
  una : row.incarnation.send.una = row.incarnation.send.max
  next : row.incarnation.send.next = row.incarnation.send.una
  waits : 0 < row.send_buffer.len.val ∨ row.incarnation.send.fin = .Queued
  notFast : row.incarnation.congestion.recovery ≠ .Fast
  mssPos : 0 < row.incarnation.agreed.send_mss.val
  initial : row.incarnation.send.max.val ≤ row.incarnation.send.iss.val + 1 →
    row.incarnation.send_cold.iw_sent = 0#u64

/-- What the offer did to `row` before and after the planner held it: `persist` is the timer it leaves. -/
structure HeldRun (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (persist : U64) : Prop where
  resumed : output.Conn.resume_wait iR iM eR eM row = ok row
  left_ : PersistLeft row row.now persist
  spent : StampSpent row → persist.val ≤ row.now.val + 1
  due : ProbeDue row → StampSpent row
  fits : TextFits iR iM eR eM row → StampSpent row

variable {row : conn.Conn B E} {persist wake : U64}

theorem IdleWaits.toWaits (idle : IdleWaits row) : TcpLayerTopTimersWaits.Waits row :=
  idle.waits.elim (fun text => .of_text (by rw [idle.next, Nat.sub_self]; exact text)) .of_queued

/-- The timer that `wait_from` leaves as it is runs out no later than the timeout counted from `since`. -/
theorem IdleWaits.persist_le (idle : IdleWaits row) {since : U64} (still : TcpEffect.waitedFrom row since = row) :
    row.incarnation.timers.persist.val ≤
      since.val + (TcpEffect.persistMsOf row (TcpEffect.rtoMs row)).val := by
  have timers : TcpEffect.waitTimersFrom row since = row.incarnation.timers := congrArg (·.incarnation.timers) still
  have waits := (TcpLayerTopTimersWaits.waitsWith_iff (TcpEffect.unsent_val row)).mpr idle.toWaits
  have from_ : (TcpEffect.persistFrom row since).val ≤ _ + _ :=
    (Library.u64_saturating_add_val _ _).trans_le (Nat.min_le_right _ _)
  refine le_trans (Nat.le_of_not_lt fun later => ?_) from_
  unfold TcpEffect.waitTimersFrom at timers
  rw [ite_eq_left ⟨idle.una.symm, idle.acked, waits, later⟩] at timers
  exact Nat.ne_of_lt later (congrArg (fun timers => timers.persist.val) timers)

/-- **What waits behind a closed window goes in time.** -/
theorem HeldRun.closed (run : HeldRun iR iM eR eM row persist) (idle : IdleWaits row)
    (window : row.incarnation.send.window = 0#u64)
    (counted : row.incarnation.send_cold.ts_bytes_at.val ≤ row.incarnation.retrans.una_since.val)
    (rto : 1 ≤ row.incarnation.rtt.rto.val) :
    ClosedDue { row with owes := false, incarnation.timers := { row.timers with persist := persist, wake := wake } } := by
  have still : TcpEffect.waitedFrom row row.incarnation.retrans.una_since = row :=
    Library.ok_inj (((TcpEffect.resume_wait_effect ..).mpr (.closed window)).symm.trans run.resumed)
  have due := idle.persist_le still
  have delay : TcpEffect.persistMsOf row (TcpEffect.rtoMs row) = TcpEffect.rtoMs row := by
    simp [TcpEffect.persistMsOf, window]
  rw [delay] at due
  refine .inr ?_
  rcases run.left_ with sooner | ⟨over, end_⟩
  · exact .inr (sooner.trans due)
  cases hold : row.incarnation.ecn.timer_hold
  · have spent := run.due { idle with due := over.1, runs := over.2, noHold := hold }
    have next := run.spent spent
    have now := spent.full.2.1
    have positive := TcpEffect.rtoMs_val row
    have far := seq.FAR_val
    exact .inr (show persist.val ≤ row.incarnation.retrans.una_since.val + (TcpEffect.rtoMs row).val by omega)
  · exact .inl ⟨hold, end_ hold⟩

/-- **Text held back for a larger window goes in time.** -/
theorem HeldRun.text (run : HeldRun iR iM eR eM row persist) (idle : IdleWaits row)
    (window : row.incarnation.send.window ≠ 0#u64) (buffered : 0 < row.send_buffer.len.val)
    (counted : row.incarnation.send_cold.ts_bytes_at.val ≤ row.incarnation.retrans.una_since.val) {since : Nat}
    (unaSince : row.incarnation.retrans.una_since.val ≤ since) (from_ : TextWaitsFrom row since) :
    TextWaitsFrom { row with owes := false, incarnation.timers := { row.timers with persist := persist, wake := wake } }
      since := by
  have override := output.SWS_OVERRIDE_MS_val
  have inTime (spent : StampSpent row) : persist.val ≤ max row.now.val (since + output.SWS_OVERRIDE_MS.val) := by
    have := run.spent spent
    have := spent.full.2.1
    omega
  cases hold : row.incarnation.ecn.timer_hold
  case true =>
    rcases run.left_ with sooner | ⟨-, end_⟩
    · exact from_.imp sooner.trans (.imp (fun held => ⟨hold, sooner.trans held.2⟩) fun put_off =>
        ⟨put_off.1, put_off.2.1, .inr (.inl hold)⟩)
    · exact .inr (.inl ⟨hold, end_ hold⟩)
  case false =>
    rcases run.left_ with sooner | ⟨over, -⟩
    case inr => exact .inl (inTime (run.due { idle with due := over.1, runs := over.2, noHold := hold }))
    rcases from_ with soon | held | ⟨put_off, retry, -⟩
    · exact .inl (sooner.trans soon)
    · exact absurd (hold.symm.trans held.1) (by decide)
    have unsent : TcpEffect.unsentOf row > 0#u64 := by
      have value : (TcpEffect.unsentOf row).val = _ := TcpEffect.unsent_val row
      rw [idle.next, Nat.sub_self, Nat.sub_zero] at value
      exact buffered.trans_eq value.symm
    have waiting : TcpEffect.textPutOff row = true := by
      unfold TcpEffect.textPutOff
      rw [show row.incarnation.retrans.first_handoff = _ from put_off]
      exact decide_eq_true unsent
    have go : ∀ out, TcpEffect.ResumeWaitRun iR iM eR eM row out → out = row →
        row.incarnation.timers.persist.val ≤ row.incarnation.retrans.retry_since.val + output.SWS_OVERRIDE_MS.val ∨
          TextFits iR iM eR eM row := by
      intro out resumed same
      match resumed with
      | .closed shut => exact absurd shut window
      | .nothing _ none_ => exact absurd (waiting.symm.trans none_) (by decide)
      | .held .. =>
        refine .inl ((idle.persist_le same).trans (Nat.add_le_add_left ?_ _))
        unfold TcpEffect.persistMsOf
        split
        · exact le_rfl
        · rename_i short
          simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, not_and] at short
          exact Nat.le_of_not_lt (short window)
      | .fits _ _ mss count some_ =>
        exact .inr { idle with
          noHold := hold
          text := unsent
          fits := fun longest positive atMost goes => by
            obtain rfl := Library.ok_inj (mss.symm.trans longest)
            exact TcpLayerTopTimersPlan.sendable_shorter positive atMost count
              (Nat.pos_of_ne_zero fun zero => some_ (UScalar.eq_of_val_eq zero)) goes }
    rcases go row ((TcpEffect.resume_wait_effect ..).mp run.resumed) rfl with soon | goes
    · exact .inr (.inr ⟨put_off, retry, .inr (.inr (sooner.trans soon))⟩)
    · exact .inl (inTime (run.fits goes))

end TcpLayerTopTimersOfferRow
