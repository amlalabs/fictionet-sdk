import TcpLayer.Effect.Output.Constants
import TcpLayer.Effect.Output.ResumeWait
import TcpLayer.Inv.TopInv.RowDefs.WindowWaits
import TcpLayer.Lemmas.Timers.Emit.Row.PersistLeft
import TcpLayer.Lemmas.Timers.Plan.HeldDue
import TcpLayer.Lemmas.Timers.Plan.PlanOfTotal

/-! # The persist timer of a row the offer holds runs out in time

Nothing is in flight and something waits. Before the planner ran, `resume_wait` brought the persist timer to the time
of what waits, and `hold` moves it to a later time only when it has run out. The planner answers `Held` to a timer that
ran out, and to text that fits the window, only when the octets of this millisecond are used up; then the timer runs
out in the next one, unless the window is closed: its probe is empty. So `ProbesTimed` and `TextWaitsFrom` stand on the
row that is left. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv
open TcpLayerTopTimersPlan (StampSpent OverrideDue TextFits HeldFor FinHeldBack)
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
  cwndPos : 0 < row.incarnation.congestion.cwnd.val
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
  due : OverrideDue row → StampSpent row
  fits : TextFits iR iM eR eM row → StampSpent row

variable {row : conn.Conn B E} {persist wake : U64}

theorem IdleWaits.toWaits (idle : IdleWaits row) : TcpLayerTopTimersWaits.Waits row :=
  idle.waits.elim (fun text => .of_text (by rw [idle.next, Nat.sub_self]; exact text)) .of_queued

/-- The timer that `wait_from` leaves as it is runs out no later than the timeout counted from `since`. -/
theorem IdleWaits.persist_le (idle : IdleWaits row) (unprobed : row.incarnation.retrans.probe_ms = 0#u64)
    (unowed : row.incarnation.retrans.probe_owed = .No) {since : U64}
    (still : TcpEffect.waitedFrom row since = row) :
    row.incarnation.timers.persist.val ≤
      since.val + (TcpEffect.persistMsOf row (TcpEffect.rtoMs row)).val := by
  have timers : TcpEffect.waitTimersFrom row since = row.incarnation.timers := congrArg (·.incarnation.timers) still
  have waits := (TcpLayerTopTimersWaits.waitsWith_iff (TcpEffect.unsent_val row)).mpr idle.toWaits
  refine le_trans (Nat.le_of_not_lt fun later => ?_) (TcpEffect.persistFrom_le row since)
  unfold TcpEffect.waitTimersFrom at timers
  rw [ite_eq_left ⟨idle.una.symm, unprobed, unowed, idle.acked, waits, later⟩] at timers
  exact Nat.ne_of_lt later (congrArg (fun timers => timers.persist.val) timers)

/-- Text that no hold keeps back and that `sendable_unsent` lets go fits the window. -/
theorem IdleWaits.text_fits (idle : IdleWaits row) (hold : row.incarnation.ecn.timer_hold = false)
    (unsent : TcpEffect.unsentOf row > 0#u64) {mss count : U64} (longest : output.Conn.data_mss iR iM eR eM row = ok mss)
    (goes : output.Conn.sendable_unsent iR iM eR eM row (TcpEffect.unsentOf row) mss = ok count)
    (some_ : count = 0#u64 → TcpEffect.finGoesValue row 0#u64 (TcpEffect.unsentOf row) = true) :
    TextFits iR iM eR eM row :=
  { idle with
    noHold := hold
    text := unsent
    fits := fun again positive atMost short => by
      obtain rfl := Library.ok_inj (longest.symm.trans again)
      refine TcpLayerTopTimersPlan.sendable_shorter positive atMost goes (Nat.pos_of_ne_zero fun zero => ?_) short
      have none_ := (TcpEffect.finGoesValue_owed (some_ (UScalar.eq_of_val_eq zero))).2
      exact absurd (none_ ▸ unsent) (Nat.lt_irrefl _) }

/-- **Before the first probe the persist timer runs out one RTO after the window closed, or the wait began now, or the
hold of an ECN-Echo is on.** -/
theorem HeldRun.first_probe (run : HeldRun iR iM eR eM row persist) (idle : IdleWaits row)
    (window : row.incarnation.send.window = 0#u64) (unprobed : row.incarnation.retrans.probe_ms = 0#u64)
    (unowed : row.incarnation.retrans.probe_owed = .No)
    (counted : row.incarnation.send_cold.ts_bytes_at.val ≤ row.incarnation.retrans.una_since.val)
    (stuck : HeldFor row) :
    row.incarnation.timers.persist.val ≤ row.incarnation.retrans.una_since.val + (TcpEffect.rtoMs row).val ∨
      row.now.val ≤ row.incarnation.retrans.una_since.val ∨ row.incarnation.ecn.timer_hold = true := by
  have delay : TcpEffect.persistMsOf row (TcpEffect.rtoMs row) = TcpEffect.rtoMs row := by
    simp [TcpEffect.persistMsOf, window]
  have go : ∀ out, TcpEffect.ResumeWaitRun iR iM eR eM row out → out = row →
      row.incarnation.timers.persist.val ≤ row.incarnation.retrans.una_since.val + (TcpEffect.rtoMs row).val ∨
        TextFits iR iM eR eM row ∨ row.incarnation.ecn.timer_hold = true := by
    intro out resumed same
    match resumed with
    | .closed .. => exact .inl (delay ▸ idle.persist_le unprobed unowed same)
    | .nothing opened _ => exact absurd window opened
    | .held .. =>
      rw [TcpEffect.heldSince, ite_eq_left window] at same
      exact .inl (delay ▸ idle.persist_le unprobed unowed same)
    | .fits _ mss count some_ =>
      cases hold : row.incarnation.ecn.timer_hold with
      | true => exact .inr (.inr rfl)
      | false =>
        by_cases text : TcpEffect.unsentOf row > 0#u64
        · exact .inr (.inl (idle.text_fits hold text mss count some_))
        have none_ : TcpEffect.unsentOf row = 0#u64 := UScalar.eq_of_val_eq (Nat.eq_zero_of_not_pos text)
        have empty := (TcpEffect.unsent_val row).symm.trans (congrArg UScalar.val none_)
        rw [idle.next, Nat.sub_self, Nat.sub_zero] at empty
        rw [none_] at count some_
        have goes := some_ (UScalar.eq_of_val_eq
          (Nat.le_zero.mp (TcpLayerSegmentOut.sendable_unsent_bounds iR iM eR eM row _ _ _ count).2))
        rcases stuck with text | ⟨-, held | fast | stays⟩
        · exact absurd empty text.ne'
        · exact absurd (hold.symm.trans held) (by decide)
        · exact absurd fast idle.notFast
        · exact absurd (goes.symm.trans stays) (by decide)
  exact (go row ((TcpEffect.resume_wait_effect ..).mp run.resumed) rfl).imp_right
    (.imp_left fun goes => (run.fits goes).full.2.1.trans counted)

/-- **Text held back for a larger window goes in time.** -/
theorem HeldRun.text (run : HeldRun iR iM eR eM row persist) (idle : IdleWaits row)
    (window : row.incarnation.send.window ≠ 0#u64) (unprobed : row.incarnation.retrans.probe_ms = 0#u64)
    (unowed : row.incarnation.retrans.probe_owed = .No) (buffered : 0 < row.send_buffer.len.val)
    (counted : row.incarnation.send_cold.ts_bytes_at.val ≤ row.incarnation.retrans.una_since.val) {since : Nat}
    (unaSince : row.incarnation.retrans.una_since.val ≤ since) (from_ : TextWaitsFrom row since) :
    TextWaitsFrom { row with owes := false, incarnation.timers := { row.timers with persist := persist, wake := wake } }
      since := by
  have override := output.SWS_OVERRIDE_MS_val
  have inTime (spent : StampSpent row) : persist.val ≤ max row.now.val (since + output.SWS_OVERRIDE_MS.val) := by
    have := run.spent spent
    have := spent.full.2.1
    omega
  have unsent : TcpEffect.unsentOf row > 0#u64 := by
    have value : (TcpEffect.unsentOf row).val = _ := TcpEffect.unsent_val row
    rw [idle.next, Nat.sub_self, Nat.sub_zero] at value
    exact buffered.trans_eq value.symm
  cases hold : row.incarnation.ecn.timer_hold
  case true =>
    rcases run.left_ with sooner | ⟨-, end_⟩
    · exact from_.imp sooner.trans (.imp (fun held => ⟨hold, sooner.trans held.2⟩) fun put_off =>
        ⟨put_off.1, put_off.2.1, .inr (.inl hold)⟩)
    · exact .inr (.inl ⟨hold, end_ hold⟩)
  case false =>
    rcases run.left_ with sooner | ⟨over, -⟩
    case inr => exact .inl (inTime (run.due { idle with window, text := unsent, due := over.1, runs := over.2, noHold := hold }))
    rcases from_ with soon | held | ⟨put_off, retry, -⟩
    · exact .inl (sooner.trans soon)
    · exact absurd (hold.symm.trans held.1) (by decide)
    have go : ∀ out, TcpEffect.ResumeWaitRun iR iM eR eM row out → out = row →
        row.incarnation.timers.persist.val ≤ row.incarnation.retrans.retry_since.val + output.SWS_OVERRIDE_MS.val ∨
          TextFits iR iM eR eM row := by
      intro out resumed same
      match resumed with
      | .closed shut _ => exact absurd shut window
      | .nothing _ none_ => exact nomatch none_.symm.trans put_off
      | .held .. =>
        rw [TcpEffect.heldSince, ite_eq_right window] at same
        exact .inl ((idle.persist_le unprobed unowed same).trans (Nat.add_le_add_left (TcpEffect.persistMsOf_open window _) _))
      | .fits _ mss count some_ => exact .inr (idle.text_fits hold unsent mss count some_)
    rcases go row ((TcpEffect.resume_wait_effect ..).mp run.resumed) rfl with soon | goes
    · exact .inr (.inr ⟨put_off, retry, .inr (.inr (sooner.trans soon))⟩)
    · exact .inl (inTime (run.fits goes))

end TcpLayerTopTimersOfferRow
