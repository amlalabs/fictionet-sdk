import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitRtoWaiting
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitTimeoutBackoffEstimate
import TcpLayer.Lemmas.Timers.Rto.Specs
import TcpLayer.Lemmas.Timers.Tick.Calm.Idle
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Row.IdleDueTrueRfc
import TcpLayer.Lemmas.Timers.Tick.Rto
import TcpLayer.Effect.Conn.TimersNone
import TcpLayer.Effect.Arrive.ReturnsToListen

/-! # Phase 4 (`TcpLayerTopTimersTickReturnRun`): the R2 returns of `Conn::tick`, run

`output.Conn.tick` (`layers/tcp/src/output.rs` `fn tick`) on a SYN-RECEIVED row whose wake
is reached, whose user timeout is not due, and whose retransmission timer is reached with the
SYN-ACK outstanding runs `retransmit_timeout`. When R2 is reached there (`R2Hit`), the row first
takes the R1 marks (`R1Marked`: negative advice owed, and the first time with reports on the
excessive-retransmission report), then

* `ReturnListen`, the row returns to LISTEN (opened passively, the user has not called CLOSE)
  and is not a TIME-WAIT reopen: `listen_again`
  puts it back in LISTEN (`tick_return_listen_run`);
* `ReturnTimeWait`, the row reopened a saved TIME-WAIT: `restore_time_wait` puts that back,
  and the row is deleted (`close_row`, report `Normal`) when its 2 MSL already ran out
  (`tick_return_tw_run`).

The rest of `Conn::tick` after `retransmit_timeout` returns (the delayed-ACK, persist and wake
steps) finds every timer of the new row stopped except the TIME-WAIT one and changes nothing.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv
open TcpLayerTopTimersTickRto (clearLimitedTransmit rtoExpiryCount)
open TcpLayerTopTimersTickRow (idleUtAtFar)
open TcpLayerTopTimersTickCalmIdle (IdleKept IdleNoClose idle_due_kept idle_due_kept_of
  idleKept_fields)
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

namespace TcpLayerTopTimersTickReturnRun

variable {B E : Type}

/-- `retransmit_timeout`'s R1 condition (RFC 9293 section 3.8.3) on the row it runs on. -/
def R1Hit (row : conn.Conn B E) (_now : U64) : Prop :=
  let syn : Bool := decide (row.send.una = row.send.iss)
  let zwp : Bool := !syn && (row.send.window == 0#u64)
  let zwpAnswered : Prop :=
    row.send.una ≠ row.send.iss ∧ row.send.window = 0#u64 ∧ row.incarnation.probe_answered = conn.Answered.Yes
  let since : U64 := if zwp then row.retrans.probe_since else row.retrans.retry_since
  since.val < seq.FAR.val ∧ conn.R1_RETRANSMISSIONS.val ≤ (rtoExpiryCount row).val ∧ ¬ zwpAnswered

/-- `retransmit_timeout`'s R2 condition on the row it runs on. -/
def R2Hit (row : conn.Conn B E) (now : U64) : Prop :=
  let syn : Bool := decide (row.send.una = row.send.iss)
  let zwp : Bool := !syn && (row.send.window == 0#u64)
  let zwpAnswered : Prop :=
    row.send.una ≠ row.send.iss ∧ row.send.window = 0#u64 ∧ row.incarnation.probe_answered = conn.Answered.Yes
  let since : U64 := if zwp then row.retrans.probe_since else row.retrans.retry_since
  let r2 : U64 := if syn then row.retrans.r2_syn_ms else row.settings.r2_ms
  since.val < seq.FAR.val ∧ conn.R1_RETRANSMISSIONS.val < (rtoExpiryCount row).val ∧
    r2.val < seq.FAR.val ∧ r2.val ≤ now.val - since.val ∧ ¬ zwpAnswered

/-- `rowR1` has Limited Transmit cleared before counting the timeout. Reaching R1
owes negative advice, marks `COLD_RX`, and on the first crossing with reports on
queues the excessive-retransmission report. -/
def R1Marked (row rowR1 : conn.Conn B E) (now : U64) : Prop :=
  (R1Hit row now →
    rowR1 = { clearLimitedTransmit row with
      incarnation.cold_mask := if row.retrans.r1_advised then (clearLimitedTransmit row).cold_mask
        else (clearLimitedTransmit row).cold_mask ||| conn.COLD_RX,
      incarnation.retrans := { row.retrans with
        retransmissions := rtoExpiryCount row
        r1_advised := true
        negative_advice_owed := true },
      reports :=
        match row.retrans.r1_advised, row.settings.reports with
        | false, conn.ReportSwitch.On => { row.reports with r1 := true, pending := true }
        | _, _ => row.reports }) ∧
  (¬ R1Hit row now →
    rowR1 = { clearLimitedTransmit row with
      incarnation.retrans := { row.retrans with retransmissions := rtoExpiryCount row } })

/-- Idle settlement and the R1 marks preserve the saved incarnation. -/
theorem marked_restore_saved {row rowI rowR1 : conn.Conn B E} {now : U64}
    (idle : IdleKept row rowI now) (marked : R1Marked rowI rowR1 now) :
    rowR1.reopen.saved = row.reopen.saved := by
  have idleSaved : rowI.reopen.saved = row.reopen.saved := by
    rcases idle with rfl | ⟨r1, _, rfl, rearmed⟩
    · rfl
    · rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> rfl
  by_cases hit : R1Hit rowI now
  · rw [marked.1 hit]
    exact idleSaved
  · rw [marked.2 hit]
    exact idleSaved

/-- The tick takes `retransmit_timeout`'s R2 branch on a SYN-RECEIVED row (conditions on the
row `Conn::tick` runs on). -/
structure ReturnDue (row : conn.Conn B E) (now : U64) : Prop where
  syn_received : row.state = .SynReceived
  wake_due : row.timers.wake.val ≤ now.val ∧ row.timers.wake.val < seq.FAR.val
  idle_kept : IdleNoClose row now
  retransmit_due : row.timers.retransmit.val ≤ now.val ∧ row.timers.retransmit.val < seq.FAR.val
  outstanding : row.send.una.val < row.send.max.val
  r2_hit : R2Hit row now

/-- The R2 return to LISTEN: not a TIME-WAIT reopen, and the row returns to
LISTEN (`returns_to_listen`: opened passively, the user has not called CLOSE). -/
def ReturnListen (row : conn.Conn B E) (now : U64) : Prop :=
  ReturnDue row now ∧
  ¬ (row.reopen.from_tw = true ∧ row.reopen.saved.isSome = true) ∧
  TcpLayerReturnsToListen.returnsToListen row = true

/-- The R2 return to the saved TIME-WAIT. -/
def ReturnTimeWait (row : conn.Conn B E) (now : U64) : Prop :=
  ReturnDue row now ∧ row.reopen.from_tw = true ∧ row.reopen.saved.isSome = true

/-- Whether a row is TIME-WAIT with its 2 MSL run out at `now` (`time_wait_due`). -/
def TwDue (row : conn.Conn B E) (now : U64) : Prop :=
  row.state = conn.State.TimeWait ∧
  ((row.timers.time_wait.val ≤ now.val ∧ row.timers.time_wait.val < seq.FAR.val) ∨
    (now = seq.FAR ∧ row.incarnation.tw_at_far = true))

theorem r1Hit_congr {r r' : conn.Conn B E} {now : U64} (hs : r'.send = r.send)
    (hr : r'.retrans = r.retrans) (hp : r'.incarnation.probe_answered = r.incarnation.probe_answered) :
    R1Hit r' now ↔ R1Hit r now := by
  unfold R1Hit rtoExpiryCount; rw [hs, hr, hp]

theorem r2Hit_congr {r r' : conn.Conn B E} {now : U64} (hs : r'.send = r.send)
    (hr : r'.retrans = r.retrans) (hp : r'.incarnation.probe_answered = r.incarnation.probe_answered)
    (settings : r'.settings = r.settings) :
    R2Hit r' now ↔ R2Hit r now := by
  unfold R2Hit rtoExpiryCount; rw [hs, hr, hp, settings]

/-- The probe answer is one of the fields `idle_due` keeps. -/
theorem idleKept_probe {r r' : conn.Conn B E} {now : U64} (h : IdleKept r r' now) :
    r'.incarnation.probe_answered = r.incarnation.probe_answered := by
  rcases h with rfl | ⟨r1, _, rfl, rearmed⟩
  · rfl
  · rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> rfl

private theorem idleKept_settings {r r' : conn.Conn B E} {now : U64} (h : IdleKept r r' now) :
    r'.settings = r.settings := by
  rcases h with rfl | ⟨r1, _, rfl, rearmed⟩
  · rfl
  · rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> rfl

/-- The tail of `Conn::tick` after `retransmit_timeout` on a row whose delayed-ACK and persist
timers are stopped and whose wake is the earliest of its timers changes nothing. -/
theorem tick_tail_stopped {row2 : conn.Conn B E} {now : U64} {a' : Bool} {at' pt' wt' : U64}
    (hack : row2.timers.ack = seq.FAR) (hper : row2.timers.persist = seq.FAR)
    (hwake : row2.timers.wake.val = min row2.timers.retransmit.val
      (min row2.timers.ack.val (min row2.timers.time_wait.val
        (min row2.timers.persist.val row2.timers.idle.val))))
    (hack_s : if row2.timers.ack.val ≤ now.val ∧ row2.timers.ack.val < seq.FAR.val
      then a' = true ∧ at' = seq.FAR else a' = row2.ack_owed ∧ at' = row2.timers.ack)
    (hpers_s : pt' = seq.FAR ∨ pt' = row2.timers.persist)
    (hwt : wt'.val = min row2.timers.retransmit.val
      (min at'.val (min row2.timers.time_wait.val (min pt'.val row2.timers.idle.val)))) :
    { row2 with
        incarnation.ack_owed := a'
        incarnation.timers := { row2.timers with ack := at', persist := pt', wake := wt' } } = row2 := by
  have hna : ¬ (row2.timers.ack.val ≤ now.val ∧ row2.timers.ack.val < seq.FAR.val) := by
    rw [hack]; exact fun h => Nat.lt_irrefl _ h.2
  rw [ite_eq_right_of_eq_false _ _ (eq_false hna)] at hack_s
  obtain ⟨rfl, rfl⟩ := hack_s
  have hp : pt' = row2.timers.persist := by
    rcases hpers_s with h | h
    · rw [h, hper]
    · exact h
  subst hp
  have hw : wt' = row2.timers.wake := UScalar.eq_of_val_eq (by rw [hwt, hwake])
  subst hw
  rfl

/-- The fields of the tick's input `retransmit_timeout_spec` and `idle_due_spec` read. -/
structure RunPre (row : conn.Conn B E) : Prop where
  iss : HasFourTuple row.state → row.send.iss.val ≤ row.send.una.val
  una : row.send.una.val ≤ row.send.max.val
  diff : row.send.max.val - row.send.una.val ≤ 1073741826
  mss : row.congestion.mss.val ≤ 65535
  cfg : row.rtt_config =
    { granularity := 1#u64, initial_rto := 1000#u64, minimum := 1000#u64,
      maximum := some 60000#u64 }
  valid : (RttProofs.config row.rtt_config).Valid
  bounded : (RttProofs.tcp row.rtt).Bounded
  rto_lo : 1000 ≤ row.rtt.rto.val
  rto_hi : row.rtt.rto.val ≤ 60000
  idle_exact : row.timers.idle.val = min row.keep_alive_at.val row.user_timeout_at.val ∧
    (row.idle = conn.Idle.Off → row.keep_alive_at = seq.FAR ∧ row.user_timeout_at = seq.FAR) ∧
    (row.idle = conn.Idle.On →
      row.keep_alive_at.val = keepAliveDeadline row ∧
      row.user_timeout_at.val = userTimeoutDeadline row)

/-- The shared part of both returns: the tick runs `idle_due` (which keeps the row) and then
`retransmit_timeout`, which returns `row2`; the tick's result is `row2` when the tail finds the
delayed-ACK and persist timers stopped. -/
theorem tick_return_core
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row row1 : conn.Conn B E) (now : U64) (hle : row.now.val ≤ now.val) (hpre : RunPre row)
    (hdue : ReturnDue row now)
    (hrun : output.Conn.tick bR bM eR eM row now = ok row1) :
    ∃ rowI row2,
      IdleKept ({ ({ row with now := now } : conn.Conn B E) with owes := true } : conn.Conn B E)
        rowI now ∧
      output.Conn.retransmit_timeout bR bM eR eM rowI now = ok row2 ∧
      (row2.timers.ack = seq.FAR → row2.timers.persist = seq.FAR →
        row2.timers.wake.val = min row2.timers.retransmit.val
          (min row2.timers.ack.val (min row2.timers.time_wait.val
            (min row2.timers.persist.val row2.timers.idle.val))) →
        row1 = row2) := by
  have hnow' : (if row.now.val < now.val then now else row.now) = now := by
    split
    · rfl
    · rename_i hn
      exact UScalar.eq_of_val_eq (by omega)
  have hspec := TcpLayerTopTimersTickRto.output_tick_spec bR bM eR eM row now hpre.iss hpre.una
    hpre.diff hpre.mss hpre.cfg hpre.valid hpre.bounded hpre.rto_lo hpre.rto_hi hpre.idle_exact
  dsimp only at hspec
  rw [hnow'] at hspec
  obtain ⟨row', htick, _, _, _, hwake⟩ := hspec
  rw [hrun] at htick
  have hr1 : row1 = row' := ok_inj htick
  subst hr1
  have hntw : ¬ (row.state = conn.State.TimeWait ∧
      ((row.timers.time_wait.val ≤ now.val ∧ row.timers.time_wait.val < seq.FAR.val) ∨
       (now = seq.FAR ∧ row.incarnation.tw_at_far = true))) := by
    rw [hdue.syn_received]; exact fun h => by cases h.1
  have noOrphan : TcpEffect.isFinWait2Due row now ≠ true := by
    intro expired
    have state := TcpEffect.isFinWait2Due_state expired
    rw [show row.incarnation.state = .SynReceived from hdue.syn_received] at state
    cases state
  obtain ⟨closed, rowI, hidl, _, hcf⟩ := hwake
    ⟨TcpEffect.tickWakeDue_iff.mpr (Or.inl hdue.wake_due), hntw, noOrphan⟩
  obtain ⟨rI', hI'⟩ := idle_due_kept_of bR bM eR eM
    ({ ({ row with now := now } : conn.Conn B E) with owes := true } : conn.Conn B E) now
    hpre.iss hpre.idle_exact hdue.idle_kept
  have hpair : (closed, rowI) = (false, rI') := ok_inj (hidl.symm.trans hI')
  have hcl : closed = false := (Prod.mk.inj hpair).1
  have hrI : rowI = rI' := (Prod.mk.inj hpair).2
  subst hcl
  subst hrI
  obtain ⟨hk, _⟩ := idle_due_kept bR bM eR eM
    ({ ({ row with now := now } : conn.Conn B E) with owes := true } : conn.Conn B E) rowI now
    hpre.iss hpre.idle_exact hI'
  have kept := idleKept_fields hk
  obtain ⟨row2, hstep, a', at', pt', wt', hack_s, hpers_s, hwt, hrow1⟩ := hcf rfl
  have hrtI : rowI.timers.retransmit.val ≤ now.val ∧ rowI.timers.retransmit.val < seq.FAR.val := by
    rw [kept.timers_retransmit]; exact hdue.retransmit_due
  have hmaxI : rowI.send.una.val < rowI.send.max.val := by rw [kept.send]; exact hdue.outstanding
  have active : ¬ ((decide (rowI.send.max = rowI.send.una) && rowI.ecn.timer_hold) = true) := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    rintro ⟨same, _⟩
    rw [same] at hmaxI
    exact (Nat.lt_irrefl _ hmaxI)
  simp only [hrtI, active] at hstep
  refine ⟨rowI, row2, hk, hstep, fun ha hp hwk => ?_⟩
  rw [hrow1]
  have persist : pt' = seq.FAR ∨ pt' = row2.timers.persist := by
    split at hpers_s
    · exact Or.inl hpers_s
    · exact Or.inr hpers_s
  exact tick_tail_stopped ha hp hwk hack_s persist hwt

/-- `retransmit_timeout` on the row `idle_due` kept, in the R2 branch: its result from the
row with the R1 marks. -/
theorem retransmit_r2_spec
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row rowI row2 : conn.Conn B E) (now : U64) (hpre : RunPre row)
    (hk : IdleKept ({ ({ row with now := now } : conn.Conn B E) with owes := true } : conn.Conn B E)
      rowI now)
    (hr2 : R2Hit row now)
    (hstep : output.Conn.retransmit_timeout bR bM eR eM rowI now = ok row2) :
    ∃ rowR1, R1Marked rowI rowR1 now ∧
      (rowI.state = .SynReceived ∧ rowI.reopen.from_tw = true ∧ rowI.reopen.saved.isSome = true →
        ∃ self1 b4,
          arrive.Conn.restore_time_wait bR bM eR eM rowR1 = ok self1 ∧
          conn.Conn.time_wait_due bR bM eR eM self1 now = ok b4 ∧
          (b4 = true →
            arrive.Conn.close_row bR bM eR eM
              { self1 with
                reports := { self1.reports with close := conn.CloseReport.Normal, pending := true } }
              = ok row2) ∧
          (b4 = false → row2 = self1)) ∧
      (rowI.state = .SynReceived ∧ ¬ (rowI.reopen.from_tw = true ∧ rowI.reopen.saved.isSome = true) ∧
        TcpLayerReturnsToListen.returnsToListen rowI = true →
        arrive.Conn.passive_back_to_listen bR bM eR eM rowR1 = ok row2) := by
  have keptIdleFields := idleKept_fields hk
  have hprb := idleKept_probe hk
  have hspec := TcpLayerTopTimersTickRto.retransmit_timeout_spec bR bM eR eM rowI now
    (by rw [keptIdleFields.send]; exact hpre.una) (by rw [keptIdleFields.send]; exact hpre.diff)
    (by rw [keptIdleFields.congestion]; exact hpre.mss)
    (by rw [keptIdleFields.rtt_config]; exact hpre.cfg) (by rw [keptIdleFields.rtt_config]; exact hpre.valid)
    (by rw [keptIdleFields.rtt]; exact hpre.bounded)
    (by rw [keptIdleFields.rtt]; exact hpre.rto_lo) (by rw [keptIdleFields.rtt]; exact hpre.rto_hi)
  dsimp only at hspec
  obtain ⟨row', hrt, hR2, _⟩ := hspec
  rw [hstep] at hrt
  have h2 : row2 = row' := ok_inj hrt
  subst h2
  have hr2I : R2Hit rowI now := (r2Hit_congr keptIdleFields.send keptIdleFields.retrans hprb (idleKept_settings hk)).2 hr2
  obtain ⟨htw, hla, _⟩ := hR2 hr2I
  refine ⟨_, ⟨fun h => ite_eq_left_of_eq_true _ _ (eq_true h),
    fun h => ite_eq_right_of_eq_false _ _ (eq_false h)⟩, htw, hla⟩

/-- **The R2 return to LISTEN, run.** The tick's result is `listen_again` of the row with the
R1 marks, from the row `idle_due` kept. -/
theorem tick_return_listen_run
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row row1 : conn.Conn B E) (now : U64) (hle : row.now.val ≤ now.val) (hpre : RunPre row)
    (hdue : ReturnListen row now)
    (hrun : output.Conn.tick bR bM eR eM row now = ok row1) :
    ∃ rowI rowR1,
      IdleKept ({ ({ row with now := now } : conn.Conn B E) with owes := true } : conn.Conn B E)
        rowI now ∧
      R1Marked rowI rowR1 now ∧
      arrive.Conn.passive_back_to_listen bR bM eR eM rowR1 = ok row1 := by
  obtain ⟨rowI, row2, hk, hstep, htail⟩ :=
    tick_return_core bR bM eR eM row row1 now hle hpre hdue.1 hrun
  have kept := idleKept_fields hk
  obtain ⟨rowR1, hmark, _, hla⟩ := retransmit_r2_spec bR bM eR eM row rowI row2 now hpre hk
    hdue.1.r2_hit hstep
  have hreop : rowI.reopen = row.reopen := by
    rcases hk with rfl | ⟨r1, _, rfl, rearmed⟩
    · rfl
    · rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> rfl
  have hback : TcpLayerReturnsToListen.returnsToListen rowI =
      TcpLayerReturnsToListen.returnsToListen row := by
    rcases hk with rfl | ⟨r1, _, rfl, rearmed⟩
    · rfl
    · rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> rfl
  have hl := hla ⟨by rw [kept.state]; exact hdue.1.syn_received, by rw [hreop]; exact hdue.2.1,
    by rw [hback]; exact hdue.2.2⟩
  obtain ⟨rs, row', _, hla', hrow', _, hwk, _⟩ :=
    TcpLayerTopTimersTickRto.passive_back_to_listen_spec bR bM eR eM rowR1
  rw [hl] at hla'
  have h2 : row2 = row' := ok_inj hla'
  subst h2
  have hNONE : conn.Timers.NONE.ack = seq.FAR ∧ conn.Timers.NONE.persist = seq.FAR ∧
      conn.Timers.NONE.retransmit = seq.FAR ∧ conn.Timers.NONE.time_wait = seq.FAR ∧
      conn.Timers.NONE.idle = seq.FAR := by
    simp [conn.Timers.NONE_eq]
  have hta : row2.timers.ack = seq.FAR := by rw [hrow']; exact hNONE.1
  have htp : row2.timers.persist = seq.FAR := by rw [hrow']; exact hNONE.2.1
  have hwv : row2.timers.wake.val = min row2.timers.retransmit.val
      (min row2.timers.ack.val (min row2.timers.time_wait.val
        (min row2.timers.persist.val row2.timers.idle.val))) := by
    rw [hwk]
    rw [hrow']
    simp only [conn.Conn.timers, hNONE.1, hNONE.2.1, hNONE.2.2.1, hNONE.2.2.2.1, hNONE.2.2.2.2, Nat.min_self]
  refine ⟨rowI, rowR1, hk, hmark, ?_⟩
  rw [htail hta htp hwv]
  exact hl

/-- **The R2 return to TIME-WAIT, run.** The tick's result is `restore_time_wait` of the row
with the R1 marks, deleted (`close_row`, report `Normal`) when the restored 2 MSL already ran
out at `now`. -/
theorem tick_return_tw_run
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row row1 : conn.Conn B E) (now : U64) (hle : row.now.val ≤ now.val) (hpre : RunPre row)
    (hdue : ReturnTimeWait row now)
    (hrun : output.Conn.tick bR bM eR eM row now = ok row1) :
    ∃ rowI rowR1 self1,
      IdleKept ({ ({ row with now := now } : conn.Conn B E) with owes := true } : conn.Conn B E)
        rowI now ∧
      R1Marked rowI rowR1 now ∧
      arrive.Conn.restore_time_wait bR bM eR eM rowR1 = ok self1 ∧
      (TwDue self1 now →
        arrive.Conn.close_row bR bM eR eM
          { self1 with
            reports := { self1.reports with close := conn.CloseReport.Normal, pending := true } }
          = ok row1) ∧
      (¬ TwDue self1 now → row1 = self1) := by
  obtain ⟨rowI, row2, hk, hstep, htail⟩ :=
    tick_return_core bR bM eR eM row row1 now hle hpre hdue.1 hrun
  have kept := idleKept_fields hk
  obtain ⟨rowR1, hmark, htw, _⟩ := retransmit_r2_spec bR bM eR eM row rowI row2 now hpre hk
    hdue.1.r2_hit hstep
  have hreop : rowI.reopen = row.reopen := by
    rcases hk with rfl | ⟨r1, _, rfl, rearmed⟩
    · rfl
    · rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> rfl
  obtain ⟨self1, b4, hres, hdueb, hcl, hkeep⟩ :=
    htw ⟨by rw [kept.state]; exact hdue.1.syn_received, by rw [hreop]; exact hdue.2.1, by rw [hreop]; exact hdue.2.2⟩
  obtain ⟨b, hb, hbiff⟩ := TcpLayerTopTimersTickRow.time_wait_due_spec bR bM eR eM self1 now
  rw [hdueb] at hb
  have hbb : b4 = b := ok_inj hb
  subst hbb
  have hNONE : conn.Timers.NONE.ack = seq.FAR ∧ conn.Timers.NONE.persist = seq.FAR ∧
      conn.Timers.NONE.retransmit = seq.FAR ∧ conn.Timers.NONE.time_wait = seq.FAR ∧
      conn.Timers.NONE.idle = seq.FAR := by
    simp [conn.Timers.NONE_eq]
  refine ⟨rowI, rowR1, self1, hk, hmark, hres, fun hd => ?_, fun hd => ?_⟩
  · have hb4 : b4 = true := hbiff.2 hd
    have hc := hcl hb4
    obtain ⟨rs, row', _, hcl', hrow', _, _, _, hwk⟩ := TcpLayerTopTimersTickRow.close_row_spec bR bM eR eM
      { self1 with reports := { self1.reports with close := conn.CloseReport.Normal, pending := true } }
    rw [hc] at hcl'
    have h2 : row2 = row' := ok_inj hcl'
    subst h2
    have hta : row2.timers.ack = seq.FAR := by rw [hrow']; exact hNONE.1
    have htp : row2.timers.persist = seq.FAR := by rw [hrow']; exact hNONE.2.1
    have hwv : row2.timers.wake.val = min row2.timers.retransmit.val
        (min row2.timers.ack.val (min row2.timers.time_wait.val
          (min row2.timers.persist.val row2.timers.idle.val))) := by
      rw [hwk, hrow']
      simp only [conn.Conn.timers, hNONE.1, hNONE.2.1, hNONE.2.2.1, hNONE.2.2.2.1, hNONE.2.2.2.2, Nat.min_self]
    rw [htail hta htp hwv]
    exact hc
  · have hb4 : b4 = false := by
      cases h : b4
      · rfl
      · exact absurd (hbiff.1 h) hd
    have h2 := hkeep hb4
    subst h2
    obtain ⟨saved, savedRead⟩ := Option.isSome_iff_exists.mp hdue.2.2
    have present : rowR1.reopen.saved = some saved := by
      rw [marked_restore_saved hk hmark]
      exact savedRead
    obtain ⟨mask, actual, _⟩ :=
      TcpLayerTopTimersTickRto.restore_time_wait_spec bR bM eR eM rowR1 saved present
    have restored := ok_inj (hres.symm.trans actual)
    have hta : row2.timers.ack = seq.FAR := by rw [restored]; exact hNONE.1
    have htp : row2.timers.persist = seq.FAR := by rw [restored]; exact hNONE.2.1
    have hwv : row2.timers.wake.val = min row2.timers.retransmit.val
        (min row2.timers.ack.val (min row2.timers.time_wait.val
          (min row2.timers.persist.val row2.timers.idle.val))) := by
      rw [restored]
      change saved.timers.time_wait.val = min conn.Timers.NONE.retransmit.val
        (min conn.Timers.NONE.ack.val (min saved.timers.time_wait.val
          (min conn.Timers.NONE.persist.val conn.Timers.NONE.idle.val)))
      simp only [hNONE.1, hNONE.2.1, hNONE.2.2.1, hNONE.2.2.2.2]
      have bound := TcpLayerTopTimersTickRow.u64_val_le_far saved.timers.time_wait
      omega
    exact htail hta htp hwv

end TcpLayerTopTimersTickReturnRun
