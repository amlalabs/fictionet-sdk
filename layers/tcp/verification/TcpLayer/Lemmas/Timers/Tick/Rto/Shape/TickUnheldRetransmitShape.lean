import TcpLayer.Lemmas.Timers.Waits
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
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitRtoWaiting
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitTimeoutBackoffEstimate
import TcpLayer.Lemmas.Timers.Tick.Calm.Idle
import TcpLayer.Lemmas.Timers.Tick.Return.Rows
import TcpLayer.Lemmas.Timers.Tick.Return.Run
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Rto
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickSlot
open TcpLayerTopTimersTickNow
open TcpLayerTopTimersTickCalmIdle
open TcpLayerTopFrame
open TcpLayerTopTimersTickRto (rtoExpiryCount)
open TcpLayerTopTimersTickRow (idleUtAtFar)
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopTimersTickRtoShape

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

private local instance : DecidableEq conn.State := fun a b => by
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (fun h => by cases h)

/-! # Phase 4 (`TcpLayerTopTimersTickRtoShape`): the run of an RTO backoff

`TickRtoBackoff row now` is the branch of `Conn::tick` (`layers/tcp/src/output.rs`
`pub fn tick`) at `now` that backs the retransmission timer off: TIME-WAIT is not due,
the wake is reached, `idle_due` does not close the row (`IdleNoClose`), the
retransmission timer is reached with something outstanding (`send.una < send.max`), and
`retransmit_timeout` neither closes the row nor returns it to LISTEN or TIME-WAIT: R2 is
not reached, or the zero-window probe was answered (`¬ RtoR2Hit`).

* `tick_rto_shape_with_estimate`: retains the estimator through the actual backoff
  and its tail. `tick_rto_shape` projects the original result.
* `tick_rto_shape`: on such a row the tick is `idle_due` keeping the row,
  `retransmit_timeout` on it, and the tail (delayed ACK, persist, wake settle), as
  `output_tick_spec` states them.
-/

/-- R2 reached in `retransmit_timeout` (`output.rs`): the stall of the oldest
outstanding octet (or of the zero-window probe) is at least R2 old, and the probe was
not answered. The `r2Hit` of `retransmit_timeout_spec`. -/
def RtoR2Hit {B E : Type} (row : conn.Conn B E) (now : U64) : Prop :=
  let syn : Bool := decide (row.send.una = row.send.iss)
  let zwp : Bool := !syn && (row.send.window == 0#u64)
  let since : U64 := if zwp then row.retrans.probe_since else row.retrans.retry_since
  let r2 : U64 := if syn then row.retrans.r2_syn_ms else row.settings.r2_ms
  since.val < seq.FAR.val ∧ conn.R1_RETRANSMISSIONS.val < (rtoExpiryCount row).val ∧
    r2.val < seq.FAR.val ∧ r2.val ≤ now.val - since.val ∧
    ¬ (row.send.una ≠ row.send.iss ∧ row.send.window = 0#u64 ∧
      row.probe_answered = conn.Answered.Yes)

/-- The delivery advice threshold for the actual retransmit timeout. -/
def RtoR1Due {B E : Type} (row : conn.Conn B E) (_now : U64) : Prop :=
  let syn : Bool := decide (row.send.una = row.send.iss)
  let zwp : Bool := !syn && (row.send.window == 0#u64)
  let since : U64 := if zwp then row.retrans.probe_since else row.retrans.retry_since
  since.val < seq.FAR.val ∧ conn.R1_RETRANSMISSIONS.val ≤ (rtoExpiryCount row).val ∧
    ¬ (row.send.una ≠ row.send.iss ∧ row.send.window = 0#u64 ∧
      row.probe_answered = conn.Answered.Yes)

/-- `retransmit_timeout`'s persist-probe case: the window is zero and nothing
is in flight beyond the octet at SND.UNA first sent as a probe. -/
def rtoProbe {B E : Type} (row : conn.Conn B E) : Bool :=
  (!(decide (row.send.una = row.send.iss)) && (row.send.window == 0#u64)) &&
    !TcpLayerTier1.flightBeyondProbe row.incarnation

/-- A timeout saves the previous recovery window if it terminates fast recovery.
The frontier of already emitted timer retransmissions stays where it was. -/
def LossWindowBackoff {B E : Type} (row after : conn.Conn B E) : Prop :=
  after.send_cold.timer_resent = row.send_cold.timer_resent ∧
    (row.congestion.recovery = .Fast →
      after.send_cold.prev_loss_start.val = min (row.congestion.recover.val + 1) seq.FAR.val ∧
      after.send_cold.prev_loss_end.val =
        min (row.send.max.val + max row.send_cold.loss_flight.val 1) seq.FAR.val) ∧
    (row.congestion.recovery ≠ .Fast →
      after.send_cold.prev_loss_start = row.send_cold.prev_loss_start ∧
      after.send_cold.prev_loss_end = row.send_cold.prev_loss_end)

/-- The facts about the installed live row needed by the slot invariant. -/
structure BackoffHostFields {B E : Type} (row after : conn.Conn B E) (now : U64) : Prop where
  clock_eq : after.now = now
  generation_eq : after.generation = row.generation
  reset_eq : after.reset = row.reset
  /-- The mark is kept, or taken off. -/
  deferred_of : (after.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 →
    (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0
  cold_sound : ColdMaskSound after
  advice : RtoR1Due row now →
    after.reports = TcpLayerTopTimersTickReturnRows.r1Reports row ∧
    after.retrans.negative_advice_owed = true
  no_advice : ¬ RtoR1Due row now →
    after.reports = row.reports ∧ after.retrans.negative_advice_owed = row.retrans.negative_advice_owed
  rtt_bounded : (RttProofs.tcp after.rtt).Bounded
  rto_lower : 1000 ≤ after.rtt.rto.val
  rto_upper : after.rtt.rto.val ≤ 60000
  congestion_wf : CongestionWf after.congestion after.cc.cubic
  sacked_eq : after.sacked = { row.sacked with len := 0#usize, dropped := 0#u64 }
  persist_eq : after.timers.persist = seq.FAR ∨
    (after.timers.persist = now ∧ row.send.una ≠ row.send.iss) ∨
    after.timers.persist = row.timers.persist
  wake_eq : after.timers.wake.val = min after.timers.retransmit.val
    (min after.timers.ack.val (min after.timers.time_wait.val
      (min after.timers.persist.val after.timers.idle.val)))
  time_wait_eq : after.timers.time_wait = row.timers.time_wait
  rtt_config_eq : after.rtt_config = row.rtt_config
  close_report_eq : after.reports.close = row.reports.close
  syn_limit_eq : after.retrans.r2_syn_ms = row.retrans.r2_syn_ms
  handoff_eq : after.retrans.first_handoff = row.retrans.first_handoff
  next_rtt_eq : after.next_rtt_config = row.next_rtt_config
  ack_delay_eq : after.ack_delay_ms = row.ack_delay_ms
  challenge_eq : after.challenge = row.challenge
  tx_base_sum_eq : after.tx_base_sum = row.tx_base_sum
  tx_max_len_eq : after.tx_max_len = row.tx_max_len
  reopen_eq : after.reopen = row.reopen
  keep_alive_from_le : after.keep_alive_from.val ≤ now.val
  ts_offset_eq : after.send_cold.ts_offset = row.send_cold.ts_offset
  resend_none : after.resend = .No ∨ (after.resend = .First ∧ after.congestion.recovery = .None)
  /-- A closed window takes one octet of the text that waits. -/
  probe_first : row.send.una ≠ row.send.iss → row.send.window = 0#u64 →
    after.resend = .First ∨ row.send_buffer.len = 0#usize
  rxt_una : after.send_cold.rxt = row.send.una
  counted_expiry : after.retrans.retransmissions = rtoExpiryCount row
  handoff_eq : after.retrans.first_handoff = row.retrans.first_handoff
  isn_eq : after.isn = row.isn
  isn_chosen_at_eq : after.incarnation.isn_chosen_at = row.incarnation.isn_chosen_at
  cubic_probe : after.cc.cubic.epoch_active = true →
    (row.cc.cubic.epoch_active = true → row.settings.algorithm = .Cubic) →
    after.cc.cubic = row.cc.cubic ∧ rtoProbe row = true
  last_keep_alive_eq : after.last_keep_alive = row.last_keep_alive
  /-- `retransmit_timeout` starts with `clear_limited_transmit`, and nothing after it writes
  the credit: a credit owed only with `COLD_LIMITED` set is gone. -/
  limited_zero : (row.send_cold.limited_credit ≠ 0#u8 →
      (row.cold_mask.val &&& conn.COLD_LIMITED.val) ≠ 0) →
    after.send_cold.limited_credit = 0#u8
  /-- The mask refresh keeps the `COLD_IW` bit. -/
  iw_eq : (after.cold_mask.val &&& conn.COLD_IW.val) = (row.cold_mask.val &&& conn.COLD_IW.val)
  /-- Only Limited Transmit's fields of `send_cold` are cleared: the initial window's count stays. -/
  iw_sent_eq : after.send_cold.iw_sent = row.send_cold.iw_sent
  /-- Retransmission timeout clears the SACK duplicate-ACK counter. -/
  sack_dups_zero : after.send_cold.sack_dups = 0#u8

/-- The branch of `output.Conn.tick` at `now` that backs off the retransmission timer,
as conditions on the row before the tick. -/
structure TickRtoBackoff {B E : Type} (row : conn.Conn B E) (now : U64) : Prop where
  time_wait_not_due : ¬ (row.state = conn.State.TimeWait ∧
    ((row.timers.time_wait.val ≤ now.val ∧ row.timers.time_wait.val < seq.FAR.val) ∨
      (now = seq.FAR ∧ row.incarnation.tw_at_far = true)))
  wake_due : row.timers.wake.val ≤ now.val ∧ row.timers.wake.val < seq.FAR.val
  idle_kept : IdleNoClose row now
  retransmit_due : row.timers.retransmit.val ≤ now.val ∧ row.timers.retransmit.val < seq.FAR.val
  outstanding : row.send.una.val < row.send.max.val
  r2_not_hit : ¬ RtoR2Hit row now
  orphan_not_due : TcpEffect.isFinWait2Due row now ≠ true

/-- The parts a retransmission backoff can change, including its idle and
delayed ACK work. The row clock can advance under `Part.Same`. -/
def backoffChangedParts : List Part :=
  [.keepAliveFrom, .ecnState, .retransState, .congestion, .cubic, .sendColdLoss,
    .sendNext, .timersRetransmit, .rtt, .karn, .ackOwed, .timersAck, .resend]

/-- `idle_due` keeps the ISN state. -/
theorem idleKept_isn {B E : Type} {row row' : conn.Conn B E} {now : U64}
    (h : IdleKept row row' now) : row'.isn = row.isn := by
  rcases h with rfl | ⟨_, _, rfl, rearmed⟩
  · rfl
  · rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> rfl

theorem idleKept_isn_chosen_at {B E : Type} {row row' : conn.Conn B E} {now : U64}
    (h : IdleKept row row' now) :
    row'.incarnation.isn_chosen_at = row.incarnation.isn_chosen_at := by
  rcases h with rfl | ⟨_, _, rfl, rearmed⟩
  · rfl
  · rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> rfl

/-- `RtoR2Hit` reads only fields `idle_due` keeps. -/
theorem rtoR2Hit_idleKept {B E : Type} {row row' : conn.Conn B E} {now : U64}
    (h : IdleKept row row' now) : RtoR2Hit row' now ↔ RtoR2Hit row now := by
  rcases h with rfl | ⟨_, _, rfl, rearmed⟩
  · rfl
  rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> rfl

theorem idle_preserves_backoff_parts {B E : Type} {row after : conn.Conn B E} {now : U64}
    (step : IdleKept ({ ({ row with now := now } : conn.Conn B E) with owes := true } :
      conn.Conn B E) after now) (forward : row.now.val ≤ now.val)
    (outstanding : row.send.una.val < row.send.max.val) :
    ∀ part, part ∉ backoffChangedParts → part.Same row after := by
  intro part outside
  rcases step with rfl | ⟨prior, _, rfl, rearmed⟩
  · cases part <;> simp [Part.Same, TcpLayerUser.connSynTimestampOffer, forward]
  rcases rearmed.row_change with rfl | ⟨_, _, run⟩
  · cases part <;> simp [Part.Same, TcpLayerUser.connSynTimestampOffer, forward]
  · match run with
    | .owed (flight_empty := empty) .. | .owedAck (flight_empty := empty) .. =>
      have emptyFlight : row.send.max = row.send.una := empty
      exact ((Nat.ne_of_lt outstanding) (congrArg UScalar.val emptyFlight.symm)).elim
    | .restart .. =>
      cases part <;> simp [Part.Same, TcpLayerUser.connSynTimestampOffer, forward]
      exact False.elim (outside (by decide))

theorem idle_preserves_slot_constants {B E : Type} {row after : conn.Conn B E} {now : U64}
    (step : IdleKept ({ ({ row with now := now } : conn.Conn B E) with owes := true } :
      conn.Conn B E) after now) :
    after.ack_delay_ms = row.ack_delay_ms ∧ after.challenge = row.challenge ∧
      after.tx_base_sum = row.tx_base_sum ∧ after.tx_max_len = row.tx_max_len := by
  rcases step with rfl | ⟨prior, _, rfl, rearmed⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩
  rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> exact ⟨rfl, rfl, rfl, rfl⟩

section

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- A due timer without ECN hold executes the ordinary retransmission
handler after the nonclosing idle turn, even with no bytes in flight. -/
theorem tick_unheld_retransmit_shape
    (bR : core.convert.AsRef Bf (Slice U8)) (bM : core.convert.AsMut Bf (Slice U8))
    (eR : core.convert.AsRef Rn (Slice assemble.Run)) (eM : core.convert.AsMut Rn (Slice assemble.Run))
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {now : U64} {ro ao : Bool} {i : Usize} {row after : conn.Conn Bf Rn}
    (inv : SlotInv laws config key cookieKey deviceMtu cs l now ro ao i row)
    (noTw : ¬ TcpLayerTopTimersTickReturnRun.TwDue row now)
    (noOrphan : TcpEffect.isFinWait2Due row now ≠ true)
    (wake : row.timers.wake.val ≤ now.val ∧ row.timers.wake.val < seq.FAR.val)
    (idle : IdleNoClose row now)
    (retransmit : row.timers.retransmit.val ≤ now.val ∧ row.timers.retransmit.val < seq.FAR.val)
    (unheld : row.ecn.timer_hold = false)
    (run : output.Conn.tick bR bM eR eM row now = ok after) :
    HasFourTuple row.state ∧
    ∃ (idleRow rtoRow : conn.Conn Bf Rn) (ack : Bool) (ackAt persistAt wakeAt : U64),
      IdleKept ({ row with now := now, owes := true } : conn.Conn Bf Rn) idleRow now ∧
      output.Conn.retransmit_timeout bR bM eR eM idleRow now = ok rtoRow ∧
      (if rtoRow.timers.ack.val ≤ now.val ∧ rtoRow.timers.ack.val < seq.FAR.val
       then ack = true ∧ ackAt = seq.FAR
       else ack = rtoRow.ack_owed ∧ ackAt = rtoRow.timers.ack) ∧
      (if (rtoRow.timers.persist.val ≤ now.val ∧ rtoRow.timers.persist.val < seq.FAR.val) ∧
          (¬ TcpLayerTopTimersWaits.Waits rtoRow ∨
           rtoRow.send.max ≠ rtoRow.send.una ∨
           rtoRow.state = .SynSent ∨ rtoRow.state = .SynReceived)
       then persistAt = seq.FAR
       else persistAt = rtoRow.timers.persist) ∧
      wakeAt.val = min rtoRow.timers.retransmit.val
        (min ackAt.val (min rtoRow.timers.time_wait.val (min persistAt.val rtoRow.timers.idle.val))) ∧
      after = { rtoRow with
        incarnation.ack_owed := ack,
        incarnation.timers := { rtoRow.timers with ack := ackAt, persist := persistAt, wake := wakeAt } } := by
  have closed := inv.slot_wf.closed
  have listening := inv.slot_wf.listener
  have connected := inv.slot_wf.connected
  have four : HasFourTuple row.state := by
    have armed : row.timers.wake ≠ seq.FAR := fun far => by
      rw [far] at wake
      exact (Nat.lt_irrefl _) wake.2
    cases state : row.state with
    | Closed => exact (armed (closed state).2.1).elim
    | Listen => exact (armed (listening state).1).elim
    | _ => trivial
  obtain ⟨cycle, iss, _, _, _, flight, _, _, _, _, _, _, _, _, _, _, cfg,
    bounded, floor, cap, _, _, _, _, _, cwnd, _⟩ := connected four
  have rowClock : (if row.now.val < now.val then now else row.now) = now := by
    have order := inv.row_now_le
    split
    · rfl
    · exact UScalar.eq_of_val_eq (by omega)
  have idleWf : row.timers.idle.val = min row.keep_alive_at.val row.user_timeout_at.val ∧
      (row.idle = conn.Idle.Off → row.keep_alive_at = seq.FAR ∧ row.user_timeout_at = seq.FAR) ∧
      (row.idle = conn.Idle.On →
        row.keep_alive_at.val = keepAliveDeadline row ∧ row.user_timeout_at.val = userTimeoutDeadline row) := by
    obtain ⟨exactAt, _, off, on, -⟩ := inv.idle_deadlines_exact
    exact ⟨exactAt, fun w => ⟨(off w).1, (off w).2.1⟩, on⟩
  have spec := TcpLayerTopTimersTickRto.output_tick_spec bR bM eR eM row now (fun _ => iss)
    (by omega) (span_of_room flight) cwnd.1 inv.rtt_min_floor.2 cfg bounded floor cap idleWf
  dsimp only at spec
  rw [rowClock] at spec
  obtain ⟨out, observed, _, _, _, wakeRun⟩ := spec
  rw [run] at observed
  obtain rfl := ok_inj observed
  obtain ⟨didClose, idleRow, idleRun, _, finish⟩ := wakeRun
    ⟨TcpEffect.tickWakeDue_iff.mpr (Or.inl wake), noTw, noOrphan⟩
  obtain ⟨keptRow, keptRun⟩ := idle_due_kept_of bR bM eR eM
    ({ row with now := now, owes := true } : conn.Conn Bf Rn) now
    (fun _ => iss) idleWf ⟨idle.1, fun far => idle.2.1 far, idle.2.2⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj (idleRun.symm.trans keptRun))
  obtain ⟨kept, _⟩ := idle_due_kept bR bM eR eM
    ({ row with now := now, owes := true } : conn.Conn Bf Rn) idleRow now
    (fun _ => iss) idleWf keptRun
  have idleFields := idleKept_fields kept
  have ecn := idleFields.ecn
  have timer := idleFields.timers_retransmit
  obtain ⟨rtoRow, selected, ack, ackAt, persistAt, wakeAt, tail⟩ := finish rfl
  have ready : idleRow.timers.retransmit.val ≤ now.val ∧ idleRow.timers.retransmit.val < seq.FAR.val := by
    rw [timer]; exact retransmit
  have noHold : idleRow.ecn.timer_hold = false := by rw [ecn]; exact unheld
  have ordinary : output.Conn.retransmit_timeout bR bM eR eM idleRow now = ok rtoRow := by
    simpa only [ready, noHold, Bool.and_false, Bool.false_eq_true, and_self, ↓reduceIte] using selected
  exact ⟨four, idleRow, rtoRow, ack, ackAt, persistAt, wakeAt, kept, ordinary, tail⟩

open scoped Classical in
/-- On the waiting path below R2, the actual retransmission handler keeps
the send state and handoff clock. It writes the counted expiry and backs off
the retransmission deadline without changing congestion or Karn state. -/
theorem retransmit_waiting_fields
    (bR : core.convert.AsRef Bf (Slice U8)) (bM : core.convert.AsMut Bf (Slice U8))
    (eR : core.convert.AsRef Rn (Slice assemble.Run)) (eM : core.convert.AsMut Rn (Slice assemble.Run))
    (row after : conn.Conn Bf Rn) (now : U64)
    (empty : row.send.max = row.send.una) (belowR2 : ¬ RtoR2Hit row now)
    (mss : row.congestion.mss.val ≤ 65535)
    (cfg : row.rtt_config =
      { granularity := 1#u64, initial_rto := 1000#u64, minimum := 1000#u64, maximum := some 60000#u64 })
    (valid : (RttProofs.config row.rtt_config).Valid) (bounded : (RttProofs.tcp row.rtt).Bounded)
    (floor : 1000 ≤ row.rtt.rto.val) (cap : row.rtt.rto.val ≤ 60000)
    (run : output.Conn.retransmit_timeout bR bM eR eM row now = ok after) :
    after.state = row.state ∧ after.send = row.send ∧
    after.congestion = { row.congestion with recover := row.send.una } ∧
    after.cc = row.cc ∧ after.karn = row.karn ∧ after.settings = row.settings ∧
    after.retrans.first_handoff = row.retrans.first_handoff ∧
    after.retrans.una_since = row.retrans.una_since ∧
    after.retrans.probe_since = row.retrans.probe_since ∧
    after.retrans.retransmissions = rtoExpiryCount row ∧
    (after.retrans.r1_advised = true ↔ row.retrans.r1_advised = true ∨ RtoR1Due row now) ∧
    after.reports = (if RtoR1Due row now then
      TcpLayerTopTimersTickReturnRows.r1Reports row else row.reports) ∧
    (RttProofs.tcp after.rtt).Bounded ∧
    after.rtt.rto.val = min 60000 (2 * row.rtt.rto.val) ∧
    after.rtt.short_syn_timeout = (row.rtt.short_syn_timeout || decide (row.send.una = row.send.iss)) ∧
    after.timers.retransmit.val = min (now.val + after.rtt.rto.val) seq.FAR.val := by
  obtain ⟨out, expected, _, branch⟩ := TcpLayerTopTimersTickRto.retransmit_timeout_spec
    bR bM eR eM row now (by rw [empty]) (by rw [empty, Nat.sub_self]; decide)
    mss cfg valid bounded floor cap
  obtain rfl := ok_inj (expected.symm.trans run)
  have wait := (branch belowR2).resolve_right (fun wire => wire.1 empty)
  dsimp only at wait
  by_cases due : RtoR1Due row now
  · have due' := due
    unfold RtoR1Due at due'
    dsimp only at due'
    rw [ite_eq_left due'] at wait
    obtain ⟨_, rtt, deadline, wf, doubled, _, _, short, rearm, shape⟩ := wait
    rcases shape with ⟨_, shape⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, shape⟩ <;>
      rw [shape] <;>
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        ⟨fun _ => Or.inr due, fun _ => rfl⟩, ?_, wf, doubled, short, rearm⟩ <;>
      rw [ite_eq_left due] <;>
      change (match row.retrans.r1_advised, row.settings.reports with
        | false, .On => { row.reports with r1 := true, pending := true }
        | _, _ => row.reports) = TcpLayerTopTimersTickReturnRows.r1Reports row <;>
      unfold TcpLayerTopTimersTickReturnRows.r1Reports <;>
      cases row.retrans.r1_advised <;> cases row.settings.reports <;> rfl
  · have due' := due
    unfold RtoR1Due at due'
    dsimp only at due'
    rw [ite_eq_right due'] at wait
    obtain ⟨_, rtt, deadline, wf, doubled, _, _, short, rearm, shape⟩ := wait
    rcases shape with ⟨_, shape⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, shape⟩ <;>
      rw [shape] <;>
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        ⟨Or.inl, fun advice => advice.elim id (fun impossible => (due impossible).elim)⟩,
        ?_, wf, doubled, short, rearm⟩ <;>
      rw [ite_eq_right due]

end

#print axioms rtoR2Hit_idleKept
#print axioms tick_unheld_retransmit_shape
#print axioms retransmit_waiting_fields

end TcpLayerTopTimersTickRtoShape
