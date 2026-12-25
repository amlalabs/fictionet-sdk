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
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitRtoWaiting
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitTimeoutBackoffEstimate
import TcpLayer.Lemmas.Timers.Rto.Specs
import TcpLayer.Lemmas.Timers.Tick.Calm.Idle
import TcpLayer.Lemmas.Timers.Tick.Return.Rows
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Rto
import TcpLayer.Lemmas.Timers.Tick.Rto.Shape.TickUnheldRetransmitShape
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Congestion.CubicTimeout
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

/-- An expiry clears ECN pacing and leaves the received ECE signal intact.
Outside a persist-probe expiry, an ECN connection owes CWR, and the reduction
window runs to SND.MAX (RFC 3168 section 6.1.2). A probe's expiry cuts nothing
and leaves `reduced_until` unchanged. -/
def EcnBackoff {B E : Type} (row row' : conn.Conn B E) : Prop :=
  row'.ecn.ece_owed = row.ecn.ece_owed ∧ row'.ecn.timer_hold = false ∧
    row'.ecn.cwr_owed =
      (if rtoProbe row then row.ecn.cwr_owed else
        match row.agreed.ecn with | .Off => row.ecn.cwr_owed | .On => true) ∧
    row'.ecn.reduced_until =
      (if rtoProbe row then row.ecn.reduced_until else row.send.max)

/-- The congestion state after the timer expires. A zero-window probe
keeps the window sizes and an ordinary timeout applies the loss rule. -/
def CongestionBackoff {B E : Type} (row : conn.Conn B E) (after : congestion.Congestion) : Prop :=
  let zwp : Bool := !(decide (row.send.una = row.send.iss)) && (row.send.window == 0#u64)
  let cubic : Bool := match row.settings.algorithm with | .Cubic => true | .Reno => false
  after.mss = row.congestion.mss ∧ after.duplicate_acks = 0#u64 ∧
  after.recover.val = row.send.max.val - 1 ∧
  after.recovery = (if zwp then .None else .Timeout) ∧
  after.round_end = row.congestion.round_end ∧
  (rtoProbe row = true → after.cwnd = row.congestion.cwnd ∧ after.ssthresh = row.congestion.ssthresh) ∧
  (rtoProbe row = false → after.cwnd = row.congestion.mss ∧
    after.ssthresh.val = (if TcpLayerRetransmitTimeout.unaResent row then row.congestion.ssthresh.val
      else lossThresholdFor cubic (row.send.max.val - row.send.una.val) row.congestion.mss.val))

/-- A timeout leaves no fast recovery: the row is in timeout recovery, or none
when probing a zero window. -/
theorem CongestionBackoff.not_fast {B E : Type} {row : conn.Conn B E}
    {after : congestion.Congestion} (h : CongestionBackoff row after) :
    after.recovery ≠ .Fast := by
  intro e
  have hr := h.2.2.2.1
  rw [e] at hr
  split at hr
  · exact nomatch hr
  · exact nomatch hr

/-- A timeout keeps cwnd and ssthresh within the largest window, 65535 * 2^14
octets: cwnd becomes one SMSS (or stays when probing a zero window) and
ssthresh stays or becomes the loss threshold of a flight of at most
1073741826 octets (RFC 5681 section 3.1 equation (4), RFC 9438 section 4.6). -/
theorem CongestionBackoff.le_largest {B E : Type} {row : conn.Conn B E}
    {after : congestion.Congestion} (h : CongestionBackoff row after)
    (hcw : row.congestion.cwnd.val ≤ 1073725440) (hss : row.congestion.ssthresh.val ≤ 1073725440)
    (hmss : row.congestion.mss.val ≤ 65535)
    (hfl : row.send.max.val - row.send.una.val ≤ 1073741826) :
    after.cwnd.val ≤ 1073725440 ∧ after.ssthresh.val ≤ 1073725440 := by
  dsimp only [CongestionBackoff] at h
  obtain ⟨hm, -, -, -, -, hz, hnz⟩ := h
  cases hzwp : rtoProbe row
  · obtain ⟨hc, hs⟩ := hnz hzwp
    refine ⟨by rw [hc]; omega, ?_⟩
    rw [hs]
    split
    · exact hss
    · cases row.settings.algorithm <;>
        simp only [lossThresholdFor, lossThreshold, ↓reduceIte, Bool.false_eq_true] <;> omega
  · obtain ⟨hc, hs⟩ := hz hzwp
    rw [hc, hs]
    exact ⟨hcw, hss⟩

/-- A timeout with our SYN unacknowledged (SND.UNA = ISS, so no zero-window
probe) leaves a window of one SMSS (RFC 5681 section 3.1, RFC 6298 section
5.7). -/
theorem CongestionBackoff.cwnd_le_mss {B E : Type} {row : conn.Conn B E}
    {after : congestion.Congestion} (h : CongestionBackoff row after)
    (hui : row.send.una = row.send.iss) : after.cwnd.val ≤ after.mss.val := by
  obtain ⟨hmss, -, -, -, -, -, hopen⟩ := h
  have hz : rtoProbe row = false := by
    simp [rtoProbe, hui]
  rw [(hopen hz).1, hmss]

private theorem congestion_backoff_values {B E : Type} (row : conn.Conn B E)
    (after : congestion.Congestion) (cubicAfter : congestion.Cubic)
    (mss : row.congestion.mss.val ≤ 65535)
    (zero : rtoProbe row = true → after = { row.congestion with
        duplicate_acks := 0#u64
        recovery := .None
        recover := after.recover } ∧ after.recover.val = row.send.max.val - 1)
    (openWindow : let zwp : Bool :=
      !(decide (row.send.una = row.send.iss)) && (row.send.window == 0#u64)
      rtoProbe row = false →
      (row.settings.algorithm = .Reno →
        ∃ (flight : U64) (cut : congestion.Congestion),
          flight.val = row.send.max.val - row.send.una.val ∧
          congestion.timeout row.congestion flight row.send.max
            (TcpLayerRetransmitTimeout.unaResent row) = ok cut ∧
          after = (if zwp then { cut with recovery := .None } else cut)) ∧
      (row.settings.algorithm = .Cubic →
        ∃ (flight : U64) (cut : congestion.Congestion),
          flight.val = row.send.max.val - row.send.una.val ∧
          congestion.cubic_timeout row.congestion row.cc.cubic flight row.send.max
            (TcpLayerRetransmitTimeout.unaResent row) = ok (cut, cubicAfter) ∧
          after = (if zwp then { cut with recovery := .None } else cut))) :
    CongestionBackoff row after ∧ after.repair = row.congestion.repair := by
  unfold CongestionBackoff
  dsimp only at openWindow ⊢
  set zwp : Bool := !(decide (row.send.una = row.send.iss)) && (row.send.window == 0#u64) with hzwp
  cases probe : rtoProbe row with
  | true =>
    have window : zwp = true := by
      simp only [rtoProbe, Bool.and_eq_true] at probe
      rw [hzwp, Bool.and_eq_true]; exact probe.1
    obtain ⟨fields, recover⟩ := zero probe
    refine ⟨⟨?_, ?_, recover, ?_, ?_, fun _ => ?_, fun impossible => by cases impossible⟩, by rw [fields]⟩
    · rw [fields]
    · rw [fields]
    · rw [window, fields]; rfl
    · rw [fields]
    · rw [fields]
      exact ⟨rfl, rfl⟩
  | false =>
    obtain ⟨reno, cubic⟩ := openWindow probe
    have keep : ∀ cut : congestion.Congestion, cut.recovery = .Timeout →
        (if zwp then { cut with recovery := .None } else cut).recovery =
          (if zwp then .None else .Timeout) := by
      intro cut h; cases zwp <;> simp [h]
    cases algorithm : row.settings.algorithm with
    | Reno =>
      obtain ⟨flight, cut, size, run, hafter⟩ := reno algorithm
      obtain ⟨next, actual, cwnd, smss, dup, state, recover, threshold, ⟨round, repair⟩⟩ :=
        TcpLayerTopTimersTickRto.congestion_timeout_spec row.congestion flight row.send.max
          (TcpLayerRetransmitTimeout.unaResent row) mss
      have eq : cut = next := ok_inj (run.symm.trans actual)
      subst cut
      subst hafter
      have proj : ∀ {α : Type} (f : congestion.Congestion → α),
          (∀ c : congestion.Congestion, f { c with recovery := .None } = f c) →
          f (if zwp then { next with recovery := .None } else next) = f next := by
        intro α f hf; cases zwp <;> simp [hf]
      refine ⟨⟨(proj (·.mss) (fun _ => rfl)).trans smss,
        (proj (·.duplicate_acks) (fun _ => rfl)).trans dup,
        (proj (·.recover.val) (fun _ => rfl)).trans recover, keep next state,
        (proj (·.round_end) (fun _ => rfl)).trans round, ?_, ?_⟩,
        (proj (·.repair) (fun _ => rfl)).trans repair⟩
      · intro impossible; exact absurd impossible (by decide)
      intro _
      refine ⟨(proj (·.cwnd) (fun _ => rfl)).trans cwnd, ?_⟩
      refine (proj (·.ssthresh.val) (fun _ => rfl)).trans ?_
      simpa [size, lossThresholdFor, lossThreshold] using threshold
    | Cubic =>
      obtain ⟨flight, cut, size, run, hafter⟩ := cubic algorithm
      obtain ⟨next, nextCubic, actual, cwnd, smss, dup, state, recover, threshold, ⟨round, repair⟩⟩ :=
        TcpLayerTopTimersTickRto.congestion_cubic_timeout_spec row.congestion row.cc.cubic flight
          row.send.max (TcpLayerRetransmitTimeout.unaResent row) mss
      have eq : cut = next := (Prod.mk.inj (ok_inj (run.symm.trans actual))).1
      subst cut
      subst hafter
      have proj : ∀ {α : Type} (f : congestion.Congestion → α),
          (∀ c : congestion.Congestion, f { c with recovery := .None } = f c) →
          f (if zwp then { next with recovery := .None } else next) = f next := by
        intro α f hf; cases zwp <;> simp [hf]
      refine ⟨⟨(proj (·.mss) (fun _ => rfl)).trans smss,
        (proj (·.duplicate_acks) (fun _ => rfl)).trans dup,
        (proj (·.recover.val) (fun _ => rfl)).trans recover, keep next state,
        (proj (·.round_end) (fun _ => rfl)).trans round, ?_, ?_⟩,
        (proj (·.repair) (fun _ => rfl)).trans repair⟩
      · intro impossible; exact absurd impossible (by decide)
      intro _
      refine ⟨(proj (·.cwnd) (fun _ => rfl)).trans cwnd, ?_⟩
      refine (proj (·.ssthresh.val) (fun _ => rfl)).trans ?_
      simpa [size, lossThresholdFor, Nat.mul_comm 7] using threshold

section

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Idle evidence and the timer values left for the retransmission and tail. -/
structure BackoffIdleFacts (row idleRow after : conn.Conn Bf Rn) (now : U64) : Prop where
  kept : IdleKept ({ ({ row with now := now } : conn.Conn Bf Rn) with owes := true } : conn.Conn Bf Rn)
    idleRow now
  keep_alive_from : after.keep_alive_from = idleRow.keep_alive_from
  keep_alive_owed : after.keep_alive_owed = idleRow.keep_alive_owed
  halfOpen_same : TcpEffect.halfOpenPassive after = TcpEffect.halfOpenPassive idleRow
  rearmed : TcpEffect.halfOpenPassive idleRow = true ∧ idleRow.idle = .On →
    after.keep_alive_at = seq.FAR ∧
    after.user_timeout_at = TcpEffect.userTimeoutAt after ∧
    after.timers.idle = after.user_timeout_at
  /-- What was put off before the expiry is not its resend. -/
  unmarked : TcpEffect.halfOpenPassive idleRow = true ∧ idleRow.idle = .On →
    (after.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0
  unchanged : ¬ (TcpEffect.halfOpenPassive idleRow = true ∧ idleRow.idle = .On) →
    after.keep_alive_at = idleRow.keep_alive_at ∧
    after.user_timeout_at = idleRow.user_timeout_at ∧
    after.timers.idle = idleRow.timers.idle

/-- The properties established by the retransmission and timer tail. -/
structure RtoBackoffEffects (row before after : conn.Conn Bf Rn) (now : U64) : Prop where
  karn_off : after.karn.active = false
  retry_deadline : after.timers.retransmit.val = min (now.val + after.rtt.rto.val) seq.FAR.val
  rto_doubled : after.rtt.rto.val = min 60000 (2 * row.rtt.rto.val)
  short_syn_timeout : after.rtt.short_syn_timeout =
    (row.rtt.short_syn_timeout || decide (row.send.una = row.send.iss))
  stall_origins : after.retrans.una_since = row.retrans.una_since ∧
    after.retrans.retry_since = row.retrans.retry_since
  probe_since : after.retrans.probe_since = row.retrans.probe_since
  r1_advised : after.retrans.r1_advised = true ↔ row.retrans.r1_advised = true ∨ RtoR1Due row now
  ack_deadline : after.timers.ack = seq.FAR ∨ after.timers.ack = row.timers.ack
  ack_owed_preserved : row.ack_owed = true → after.ack_owed = true
  ack_owed_origin : after.ack_owed = true → row.ack_owed = true ∨ row.timers.ack ≠ seq.FAR
  next_send : after.send.next = (if row.send.una = row.send.iss then row.send.iss else row.send.una)
  keep_alive_advanced : before.keep_alive_from.val ≤ after.keep_alive_from.val
  ecn : EcnBackoff row after
  congestion : CongestionBackoff row after.congestion
  loss_window : LossWindowBackoff row after
  host : BackoffHostFields row after now
  owes : after.owes = true
  ack_handled : after.timers.ack = row.timers.ack ∨ after.ack_owed = true
  preserved : ∀ p, p ∉ backoffChangedParts → p.Same before after
  /-- `retransmit_timeout` cancels the path retry (`Flight::cancel_retry`). -/
  flight : after.flight = TcpEffect.flightCancelled row.flight

/-- The timer that a backoff starts again runs out later. -/
theorem RtoBackoffEffects.later {row before after : conn.Conn Bf Rn} {now : U64}
    (effects : RtoBackoffEffects row before after now) (time : now.val < seq.FAR.val) :
    now.val < after.timers.retransmit.val := by
  have := effects.host.rto_lower
  rw [effects.retry_deadline]
  omega

/-- The intermediate rows and timer values of a retransmission backoff tick. -/
structure TickRtoBackoffValues (B E : Type) where
  idle_row : conn.Conn B E
  retransmit_row : conn.Conn B E
  ack_owed : Bool
  ack_at : U64
  persist_at : U64
  wake_at : U64

/-- The result of each stage of a retransmission backoff tick. -/
structure TickRtoBackoffRun
    (bR : core.convert.AsRef Bf (Slice U8)) (bM : core.convert.AsMut Bf (Slice U8))
    (eR : core.convert.AsRef Rn (Slice assemble.Run)) (eM : core.convert.AsMut Rn (Slice assemble.Run))
    (row row1 : conn.Conn Bf Rn) (now : U64) (values : TickRtoBackoffValues Bf Rn) : Prop where
  four_tuple : HasFourTuple row.state
  idle : BackoffIdleFacts row values.idle_row row1 now
  retransmit_run : output.Conn.retransmit_timeout bR bM eR eM values.idle_row now = ok values.retransmit_row
  ack_settled : if values.retransmit_row.timers.ack.val ≤ now.val ∧ values.retransmit_row.timers.ack.val < seq.FAR.val
    then values.ack_owed = true ∧ values.ack_at = seq.FAR
    else values.ack_owed = values.retransmit_row.ack_owed ∧ values.ack_at = values.retransmit_row.timers.ack
  persist_settled :
    if (values.retransmit_row.timers.persist.val ≤ now.val ∧ values.retransmit_row.timers.persist.val < seq.FAR.val) ∧
        (¬ TcpLayerTopTimersWaits.Waits values.retransmit_row ∨
         values.retransmit_row.send.max ≠ values.retransmit_row.send.una ∨ values.retransmit_row.state = .SynSent ∨ values.retransmit_row.state = .SynReceived)
    then values.persist_at = seq.FAR
    else values.persist_at = values.retransmit_row.timers.persist
  wake_settled : values.wake_at.val = min values.retransmit_row.timers.retransmit.val
    (min values.ack_at.val (min values.retransmit_row.timers.time_wait.val
      (min values.persist_at.val values.retransmit_row.timers.idle.val)))
  result_row : row1 = { values.retransmit_row with
    incarnation.ack_owed := values.ack_owed,
    incarnation.timers := { values.retransmit_row.timers with
      ack := values.ack_at, persist := values.persist_at, wake := values.wake_at } }
  effects : RtoBackoffEffects row row row1 now

/-- **The run of an RTO backoff.** On a row of slot `i` at the host clock,
`Conn::tick` in the branch `TickRtoBackoff` is: `idle_due` keeping the row (`IdleKept`),
`retransmit_timeout` on that row (giving `r2`), and the tail on `r2`
(`output_tick_spec`). The row has a four-tuple: a CLOSED or LISTEN row has no wake. -/
theorem tick_rto_shape_with_estimate
    (bR : core.convert.AsRef Bf (Slice U8)) (bM : core.convert.AsMut Bf (Slice U8))
    (eR : core.convert.AsRef Rn (Slice assemble.Run)) (eM : core.convert.AsMut Rn (Slice assemble.Run))
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {row row1 : conn.Conn Bf Rn} {now : U64}
    (h : SlotInv laws config key cookieKey deviceMtu cs l clk ro ao i row)
    (hnow : now = clk)
    (hbr : TickRtoBackoff row now)
    (hrun : output.Conn.tick bR bM eR eM row now = ok row1) :
    (RttProofs.tcp row1.rtt).estimate = (RttProofs.tcp row.rtt).estimate ∧
    ∃ values, TickRtoBackoffRun bR bM eR eM row row1 now values := by
  subst hnow
  have htw := hbr.time_wait_not_due
  have hw := hbr.wake_due
  have hno := hbr.idle_kept
  have hrt := hbr.retransmit_due
  have hlt := hbr.outstanding
  have noR2 := hbr.r2_not_hit
  have hcl := h.slot_wf.closed
  have hli := h.slot_wf.listener
  have hfr := h.slot_wf.connected
  have hft : HasFourTuple row.state := by
    have hwf : row.timers.wake ≠ seq.FAR := fun he => by
      rw [he] at hw; exact Nat.lt_irrefl _ hw.2
    cases hs : row.state with
    | Closed => exact absurd (hcl hs).2.1 hwf
    | Listen => exact absurd (hli hs).1 hwf
    | _ => trivial
  obtain ⟨cycle, a2, a3, a4, maxBound, a6, _, _, _, _, _, _, _, _, _, _, a17, a18, a19, a20, a21, _, _, _,
    _, a26, _⟩ := hfr hft
  have hle : row.now.val ≤ now.val := h.row_now_le
  have hnow' : (if row.now.val < now.val then now else row.now) = now := by
    split
    · rfl
    · rename_i hn
      exact UScalar.eq_of_val_eq (by omega)
  have hidle : row.timers.idle.val = min row.keep_alive_at.val row.user_timeout_at.val ∧
      (row.idle = conn.Idle.Off →
        row.keep_alive_at = seq.FAR ∧ row.user_timeout_at = seq.FAR) ∧
      (row.idle = conn.Idle.On →
        row.keep_alive_at.val = keepAliveDeadline row ∧
        row.user_timeout_at.val = userTimeoutDeadline row) := by
    obtain ⟨e1, _, e3, e4, -⟩ := h.idle_deadlines_exact
    exact ⟨e1, fun hoff => ⟨(e3 hoff).1, (e3 hoff).2.1⟩, e4⟩
  have hspec := TcpLayerTopTimersTickRto.output_tick_spec bR bM eR eM row now (fun _ => a2)
    (by omega) (span_of_room a6) a26.1 h.rtt_min_floor.2 a17 a18 a19 a20 hidle
  dsimp only at hspec
  rw [hnow'] at hspec
  obtain ⟨row', htick, _, _, _, hwake⟩ := hspec
  rw [hrun] at htick
  have hr1 : row1 = row' := ok_inj htick
  subst hr1
  obtain ⟨closed, rowI, hidl, _, hcf⟩ := hwake
    ⟨TcpEffect.tickWakeDue_iff.mpr (Or.inl hw), htw, hbr.orphan_not_due⟩
  obtain ⟨rI', hI'⟩ := idle_due_kept_of bR bM eR eM
    ({ ({ row with now := now } : conn.Conn Bf Rn) with owes := true } : conn.Conn Bf Rn) now
    (fun _ => a2) hidle ⟨hno.1, fun hf => hno.2.1 hf, hno.2.2⟩
  have hpair : (closed, rowI) = (false, rI') := ok_inj (hidl.symm.trans hI')
  have hcl0 : closed = false := (Prod.mk.inj hpair).1
  have hrI : rowI = rI' := (Prod.mk.inj hpair).2
  subst hcl0
  subst hrI
  obtain ⟨hk, _⟩ := idle_due_kept bR bM eR eM
    ({ ({ row with now := now } : conn.Conn Bf Rn) with owes := true } : conn.Conn Bf Rn) rowI now
    (fun _ => a2) hidle hI'
  have lkaI := TcpLayerTopTimersTickCalmIdle.idleKept_last_keep_alive hk
  have keptIdleFields := idleKept_fields hk
  have timeWait := keptIdleFields.timers_time_wait
  have ⟨sameAdvice, expiryCount, settings⟩ :
      (RtoR1Due rowI now ↔ RtoR1Due row now) ∧
      rtoExpiryCount rowI = rtoExpiryCount row ∧ rowI.settings = row.settings := by
    rcases hk with rfl | ⟨_, _, rfl, rearmed⟩
    · exact ⟨Iff.rfl, rfl, rfl⟩
    rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> exact ⟨Iff.rfl, rfl, rfl⟩
  have hrtI : rowI.timers.retransmit.val ≤ now.val ∧ rowI.timers.retransmit.val < seq.FAR.val := by
    rw [keptIdleFields.timers_retransmit]; exact hrt
  have hltI : rowI.send.una.val < rowI.send.max.val := by rw [keptIdleFields.send]; exact hlt
  obtain ⟨row2, hstep, a', at', pt', wt', hack_s, hpers_s, hwt, hrow1⟩ := hcf rfl
  have flight : rowI.send.max ≠ rowI.send.una := by
    intro same
    rw [same] at hltI
    exact Nat.lt_irrefl _ hltI
  have takeRto : ¬ ((decide (rowI.send.max = rowI.send.una) && rowI.ecn.timer_hold) = true) := by
    simp [flight]
  have hstep' : output.Conn.retransmit_timeout bR bM eR eM rowI now = ok row2 := by
    simpa only [hrtI, takeRto, and_self, Bool.false_eq_true, ↓reduceIte] using hstep
  have noR2AfterIdle : ¬ RtoR2Hit rowI now := fun reached =>
    noR2 ((rtoR2Hit_idleKept hk).mp reached)
  have timeoutEstimate := TcpLayerTopTimersTickRto.retransmit_timeout_backoff_estimate
    bR bM eR eM rowI row2 now
    (by rw [keptIdleFields.congestion]; exact a26.1) (by rw [keptIdleFields.rtt_config]; exact h.rtt_min_floor.2)
    (by rw [keptIdleFields.rtt_config]; exact a17) (by rw [keptIdleFields.rtt]; exact a18)
    (by rw [keptIdleFields.rtt]; exact a19) (by rw [keptIdleFields.rtt]; exact a20) noR2AfterIdle hstep'
  have finalEstimate : (RttProofs.tcp row1.rtt).estimate =
      (RttProofs.tcp row.rtt).estimate := by
    simpa only [hrow1, keptIdleFields.rtt] using timeoutEstimate
  obtain ⟨rtoRow, rtoRun, _, backoff⟩ := TcpLayerTopTimersTickRto.retransmit_timeout_spec
    bR bM eR eM rowI now (Nat.le_of_lt hltI) (by rw [keptIdleFields.send]; exact span_of_room a6)
    (by rw [keptIdleFields.congestion]; exact a26.1) (by rw [keptIdleFields.rtt_config]; exact h.rtt_min_floor.2)
    (by rw [keptIdleFields.rtt_config]; exact a17) (by rw [keptIdleFields.rtt]; exact a18)
    (by rw [keptIdleFields.rtt]; exact a19) (by rw [keptIdleFields.rtt]; exact a20)
  obtain ⟨cg, cb, _, mask, cwr, red, lossStart, lossEnd, _, resendAfter, _, maskKept, maskIw, bounded, hbackoffRto, rtoLower, rtoUpper, hshort, hnext, hretrans,
    lossWindow, zeroWindow, openWindow, resendValue, afterRto, coldSound⟩ :=
    ((backoff noR2AfterIdle).resolve_left (fun waiting => flight waiting.1)).2
  let zwp : Bool := !(decide (row.send.una = row.send.iss)) && (row.send.window == 0#u64)
  have ecnSame : rowI.agreed = row.agreed := keptIdleFields.agreed
  have probeSame : rtoProbe rowI = rtoProbe row := by
    unfold rtoProbe TcpLayerTier1.flightBeyondProbe TcpLayerTier1.probeOctets
    change ((!(decide (rowI.incarnation.send.una = rowI.incarnation.send.iss)) &&
        (rowI.incarnation.send.window == 0#u64)) && _) = _
    rw [show rowI.incarnation.send = row.incarnation.send from keptIdleFields.send,
      show rowI.incarnation.retrans = row.incarnation.retrans from keptIdleFields.retrans]
  have resentSame : TcpLayerRetransmitTimeout.unaResent rowI = TcpLayerRetransmitTimeout.unaResent row := by
    unfold TcpLayerRetransmitTimeout.unaResent
    rw [show rowI.incarnation.send = row.incarnation.send from keptIdleFields.send,
      show rowI.incarnation.send_cold = row.incarnation.send_cold from keptIdleFields.send_cold]
  have probeCases : ∀ {r : conn.Conn Bf Rn}, rtoProbe r = true ↔
      ((!(decide (r.send.una = r.send.iss)) && (r.send.window == 0#u64)) = true ∧
        TcpLayerTier1.flightBeyondProbe r.incarnation = false) := by
    intro r; simp [rtoProbe]
  have probeFalse : ∀ {r : conn.Conn Bf Rn}, rtoProbe r = false →
      (!(decide (r.send.una = r.send.iss)) && (r.send.window == 0#u64)) = false ∨
      ((!(decide (r.send.una = r.send.iss)) && (r.send.window == 0#u64)) = true ∧
        TcpLayerTier1.flightBeyondProbe r.incarnation = true) := by
    intro r h
    cases hz : (!(decide (r.send.una = r.send.iss)) && (r.send.window == 0#u64))
    · exact Or.inl rfl
    · refine Or.inr ⟨rfl, ?_⟩
      cases hb : TcpLayerTier1.flightBeyondProbe r.incarnation
      · exact absurd (probeCases.mpr ⟨hz, hb⟩) (by rw [h]; decide)
      · rfl
  obtain ⟨cwndAfter, repairAfter⟩ : CongestionBackoff row cg ∧ cg.repair = rowI.congestion.repair := by
    have values := congestion_backoff_values rowI cg cb (by rw [keptIdleFields.congestion]; exact a26.1)
      (fun probe => by
        obtain ⟨hz, hb⟩ := probeCases.mp probe
        exact ⟨((zeroWindow hz).1 hb).1, ((zeroWindow hz).1 hb).2.1⟩)
      (fun probe => by
        rcases probeFalse probe with hz | ⟨hz, hb⟩
        · refine ⟨fun algo => ?_, fun algo => ?_⟩
          · obtain ⟨flight, _, size, run, _⟩ := (openWindow hz).2.2.1 algo
            exact ⟨flight, cg, size, run, by simp only [hz, Bool.false_eq_true, ↓reduceIte]⟩
          · obtain ⟨flight, _, size, run⟩ := (openWindow hz).2.2.2 algo
            exact ⟨flight, cg, size, run, by simp only [hz, Bool.false_eq_true, ↓reduceIte]⟩
        · refine ⟨fun algo => ?_, fun algo => ?_⟩
          · obtain ⟨flight, cut, _, size, run, hc, _⟩ := ((zeroWindow hz).2 hb).2.2.1 algo
            exact ⟨flight, cut, size, run, by simp only [hz, ↓reduceIte]; exact hc⟩
          · obtain ⟨flight, cut, _, size, run, hc⟩ := ((zeroWindow hz).2 hb).2.2.2 algo
            exact ⟨flight, cut, size, run, by simp only [hz, ↓reduceIte]; exact hc⟩)
    unfold CongestionBackoff at values ⊢
    refine ⟨?_, values.2⟩
    rw [probeSame, resentSame] at values
    simpa only [keptIdleFields.send, keptIdleFields.congestion, settings] using values.1
  have cubicProbe : cb.epoch_active = true →
      (row.cc.cubic.epoch_active = true → row.settings.algorithm = .Cubic) →
      cb = row.cc.cubic ∧ rtoProbe row = true := by
    intro active known
    have oldCc : rowI.cc.cubic = row.cc.cubic := congrArg (·.cubic) keptIdleFields.cc
    have renoKept : row.settings.algorithm = .Reno → cb = rowI.cc.cubic → False := by
      intro algorithm cc
      rw [cc, oldCc] at active
      have impossible : row.settings.algorithm = .Cubic := known active
      rw [algorithm] at impossible
      cases impossible
    have cubicReset : ∀ (fl : U64) (cut : congestion.Congestion) (r : Bool),
        congestion.cubic_timeout rowI.congestion rowI.cc.cubic fl rowI.send.max r = ok (cut, cb) →
        False := by
      intro fl cut r run
      cases (TcpEffect.Congestion.cubic_timeout_effect _ _ _ _ _ _).mp run <;>
        exact absurd active (by simp [TcpEffect.Congestion.timeoutCubic])
    cases probe : zwp
    · have openRun := openWindow (by simpa only [keptIdleFields.send, zwp] using probe)
      cases algorithm : row.settings.algorithm
      · obtain ⟨_, _, _, _, cc⟩ := openRun.2.2.1
          (show rowI.settings.algorithm = .Reno by rw [settings, algorithm])
        exact (renoKept algorithm cc).elim
      · obtain ⟨_, _, _, run⟩ := openRun.2.2.2
          (show rowI.settings.algorithm = .Cubic by rw [settings, algorithm])
        exact (cubicReset _ _ _ run).elim
    · have hzI : (!(decide (rowI.send.una = rowI.send.iss)) && (rowI.send.window == 0#u64)) = true := by
        simpa only [keptIdleFields.send, zwp] using probe
      cases hb : TcpLayerTier1.flightBeyondProbe rowI.incarnation
      · exact ⟨(((zeroWindow hzI).1 hb).2.2.1).trans oldCc, probeSame ▸ probeCases.mpr ⟨hzI, hb⟩⟩
      · have cutRun := (zeroWindow hzI).2 hb
        cases algorithm : row.settings.algorithm
        · obtain ⟨_, _, _, _, _, _, cc⟩ := cutRun.2.2.1
            (show rowI.settings.algorithm = .Reno by rw [settings, algorithm])
          exact (renoKept algorithm cc).elim
        · obtain ⟨_, _, _, _, run, _⟩ := cutRun.2.2.2
            (show rowI.settings.algorithm = .Cubic by rw [settings, algorithm])
          exact (cubicReset _ _ _ run).elim
  have congestionWf : CongestionWf cg cb := by
    obtain ⟨mss, _, recover, _⟩ := cwndAfter
    refine ⟨by rw [mss]; exact a26.1, ?_, ?_⟩ <;> rw [recover] <;> omega
  have coldSame : rowI.send_cold = row.send_cold := keptIdleFields.send_cold
  have lossEndpoints :
      (row.congestion.recovery = .Fast →
        lossStart.val = min (row.congestion.recover.val + 1) seq.FAR.val ∧
        lossEnd.val = min (row.send.max.val + max row.send_cold.loss_flight.val 1) seq.FAR.val) ∧
      (row.congestion.recovery ≠ .Fast →
        lossStart = row.send_cold.prev_loss_start ∧ lossEnd = row.send_cold.prev_loss_end) := by
    simpa only [keptIdleFields.send, keptIdleFields.congestion, coldSame] using lossWindow
  have ecnFacts : rtoProbe rowI = false →
      (rowI.agreed.ecn = .On → cwr = true ∧ red = rowI.send.max) ∧
      (rowI.agreed.ecn = .Off → cwr = rowI.ecn.cwr_owed ∧ red = rowI.send.max) := by
    intro hp
    rcases probeFalse hp with hz | ⟨hz, hb⟩
    · exact ⟨(openWindow hz).1, (openWindow hz).2.1⟩
    · exact ⟨((zeroWindow hz).2 hb).1, ((zeroWindow hz).2 hb).2.1⟩
  have cwrAfter : cwr = (if rtoProbe row then row.ecn.cwr_owed else
      match row.agreed.ecn with | .Off => row.ecn.cwr_owed | .On => true) := by
    rw [← probeSame]
    cases hp : rtoProbe rowI with
    | true =>
      obtain ⟨hzI, hb⟩ := probeCases.mp hp
      exact ((zeroWindow hzI).1 hb).2.2.2.1.trans (congrArg (·.cwr_owed) keptIdleFields.ecn)
    | false =>
      cases setting : row.agreed.ecn
      · exact ((ecnFacts hp).2 (by rw [ecnSame, setting])).1.trans (congrArg (·.cwr_owed) keptIdleFields.ecn)
      · exact ((ecnFacts hp).1 (by rw [ecnSame, setting])).1
  have redAfter : red = (if rtoProbe row then row.ecn.reduced_until else row.send.max) := by
    rw [← probeSame]
    cases hp : rtoProbe rowI with
    | true =>
      obtain ⟨hzI, hb⟩ := probeCases.mp hp
      exact ((zeroWindow hzI).1 hb).2.2.2.2.trans (congrArg (·.reduced_until) keptIdleFields.ecn)
    | false =>
      cases setting : row.agreed.ecn
      · exact ((ecnFacts hp).2 (by rw [ecnSame, setting])).2.trans (congrArg (·.max) keptIdleFields.send)
      · exact ((ecnFacts hp).1 (by rw [ecnSame, setting])).2.trans (congrArg (·.max) keptIdleFields.send)
  have rtoEq : row2 = rtoRow := ok_inj (hstep'.symm.trans rtoRun)
  have ackSettled : (at' = seq.FAR ∨ at' = row2.timers.ack) ∧
      (row2.ack_owed = true → a' = true) ∧
      (a' = true → row2.ack_owed = true ∨ row2.timers.ack ≠ seq.FAR) := by
    split at hack_s
    · rename_i due
      exact ⟨Or.inl hack_s.2, fun _ => hack_s.1, fun _ => Or.inr (fun far => by
        rw [far] at due
        exact (Nat.lt_irrefl _ due.2))⟩
    · exact ⟨Or.inr hack_s.2, fun owed => hack_s.1.trans owed,
        fun owed => Or.inl (hack_s.1.symm.trans owed)⟩
  have tailPersist : pt' = seq.FAR ∨ pt' = row2.timers.persist := by
    split at hpers_s
    · exact Or.inl hpers_s
    · exact Or.inr hpers_s
  have resendCases : resendAfter = .No ∨ (resendAfter = .First ∧ cg.recovery = .None) := by
    rw [resendValue]
    split
    · rename_i cond
      refine Or.inr ⟨rfl, ?_⟩
      have hz : (!(decide (rowI.send.una = rowI.send.iss)) && (rowI.send.window == 0#u64)) = true := by
        rw [Bool.and_eq_true]
        exact ⟨cond.2.1, by simp [cond.1]⟩
      cases hb : TcpLayerTier1.flightBeyondProbe rowI.incarnation
      · rw [((zeroWindow hz).1 hb).1]
      · cases algorithm : rowI.settings.algorithm
        · obtain ⟨_, _, _, _, _, hc, _⟩ := ((zeroWindow hz).2 hb).2.2.1 algorithm
          rw [hc]
        · obtain ⟨_, _, _, _, _, hc⟩ := ((zeroWindow hz).2 hb).2.2.2 algorithm
          rw [hc]
    · exact Or.inl rfl
  have resendFirst : row.send.una ≠ row.send.iss → row.send.window = 0#u64 →
      resendAfter = .First ∨ row.send_buffer.len = 0#usize := by
    intro past closed
    by_cases empty : row.send_buffer.len = 0#usize
    · exact .inr empty
    have waits : 0 < row.send_buffer.len.val := Nat.pos_of_ne_zero fun none_ => empty (UScalar.eq_of_val_eq none_)
    refine .inl (resendValue.trans (ite_eq_left ⟨?_, ?_, ?_⟩))
    · rw [keptIdleFields.send]
      exact closed
    · rw [keptIdleFields.send]
      exact congrArg not (decide_eq_false past)
    · rw [hnext, keptIdleFields.send, keptIdleFields.send_buffer]
      have later : (decide (row.send.una = row.send.iss)) = false := decide_eq_false past
      simpa [later] using waits
  have sacked : ({ rowI.sacked with len := 0#usize, dropped := 0#u64 } : assemble.Runs Rn) =
      { row.sacked with len := 0#usize, dropped := 0#u64 } := by
    rw [keptIdleFields.sacked]
  have wakeEq : row1.timers.wake.val = min row1.timers.retransmit.val
      (min row1.timers.ack.val (min row1.timers.time_wait.val
        (min row1.timers.persist.val row1.timers.idle.val))) := by
    rw [hrow1]
    exact hwt
  have ackHandled : at' = row2.timers.ack ∨ a' = true := by
    split at hack_s
    · exact Or.inr hack_s.1
    · exact Or.inl hack_s.2
  obtain ⟨idleOwes, idleClock, idleGeneration, idleReset, idleMask, idleReports⟩ :
      rowI.owes = true ∧ rowI.now = now ∧ rowI.generation = row.generation ∧
      rowI.reset = row.reset ∧ rowI.cold_mask = row.cold_mask ∧ rowI.reports = row.reports := by
    rcases hk with rfl | ⟨prior, _, rfl, rearmed⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨idleDelay, idleChallenge, idleTxBase, idleTxMax⟩ := idle_preserves_slot_constants hk
  have reopenEq : rowI.reopen = row.reopen := keptIdleFields.reopen
  have idleFlight : rowI.flight = row.flight := by
    rcases hk with rfl | ⟨prior, _, rfl, rearmed⟩
    · rfl
    rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> rfl
  have idleIsn : rowI.isn = row.isn := by
    have kept := idleKept_isn hk
    exact kept
  have idleChosen : rowI.incarnation.isn_chosen_at = row.incarnation.isn_chosen_at := by
    have kept := idleKept_isn_chosen_at hk
    exact kept
  have closeKept : (TcpLayerTopTimersTickReturnRows.r1Reports rowI).close = row.reports.close := by
    unfold TcpLayerTopTimersTickReturnRows.r1Reports
    cases r1 : rowI.retrans.r1_advised <;> cases enabled : rowI.settings.reports <;>
      simpa only [r1, enabled] using congrArg (·.close) idleReports
  have reportsKept : TcpLayerTopTimersTickReturnRows.r1Reports rowI =
      TcpLayerTopTimersTickReturnRows.r1Reports row := by
    unfold TcpLayerTopTimersTickReturnRows.r1Reports
    rw [idleReports, keptIdleFields.retrans, settings]
  have deferred : (mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 →
      (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 := by
    rw [← idleMask, maskKept]
    split
    · exact fun h => absurd rfl h
    · exact id
  have unmarkedMask : TcpEffect.halfOpenPassive rowI = true ∧ rowI.idle = .On →
      (mask.val &&& conn.COLD_DEFERRED.val) = 0 := by
    rintro ⟨half, on⟩
    have again : TcpEffect.rearms rowI = true := by
      have on' : rowI.incarnation.idle = .On := on
      simp only [TcpEffect.rearms, half, TcpLayerIdleOn.idleOn, on', Bool.true_and]
    rw [maskKept, again]
    rfl
  obtain ⟨aliveBefore, aliveBound⟩ :
      row.keep_alive_from.val ≤ rowI.keep_alive_from.val ∧ rowI.keep_alive_from.val ≤ now.val := by
    have priorBound := a21.trans hle
    rcases hk with rfl | ⟨prior, _, rfl, rearmed⟩
    · exact ⟨le_rfl, priorBound⟩
    rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩
    · exact ⟨le_rfl, priorBound⟩
    · exact ⟨le_rfl, priorBound⟩
    · exact ⟨le_rfl, priorBound⟩
    exact ⟨priorBound, le_rfl⟩
  obtain ⟨idleAckOwed, idleAckTimer⟩ : rowI.ack_owed = row.ack_owed ∧ rowI.timers.ack = row.timers.ack :=
    keptIdleFields.delayed_ack.kept_of (fun h => (Nat.ne_of_lt hlt) (congrArg UScalar.val h.2.symm))
  have hho_cases : ∀ r : conn.Conn Bf Rn,
      ((TcpEffect.halfOpenPassive r && TcpLayerIdleOn.idleOn r) = true ∧
        TcpLayerTopTimersTickRto.halfOpenArmed r = TcpEffect.armed r) ∨
      ((TcpEffect.halfOpenPassive r && TcpLayerIdleOn.idleOn r) = false ∧
        TcpLayerTopTimersTickRto.halfOpenArmed r = r) := fun r => by
    unfold TcpLayerTopTimersTickRto.halfOpenArmed
    cases (TcpEffect.halfOpenPassive r && TcpLayerIdleOn.idleOn r) <;> simp
  have ka_far_of_sr : ∀ r : conn.Conn Bf Rn, r.incarnation.state = .SynReceived →
      TcpEffect.keepAliveAt r = seq.FAR := fun r hsr => by
    simp only [TcpEffect.keepAliveAt, TcpEffect.keepAliveDue, TcpEffect.eligibleFlag, hsr]
    split <;> simp
  have idle_ut_of_sr : ∀ r : conn.Conn Bf Rn, r.incarnation.state = .SynReceived →
      TcpEffect.idleAt r = TcpEffect.userTimeoutAt r := fun r hsr => by
    unfold TcpEffect.idleAt; rw [ka_far_of_sr r hsr]
    apply UScalar.eq_of_val_eq; rw [TcpEffect.lesser_val]
    have := TcpLayerTopTimersTickRow.u64_val_le_far (TcpEffect.userTimeoutAt r); omega
  have idleFields : BackoffIdleFacts row rowI row1 now := by
    dsimp only at afterRto
    by_cases advice : RtoR1Due rowI now <;>
      unfold RtoR1Due at advice <;>
      dsimp only at advice <;>
      simp only [advice, ↓reduceIte] at afterRto <;>
      rw [hrow1, rtoEq, afterRto] <;>
      (rcases hho_cases _ with ⟨hho_arm, hho_eq⟩ | ⟨hho_arm, hho_eq⟩
       · rw [hho_eq]
         simp only [Bool.and_eq_true] at hho_arm
         have hho_i : TcpEffect.halfOpenPassive rowI = true := hho_arm.1
         have hid_i : rowI.idle = .On := by
           have h := hho_arm.2
           unfold TcpLayerIdleOn.idleOn at h
           cases hi : rowI.incarnation.idle with
           | Off => simp [hi] at h
           | On => exact hi
         have hst_sr : rowI.incarnation.state = .SynReceived := ((TcpEffect.halfOpenPassive_iff rowI).mp hho_i).1
         exact
           { kept := hk
             keep_alive_from := rfl
             keep_alive_owed := rfl
             halfOpen_same := rfl
             rearmed := fun _ => ⟨ka_far_of_sr _ hst_sr, rfl, idle_ut_of_sr _ hst_sr⟩
             unmarked := unmarkedMask
             unchanged := fun hn => absurd ⟨hho_i, hid_i⟩ hn }
       · rw [hho_eq]
         have hnot : ¬ (TcpEffect.halfOpenPassive rowI = true ∧ rowI.idle = .On) := by
           rintro ⟨hho_i, hid_i⟩
           have h1 : (TcpEffect.halfOpenPassive rowI && TcpLayerIdleOn.idleOn rowI) = true := by
             simp only [Bool.and_eq_true]
             refine ⟨hho_i, ?_⟩
             unfold TcpLayerIdleOn.idleOn
             have hid' : rowI.incarnation.idle = .On := hid_i
             simp [hid']
           change (TcpEffect.halfOpenPassive rowI && TcpLayerIdleOn.idleOn rowI) = false at hho_arm
           rw [h1] at hho_arm; cases hho_arm
         exact
           { kept := hk
             keep_alive_from := rfl
             keep_alive_owed := rfl
             halfOpen_same := rfl
             rearmed := fun h => absurd h hnot
             unmarked := fun h => absurd h hnot
             unchanged := fun _ => ⟨rfl, rfl, rfl⟩ })
  have limitedZero : (row.send_cold.limited_credit ≠ 0#u8 →
      (row.cold_mask.val &&& conn.COLD_LIMITED.val) ≠ 0) →
      (TcpLayerTopTimersTickRto.clearLimitedTransmit rowI).send_cold.limited_credit = 0#u8 :=
    fun hl => TcpLayerTopTimersTickRto.clearLimitedTransmit_credit_zero rowI
      (by rw [idleMask, coldSame]; exact hl)
  have iwKept : (mask.val &&& conn.COLD_IW.val) = (row.cold_mask.val &&& conn.COLD_IW.val) := by
    rw [← idleMask]
    exact maskIw
  have iwSent : (TcpLayerTopTimersTickRto.clearLimitedTransmit rowI).send_cold.iw_sent =
      row.send_cold.iw_sent :=
    congrArg (fun cold => cold.iw_sent) coldSame
  have before := idle_preserves_backoff_parts hk hle hlt
  have after : RtoBackoffEffects row rowI row1 now := by
    dsimp only at afterRto
    by_cases advice : RtoR1Due rowI now
    · have oldAdvice : RtoR1Due row now := sameAdvice.mp advice
      unfold RtoR1Due at advice
      dsimp only at advice
      simp only [advice] at afterRto
      rcases hho_cases _ with ⟨_, hho_eq⟩ | ⟨_, hho_eq⟩ <;> rw [hho_eq] at afterRto
      all_goals (
      try unfold TcpEffect.armed at afterRto
      rw [rtoEq, afterRto] at ackSettled ackHandled tailPersist
      rw [hrow1, rtoEq, afterRto]
      refine
        { karn_off := rfl
          retry_deadline := hretrans
          rto_doubled := ?_
          short_syn_timeout := ?_
          stall_origins := ?_
          probe_since := ?_
          r1_advised := ?_
          ack_deadline := ?_
          ack_owed_preserved := ?_
          ack_owed_origin := ?_
          next_send := ?_
          keep_alive_advanced := le_rfl
          ecn := ?_
          congestion := cwndAfter
          loss_window := ?_
          host := ?_
          owes := idleOwes
          ack_handled := ?_
          preserved := ?_
          flight := congrArg TcpEffect.flightCancelled idleFlight }
      · simpa only [keptIdleFields.rtt] using hbackoffRto
      · simpa only [keptIdleFields.rtt, keptIdleFields.send] using hshort
      · exact ⟨congrArg (·.una_since) keptIdleFields.retrans, congrArg (·.retry_since) keptIdleFields.retrans⟩
      · exact congrArg (·.probe_since) keptIdleFields.retrans
      · exact ⟨fun _ => Or.inr oldAdvice, fun _ => rfl⟩
      · exact ackSettled.1.imp id (fun timer => timer.trans idleAckTimer)
      · exact fun owed => ackSettled.2.1 (idleAckOwed.trans owed)
      · exact fun owed => (ackSettled.2.2 owed).imp (fun old => idleAckOwed.symm.trans old)
          (fun finite far => finite (idleAckTimer.trans far))
      · simpa only [keptIdleFields.send, decide_eq_true_eq] using hnext
      · exact ⟨congrArg (·.ece_owed) keptIdleFields.ecn, rfl, cwrAfter, redAfter⟩
      · exact ⟨congrArg (·.timer_resent) coldSame, lossEndpoints⟩
      · refine
          { clock_eq := idleClock
            generation_eq := idleGeneration
            reset_eq := idleReset
            deferred_of := deferred
            cold_sound := by rw [afterRto] at coldSound; exact coldSound
            advice := ?_
            no_advice := fun impossible => (impossible oldAdvice).elim
            rtt_bounded := bounded
            rto_lower := rtoLower
            rto_upper := rtoUpper
            congestion_wf := congestionWf
            sacked_eq := sacked
            persist_eq := Or.inl (tailPersist.elim id id)
            wake_eq := ?_
            time_wait_eq := timeWait
            rtt_config_eq := keptIdleFields.rtt_config
            close_report_eq := closeKept
            syn_limit_eq := congrArg (·.r2_syn_ms) keptIdleFields.retrans
            handoff_eq := congrArg (·.first_handoff) keptIdleFields.retrans
            next_rtt_eq := keptIdleFields.next_rtt_config
            ack_delay_eq := idleDelay
            challenge_eq := idleChallenge
            tx_base_sum_eq := idleTxBase
            tx_max_len_eq := idleTxMax
            reopen_eq := reopenEq
            keep_alive_from_le := aliveBound
            ts_offset_eq := congrArg (·.ts_offset) coldSame
            resend_none := resendCases
            probe_first := resendFirst
            rxt_una := congrArg (·.una) keptIdleFields.send
            counted_expiry := expiryCount
            handoff_eq := congrArg (·.first_handoff) keptIdleFields.retrans
            isn_eq := idleIsn
            isn_chosen_at_eq := idleChosen
            cubic_probe := cubicProbe
            last_keep_alive_eq := lkaI
            limited_zero := limitedZero
            iw_eq := iwKept
            iw_sent_eq := iwSent
            sack_dups_zero := rfl }
        · intro _
          refine ⟨?_, rfl⟩
          change TcpLayerTopTimersTickReturnRows.r1Reports rowI =
            TcpLayerTopTimersTickReturnRows.r1Reports row
          exact reportsKept
        · simpa only [hrow1, rtoEq, afterRto] using wakeEq
      · exact ackHandled.imp (fun timer => timer.trans idleAckTimer) id
      intro part outside
      cases part
      case repair => exact repairAfter
      all_goals first
        | exact False.elim (outside (by decide))
        | simp [Part.Same, TcpLayerUser.connSynTimestampOffer])
    · have oldAdvice : ¬ RtoR1Due row now := fun old => advice (sameAdvice.mpr old)
      unfold RtoR1Due at advice
      dsimp only at advice
      simp only [advice, ↓reduceIte] at afterRto
      rcases hho_cases _ with ⟨_, hho_eq⟩ | ⟨_, hho_eq⟩ <;> rw [hho_eq] at afterRto
      all_goals (
      try unfold TcpEffect.armed at afterRto
      rw [rtoEq, afterRto] at ackSettled ackHandled tailPersist
      rw [hrow1, rtoEq, afterRto]
      refine
        { karn_off := rfl
          retry_deadline := hretrans
          rto_doubled := ?_
          short_syn_timeout := ?_
          stall_origins := ?_
          probe_since := ?_
          r1_advised := ?_
          ack_deadline := ?_
          ack_owed_preserved := ?_
          ack_owed_origin := ?_
          next_send := ?_
          keep_alive_advanced := le_rfl
          ecn := ?_
          congestion := cwndAfter
          loss_window := ?_
          host := ?_
          owes := idleOwes
          ack_handled := ?_
          preserved := ?_
          flight := congrArg TcpEffect.flightCancelled idleFlight }
      · simpa only [keptIdleFields.rtt] using hbackoffRto
      · simpa only [keptIdleFields.rtt, keptIdleFields.send] using hshort
      · exact ⟨congrArg (·.una_since) keptIdleFields.retrans, congrArg (·.retry_since) keptIdleFields.retrans⟩
      · exact congrArg (·.probe_since) keptIdleFields.retrans
      · simp [keptIdleFields.retrans, oldAdvice]
      · exact ackSettled.1.imp id (fun timer => timer.trans idleAckTimer)
      · exact fun owed => ackSettled.2.1 (idleAckOwed.trans owed)
      · exact fun owed => (ackSettled.2.2 owed).imp (fun old => idleAckOwed.symm.trans old)
          (fun finite far => finite (idleAckTimer.trans far))
      · simpa only [keptIdleFields.send, decide_eq_true_eq] using hnext
      · exact ⟨congrArg (·.ece_owed) keptIdleFields.ecn, rfl, cwrAfter, redAfter⟩
      · exact ⟨congrArg (·.timer_resent) coldSame, lossEndpoints⟩
      · exact
          { clock_eq := idleClock
            generation_eq := idleGeneration
            reset_eq := idleReset
            deferred_of := deferred
            cold_sound := by rw [afterRto] at coldSound; exact coldSound
            advice := fun impossible => (oldAdvice impossible).elim
            no_advice := fun _ => ⟨idleReports, congrArg (·.negative_advice_owed) keptIdleFields.retrans⟩
            rtt_bounded := bounded
            rto_lower := rtoLower
            rto_upper := rtoUpper
            congestion_wf := congestionWf
            sacked_eq := sacked
            persist_eq := Or.inl (tailPersist.elim id id)
            wake_eq := by simpa only [hrow1, rtoEq, afterRto] using wakeEq
            time_wait_eq := timeWait
            rtt_config_eq := keptIdleFields.rtt_config
            close_report_eq := congrArg (·.close) idleReports
            syn_limit_eq := congrArg (·.r2_syn_ms) keptIdleFields.retrans
            handoff_eq := congrArg (·.first_handoff) keptIdleFields.retrans
            next_rtt_eq := keptIdleFields.next_rtt_config
            ack_delay_eq := idleDelay
            challenge_eq := idleChallenge
            tx_base_sum_eq := idleTxBase
            tx_max_len_eq := idleTxMax
            reopen_eq := reopenEq
            keep_alive_from_le := aliveBound
            ts_offset_eq := congrArg (·.ts_offset) coldSame
            resend_none := resendCases
            probe_first := resendFirst
            rxt_una := congrArg (·.una) keptIdleFields.send
            counted_expiry := expiryCount
            handoff_eq := congrArg (·.first_handoff) keptIdleFields.retrans
            isn_eq := idleIsn
            isn_chosen_at_eq := idleChosen
            cubic_probe := cubicProbe
            last_keep_alive_eq := lkaI
            limited_zero := limitedZero
            iw_eq := iwKept
            iw_sent_eq := iwSent
            sack_dups_zero := rfl }
      · exact ackHandled.imp (fun timer => timer.trans idleAckTimer) id
      intro part outside
      cases part
      case repair => exact repairAfter
      all_goals first
        | exact False.elim (outside (by decide))
        | simp [Part.Same, TcpLayerUser.connSynTimestampOffer])
  refine ⟨finalEstimate, ?_⟩
  refine ⟨{ idle_row := rowI
            retransmit_row := row2
            ack_owed := a'
            ack_at := at'
            persist_at := pt'
            wake_at := wt' }, ?_⟩
  exact
    { four_tuple := hft
      idle := idleFields
      retransmit_run := hstep'
      ack_settled := hack_s
      persist_settled := hpers_s
      wake_settled := hwt
      result_row := hrow1
      effects :=
        { after with
          keep_alive_advanced := aliveBefore.trans after.keep_alive_advanced
          preserved := fun part outside => part.same_trans (before part outside) (after.preserved part outside) } }

theorem tick_rto_shape
    (bR : core.convert.AsRef Bf (Slice U8)) (bM : core.convert.AsMut Bf (Slice U8))
    (eR : core.convert.AsRef Rn (Slice assemble.Run)) (eM : core.convert.AsMut Rn (Slice assemble.Run))
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {row row1 : conn.Conn Bf Rn} {now : U64}
    (h : SlotInv laws config key cookieKey deviceMtu cs l clk ro ao i row)
    (hnow : now = clk)
    (hbr : TickRtoBackoff row now)
    (hrun : output.Conn.tick bR bM eR eM row now = ok row1) :
    ∃ values, TickRtoBackoffRun bR bM eR eM row row1 now values := by
  exact (tick_rto_shape_with_estimate bR bM eR eM h hnow hbr hrun).2

end

#print axioms tick_rto_shape_with_estimate
#print axioms tick_rto_shape
end TcpLayerTopTimersTickRtoShape
