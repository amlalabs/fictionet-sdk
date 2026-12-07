import FictionetLayerTcp.Groups.output_Conn_sent_zwp
import Library

/-! # `Conn::sent_cold`, the one place proofs read it

`sent_cold` updates cold post-send state after a segment `(plan, endSeq)` is
emitted given `prevMax` at `now`:
- Limited transmit: when `limited_credit > 0`, `plan.text > 0`,
  `plan.seq = prevMax`, and `sub0 prevMax send.una ≥ congestion.cwnd`,
  decrements `limited_credit` and adds `plan.text` to `limited_sent`.
- Initial window (`COLD_IW`): when `COLD_IW` is set in `cold_mask`, increments
  `iw_sent` if `plan.text > 0 ∧ endSeq > prevMax`; if `COLD_TX` is clear,
  returns early without running the `COLD_TX` tail.
- `COLD_TX` tail (`SentColdTxRun`): runs `sent_zwp` when `send.window = 0`,
  clears `ecn.cwr_owed` and calls `refresh_cold_mask` when CWR is owed on an
  open-window non-SYN segment advancing past `prevMax`, advances
  `timer_resent_end` during timeout recovery, calls `round_sent` during fast
  recovery when `endSeq > plan.seq`, updates `prev_loss_end` outside fast
  recovery, and records `ts_bytes` and `ts_bytes_at` when timestamps are on.

`sent_cold_effect` states all outcomes as `SentColdRun` (with
`SentColdLimitedRun`, `SentColdTxRun`, `SentColdZwpRun`, `SentColdEcnRun`,
`SentColdTimeoutRun`, and `SentColdRoundRun`). This is the only file that
unfolds `output.Conn.sent_cold`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

section Helpers

variable {B E : Type}

/-- Whether agreed ECN is enabled. -/
def sentColdEcnOn : conn.Ecn → Bool
  | .Off => false
  | .On => true

/-- Whether congestion recovery is in fast recovery. -/
def sentColdIsFast : congestion.Recovery → Bool
  | .Fast => true
  | .None | .Timeout => false

/-- Whether congestion recovery is in timeout recovery. -/
def sentColdIsTimeout : congestion.Recovery → Bool
  | .Timeout => true
  | .None | .Fast => false

/-- Whether agreed timestamps are enabled. -/
def sentColdStampsOn : conn.Stamps → Bool
  | .Off => false
  | .On => true

/-- Guard for consuming a limited-transmit credit in `sent_cold`. -/
def sentColdLimitedGuard (self : conn.Conn B E) (plan : output.Plan)
    (prevMax creditRoom : U64) : Bool :=
  (((decide (self.incarnation.send_cold.limited_credit > 0#u8) &&
    decide (plan.text > 0#u64)) &&
    decide (plan.seq = prevMax)) &&
    decide (creditRoom >= self.incarnation.congestion.cwnd))

/-- `iw_sent` after the initial-window check when `COLD_IW` is set. -/
def sentColdIwSent (self : conn.Conn B E) (plan : output.Plan)
    (prevMax endSeq : U64) : U64 :=
  if (plan.text > 0#u64) && (endSeq > prevMax) then
    core.num.U64.saturating_add self.incarnation.send_cold.iw_sent 1#u64
  else self.incarnation.send_cold.iw_sent

/-- Row after updating limited-transmit and initial-window counters. -/
abbrev sentColdBaseRow (self : conn.Conn B E) (limSent : U64) (limCred : U8)
    (iwSent : U64) : conn.Conn B E :=
  { self with incarnation := { self.incarnation with
      send_cold := { self.incarnation.send_cold with
        limited_sent := limSent, limited_credit := limCred, iw_sent := iwSent } } }

/-- Guard for clearing `ecn.cwr_owed` and refreshing the cold mask in `sent_cold`. -/
def sentColdCwrGuard (self1 : conn.Conn B E) (plan : output.Plan) (prevMax : U64) : Bool :=
  ((((self1.incarnation.ecn.cwr_owed && sentColdEcnOn self1.incarnation.agreed.ecn) &&
    decide ((plan.flags &&& arrive.SYN) = 0#u8)) &&
    decide (plan.text > 0#u64)) &&
    decide (core.num.U64.saturating_add plan.seq plan.text > prevMax)) &&
    decide (self1.incarnation.send.window > 0#u64)

/-- Guard for advancing `timer_resent_end` during timeout recovery in `sent_cold`. -/
def sentColdTimeoutGuard (self2 : conn.Conn B E) (plan : output.Plan)
    (prevMax endSeq : U64) : Bool :=
  ((sentColdIsTimeout self2.incarnation.congestion.recovery &&
    decide (plan.seq < prevMax)) &&
    decide (endSeq > plan.seq)) &&
    (((decide (self2.incarnation.send.window > 0#u64) ||
      ((plan.flags &&& arrive.SYN) != 0#u8)) ||
      decide (self2.incarnation.send.una = self2.incarnation.send.iss)))

/-- Updated `prev_loss_end` at the tail of `sent_cold`. -/
def sentColdPrevLossEnd (self2 : conn.Conn B E) (sc1 : conn.SendCold) : U64 :=
  if (((sc1.prev_loss_end != 0#u64) &&
      (¬ sentColdIsFast self2.incarnation.congestion.recovery)) &&
      decide (self2.incarnation.send.una = sc1.prev_loss_start)) &&
      decide (self2.incarnation.send.max > sc1.prev_loss_end) then
    self2.incarnation.send.max
  else sc1.prev_loss_end

/-- Final `SendCold` state produced at the tail of `sent_cold`. -/
def sentColdFinalCold (self2 : conn.Conn B E) (sc1 : conn.SendCold)
    (plan : output.Plan) (now : U64) : conn.SendCold :=
  let prevLossEnd := sentColdPrevLossEnd self2 sc1
  if sentColdStampsOn self2.incarnation.agreed.stamps && decide (plan.text > 0#u64) then
    let delta := UScalar.cast .U32 plan.text
    if now > sc1.ts_bytes_at then
      { sc1 with prev_loss_end := prevLossEnd, ts_bytes_at := now, ts_bytes := delta }
    else
      { sc1 with
        prev_loss_end := prevLossEnd,
        ts_bytes := core.num.U32.saturating_add sc1.ts_bytes delta }
  else
    { sc1 with prev_loss_end := prevLossEnd }

/-- Final row returned at the tail of `sent_cold`. -/
abbrev sentColdFinalRow (self2 : conn.Conn B E) (sc1 : conn.SendCold)
    (plan : output.Plan) (now : U64) : conn.Conn B E :=
  { self2 with incarnation := { self2.incarnation with
      send_cold := sentColdFinalCold self2 sc1 plan now } }

end Helpers

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- Limited-transmit credit and byte-counter update in `sent_cold`. -/
inductive SentColdLimitedRun (self : conn.Conn B E) (plan : output.Plan) (prevMax : U64) :
    U64 × U8 → Prop
  /-- New data beyond `cwnd` consumes one limited-transmit credit. -/
  | taken {creditRoom : U64} {credit' : U8}
      (sub0_ok : seq.sub0 prevMax self.incarnation.send.una = ok creditRoom)
      (guard : sentColdLimitedGuard self plan prevMax creditRoom = true)
      (credit_ok : self.incarnation.send_cold.limited_credit - 1#u8 = ok credit') :
      SentColdLimitedRun self plan prevMax
        (core.num.U64.saturating_add self.incarnation.send_cold.limited_sent plan.text, credit')
  /-- Otherwise, limited-transmit counters remain unchanged. -/
  | kept {creditRoom : U64}
      (sub0_ok : seq.sub0 prevMax self.incarnation.send.una = ok creditRoom)
      (no_guard : sentColdLimitedGuard self plan prevMax creditRoom = false) :
      SentColdLimitedRun self plan prevMax
        (self.incarnation.send_cold.limited_sent, self.incarnation.send_cold.limited_credit)

/-- Zero-window probe update inside the `COLD_TX` tail of `sent_cold`. -/
inductive SentColdZwpRun (row0 : conn.Conn B E) (plan : output.Plan)
    (prevMax endSeq now : U64) : conn.Conn B E → Prop
  /-- Zero send window: delegate to `sent_zwp`. -/
  | probe {self1 : conn.Conn B E}
      (zero_win : row0.incarnation.send.window = 0#u64)
      (zwp_ok : output.Conn.sent_zwp iR iM eR eM row0 plan prevMax endSeq now = ok self1) :
      SentColdZwpRun row0 plan prevMax endSeq now self1
  /-- Open send window: row stays unchanged. -/
  | open_win
      (pos_win : row0.incarnation.send.window ≠ 0#u64) :
      SentColdZwpRun row0 plan prevMax endSeq now row0

/-- ECN CWR-clearing step inside the `COLD_TX` tail of `sent_cold`. -/
inductive SentColdEcnRun (self1 : conn.Conn B E) (plan : output.Plan) (prevMax : U64) :
    conn.Conn B E → Prop
  /-- CWR is owed and this segment clears it and refreshes the cold mask. -/
  | clear_cwr {self2 : conn.Conn B E}
      (guard : sentColdCwrGuard self1 plan prevMax = true)
      (refresh_ok : conn.Conn.refresh_cold_mask iR iM eR eM
        { self1 with incarnation := { self1.incarnation with
            ecn := { self1.incarnation.ecn with cwr_owed := false } } } = ok self2) :
      SentColdEcnRun self1 plan prevMax self2
  /-- Otherwise, the row stays unchanged. -/
  | keep
      (no_guard : sentColdCwrGuard self1 plan prevMax = false) :
      SentColdEcnRun self1 plan prevMax self1

/-- Timeout-recovery `timer_resent_end` update inside `sent_cold`. -/
inductive SentColdTimeoutRun (self2 : conn.Conn B E) (plan : output.Plan)
    (prevMax endSeq : U64) : conn.SendCold → Prop
  /-- Segment starts at or below `max(una, timer_resent_end)`: advance `timer_resent_end`. -/
  | advance {trackLimit segEnd newEnd : U64}
      (guard : sentColdTimeoutGuard self2 plan prevMax endSeq = true)
      (limit_ok : seq.max64 self2.incarnation.send.una
        self2.incarnation.send_cold.timer_resent_end = ok trackLimit)
      (in_span : plan.seq ≤ trackLimit)
      (seg_end_ok : seq.min64 endSeq prevMax = ok segEnd)
      (new_end_ok : seq.max64 self2.incarnation.send_cold.timer_resent_end segEnd = ok newEnd) :
      SentColdTimeoutRun self2 plan prevMax endSeq
        { self2.incarnation.send_cold with timer_resent_end := newEnd }
  /-- Segment starts above `max(una, timer_resent_end)`: keep `send_cold` unchanged. -/
  | past_limit {trackLimit : U64}
      (guard : sentColdTimeoutGuard self2 plan prevMax endSeq = true)
      (limit_ok : seq.max64 self2.incarnation.send.una
        self2.incarnation.send_cold.timer_resent_end = ok trackLimit)
      (beyond : ¬ (plan.seq ≤ trackLimit)) :
      SentColdTimeoutRun self2 plan prevMax endSeq self2.incarnation.send_cold
  /-- Timeout-recovery tracking guard is false: keep `send_cold` unchanged. -/
  | inactive
      (no_guard : sentColdTimeoutGuard self2 plan prevMax endSeq = false) :
      SentColdTimeoutRun self2 plan prevMax endSeq self2.incarnation.send_cold

/-- Fast-recovery `round_sent` update inside `sent_cold`. -/
inductive SentColdRoundRun (self2 : conn.Conn B E) (sc : conn.SendCold)
    (plan : output.Plan) (endSeq now : U64) : conn.SendCold → Prop
  /-- Fast recovery with `endSeq > plan.seq`: update round tracking via `round_sent`. -/
  | fast {sc1 : conn.SendCold}
      (fast_rec : self2.incarnation.congestion.recovery = .Fast)
      (has_new : endSeq > plan.seq)
      (round_ok : output.round_sent sc self2.incarnation.rtt
        self2.incarnation.min_rtt_sample plan.seq now = ok sc1) :
      SentColdRoundRun self2 sc plan endSeq now sc1
  /-- Otherwise, `send_cold` stays unchanged. -/
  | skip
      (no_round : (sentColdIsFast self2.incarnation.congestion.recovery &&
        decide (endSeq > plan.seq)) = false) :
      SentColdRoundRun self2 sc plan endSeq now sc

/-- Full `COLD_TX` tail of `sent_cold` starting from the base row `row0`. -/
inductive SentColdTxRun (row0 : conn.Conn B E) (plan : output.Plan)
    (prevMax endSeq now : U64) : conn.Conn B E → Prop
  | mk {self1 self2 : conn.Conn B E} {sc sc1 : conn.SendCold}
      (zwp_run : SentColdZwpRun iR iM eR eM row0 plan prevMax endSeq now self1)
      (ecn_run : SentColdEcnRun iR iM eR eM self1 plan prevMax self2)
      (timeout_run : SentColdTimeoutRun self2 plan prevMax endSeq sc)
      (round_run : SentColdRoundRun self2 sc plan endSeq now sc1) :
      SentColdTxRun row0 plan prevMax endSeq now (sentColdFinalRow self2 sc1 plan now)

/-- What a run of `sent_cold` answers. -/
inductive SentColdRun (self : conn.Conn B E) (plan : output.Plan)
    (prevMax endSeq now : U64) : conn.Conn B E → Prop
  /-- `COLD_IW` is set and `COLD_TX` is clear: update limited-transmit and `iw_sent` only. -/
  | iw_only {limSent : U64} {limCred : U8}
      (limited_run : SentColdLimitedRun self plan prevMax (limSent, limCred))
      (iw_active : (self.incarnation.cold_mask &&& conn.COLD_IW) ≠ 0#u8)
      (tx_clear : (self.incarnation.cold_mask &&& conn.COLD_TX) = 0#u8) :
      SentColdRun self plan prevMax endSeq now
        (sentColdBaseRow self limSent limCred (sentColdIwSent self plan prevMax endSeq))
  /-- `COLD_IW` and `COLD_TX` are both set: update `iw_sent`, then run the `COLD_TX` tail. -/
  | iw_and_tx {limSent : U64} {limCred : U8} {out : conn.Conn B E}
      (limited_run : SentColdLimitedRun self plan prevMax (limSent, limCred))
      (iw_active : (self.incarnation.cold_mask &&& conn.COLD_IW) ≠ 0#u8)
      (tx_active : (self.incarnation.cold_mask &&& conn.COLD_TX) ≠ 0#u8)
      (tx_run : SentColdTxRun iR iM eR eM
        (sentColdBaseRow self limSent limCred (sentColdIwSent self plan prevMax endSeq))
        plan prevMax endSeq now out) :
      SentColdRun self plan prevMax endSeq now out
  /-- `COLD_IW` is clear: run the `COLD_TX` tail without updating `iw_sent`. -/
  | no_iw {limSent : U64} {limCred : U8} {out : conn.Conn B E}
      (limited_run : SentColdLimitedRun self plan prevMax (limSent, limCred))
      (iw_clear : (self.incarnation.cold_mask &&& conn.COLD_IW) = 0#u8)
      (tx_run : SentColdTxRun iR iM eR eM
        (sentColdBaseRow self limSent limCred self.incarnation.send_cold.iw_sent)
        plan prevMax endSeq now out) :
      SentColdRun self plan prevMax endSeq now out

/-- `SentColdLimitedRun` is deterministic. -/
theorem SentColdLimitedRun.det {self : conn.Conn B E} {plan : output.Plan} {prevMax : U64}
    {r1 r2 : U64 × U8}
    (h1 : SentColdLimitedRun self plan prevMax r1)
    (h2 : SentColdLimitedRun self plan prevMax r2) : r1 = r2 := by
  match h1, h2 with
  | .taken (sub0_ok := hs1) (credit_ok := hc1) ..,
    .taken (sub0_ok := hs2) (credit_ok := hc2) .. =>
    rw [hs1, Result.ok.injEq] at hs2; subst hs2
    rw [hc1, Result.ok.injEq] at hc2; subst hc2
    rfl
  | .taken (sub0_ok := hs1) (guard := hg) ..,
    .kept (sub0_ok := hs2) (no_guard := hng) ..
  | .kept (sub0_ok := hs2) (no_guard := hng) ..,
    .taken (sub0_ok := hs1) (guard := hg) .. =>
    rw [hs1, Result.ok.injEq] at hs2; subst hs2
    rw [hg] at hng; cases hng
  | .kept .., .kept .. => rfl

/-- `SentColdZwpRun` is deterministic. -/
theorem SentColdZwpRun.det {row0 : conn.Conn B E} {plan : output.Plan}
    {prevMax endSeq now : U64} {r1 r2 : conn.Conn B E}
    (h1 : SentColdZwpRun iR iM eR eM row0 plan prevMax endSeq now r1)
    (h2 : SentColdZwpRun iR iM eR eM row0 plan prevMax endSeq now r2) : r1 = r2 := by
  match h1, h2 with
  | .probe (zwp_ok := hz1) .., .probe (zwp_ok := hz2) .. =>
    rw [hz1, Result.ok.injEq] at hz2; exact hz2
  | .probe (zero_win := hz) .., .open_win (pos_win := hp)
  | .open_win (pos_win := hp), .probe (zero_win := hz) .. =>
    exact absurd hz hp
  | .open_win .., .open_win .. => rfl

/-- `SentColdEcnRun` is deterministic. -/
theorem SentColdEcnRun.det {self1 : conn.Conn B E} {plan : output.Plan} {prevMax : U64}
    {r1 r2 : conn.Conn B E}
    (h1 : SentColdEcnRun iR iM eR eM self1 plan prevMax r1)
    (h2 : SentColdEcnRun iR iM eR eM self1 plan prevMax r2) : r1 = r2 := by
  match h1, h2 with
  | .clear_cwr (refresh_ok := hr1) .., .clear_cwr (refresh_ok := hr2) .. =>
    rw [hr1, Result.ok.injEq] at hr2; exact hr2
  | .clear_cwr (guard := hg) .., .keep (no_guard := hng)
  | .keep (no_guard := hng), .clear_cwr (guard := hg) .. =>
    rw [hg] at hng; cases hng
  | .keep .., .keep .. => rfl

/-- `SentColdTimeoutRun` is deterministic. -/
theorem SentColdTimeoutRun.det {self2 : conn.Conn B E} {plan : output.Plan}
    {prevMax endSeq : U64} {r1 r2 : conn.SendCold}
    (h1 : SentColdTimeoutRun self2 plan prevMax endSeq r1)
    (h2 : SentColdTimeoutRun self2 plan prevMax endSeq r2) : r1 = r2 := by
  match h1, h2 with
  | .advance (limit_ok := hl1) (seg_end_ok := hs1) (new_end_ok := hn1) ..,
    .advance (limit_ok := hl2) (seg_end_ok := hs2) (new_end_ok := hn2) .. =>
    rw [hl1, Result.ok.injEq] at hl2; subst hl2
    rw [hs1, Result.ok.injEq] at hs2; subst hs2
    rw [hn1, Result.ok.injEq] at hn2; subst hn2
    rfl
  | .advance (limit_ok := hl1) (in_span := hin) ..,
    .past_limit (limit_ok := hl2) (beyond := hbey) ..
  | .past_limit (limit_ok := hl2) (beyond := hbey) ..,
    .advance (limit_ok := hl1) (in_span := hin) .. =>
    rw [hl1, Result.ok.injEq] at hl2; subst hl2
    exact absurd hin hbey
  | .advance (guard := hg) .., .inactive (no_guard := hng)
  | .inactive (no_guard := hng), .advance (guard := hg) .. =>
    rw [hg] at hng; cases hng
  | .past_limit .., .inactive ..
  | .inactive .., .past_limit ..
  | .past_limit .., .past_limit ..
  | .inactive .., .inactive .. => rfl

/-- `SentColdRoundRun` is deterministic. -/
theorem SentColdRoundRun.det {self2 : conn.Conn B E} {sc : conn.SendCold}
    {plan : output.Plan} {endSeq now : U64} {r1 r2 : conn.SendCold}
    (h1 : SentColdRoundRun self2 sc plan endSeq now r1)
    (h2 : SentColdRoundRun self2 sc plan endSeq now r2) : r1 = r2 := by
  match h1, h2 with
  | .fast (round_ok := hr1) .., .fast (round_ok := hr2) .. =>
    rw [hr1, Result.ok.injEq] at hr2; exact hr2
  | .fast (fast_rec := hrec) (has_new := hnew) .., .skip (no_round := hno)
  | .skip (no_round := hno), .fast (fast_rec := hrec) (has_new := hnew) .. =>
    simp [sentColdIsFast, hrec, hnew] at hno
  | .skip .., .skip .. => rfl

private abbrev sentColdTxBody (row0 : conn.Conn B E) (plan : output.Plan)
    (prevMax endSeq now : U64) : Result (conn.Conn B E) := do
  let self1 ←
    if row0.incarnation.send.window = 0#u64
    then output.Conn.sent_zwp iR iM eR eM row0 plan prevMax endSeq now
    else ok row0
  let (e, b) ←
    match self1.incarnation.agreed.ecn with
    | .Off => ok (conn.Ecn.Off, false)
    | .On => ok (conn.Ecn.On, true)
  let i6 ← lift (plan.flags &&& arrive.SYN)
  let i7 ← lift (core.num.U64.saturating_add plan.seq plan.text)
  let self2 ←
    if ((((self1.incarnation.ecn.cwr_owed && b) && (i6 = 0#u8)) &&
        (plan.text > 0#u64)) && (i7 > prevMax)) &&
        (self1.incarnation.send.window > 0#u64)
    then
      conn.Conn.refresh_cold_mask iR iM eR eM
        { self1 with incarnation := { self1.incarnation with
            agreed := { self1.incarnation.agreed with ecn := e },
            ecn := { self1.incarnation.ecn with cwr_owed := false } } }
    else
      ok { self1 with incarnation := { self1.incarnation with
          agreed := { self1.incarnation.agreed with ecn := e } } }
  let (r, b1) ←
    match self2.incarnation.congestion.recovery with
    | .None => ok (congestion.Recovery.None, false)
    | .Fast => ok (congestion.Recovery.Fast, false)
    | .Timeout => ok (congestion.Recovery.Timeout, true)
  let i8 ← lift (plan.flags &&& arrive.SYN)
  let sc ←
    if ((b1 && (plan.seq < prevMax)) && (endSeq > plan.seq)) &&
        (((self2.incarnation.send.window > 0#u64) || (i8 != 0#u8)) ||
        (self2.incarnation.send.una = self2.incarnation.send.iss))
    then
      do
      let i9 ← seq.max64 self2.incarnation.send.una self2.incarnation.send_cold.timer_resent_end
      let i10 ←
        if plan.seq <= i9
        then
          do
          let i11 ← seq.min64 endSeq prevMax
          seq.max64 self2.incarnation.send_cold.timer_resent_end i11
        else ok self2.incarnation.send_cold.timer_resent_end
      ok { self2.incarnation.send_cold with timer_resent_end := i10 }
    else ok self2.incarnation.send_cold
  let b2 ←
    match r with
    | .None => ok false
    | .Fast => ok true
    | .Timeout => ok false
  let sc1 ←
    if b2 && (endSeq > plan.seq)
    then output.round_sent sc self2.incarnation.rtt self2.incarnation.min_rtt_sample plan.seq now
    else ok sc
  let b3 ←
    match r with
    | .None => ok false
    | .Fast => ok true
    | .Timeout => ok false
  let i9 ←
    if (((sc1.prev_loss_end != 0#u64) && (¬ b3)) &&
        (self2.incarnation.send.una = sc1.prev_loss_start)) &&
        (self2.incarnation.send.max > sc1.prev_loss_end)
    then ok self2.incarnation.send.max
    else ok sc1.prev_loss_end
  let (s, b4) ←
    match self2.incarnation.agreed.stamps with
    | .Off => ok (conn.Stamps.Off, false)
    | .On => ok (conn.Stamps.On, true)
  if b4 && (plan.text > 0#u64)
  then
    let delta ← lift (UScalar.cast .U32 plan.text)
    if now > sc1.ts_bytes_at
    then
      ok { self2 with incarnation := { self2.incarnation with
          agreed := { self2.incarnation.agreed with stamps := s },
          congestion := { self2.incarnation.congestion with recovery := r },
          send_cold := { sc1 with prev_loss_end := i9, ts_bytes_at := now, ts_bytes := delta } } }
    else
      let i10 ← lift (core.num.U32.saturating_add sc1.ts_bytes delta)
      ok { self2 with incarnation := { self2.incarnation with
          agreed := { self2.incarnation.agreed with stamps := s },
          congestion := { self2.incarnation.congestion with recovery := r },
          send_cold := { sc1 with prev_loss_end := i9, ts_bytes := i10 } } }
  else
    ok { self2 with incarnation := { self2.incarnation with
        agreed := { self2.incarnation.agreed with stamps := s },
        congestion := { self2.incarnation.congestion with recovery := r },
        send_cold := { sc1 with prev_loss_end := i9 } } }

private abbrev sentColdBody (self : conn.Conn B E) (plan : output.Plan)
    (prevMax endSeq now : U64) : Result (conn.Conn B E) := do
  let creditRoom ← seq.sub0 prevMax self.incarnation.send.una
  let (limSent, limCred) ←
    if sentColdLimitedGuard self plan prevMax creditRoom then
      let credit' ← self.incarnation.send_cold.limited_credit - 1#u8
      let sent' ← lift (core.num.U64.saturating_add self.incarnation.send_cold.limited_sent plan.text)
      ok (sent', credit')
    else
      ok (self.incarnation.send_cold.limited_sent, self.incarnation.send_cold.limited_credit)
  let iwMask ← lift (self.incarnation.cold_mask &&& conn.COLD_IW)
  if iwMask != 0#u8 then
    let iwSent ←
      if (plan.text > 0#u64) && (endSeq > prevMax) then
        ok (core.num.U64.saturating_add self.incarnation.send_cold.iw_sent 1#u64)
      else ok self.incarnation.send_cold.iw_sent
    let txMask ← lift (self.incarnation.cold_mask &&& conn.COLD_TX)
    let row0 := sentColdBaseRow self limSent limCred iwSent
    if txMask = 0#u8 then ok row0
    else sentColdTxBody iR iM eR eM row0 plan prevMax endSeq now
  else
    sentColdTxBody iR iM eR eM
      (sentColdBaseRow self limSent limCred self.incarnation.send_cold.iw_sent)
      plan prevMax endSeq now

private theorem sent_cold_body_eq (self : conn.Conn B E) (plan : output.Plan)
    (prevMax endSeq now : U64) :
    output.Conn.sent_cold iR iM eR eM self plan prevMax endSeq now =
      sentColdBody iR iM eR eM self plan prevMax endSeq now := by
  unfold output.Conn.sent_cold sentColdBody sentColdTxBody sentColdLimitedGuard sentColdBaseRow
  rfl

private theorem iw_step_eq (self : conn.Conn B E) (plan : output.Plan) (prevMax endSeq : U64) :
    (if (plan.text > 0#u64) && (endSeq > prevMax) then
      ok (core.num.U64.saturating_add self.incarnation.send_cold.iw_sent 1#u64)
    else ok self.incarnation.send_cold.iw_sent) =
    ok (sentColdIwSent self plan prevMax endSeq) := by
  unfold sentColdIwSent
  split <;> rfl

private theorem ecn_step_eq (c : conn.Conn B E) :
    (match c.incarnation.agreed.ecn with
      | .Off => ok (conn.Ecn.Off, false)
      | .On => ok (conn.Ecn.On, true)) =
      ok (c.incarnation.agreed.ecn, sentColdEcnOn c.incarnation.agreed.ecn) := by
  unfold sentColdEcnOn
  cases c.incarnation.agreed.ecn <;> rfl

private theorem with_agreed_ecn_cwr_eq (c : conn.Conn B E) :
    { c with incarnation := { c.incarnation with
        agreed := { c.incarnation.agreed with ecn := c.incarnation.agreed.ecn },
        ecn := { c.incarnation.ecn with cwr_owed := false } } } =
      { c with incarnation := { c.incarnation with
          ecn := { c.incarnation.ecn with cwr_owed := false } } } :=
  rfl

private theorem with_agreed_ecn_eq (c : conn.Conn B E) :
    { c with incarnation := { c.incarnation with
        agreed := { c.incarnation.agreed with ecn := c.incarnation.agreed.ecn } } } = c :=
  rfl

private theorem recovery_timeout_step_eq (c : conn.Conn B E) :
    (match c.incarnation.congestion.recovery with
      | .None => ok (congestion.Recovery.None, false)
      | .Fast => ok (congestion.Recovery.Fast, false)
      | .Timeout => ok (congestion.Recovery.Timeout, true)) =
      ok (c.incarnation.congestion.recovery, sentColdIsTimeout c.incarnation.congestion.recovery) := by
  unfold sentColdIsTimeout
  cases c.incarnation.congestion.recovery <;> rfl

private theorem recovery_fast_step_eq (r : congestion.Recovery) :
    (match r with
      | .None => ok false
      | .Fast => ok true
      | .Timeout => ok false) = ok (sentColdIsFast r) := by
  unfold sentColdIsFast
  cases r <;> rfl

private theorem stamps_step_eq (c : conn.Conn B E) :
    (match c.incarnation.agreed.stamps with
      | .Off => ok (conn.Stamps.Off, false)
      | .On => ok (conn.Stamps.On, true)) =
      ok (c.incarnation.agreed.stamps, sentColdStampsOn c.incarnation.agreed.stamps) := by
  unfold sentColdStampsOn
  cases c.incarnation.agreed.stamps <;> rfl

private theorem final_step_eq (self2 : conn.Conn B E) (sc1 : conn.SendCold)
    (plan : output.Plan) (now : U64) :
    (do
      let i9 ←
        if (((sc1.prev_loss_end != 0#u64) &&
            (¬ sentColdIsFast self2.incarnation.congestion.recovery)) &&
            (self2.incarnation.send.una = sc1.prev_loss_start)) &&
            (self2.incarnation.send.max > sc1.prev_loss_end)
        then ok self2.incarnation.send.max
        else ok sc1.prev_loss_end
      let (s, b4) ←
        match self2.incarnation.agreed.stamps with
        | .Off => ok (conn.Stamps.Off, false)
        | .On => ok (conn.Stamps.On, true)
      if b4 && (plan.text > 0#u64) then
        if now > sc1.ts_bytes_at then
          ok { self2 with incarnation := { self2.incarnation with
              agreed := { self2.incarnation.agreed with stamps := s },
              congestion := { self2.incarnation.congestion with
                recovery := self2.incarnation.congestion.recovery },
              send_cold := { sc1 with
                prev_loss_end := i9, ts_bytes_at := now,
                ts_bytes := UScalar.cast .U32 plan.text } } }
        else
          ok { self2 with incarnation := { self2.incarnation with
              agreed := { self2.incarnation.agreed with stamps := s },
              congestion := { self2.incarnation.congestion with
                recovery := self2.incarnation.congestion.recovery },
              send_cold := { sc1 with
                prev_loss_end := i9,
                ts_bytes := core.num.U32.saturating_add sc1.ts_bytes
                  (UScalar.cast .U32 plan.text) } } }
      else
        ok { self2 with incarnation := { self2.incarnation with
            agreed := { self2.incarnation.agreed with stamps := s },
            congestion := { self2.incarnation.congestion with
              recovery := self2.incarnation.congestion.recovery },
            send_cold := { sc1 with prev_loss_end := i9 } } }) =
      ok (sentColdFinalRow self2 sc1 plan now) := by
  have hp : (if (((sc1.prev_loss_end != 0#u64) &&
        (¬ sentColdIsFast self2.incarnation.congestion.recovery)) &&
        (self2.incarnation.send.una = sc1.prev_loss_start)) &&
        (self2.incarnation.send.max > sc1.prev_loss_end)
      then ok self2.incarnation.send.max
      else ok sc1.prev_loss_end) = ok (sentColdPrevLossEnd self2 sc1) := by
    unfold sentColdPrevLossEnd
    split <;> rfl
  rw [hp, bind_ok, stamps_step_eq, bind_ok]
  simp only [uncurry_apply_pair]
  unfold sentColdFinalRow sentColdFinalCold
  cases sentColdStampsOn self2.incarnation.agreed.stamps && decide (plan.text > 0#u64) with
  | true =>
    simp only [↓reduceIte]
    by_cases hn : now > sc1.ts_bytes_at <;> simp only [hn, ↓reduceIte]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]

private theorem limited_to_run {self : conn.Conn B E} {plan : output.Plan}
    {prevMax creditRoom limSent : U64} {limCred : U8}
    (hsub : seq.sub0 prevMax self.incarnation.send.una = ok creditRoom)
    (hlim : (if sentColdLimitedGuard self plan prevMax creditRoom then do
        let credit' ← self.incarnation.send_cold.limited_credit - 1#u8
        let sent' ← lift (core.num.U64.saturating_add self.incarnation.send_cold.limited_sent plan.text)
        ok (sent', credit')
      else ok (self.incarnation.send_cold.limited_sent, self.incarnation.send_cold.limited_credit)) =
      ok (limSent, limCred)) :
    SentColdLimitedRun self plan prevMax (limSent, limCred) := by
  cases hg : sentColdLimitedGuard self plan prevMax creditRoom with
  | true =>
    simp only [hg, ↓reduceIte] at hlim
    obtain ⟨credit', hcred, hrest⟩ := Library.bind_ok_inv hlim
    simp only [lift, bind_ok, Result.ok.injEq] at hrest
    rw [← hrest]
    exact .taken hsub hg hcred
  | false =>
    simp only [hg, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at hlim
    rw [← hlim]
    exact .kept hsub hg

private theorem limited_of_run {self : conn.Conn B E} {plan : output.Plan}
    {prevMax limSent : U64} {limCred : U8}
    (run : SentColdLimitedRun self plan prevMax (limSent, limCred)) :
    ∃ creditRoom, seq.sub0 prevMax self.incarnation.send.una = ok creditRoom ∧
      (if sentColdLimitedGuard self plan prevMax creditRoom then do
        let credit' ← self.incarnation.send_cold.limited_credit - 1#u8
        let sent' ← lift (core.num.U64.saturating_add self.incarnation.send_cold.limited_sent plan.text)
        ok (sent', credit')
      else ok (self.incarnation.send_cold.limited_sent, self.incarnation.send_cold.limited_credit)) =
        ok (limSent, limCred) := by
  match run with
  | .taken (sub0_ok := hsub) (guard := hg) (credit_ok := hcred) =>
    refine ⟨_, hsub, ?_⟩
    simp only [hg, ↓reduceIte, hcred, bind_ok, lift]
  | .kept (sub0_ok := hsub) (no_guard := hg) =>
    refine ⟨_, hsub, ?_⟩
    simp only [hg, Bool.false_eq_true, ↓reduceIte]

private theorem zwp_of_run {row0 self1 : conn.Conn B E} {plan : output.Plan}
    {prevMax endSeq now : U64}
    (run : SentColdZwpRun iR iM eR eM row0 plan prevMax endSeq now self1) :
    (if row0.incarnation.send.window = 0#u64
      then output.Conn.sent_zwp iR iM eR eM row0 plan prevMax endSeq now
      else ok row0) = ok self1 := by
  match run with
  | .probe (zero_win := hw) (zwp_ok := hok) =>
    simp only [hw, ↓reduceIte, hok]
  | .open_win (pos_win := hw) =>
    simp only [hw, ↓reduceIte]

private theorem ecn_of_run {self1 self2 : conn.Conn B E} {plan : output.Plan} {prevMax : U64}
    (run : SentColdEcnRun iR iM eR eM self1 plan prevMax self2) :
    (if ((((self1.incarnation.ecn.cwr_owed && sentColdEcnOn self1.incarnation.agreed.ecn) &&
          ((plan.flags &&& arrive.SYN) = 0#u8)) && (plan.text > 0#u64)) &&
          (core.num.U64.saturating_add plan.seq plan.text > prevMax)) &&
          (self1.incarnation.send.window > 0#u64)
      then
        conn.Conn.refresh_cold_mask iR iM eR eM
          { self1 with incarnation := { self1.incarnation with
              agreed := { self1.incarnation.agreed with ecn := self1.incarnation.agreed.ecn },
              ecn := { self1.incarnation.ecn with cwr_owed := false } } }
      else
        ok { self1 with incarnation := { self1.incarnation with
            agreed := { self1.incarnation.agreed with ecn := self1.incarnation.agreed.ecn } } }) =
      ok self2 := by
  match run with
  | .clear_cwr (guard := hg) (refresh_ok := hok) =>
    unfold sentColdCwrGuard at hg
    simp only [hg, ↓reduceIte]
    rw [with_agreed_ecn_cwr_eq]
    exact hok
  | .keep (no_guard := hg) =>
    unfold sentColdCwrGuard at hg
    rw [with_agreed_ecn_eq]
    simp only [hg, Bool.false_eq_true, ↓reduceIte]

private theorem timeout_of_run {self2 : conn.Conn B E} {plan : output.Plan}
    {prevMax endSeq : U64} {sc : conn.SendCold}
    (run : SentColdTimeoutRun self2 plan prevMax endSeq sc) :
    (if ((sentColdIsTimeout self2.incarnation.congestion.recovery && (plan.seq < prevMax)) &&
          (endSeq > plan.seq)) &&
          (((self2.incarnation.send.window > 0#u64) || ((plan.flags &&& arrive.SYN) != 0#u8)) ||
          (self2.incarnation.send.una = self2.incarnation.send.iss))
      then do
        let i9 ← seq.max64 self2.incarnation.send.una self2.incarnation.send_cold.timer_resent_end
        let i10 ←
          if plan.seq <= i9 then do
            let i11 ← seq.min64 endSeq prevMax
            seq.max64 self2.incarnation.send_cold.timer_resent_end i11
          else ok self2.incarnation.send_cold.timer_resent_end
        ok { self2.incarnation.send_cold with timer_resent_end := i10 }
      else ok self2.incarnation.send_cold) = ok sc := by
  match run with
  | .advance (guard := hg) (limit_ok := hlim) (in_span := hin)
      (seg_end_ok := hseg) (new_end_ok := hnew) =>
    unfold sentColdTimeoutGuard at hg
    simp only [hg, ↓reduceIte, hlim, bind_ok, hin, hseg, hnew]
  | .past_limit (guard := hg) (limit_ok := hlim) (beyond := hbey) =>
    unfold sentColdTimeoutGuard at hg
    simp only [hg, ↓reduceIte, hlim, bind_ok, hbey]
  | .inactive (no_guard := hg) =>
    unfold sentColdTimeoutGuard at hg
    simp only [hg, Bool.false_eq_true, ↓reduceIte]

private theorem round_of_run {self2 : conn.Conn B E} {sc sc1 : conn.SendCold}
    {plan : output.Plan} {endSeq now : U64}
    (run : SentColdRoundRun self2 sc plan endSeq now sc1) :
    (if sentColdIsFast self2.incarnation.congestion.recovery && (endSeq > plan.seq)
      then output.round_sent sc self2.incarnation.rtt self2.incarnation.min_rtt_sample plan.seq now
      else ok sc) = ok sc1 := by
  match run with
  | .fast (fast_rec := hrec) (has_new := hnew) (round_ok := hok) =>
    have hcond : (sentColdIsFast self2.incarnation.congestion.recovery && (endSeq > plan.seq)) = true := by
      simp [sentColdIsFast, hrec, hnew]
    simp only [hcond, ↓reduceIte, hok]
  | .skip (no_round := hno) =>
    have hcond : (sentColdIsFast self2.incarnation.congestion.recovery && (endSeq > plan.seq)) = false := hno
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]

private theorem txBody_to_run {row0 : conn.Conn B E} {plan : output.Plan}
    {prevMax endSeq now : U64} {out : conn.Conn B E}
    (h : sentColdTxBody iR iM eR eM row0 plan prevMax endSeq now = ok out) :
    SentColdTxRun iR iM eR eM row0 plan prevMax endSeq now out := by
  dsimp only [sentColdTxBody] at h
  obtain ⟨self1, hself1, h⟩ := Library.bind_ok_inv h
  have zwpRun : SentColdZwpRun iR iM eR eM row0 plan prevMax endSeq now self1 := by
    by_cases hw : row0.incarnation.send.window = 0#u64
    · simp only [hw, ↓reduceIte] at hself1
      exact .probe hw hself1
    · simp only [hw, ↓reduceIte, Result.ok.injEq] at hself1
      rw [← hself1]
      exact .open_win hw
  rw [ecn_step_eq self1, bind_ok] at h
  simp only [uncurry_apply_pair, lift, bind_ok] at h
  obtain ⟨self2, hself2, h⟩ := Library.bind_ok_inv h
  have ecnRun : SentColdEcnRun iR iM eR eM self1 plan prevMax self2 := by
    cases hg : sentColdCwrGuard self1 plan prevMax with
    | true =>
      have hg' := hg
      unfold sentColdCwrGuard at hg'
      simp only [hg', ↓reduceIte] at hself2
      rw [with_agreed_ecn_cwr_eq] at hself2
      exact .clear_cwr hg hself2
    | false =>
      have hg' := hg
      unfold sentColdCwrGuard at hg'
      simp only [hg', Bool.false_eq_true, ↓reduceIte] at hself2
      rw [with_agreed_ecn_eq, Result.ok.injEq] at hself2
      rw [← hself2]
      exact .keep hg
  rw [recovery_timeout_step_eq self2, bind_ok] at h
  simp only [uncurry_apply_pair] at h
  obtain ⟨sc, hsc, h⟩ := Library.bind_ok_inv h
  have timeoutRun : SentColdTimeoutRun self2 plan prevMax endSeq sc := by
    cases hg : sentColdTimeoutGuard self2 plan prevMax endSeq with
    | false =>
      have hg' := hg
      unfold sentColdTimeoutGuard at hg'
      simp only [hg', Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at hsc
      rw [← hsc]
      exact .inactive hg
    | true =>
      have hg' := hg
      unfold sentColdTimeoutGuard at hg'
      simp only [hg', ↓reduceIte] at hsc
      obtain ⟨trackLimit, hlim, hsc⟩ := Library.bind_ok_inv hsc
      by_cases hin : plan.seq ≤ trackLimit
      · simp only [hin, ↓reduceIte] at hsc
        obtain ⟨newEnd, hnew, hsc⟩ := Library.bind_ok_inv hsc
        obtain ⟨segEnd, hseg, hnew⟩ := Library.bind_ok_inv hnew
        have hsc_eq := Library.ok_inj hsc
        rw [← hsc_eq]
        exact .advance hg hlim hin hseg hnew
      · simp only [hin, ↓reduceIte, bind_ok, Result.ok.injEq] at hsc
        rw [← hsc]
        exact .past_limit hg hlim hin
  rw [recovery_fast_step_eq self2.incarnation.congestion.recovery, bind_ok] at h
  obtain ⟨sc1, hsc1, h⟩ := Library.bind_ok_inv h
  have roundRun : SentColdRoundRun self2 sc plan endSeq now sc1 := by
    cases hf : sentColdIsFast self2.incarnation.congestion.recovery && decide (endSeq > plan.seq) with
    | true =>
      simp only [hf, ↓reduceIte] at hsc1
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
      obtain ⟨hfast, hnew⟩ := hf
      have hrec : self2.incarnation.congestion.recovery = .Fast := by
        generalize self2.incarnation.congestion.recovery = r at hfast ⊢
        cases r with
        | None => simp [sentColdIsFast] at hfast
        | Fast => rfl
        | Timeout => simp [sentColdIsFast] at hfast
      exact .fast hrec hnew hsc1
    | false =>
      simp only [hf, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at hsc1
      rw [← hsc1]
      exact .skip hf
  rw [bind_ok, final_step_eq self2 sc1 plan now, Result.ok.injEq] at h
  rw [← h]
  exact .mk zwpRun ecnRun timeoutRun roundRun

private theorem txBody_of_run {row0 : conn.Conn B E} {plan : output.Plan}
    {prevMax endSeq now : U64} {out : conn.Conn B E}
    (run : SentColdTxRun iR iM eR eM row0 plan prevMax endSeq now out) :
    sentColdTxBody iR iM eR eM row0 plan prevMax endSeq now = ok out := by
  match run with
  | .mk (self1 := self1) (self2 := self2) (sc := sc) (sc1 := sc1)
      (zwp_run := hzwp) (ecn_run := hecn) (timeout_run := hto) (round_run := hrnd) =>
    dsimp only [sentColdTxBody]
    rw [zwp_of_run iR iM eR eM hzwp, bind_ok]
    rw [ecn_step_eq self1, bind_ok]
    simp only [uncurry_apply_pair, lift, bind_ok]
    rw [ecn_of_run iR iM eR eM hecn, bind_ok]
    rw [recovery_timeout_step_eq self2, bind_ok]
    simp only [uncurry_apply_pair]
    rw [timeout_of_run hto, bind_ok]
    rw [recovery_fast_step_eq self2.incarnation.congestion.recovery, bind_ok]
    rw [round_of_run hrnd, bind_ok]
    rw [bind_ok]
    exact final_step_eq self2 sc1 plan now

/-- `SentColdTxRun` is deterministic. -/
theorem SentColdTxRun.det {row0 : conn.Conn B E} {plan : output.Plan}
    {prevMax endSeq now : U64} {r1 r2 : conn.Conn B E}
    (h1 : SentColdTxRun iR iM eR eM row0 plan prevMax endSeq now r1)
    (h2 : SentColdTxRun iR iM eR eM row0 plan prevMax endSeq now r2) : r1 = r2 := by
  have e1 := txBody_of_run iR iM eR eM h1
  have e2 := txBody_of_run iR iM eR eM h2
  rw [e1, Result.ok.injEq] at e2
  exact e2

theorem sent_cold_to_run {self : conn.Conn B E} {plan : output.Plan}
    {prevMax endSeq now : U64} {out : conn.Conn B E}
    (h : output.Conn.sent_cold iR iM eR eM self plan prevMax endSeq now = ok out) :
    SentColdRun iR iM eR eM self plan prevMax endSeq now out := by
  rw [sent_cold_body_eq] at h
  dsimp only [sentColdBody] at h
  obtain ⟨creditRoom, hsub, h1⟩ := Library.bind_ok_inv h
  obtain ⟨⟨limSent, limCred⟩, hlim, h2⟩ := Library.bind_ok_inv h1
  have limRun := limited_to_run hsub hlim
  simp only [uncurry_apply_pair, lift, bind_ok] at h2
  cases hiw : (self.incarnation.cold_mask &&& conn.COLD_IW) != 0#u8 with
  | true =>
    simp only [hiw, ↓reduceIte] at h2
    have hiw_ne : (self.incarnation.cold_mask &&& conn.COLD_IW) ≠ 0#u8 := by
      simpa using hiw
    rw [iw_step_eq self plan prevMax endSeq, bind_ok] at h2
    by_cases htx : (self.incarnation.cold_mask &&& conn.COLD_TX) = 0#u8
    · simp only [htx, ↓reduceIte, Result.ok.injEq] at h2
      rw [← h2]
      exact .iw_only limRun hiw_ne htx
    · simp only [htx, ↓reduceIte] at h2
      exact .iw_and_tx limRun hiw_ne htx (txBody_to_run iR iM eR eM h2)
  | false =>
    simp only [hiw, Bool.false_eq_true, ↓reduceIte] at h2
    have hiw_eq : (self.incarnation.cold_mask &&& conn.COLD_IW) = 0#u8 := by
      simpa using hiw
    exact .no_iw limRun hiw_eq (txBody_to_run iR iM eR eM h2)

theorem sent_cold_of_run {self : conn.Conn B E} {plan : output.Plan}
    {prevMax endSeq now : U64} {out : conn.Conn B E}
    (run : SentColdRun iR iM eR eM self plan prevMax endSeq now out) :
    output.Conn.sent_cold iR iM eR eM self plan prevMax endSeq now = ok out := by
  rw [sent_cold_body_eq]
  dsimp only [sentColdBody]
  match run with
  | .iw_only (limSent := limSent) (limCred := limCred)
      (limited_run := hlim) (iw_active := hiw) (tx_clear := htx) =>
    obtain ⟨creditRoom, hsub, hlim_eq⟩ := limited_of_run hlim
    have hiw' : ((self.incarnation.cold_mask &&& conn.COLD_IW) != 0#u8) = true := by
      simp [hiw]
    rw [hsub, bind_ok, hlim_eq, bind_ok]
    simp only [uncurry_apply_pair, lift, bind_ok, hiw', ↓reduceIte]
    rw [iw_step_eq self plan prevMax endSeq, bind_ok]
    simp only [htx, ↓reduceIte]
  | .iw_and_tx (limSent := limSent) (limCred := limCred)
      (limited_run := hlim) (iw_active := hiw) (tx_active := htx) (tx_run := htxRun) =>
    obtain ⟨creditRoom, hsub, hlim_eq⟩ := limited_of_run hlim
    have hiw' : ((self.incarnation.cold_mask &&& conn.COLD_IW) != 0#u8) = true := by
      simp [hiw]
    rw [hsub, bind_ok, hlim_eq, bind_ok]
    simp only [uncurry_apply_pair, lift, bind_ok, hiw', ↓reduceIte]
    rw [iw_step_eq self plan prevMax endSeq, bind_ok]
    simp only [htx, ↓reduceIte]
    exact txBody_of_run iR iM eR eM htxRun
  | .no_iw (limSent := limSent) (limCred := limCred)
      (limited_run := hlim) (iw_clear := hiw) (tx_run := htxRun) =>
    obtain ⟨creditRoom, hsub, hlim_eq⟩ := limited_of_run hlim
    have hiw' : ((self.incarnation.cold_mask &&& conn.COLD_IW) != 0#u8) = false := by
      simp [hiw]
    rw [hsub, bind_ok, hlim_eq, bind_ok]
    simp only [uncurry_apply_pair, lift, bind_ok, hiw', Bool.false_eq_true, ↓reduceIte]
    exact txBody_of_run iR iM eR eM htxRun

/-- The effect lemma of `sent_cold`, the only proof that unfolds it. -/
theorem sent_cold_effect (self : conn.Conn B E) (plan : output.Plan)
    (prevMax endSeq now : U64) (out : conn.Conn B E) :
    output.Conn.sent_cold iR iM eR eM self plan prevMax endSeq now = ok out ↔
      SentColdRun iR iM eR eM self plan prevMax endSeq now out :=
  ⟨sent_cold_to_run iR iM eR eM, sent_cold_of_run iR iM eR eM⟩

/-- `SentColdRun` is deterministic. -/
theorem SentColdRun.det {self : conn.Conn B E} {plan : output.Plan}
    {prevMax endSeq now : U64} {r1 r2 : conn.Conn B E}
    (h1 : SentColdRun iR iM eR eM self plan prevMax endSeq now r1)
    (h2 : SentColdRun iR iM eR eM self plan prevMax endSeq now r2) : r1 = r2 := by
  have e1 := sent_cold_of_run iR iM eR eM h1
  have e2 := sent_cold_of_run iR iM eR eM h2
  rw [e1, Result.ok.injEq] at e2
  exact e2

end TcpEffect
