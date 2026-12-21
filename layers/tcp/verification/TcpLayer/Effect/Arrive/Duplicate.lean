import FictionetLayerTcp
import Library
import TcpLayer.Effect.Seq.Min64

/-! # `Conn::duplicate`, the one place proofs read it

`arrive.Conn.duplicate self window eceBlock newSack` handles an ACK that did not
advance `SND.UNA`:

1. When already in `Fast` recovery, `ep_round_check` runs with `covered := false`
   (`DuplicateEpCheck`).
2. When no receive ACK window is recorded yet or `window` differs from
   `last_rx_ack_window` (`window_update`), duplicate-ACK counting is skipped and
   `sack_recovery` runs if `self` was in `Fast` recovery with `Sack` repair.
3. Otherwise (`duplicate`), on a matching receive ACK window:
   - Computes `flight` and, on a third duplicate ACK outside `Fast` recovery,
     subtracts `limited_sent` (`DuplicateLossFlight`).
   - Runs `congestion.duplicate_ack` (Reno) or `congestion.cubic_duplicate_ack`
     (Cubic) (`DuplicateCc`), then caps `cwnd` and `ssthresh` at the prior
     values on `self1` when `eceBlock` is set (`duplicateCapCongestion`).
   - Updates Limited Transmit credit (`DuplicateLimited`): ends credit when
     `duplicate_acks ≥ 3`; otherwise grants one credit and sets `COLD_LIMITED`
     when eligible, or keeps or clears credit.
   - When congestion control requests `Resend.First` (`DuplicateResend`), clears
     Limited Transmit, records `loss_flight` and zeros `sack_resent`, runs
     `init_recovery_budget` and `cap_successive_loss` when entering recovery,
     optionally caps `cwnd` for `eceBlock`, sets `resend := First`, clears
     `karn.active`, sets `ecn.cwr_owed` and `reduced_until` when ECN is agreed,
     sets `rxt := una`, and refreshes the cold mask.
   - Runs `sack_recovery` when the resulting row is in `Fast` recovery with
     `Sack` repair (`DuplicateSackTail`).

`duplicate_effect` states a run as `DuplicateRun`. This is the only file that
unfolds `arrive.Conn.duplicate`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Library (bind_ok_inv bind_pair_ok_inv bind_triple_ok_inv ok_inj ok_pair_inj)

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- Initial round check: in Fast recovery, `ep_round_check` runs with
`covered := false`; otherwise `self` is kept unchanged. -/
inductive DuplicateEpCheck (self : conn.Conn B E) : conn.Conn B E → Prop
  /-- Already in Fast recovery: runs `ep_round_check` with `covered := false`. -/
  | fast {self1 : conn.Conn B E}
      (fast : self.incarnation.congestion.recovery = congestion.Recovery.Fast)
      (ep_ok : arrive.Conn.ep_round_check iR iM eR eM self false = ok self1) :
      DuplicateEpCheck self self1
  /-- Not in Fast recovery: keeps `self`. -/
  | not_fast
      (not_fast : self.incarnation.congestion.recovery ≠ congestion.Recovery.Fast) :
      DuplicateEpCheck self self

/-- Loss flight passed to duplicate-ACK congestion control: on a third duplicate
ACK outside Fast recovery, `limited_sent` is subtracted from `flight`. -/
inductive DuplicateLossFlight (self1 : conn.Conn B E) (flight : U64) : U64 → Prop
  /-- Third duplicate ACK outside Fast recovery: `seq.sub0 flight limited_sent`. -/
  | third {lossFlight : U64}
      (not_fast : self1.incarnation.congestion.recovery ≠ congestion.Recovery.Fast)
      (two_dups : self1.incarnation.congestion.duplicate_acks = 2#u64)
      (sub_ok : seq.sub0 flight self1.incarnation.send_cold.limited_sent = ok lossFlight) :
      DuplicateLossFlight self1 flight lossFlight
  /-- Otherwise `flight` is used unchanged. -/
  | plain
      (not_third : self1.incarnation.congestion.recovery = congestion.Recovery.Fast ∨
        self1.incarnation.congestion.duplicate_acks ≠ 2#u64) :
      DuplicateLossFlight self1 flight flight

/-- Congestion-control duplicate-ACK step: Reno uses `congestion.duplicate_ack`,
while Cubic uses `congestion.cubic_duplicate_ack`. -/
inductive DuplicateCc (self1 : conn.Conn B E) (lossFlight : U64) :
    congestion.Congestion → conn.Cc → conn.Resend → Prop
  /-- Reno duplicate-ACK update. -/
  | reno {c : congestion.Congestion} {resend : conn.Resend}
      (alg : self1.settings.algorithm = congestion.Algorithm.Reno)
      (dup_ok : congestion.duplicate_ack self1.incarnation.congestion lossFlight
        self1.incarnation.send.una self1.incarnation.send.max = ok (c, resend)) :
      DuplicateCc self1 lossFlight c self1.incarnation.cc resend
  /-- Cubic duplicate-ACK update. -/
  | cubic {c : congestion.Congestion} {cb : congestion.Cubic} {resend : conn.Resend}
      (alg : self1.settings.algorithm = congestion.Algorithm.Cubic)
      (dup_ok : congestion.cubic_duplicate_ack self1.incarnation.congestion
        self1.incarnation.cc.cubic lossFlight self1.incarnation.send.una
        self1.incarnation.send.max = ok (c, cb, resend)) :
      DuplicateCc self1 lossFlight c { cubic := cb } resend

/-- Congestion state after optional ECE capping of `cwnd` and `ssthresh` to the
pre-duplicate values on `self1`. -/
def duplicateCapCongestion (self1 : conn.Conn B E) (eceBlock : Bool)
    (c : congestion.Congestion) : congestion.Congestion :=
  if eceBlock then
    { c with
      cwnd := lesser c.cwnd self1.incarnation.congestion.cwnd,
      ssthresh := lesser c.ssthresh self1.incarnation.congestion.ssthresh }
  else c

/-- `limited_credit` when Limited Transmit does not grant a new credit:
preserved when SACK is off or `newSack` is set, otherwise cleared to `0`. -/
def duplicateKeptCredit (self1 : conn.Conn B E) (newSack : Bool) : U8 :=
  if (match self1.incarnation.agreed.sack with | .Off => true | .On => false) || newSack then
    self1.incarnation.send_cold.limited_credit
  else 0#u8

/-- Condition under which Limited Transmit grants one credit before fast
retransmit. -/
def DuplicateLimitedGrantCond (self1 : conn.Conn B E) (eceBlock newSack : Bool)
    (c2 : congestion.Congestion) (unsent : U64) : Prop :=
  self1.incarnation.congestion.recovery ≠ congestion.Recovery.Fast ∧
  eceBlock = false ∧
  0#u64 < c2.duplicate_acks ∧
  (self1.incarnation.agreed.sack = conn.Sack.Off ∨ newSack = true) ∧
  self1.incarnation.send_cold.limited_credit < 2#u8 ∧
  0#u64 < unsent

/-- Connection when Limited Transmit grants one credit: sets `COLD_LIMITED` in
`cold_mask`, updates `congestion` and `cc`, and sets `limited_credit`. -/
def duplicateGrantRow (self1 : conn.Conn B E) (c2 : congestion.Congestion)
    (cc : conn.Cc) (credit : U8) : conn.Conn B E :=
  { self1 with
    incarnation :=
      { self1.incarnation with
        cold_mask := self1.incarnation.cold_mask ||| conn.COLD_LIMITED,
        congestion := c2,
        send_cold := { self1.incarnation.send_cold with limited_credit := credit },
        cc := cc } }

/-- Connection when Limited Transmit does not grant a credit: updates
`congestion`, `cc`, and `limited_credit`. -/
def duplicateKeptRow (self1 : conn.Conn B E) (newSack : Bool)
    (c2 : congestion.Congestion) (cc : conn.Cc) : conn.Conn B E :=
  { self1 with
    incarnation :=
      { self1.incarnation with
        congestion := c2,
        send_cold := { self1.incarnation.send_cold with
          limited_credit := duplicateKeptCredit self1 newSack },
        cc := cc } }

/-- Limited Transmit credit update after updating congestion state to `c2` and
`cc`. -/
inductive DuplicateLimited (self1 : conn.Conn B E) (eceBlock newSack : Bool)
    (c2 : congestion.Congestion) (cc : conn.Cc) : conn.Conn B E → Prop
  /-- Three or more duplicate ACKs: ends Limited Transmit credit. -/
  | end_credit {self2 : conn.Conn B E}
      (ge_three : 3#u64 ≤ c2.duplicate_acks)
      (end_ok : conn.Conn.end_limited_credit iR iM eR eM
        { self1 with incarnation := { self1.incarnation with congestion := c2, cc := cc } } =
          ok self2) :
      DuplicateLimited self1 eceBlock newSack c2 cc self2
  /-- Fewer than three duplicate ACKs and eligible for Limited Transmit: grants
  one credit and sets `COLD_LIMITED` in `cold_mask`. -/
  | grant {unsent : U64} {credit : U8}
      (lt_three : c2.duplicate_acks < 3#u64)
      (unsent_ok : conn.Conn.unsent iR iM eR eM
        { self1 with incarnation := { self1.incarnation with congestion := c2, cc := cc } } =
          ok unsent)
      (cond : DuplicateLimitedGrantCond self1 eceBlock newSack c2 unsent)
      (credit_ok : self1.incarnation.send_cold.limited_credit + 1#u8 = ok credit) :
      DuplicateLimited self1 eceBlock newSack c2 cc (duplicateGrantRow self1 c2 cc credit)
  /-- Fewer than three duplicate ACKs and not granting a credit: keeps or
  clears `limited_credit`. -/
  | no_grant {unsent : U64}
      (lt_three : c2.duplicate_acks < 3#u64)
      (unsent_ok : conn.Conn.unsent iR iM eR eM
        { self1 with incarnation := { self1.incarnation with congestion := c2, cc := cc } } =
          ok unsent)
      (not_cond : ¬ DuplicateLimitedGrantCond self1 eceBlock newSack c2 unsent) :
      DuplicateLimited self1 eceBlock newSack c2 cc (duplicateKeptRow self1 newSack c2 cc)

/-- Connection with `loss_flight` recorded and `sack_resent` zeroed upon fast
retransmit. -/
def duplicateLossFlightRow (self4 : conn.Conn B E) (flight : U64) : conn.Conn B E :=
  { self4 with
    incarnation :=
      { self4.incarnation with
        send_cold :=
          { self4.incarnation.send_cold with
            loss_flight := flight,
            sack_resent := 0#u64,
            sack_dups := 0#u8 } } }

/-- Recovery entry step on a fast retransmit: in Fast recovery, keeps the row;
outside Fast recovery, initializes the recovery budget and caps successive
loss. -/
inductive DuplicateRecoveryEntry (self1 self4 : conn.Conn B E) (flight : U64) :
    conn.Conn B E → Prop
  /-- Already in Fast recovery: skips budget initialization and successive-loss
  capping. -/
  | fast
      (was_fast : self1.incarnation.congestion.recovery = congestion.Recovery.Fast) :
      DuplicateRecoveryEntry self1 self4 flight (duplicateLossFlightRow self4 flight)
  /-- Entering recovery: runs `init_recovery_budget` and `cap_successive_loss`. -/
  | enter {self5 self6 : conn.Conn B E}
      (not_fast : self1.incarnation.congestion.recovery ≠ congestion.Recovery.Fast)
      (budget_ok : arrive.Conn.init_recovery_budget iR iM eR eM
        (duplicateLossFlightRow self4 flight) flight self1.incarnation.send.una
        self1.incarnation.send.max = ok self5)
      (cap_ok : arrive.Conn.cap_successive_loss iR iM eR eM self5
        self1.incarnation.send.una self1.incarnation.congestion.cwnd
        self1.incarnation.congestion.ssthresh = ok self6) :
      DuplicateRecoveryEntry self1 self4 flight self6

/-- Connection after capping `cwnd` at `ssthresh.saturating_add threeMss` on an
ECE-blocked fast retransmit. -/
def duplicateEceCwndRow (self6 : conn.Conn B E) (threeMss : U64) : conn.Conn B E :=
  { self6 with
    incarnation :=
      { self6.incarnation with
        congestion :=
          { self6.incarnation.congestion with
            cwnd := lesser self6.incarnation.congestion.cwnd
              (core.num.U64.saturating_add self6.incarnation.congestion.ssthresh threeMss) } } }

/-- Optional ECE `cwnd` cap on a fast retransmit: when `eceBlock` is true, caps
`cwnd` at `ssthresh.saturating_add (3 * mss)`. -/
inductive DuplicateEceCwnd (self6 : conn.Conn B E) (eceBlock : Bool) : conn.Conn B E → Prop
  /-- `eceBlock` is set: computes `3 * mss` and caps `cwnd`. -/
  | ece {threeMss : U64}
      (ece : eceBlock = true)
      (mul_ok : 3#u64 * self6.incarnation.congestion.mss = ok threeMss) :
      DuplicateEceCwnd self6 eceBlock (duplicateEceCwndRow self6 threeMss)
  /-- `eceBlock` is clear: leaves `self6` unchanged. -/
  | plain
      (no_ece : eceBlock = false) :
      DuplicateEceCwnd self6 eceBlock self6

/-- ECN state prepared before `refresh_cold_mask` on a fast retransmit. -/
def duplicateEcnState (self7 : conn.Conn B E) : conn.EcnState :=
  match self7.incarnation.agreed.ecn with
  | .Off => self7.incarnation.ecn
  | .On => { self7.incarnation.ecn with
      cwr_owed := true,
      reduced_until := self7.incarnation.send.max }

/-- Connection passed to `refresh_cold_mask` on a fast retransmit. -/
def duplicatePreRefresh (self1 self7 : conn.Conn B E) : conn.Conn B E :=
  { self7 with
    incarnation :=
      { self7.incarnation with
        resend := conn.Resend.First,
        karn := { self7.incarnation.karn with active := false },
        ecn := duplicateEcnState self7,
        send_cold := { self7.incarnation.send_cold with
          rxt := self1.incarnation.send.una } } }

/-- Fast-retransmit step after updating Limited Transmit credit. -/
inductive DuplicateResend (self1 self2 : conn.Conn B E) (flight : U64) (eceBlock : Bool)
    (resend : conn.Resend) : conn.Conn B E → Prop
  /-- Fast retransmit (`resend = First`): clears Limited Transmit, sets
  `loss_flight`/`sack_resent`, initializes recovery budget and caps successive
  loss when entering recovery, applies optional ECE `cwnd` cap, records ECN CWR
  if agreed, marks `resend := First`, `karn.active := false`, `rxt := una`, and
  refreshes the cold mask. -/
  | first {self4 self6 self7 self3 : conn.Conn B E}
      (is_first : resend = conn.Resend.First)
      (clear_ok : conn.Conn.clear_limited_transmit iR iM eR eM self2 = ok self4)
      (entry : DuplicateRecoveryEntry iR iM eR eM self1 self4 flight self6)
      (ece_cwnd : DuplicateEceCwnd self6 eceBlock self7)
      (refresh_ok : conn.Conn.refresh_cold_mask iR iM eR eM
        (duplicatePreRefresh self1 self7) = ok self3) :
      DuplicateResend self1 self2 flight eceBlock resend self3
  /-- Not a fast retransmit (`No` or `Lost`): keeps `self2`. -/
  | keep
      (not_first : resend ≠ conn.Resend.First) :
      DuplicateResend self1 self2 flight eceBlock resend self2

/-- Tail SACK recovery check: runs `arrive.Conn.sack_recovery` when `rec` is
`Fast` and `row` uses `Sack` repair; otherwise keeps `row`. -/
inductive DuplicateSackTail (rec : congestion.Recovery) (row : conn.Conn B E) :
    conn.Conn B E → Prop
  /-- In Fast recovery with SACK repair: runs `sack_recovery`. -/
  | sack {out : conn.Conn B E}
      (fast : rec = congestion.Recovery.Fast)
      (repair : row.incarnation.congestion.repair = congestion.Repair.Sack)
      (sack_ok : arrive.Conn.sack_recovery iR iM eR eM row = ok out) :
      DuplicateSackTail rec row out
  /-- Not in Fast recovery or Partial repair: keeps `row`. -/
  | keep
      (skip : rec ≠ congestion.Recovery.Fast ∨
        row.incarnation.congestion.repair ≠ congestion.Repair.Sack) :
      DuplicateSackTail rec row row

/-- What a run of `arrive.Conn.duplicate` produces. -/
inductive DuplicateRun (self : conn.Conn B E) (window : U16) (eceBlock newSack : Bool) :
    conn.Conn B E → Prop
  /-- Window update (no stored receive ACK window or window changed): skips
  duplicate-ACK counting and runs SACK recovery if in Fast recovery with SACK
  repair. -/
  | window_update {self1 out : conn.Conn B E}
      (ep : DuplicateEpCheck iR iM eR eM self self1)
      (window_changed : self1.incarnation.has_rx_ack_window = false ∨
        self1.incarnation.last_rx_ack_window ≠ window)
      (tail : DuplicateSackTail iR iM eR eM self.incarnation.congestion.recovery self1 out) :
      DuplicateRun self window eceBlock newSack out
  /-- Pure duplicate ACK (matching stored receive ACK window): updates
  congestion control, Limited Transmit credit, optional fast retransmit, and
  tail SACK recovery. -/
  | duplicate {flight lossFlight : U64} {c : congestion.Congestion} {cc : conn.Cc}
      {resend : conn.Resend} {self1 self2 self3 out : conn.Conn B E}
      (ep : DuplicateEpCheck iR iM eR eM self self1)
      (has_window : self1.incarnation.has_rx_ack_window = true)
      (same_window : self1.incarnation.last_rx_ack_window = window)
      (flight_ok : congestion.flight self1.incarnation.send.una self1.incarnation.send.max =
        ok flight)
      (loss_flight : DuplicateLossFlight self1 flight lossFlight)
      (cc_step : DuplicateCc self1 lossFlight c cc resend)
      (limited : DuplicateLimited iR iM eR eM self1 eceBlock newSack
        (duplicateCapCongestion self1 eceBlock c) cc self2)
      (resend_step : DuplicateResend iR iM eR eM self1 self2 flight eceBlock resend self3)
      (tail : DuplicateSackTail iR iM eR eM self3.incarnation.congestion.recovery self3 out) :
      DuplicateRun self window eceBlock newSack out

private def recoveryFastFlag : congestion.Recovery → Bool
  | .Fast => true
  | _ => false

private def repairSackFlag : congestion.Repair → Bool
  | .Sack => true
  | .Partial => false

private def sackOffFlag : conn.Sack → Bool
  | .Off => true
  | .On => false

private def resendFirstFlag : conn.Resend → Bool
  | .First => true
  | _ => false

private theorem recoveryFastFlag_true_iff (r : congestion.Recovery) :
    recoveryFastFlag r = true ↔ r = congestion.Recovery.Fast := by cases r <;> simp [recoveryFastFlag]

private theorem recoveryFastFlag_false_iff (r : congestion.Recovery) :
    recoveryFastFlag r = false ↔ r ≠ congestion.Recovery.Fast := by cases r <;> simp [recoveryFastFlag]

private theorem repairSackFlag_true_iff (r : congestion.Repair) :
    repairSackFlag r = true ↔ r = congestion.Repair.Sack := by cases r <;> simp [repairSackFlag]

private theorem repairSackFlag_false_iff (r : congestion.Repair) :
    repairSackFlag r = false ↔ r ≠ congestion.Repair.Sack := by cases r <;> simp [repairSackFlag]

private theorem sackOffFlag_true_iff (s : conn.Sack) :
    sackOffFlag s = true ↔ s = conn.Sack.Off := by cases s <;> simp [sackOffFlag]

private theorem resendFirstFlag_true_iff (r : conn.Resend) :
    resendFirstFlag r = true ↔ r = conn.Resend.First := by cases r <;> simp [resendFirstFlag]

private def duplicateLimitedFlag (self1 : conn.Conn B E) (eceBlock newSack : Bool)
    (c2 : congestion.Congestion) (unsent : U64) : Bool :=
  (((((¬ recoveryFastFlag self1.incarnation.congestion.recovery) && (¬ eceBlock)) &&
    (c2.duplicate_acks > 0#u64)) &&
    (sackOffFlag self1.incarnation.agreed.sack || newSack)) &&
    (self1.incarnation.send_cold.limited_credit < 2#u8)) &&
    (unsent > 0#u64)

private theorem duplicateLimitedFlag_iff (self1 : conn.Conn B E) (eceBlock newSack : Bool)
    (c2 : congestion.Congestion) (unsent : U64) :
    duplicateLimitedFlag self1 eceBlock newSack c2 unsent = true ↔
      DuplicateLimitedGrantCond self1 eceBlock newSack c2 unsent := by
  unfold duplicateLimitedFlag DuplicateLimitedGrantCond
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true,
    recoveryFastFlag_false_iff, sackOffFlag_true_iff, gt_iff_lt, and_assoc]

private def epCheckBody (self : conn.Conn B E) : Result (conn.Conn B E) :=
  if recoveryFastFlag self.incarnation.congestion.recovery then
    arrive.Conn.ep_round_check iR iM eR eM self false
  else ok self

private def sackTailBody (rec : congestion.Recovery) (row : conn.Conn B E) :
    Result (conn.Conn B E) :=
  if recoveryFastFlag rec && repairSackFlag row.incarnation.congestion.repair then
    arrive.Conn.sack_recovery iR iM eR eM row
  else ok row

private def lossFlightBody (self1 : conn.Conn B E) (flight : U64) : Result U64 :=
  if (¬ recoveryFastFlag self1.incarnation.congestion.recovery) &&
    (self1.incarnation.congestion.duplicate_acks = 2#u64)
  then seq.sub0 flight self1.incarnation.send_cold.limited_sent
  else ok flight

private def ccBody (self1 : conn.Conn B E) (lossFlight : U64) :
    Result (congestion.Congestion × conn.Cc × conn.Resend) :=
  match self1.settings.algorithm with
  | congestion.Algorithm.Reno => do
    let (c2, r2) ←
      congestion.duplicate_ack self1.incarnation.congestion lossFlight
        self1.incarnation.send.una self1.incarnation.send.max
    ok (c2, self1.incarnation.cc, r2)
  | congestion.Algorithm.Cubic => do
    let (c2, cb, r2) ←
      congestion.cubic_duplicate_ack self1.incarnation.congestion
        self1.incarnation.cc.cubic lossFlight self1.incarnation.send.una
        self1.incarnation.send.max
    ok (c2, ({ cubic := cb } : conn.Cc), r2)

private def limitedBody (self1 : conn.Conn B E) (eceBlock newSack : Bool)
    (c2 : congestion.Congestion) (cc : conn.Cc) : Result (conn.Conn B E) :=
  if c2.duplicate_acks >= 3#u64 then
    conn.Conn.end_limited_credit iR iM eR eM
      { self1 with incarnation := { self1.incarnation with congestion := c2, cc := cc } }
  else do
    let unsent ← conn.Conn.unsent iR iM eR eM
      { self1 with incarnation := { self1.incarnation with congestion := c2, cc := cc } }
    if duplicateLimitedFlag self1 eceBlock newSack c2 unsent then do
      let credit ← self1.incarnation.send_cold.limited_credit + 1#u8
      ok (duplicateGrantRow self1 c2 cc credit)
    else ok (duplicateKeptRow self1 newSack c2 cc)

private def eceCwndBody (self6 : conn.Conn B E) (eceBlock : Bool) : Result (conn.Conn B E) :=
  if eceBlock then do
    let threeMss ← 3#u64 * self6.incarnation.congestion.mss
    ok (duplicateEceCwndRow self6 threeMss)
  else ok self6

private def recoveryEntryBody (self1 self4 : conn.Conn B E) (flight : U64) :
    Result (conn.Conn B E) :=
  if recoveryFastFlag self1.incarnation.congestion.recovery then
    ok (duplicateLossFlightRow self4 flight)
  else do
    let self5 ← arrive.Conn.init_recovery_budget iR iM eR eM
      (duplicateLossFlightRow self4 flight) flight self1.incarnation.send.una
      self1.incarnation.send.max
    arrive.Conn.cap_successive_loss iR iM eR eM self5 self1.incarnation.send.una
      self1.incarnation.congestion.cwnd self1.incarnation.congestion.ssthresh

private def resendBody (self1 self2 : conn.Conn B E) (flight : U64) (eceBlock : Bool)
    (resend : conn.Resend) : Result (conn.Conn B E) :=
  if resendFirstFlag resend then do
    let self4 ← conn.Conn.clear_limited_transmit iR iM eR eM self2
    let self6 ← recoveryEntryBody iR iM eR eM self1 self4 flight
    let self7 ← eceCwndBody self6 eceBlock
    conn.Conn.refresh_cold_mask iR iM eR eM (duplicatePreRefresh self1 self7)
  else ok self2

private def body (self : conn.Conn B E) (window : U16) (eceBlock newSack : Bool) :
    Result (conn.Conn B E) := do
  let self1 ← epCheckBody iR iM eR eM self
  if (¬ self1.incarnation.has_rx_ack_window) ||
      (self1.incarnation.last_rx_ack_window != window) then
    sackTailBody iR iM eR eM self.incarnation.congestion.recovery self1
  else do
    let flight ← congestion.flight self1.incarnation.send.una self1.incarnation.send.max
    let lossFlight ← lossFlightBody self1 flight
    let (c, cc, resend) ← ccBody self1 lossFlight
    let c2 := duplicateCapCongestion self1 eceBlock c
    let self2 ← limitedBody iR iM eR eM self1 eceBlock newSack c2 cc
    let self3 ← resendBody iR iM eR eM self1 self2 flight eceBlock resend
    sackTailBody iR iM eR eM self3.incarnation.congestion.recovery self3

private theorem duplicateCapCongestion_step (self1 : conn.Conn B E) (eceBlock : Bool)
    (c : congestion.Congestion) :
    (if eceBlock then do
      let i ← seq.min64 c.cwnd self1.incarnation.congestion.cwnd
      let i1 ← seq.min64 c.ssthresh self1.incarnation.congestion.ssthresh
      ok { c with cwnd := i, ssthresh := i1 }
    else ok c) = ok (duplicateCapCongestion self1 eceBlock c) := by
  unfold duplicateCapCongestion
  cases eceBlock <;> simp only [min64_eq, bind_ok, Bool.false_eq_true, ↓reduceIte]

private theorem loss_flight_bind_eq (self1 : conn.Conn B E) (flight : U64)
    (k : conn.SendCold × U64 → Result (conn.Conn B E)) :
    Std.bind
      (if (¬ recoveryFastFlag self1.incarnation.congestion.recovery) &&
          (self1.incarnation.congestion.duplicate_acks = 2#u64) then
        Std.bind (seq.sub0 flight self1.incarnation.send_cold.limited_sent) fun lf1 =>
          ok (self1.incarnation.send_cold, lf1)
      else
        ok (self1.incarnation.send_cold, flight))
      k =
    Std.bind (lossFlightBody self1 flight) fun lf =>
      k (self1.incarnation.send_cold, lf) := by
  unfold lossFlightBody
  by_cases hcond : ((¬ recoveryFastFlag self1.incarnation.congestion.recovery) &&
      (self1.incarnation.congestion.duplicate_acks = 2#u64)) = true
  · simp only [hcond, ↓reduceIte, Std.bind_assoc, bind_ok]
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte, bind_ok]

private theorem eceCwndBody_step (self6 : conn.Conn B E) (eceBlock : Bool) :
    (if eceBlock then do
      let i ← 3#u64 * self6.incarnation.congestion.mss
      let i1 ← lift (core.num.U64.saturating_add self6.incarnation.congestion.ssthresh i)
      let i2 ← seq.min64 self6.incarnation.congestion.cwnd i1
      ok
        { self6 with
          incarnation :=
            { self6.incarnation with
              congestion := { self6.incarnation.congestion with cwnd := i2 } } }
    else ok self6) = eceCwndBody self6 eceBlock := by
  unfold eceCwndBody duplicateEceCwndRow
  cases eceBlock
  · rfl
  · simp only [↓reduceIte, lift, min64_eq, bind_ok]

private theorem duplicateEcn_step (self1 self7 : conn.Conn B E) :
    (do
      let (e, b1) ←
        match self7.incarnation.agreed.ecn with
        | conn.Ecn.Off => ok (conn.Ecn.Off, false)
        | conn.Ecn.On => ok (conn.Ecn.On, true)
      let (s, es) ←
        if b1 then
          ok (self7.incarnation.send,
            { self7.incarnation.ecn with
              cwr_owed := true, reduced_until := self7.incarnation.send.max })
        else ok (self7.incarnation.send, self7.incarnation.ecn)
      conn.Conn.refresh_cold_mask iR iM eR eM
        { self7 with
          incarnation :=
            { self7.incarnation with
              resend := conn.Resend.First,
              agreed := { self7.incarnation.agreed with ecn := e },
              send := s,
              karn := { self7.incarnation.karn with active := false },
              ecn := es,
              send_cold :=
                { self7.incarnation.send_cold with
                  rxt := self1.incarnation.send.una } } }) =
    conn.Conn.refresh_cold_mask iR iM eR eM (duplicatePreRefresh self1 self7) := by
  unfold duplicatePreRefresh duplicateEcnState
  cases he : self7.incarnation.agreed.ecn with
  | Off =>
    have ha : { self7.incarnation.agreed with ecn := conn.Ecn.Off } =
        self7.incarnation.agreed := by
      rw [← he]
    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, ha]
  | On =>
    have ha : { self7.incarnation.agreed with ecn := conn.Ecn.On } =
        self7.incarnation.agreed := by
      rw [← he]
    simp only [bind_ok, uncurry_apply_pair, ↓reduceIte, ha]

private theorem duplicate_body (self : conn.Conn B E) (window : U16)
    (eceBlock newSack : Bool) :
    arrive.Conn.duplicate iR iM eR eM self window eceBlock newSack =
      body iR iM eR eM self window eceBlock newSack := by
  unfold arrive.Conn.duplicate body
  refine (congrArg (fun m => Std.bind m _)
    (?_ : _ = ok (self.incarnation.congestion.recovery,
      recoveryFastFlag self.incarnation.congestion.recovery))).trans ?_
  · cases self.incarnation.congestion.recovery <;> rfl
  simp only [bind_ok, uncurry_apply_pair]
  refine congrArg (fun k => Std.bind (epCheckBody iR iM eR eM self) k)
    (funext fun self1 => ?_)
  by_cases hwin :
      ((¬ self1.incarnation.has_rx_ack_window) ||
        (self1.incarnation.last_rx_ack_window != window)) = true
  · simp only [hwin, ↓reduceIte]
    refine (congrArg (fun m => Std.bind m _)
      (?_ : _ = ok (self1.incarnation.congestion.repair,
        repairSackFlag self1.incarnation.congestion.repair))).trans ?_
    · cases self1.incarnation.congestion.repair <;> rfl
    simp only [bind_ok, uncurry_apply_pair]
    rfl
  · simp only [hwin, Bool.false_eq_true, ↓reduceIte]
    refine congrArg
      (fun k => Std.bind (congestion.flight self1.incarnation.send.una self1.incarnation.send.max)
        k)
      (funext fun flight => ?_)
    refine (congrArg (fun m => Std.bind m _)
      (?_ : _ = ok (self1.incarnation.congestion.recovery,
        recoveryFastFlag self1.incarnation.congestion.recovery))).trans ?_
    · cases self1.incarnation.congestion.recovery <;> rfl
    simp only [bind_ok, uncurry_apply_pair]
    rw [loss_flight_bind_eq]
    refine congrArg (fun k => Std.bind (lossFlightBody self1 flight) k)
      (funext fun lossFlight => ?_)
    simp only [uncurry_apply_pair]
    refine (congrArg (fun m => Std.bind m _)
      (?_ : _ = ccBody self1 lossFlight)).trans ?_
    · unfold ccBody
      cases self1.settings.algorithm <;> rfl
    refine congrArg (fun k => Std.bind (ccBody self1 lossFlight) k) (funext fun p => ?_)
    rcases p with ⟨c, cc, resend⟩
    simp only [uncurry_apply_pair]
    refine (congrArg (fun m => Std.bind m _)
      (duplicateCapCongestion_step self1 eceBlock c)).trans ?_
    rw [bind_ok]
    refine (congrArg (fun m => Std.bind m _)
      (?_ : _ = limitedBody iR iM eR eM self1 eceBlock newSack
        (duplicateCapCongestion self1 eceBlock c) cc)).trans ?_
    · unfold limitedBody duplicateLimitedFlag duplicateGrantRow duplicateKeptRow duplicateKeptCredit
      by_cases hge : (duplicateCapCongestion self1 eceBlock c).duplicate_acks >= 3#u64
      · simp only [hge, ↓reduceIte]
      · simp only [hge, ↓reduceIte]
        refine (congrArg (fun m => Std.bind m _)
          (?_ : _ = ok (self1.incarnation.agreed.sack,
            sackOffFlag self1.incarnation.agreed.sack))).trans ?_
        · cases self1.incarnation.agreed.sack <;> rfl
        simp only [bind_ok, uncurry_apply_pair]
        refine congrArg (fun k => Std.bind (conn.Conn.unsent iR iM eR eM
          { self1 with incarnation := { self1.incarnation with
            congestion := duplicateCapCongestion self1 eceBlock c, cc := cc } }) k)
          (funext fun unsent => ?_)
        by_cases hcond :
            ((((((¬ recoveryFastFlag self1.incarnation.congestion.recovery) && (¬ eceBlock)) &&
              ((duplicateCapCongestion self1 eceBlock c).duplicate_acks > 0#u64)) &&
              (sackOffFlag self1.incarnation.agreed.sack || newSack)) &&
              (self1.incarnation.send_cold.limited_credit < 2#u8)) &&
              (unsent > 0#u64)) = true
        · have h_ag : { self1.incarnation.agreed with sack := self1.incarnation.agreed.sack } =
              self1.incarnation.agreed := rfl
          simp only [hcond, ↓reduceIte, lift, Std.bind_assoc, bind_ok, uncurry_apply_pair, h_ag]
        · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
          cases hsack : self1.incarnation.agreed.sack with
          | Off =>
            have ha : { self1.incarnation.agreed with sack := conn.Sack.Off } =
                self1.incarnation.agreed := by rw [← hsack]
            simp only [bind_ok, Bool.true_or, ↓reduceIte, uncurry_apply_pair, ha]
          | On =>
            have ha : { self1.incarnation.agreed with sack := conn.Sack.On } =
                self1.incarnation.agreed := by rw [← hsack]
            cases newSack with
            | false =>
              simp only [bind_ok, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
                uncurry_apply_pair, ha]
            | true =>
              simp only [bind_ok, Bool.false_or, ↓reduceIte, uncurry_apply_pair, ha]
    refine congrArg (fun k => Std.bind (limitedBody iR iM eR eM self1 eceBlock newSack
      (duplicateCapCongestion self1 eceBlock c) cc) k) (funext fun self2 => ?_)
    refine (congrArg (fun m => Std.bind m _)
      (?_ : _ = ok (resendFirstFlag resend))).trans ?_
    · cases resend <;> rfl
    rw [bind_ok]
    refine (congrArg (fun m => Std.bind m _)
      (?_ : _ = resendBody iR iM eR eM self1 self2 flight eceBlock resend)).trans ?_
    · unfold resendBody recoveryEntryBody
      by_cases hres : resendFirstFlag resend = true
      · simp only [hres, ↓reduceIte]
        refine congrArg (fun k => Std.bind (conn.Conn.clear_limited_transmit iR iM eR eM self2) k)
          (funext fun self4 => ?_)
        cases recoveryFastFlag self1.incarnation.congestion.recovery
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [Std.bind_assoc]
          refine congrArg (fun k => Std.bind (arrive.Conn.init_recovery_budget iR iM eR eM
            (duplicateLossFlightRow self4 flight) flight self1.incarnation.send.una
            self1.incarnation.send.max) k) (funext fun self5 => ?_)
          refine congrArg (fun k => Std.bind (arrive.Conn.cap_successive_loss iR iM eR eM self5
            self1.incarnation.send.una self1.incarnation.congestion.cwnd
            self1.incarnation.congestion.ssthresh) k) (funext fun self6 => ?_)
          refine (congrArg (fun m => Std.bind m _)
            (eceCwndBody_step self6 eceBlock)).trans ?_
          refine congrArg (fun k => Std.bind (eceCwndBody self6 eceBlock) k)
            (funext fun self7 => ?_)
          exact duplicateEcn_step iR iM eR eM self1 self7
        · simp only [↓reduceIte, bind_ok]
          refine (congrArg (fun m => Std.bind m _)
            (eceCwndBody_step (duplicateLossFlightRow self4 flight) eceBlock)).trans ?_
          refine congrArg
            (fun k => Std.bind (eceCwndBody (duplicateLossFlightRow self4 flight) eceBlock) k)
            (funext fun self7 => ?_)
          exact duplicateEcn_step iR iM eR eM self1 self7
      · simp only [hres, Bool.false_eq_true, ↓reduceIte]
    refine congrArg (fun k => Std.bind (resendBody iR iM eR eM self1 self2 flight eceBlock resend) k)
      (funext fun self3 => ?_)
    refine (congrArg (fun m => Std.bind m _)
      (?_ : _ = ok (self3.incarnation.congestion.recovery,
        recoveryFastFlag self3.incarnation.congestion.recovery))).trans ?_
    · cases self3.incarnation.congestion.recovery <;> rfl
    simp only [bind_ok, uncurry_apply_pair]
    refine (congrArg (fun m => Std.bind m _)
      (?_ : _ = ok (self3.incarnation.congestion.repair,
        repairSackFlag self3.incarnation.congestion.repair))).trans ?_
    · cases self3.incarnation.congestion.repair <;> rfl
    simp only [bind_ok, uncurry_apply_pair]
    rfl

private theorem epCheckBody_iff (self self1 : conn.Conn B E) :
    epCheckBody iR iM eR eM self = ok self1 ↔ DuplicateEpCheck iR iM eR eM self self1 := by
  unfold epCheckBody
  constructor
  · intro h
    cases hf : recoveryFastFlag self.incarnation.congestion.recovery
    · simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
      cases ok_inj h; exact .not_fast ((recoveryFastFlag_false_iff _).mp hf)
    · simp only [hf, ↓reduceIte] at h
      exact .fast ((recoveryFastFlag_true_iff _).mp hf) h
  · intro h
    cases h with
    | fast is_fast ep_ok =>
      simp only [(recoveryFastFlag_true_iff _).mpr is_fast, ↓reduceIte, ep_ok]
    | not_fast not_fast =>
      simp only [(recoveryFastFlag_false_iff _).mpr not_fast, Bool.false_eq_true, ↓reduceIte]

private theorem sackTailBody_iff (rec : congestion.Recovery) (row out : conn.Conn B E) :
    sackTailBody iR iM eR eM rec row = ok out ↔ DuplicateSackTail iR iM eR eM rec row out := by
  unfold sackTailBody
  constructor
  · intro h
    cases hf : recoveryFastFlag rec
    · simp only [hf, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
      cases ok_inj h; exact .keep (Or.inl ((recoveryFastFlag_false_iff _).mp hf))
    · cases hr : repairSackFlag row.incarnation.congestion.repair
      · simp only [hf, hr, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at h
        cases ok_inj h; exact .keep (Or.inr ((repairSackFlag_false_iff _).mp hr))
      · simp only [hf, hr, Bool.and_true, ↓reduceIte] at h
        exact .sack ((recoveryFastFlag_true_iff _).mp hf) ((repairSackFlag_true_iff _).mp hr) h
  · intro h
    cases h with
    | sack fast repair sack_ok =>
      simp only [(recoveryFastFlag_true_iff _).mpr fast, (repairSackFlag_true_iff _).mpr repair,
        Bool.and_true, ↓reduceIte, sack_ok]
    | keep skip =>
      have hcond : (recoveryFastFlag rec && repairSackFlag row.incarnation.congestion.repair) =
          false := by
        rw [Bool.eq_false_iff]
        intro hboth
        simp only [Bool.and_eq_true, recoveryFastFlag_true_iff, repairSackFlag_true_iff] at hboth
        obtain ⟨hf, hr⟩ := hboth
        rcases skip with hnf | hnr
        · exact hnf hf
        · exact hnr hr
      simp only [hcond, Bool.false_eq_true, ↓reduceIte]

private theorem lossFlightBody_iff (self1 : conn.Conn B E) (flight lossFlight : U64) :
    lossFlightBody self1 flight = ok lossFlight ↔ DuplicateLossFlight self1 flight lossFlight := by
  unfold lossFlightBody
  constructor
  · intro h
    cases hf : recoveryFastFlag self1.incarnation.congestion.recovery
    · by_cases h2 : self1.incarnation.congestion.duplicate_acks = 2#u64
      · simp only [hf, Bool.false_eq_true, not_false_eq_true, decide_true, h2, Bool.and_true,
          ↓reduceIte] at h
        exact .third ((recoveryFastFlag_false_iff _).mp hf) h2 h
      · simp only [hf, h2, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at h
        cases ok_inj h; exact .plain (Or.inr h2)
    · simp only [hf, not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte] at h
      cases ok_inj h; exact .plain (Or.inl ((recoveryFastFlag_true_iff _).mp hf))
  · intro h
    cases h with
    | third not_fast two_dups sub_ok =>
      simp only [(recoveryFastFlag_false_iff _).mpr not_fast, Bool.false_eq_true,
        not_false_eq_true, decide_true, two_dups, Bool.and_true, ↓reduceIte, sub_ok]
    | plain not_third =>
      have hcond : ((¬ recoveryFastFlag self1.incarnation.congestion.recovery) &&
          (self1.incarnation.congestion.duplicate_acks = 2#u64)) = false := by
        rw [Bool.eq_false_iff]
        intro hc
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true,
          recoveryFastFlag_false_iff] at hc
        obtain ⟨hnf, h2⟩ := hc
        rcases not_third with hf | hne
        · exact hnf hf
        · exact hne h2
      simp only [hcond, Bool.false_eq_true, ↓reduceIte]

private theorem ccBody_iff (self1 : conn.Conn B E) (lossFlight : U64)
    (c : congestion.Congestion) (cc : conn.Cc) (resend : conn.Resend) :
    ccBody self1 lossFlight = ok (c, cc, resend) ↔ DuplicateCc self1 lossFlight c cc resend := by
  unfold ccBody
  constructor
  · intro h
    cases halg : self1.settings.algorithm with
    | Reno =>
      simp only [halg] at h
      obtain ⟨c', r', hdup, h⟩ := bind_pair_ok_inv h
      have heq := ok_inj h; simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl, rfl⟩ := heq
      exact .reno halg hdup
    | Cubic =>
      simp only [halg] at h
      obtain ⟨c', cb, r', hdup, h⟩ := bind_triple_ok_inv h
      have heq := ok_inj h; simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl, rfl⟩ := heq
      exact .cubic halg hdup
  · intro h
    cases h with
    | reno alg dup_ok => simp only [alg, dup_ok, bind_ok, uncurry_apply_pair]
    | cubic alg dup_ok => simp only [alg, dup_ok, bind_ok, uncurry_apply_pair]

private theorem limitedBody_iff (self1 : conn.Conn B E) (eceBlock newSack : Bool)
    (c2 : congestion.Congestion) (cc : conn.Cc) (self2 : conn.Conn B E) :
    limitedBody iR iM eR eM self1 eceBlock newSack c2 cc = ok self2 ↔
      DuplicateLimited iR iM eR eM self1 eceBlock newSack c2 cc self2 := by
  unfold limitedBody
  constructor
  · intro h
    by_cases hge : c2.duplicate_acks >= 3#u64
    · simp only [hge, ↓reduceIte] at h; exact .end_credit hge h
    · simp only [hge, ↓reduceIte] at h
      have hlt : c2.duplicate_acks < 3#u64 := Nat.lt_of_not_le hge
      obtain ⟨unsent, hunsent, h⟩ := bind_ok_inv h
      by_cases hcond : duplicateLimitedFlag self1 eceBlock newSack c2 unsent = true
      · simp only [hcond, ↓reduceIte] at h
        obtain ⟨credit, hcredit, h⟩ := bind_ok_inv h
        cases ok_inj h
        exact .grant hlt hunsent ((duplicateLimitedFlag_iff _ _ _ _ _).mp hcond) hcredit
      · simp only [hcond] at h
        cases ok_inj h
        exact .no_grant hlt hunsent fun hc => hcond ((duplicateLimitedFlag_iff _ _ _ _ _).mpr hc)
  · intro h
    cases h with
    | end_credit ge_three end_ok => simp only [ge_three, ↓reduceIte, end_ok]
    | grant lt_three unsent_ok cond credit_ok =>
      have hnot : ¬ (c2.duplicate_acks >= 3#u64) := Nat.not_le_of_gt lt_three
      simp only [hnot, ↓reduceIte, unsent_ok, bind_ok,
        (duplicateLimitedFlag_iff _ _ _ _ _).mpr cond, credit_ok]
    | no_grant lt_three unsent_ok not_cond =>
      have hnot : ¬ (c2.duplicate_acks >= 3#u64) := Nat.not_le_of_gt lt_three
      have hcond : duplicateLimitedFlag self1 eceBlock newSack c2 _ = false :=
        Bool.eq_false_iff.mpr fun hc => not_cond ((duplicateLimitedFlag_iff _ _ _ _ _).mp hc)
      simp only [hnot, ↓reduceIte, unsent_ok, bind_ok, hcond, Bool.false_eq_true]

private theorem eceCwndBody_iff (self6 : conn.Conn B E) (eceBlock : Bool)
    (self7 : conn.Conn B E) :
    eceCwndBody self6 eceBlock = ok self7 ↔ DuplicateEceCwnd self6 eceBlock self7 := by
  unfold eceCwndBody
  constructor
  · intro h
    cases eceBlock with
    | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; cases ok_inj h; exact .plain rfl
    | true =>
      simp only [↓reduceIte] at h
      obtain ⟨threeMss, mul_ok, h⟩ := bind_ok_inv h
      cases ok_inj h; exact .ece rfl mul_ok
  · intro h
    cases h with
    | ece hece mul_ok => simp only [hece, ↓reduceIte, mul_ok, bind_ok]
    | plain no_ece => simp only [no_ece, Bool.false_eq_true, ↓reduceIte]

private theorem recoveryEntryBody_iff (self1 self4 : conn.Conn B E) (flight : U64)
    (self6 : conn.Conn B E) :
    recoveryEntryBody iR iM eR eM self1 self4 flight = ok self6 ↔
      DuplicateRecoveryEntry iR iM eR eM self1 self4 flight self6 := by
  unfold recoveryEntryBody
  constructor
  · intro h
    cases hfast : recoveryFastFlag self1.incarnation.congestion.recovery with
    | false =>
      simp only [hfast, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨self5, budget_ok, cap_ok⟩ := bind_ok_inv h
      exact .enter ((recoveryFastFlag_false_iff _).mp hfast) budget_ok cap_ok
    | true =>
      simp only [hfast, ↓reduceIte] at h
      cases ok_inj h; exact .fast ((recoveryFastFlag_true_iff _).mp hfast)
  · intro h
    cases h with
    | fast was_fast => simp only [(recoveryFastFlag_true_iff _).mpr was_fast, ↓reduceIte]
    | enter not_fast budget_ok cap_ok =>
      simp only [(recoveryFastFlag_false_iff _).mpr not_fast, Bool.false_eq_true, ↓reduceIte,
        budget_ok, bind_ok, cap_ok]

private theorem resendBody_iff (self1 self2 : conn.Conn B E) (flight : U64)
    (eceBlock : Bool) (resend : conn.Resend) (self3 : conn.Conn B E) :
    resendBody iR iM eR eM self1 self2 flight eceBlock resend = ok self3 ↔
      DuplicateResend iR iM eR eM self1 self2 flight eceBlock resend self3 := by
  unfold resendBody
  constructor
  · intro h
    cases hres : resendFirstFlag resend with
    | false =>
      simp only [hres, Bool.false_eq_true, ↓reduceIte] at h
      cases ok_inj h
      exact .keep fun eq => by rw [← resendFirstFlag_true_iff, hres] at eq; cases eq
    | true =>
      simp only [hres, ↓reduceIte] at h
      obtain ⟨self4, clear_ok, h⟩ := bind_ok_inv h
      obtain ⟨self6, hrec, h⟩ := bind_ok_inv h
      obtain ⟨self7, hece, href⟩ := bind_ok_inv h
      exact .first ((resendFirstFlag_true_iff _).mp hres) clear_ok
        ((recoveryEntryBody_iff iR iM eR eM self1 self4 flight self6).mp hrec)
        ((eceCwndBody_iff self6 eceBlock self7).mp hece) href
  · intro h
    cases h with
    | first is_first clear_ok entry ece_cwnd refresh_ok =>
      have hrec : recoveryEntryBody iR iM eR eM self1 _ flight = ok _ :=
        (recoveryEntryBody_iff iR iM eR eM _ _ _ _).mpr entry
      have hece : eceCwndBody _ eceBlock = ok _ := (eceCwndBody_iff _ _ _).mpr ece_cwnd
      simp only [(resendFirstFlag_true_iff _).mpr is_first, ↓reduceIte, clear_ok, bind_ok,
        hrec, hece, refresh_ok]
    | keep not_first =>
      have hres : resendFirstFlag resend = false := by
        cases hf : resendFirstFlag resend
        · rfl
        · exact absurd ((resendFirstFlag_true_iff _).mp hf) not_first
      simp only [hres, Bool.false_eq_true, ↓reduceIte]

theorem duplicate_to_run {self out : conn.Conn B E} {window : U16}
    {eceBlock newSack : Bool}
    (h : arrive.Conn.duplicate iR iM eR eM self window eceBlock newSack = ok out) :
    DuplicateRun iR iM eR eM self window eceBlock newSack out := by
  rw [duplicate_body] at h
  unfold body at h
  obtain ⟨self1, hep, h⟩ := bind_ok_inv h
  have ep := (epCheckBody_iff iR iM eR eM self self1).mp hep
  by_cases hwin :
      ((¬ self1.incarnation.has_rx_ack_window) ||
        (self1.incarnation.last_rx_ack_window != window)) = true
  · simp only [hwin, ↓reduceIte] at h
    have hwc : self1.incarnation.has_rx_ack_window = false ∨
        self1.incarnation.last_rx_ack_window ≠ window := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true, bne_iff_ne] at hwin
      exact hwin
    exact .window_update ep hwc ((sackTailBody_iff iR iM eR eM _ self1 out).mp h)
  · simp only [hwin] at h
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true, bne_iff_ne, not_or] at hwin
    obtain ⟨hnw, hnsame⟩ := hwin
    have has_win : self1.incarnation.has_rx_ack_window = true := by
      cases hw : self1.incarnation.has_rx_ack_window
      · exact absurd hw hnw
      · rfl
    have same_win : self1.incarnation.last_rx_ack_window = window := by
      by_cases heq : self1.incarnation.last_rx_ack_window = window
      · exact heq
      · exact absurd heq hnsame
    obtain ⟨flight, hflight, h⟩ := bind_ok_inv h
    obtain ⟨lossFlight, hlf, h⟩ := bind_ok_inv h
    obtain ⟨c, cc, resend, hcc, h⟩ := bind_triple_ok_inv h
    obtain ⟨self2, hlim, h⟩ := bind_ok_inv h
    obtain ⟨self3, hres, h⟩ := bind_ok_inv h
    exact .duplicate ep has_win same_win hflight
      ((lossFlightBody_iff self1 flight lossFlight).mp hlf)
      ((ccBody_iff self1 lossFlight c cc resend).mp hcc)
      ((limitedBody_iff iR iM eR eM self1 eceBlock newSack _ cc self2).mp hlim)
      ((resendBody_iff iR iM eR eM self1 self2 flight eceBlock resend self3).mp hres)
      ((sackTailBody_iff iR iM eR eM self3.incarnation.congestion.recovery self3 out).mp h)

theorem duplicate_of_run {self res : conn.Conn B E} {window : U16}
    {eceBlock newSack : Bool}
    (run : DuplicateRun iR iM eR eM self window eceBlock newSack res) :
    arrive.Conn.duplicate iR iM eR eM self window eceBlock newSack = ok res := by
  rw [duplicate_body]
  unfold body
  match run with
  | .window_update (self1 := self1) (ep := ep) (window_changed := window_changed) (tail := tail) =>
    have hep : epCheckBody iR iM eR eM self = ok self1 :=
      (epCheckBody_iff iR iM eR eM self self1).mpr ep
    have hwin :
        ((¬ self1.incarnation.has_rx_ack_window) ||
          (self1.incarnation.last_rx_ack_window != window)) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true, bne_iff_ne]
      exact window_changed
    have htail : sackTailBody iR iM eR eM self.incarnation.congestion.recovery self1 = ok res :=
      (sackTailBody_iff iR iM eR eM self.incarnation.congestion.recovery self1 res).mpr tail
    simp only [hep, bind_ok, hwin, ↓reduceIte, htail]
  | .duplicate (flight := flight) (lossFlight := lossFlight) (c := c) (cc := cc)
      (resend := resend) (self1 := self1) (self2 := self2) (self3 := self3)
      (ep := ep) (has_window := has_window) (same_window := same_window)
      (flight_ok := flight_ok) (loss_flight := loss_flight) (cc_step := cc_step)
      (limited := limited) (resend_step := resend_step) (tail := tail) =>
    have hep : epCheckBody iR iM eR eM self = ok self1 :=
      (epCheckBody_iff iR iM eR eM self self1).mpr ep
    have hwin :
        ((¬ self1.incarnation.has_rx_ack_window) ||
          (self1.incarnation.last_rx_ack_window != window)) = false := by
      rw [has_window, same_window, bne_self_eq_false]
      rfl
    have hlf : lossFlightBody self1 flight = ok lossFlight :=
      (lossFlightBody_iff self1 flight lossFlight).mpr loss_flight
    have hcc : ccBody self1 lossFlight = ok (c, cc, resend) :=
      (ccBody_iff self1 lossFlight c cc resend).mpr cc_step
    have hlim : limitedBody iR iM eR eM self1 eceBlock newSack
        (duplicateCapCongestion self1 eceBlock c) cc = ok self2 :=
      (limitedBody_iff iR iM eR eM self1 eceBlock newSack
        (duplicateCapCongestion self1 eceBlock c) cc self2).mpr limited
    have hres : resendBody iR iM eR eM self1 self2 flight eceBlock resend = ok self3 :=
      (resendBody_iff iR iM eR eM self1 self2 flight eceBlock resend self3).mpr resend_step
    have htail : sackTailBody iR iM eR eM self3.incarnation.congestion.recovery self3 = ok res :=
      (sackTailBody_iff iR iM eR eM self3.incarnation.congestion.recovery self3 res).mpr tail
    simp only [hep, bind_ok, hwin, Bool.false_eq_true, ↓reduceIte, flight_ok, hlf, hcc,
      uncurry_apply_pair, hlim, hres, htail]

/-- The effect lemma of `Conn::duplicate`. -/
theorem duplicate_effect (self : conn.Conn B E) (window : U16) (eceBlock newSack : Bool)
    (out : conn.Conn B E) :
    arrive.Conn.duplicate iR iM eR eM self window eceBlock newSack = ok out ↔
      DuplicateRun iR iM eR eM self window eceBlock newSack out :=
  ⟨duplicate_to_run iR iM eR eM, duplicate_of_run iR iM eR eM⟩

/-- Every run of `arrive.Conn.duplicate` yields the same connection. -/
theorem DuplicateRun.det {self r1 r2 : conn.Conn B E} {window : U16}
    {eceBlock newSack : Bool}
    (h1 : DuplicateRun iR iM eR eM self window eceBlock newSack r1)
    (h2 : DuplicateRun iR iM eR eM self window eceBlock newSack r2) : r1 = r2 :=
  ok_inj ((duplicate_of_run iR iM eR eM h1).symm.trans
    (duplicate_of_run iR iM eR eM h2))

/-- Every run of the congestion-control step yields the same outputs. -/
theorem DuplicateCc.det {self1 : conn.Conn B E} {lossFlight : U64}
    {c1 c2 : congestion.Congestion} {cc1 cc2 : conn.Cc} {r1 r2 : conn.Resend}
    (h1 : DuplicateCc self1 lossFlight c1 cc1 r1)
    (h2 : DuplicateCc self1 lossFlight c2 cc2 r2) :
    c1 = c2 ∧ cc1 = cc2 ∧ r1 = r2 := by
  have heq := ok_inj (((ccBody_iff self1 lossFlight c1 cc1 r1).mpr h1).symm.trans
    ((ccBody_iff self1 lossFlight c2 cc2 r2).mpr h2))
  simp only [Prod.mk.injEq] at heq
  exact heq

end TcpEffect
