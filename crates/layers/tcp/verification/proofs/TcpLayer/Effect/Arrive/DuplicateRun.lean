import FictionetLayerTcp
import Library
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Congestion.CutOnce

/-! # What a run of `Conn::duplicate` does, step by step

`DuplicateRun` is the whole run; the relations before it are its steps.
`TcpEffect.duplicate_effect` (`Duplicate.lean`) proves that the function does this. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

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
while Cubic uses `congestion.cubic_duplicate_ack`, with `W_max` and `cwnd_prior`
set once in a window of data (`cutOnce`). -/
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
      DuplicateCc self1 lossFlight c
        { cubic := Congestion.cutOnce self1.incarnation.cc.cubic cb
            self1.incarnation.congestion.cwnd
            (decide (self1.incarnation.send.una < self1.incarnation.ecn.reduced_until)) } resend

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

/-- An ACK of SND.UNA counts as a duplicate (RFC 5681 section 2): it carries no
text and no FIN, and its window is the one of the last ACK. -/
structure CountsDuplicate (row : conn.Conn B E) (seg : arrive.Seg) : Prop where
  no_text : seg.text = 0#usize
  no_fin : seg.flags &&& arrive.FIN = 0#u8
  heard : row.incarnation.has_rx_ack_window = true
  same_window : row.incarnation.last_rx_ack_window = seg.window

/-- What a run of `arrive.Conn.duplicate` produces. -/
inductive DuplicateRun (self : conn.Conn B E) (seg : arrive.Seg) (eceBlock newSack : Bool) :
    conn.Conn B E → Prop
  /-- The ACK is not counted: runs SACK recovery if in Fast recovery with SACK
  repair. -/
  | uncounted {self1 out : conn.Conn B E}
      (ep : DuplicateEpCheck iR iM eR eM self self1)
      (not_counted : ¬ CountsDuplicate self1 seg)
      (tail : DuplicateSackTail iR iM eR eM self.incarnation.congestion.recovery self1 out) :
      DuplicateRun self seg eceBlock newSack out
  /-- A counted duplicate ACK: updates
  congestion control, Limited Transmit credit, optional fast retransmit, and
  tail SACK recovery. -/
  | duplicate {flight lossFlight : U64} {c : congestion.Congestion} {cc : conn.Cc}
      {resend : conn.Resend} {self1 self2 self3 out : conn.Conn B E}
      (ep : DuplicateEpCheck iR iM eR eM self self1)
      (counts : CountsDuplicate self1 seg)
      (flight_ok : congestion.flight self1.incarnation.send.una self1.incarnation.send.max =
        ok flight)
      (loss_flight : DuplicateLossFlight self1 flight lossFlight)
      (cc_step : DuplicateCc self1 lossFlight c cc resend)
      (limited : DuplicateLimited iR iM eR eM self1 eceBlock newSack
        (duplicateCapCongestion self1 eceBlock c) cc self2)
      (resend_step : DuplicateResend iR iM eR eM self1 self2 flight eceBlock resend self3)
      (tail : DuplicateSackTail iR iM eR eM self3.incarnation.congestion.recovery self3 out) :
      DuplicateRun self seg eceBlock newSack out

/-- An ACK of `SND.UNA` on a synchronized row with something in flight. -/
def AckOfFlight (row : conn.Conn B E) (ack : U64) : Prop :=
  ack = row.incarnation.send.una ∧
    row.incarnation.send.una.val < row.incarnation.send.max.val ∧
    row.incarnation.send.iss.val < row.incarnation.send.una.val

/-- What an ACK that does not advance makes of the row `x`, whose `SND.UNA`, `SND.MAX` and ISS are
those of `row`: `duplicate` ran, or the row is kept and the segment has text or a FIN. -/
inductive DuplicateStage (row x d : conn.Conn B E) (seg : arrive.Seg) (ack : U64)
    (eceBlock newSack : Bool) : Prop
  | ran (at_una : AckOfFlight row ack)
      (run : arrive.Conn.duplicate iR iM eR eM x seg eceBlock newSack = ok d)
  | kept (same : d = x)
      (carries : AckOfFlight row ack → ¬ (seg.text = 0#usize ∧ seg.flags &&& arrive.FIN = 0#u8))

variable {iR iM eR eM}

/-- The step of `accept_ack` for an ACK that does not advance. -/
theorem DuplicateStage.of_run {row x d : conn.Conn B E} {seg : arrive.Seg} {ack : U64}
    {eceBlock newSack blocks : Bool}
    (una : x.incarnation.send.una = row.incarnation.send.una)
    (max : x.incarnation.send.max = row.incarnation.send.max)
    (iss : x.incarnation.send.iss = row.incarnation.send.iss)
    (run : (if (((ack = x.incarnation.send.una) && (blocks || ((seg.text = 0#usize) &&
          (¬ ((seg.flags &&& arrive.FIN) != 0#u8))))) &&
          (x.incarnation.send.max > x.incarnation.send.una)) &&
          (x.incarnation.send.una > x.incarnation.send.iss) then
        arrive.Conn.duplicate iR iM eR eM x seg eceBlock newSack else ok x) = ok d) :
    DuplicateStage iR iM eR eM row x d seg ack eceBlock newSack := by
  simp only [una, max, iss] at run
  split at run
  · rename_i test
    simp only [Bool.and_eq_true, decide_eq_true_eq] at test
    exact .ran ⟨test.1.1.1, test.1.2, test.2⟩ run
  · rename_i test
    refine .kept (Library.ok_inj run).symm fun at_una plain => test ?_
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨at_una.1, .inr ⟨plain.1, by simp [plain.2]⟩⟩, at_una.2.1⟩, at_una.2.2⟩

theorem DuplicateStage.run_of_plain {row x d : conn.Conn B E} {seg : arrive.Seg} {ack : U64}
    {eceBlock newSack : Bool} (stage : DuplicateStage iR iM eR eM row x d seg ack eceBlock newSack)
    (at_una : AckOfFlight row ack) (text : seg.text = 0#usize)
    (fin : seg.flags &&& arrive.FIN = 0#u8) :
    arrive.Conn.duplicate iR iM eR eM x seg eceBlock newSack = ok d := by
  cases stage with
  | ran _ run => exact run
  | kept _ carries => exact absurd ⟨text, fin⟩ (carries at_una)

theorem DuplicateStage.row_of_not {row x d : conn.Conn B E} {seg : arrive.Seg} {ack : U64}
    {eceBlock newSack : Bool} (stage : DuplicateStage iR iM eR eM row x d seg ack eceBlock newSack)
    (other : ¬ AckOfFlight row ack) : d = x := by
  cases stage with
  | ran at_una _ => exact absurd at_una other
  | kept same _ => exact same

end TcpEffect
