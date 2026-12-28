import FictionetLayerTcp.Groups.congestion_icbrt_loop
import Library
import TcpLayer.Effect.Congestion.Flight
import TcpLayer.Effect.Conn.Unsent
import TcpLayer.Effect.Seq.Max64
import TcpLayer.Effect.Seq.Min64
import FictionetLayerTcp.Groups.arrive_Conn_advance_una_cold
import FictionetLayerTcp.Groups.arrive_Conn_advance_una_cubic

/-! # `Conn::advance_una_cold`, the one place proofs read it

`arrive.Conn.advance_una_cold self una ack acked stamps ece_block` processes the
cold-path and congestion-control updates for an advancing ACK:

1. Clears Limited Transmit credit (`conn.Conn.clear_limited_transmit`), clears
   `urgent_active` when `ack` reaches `urgent`, prunes `sacked` below `ack`
   (`assemble.Runs.prune_below`), clears `reopen.from_tw`
   when `from_tw` was set, clears `retransmissions` and `r1_advised`, and takes
   an RTT sample (`arrive.Conn.sample_from_ack`) to produce `self2`.
2. When `self2` was in `Fast` recovery, runs `arrive.Conn.ep_round_ack`.
3. Updates congestion control:
   - `ece_fast_exit`: when `ece_block` is `true`, `self2` was in `Fast`
     recovery, and `recover < ack`, caps `cwnd` and `ssthresh` to
     `min (max cwnd mss) ssthresh`, clears `resend`, `duplicate_acks`,
     `recovery`, and `cc.cubic.epoch_active`, sets `round_end := SND.MAX`,
     runs `finish_fast_recovery`, and refreshes the cold mask.
   - `ece_fast_stay`: when `ece_block` is `true`, `self2` was in `Fast`
     recovery, and `ack ≤ recover`, runs `congestion.recovery_ack`, caps
     `cwnd` at `c.cwnd`, clears `duplicate_acks`, runs `recovery_acked`, and
     refreshes the cold mask.
   - `ece_not_fast`: when `ece_block` is `true` and `self2` was not in `Fast`
     recovery, clears `duplicate_acks` and `recovery`, starts the CUBIC pause
     if the sender is application-limited, clears `prev_loss_end` if reached,
     and refreshes the cold mask.
   - `plain_fast`: when `ece_block` is `false` and `self2` was in `Fast`
     recovery, runs Reno `congestion.new_ack` or Cubic `advance_una_cubic`,
     runs `recovery_acked`, runs `finish_fast_recovery` if `recover < ack`, and
     refreshes the cold mask.
   - `plain_not_fast`: when `ece_block` is `false` and `self2` was not in
     `Fast` recovery, runs Reno `congestion.new_ack` or Cubic
     `advance_una_cubic`, clears `prev_loss_end` if reached, and refreshes the
     cold mask.

`advance_una_cold_effect` states a run as `AdvanceUnaColdRun`. This is the only
file that unfolds `arrive.Conn.advance_una_cold`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Library (bind_ok_inv ok_inj)

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- Updated `urgent_active` after an advancing ACK: clears the flag once `ack`
reaches `urgent`. -/
def advanceUnaColdUrgentActive (sc : conn.SendCold) (ack : U64) : Bool :=
  if sc.urgent_active && (ack >= sc.urgent) then false else sc.urgent_active

/-- Row passed to `sample_from_ack` after clearing Limited Transmit, updating
`urgent_active` and `reopen`, clearing `retransmissions` and `r1_advised`, and
installing the pruned SACK runs. -/
def advanceUnaColdPreSample (self1 : conn.Conn B E) (ack : U64)
    (sacked : assemble.Runs E) : conn.Conn B E :=
  { self1 with
    incarnation :=
      { self1.incarnation with
        retrans :=
          { self1.incarnation.retrans with
            retransmissions := 0#u8,
            r1_advised := false },
        send_cold :=
          { self1.incarnation.send_cold with
            urgent_active := advanceUnaColdUrgentActive self1.incarnation.send_cold ack,
            sack_dups := 0#u8 } },
    reopen := { self1.reopen with from_tw := false },
    sacked := sacked }

/-- Updated row on an ECE-blocked ACK exiting `Fast` recovery (`recover < ack`):
caps `cwnd` and `ssthresh` to `min (max cwnd mss) ssthresh`, clears `resend`,
`duplicate_acks`, `recovery`, and `cc.cubic.epoch_active`, and advances
`round_end` to `SND.MAX`. -/
def advanceUnaColdEceFastExit (self3 : conn.Conn B E) : conn.Conn B E :=
  let capped :=
    lesser (greater self3.incarnation.congestion.cwnd self3.incarnation.congestion.mss)
      self3.incarnation.congestion.ssthresh
  { self3 with
    incarnation :=
      { self3.incarnation with
        resend := conn.Resend.No,
        congestion :=
          { self3.incarnation.congestion with
            cwnd := capped,
            ssthresh := capped,
            duplicate_acks := 0#u64,
            recovery := congestion.Recovery.None,
            round_end := self3.incarnation.send.max },
        cc := { cubic := { self3.incarnation.cc.cubic with epoch_active := false } } } }

/-- Row passed to `recovery_acked` on an ECE-blocked ACK staying in `Fast`
recovery (`ack ≤ recover`): caps `cwnd` at `c.cwnd` and clears
`duplicate_acks`. -/
def advanceUnaColdEceFastStayRow (self3 : conn.Conn B E) (c : congestion.Congestion) :
    conn.Conn B E :=
  { self3 with
    incarnation :=
      { self3.incarnation with
        congestion :=
          { self3.incarnation.congestion with
            cwnd := lesser self3.incarnation.congestion.cwnd c.cwnd,
            duplicate_acks := 0#u64 } } }

/-- The start of the CUBIC pause after an advancing ACK from an application-limited sender. -/
def cubicLimitedAckStart {B : Type _} {E : Type _} (row : conn.Conn B E) (acked : U64) : U64 :=
  let send := row.incarnation.send
  let queued := core.num.U64.saturating_sub (UScalar.cast .U64 row.send_buffer.len)
    (core.num.U64.saturating_sub send.next send.una)
  let flight := core.num.U64.saturating_sub send.max send.una
  let began := row.incarnation.cc.cubic.limited_since
  match row.settings.algorithm with
  | .Reno => began
  | .Cubic =>
    if acked > 0#u64 ∧ queued = 0#u64 ∧ flight < row.incarnation.congestion.cwnd then
      lesser began row.now
    else began

/-- Recording a CUBIC pause changes only its start time. -/
theorem note_cubic_limited_ack_eq {B : Type _} {E : Type _}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (acked : U64) :
    arrive.Conn.note_cubic_limited_ack iR iM eR eM row acked =
      ok { row with incarnation.cc.cubic.limited_since := cubicLimitedAckStart row acked } := by
  unfold arrive.Conn.note_cubic_limited_ack cubicLimitedAckStart
  cases algorithm : row.settings.algorithm
  · have settings : { row.settings with algorithm := .Reno } = row.settings := by rw [← algorithm]
    simp [settings]
  · have settings : { row.settings with algorithm := .Cubic } = row.settings := by rw [← algorithm]
    simp only [settings, bind_ok, uncurry_apply_pair, conn.Conn.unsent_eq, Congestion.flight_eq,
      sub0_eq, min64_eq]
    split_ifs <;> simp_all

/-- The ACK clears duplicate ACKs and recovery and can start the CUBIC pause. -/
def advanceUnaColdEceNotFast (row : conn.Conn B E) (acked : U64) : conn.Conn B E :=
  { row with
    incarnation.congestion.duplicate_acks := 0#u64
    incarnation.congestion.recovery := .None
    incarnation.cc.cubic.limited_since := cubicLimitedAckStart row acked }

/-- Whether a non-fast ACK clears `prev_loss_end`: true when `prev_loss_end` is
nonzero and `ack` has reached either `prev_loss_end` or `SND.MAX`. -/
def advanceUnaColdPrevLossFlag (self4 : conn.Conn B E) (ack : U64) : Bool :=
  (self4.incarnation.send_cold.prev_loss_end != 0#u64) &&
    ((ack >= self4.incarnation.send_cold.prev_loss_end) ||
     (ack >= self4.incarnation.send.max))

/-- `advanceUnaColdPrevLossFlag` holds iff `prev_loss_end` is nonzero and `ack`
has reached `prev_loss_end` or `SND.MAX`. -/
theorem advanceUnaColdPrevLossFlag_iff (self4 : conn.Conn B E) (ack : U64) :
    advanceUnaColdPrevLossFlag self4 ack = true ↔
      self4.incarnation.send_cold.prev_loss_end ≠ 0#u64 ∧
        (self4.incarnation.send_cold.prev_loss_end ≤ ack ∨
         self4.incarnation.send.max ≤ ack) := by
  unfold advanceUnaColdPrevLossFlag
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, ge_iff_le]

/-- Row after the non-fast `prev_loss_end` check: clears `prev_loss_end` to `0`
when `advanceUnaColdPrevLossFlag` holds, otherwise leaves `self4` unchanged. -/
def advanceUnaColdClearPrevLoss (self4 : conn.Conn B E) (ack : U64) : conn.Conn B E :=
  if advanceUnaColdPrevLossFlag self4 ack then
    { self4 with
      incarnation :=
        { self4.incarnation with
          send_cold := { self4.incarnation.send_cold with prev_loss_end := 0#u64 } } }
  else self4

/-- Non-ECE congestion update on `self3`: Reno calls `congestion.new_ack`, while
Cubic delegates to `arrive.Conn.advance_una_cubic`. -/
inductive AdvanceUnaColdPlainCc (self3 : conn.Conn B E) (una ack acked : U64) :
    conn.Conn B E → Prop
  /-- Reno: updates `congestion` with `congestion.new_ack`. -/
  | reno {c : congestion.Congestion}
      (alg : self3.settings.algorithm = congestion.Algorithm.Reno)
      (new_ack_ok : congestion.new_ack self3.incarnation.congestion acked una ack
        self3.incarnation.send.max = ok c) :
      AdvanceUnaColdPlainCc self3 una ack acked
        { self3 with incarnation := { self3.incarnation with congestion := c } }
  /-- Cubic: delegates to `arrive.Conn.advance_una_cubic`. -/
  | cubic {selfMid : conn.Conn B E}
      (alg : self3.settings.algorithm = congestion.Algorithm.Cubic)
      (cubic_ok : arrive.Conn.advance_una_cubic iR iM eR eM self3 ack acked
        self3.incarnation.send.max = ok selfMid) :
      AdvanceUnaColdPlainCc self3 una ack acked selfMid

/-- Tail check when `self2` was in `Fast` recovery: runs `finish_fast_recovery`
when `ack` passes `self2.incarnation.congestion.recover`, otherwise keeps
`self4`. -/
inductive AdvanceUnaColdFastTail (self2 self4 : conn.Conn B E) (ack : U64) :
    conn.Conn B E → Prop
  /-- `ack` passes `recover`: finishes fast recovery. -/
  | finish {self5 : conn.Conn B E}
      (past_recover : self2.incarnation.congestion.recover < ack)
      (finish_ok : arrive.Conn.finish_fast_recovery iR iM eR eM self4 ack = ok self5) :
      AdvanceUnaColdFastTail self2 self4 ack self5
  /-- `ack` does not pass `recover`: leaves `self4` unchanged. -/
  | stay
      (within_recover : ack ≤ self2.incarnation.congestion.recover) :
      AdvanceUnaColdFastTail self2 self4 ack self4

/-- Every run of `AdvanceUnaColdFastTail` produces the same connection. -/
theorem AdvanceUnaColdFastTail.det {self2 self4 : conn.Conn B E} {ack : U64}
    {r1 r2 : conn.Conn B E}
    (h1 : AdvanceUnaColdFastTail iR iM eR eM self2 self4 ack r1)
    (h2 : AdvanceUnaColdFastTail iR iM eR eM self2 self4 ack r2) : r1 = r2 := by
  match h1 with
  | .finish (past_recover := hgt1) (finish_ok := hf1) =>
    match h2 with
    | .finish (finish_ok := hf2) .. => exact ok_inj (hf1.symm.trans hf2)
    | .stay (within_recover := hle2) => exact absurd hgt1 (Nat.not_lt_of_le hle2)
  | .stay (within_recover := hle1) =>
    match h2 with
    | .finish (past_recover := hgt2) .. => exact absurd hgt2 (Nat.not_lt_of_le hle1)
    | .stay .. => rfl

/-- What a run of `arrive.Conn.advance_una_cold` produces. -/
inductive AdvanceUnaColdRun (self : conn.Conn B E) (una ack acked : U64)
    (stamps : Option (U32 × U32)) (eceBlock : Bool) : conn.Conn B E → Prop
  /-- ECE-blocked ACK exiting `Fast` recovery (`recover < ack`): runs
  `ep_round_ack`, resets congestion state and `cc.cubic.epoch_active`, runs
  `finish_fast_recovery`, and refreshes the cold mask. -/
  | ece_fast_exit {self1 self2 self3 self5 out : conn.Conn B E} {sacked1 : assemble.Runs E}
      (clear_ok : conn.Conn.clear_limited_transmit iR iM eR eM self = ok self1)
      (prune_ok : assemble.Runs.prune_below eR eM self1.sacked ack = ok sacked1)
      (sample_ok : arrive.Conn.sample_from_ack iR iM eR eM
        (advanceUnaColdPreSample self1 ack sacked1) stamps una ack = ok self2)
      (ece : eceBlock = true)
      (fast : self2.incarnation.congestion.recovery = congestion.Recovery.Fast)
      (ep_ok : arrive.Conn.ep_round_ack iR iM eR eM self2 ack = ok self3)
      (past_recover : self2.incarnation.congestion.recover < ack)
      (finish_ok : arrive.Conn.finish_fast_recovery iR iM eR eM
        (advanceUnaColdEceFastExit self3) ack = ok self5)
      (refresh_ok : conn.Conn.refresh_cold_mask iR iM eR eM self5 = ok out) :
      AdvanceUnaColdRun self una ack acked stamps eceBlock out
  /-- ECE-blocked ACK staying in `Fast` recovery (`ack ≤ recover`): runs
  `ep_round_ack`, `congestion.recovery_ack`, `recovery_acked`, and
  `refresh_cold_mask`. -/
  | ece_fast_stay {self1 self2 self3 self4 out : conn.Conn B E} {sacked1 : assemble.Runs E}
      {c : congestion.Congestion}
      (clear_ok : conn.Conn.clear_limited_transmit iR iM eR eM self = ok self1)
      (prune_ok : assemble.Runs.prune_below eR eM self1.sacked ack = ok sacked1)
      (sample_ok : arrive.Conn.sample_from_ack iR iM eR eM
        (advanceUnaColdPreSample self1 ack sacked1) stamps una ack = ok self2)
      (ece : eceBlock = true)
      (fast : self2.incarnation.congestion.recovery = congestion.Recovery.Fast)
      (ep_ok : arrive.Conn.ep_round_ack iR iM eR eM self2 ack = ok self3)
      (within_recover : ack ≤ self2.incarnation.congestion.recover)
      (rec_ack_ok : congestion.recovery_ack
        { self3.incarnation.congestion with duplicate_acks := 0#u64 } acked ack = ok c)
      (acked_ok : arrive.Conn.recovery_acked iR iM eR eM
        (advanceUnaColdEceFastStayRow self3 c) = ok self4)
      (refresh_ok : conn.Conn.refresh_cold_mask iR iM eR eM self4 = ok out) :
      AdvanceUnaColdRun self una ack acked stamps eceBlock out
  /-- ECE-blocked ACK outside `Fast` recovery: clears `duplicate_acks` and
  `recovery`, optionally clears `prev_loss_end`, and refreshes the cold mask. -/
  | ece_not_fast {self1 self2 out : conn.Conn B E} {sacked1 : assemble.Runs E}
      (clear_ok : conn.Conn.clear_limited_transmit iR iM eR eM self = ok self1)
      (prune_ok : assemble.Runs.prune_below eR eM self1.sacked ack = ok sacked1)
      (sample_ok : arrive.Conn.sample_from_ack iR iM eR eM
        (advanceUnaColdPreSample self1 ack sacked1) stamps una ack = ok self2)
      (ece : eceBlock = true)
      (not_fast : self2.incarnation.congestion.recovery ≠ congestion.Recovery.Fast)
      (refresh_ok : conn.Conn.refresh_cold_mask iR iM eR eM
        (advanceUnaColdClearPrevLoss (advanceUnaColdEceNotFast self2 acked) ack) = ok out) :
      AdvanceUnaColdRun self una ack acked stamps eceBlock out
  /-- Plain (non-ECE) ACK in `Fast` recovery: runs `ep_round_ack`, Reno or Cubic
  new-ACK congestion update, `recovery_acked`, optional `finish_fast_recovery`,
  and `refresh_cold_mask`. -/
  | plain_fast {self1 self2 self3 selfMid self4 self5 out : conn.Conn B E}
      {sacked1 : assemble.Runs E}
      (clear_ok : conn.Conn.clear_limited_transmit iR iM eR eM self = ok self1)
      (prune_ok : assemble.Runs.prune_below eR eM self1.sacked ack = ok sacked1)
      (sample_ok : arrive.Conn.sample_from_ack iR iM eR eM
        (advanceUnaColdPreSample self1 ack sacked1) stamps una ack = ok self2)
      (not_ece : eceBlock = false)
      (fast : self2.incarnation.congestion.recovery = congestion.Recovery.Fast)
      (ep_ok : arrive.Conn.ep_round_ack iR iM eR eM self2 ack = ok self3)
      (cc_step : AdvanceUnaColdPlainCc iR iM eR eM self3 una ack acked selfMid)
      (acked_ok : arrive.Conn.recovery_acked iR iM eR eM selfMid = ok self4)
      (tail : AdvanceUnaColdFastTail iR iM eR eM self2 self4 ack self5)
      (refresh_ok : conn.Conn.refresh_cold_mask iR iM eR eM self5 = ok out) :
      AdvanceUnaColdRun self una ack acked stamps eceBlock out
  /-- Plain (non-ECE) ACK outside `Fast` recovery: runs Reno or Cubic new-ACK
  congestion update, optionally clears `prev_loss_end`, and refreshes the cold
  mask. -/
  | plain_not_fast {self1 self2 self4 out : conn.Conn B E} {sacked1 : assemble.Runs E}
      (clear_ok : conn.Conn.clear_limited_transmit iR iM eR eM self = ok self1)
      (prune_ok : assemble.Runs.prune_below eR eM self1.sacked ack = ok sacked1)
      (sample_ok : arrive.Conn.sample_from_ack iR iM eR eM
        (advanceUnaColdPreSample self1 ack sacked1) stamps una ack = ok self2)
      (not_ece : eceBlock = false)
      (not_fast : self2.incarnation.congestion.recovery ≠ congestion.Recovery.Fast)
      (cc_step : AdvanceUnaColdPlainCc iR iM eR eM self2 una ack acked self4)
      (refresh_ok : conn.Conn.refresh_cold_mask iR iM eR eM
        (advanceUnaColdClearPrevLoss self4 ack) = ok out) :
      AdvanceUnaColdRun self una ack acked stamps eceBlock out

private def recoveryFastFlag : congestion.Recovery → Bool
  | .Fast => true
  | _ => false

private theorem recoveryFastFlag_true_iff (r : congestion.Recovery) :
    recoveryFastFlag r = true ↔ r = congestion.Recovery.Fast := by
  cases r <;> simp [recoveryFastFlag]

private theorem recoveryFastFlag_false_iff (r : congestion.Recovery) :
    recoveryFastFlag r = false ↔ r ≠ congestion.Recovery.Fast := by
  cases r <;> simp [recoveryFastFlag]

private theorem prev_loss_eta (self : conn.Conn B E) :
    ({ self with
      incarnation :=
        { self.incarnation with
          send_cold :=
            { self.incarnation.send_cold with
              prev_loss_end := self.incarnation.send_cold.prev_loss_end } } } :
      conn.Conn B E) = self := rfl

private def epStepBody (self2 : conn.Conn B E) (ack : U64) : Result (conn.Conn B E) :=
  if recoveryFastFlag self2.incarnation.congestion.recovery then
    arrive.Conn.ep_round_ack iR iM eR eM self2 ack
  else ok self2

private def plainCcBody (self3 : conn.Conn B E) (una ack acked : U64) :
    Result (conn.Conn B E) :=
  match self3.settings.algorithm with
  | congestion.Algorithm.Reno => do
    let c ← congestion.new_ack self3.incarnation.congestion acked una ack
      self3.incarnation.send.max
    ok { self3 with incarnation := { self3.incarnation with congestion := c } }
  | congestion.Algorithm.Cubic =>
    arrive.Conn.advance_una_cubic iR iM eR eM self3 ack acked self3.incarnation.send.max

private def congestionBody (self2 self3 : conn.Conn B E) (una ack acked : U64)
    (eceBlock : Bool) : Result (conn.Conn B E) :=
  if eceBlock then
    if recoveryFastFlag self2.incarnation.congestion.recovery then
      if ack > self2.incarnation.congestion.recover then
        ok (advanceUnaColdEceFastExit self3)
      else do
        let c ← congestion.recovery_ack
          { self3.incarnation.congestion with duplicate_acks := 0#u64 } acked ack
        arrive.Conn.recovery_acked iR iM eR eM (advanceUnaColdEceFastStayRow self3 c)
    else
      ok (advanceUnaColdEceNotFast self3 acked)
  else do
    let selfMid ← plainCcBody iR iM eR eM self3 una ack acked
    if recoveryFastFlag self2.incarnation.congestion.recovery then
      arrive.Conn.recovery_acked iR iM eR eM selfMid
    else
      ok selfMid

private def tailBody (self2 self4 : conn.Conn B E) (ack : U64) : Result (conn.Conn B E) :=
  if recoveryFastFlag self2.incarnation.congestion.recovery &&
      (ack > self2.incarnation.congestion.recover) then
    arrive.Conn.finish_fast_recovery iR iM eR eM self4 ack
  else if recoveryFastFlag self2.incarnation.congestion.recovery then
    ok self4
  else
    ok (advanceUnaColdClearPrevLoss self4 ack)

private def body (self : conn.Conn B E) (una ack acked : U64)
    (stamps : Option (U32 × U32)) (eceBlock : Bool) : Result (conn.Conn B E) := do
  let self1 ← conn.Conn.clear_limited_transmit iR iM eR eM self
  let sacked1 ← assemble.Runs.prune_below eR eM self1.sacked ack
  let self2 ← arrive.Conn.sample_from_ack iR iM eR eM
    (advanceUnaColdPreSample self1 ack sacked1) stamps una ack
  let self3 ← epStepBody iR iM eR eM self2 ack
  let self4 ← congestionBody iR iM eR eM self2 self3 una ack acked eceBlock
  let self5 ← tailBody iR iM eR eM self2 self4 ack
  conn.Conn.refresh_cold_mask iR iM eR eM self5

private theorem advance_una_cold_body (self : conn.Conn B E) (una ack acked : U64)
    (stamps : Option (U32 × U32)) (eceBlock : Bool) :
    arrive.Conn.advance_una_cold iR iM eR eM self una ack acked stamps eceBlock =
      body iR iM eR eM self una ack acked stamps eceBlock := by
  unfold arrive.Conn.advance_una_cold body
  simp only
  refine congrArg (fun k => Std.bind (conn.Conn.clear_limited_transmit iR iM eR eM self) k)
    (funext fun self1 => ?_)
  have hurg :
      (if self1.incarnation.send_cold.urgent_active &&
          (ack >= self1.incarnation.send_cold.urgent)
        then ok false
        else ok self1.incarnation.send_cold.urgent_active) =
        ok (advanceUnaColdUrgentActive self1.incarnation.send_cold ack) := by
    unfold advanceUnaColdUrgentActive
    split <;> rfl
  rw [hurg, bind_ok]
  refine congrArg (fun k => Std.bind (assemble.Runs.prune_below eR eM self1.sacked ack) k)
    (funext fun sacked1 => ?_)
  refine congrArg
    (fun k => Std.bind (arrive.Conn.sample_from_ack iR iM eR eM
      (advanceUnaColdPreSample self1 ack sacked1) stamps una ack) k)
    (funext fun self2 => ?_)
  refine (congrArg (fun m => Std.bind m _)
    (?_ : _ = ok (self2.incarnation.congestion.recovery,
      recoveryFastFlag self2.incarnation.congestion.recovery))).trans ?_
  · cases self2.incarnation.congestion.recovery <;> rfl
  rw [bind_ok]
  simp only [uncurry_apply_pair]
  refine congrArg (fun k => Std.bind (epStepBody iR iM eR eM self2 ack) k)
    (funext fun self3 => ?_)
  refine (congrArg (fun m => Std.bind m _)
    (?_ : _ = congestionBody iR iM eR eM self2 self3 una ack acked eceBlock)).trans ?_
  · unfold congestionBody advanceUnaColdEceFastExit advanceUnaColdEceFastStayRow
      advanceUnaColdEceNotFast plainCcBody
    cases eceBlock
    · cases self3.settings.algorithm <;> rfl
    · cases recoveryFastFlag self2.incarnation.congestion.recovery
      · rw [note_cubic_limited_ack_eq]
        rfl
      · by_cases hgt : ack > self2.incarnation.congestion.recover
        · simp only [hgt, ↓reduceIte, max64_eq, min64_eq, bind_ok]
        · simp only [hgt, ↓reduceIte]
          refine congrArg (fun k => Std.bind (congestion.recovery_ack
            { self3.incarnation.congestion with duplicate_acks := 0#u64 } acked ack) k)
            (funext fun c => ?_)
          simp only [min64_eq, bind_ok]
  refine congrArg
    (fun k => Std.bind (congestionBody iR iM eR eM self2 self3 una ack acked eceBlock) k)
    (funext fun self4 => ?_)
  refine congrArg
    (fun m => Std.bind m (fun self5 => conn.Conn.refresh_cold_mask iR iM eR eM self5)) ?_
  unfold tailBody advanceUnaColdClearPrevLoss advanceUnaColdPrevLossFlag
  cases recoveryFastFlag self2.incarnation.congestion.recovery
  · simp only [Bool.false_and, Bool.false_eq_true, not_false_eq_true, decide_true, Bool.true_and,
      ↓reduceIte]
    cases
        (self4.incarnation.send_cold.prev_loss_end != 0#u64) &&
          ((ack >= self4.incarnation.send_cold.prev_loss_end) ||
           (ack >= self4.incarnation.send.max)) <;>
      simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, prev_loss_eta]
  · by_cases hgt : ack > self2.incarnation.congestion.recover
    · have hd : decide (ack > self2.incarnation.congestion.recover) = true := decide_eq_true hgt
      simp only [hd, Bool.true_and, ↓reduceIte]
    · have hd : decide (ack > self2.incarnation.congestion.recover) = false := decide_eq_false hgt
      simp only [hd, Bool.true_and, Bool.false_eq_true, ↓reduceIte, not_true_eq_false,
        decide_false, Bool.false_and, bind_ok, prev_loss_eta]

private theorem plainCcBody_iff (self3 : conn.Conn B E) (una ack acked : U64)
    (selfMid : conn.Conn B E) :
    plainCcBody iR iM eR eM self3 una ack acked = ok selfMid ↔
      AdvanceUnaColdPlainCc iR iM eR eM self3 una ack acked selfMid := by
  unfold plainCcBody
  constructor
  · intro h
    cases halg : self3.settings.algorithm with
    | Reno =>
      simp only [halg] at h
      obtain ⟨c, hnew, h⟩ := bind_ok_inv h
      cases ok_inj h
      exact .reno halg hnew
    | Cubic =>
      simp only [halg] at h
      exact .cubic halg h
  · intro h
    cases h with
    | reno alg new_ack_ok => simp only [alg, new_ack_ok, bind_ok]
    | cubic alg cubic_ok => simp only [alg, cubic_ok]

/-- Every run of `AdvanceUnaColdPlainCc` produces the same connection. -/
theorem AdvanceUnaColdPlainCc.det {self3 : conn.Conn B E} {una ack acked : U64}
    {r1 r2 : conn.Conn B E}
    (h1 : AdvanceUnaColdPlainCc iR iM eR eM self3 una ack acked r1)
    (h2 : AdvanceUnaColdPlainCc iR iM eR eM self3 una ack acked r2) : r1 = r2 :=
  ok_inj (((plainCcBody_iff iR iM eR eM self3 una ack acked r1).mpr h1).symm.trans
    ((plainCcBody_iff iR iM eR eM self3 una ack acked r2).mpr h2))

private theorem tailBody_fast_iff (self2 self4 : conn.Conn B E) (ack : U64)
    (self5 : conn.Conn B E)
    (fast : self2.incarnation.congestion.recovery = congestion.Recovery.Fast) :
    tailBody iR iM eR eM self2 self4 ack = ok self5 ↔
      AdvanceUnaColdFastTail iR iM eR eM self2 self4 ack self5 := by
  have hfast : recoveryFastFlag self2.incarnation.congestion.recovery = true :=
    (recoveryFastFlag_true_iff _).mpr fast
  unfold tailBody
  simp only [hfast, Bool.true_and, ↓reduceIte]
  constructor
  · intro h
    by_cases hgt : ack > self2.incarnation.congestion.recover
    · have hd : decide (ack > self2.incarnation.congestion.recover) = true := decide_eq_true hgt
      simp only [hd, ↓reduceIte] at h
      exact .finish hgt h
    · have hd : decide (ack > self2.incarnation.congestion.recover) = false := decide_eq_false hgt
      simp only [hd, Bool.false_eq_true, ↓reduceIte] at h
      cases ok_inj h
      exact .stay (Nat.le_of_not_lt hgt)
  · intro h
    cases h with
    | finish past_recover finish_ok =>
      have hd : decide (ack > self2.incarnation.congestion.recover) = true :=
        decide_eq_true past_recover
      simp only [hd, ↓reduceIte, finish_ok]
    | stay within_recover =>
      have hd : decide (ack > self2.incarnation.congestion.recover) = false :=
        decide_eq_false (Nat.not_lt_of_le within_recover)
      simp only [hd, Bool.false_eq_true, ↓reduceIte]

theorem advance_una_cold_to_run {self : conn.Conn B E} {una ack acked : U64}
    {stamps : Option (U32 × U32)} {eceBlock : Bool} {out : conn.Conn B E}
    (h : arrive.Conn.advance_una_cold iR iM eR eM self una ack acked stamps eceBlock = ok out) :
    AdvanceUnaColdRun iR iM eR eM self una ack acked stamps eceBlock out := by
  rw [advance_una_cold_body] at h
  unfold body at h
  obtain ⟨self1, hclear, h⟩ := bind_ok_inv h
  obtain ⟨sacked1, hprune, h⟩ := bind_ok_inv h
  obtain ⟨self2, hsample, h⟩ := bind_ok_inv h
  obtain ⟨self3, hep, h⟩ := bind_ok_inv h
  obtain ⟨self4, hcong, h⟩ := bind_ok_inv h
  obtain ⟨self5, htail, hrefresh⟩ := bind_ok_inv h
  cases hece : eceBlock with
  | false =>
    cases hfast : recoveryFastFlag self2.incarnation.congestion.recovery with
    | false =>
      have not_fast : self2.incarnation.congestion.recovery ≠ congestion.Recovery.Fast :=
        (recoveryFastFlag_false_iff _).mp hfast
      unfold epStepBody at hep
      simp only [hfast, Bool.false_eq_true, ↓reduceIte] at hep
      cases ok_inj hep
      unfold congestionBody at hcong
      simp only [hece, Bool.false_eq_true, ↓reduceIte] at hcong
      obtain ⟨selfMid, hcc, hrecAck⟩ := bind_ok_inv hcong
      simp only [hfast, Bool.false_eq_true, ↓reduceIte] at hrecAck
      cases ok_inj hrecAck
      have cc_step : AdvanceUnaColdPlainCc iR iM eR eM self2 una ack acked self4 :=
        (plainCcBody_iff iR iM eR eM self2 una ack acked self4).mp hcc
      unfold tailBody at htail
      simp only [hfast, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at htail
      cases ok_inj htail
      exact .plain_not_fast hclear hprune hsample rfl not_fast cc_step hrefresh
    | true =>
      have fast : self2.incarnation.congestion.recovery = congestion.Recovery.Fast :=
        (recoveryFastFlag_true_iff _).mp hfast
      unfold epStepBody at hep
      simp only [hfast, ↓reduceIte] at hep
      unfold congestionBody at hcong
      simp only [hece, Bool.false_eq_true, ↓reduceIte] at hcong
      obtain ⟨selfMid, hcc, hack⟩ := bind_ok_inv hcong
      simp only [hfast, ↓reduceIte] at hack
      have cc_step : AdvanceUnaColdPlainCc iR iM eR eM self3 una ack acked selfMid :=
        (plainCcBody_iff iR iM eR eM self3 una ack acked selfMid).mp hcc
      have tail : AdvanceUnaColdFastTail iR iM eR eM self2 self4 ack self5 :=
        (tailBody_fast_iff iR iM eR eM self2 self4 ack self5 fast).mp htail
      exact .plain_fast hclear hprune hsample rfl fast hep cc_step hack tail hrefresh
  | true =>
    cases hfast : recoveryFastFlag self2.incarnation.congestion.recovery with
    | false =>
      have not_fast : self2.incarnation.congestion.recovery ≠ congestion.Recovery.Fast :=
        (recoveryFastFlag_false_iff _).mp hfast
      unfold epStepBody at hep
      simp only [hfast, Bool.false_eq_true, ↓reduceIte] at hep
      cases ok_inj hep
      unfold congestionBody at hcong
      simp only [hece, hfast, Bool.false_eq_true, ↓reduceIte] at hcong
      cases ok_inj hcong
      unfold tailBody at htail
      simp only [hfast, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at htail
      cases ok_inj htail
      exact .ece_not_fast hclear hprune hsample rfl not_fast hrefresh
    | true =>
      have fast : self2.incarnation.congestion.recovery = congestion.Recovery.Fast :=
        (recoveryFastFlag_true_iff _).mp hfast
      unfold epStepBody at hep
      simp only [hfast, ↓reduceIte] at hep
      by_cases hgt : ack > self2.incarnation.congestion.recover
      · unfold congestionBody at hcong
        simp only [hece, hfast, hgt, ↓reduceIte] at hcong
        cases ok_inj hcong
        have hd : decide (ack > self2.incarnation.congestion.recover) = true :=
          decide_eq_true hgt
        unfold tailBody at htail
        simp only [hfast, hd, Bool.true_and, ↓reduceIte] at htail
        exact .ece_fast_exit hclear hprune hsample rfl fast hep hgt htail hrefresh
      · have hle : ack ≤ self2.incarnation.congestion.recover := Nat.le_of_not_lt hgt
        unfold congestionBody at hcong
        simp only [hece, hfast, hgt, ↓reduceIte] at hcong
        obtain ⟨c, hrecAck, hacked⟩ := bind_ok_inv hcong
        have hd : decide (ack > self2.incarnation.congestion.recover) = false :=
          decide_eq_false hgt
        unfold tailBody at htail
        simp only [hfast, hd, Bool.true_and, Bool.false_eq_true, ↓reduceIte] at htail
        cases ok_inj htail
        exact .ece_fast_stay hclear hprune hsample rfl fast hep hle hrecAck hacked hrefresh

theorem advance_una_cold_of_run {self : conn.Conn B E} {una ack acked : U64}
    {stamps : Option (U32 × U32)} {eceBlock : Bool} {out : conn.Conn B E}
    (run : AdvanceUnaColdRun iR iM eR eM self una ack acked stamps eceBlock out) :
    arrive.Conn.advance_una_cold iR iM eR eM self una ack acked stamps eceBlock = ok out := by
  rw [advance_una_cold_body]
  unfold body
  cases run with
  | @ece_fast_exit self1 self2 self3 self5 _ sacked1
      clear_ok prune_ok sample_ok ece fast ep_ok past_recover finish_ok refresh_ok =>
    have hfast : recoveryFastFlag self2.incarnation.congestion.recovery = true :=
      (recoveryFastFlag_true_iff _).mpr fast
    have hd : decide (ack > self2.incarnation.congestion.recover) = true :=
      decide_eq_true past_recover
    have hep : epStepBody iR iM eR eM self2 ack = ok self3 := by
      unfold epStepBody
      simp only [hfast, ↓reduceIte, ep_ok]
    have hcong : congestionBody iR iM eR eM self2 self3 una ack acked eceBlock =
        ok (advanceUnaColdEceFastExit self3) := by
      unfold congestionBody
      simp only [ece, hfast, past_recover, ↓reduceIte]
    have htail : tailBody iR iM eR eM self2 (advanceUnaColdEceFastExit self3) ack = ok self5 := by
      unfold tailBody
      simp only [hfast, hd, Bool.true_and, ↓reduceIte, finish_ok]
    simp only [clear_ok, prune_ok, sample_ok, hep, hcong, htail, bind_ok, refresh_ok]
  | @ece_fast_stay self1 self2 self3 self4 _ sacked1 c
      clear_ok prune_ok sample_ok ece fast ep_ok within_recover rec_ack_ok acked_ok refresh_ok =>
    have hfast : recoveryFastFlag self2.incarnation.congestion.recovery = true :=
      (recoveryFastFlag_true_iff _).mpr fast
    have hnot : ¬ (ack > self2.incarnation.congestion.recover) :=
      Nat.not_lt_of_le within_recover
    have hd : decide (ack > self2.incarnation.congestion.recover) = false :=
      decide_eq_false hnot
    have hep : epStepBody iR iM eR eM self2 ack = ok self3 := by
      unfold epStepBody
      simp only [hfast, ↓reduceIte, ep_ok]
    have hcong : congestionBody iR iM eR eM self2 self3 una ack acked eceBlock = ok self4 := by
      unfold congestionBody
      simp only [ece, hfast, hnot, ↓reduceIte, rec_ack_ok, bind_ok, acked_ok]
    have htail : tailBody iR iM eR eM self2 self4 ack = ok self4 := by
      unfold tailBody
      simp only [hfast, hd, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
    simp only [clear_ok, prune_ok, sample_ok, hep, hcong, htail, bind_ok, refresh_ok]
  | @ece_not_fast self1 self2 _ sacked1
      clear_ok prune_ok sample_ok ece not_fast refresh_ok =>
    have hfast : recoveryFastFlag self2.incarnation.congestion.recovery = false :=
      (recoveryFastFlag_false_iff _).mpr not_fast
    have hep : epStepBody iR iM eR eM self2 ack = ok self2 := by
      unfold epStepBody
      simp only [hfast, Bool.false_eq_true, ↓reduceIte]
    have hcong : congestionBody iR iM eR eM self2 self2 una ack acked eceBlock =
        ok (advanceUnaColdEceNotFast self2 acked) := by
      unfold congestionBody
      simp only [ece, hfast, Bool.false_eq_true, ↓reduceIte]
    have htail : tailBody iR iM eR eM self2 (advanceUnaColdEceNotFast self2 acked) ack =
        ok (advanceUnaColdClearPrevLoss (advanceUnaColdEceNotFast self2 acked) ack) := by
      unfold tailBody
      simp only [hfast, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    simp only [clear_ok, prune_ok, sample_ok, hep, hcong, htail, bind_ok, refresh_ok]
  | @plain_fast self1 self2 self3 selfMid self4 self5 _ sacked1
      clear_ok prune_ok sample_ok not_ece fast ep_ok cc_step acked_ok tail refresh_ok =>
    have hfast : recoveryFastFlag self2.incarnation.congestion.recovery = true :=
      (recoveryFastFlag_true_iff _).mpr fast
    have hep : epStepBody iR iM eR eM self2 ack = ok self3 := by
      unfold epStepBody
      simp only [hfast, ↓reduceIte, ep_ok]
    have hcc : plainCcBody iR iM eR eM self3 una ack acked = ok selfMid :=
      (plainCcBody_iff iR iM eR eM self3 una ack acked selfMid).mpr cc_step
    have hcong : congestionBody iR iM eR eM self2 self3 una ack acked eceBlock = ok self4 := by
      unfold congestionBody
      simp only [not_ece, Bool.false_eq_true, ↓reduceIte, hcc, bind_ok, hfast, acked_ok]
    have htail : tailBody iR iM eR eM self2 self4 ack = ok self5 :=
      (tailBody_fast_iff iR iM eR eM self2 self4 ack self5 fast).mpr tail
    simp only [clear_ok, prune_ok, sample_ok, hep, hcong, htail, bind_ok, refresh_ok]
  | @plain_not_fast self1 self2 self4 _ sacked1
      clear_ok prune_ok sample_ok not_ece not_fast cc_step refresh_ok =>
    have hfast : recoveryFastFlag self2.incarnation.congestion.recovery = false :=
      (recoveryFastFlag_false_iff _).mpr not_fast
    have hep : epStepBody iR iM eR eM self2 ack = ok self2 := by
      unfold epStepBody
      simp only [hfast, Bool.false_eq_true, ↓reduceIte]
    have hcc : plainCcBody iR iM eR eM self2 una ack acked = ok self4 :=
      (plainCcBody_iff iR iM eR eM self2 una ack acked self4).mpr cc_step
    have hcong : congestionBody iR iM eR eM self2 self2 una ack acked eceBlock = ok self4 := by
      unfold congestionBody
      simp only [not_ece, Bool.false_eq_true, ↓reduceIte, hcc, bind_ok, hfast]
    have htail : tailBody iR iM eR eM self2 self4 ack =
        ok (advanceUnaColdClearPrevLoss self4 ack) := by
      unfold tailBody
      simp only [hfast, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    simp only [clear_ok, prune_ok, sample_ok, hep, hcong, htail, bind_ok, refresh_ok]

/-- The effect lemma of `Conn::advance_una_cold`. -/
theorem advance_una_cold_effect (self : conn.Conn B E) (una ack acked : U64)
    (stamps : Option (U32 × U32)) (eceBlock : Bool) (out : conn.Conn B E) :
    arrive.Conn.advance_una_cold iR iM eR eM self una ack acked stamps eceBlock = ok out ↔
      AdvanceUnaColdRun iR iM eR eM self una ack acked stamps eceBlock out :=
  ⟨advance_una_cold_to_run iR iM eR eM, advance_una_cold_of_run iR iM eR eM⟩

/-- Every run of `arrive.Conn.advance_una_cold` produces the same connection. -/
theorem AdvanceUnaColdRun.det {self : conn.Conn B E} {una ack acked : U64}
    {stamps : Option (U32 × U32)} {eceBlock : Bool} {r1 r2 : conn.Conn B E}
    (h1 : AdvanceUnaColdRun iR iM eR eM self una ack acked stamps eceBlock r1)
    (h2 : AdvanceUnaColdRun iR iM eR eM self una ack acked stamps eceBlock r2) :
    r1 = r2 :=
  ok_inj ((advance_una_cold_of_run iR iM eR eM h1).symm.trans
    (advance_una_cold_of_run iR iM eR eM h2))

end TcpEffect
