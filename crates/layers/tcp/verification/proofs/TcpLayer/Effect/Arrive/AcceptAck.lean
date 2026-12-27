import FictionetLayerTcp.Groups.assemble_Runs_add
import TcpLayer.Effect.Arrive.EceHoldStart
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Effect.Arrive.OfferedBy
import TcpLayer.Effect.Arrive.ResendIntoClosed
import Library
import FictionetLayerTcp.Groups.arrive_Conn_accept_ack
import FictionetLayerTcp.Groups.arrive_Conn_ingest_sack_blocks_loop

/-! # `Conn::accept_ack`, the one place proofs read it

`arrive.Conn.accept_ack self seg sack sack_len ack` processes an acceptable
ACK on a connection:

1. Reads the window the segment offers (`offered_by`, `offered`) and raises
   `send.max_window` to `max(offered, send.max_window)`.
2. In `TIME-WAIT`, records `has_rx_ack_window := true` and
   `last_rx_ack_window := seg.window`, clears `recovery_exit`, and returns
   `Step.Go`.
3. In any other state:
   - When `0 < sack_len` and SACK is agreed, calls `ingest_sack_blocks`
     (`AcceptAckSack`).
   - When ECN is agreed and `ECE` is set on `seg.flags`, calls `handle_ece`
     (`AcceptAckEce`).
   - Processes the ACK (`AcceptAckAck`): runs `advance_una_inner` when
     `SND.UNA < ack ≤ SND.MAX` and starts the ECN hold with the RTO after the
     sample (`startEceHold`), runs `duplicate` on an ACK of `SND.UNA`
     that may tell of a loss (`TellsOfLoss`) with data in flight, or leaves the row unchanged.
   - When `0 < sack_len`, SACK is agreed, and `ack` lies in
     `[self2.send.una, self3.send.max]`, calls `enter_sack_recovery`
     (`AcceptAckRecovery`).
   - Records `has_rx_ack_window` and `last_rx_ack_window`, and runs
     `take_window` when `ack` lies in `[self2.send.una, self4.send.max]`
     (`AcceptAckWindow`).
   - Marks the first octet to go again when the window closed after the
     retransmission timer expired (`resendIntoClosed`).
   - Calls `zwp_acked` when either the prior or updated send window is zero
     (`AcceptAckZwp`).
   - Rearms the idle timer via `arm_idle` when `idle_on` answers `true`
     (`AcceptAckIdle`).
   - Finishes with `arrive.Conn.after_ack`.

`accept_ack_effect` states a run as `AcceptAckRun`. This is the only file that
unfolds `arrive.Conn.accept_ack`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Library (bind_ok_inv bind_pair_ok_inv ok_inj)

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- Updated `MAX.SND.WND` with the window the segment offers. -/
def acceptAckMaxWindow (self : conn.Conn B E) (offered : U64) : U64 :=
  if offered > self.incarnation.send.max_window then offered
  else self.incarnation.send.max_window

/-- Connection entering the non-TIME-WAIT ACK path: updates `send.max_window`
and clears `recovery_exit`. -/
def acceptAckStart (self : conn.Conn B E) (offered : U64) : conn.Conn B E :=
  { self with
    incarnation :=
      { self.incarnation with
        send := { self.incarnation.send with max_window := acceptAckMaxWindow self offered } },
    recovery_exit := none }

/-- Connection with the received ACK window recorded. -/
def acceptAckRxWindow (self : conn.Conn B E) (window : U16) : conn.Conn B E :=
  { self with
    incarnation :=
      { self.incarnation with
        has_rx_ack_window := true,
        last_rx_ack_window := window } }

/-- Whether `accept_ack` inspects SACK blocks for newly covered octets. -/
def acceptAckInspectNew (self : conn.Conn B E) (ack : U64) : Bool :=
  ((self.incarnation.send.una <= ack) && (ack <= self.incarnation.send.max)) &&
    ((!(match self.incarnation.congestion.recovery with | .Fast => true | _ => false)) ||
      (ack > self.incarnation.congestion.recover))

/-- SACK block ingestion when SACK is agreed and blocks are present. -/
inductive AcceptAckSack (self : conn.Conn B E)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize)
    (sackLen : U8) (ack offered : U64) : conn.Conn B E → Bool → Prop
  /-- SACK agreed and blocks present: runs `ingest_sack_blocks`. -/
  | ingest {newSack : Bool} {self1 : conn.Conn B E}
      (has_len : 0#u8 < sackLen)
      (sack_on : self.incarnation.agreed.sack = conn.Sack.On)
      (ingest_ok : arrive.Conn.ingest_sack_blocks iR iM eR eM (acceptAckStart self offered)
        sack sackLen (acceptAckInspectNew self ack) ack =
        ok (newSack, self1)) :
      AcceptAckSack self sack sackLen ack offered self1 newSack
  /-- No SACK blocks or SACK not agreed: keeps `acceptAckStart self offered` with
  `newSack = false`. -/
  | skip
      (no_ingest : sackLen = 0#u8 ∨ self.incarnation.agreed.sack = conn.Sack.Off) :
      AcceptAckSack self sack sackLen ack offered (acceptAckStart self offered) false

/-- ECN ECE handling on `self1` when ECN is agreed and the `ECE` flag is set. -/
inductive AcceptAckEce (self1 : conn.Conn B E) (seg : arrive.Seg) :
    conn.Conn B E → Bool → Prop
  /-- ECN agreed and `ECE` set: runs `handle_ece` and sets `eceBlock := true`. -/
  | ece {self2 : conn.Conn B E}
      (ecn_on : self1.incarnation.agreed.ecn = conn.Ecn.On)
      (has_ece : (seg.flags &&& arrive.ECE) ≠ 0#u8)
      (ece_ok : arrive.Conn.handle_ece iR iM eR eM self1 = ok self2) :
      AcceptAckEce self1 seg self2 true
  /-- ECN off or `ECE` clear: keeps `self1` and sets `eceBlock := false`. -/
  | plain
      (no_ece : self1.incarnation.agreed.ecn = conn.Ecn.Off ∨ (seg.flags &&& arrive.ECE) = 0#u8) :
      AcceptAckEce self1 seg self1 false

/-- An ACK of `SND.UNA` may tell of a loss when it has SACK blocks, or neither text nor a FIN. -/
def TellsOfLoss (self : conn.Conn B E) (seg : arrive.Seg) (sackLen : U8) : Prop :=
  (0#u8 < sackLen ∧ self.incarnation.agreed.sack = conn.Sack.On) ∨
    (seg.text = 0#usize ∧ (seg.flags &&& arrive.FIN) = 0#u8)

/-- Acknowledgment handling on `self2`: advances `SND.UNA`, processes an ACK of
`SND.UNA`, or keeps `self2`. `ecn` is the ECN state ahead of `handle_ece`. -/
inductive AcceptAckAck (self self2 : conn.Conn B E) (seg : arrive.Seg) (sackLen : U8)
    (ecn : conn.EcnState) (eceBlock newSack : Bool) (ack : U64) : conn.Conn B E → Prop
  /-- Advancing ACK in `(SND.UNA, SND.MAX]`: runs `advance_una_inner`, then
  `startEceHold`. -/
  | advance {advanced : conn.Conn B E}
      (gt_una : self2.incarnation.send.una < ack)
      (le_max : ack ≤ self2.incarnation.send.max)
      (advance_ok : arrive.Conn.advance_una_inner iR iM eR eM self2 ack seg.stamps eceBlock =
        ok advanced) :
      AcceptAckAck self self2 seg sackLen ecn eceBlock newSack ack (startEceHold ecn eceBlock advanced)
  /-- An ACK of `SND.UNA` that may tell of a loss, on a synchronized flow with data in
  flight: runs `duplicate`. -/
  | duplicate {self3 : conn.Conn B E}
      (at_una : ack = self2.incarnation.send.una)
      (tells : TellsOfLoss self seg sackLen)
      (in_flight : self2.incarnation.send.una < self2.incarnation.send.max)
      (synchronized : self2.incarnation.send.iss < self2.incarnation.send.una)
      (dup_ok : arrive.Conn.duplicate iR iM eR eM self2 seg eceBlock newSack = ok self3) :
      AcceptAckAck self self2 seg sackLen ecn eceBlock newSack ack self3
  /-- Neither an advancing ACK nor one that `duplicate` handles: keeps `self2`. -/
  | keep
      (not_advancing : ack ≤ self2.incarnation.send.una ∨ self2.incarnation.send.max < ack)
      (not_dup : ack ≠ self2.incarnation.send.una ∨ ¬ TellsOfLoss self seg sackLen ∨
        self2.incarnation.send.max ≤ self2.incarnation.send.una ∨
        self2.incarnation.send.una ≤ self2.incarnation.send.iss) :
      AcceptAckAck self self2 seg sackLen ecn eceBlock newSack ack self2

/-- Optional SACK recovery entry after processing the ACK. -/
inductive AcceptAckRecovery (self self2 self3 : conn.Conn B E) (sackLen : U8) (ack : U64)
    (eceBlock newSack : Bool) : conn.Conn B E → Prop
  /-- SACK agreed, blocks present, and `ack ∈ [self2.send.una, self3.send.max]`:
  runs `enter_sack_recovery`. -/
  | enter {self4 : conn.Conn B E}
      (has_len : 0#u8 < sackLen)
      (sack_on : self.incarnation.agreed.sack = conn.Sack.On)
      (ge_una : self2.incarnation.send.una ≤ ack)
      (le_max : ack ≤ self3.incarnation.send.max)
      (enter_ok : arrive.Conn.enter_sack_recovery iR iM eR eM self3 eceBlock
        (decide (self2.incarnation.send.una < ack)) newSack = ok self4) :
      AcceptAckRecovery self self2 self3 sackLen ack eceBlock newSack self4
  /-- Otherwise keeps `self3`. -/
  | keep
      (skip : sackLen = 0#u8 ∨ self.incarnation.agreed.sack = conn.Sack.Off ∨
        ack < self2.incarnation.send.una ∨ self3.incarnation.send.max < ack) :
      AcceptAckRecovery self self2 self3 sackLen ack eceBlock newSack self3

/-- Send window update on `self4` after recording the received ACK window. -/
inductive AcceptAckWindow (self2 self4 : conn.Conn B E) (seg : arrive.Seg) (ack offered : U64) :
    conn.Conn B E → Prop
  /-- `ack ∈ [self2.send.una, self4.send.max]`: lifts `seg.seq` and runs `take_window`. -/
  | take {position : U64} {self5 : conn.Conn B E}
      (ge_una : self2.incarnation.send.una ≤ ack)
      (le_max : ack ≤ self4.incarnation.send.max)
      (lift_ok : seq.lift_seq self4.incarnation.recv.next seg.seq = ok position)
      (take_ok : arrive.Conn.take_window iR iM eR eM (acceptAckRxWindow self4 seg.window)
        position self2.incarnation.send.una ack offered = ok self5) :
      AcceptAckWindow self2 self4 seg ack offered self5
  /-- Otherwise records only `has_rx_ack_window` and `last_rx_ack_window`. -/
  | keep
      (out_of_range : ack < self2.incarnation.send.una ∨ self4.incarnation.send.max < ack) :
      AcceptAckWindow self2 self4 seg ack offered (acceptAckRxWindow self4 seg.window)

/-- Zero-window probe acknowledgment check: runs `zwp_acked` when either the
prior or updated send window is zero. -/
inductive AcceptAckZwp (self4 self5 : conn.Conn B E) : conn.Conn B E → Prop
  /-- Either `self4` or `self5` has a zero send window: runs `zwp_acked`. -/
  | acked {self6 : conn.Conn B E}
      (zero : self4.incarnation.send.window = 0#u64 ∨ self5.incarnation.send.window = 0#u64)
      (zwp_ok : alive.Conn.zwp_acked iR iM eR eM self5 = ok self6) :
      AcceptAckZwp self4 self5 self6
  /-- Both send windows are nonzero: keeps `self5`. -/
  | keep
      (nonzero : self4.incarnation.send.window ≠ 0#u64 ∧ self5.incarnation.send.window ≠ 0#u64) :
      AcceptAckZwp self4 self5 self5

/-- With the window open before and after, the step changes nothing. -/
theorem AcceptAckZwp.of_open {self4 self5 : conn.Conn B E}
    (before : self4.incarnation.send.window ≠ 0#u64) (after : self5.incarnation.send.window ≠ 0#u64) :
    AcceptAckZwp iR iM eR eM self4 (resendIntoClosed self5) self5 := by
  rw [resendIntoClosed_open after]
  exact .keep ⟨before, after⟩

/-- Idle timer rearming tail: runs `arm_idle` when `idle_on` answers `true`, or
keeps `self6`. -/
inductive AcceptAckIdle (self6 : conn.Conn B E) : conn.Conn B E → Prop
  /-- Keep-alives or the user timeout enabled: arms the idle timer. -/
  | on {self7 : conn.Conn B E}
      (idle_ok : alive.Conn.idle_on iR iM eR eM self6 = ok true)
      (arm_ok : alive.Conn.arm_idle iR iM eR eM self6 = ok self7) :
      AcceptAckIdle self6 self7
  /-- Neither keep-alives nor the user timeout enabled: keeps `self6`. -/
  | off
      (idle_ok : alive.Conn.idle_on iR iM eR eM self6 = ok false) :
      AcceptAckIdle self6 self6

/-- What a run of `arrive.Conn.accept_ack` produces. -/
inductive AcceptAckRun (self : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize)
    (sackLen : U8) (ack : U64) : arrive.Step × conn.Conn B E → Prop
  /-- `TIME-WAIT`: records the advertised window, raises `MAX.SND.WND`, clears
  `recovery_exit`, and proceeds with `Step.Go`. -/
  | time_wait {offered : U64}
      (offered_ok : offeredBy self seg = ok offered)
      (is_time_wait : self.incarnation.state = conn.State.TimeWait) :
      AcceptAckRun self seg sack sackLen ack
        (arrive.Step.Go, acceptAckRxWindow (acceptAckStart self offered) seg.window)
  /-- Any other state: runs the SACK, ECN, ACK, recovery, window, ZWP, idle,
  and `after_ack` steps in sequence. -/
  | active {offered : U64} {newSack eceBlock : Bool}
      {self1 self2 self3 self4 self5 self6 self7 : conn.Conn B E}
      {out : arrive.Step × conn.Conn B E}
      (offered_ok : offeredBy self seg = ok offered)
      (not_time_wait : self.incarnation.state ≠ conn.State.TimeWait)
      (sack_step : AcceptAckSack iR iM eR eM self sack sackLen ack offered self1 newSack)
      (ece_step : AcceptAckEce iR iM eR eM self1 seg self2 eceBlock)
      (ack_step : AcceptAckAck iR iM eR eM self self2 seg sackLen self1.incarnation.ecn eceBlock
        newSack ack self3)
      (recovery_step : AcceptAckRecovery iR iM eR eM self self2 self3 sackLen ack
        eceBlock newSack self4)
      (window_step : AcceptAckWindow iR iM eR eM self2 self4 seg ack offered self5)
      (zwp_step : AcceptAckZwp iR iM eR eM self4 (resendIntoClosed self5) self6)
      (idle_step : AcceptAckIdle iR iM eR eM self6 self7)
      (after_ok : arrive.Conn.after_ack iR iM eR eM self7 = ok out) :
      AcceptAckRun self seg sack sackLen ack out

private def isTimeWait : conn.State → Bool
  | .TimeWait => true
  | _ => false

private def isSackOn : conn.Sack → Bool
  | .Off => false
  | .On => true

private def isEcnOn : conn.Ecn → Bool
  | .Off => false
  | .On => true

private def eceFlag (self1 : conn.Conn B E) (flags : U8) : Bool :=
  isEcnOn self1.incarnation.agreed.ecn && ((flags &&& arrive.ECE) != 0#u8)

private theorem isTimeWait_true_iff (s : conn.State) :
    isTimeWait s = true ↔ s = conn.State.TimeWait := by
  cases s <;> simp [isTimeWait]

private theorem isTimeWait_false_iff (s : conn.State) :
    isTimeWait s = false ↔ s ≠ conn.State.TimeWait := by
  cases s <;> simp [isTimeWait]

private theorem isSackOn_true_iff (s : conn.Sack) :
    isSackOn s = true ↔ s = conn.Sack.On := by
  cases s <;> simp [isSackOn]

private theorem sackOff_of_ne_on (s : conn.Sack) :
    s ≠ conn.Sack.On ↔ s = conn.Sack.Off := by
  cases s <;> simp

private theorem isEcnOn_true_iff (e : conn.Ecn) :
    isEcnOn e = true ↔ e = conn.Ecn.On := by
  cases e <;> simp [isEcnOn]

private theorem u8_not_pos_iff (x : U8) : ¬ (x > 0#u8) ↔ x = 0#u8 := by
  constructor
  · intro h
    have hle : x.val ≤ (0#u8).val := Nat.le_of_not_lt h
    have h0 : (0#u8).val = 0 := rfl
    rw [h0] at hle
    exact UScalar.eq_of_val_eq (Nat.eq_zero_of_le_zero hle)
  · intro h
    subst h
    exact Nat.lt_irrefl _

private theorem eceFlag_true_iff (self1 : conn.Conn B E) (flags : U8) :
    eceFlag self1 flags = true ↔
      (self1.incarnation.agreed.ecn = conn.Ecn.On ∧ (flags &&& arrive.ECE) ≠ 0#u8) := by
  unfold eceFlag
  simp only [Bool.and_eq_true, bne_iff_ne, isEcnOn_true_iff]

private theorem eceFlag_false_iff (self1 : conn.Conn B E) (flags : U8) :
    eceFlag self1 flags = false ↔
      (self1.incarnation.agreed.ecn = conn.Ecn.Off ∨ (flags &&& arrive.ECE) = 0#u8) := by
  unfold eceFlag
  cases he : self1.incarnation.agreed.ecn <;>
    by_cases h0 : (flags &&& arrive.ECE) = 0#u8 <;> simp [isEcnOn, h0]

private theorem maxWindow_eq (self : conn.Conn B E) (offered : U64) :
    (if offered > self.incarnation.send.max_window then ok offered
      else ok self.incarnation.send.max_window) = ok (acceptAckMaxWindow self offered) := by
  unfold acceptAckMaxWindow
  by_cases h : offered > self.incarnation.send.max_window <;>
    simp only [h, ↓reduceIte]

private def sackBody (self : conn.Conn B E)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize)
    (sackLen : U8) (ack offered : U64) : Result (conn.Conn B E × Bool) :=
  if (sackLen > 0#u8) && isSackOn self.incarnation.agreed.sack then do
    let (newSack, self1) ← arrive.Conn.ingest_sack_blocks iR iM eR eM
      (acceptAckStart self offered) sack sackLen (acceptAckInspectNew self ack) ack
    ok (self1, newSack)
  else ok (acceptAckStart self offered, false)

private def eceBody (self1 : conn.Conn B E) (eceBlock : Bool) : Result (conn.Conn B E) :=
  if eceBlock then arrive.Conn.handle_ece iR iM eR eM self1
  else ok self1

private def tellsFlag (self : conn.Conn B E) (seg : arrive.Seg) (sackLen : U8) : Bool :=
  ((sackLen > 0#u8) && isSackOn self.incarnation.agreed.sack) ||
    ((seg.text = 0#usize) && (¬ ((seg.flags &&& arrive.FIN) != 0#u8)))

private theorem tellsFlag_iff (self : conn.Conn B E) (seg : arrive.Seg) (sackLen : U8) :
    tellsFlag self seg sackLen = true ↔ TellsOfLoss self seg sackLen := by
  simp only [tellsFlag, TellsOfLoss, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    isSackOn_true_iff, Bool.not_eq_true, bne_eq_false_iff_eq, gt_iff_lt]

private def ackBody (self self2 : conn.Conn B E) (seg : arrive.Seg) (sackLen : U8) (ecn : conn.EcnState)
    (eceBlock newSack : Bool) (ack : U64) : Result (conn.Conn B E) :=
  if (self2.incarnation.send.una < ack) && (ack <= self2.incarnation.send.max) then do
    let advanced ← arrive.Conn.advance_una_inner iR iM eR eM self2 ack seg.stamps eceBlock
    ok (startEceHold ecn eceBlock advanced)
  else
    if (((ack = self2.incarnation.send.una) && tellsFlag self seg sackLen) &&
        (self2.incarnation.send.max > self2.incarnation.send.una)) &&
        (self2.incarnation.send.una > self2.incarnation.send.iss) then
      arrive.Conn.duplicate iR iM eR eM self2 seg eceBlock newSack
    else ok self2

private def recoveryBody (self self2 self3 : conn.Conn B E) (sackLen : U8) (ack : U64)
    (eceBlock newSack : Bool) : Result (conn.Conn B E) :=
  if (sackLen > 0#u8) && isSackOn self.incarnation.agreed.sack then
    if self2.incarnation.send.una <= ack then
      if ack <= self3.incarnation.send.max then
        arrive.Conn.enter_sack_recovery iR iM eR eM self3 eceBlock
          (self2.incarnation.send.una < ack) newSack
      else ok self3
    else ok self3
  else ok self3

private def windowBody (self2 self4 : conn.Conn B E) (seg : arrive.Seg)
    (ack offered : U64) : Result (conn.Conn B E) :=
  if (self2.incarnation.send.una <= ack) && (ack <= self4.incarnation.send.max) then do
    let position ← seq.lift_seq self4.incarnation.recv.next seg.seq
    arrive.Conn.take_window iR iM eR eM (acceptAckRxWindow self4 seg.window)
      position self2.incarnation.send.una ack offered
  else ok (acceptAckRxWindow self4 seg.window)

private def zwpBody (self4 self5 : conn.Conn B E) : Result (conn.Conn B E) :=
  if (self4.incarnation.send.window = 0#u64) || (self5.incarnation.send.window = 0#u64) then
    alive.Conn.zwp_acked iR iM eR eM self5
  else ok self5

private def idleBody (self6 : conn.Conn B E) : Result (conn.Conn B E) := do
  let b ← alive.Conn.idle_on iR iM eR eM self6
  if b then alive.Conn.arm_idle iR iM eR eM self6 else ok self6

private def body (self : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize)
    (sackLen : U8) (ack : U64) : Result (arrive.Step × conn.Conn B E) := do
  let offered ← arrive.Conn.offered_by iR iM eR eM self seg
  if isTimeWait self.incarnation.state then
    ok (arrive.Step.Go, acceptAckRxWindow (acceptAckStart self offered) seg.window)
  else do
    let (self1, newSack) ← sackBody iR iM eR eM self sack sackLen ack offered
    let self2 ← eceBody iR iM eR eM self1 (eceFlag self1 seg.flags)
    let self3 ← ackBody iR iM eR eM self self2 seg sackLen self1.incarnation.ecn
        (eceFlag self1 seg.flags) newSack ack
    let self4 ← recoveryBody iR iM eR eM self self2 self3 sackLen ack (eceFlag self1 seg.flags) newSack
    let self5 ← windowBody iR iM eR eM self2 self4 seg ack offered
    let self6 ← zwpBody iR iM eR eM self4 (resendIntoClosed self5)
    let self7 ← idleBody iR iM eR eM self6
    arrive.Conn.after_ack iR iM eR eM self7

private theorem accept_ack_body (self : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize)
    (sackLen : U8) (ack : U64) :
    arrive.Conn.accept_ack iR iM eR eM self seg sack sackLen ack =
      body iR iM eR eM self seg sack sackLen ack := by
  unfold arrive.Conn.accept_ack body
  rw [offered_by_congr iR iM eR eM (self := self)
    (other := { self with recovery_exit := none }) seg rfl]
  refine congrArg
    (fun k => Std.bind (arrive.Conn.offered_by iR iM eR eM self seg) k)
    (funext fun offered => ?_)
  rw [maxWindow_eq self offered, bind_ok]
  refine (congrArg (fun m => Std.bind m _)
    (?_ : _ = ok (self.incarnation.state, isTimeWait self.incarnation.state))).trans ?_
  · cases self.incarnation.state <;> rfl
  rw [bind_ok]
  simp only [uncurry_apply_pair]
  cases isTimeWait self.incarnation.state
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine (congrArg (fun m => Std.bind m _)
      (?_ : _ = ok (self.incarnation.agreed.sack, isSackOn self.incarnation.agreed.sack))).trans ?_
    · cases self.incarnation.agreed.sack <;> rfl
    rw [bind_ok]
    simp only [uncurry_apply_pair]
    refine (congrArg (fun m => Std.bind m _)
      (?_ : _ = sackBody iR iM eR eM self sack sackLen ack offered)).trans ?_
    · unfold sackBody acceptAckStart acceptAckInspectNew
      cases hrec : self.incarnation.congestion.recovery
      · have hcong : { self.incarnation.congestion with recovery := congestion.Recovery.None } =
            self.incarnation.congestion := by rw [← hrec]
        simp only [bind_ok, uncurry_apply_pair, hcong, Bool.false_eq_true, not_false_eq_true,
          decide_true, Bool.not_false]
      · have hcong : { self.incarnation.congestion with recovery := congestion.Recovery.Fast } =
            self.incarnation.congestion := by rw [← hrec]
        simp only [bind_ok, uncurry_apply_pair, hcong, not_true_eq_false, decide_false,
          Bool.not_true]
      · have hcong : { self.incarnation.congestion with recovery := congestion.Recovery.Timeout } =
            self.incarnation.congestion := by rw [← hrec]
        simp only [bind_ok, uncurry_apply_pair, hcong, Bool.false_eq_true, not_false_eq_true,
          decide_true, Bool.not_false]
    refine congrArg (fun k => Std.bind (sackBody iR iM eR eM self sack sackLen ack offered) k)
      (funext fun p => ?_)
    rcases p with ⟨self1, newSack⟩
    simp only [uncurry_apply_pair]
    refine (congrArg (fun m => Std.bind m _)
      (?_ : _ = ok (self1.incarnation.agreed.ecn, isEcnOn self1.incarnation.agreed.ecn))).trans ?_
    · cases self1.incarnation.agreed.ecn <;> rfl
    rw [bind_ok]
    simp only [uncurry_apply_pair]
    rw [TcpLayerHas.has_eq, bind_ok]
    refine (congrArg (fun m => Std.bind m _)
      (?_ : _ = eceBody iR iM eR eM self1 (eceFlag self1 seg.flags))).trans ?_
    · unfold eceBody eceFlag
      rfl
    refine congrArg
      (fun k => Std.bind (eceBody iR iM eR eM self1 (eceFlag self1 seg.flags)) k)
      (funext fun self2 => ?_)
    refine (congrArg (fun m => Std.bind m _)
      (?_ : _ = ackBody iR iM eR eM self self2 seg sackLen self1.incarnation.ecn
        (eceFlag self1 seg.flags) newSack ack)).trans ?_
    · unfold ackBody eceFlag
      by_cases hadv : ((self2.incarnation.send.una < ack) &&
          (ack <= self2.incarnation.send.max)) = true
      · simp only [hadv, ↓reduceIte]
        exact congrArg (fun k => Std.bind (arrive.Conn.advance_una_inner iR iM eR eM self2 ack
          seg.stamps (eceFlag self1 seg.flags)) k)
          (funext fun advanced => start_ece_hold_eq iR iM eR eM _ (eceFlag self1 seg.flags) advanced)
      · simp only [hadv, Bool.false_eq_true, ↓reduceIte]
        rw [TcpLayerHas.has_eq, bind_ok]
        rfl
    refine congrArg
      (fun k => Std.bind (ackBody iR iM eR eM self self2 seg sackLen self1.incarnation.ecn
        (eceFlag self1 seg.flags) newSack ack) k)
      (funext fun self3 => ?_)
    refine (congrArg (fun m => Std.bind m _)
      (?_ : _ = recoveryBody iR iM eR eM self self2 self3 sackLen ack
        (eceFlag self1 seg.flags) newSack)).trans ?_
    · unfold recoveryBody eceFlag
      rfl
    refine congrArg
      (fun k => Std.bind
        (recoveryBody iR iM eR eM self self2 self3 sackLen ack (eceFlag self1 seg.flags) newSack) k)
      (funext fun self4 => ?_)
    refine (congrArg (fun m => Std.bind m _)
      (?_ : _ = windowBody iR iM eR eM self2 self4 seg ack offered)).trans ?_
    · unfold windowBody acceptAckRxWindow
      rfl
    refine congrArg (fun k => Std.bind (windowBody iR iM eR eM self2 self4 seg ack offered) k)
      (funext fun self5 => ?_)
    rw [resend_into_closed_eq, bind_ok]
    refine (congrArg (fun m => Std.bind m _)
      (?_ : _ = zwpBody iR iM eR eM self4 (resendIntoClosed self5))).trans ?_
    · unfold zwpBody
      rfl
    refine congrArg (fun k => Std.bind (zwpBody iR iM eR eM self4 (resendIntoClosed self5)) k)
      (funext fun self6 => ?_)
    simp only [idleBody, Std.bind_assoc]
  · simp only [↓reduceIte]
    rfl

private theorem sackBody_iff (self : conn.Conn B E)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize)
    (sackLen : U8) (ack offered : U64) (self1 : conn.Conn B E) (newSack : Bool) :
    sackBody iR iM eR eM self sack sackLen ack offered = ok (self1, newSack) ↔
      AcceptAckSack iR iM eR eM self sack sackLen ack offered self1 newSack := by
  unfold sackBody
  constructor
  · intro h
    by_cases hcond : ((sackLen > 0#u8) && isSackOn self.incarnation.agreed.sack) = true
    · simp only [hcond, ↓reduceIte] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq, isSackOn_true_iff] at hcond
      obtain ⟨has_len, sack_on⟩ := hcond
      obtain ⟨ns, s1, hingest, hok⟩ := bind_pair_ok_inv h
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hok
      exact .ingest has_len sack_on hingest
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj h
      have hno : sackLen = 0#u8 ∨ self.incarnation.agreed.sack = conn.Sack.Off := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, isSackOn_true_iff, not_and] at hcond
        by_cases hlen : 0#u8 < sackLen
        · exact Or.inr ((sackOff_of_ne_on _).mp (hcond hlen))
        · exact Or.inl ((u8_not_pos_iff sackLen).mp hlen)
      exact .skip hno
  · intro h
    cases h with
    | ingest has_len sack_on ingest_ok =>
      have hcond : ((sackLen > 0#u8) && isSackOn self.incarnation.agreed.sack) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, isSackOn_true_iff]
        exact ⟨has_len, sack_on⟩
      simp only [hcond, ↓reduceIte, ingest_ok, bind_ok, uncurry_apply_pair]
    | skip no_ingest =>
      have hcond : ((sackLen > 0#u8) && isSackOn self.incarnation.agreed.sack) = false := by
        rcases no_ingest with rfl | hoff
        · simp
        · simp [hoff, isSackOn]
      simp only [hcond, Bool.false_eq_true, ↓reduceIte]

private theorem eceBody_iff (self1 : conn.Conn B E) (seg : arrive.Seg)
    (self2 : conn.Conn B E) (eceBlock : Bool) :
    (eceBlock = eceFlag self1 seg.flags ∧ eceBody iR iM eR eM self1 eceBlock = ok self2) ↔
      AcceptAckEce iR iM eR eM self1 seg self2 eceBlock := by
  constructor
  · rintro ⟨rfl, h⟩
    unfold eceBody at h
    cases hf : eceFlag self1 seg.flags
    · simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
      cases ok_inj h
      exact .plain ((eceFlag_false_iff self1 seg.flags).mp hf)
    · simp only [hf, ↓reduceIte] at h
      obtain ⟨ecn_on, has_ece⟩ := (eceFlag_true_iff self1 seg.flags).mp hf
      exact .ece ecn_on has_ece h
  · intro h
    unfold eceBody
    cases h with
    | ece ecn_on has_ece ece_ok =>
      have hf : eceFlag self1 seg.flags = true :=
        (eceFlag_true_iff self1 seg.flags).mpr ⟨ecn_on, has_ece⟩
      exact ⟨hf.symm, by simp only [↓reduceIte, ece_ok]⟩
    | plain no_ece =>
      have hf : eceFlag self1 seg.flags = false :=
        (eceFlag_false_iff self1 seg.flags).mpr no_ece
      exact ⟨hf.symm, by simp only [Bool.false_eq_true, ↓reduceIte]⟩

private theorem ackBody_iff (self self2 : conn.Conn B E) (seg : arrive.Seg) (sackLen : U8)
    (ecn : conn.EcnState) (eceBlock newSack : Bool) (ack : U64) (self3 : conn.Conn B E) :
    ackBody iR iM eR eM self self2 seg sackLen ecn eceBlock newSack ack = ok self3 ↔
      AcceptAckAck iR iM eR eM self self2 seg sackLen ecn eceBlock newSack ack self3 := by
  unfold ackBody
  constructor
  · intro h
    by_cases hadv : ((self2.incarnation.send.una < ack) &&
        (ack <= self2.incarnation.send.max)) = true
    · simp only [hadv, ↓reduceIte] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hadv
      obtain ⟨gt_una, le_max⟩ := hadv
      obtain ⟨advanced, advance_ok, h⟩ := bind_ok_inv h
      cases ok_inj h
      exact .advance gt_una le_max advance_ok
    · simp only [hadv, Bool.false_eq_true, ↓reduceIte] at h
      have hnot_adv : ack ≤ self2.incarnation.send.una ∨ self2.incarnation.send.max < ack := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at hadv
        by_cases hgt : self2.incarnation.send.una < ack
        · exact Or.inr (Nat.lt_of_not_le (hadv hgt))
        · exact Or.inl (Nat.le_of_not_lt hgt)
      by_cases hdup :
          ((((ack = self2.incarnation.send.una) && tellsFlag self seg sackLen) &&
            (self2.incarnation.send.max > self2.incarnation.send.una)) &&
            (self2.incarnation.send.una > self2.incarnation.send.iss)) = true
      · simp only [hdup, ↓reduceIte] at h
        simp only [Bool.and_eq_true, decide_eq_true_eq, gt_iff_lt, tellsFlag_iff] at hdup
        obtain ⟨⟨⟨at_una, tells⟩, in_flight⟩, synchronized⟩ := hdup
        exact .duplicate at_una tells in_flight synchronized h
      · simp only [hdup, Bool.false_eq_true, ↓reduceIte] at h
        cases ok_inj h
        have hnot_dup : ack ≠ self2.incarnation.send.una ∨ ¬ TellsOfLoss self seg sackLen ∨
            self2.incarnation.send.max ≤ self2.incarnation.send.una ∨
            self2.incarnation.send.una ≤ self2.incarnation.send.iss := by
          simp only [Bool.and_eq_true, decide_eq_true_eq, gt_iff_lt, tellsFlag_iff] at hdup
          by_contra known
          simp only [not_or, ne_eq, not_not] at known
          exact hdup ⟨⟨⟨known.1, known.2.1⟩, Nat.lt_of_not_le known.2.2.1⟩,
            Nat.lt_of_not_le known.2.2.2⟩
        exact .keep hnot_adv hnot_dup
  · intro h
    cases h with
    | advance gt_una le_max advance_ok =>
      have hadv : ((self2.incarnation.send.una < ack) &&
          (ack <= self2.incarnation.send.max)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨gt_una, le_max⟩
      simp only [hadv, ↓reduceIte, advance_ok, bind_ok]
    | duplicate at_una tells in_flight synchronized dup_ok =>
      have hadv : ((self2.incarnation.send.una < ack) &&
          (ack <= self2.incarnation.send.max)) = false := by
        have hnot : ¬ (self2.incarnation.send.una < ack) := by
          rw [at_una]
          exact Nat.lt_irrefl _
        simp [hnot]
      have hdup :
          ((((ack = self2.incarnation.send.una) && tellsFlag self seg sackLen) &&
            (self2.incarnation.send.max > self2.incarnation.send.una)) &&
            (self2.incarnation.send.una > self2.incarnation.send.iss)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, gt_iff_lt, tellsFlag_iff]
        exact ⟨⟨⟨at_una, tells⟩, in_flight⟩, synchronized⟩
      simp only [hadv, Bool.false_eq_true, ↓reduceIte, hdup, dup_ok]
    | keep not_advancing not_dup =>
      have hadv : ((self2.incarnation.send.una < ack) &&
          (ack <= self2.incarnation.send.max)) = false := by
        rcases not_advancing with hle | hlt
        · simp [Nat.not_lt_of_le hle]
        · simp [Nat.not_le_of_gt hlt]
      have hdup :
          ((((ack = self2.incarnation.send.una) && tellsFlag self seg sackLen) &&
            (self2.incarnation.send.max > self2.incarnation.send.una)) &&
            (self2.incarnation.send.una > self2.incarnation.send.iss)) = false := by
        rcases not_dup with elsewhere | silent | idle | opening
        · simp [elsewhere]
        · simp [Bool.eq_false_iff.mpr (mt (tellsFlag_iff self seg sackLen).mp silent)]
        · simp [Nat.not_lt_of_le idle]
        · simp [Nat.not_lt_of_le opening]
      simp only [hadv, hdup, Bool.false_eq_true, ↓reduceIte]

private theorem recoveryBody_iff (self self2 self3 : conn.Conn B E) (sackLen : U8) (ack : U64)
    (eceBlock newSack : Bool) (self4 : conn.Conn B E) :
    recoveryBody iR iM eR eM self self2 self3 sackLen ack eceBlock newSack = ok self4 ↔
      AcceptAckRecovery iR iM eR eM self self2 self3 sackLen ack eceBlock newSack self4 := by
  unfold recoveryBody
  constructor
  · intro h
    by_cases hsack : ((sackLen > 0#u8) && isSackOn self.incarnation.agreed.sack) = true
    · simp only [hsack, ↓reduceIte] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq, isSackOn_true_iff] at hsack
      obtain ⟨has_len, sack_on⟩ := hsack
      by_cases huna : self2.incarnation.send.una <= ack
      · simp only [huna, ↓reduceIte] at h
        by_cases hmax : ack <= self3.incarnation.send.max
        · simp only [hmax, ↓reduceIte] at h
          exact .enter has_len sack_on huna hmax h
        · simp only [hmax, ↓reduceIte] at h
          cases ok_inj h
          exact .keep (Or.inr (Or.inr (Or.inr (Nat.lt_of_not_le hmax))))
      · simp only [huna, ↓reduceIte] at h
        cases ok_inj h
        exact .keep (Or.inr (Or.inr (Or.inl (Nat.lt_of_not_le huna))))
    · simp only [hsack, Bool.false_eq_true, ↓reduceIte] at h
      cases ok_inj h
      simp only [Bool.and_eq_true, decide_eq_true_eq, isSackOn_true_iff, not_and] at hsack
      by_cases hlen : 0#u8 < sackLen
      · exact .keep (Or.inr (Or.inl ((sackOff_of_ne_on _).mp (hsack hlen))))
      · exact .keep (Or.inl ((u8_not_pos_iff sackLen).mp hlen))
  · intro h
    cases h with
    | enter has_len sack_on ge_una le_max enter_ok =>
      have hsack : ((sackLen > 0#u8) && isSackOn self.incarnation.agreed.sack) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, isSackOn_true_iff]
        exact ⟨has_len, sack_on⟩
      have huna : self2.incarnation.send.una <= ack := ge_una
      have hmax : ack <= self3.incarnation.send.max := le_max
      simp only [hsack, huna, hmax, ↓reduceIte, enter_ok]
    | keep skip =>
      rcases skip with rfl | hoff | hlt_una | hgt_max
      · simp
      · simp [hoff, isSackOn]
      · have hnot : ¬ (self2.incarnation.send.una <= ack) := Nat.not_le_of_gt hlt_una
        by_cases hsack : ((sackLen > 0#u8) && isSackOn self.incarnation.agreed.sack) = true
        · simp only [hsack, hnot, ↓reduceIte]
        · simp only [hsack, Bool.false_eq_true, ↓reduceIte]
      · have hnot : ¬ (ack <= self3.incarnation.send.max) := Nat.not_le_of_gt hgt_max
        by_cases hsack : ((sackLen > 0#u8) && isSackOn self.incarnation.agreed.sack) = true
        · by_cases huna : self2.incarnation.send.una <= ack
          · simp only [hsack, huna, hnot, ↓reduceIte]
          · simp only [hsack, huna, ↓reduceIte]
        · simp only [hsack, Bool.false_eq_true, ↓reduceIte]

private theorem windowBody_iff (self2 self4 : conn.Conn B E) (seg : arrive.Seg)
    (ack offered : U64) (self5 : conn.Conn B E) :
    windowBody iR iM eR eM self2 self4 seg ack offered = ok self5 ↔
      AcceptAckWindow iR iM eR eM self2 self4 seg ack offered self5 := by
  unfold windowBody
  constructor
  · intro h
    by_cases hcond : ((self2.incarnation.send.una <= ack) &&
        (ack <= self4.incarnation.send.max)) = true
    · simp only [hcond, ↓reduceIte] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨ge_una, le_max⟩ := hcond
      obtain ⟨position, lift_ok, take_ok⟩ := bind_ok_inv h
      exact .take ge_una le_max lift_ok take_ok
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h
      cases ok_inj h
      simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at hcond
      by_cases huna : self2.incarnation.send.una ≤ ack
      · exact .keep (Or.inr (Nat.lt_of_not_le (hcond huna)))
      · exact .keep (Or.inl (Nat.lt_of_not_le huna))
  · intro h
    cases h with
    | take ge_una le_max lift_ok take_ok =>
      have hcond : ((self2.incarnation.send.una <= ack) &&
          (ack <= self4.incarnation.send.max)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨ge_una, le_max⟩
      simp only [hcond, ↓reduceIte, lift_ok, bind_ok, take_ok]
    | keep out_of_range =>
      have hcond : ((self2.incarnation.send.una <= ack) &&
          (ack <= self4.incarnation.send.max)) = false := by
        rcases out_of_range with hlt | hgt
        · simp [Nat.not_le_of_gt hlt]
        · simp [Nat.not_le_of_gt hgt]
      simp only [hcond, Bool.false_eq_true, ↓reduceIte]

private theorem zwpBody_iff (self4 self5 self6 : conn.Conn B E) :
    zwpBody iR iM eR eM self4 self5 = ok self6 ↔
      AcceptAckZwp iR iM eR eM self4 self5 self6 := by
  unfold zwpBody
  constructor
  · intro h
    by_cases hcond : ((self4.incarnation.send.window = 0#u64) ||
        (self5.incarnation.send.window = 0#u64)) = true
    · simp only [hcond, ↓reduceIte] at h
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hcond
      exact .acked hcond h
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h
      cases ok_inj h
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hcond
      exact .keep hcond
  · intro h
    cases h with
    | acked zero zwp_ok =>
      have hcond : ((self4.incarnation.send.window = 0#u64) ||
          (self5.incarnation.send.window = 0#u64)) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        exact zero
      simp only [hcond, ↓reduceIte, zwp_ok]
    | keep nonzero =>
      obtain ⟨hn4, hn5⟩ := nonzero
      have hcond : ((self4.incarnation.send.window = 0#u64) ||
          (self5.incarnation.send.window = 0#u64)) = false := by
        simp [hn4, hn5]
      simp only [hcond, Bool.false_eq_true, ↓reduceIte]

private theorem idleBody_iff (self6 self7 : conn.Conn B E) :
    idleBody iR iM eR eM self6 = ok self7 ↔ AcceptAckIdle iR iM eR eM self6 self7 := by
  unfold idleBody
  constructor
  · intro h
    obtain ⟨b, idle_ok, h⟩ := bind_ok_inv h
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases ok_inj h
      exact .off idle_ok
    · simp only [↓reduceIte] at h
      exact .on idle_ok h
  · intro h
    cases h with
    | on idle_ok arm_ok =>
      simp only [idle_ok, bind_ok, ↓reduceIte, arm_ok]
    | off idle_ok =>
      simp only [idle_ok, bind_ok, Bool.false_eq_true, ↓reduceIte]

theorem accept_ack_to_run {self : conn.Conn B E} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sackLen : U8} {ack : U64} {out : arrive.Step × conn.Conn B E}
    (h : arrive.Conn.accept_ack iR iM eR eM self seg sack sackLen ack = ok out) :
    AcceptAckRun iR iM eR eM self seg sack sackLen ack out := by
  rw [accept_ack_body] at h
  unfold body at h
  obtain ⟨offered, offered_ok, h⟩ := bind_ok_inv h
  rw [offered_by_eq] at offered_ok
  cases htw : isTimeWait self.incarnation.state
  · simp only [htw, Bool.false_eq_true, ↓reduceIte] at h
    have not_tw : self.incarnation.state ≠ conn.State.TimeWait :=
      (isTimeWait_false_iff self.incarnation.state).mp htw
    obtain ⟨self1, newSack, hsack, h⟩ := bind_pair_ok_inv h
    obtain ⟨self2, hece, h⟩ := bind_ok_inv h
    obtain ⟨self3, hack, h⟩ := bind_ok_inv h
    obtain ⟨self4, hrec, h⟩ := bind_ok_inv h
    obtain ⟨self5, hwin, h⟩ := bind_ok_inv h
    obtain ⟨self6, hzwp, h⟩ := bind_ok_inv h
    obtain ⟨self7, hidle, hafter⟩ := bind_ok_inv h
    exact .active offered_ok not_tw
      ((sackBody_iff iR iM eR eM self sack sackLen ack offered self1 newSack).mp hsack)
      ((eceBody_iff iR iM eR eM self1 seg self2 _).mp ⟨rfl, hece⟩)
      ((ackBody_iff iR iM eR eM self self2 seg sackLen _ _ newSack ack self3).mp hack)
      ((recoveryBody_iff iR iM eR eM self self2 self3 sackLen ack _ newSack self4).mp hrec)
      ((windowBody_iff iR iM eR eM self2 self4 seg ack offered self5).mp hwin)
      ((zwpBody_iff iR iM eR eM self4 (resendIntoClosed self5) self6).mp hzwp)
      ((idleBody_iff iR iM eR eM self6 self7).mp hidle)
      hafter
  · simp only [htw, ↓reduceIte] at h
    cases ok_inj h
    exact .time_wait offered_ok ((isTimeWait_true_iff self.incarnation.state).mp htw)

theorem accept_ack_of_run {self : conn.Conn B E} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sackLen : U8} {ack : U64} {res : arrive.Step × conn.Conn B E}
    (run : AcceptAckRun iR iM eR eM self seg sack sackLen ack res) :
    arrive.Conn.accept_ack iR iM eR eM self seg sack sackLen ack = ok res := by
  rw [accept_ack_body]
  unfold body
  rw [offered_by_eq]
  cases run with
  | time_wait offered_ok is_time_wait =>
    have htw : isTimeWait self.incarnation.state = true :=
      (isTimeWait_true_iff self.incarnation.state).mpr is_time_wait
    simp only [offered_ok, bind_ok, htw, ↓reduceIte]
  | @active offered newSack eceBlock self1 self2 self3 self4 self5 self6 self7 out
      offered_ok not_time_wait sack_step ece_step ack_step recovery_step window_step
      zwp_step idle_step after_ok =>
    have htw : isTimeWait self.incarnation.state = false :=
      (isTimeWait_false_iff self.incarnation.state).mpr not_time_wait
    have hsack := (sackBody_iff iR iM eR eM self sack sackLen ack offered self1 newSack).mpr sack_step
    obtain ⟨hece_flag, hece⟩ := (eceBody_iff iR iM eR eM self1 seg self2 eceBlock).mpr ece_step
    have hack := (ackBody_iff iR iM eR eM self self2 seg sackLen _ eceBlock newSack ack self3).mpr ack_step
    have hrec :=
      (recoveryBody_iff iR iM eR eM self self2 self3 sackLen ack eceBlock newSack self4).mpr recovery_step
    have hwin := (windowBody_iff iR iM eR eM self2 self4 seg ack offered self5).mpr window_step
    have hzwp := (zwpBody_iff iR iM eR eM self4 (resendIntoClosed self5) self6).mpr zwp_step
    have hidle := (idleBody_iff iR iM eR eM self6 self7).mpr idle_step
    simp only [offered_ok, bind_ok, htw, Bool.false_eq_true, ↓reduceIte, hsack, uncurry_apply_pair]
    rw [← hece_flag]
    simp only [hece, bind_ok, hack, hrec, hwin, hzwp, hidle, after_ok]

/-- What `accept_ack` runs after the entry into recovery, as the translated code has it: the window
update, the first octet marked to go again, the answer to a zero-window probe, the idle timer and
`after_ack`. -/
abbrev AcceptAckRest (self2 self4 : conn.Conn B E) (seg : arrive.Seg) (ack offered : U64) :
    Result (arrive.Step × conn.Conn B E) := do
  let self5 ←
    if (self2.incarnation.send.una <= ack) && (ack <= self4.incarnation.send.max) then do
      let position ← seq.lift_seq self4.incarnation.recv.next seg.seq
      arrive.Conn.take_window iR iM eR eM (acceptAckRxWindow self4 seg.window)
        position self2.incarnation.send.una ack offered
    else ok (acceptAckRxWindow self4 seg.window)
  let self6 ←
    if self5.incarnation.send.window = 0#u64 then
      arrive.Conn.resend_into_closed iR iM eR eM self5
    else ok self5
  let self7 ←
    if (self4.incarnation.send.window = 0#u64) || (self6.incarnation.send.window = 0#u64) then
      alive.Conn.zwp_acked iR iM eR eM self6
    else ok self6
  let on ← alive.Conn.idle_on iR iM eR eM self7
  let self8 ← if on then alive.Conn.arm_idle iR iM eR eM self7 else ok self7
  arrive.Conn.after_ack iR iM eR eM self8

/-- A run of these steps, read back as the steps of `AcceptAckRun`. -/
theorem accept_ack_rest_inv {self2 self4 : conn.Conn B E} {seg : arrive.Seg} {ack offered : U64}
    {out : arrive.Step × conn.Conn B E}
    (h : AcceptAckRest iR iM eR eM self2 self4 seg ack offered = ok out) :
    ∃ self5 self6 self7, AcceptAckWindow iR iM eR eM self2 self4 seg ack offered self5 ∧
      AcceptAckZwp iR iM eR eM self4 (resendIntoClosed self5) self6 ∧
      AcceptAckIdle iR iM eR eM self6 self7 ∧ arrive.Conn.after_ack iR iM eR eM self7 = ok out := by
  obtain ⟨self5, window, h⟩ := bind_ok_inv h
  rw [resend_into_closed_eq, bind_ok] at h
  obtain ⟨self6, zwp, h⟩ := bind_ok_inv h
  obtain ⟨on, idle_ok, h⟩ := bind_ok_inv h
  obtain ⟨self7, arm, after⟩ := bind_ok_inv h
  refine ⟨self5, self6, self7, (windowBody_iff iR iM eR eM self2 self4 seg ack offered self5).mp window,
    (zwpBody_iff iR iM eR eM self4 (resendIntoClosed self5) self6).mp zwp,
    (idleBody_iff iR iM eR eM self6 self7).mp ?_, after⟩
  unfold idleBody
  rw [idle_ok, bind_ok]
  exact arm

/-- The effect lemma of `Conn::accept_ack`. -/
theorem accept_ack_effect (self : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize)
    (sackLen : U8) (ack : U64) (out : arrive.Step × conn.Conn B E) :
    arrive.Conn.accept_ack iR iM eR eM self seg sack sackLen ack = ok out ↔
      AcceptAckRun iR iM eR eM self seg sack sackLen ack out :=
  ⟨accept_ack_to_run iR iM eR eM, accept_ack_of_run iR iM eR eM⟩

/-- Every run of `AcceptAckSack` yields the same connection and `newSack` flag. -/
theorem AcceptAckSack.det {self : conn.Conn B E}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sackLen : U8} {ack offered : U64}
    {out1 out2 : conn.Conn B E} {ns1 ns2 : Bool}
    (h1 : AcceptAckSack iR iM eR eM self sack sackLen ack offered out1 ns1)
    (h2 : AcceptAckSack iR iM eR eM self sack sackLen ack offered out2 ns2) :
    out1 = out2 ∧ ns1 = ns2 :=
  Library.ok_pair_inj
    (((sackBody_iff iR iM eR eM self sack sackLen ack offered out1 ns1).mpr h1).symm.trans
      ((sackBody_iff iR iM eR eM self sack sackLen ack offered out2 ns2).mpr h2))

/-- Every run of `AcceptAckEce` yields the same connection and `eceBlock` flag. -/
theorem AcceptAckEce.det {self1 : conn.Conn B E} {seg : arrive.Seg}
    {out1 out2 : conn.Conn B E} {ece1 ece2 : Bool}
    (h1 : AcceptAckEce iR iM eR eM self1 seg out1 ece1)
    (h2 : AcceptAckEce iR iM eR eM self1 seg out2 ece2) :
    out1 = out2 ∧ ece1 = ece2 := by
  obtain ⟨hf1, hb1⟩ := (eceBody_iff iR iM eR eM self1 seg out1 ece1).mpr h1
  obtain ⟨hf2, hb2⟩ := (eceBody_iff iR iM eR eM self1 seg out2 ece2).mpr h2
  have hece : ece1 = ece2 := hf1.trans hf2.symm
  subst hece
  exact ⟨ok_inj (hb1.symm.trans hb2), rfl⟩

/-- Every run of `AcceptAckAck` yields the same connection. -/
theorem AcceptAckAck.det {self self2 : conn.Conn B E} {seg : arrive.Seg} {sackLen : U8}
    {ecn : conn.EcnState} {eceBlock newSack : Bool} {ack : U64} {out1 out2 : conn.Conn B E}
    (h1 : AcceptAckAck iR iM eR eM self self2 seg sackLen ecn eceBlock newSack ack out1)
    (h2 : AcceptAckAck iR iM eR eM self self2 seg sackLen ecn eceBlock newSack ack out2) : out1 = out2 :=
  ok_inj (((ackBody_iff iR iM eR eM self self2 seg sackLen ecn eceBlock newSack ack out1).mpr h1).symm.trans
    ((ackBody_iff iR iM eR eM self self2 seg sackLen ecn eceBlock newSack ack out2).mpr h2))

/-- Every run of `AcceptAckRecovery` yields the same connection. -/
theorem AcceptAckRecovery.det {self self2 self3 : conn.Conn B E} {sackLen : U8}
    {ack : U64} {eceBlock newSack : Bool} {out1 out2 : conn.Conn B E}
    (h1 : AcceptAckRecovery iR iM eR eM self self2 self3 sackLen ack eceBlock newSack out1)
    (h2 : AcceptAckRecovery iR iM eR eM self self2 self3 sackLen ack eceBlock newSack out2) :
    out1 = out2 :=
  ok_inj (((recoveryBody_iff iR iM eR eM self self2 self3 sackLen ack eceBlock newSack out1).mpr h1).symm.trans
    ((recoveryBody_iff iR iM eR eM self self2 self3 sackLen ack eceBlock newSack out2).mpr h2))

/-- Every run of `AcceptAckWindow` yields the same connection. -/
theorem AcceptAckWindow.det {self2 self4 : conn.Conn B E} {seg : arrive.Seg}
    {ack offered : U64} {out1 out2 : conn.Conn B E}
    (h1 : AcceptAckWindow iR iM eR eM self2 self4 seg ack offered out1)
    (h2 : AcceptAckWindow iR iM eR eM self2 self4 seg ack offered out2) : out1 = out2 :=
  ok_inj (((windowBody_iff iR iM eR eM self2 self4 seg ack offered out1).mpr h1).symm.trans
    ((windowBody_iff iR iM eR eM self2 self4 seg ack offered out2).mpr h2))

/-- Every run of `AcceptAckZwp` yields the same connection. -/
theorem AcceptAckZwp.det {self4 self5 out1 out2 : conn.Conn B E}
    (h1 : AcceptAckZwp iR iM eR eM self4 self5 out1)
    (h2 : AcceptAckZwp iR iM eR eM self4 self5 out2) : out1 = out2 :=
  ok_inj (((zwpBody_iff iR iM eR eM self4 self5 out1).mpr h1).symm.trans
    ((zwpBody_iff iR iM eR eM self4 self5 out2).mpr h2))

/-- Every run of `AcceptAckIdle` yields the same connection. -/
theorem AcceptAckIdle.det {self6 out1 out2 : conn.Conn B E}
    (h1 : AcceptAckIdle iR iM eR eM self6 out1)
    (h2 : AcceptAckIdle iR iM eR eM self6 out2) : out1 = out2 :=
  ok_inj (((idleBody_iff iR iM eR eM self6 out1).mpr h1).symm.trans
    ((idleBody_iff iR iM eR eM self6 out2).mpr h2))

/-- Every run of `arrive.Conn.accept_ack` yields the same step and connection. -/
theorem AcceptAckRun.det {self : conn.Conn B E} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sackLen : U8} {ack : U64} {out1 out2 : arrive.Step × conn.Conn B E}
    (h1 : AcceptAckRun iR iM eR eM self seg sack sackLen ack out1)
    (h2 : AcceptAckRun iR iM eR eM self seg sack sackLen ack out2) : out1 = out2 :=
  ok_inj ((accept_ack_of_run iR iM eR eM h1).symm.trans
    (accept_ack_of_run iR iM eR eM h2))

end TcpEffect
