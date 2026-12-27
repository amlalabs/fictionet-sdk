import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.AckStage.Gate.DuplicateGate
import TcpLayer.Lemmas.AckStage.Gate.OfRecoveryAcked
import TcpLayer.Lemmas.Arrive.ArriveRfc
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.DupCaps.ClearLimitedTransmitTotal
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaTimers
import TcpLayer.Effect.Arrive.AcceptAck
import TcpLayer.Effect.Arrive.EceHoldStart
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopInv TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec
open TcpLayerTopCloseArriveSyncSpec TcpLayerTopCloseArriveAckSpec
open TcpLayerTopCloseArriveCcSpec TcpLayerTopCloseArriveUnaSpec
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveAckSyncSpec

section SyncAck
variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-! # TcpLayerTopCloseArriveAckSyncSpec: the ACK stages (duplicate, SACK, advancing, Karn, timers, probe answer, stall) and their specs -/

/-- The duplicate decision reads the actual row after ECE handling. The
source test and the fresh congestion guard are both needed to start a loss. -/
def duplicateAckTest (before : conn.Conn B E) (seg : arrive.Seg) (ack : U64) : Bool :=
  ((((ack = before.send.una) && (seg.text = 0#usize)) &&
    (¬ ((seg.flags &&& arrive.FIN) != 0#u8))) && (before.send.max > before.send.una)) &&
      (before.send.una > before.send.iss)

theorem duplicateAckTest_iff {before : conn.Conn B E} {seg : arrive.Seg} {ack : U64} :
    duplicateAckTest before seg ack = true ↔
      TcpEffect.AckOfFlight before ack ∧ seg.text = 0#usize ∧ seg.flags &&& arrive.FIN = 0#u8 := by
  simp only [duplicateAckTest, TcpEffect.AckOfFlight, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true, bne_eq_false_iff_eq, gt_iff_lt, UScalar.lt_equiv]
  tauto

/-- Source guard for entering fast recovery on a duplicate ACK. -/
def DuplicateAckEntry (before : conn.Conn B E) (seg : arrive.Seg) (ack : U64) : Prop :=
  duplicateAckTest before seg ack = true ∧ DuplicateFirstGuard before seg.window

theorem duplicateAckEntry_iff {before : conn.Conn B E} {seg : arrive.Seg} {ack : U64} :
    DuplicateAckEntry before seg ack ↔
      TcpEffect.AckOfFlight before ack ∧ DuplicateRetransmits before seg :=
  ⟨fun ⟨test, guard⟩ => have ⟨runs, text, fin⟩ := duplicateAckTest_iff.mp test
      ⟨runs, guard.retransmits text fin⟩,
    fun ⟨runs, first⟩ =>
      ⟨duplicateAckTest_iff.mpr ⟨runs, first.1.no_text, first.1.no_fin⟩, first.guard⟩⟩

/-- What the ACK path takes from the SACK option before the ACK stage: nothing, or the answer and the
scoreboard of one run of `ingest_sack_blocks`. -/
def SackRead (before prepared : conn.Conn B E) (ack : U64)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8)
    (hasSack learned : Bool) : Prop :=
  (hasSack = false ∧ learned = false ∧ prepared.sacked = before.sacked) ∨
    (hasSack = true ∧ ∃ seed ingested : conn.Conn B E,
      seed.sacked = before.sacked ∧ seed.send.una = before.send.una ∧
      seed.send.max = before.send.max ∧
      arrive.Conn.ingest_sack_blocks iR iM eR eM seed sack sack_len
        (TcpEffect.acceptAckInspectNew before ack) ack = ok (learned, ingested) ∧
      prepared.sacked = ingested.sacked)

/-- A duplicate ACK with the same advertised window is counted by the native sender. -/
def CountedDuplicate (before : conn.Conn B E) (seg : arrive.Seg) (ack : U64) : Prop :=
  duplicateAckTest before seg ack = true ∧
    before.has_rx_ack_window = true ∧ before.last_rx_ack_window = seg.window

theorem countedDuplicate_iff {before : conn.Conn B E} {seg : arrive.Seg} {ack : U64} :
    CountedDuplicate before seg ack ↔
      TcpEffect.AckOfFlight before ack ∧ TcpEffect.CountsDuplicate before seg :=
  ⟨fun ⟨test, heard, same⟩ => have ⟨runs, text, fin⟩ := duplicateAckTest_iff.mp test
      ⟨runs, text, fin, heard, same⟩,
    fun ⟨runs, counts⟩ => ⟨duplicateAckTest_iff.mpr ⟨runs, counts.no_text, counts.no_fin⟩,
      counts.heard, counts.same_window⟩⟩

/-- Congestion and Karn outcomes of the duplicate-ACK path. -/
def AckDuplicateOutcome (before after : conn.Conn B E) (seg : arrive.Seg)
    (ack : U64) (ece : Bool) : Prop :=
  let duplicate := duplicateAckTest before seg ack
  after.karn.seq = before.karn.seq ∧ after.karn.sent_at = before.karn.sent_at ∧
  ((duplicate ≠ true ∨ ¬ DuplicateFirstGuard before seg.window) →
    after.karn.active = before.karn.active) ∧
  (duplicate = true → DuplicateFirstGuard before seg.window →
    after.resend = conn.Resend.First ∧ after.karn.active = false ∧
    after.send_cold.rxt = before.send.una ∧
    after.send_cold.loss_flight.val = before.send.max.val - before.send.una.val ∧
    after.congestion.recovery = congestion.Recovery.Fast ∧
    after.congestion.recover.val = before.send.max.val - 1 ∧
    after.congestion.mss = before.congestion.mss ∧
    after.congestion.ssthresh.val ≤ lossThresholdFor (isCubic before.settings.algorithm)
      (before.send.max.val - before.send.una.val - before.send_cold.limited_sent.val)
      before.congestion.mss.val ∧
    after.congestion.cwnd.val ≤ after.congestion.ssthresh.val + 3 * before.congestion.mss.val ∧
    (ece = false → PrevLossCap before = false →
      after.congestion.ssthresh.val = lossThresholdFor (isCubic before.settings.algorithm)
        (before.send.max.val - before.send.una.val - before.send_cold.limited_sent.val)
        before.congestion.mss.val ∧
      (before.congestion.repair = congestion.Repair.Partial →
        after.congestion.cwnd.val = dupCwnd before.settings.algorithm after.congestion.ssthresh.val
          before.congestion.mss.val))) ∧
  (duplicate = true → DuplicateFirstGuard before seg.window → PrevLossCap before = true →
    PreviousLossCapOutcome before after.congestion)

theorem ack_duplicate_after_sack (before acked next : conn.Conn B E) (seg : arrive.Seg)
    (ack : U64) (ece : Bool)
    (keptKarn : next.karn = acked.karn)
    (alreadyFast : acked.congestion.recovery = .Fast → next = acked)
    (outcome : AckDuplicateOutcome before acked seg ack ece) :
    AckDuplicateOutcome before next seg ack ece := by
  dsimp only [AckDuplicateOutcome] at outcome ⊢
  obtain ⟨seq, sent, untouched, fresh, capped⟩ := outcome
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [keptKarn]; exact seq
  · rw [keptKarn]; exact sent
  · intro guard
    rw [keptKarn]; exact untouched guard
  · intro duplicate guard
    have entered := fresh duplicate guard
    obtain ⟨_, _, _, _, fast, _⟩ := entered
    rw [alreadyFast fast]
    exact fresh duplicate guard
  · intro duplicate guard previous
    obtain ⟨_, _, _, _, fast, _⟩ := fresh duplicate guard
    rw [alreadyFast fast]
    exact capped duplicate guard previous

theorem ack_sack_stage_spec (lwE : PoolProofs.Lawful eR eM) (row : conn.Conn B E)
    (oldUna ack : U64) (hasSack ece ended newSack : Bool)
    (mask : ColdMaskSound row) (board : TcpLayerSackInv.SackBoardInv lwE row)
    (floor : seq.CYCLE.val ≤ row.send.una.val) (ceiling : row.send.max.val ≤ seq.LIMIT.val)
    (congestionOk : CongestionWf row.congestion row.cc.cubic) :
    ∃ (cm : U8) (cg : congestion.Congestion) (cc : conn.Cc) (sc : conn.SendCold)
      (resend : conn.Resend) (ecn : conn.EcnState) (re : Option conn.RecoveryExit),
      let next := { row with
        incarnation.cold_mask := cm, incarnation.congestion := cg, incarnation.cc := cc,
        incarnation.send_cold := sc, incarnation.resend := resend, incarnation.ecn := ecn,
        recovery_exit := re }
      (if hasSack then
        if oldUna ≤ ack then
          if ack ≤ row.send.max then arrive.Conn.enter_sack_recovery iR iM eR eM row ece ended newSack else ok row
        else ok row
       else ok row) = ok next ∧
      ColdMaskSound next ∧ CongestionWf cg cc.cubic ∧
      (cm.val &&& conn.COLD_DEFERRED.val) = (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      (row.congestion.recovery = .Fast → next = row) ∧
      ecn.enabled = row.ecn.enabled ∧ ecn.ece_owed = row.ecn.ece_owed ∧
      ecn.timer_hold = row.ecn.timer_hold ∧
      sc.urgent = row.send_cold.urgent ∧ sc.urgent_active = row.send_cold.urgent_active ∧
      sc.path_mss = row.send_cold.path_mss ∧ sc.ts_bytes_at = row.send_cold.ts_bytes_at ∧
      sc.ts_bytes = row.send_cold.ts_bytes ∧ sc.ts_offset = row.send_cold.ts_offset ∧
      cg.repair = row.congestion.repair ∧ cg.mss = row.congestion.mss := by
  by_cases active : hasSack = true ∧ oldUna ≤ ack ∧ ack ≤ row.send.max
  · obtain ⟨next, row1, edge, dupStep, _, run, frame, enabled, eceOwed, timerHold, wf, sound, deferred, repair,
      stopped, entered⟩ :=
      enter_sack_recovery_total iR iM eR eM lwE row ece ended newSack mask board floor ceiling congestionOk
    have unchangedFast (fast : row.congestion.recovery = .Fast) : next = row := by
      have hr1 : row1 = row := dupStep.kept iR iM eR eM (.inl fast)
      rw [← hr1]
      exact stopped (Or.inl (by rw [fast]; nofun))
    obtain ⟨dups1, credit1, mask1, hrow1, dups1Le⟩ := dupStep.exists_shape
    have fields : next.send_cold.urgent = row.send_cold.urgent ∧
        next.send_cold.urgent_active = row.send_cold.urgent_active ∧
        next.send_cold.path_mss = row.send_cold.path_mss ∧
        next.send_cold.ts_bytes_at = row.send_cold.ts_bytes_at ∧
        next.send_cold.ts_bytes = row.send_cold.ts_bytes ∧
        next.send_cold.ts_offset = row.send_cold.ts_offset := by
      by_cases short : row.incarnation.congestion.recovery ≠ .None ∨
        row.send.una.val - 1 < row.congestion.recover.val ∨
        row.send.max.val ≤ row.send.una.val ∨
        (row1.send_cold.sack_dups.val < 3 ∧ edge.val ≤ row.send.una.val)
      · rw [stopped short, hrow1]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      · have preserved := entered short
        exact ⟨preserved.urgent, preserved.urgent_active, preserved.path_mss,
          preserved.ts_bytes_at, preserved.ts_bytes, preserved.ts_offset⟩
    have mssKept : next.congestion.mss = row.congestion.mss := by
      by_cases short : row.incarnation.congestion.recovery ≠ .None ∨
        row.send.una.val - 1 < row.congestion.recover.val ∨
        row.send.max.val ≤ row.send.una.val ∨
        (row1.send_cold.sack_dups.val < 3 ∧ edge.val ≤ row.send.una.val)
      · rw [stopped short, hrow1]
      · exact (entered short).mss
    obtain ⟨urgent, urgentActive, path, bytesAt, bytes, offset⟩ := fields
    refine ⟨next.cold_mask, next.congestion, next.cc, next.send_cold, next.resend, next.ecn,
      next.recovery_exit, ?_, ?_, wf, deferred, ?_, enabled, eceOwed, timerHold, urgent, urgentActive, path, bytesAt,
      bytes, offset, repair, mssKept⟩
    · simpa only [active.1, active.2.1, active.2.2, ↓reduceIte, ← frame] using run
    · rw [← frame]; exact sound
    · rw [← frame]; exact unchangedFast
  · refine ⟨row.cold_mask, row.congestion, row.cc, row.send_cold, row.resend, row.ecn,
      row.recovery_exit, ?_, mask, congestionOk, rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    by_cases enabled : hasSack = true
    · by_cases lower : oldUna ≤ ack
      · have upper : ¬ ack ≤ row.send.max := fun upper => active ⟨enabled, lower, upper⟩
        simp only [enabled, lower, upper, ↓reduceIte]
      · simp only [enabled, lower, ↓reduceIte]
    · simp only [enabled, Bool.false_eq_true, ↓reduceIte]

/-- The SACK check left recovery unchanged: only the count, the Limited Transmit credit and
`cold_mask` may have changed, in fast recovery not the credit. -/
structure SackStageKept (row next : conn.Conn B E) : Prop where
  congestion : next.congestion = row.congestion
  resend : next.incarnation.resend = row.incarnation.resend
  ecn : next.ecn = row.ecn
  send : next.send = row.send
  sacked : next.sacked = row.sacked
  state : next.state = row.state
  karn : next.karn = row.karn
  cc : next.cc = row.cc
  agreed : next.agreed = row.agreed
  settings : next.settings = row.settings
  retrans : next.retrans = row.retrans
  recovery_exit : next.recovery_exit = row.recovery_exit
  now : next.now = row.now
  timers : next.timers = row.timers
  tw_at_far : next.tw_at_far = row.tw_at_far
  orphaned : next.orphaned = row.orphaned
  iw_bit : TcpLayerTopAckStageGate.iwBit next = TcpLayerTopAckStageGate.iwBit row
  limited : TcpLayerTopAckStageGate.LimitedMask row → TcpLayerTopAckStageGate.LimitedMask next
  fast_credit : row.congestion.recovery = .Fast →
    next.send_cold.limited_credit = row.send_cold.limited_credit
  send_cold : next.send_cold = { row.send_cold with
    sack_dups := next.send_cold.sack_dups, limited_credit := next.send_cold.limited_credit }

theorem SackStageKept.refl (row : conn.Conn B E) : SackStageKept row row :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id, fun _ => rfl, rfl⟩

theorem SackStageKept.of_dupStep {row row1 : conn.Conn B E} {ece ns : Bool}
    (h : TcpEffect.EnterSackDupStep iR iM eR eM row ece ns row1) : SackStageKept row row1 := by
  obtain ⟨-, -, limited, initial⟩ := TcpLayerTopAckStageGate.enter_sack_dup_gate iR iM eR eM h
  have fast (now : row.congestion.recovery = .Fast) :
      row1.send_cold.limited_credit = row.send_cold.limited_credit := by
    rw [h.kept iR iM eR eM (.inl now)]
  obtain ⟨_, _, _, rfl, -⟩ := h.exists_shape
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, initial, limited,
    fast, rfl⟩

/-- The optional SACK check starts recovery only on the selected in-range
ACK, with loss evidence on the scoreboard present after the ACK update. -/
structure AckSackEntry (lwE : PoolProofs.Lawful eR eM) (row next : conn.Conn B E)
    (oldUna ack : U64) (hasSack : Bool) : Prop where
  sack_on : hasSack = true
  ack_lower : oldUna ≤ ack
  ack_upper : ack ≤ row.send.max
  recovery : ∃ pre, SackStageKept row pre ∧ SackRecoveryEntry eR eM lwE pre next

def AckSackStageOutcome (lwE : PoolProofs.Lawful eR eM) (row next : conn.Conn B E)
    (oldUna ack : U64) (hasSack : Bool) : Prop :=
  SackStageKept row next ∨ AckSackEntry eR eM lwE row next oldUna ack hasSack

/-- The SACK check leaves the end of a hold alone. -/
theorem AckSackStageOutcome.hold_end {lwE : PoolProofs.Lawful eR eM} {row next : conn.Conn B E}
    {oldUna ack : U64} {hasSack : Bool}
    (outcome : AckSackStageOutcome eR eM lwE row next oldUna ack hasSack) :
    next.ecn.hold_end = row.ecn.hold_end := by
  rcases outcome with same | entry
  · rw [same.ecn]
  · obtain ⟨pre, kept, entered⟩ := entry.recovery
    rw [entered.ecn, ← kept.ecn]
    unfold TcpLayerArrive.sackEntryEcn
    split <;> rfl

theorem ack_sack_stage_outcome (lwE : PoolProofs.Lawful eR eM) {row next : conn.Conn B E}
    (oldUna ack : U64) (hasSack ece ended newSack : Bool)
    (mask : ColdMaskSound row) (board : TcpLayerSackInv.SackBoardInv lwE row)
    (floor : seq.CYCLE.val ≤ row.send.una.val) (ceiling : row.send.max.val ≤ seq.LIMIT.val)
    (congestionOk : CongestionWf row.congestion row.cc.cubic)
    (run : (if hasSack then
      if oldUna ≤ ack then
        if ack ≤ row.send.max then arrive.Conn.enter_sack_recovery iR iM eR eM row ece ended newSack else ok row
      else ok row
     else ok row) = ok next) :
    AckSackStageOutcome eR eM lwE row next oldUna ack hasSack := by
  by_cases active : hasSack = true ∧ oldUna ≤ ack ∧ ack ≤ row.send.max
  · simp only [active.1, active.2.1, active.2.2, ↓reduceIte] at run
    by_cases changed : next.congestion.recovery ≠ row.congestion.recovery
    · obtain ⟨row1, dupStep, rec⟩ :=
        enter_sack_recovery_retained_loss iR iM eR eM lwE mask board floor ceiling congestionOk run changed
      exact Or.inr {
        sack_on := active.1, ack_lower := active.2.1, ack_upper := active.2.2,
        recovery := ⟨row1, SackStageKept.of_dupStep iR iM eR eM dupStep, rec⟩ }
    · push Not at changed
      obtain ⟨out, row1, edge, dupStep, _, outRun, _, _, _, _, _, _, _, _, stops, enters⟩ :=
        enter_sack_recovery_total iR iM eR eM lwE row ece ended newSack mask board floor ceiling congestionOk
      rw [run] at outRun
      obtain rfl := TcpLayerArrive.ok_inj outRun
      by_cases short : row.incarnation.congestion.recovery ≠ .None ∨
          row.send.una.val - 1 < row.congestion.recover.val ∨
          row.send.max.val ≤ row.send.una.val ∨
          (row1.send_cold.sack_dups.val < 3 ∧ edge.val ≤ row.send.una.val)
      · rw [stops short]
        exact Or.inl (SackStageKept.of_dupStep iR iM eR eM dupStep)
      · exfalso
        have fast := (enters short).recovery
        have none : row.incarnation.congestion.recovery = .None := by
          by_contra hne; exact short (Or.inl hne)
        rw [fast, none] at changed
        cases changed
  · have hEq : next = row := by
      apply (TcpLayerArrive.ok_inj ?_).symm
      by_cases enabled : hasSack = true
      · by_cases lower : oldUna ≤ ack
        · have upper : ¬ ack ≤ row.send.max := fun upper => active ⟨enabled, lower, upper⟩
          simpa only [enabled, lower, upper, ↓reduceIte] using run
        · simpa only [enabled, lower, ↓reduceIte] using run
      · simpa only [enabled, Bool.false_eq_true, ↓reduceIte] using run
    rw [hEq]
    exact Or.inl (SackStageKept.refl row)

structure AckRoundIngest (beforeUna beforeMax beforeClock preparedCount : U64)
    (beforeSack : conn.Sack) (beforeRepair : congestion.Repair) (beforeCold : conn.SendCold)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) where
  input : conn.Conn B E
  inspect : Bool
  newUna : U64
  learned : Bool
  output : conn.Conn B E
  una : input.send.una = beforeUna
  max : input.send.max = beforeMax
  sack_on : beforeSack = .On
  clock : input.now = beforeClock
  repair : input.congestion.repair = beforeRepair
  cold : input.send_cold = beforeCold
  run : arrive.Conn.ingest_sack_blocks iR iM eR eM input sack sack_len inspect newUna =
    ok (learned, output)
  count : preparedCount = output.send_cold.ep_seg_sent

/-- The ACK stage keeps the previous send count or obtains it from SACK ingestion. -/
def AckPreRoundCount (before prepared : conn.Conn B E)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) : Prop :=
  prepared.send_cold.ep_seg_sent = before.send_cold.ep_seg_sent ∨
    Nonempty (AckRoundIngest iR iM eR eM before.send.una before.send.max before.now
      prepared.send_cold.ep_seg_sent before.agreed.sack before.congestion.repair before.send_cold
      sack sack_len)

structure AckEceInput (beforeEcn : conn.EcnState) (beforeUna beforeMax : U64)
    (beforeFin : conn.Fin) (prepared : conn.Conn B E) (ece : Bool) where
  input : conn.Conn B E
  ecn : input.ecn = beforeEcn
  una : input.send.una = beforeUna
  max : input.send.max = beforeMax
  fin : input.send.fin = beforeFin
  run : (if ece then arrive.Conn.handle_ece iR iM eR eM input else ok input) = ok prepared

/-- The window closed after an expiry on `before` took SND.NXT back to SND.UNA, so `row` owes the first
octet again (`resend_into_closed`). -/
structure ResentIntoClosed (before row : conn.Conn B E) : Prop where
  first_owed : row.incarnation.resend = .First
  closed : row.send.window = 0#u64
  expired : 0#u8 < before.retrans.retransmissions
  back : row.send.next = row.send.una
  flight : row.send.una < row.send.max
  text : 0 < row.send_buffer.len.val

theorem ResentIntoClosed.of_retrans {before other row : conn.Conn B E} (resent : ResentIntoClosed before row)
    (same : before.retrans = other.retrans) : ResentIntoClosed other row :=
  { resent with expired := same ▸ resent.expired }

theorem ResentIntoClosed.not_lost {before row : conn.Conn B E} (resent : ResentIntoClosed before row) :
    row.incarnation.resend ≠ .Lost := by
  rw [resent.first_owed]; nofun

theorem ResentIntoClosed.next_ne_max {before row : conn.Conn B E} (resent : ResentIntoClosed before row) :
    row.send.next ≠ row.send.max :=
  fun atMax => Nat.ne_of_lt resent.flight (congrArg UScalar.val (resent.back.symm.trans atMax))

/-- The SACK check uses the sender state after the advancing or duplicate ACK
step. The later window and timer updates keep the selected congestion state.
`threshold` is the `ssthresh` the stage starts from: the row's own, or the
initial value when this ACK is the first of our SYN (`TcpEffect.ackCongestion`). -/
structure AckSackStageFacts (lwE : PoolProofs.Lawful eR eM)
    (before : conn.Conn B E) (threshold : U64) (row prepared acked selected : conn.Conn B E) (seg : arrive.Seg) (ack : U64)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8)
    (hasSack ece learned : Bool) : Prop where
  ece_frame : EceAckFrame { before.congestion with ssthresh := threshold } prepared.congestion
  prepared_una : prepared.send.una = before.send.una
  prepared_max : prepared.send.max = before.send.max
  advancing : (before.send.una.val < ack.val →
    (∃ advanced, arrive.Conn.advance_una_inner iR iM eR eM prepared ack seg.stamps ece = ok advanced ∧
      acked = TcpEffect.startEceHold before.ecn ece advanced) ∧
    acked.congestion.recover = before.congestion.recover ∧
    (ack.val < before.send.max.val →
      acked.retrans.retry_since = before.now ∧ acked.retrans.retransmissions = 0#u8))
  nonadvancing : (¬ before.send.una.val < ack.val →
    AckDuplicateOutcome prepared acked seg ack ece ∧
    (¬ DuplicateAckEntry prepared seg ack →
      acked.congestion.recover = prepared.congestion.recover ∧
      acked.congestion.recovery = prepared.congestion.recovery))
  sack_run : (if hasSack then
    if before.send.una ≤ ack then
      if ack ≤ acked.send.max then
        arrive.Conn.enter_sack_recovery iR iM eR eM acked ece
          (decide (prepared.incarnation.send.una < ack)) learned
      else ok acked
    else ok acked
    else ok acked) = ok selected
  sack_outcome : AckSackStageOutcome eR eM lwE acked selected before.send.una ack hasSack
  acked_una : acked.send.una = (if before.send.una.val < ack.val then ack else before.send.una)
  acked_max : acked.send.max = before.send.max
  acked_iss : acked.send.iss = before.send.iss
  row_congestion : row.congestion = selected.congestion
  same_duplicate_entry : (DuplicateAckEntry prepared seg ack ↔ DuplicateAckEntry before seg ack)
  ece_input : Nonempty (AckEceInput iR iM eR eM before.ecn before.send.una before.send.max
    before.send.fin prepared ece)
  /-- An advance writes only the end of the hold. -/
  advancing_ecn : (before.send.una.val < ack.val →
    ∃ holdEnd : U64, acked.ecn = { prepared.ecn with hold_end := holdEnd })
  duplicate_run : (¬ before.send.una.val < ack.val →
    TcpEffect.DuplicateStage iR iM eR eM prepared prepared acked seg ack ece learned)
  sack_read : SackRead iR iM eR eM before prepared ack sack sack_len hasSack learned
  prepared_mask : ColdMaskSound prepared
  kept_board : (¬ before.send.una.val < ack.val → acked.sacked = prepared.sacked)
  pruned_board : (before.send.una.val < ack.val →
    assemble.Runs.prune_below eR eM prepared.sacked ack = ok acked.sacked ∨
      (acked.sacked = prepared.sacked ∧ prepared.sacked.len.val = 0))
  row_board : row.sacked = acked.sacked
  acked_agreed : acked.agreed = before.agreed
  row_ecn : row.ecn = selected.ecn
  row_recovery_exit : row.recovery_exit = selected.recovery_exit
  row_resend : row.incarnation.resend = selected.incarnation.resend ∨ ResentIntoClosed selected row
  row_cold : row.send_cold = selected.send_cold
  row_next : row.send.next = selected.send.next
  row_limited_bit : TcpLayerTopAckStageGate.limBit row = TcpLayerTopAckStageGate.limBit selected
  prepared_resend : prepared.incarnation.resend = before.incarnation.resend
  prepared_next : prepared.send.next = before.send.next
  prepared_cold : prepared.send_cold = { before.send_cold with ep_seg_sent := prepared.send_cold.ep_seg_sent }
  prepared_count : ((prepared.send_cold.ep_seg_sent = before.send_cold.ep_seg_sent ∨
    prepared.send_cold.ep_seg_sent = 0#u64) ∧
    prepared.now = before.now ∧ AckPreRoundCount iR iM eR eM before prepared sack sack_len)
  prepared_limited : (TcpLayerTopAckStageGate.LimitedMask before → TcpLayerTopAckStageGate.LimitedMask prepared)
  row_repair : row.congestion.repair = before.congestion.repair
  prepared_iss : prepared.send.iss = before.send.iss
  row_initial_bit : TcpLayerTopAckStageGate.iwBit row = TcpLayerTopAckStageGate.iwBit selected
  prepared_initial_bit : TcpLayerTopAckStageGate.iwBit prepared = TcpLayerTopAckStageGate.iwBit before
  prepared_seen_window : prepared.has_rx_ack_window = before.has_rx_ack_window
  prepared_window : prepared.last_rx_ack_window = before.last_rx_ack_window
  prepared_agreed : prepared.agreed = before.agreed
  row_state : row.state = before.state
  row_now : row.now = before.now
  row_fin : row.send.fin = before.send.fin
  row_settings : row.settings = before.settings
  row_closing_timer : row.timers.time_wait = before.timers.time_wait
  row_at_far : row.tw_at_far = before.tw_at_far
  row_owner : row.orphaned = before.orphaned

def AckSackStage (lwE : PoolProofs.Lawful eR eM) (before : conn.Conn B E) (threshold : U64)
    (row : conn.Conn B E)
    (seg : arrive.Seg) (ack : U64)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) : Prop :=
  let hasSack := (sack_len > 0#u8) &&
    (match before.agreed.sack with | .Off => false | .On => true)
  let ece := (match before.agreed.ecn with | .Off => false | .On => true) &&
    ((seg.flags &&& arrive.ECE) != 0#u8)
  ∃ (prepared acked selected : conn.Conn B E) (learned : Bool),
    AckSackStageFacts iR iM eR eM lwE before threshold row prepared acked selected seg ack sack sack_len
      hasSack ece learned

theorem AckSackStage.nonadvancing_initial_window
    {lwE : PoolProofs.Lawful eR eM} {before row : conn.Conn B E} {threshold : U64}
    {seg : arrive.Seg} {ack : U64} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (stage : AckSackStage iR iM eR eM lwE before threshold row seg ack sack sack_len)
    (mss : before.congestion.mss.val ≤ 65535)
    (notAdvancing : ¬ before.send.una.val < ack.val)
    (notFast : row.congestion.recovery ≠ .Fast) :
    TcpLayerTopAckStageGate.iwBit row = TcpLayerTopAckStageGate.iwBit before ∧
      row.send_cold.iw_sent = before.send_cold.iw_sent := by
  obtain ⟨prepared, acked, selected, _, facts⟩ := stage
  have frame := facts.ece_frame
  have outcome := facts.sack_outcome
  have rowCong := facts.row_congestion
  have duplicateRun := facts.duplicate_run
  have rowCold := facts.row_cold
  have prepCold := facts.prepared_cold
  have rowBit := facts.row_initial_bit
  have prepBit := facts.prepared_initial_bit
  have same : SackStageKept acked selected := by
    rcases outcome with same | entryFacts
    · exact same
    · obtain ⟨_, _, rec⟩ := entryFacts.recovery
      exact (notFast (by rw [rowCong]; exact rec.fast)).elim
  have ackedNotFast : acked.congestion.recovery ≠ .Fast := by
    rw [rowCong, same.congestion] at notFast
    exact notFast
  have ackedKeep : TcpLayerTopAckStageGate.iwBit acked = TcpLayerTopAckStageGate.iwBit prepared ∧
      acked.send_cold.iw_sent = prepared.send_cold.iw_sent := by
    obtain ⟨_, run⟩ | ⟨same, _⟩ := duplicateRun notAdvancing
    · have duplicate := TcpLayerTopAckStageGate.duplicate_gate iR iM eR eM
        prepared acked _ _ _ (by rw [frame.mss_kept]; exact mss) run
      exact (duplicate.outside_fast ackedNotFast).1
    · rw [same]
      exact ⟨rfl, rfl⟩
  exact ⟨by rw [rowBit, same.iw_bit, ackedKeep.1, prepBit],
    by rw [rowCold, same.send_cold, ackedKeep.2, prepCold]⟩

/-- Without SACK a credit after an ACK of nothing new is the one from before, or the ACK counts as
one of the first two duplicates. With SACK `enter_sack_recovery` counts. -/
theorem AckSackStage.nonadvancing_credit
    {lwE : PoolProofs.Lawful eR eM} {before row : conn.Conn B E} {threshold : U64}
    {seg : arrive.Seg} {ack : U64}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (stage : AckSackStage iR iM eR eM lwE before threshold row seg ack sack sack_len)
    (mss : before.congestion.mss.val ≤ 65535)
    (notAdvancing : ¬ before.send.una.val < ack.val)
    (notFast : row.congestion.recovery ≠ .Fast)
    (sackOff : before.agreed.sack = .Off)
    (active : row.send_cold.limited_credit ≠ 0#u8) :
    (¬ CountedDuplicate before seg ack ∧
      row.send_cold.limited_credit = before.send_cold.limited_credit) ∨
    (CountedDuplicate before seg ack ∧ row.congestion.duplicate_acks.val < 3) := by
  obtain ⟨prepared, acked, selected, _, facts⟩ := stage
  have frame := facts.ece_frame
  have prepUna := facts.prepared_una
  have prepMax := facts.prepared_max
  have rowCong := facts.row_congestion
  have duplicateRun := facts.duplicate_run
  have rowCold := facts.row_cold
  have prepCold := facts.prepared_cold
  have prepIss := facts.prepared_iss
  have prepSeen := facts.prepared_seen_window
  have prepWindow := facts.prepared_window
  have countsBack (counts : TcpEffect.CountsDuplicate prepared seg) :
      TcpEffect.CountsDuplicate before seg :=
    { counts with heard := prepSeen.symm.trans counts.heard, same_window := prepWindow.symm.trans counts.same_window }
  have countsOn (counts : TcpEffect.CountsDuplicate before seg) :
      TcpEffect.CountsDuplicate prepared seg :=
    { counts with heard := prepSeen.trans counts.heard, same_window := prepWindow.trans counts.same_window }
  have same : acked = selected := by
    have run := facts.sack_run
    simp only [sackOff, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at run
    exact TcpLayerArrive.ok_inj run
  have finalCredit : row.send_cold.limited_credit = acked.send_cold.limited_credit := by
    rw [rowCold, same]
  have finalCong : row.congestion = acked.congestion := by rw [rowCong, same]
  have prepCredit : prepared.send_cold.limited_credit = before.send_cold.limited_credit := by
    rw [prepCold]
  have atUna : TcpEffect.AckOfFlight prepared ack ↔ TcpEffect.AckOfFlight before ack := by
    unfold TcpEffect.AckOfFlight
    rw [prepUna, prepMax, prepIss]
  obtain ⟨test, run⟩ | ⟨ackedSame, carries⟩ := duplicateRun notAdvancing
  · have duplicate := TcpLayerTopAckStageGate.duplicate_gate iR iM eR eM
      prepared acked _ _ _ (by rw [frame.mss_kept]; exact mss) run
    have ackedNotFast : acked.congestion.recovery ≠ .Fast := by rw [← finalCong]; exact notFast
    have ackedCredit : acked.send_cold.limited_credit ≠ 0#u8 := by rw [← finalCredit]; exact active
    rcases (duplicate.outside_fast ackedNotFast).2 ackedCredit with ⟨other, retained⟩ | ⟨counts, count, _⟩
    · exact Or.inl ⟨fun counted => other (countsOn (countedDuplicate_iff.mp counted).2),
        by rw [finalCredit, retained, prepCredit]⟩
    · exact Or.inr ⟨countedDuplicate_iff.mpr ⟨atUna.mp test, countsBack counts⟩,
        by rw [finalCong]; exact count⟩
  · exact Or.inl ⟨fun counted => have ⟨at_, counts⟩ := countedDuplicate_iff.mp counted
        carries (atUna.mpr at_) ⟨counts.no_text, counts.no_fin⟩,
      by rw [finalCredit, ackedSame, prepCredit]⟩

/-- A new-data ACK keeps the recovery point unless the SACK stage starts
a loss episode. That entry requires an outstanding flight and sets its
recovery point to the last octet sent. -/
theorem AckSackStage.advancing_recovery
    {lwE : PoolProofs.Lawful eR eM} {before row : conn.Conn B E} {threshold : U64}
    {seg : arrive.Seg} {ack : U64}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (stage : AckSackStage iR iM eR eM lwE before threshold row seg ack sack sack_len)
    (advancing : before.send.una.val < ack.val) :
    row.congestion.recover = before.congestion.recover ∨
      (before.congestion.recover.val < ack.val ∧ ack.val < before.send.max.val ∧
        row.congestion.recovery = .Fast ∧
        row.congestion.recover.val + 1 = before.send.max.val) := by
  obtain ⟨prepared, acked, selected, _, facts⟩ := stage
  have advance := facts.advancing
  have outcome := facts.sack_outcome
  have una := facts.acked_una
  have max := facts.acked_max
  have congestion := facts.row_congestion
  have recover := (advance advancing).2.1
  have ackedUna : acked.send.una = ack := by simpa only [advancing, ↓reduceIte] using una
  rcases outcome with same | entryFacts
  · exact Or.inl (by rw [congestion, same.congestion]; exact recover)
  · obtain ⟨_, preKept, rec⟩ := entryFacts.recovery
    have guard := rec.guard
    have flight := rec.flight
    have fast := rec.fast
    have boundary := rec.boundary
    rw [preKept.congestion, preKept.send, recover, ackedUna] at guard
    rw [preKept.send, ackedUna, max] at flight
    rw [preKept.send, max] at boundary
    exact Or.inr ⟨by omega, flight, by rw [congestion]; exact fast, by rw [congestion]; exact boundary⟩

/-- A non-advancing ACK can start fast recovery either through the duplicate
guard or through the SACK loss check. Both entry paths use the last octet
sent as the recovery point. -/
theorem AckSackStage.nonadvancing_recovery
    {lwE : PoolProofs.Lawful eR eM} {before row : conn.Conn B E} {threshold : U64}
    {seg : arrive.Seg} {ack : U64}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (stage : AckSackStage iR iM eR eM lwE before threshold row seg ack sack sack_len)
    (notAdvancing : ¬ before.send.una.val < ack.val) (positiveUna : 0 < before.send.una.val) :
    (DuplicateAckEntry before seg ack ∧ row.congestion.recovery = .Fast ∧
      row.congestion.recover.val + 1 = before.send.max.val) ∨
    (¬ DuplicateAckEntry before seg ack ∧
      ((row.congestion.recover = before.congestion.recover ∧
          row.congestion.recovery = before.congestion.recovery) ∨
        (ack = before.send.una ∧ before.congestion.recovery = .None ∧
          before.congestion.recover.val < before.send.una.val ∧
          before.send.una.val < before.send.max.val ∧ row.congestion.recovery = .Fast ∧
          row.congestion.recover.val + 1 = before.send.max.val))) := by
  obtain ⟨prepared, acked, selected, _, facts⟩ := stage
  have frame := facts.ece_frame
  have preparedMax := facts.prepared_max
  have duplicate := facts.nonadvancing
  have outcome := facts.sack_outcome
  have una := facts.acked_una
  have max := facts.acked_max
  have congestion := facts.row_congestion
  have sameEntry := facts.same_duplicate_entry
  obtain ⟨duplicateOutcome, kept⟩ := duplicate notAdvancing
  by_cases first : DuplicateAckEntry before seg ack
  · obtain ⟨source, guard⟩ := sameEntry.mpr first
    obtain ⟨_, _, _, fresh, _⟩ := duplicateOutcome
    obtain ⟨_, _, _, _, fast, point, _⟩ := fresh source guard
    have flight : prepared.send.una.val < prepared.send.max.val := by
      simp only [duplicateAckTest, Bool.and_eq_true, decide_eq_true_eq] at source
      exact source.1.2
    rw [preparedMax] at point flight
    rcases outcome with same | entryFacts
    · exact Or.inl ⟨first, by rw [congestion, same.congestion]; exact fast,
        by rw [congestion, same.congestion]; omega⟩
    · obtain ⟨_, preKept, rec⟩ := entryFacts.recovery
      have idle := rec.idle
      rw [preKept.congestion, fast] at idle
      cases idle
  · refine Or.inr ⟨first, ?_⟩
    obtain ⟨recover, recovery⟩ := kept (fun entered => first (sameEntry.mp entered))
    have recover : acked.congestion.recover = before.congestion.recover :=
      recover.trans frame.recover_kept
    have recovery : acked.congestion.recovery = before.congestion.recovery :=
      recovery.trans frame.recovery_kept
    rcases outcome with same | entryFacts
    · rw [congestion, same.congestion]
      exact Or.inl ⟨recover, recovery⟩
    · have lower := entryFacts.ack_lower
      obtain ⟨_, preKept, rec⟩ := entryFacts.recovery
      have idle := rec.idle
      have guard := rec.guard
      have flight := rec.flight
      have fast := rec.fast
      have point := rec.boundary
      have ackedUna : acked.send.una = before.send.una := by
        simpa only [notAdvancing, ↓reduceIte] using una
      have eqAck : ack = before.send.una := UScalar.eq_of_val_eq (by
        change before.send.una.val ≤ ack.val at lower
        omega)
      rw [preKept.congestion] at idle
      rw [preKept.congestion, preKept.send, recover, ackedUna] at guard
      rw [preKept.send, ackedUna, max] at flight
      rw [preKept.send, max] at point
      exact Or.inr ⟨eqAck, recovery.symm.trans idle, by omega, flight, by rw [congestion]; exact fast,
        by rw [congestion]; exact point⟩

/-- The identity and coverage of a Karn marker after an advancing ACK. -/
def AckAdvancingKarn (before after : conn.Conn B E) (ack : U64) : Prop :=
  after.karn.seq = before.karn.seq ∧ after.karn.sent_at = before.karn.sent_at ∧
  (after.karn.active = true → before.karn.active = true ∧ ack.val < before.karn.seq.val)

/-- An active Karn marker an advancing ACK does not cover stays active with Timestamps off
(RFC 6298 section 3: no sample is taken before the timed segment is acknowledged). -/
def AckKarnKept (before after : conn.Conn B E) (ack : U64) : Prop :=
  before.agreed.stamps = .Off → before.karn.active = true → ack.val < before.karn.seq.val →
    after.karn.active = true

/-- The retransmission clocks, the idle deadlines and the TIME-WAIT reopen flag after an
advancing ACK on an ESTABLISHED row: `AdvanceUnaTimers` carried through `take_window`,
`zwp_acked`, `arm_idle` and `after_ack`, the idle timer and its deadlines kept when idle is off,
the reopen flag cleared, and with the send window zero the probe time cleared (`zwp_acked`,
RFC 9293 section 3.8.6.1). -/
def AckAdvancingTimers (before after : conn.Conn B E) (ack : U64) : Prop :=
  AdvanceUnaTimers before after ack ∧
  (before.idle = .Off → after.timers.idle = before.timers.idle ∧
    after.keep_alive_at = before.keep_alive_at ∧ after.user_timeout_at = before.user_timeout_at) ∧
  after.reopen.from_tw = false ∧
  (after.send.window = 0#u64 → after.retrans.probe_since = seq.FAR)

/-- Under the hold of RFC 3168 section 6.1.2, an ACK of all in flight sets the timer to the end of
the hold, which is still on, or at least one RTO after now (a new reaction to an ECN-Echo). -/
def FullAckHeldTimer (before after : conn.Conn B E) : Prop :=
  (before.ecn.timer_hold = true ∧ after.ecn.timer_hold = true ∧
    after.timers.retransmit = before.ecn.hold_end) ∨
  (core.num.U64.saturating_add after.now (TcpEffect.rtoMs after)).val ≤ after.timers.retransmit.val

/-- The zero-window probe answer across the ACK stage (RFC 9293 section 3.8.6.1): the row
keeps `probe_answered`, or `zwp_acked` set it to `Yes` on a row that had seen a probe; and
when the send window after the stage is zero and a probe was seen, it is `Yes`. -/
def AckProbeAnswer (before after : conn.Conn B E) : Prop :=
  (after.probe_answered = before.probe_answered ∨
    (after.probe_answered = conn.Answered.Yes ∧ before.retrans.probe_seen = true)) ∧
  (after.send.iss.val < after.send.una.val → after.send.window = 0#u64 → before.retrans.probe_seen = true →
    after.probe_answered = conn.Answered.Yes)

/-- The retransmission stall clock and count after an in-range ACK. A
non-advancing ACK resets both only after the SYN has been acknowledged and
the send window was or becomes zero. -/
def AckStall (before after : conn.Conn B E) (ack : U64) : Prop :=
  (before.send.una.val < ack.val → ack.val < before.send.max.val →
    after.retrans.retry_since = before.now ∧ after.retrans.retransmissions = 0#u8 ∧
      after.retrans.r1_advised = false) ∧
  (¬ before.send.una.val < ack.val →
    let probe := before.send.iss.val < before.send.una.val ∧
      (before.send.window = 0#u64 ∨ after.send.window = 0#u64)
    (probe → after.retrans.retry_since = before.now ∧ after.retrans.retransmissions = 0#u8 ∧
      after.retrans.r1_advised = false) ∧
    (¬ probe → after.retrans.retry_since = before.retrans.retry_since ∧
      after.retrans.retransmissions = before.retrans.retransmissions ∧
      (after.retrans.r1_advised = true → before.retrans.r1_advised = true)))

end SyncAck
end TcpLayerTopCloseArriveAckSyncSpec
