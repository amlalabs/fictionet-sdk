import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Duplicate
import TcpLayer.Lemmas.Close.Arrive.Ack.OfSynSpec
import TcpLayer.Lemmas.AckStage.Gate
/-! # TcpLayerTopCloseArriveAckSyncSpec: the ACK stages (duplicate, SACK, advancing, Karn, timers, probe answer, stall) and their specs -/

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

/-- The duplicate decision reads the actual row after ECE handling. The
source test and the fresh congestion guard are both needed to start a loss. -/
def duplicateAckTest (before : conn.Conn B E) (seg : arrive.Seg) (ack : U64) : Bool :=
  ((((ack = before.send.una) && (seg.text = 0#usize)) &&
    (¬ ((seg.flags &&& arrive.FIN) != 0#u8))) && (before.send.max > before.send.una)) &&
      (before.send.una > before.send.iss)

/-- Source guard for entering fast recovery on a duplicate ACK. -/
def DuplicateAckEntry (before : conn.Conn B E) (seg : arrive.Seg) (ack : U64) : Prop :=
  duplicateAckTest before seg ack = true ∧ DuplicateFirstGuard before seg.window

/-- The native ACK path learned from the incoming SACK option. -/
def SackLearned (before : conn.Conn B E)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) : Prop :=
  ∃ (inspect : Bool) (seed ingested : conn.Conn B E),
    seed.sacked = before.sacked ∧ seed.send.una = before.send.una ∧
    seed.send.max = before.send.max ∧
    arrive.Conn.ingest_sack_blocks iR iM eR eM seed sack sack_len inspect = ok (true, ingested)

/-- A duplicate ACK with the same advertised window is counted by the native sender. -/
def CountedDuplicate (before : conn.Conn B E) (seg : arrive.Seg) (ack : U64) : Prop :=
  duplicateAckTest before seg ack = true ∧
    before.has_rx_ack_window = true ∧ before.last_rx_ack_window = seg.window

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
    (oldUna ack : U64) (hasSack ece ended : Bool)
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
          if ack ≤ row.send.max then arrive.Conn.enter_sack_recovery iR iM eR eM row ece ended else ok row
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
  · obtain ⟨next, edge, _, run, frame, enabled, eceOwed, timerHold, wf, sound, deferred, repair,
      stopped, entered⟩ :=
      enter_sack_recovery_total iR iM eR eM lwE row ece ended mask board floor ceiling congestionOk
    have unchangedFast (fast : row.congestion.recovery = .Fast) : next = row := by
      apply stopped
      exact Or.inl (by rw [fast]; nofun)
    have fields : next.send_cold.urgent = row.send_cold.urgent ∧
        next.send_cold.urgent_active = row.send_cold.urgent_active ∧
        next.send_cold.path_mss = row.send_cold.path_mss ∧
        next.send_cold.ts_bytes_at = row.send_cold.ts_bytes_at ∧
        next.send_cold.ts_bytes = row.send_cold.ts_bytes ∧
        next.send_cold.ts_offset = row.send_cold.ts_offset := by
      by_cases short : row.incarnation.congestion.recovery ≠ .None ∨
        row.send.una.val - 1 < row.congestion.recover.val ∨
        row.send.max.val ≤ row.send.una.val ∨ edge.val ≤ row.send.una.val
      · rw [stopped short]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      · have preserved := entered short
        exact ⟨preserved.urgent, preserved.urgent_active, preserved.path_mss,
          preserved.ts_bytes_at, preserved.ts_bytes, preserved.ts_offset⟩
    have mssKept : next.congestion.mss = row.congestion.mss := by
      by_cases short : row.incarnation.congestion.recovery ≠ .None ∨
        row.send.una.val - 1 < row.congestion.recover.val ∨
        row.send.max.val ≤ row.send.una.val ∨ edge.val ≤ row.send.una.val
      · rw [stopped short]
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

/-- The optional SACK check starts recovery only on the selected in-range
ACK, with loss evidence on the scoreboard present after the ACK update. -/
def AckSackStageOutcome (lwE : PoolProofs.Lawful eR eM) (row next : conn.Conn B E)
    (oldUna ack : U64) (hasSack : Bool) : Prop :=
  next = row ∨ hasSack = true ∧ oldUna ≤ ack ∧ ack ≤ row.send.max ∧
    row.congestion.recovery = .None ∧ row.congestion.recover.val ≤ row.send.una.val - 1 ∧
    row.send.una.val < row.send.max.val ∧ next.congestion.recovery = .Fast ∧
    next.resend = .First ∧ TcpProtoSpec.SackRecovery.isLost
      (TcpLayerSackInv.boardOf (lwE.view row.sacked.rows) row.sacked.len)
      row.congestion.mss.val row.send.una.val = true ∧
    next.send = row.send ∧ next.congestion.recover.val + 1 = row.send.max.val ∧
    next.ecn = TcpLayerArrive.sackEntryEcn row.agreed.ecn row.ecn row.send.max

theorem ack_sack_stage_outcome (lwE : PoolProofs.Lawful eR eM) {row next : conn.Conn B E}
    (oldUna ack : U64) (hasSack ece ended : Bool)
    (mask : ColdMaskSound row) (board : TcpLayerSackInv.SackBoardInv lwE row)
    (floor : seq.CYCLE.val ≤ row.send.una.val) (ceiling : row.send.max.val ≤ seq.LIMIT.val)
    (congestionOk : CongestionWf row.congestion row.cc.cubic)
    (run : (if hasSack then
      if oldUna ≤ ack then
        if ack ≤ row.send.max then arrive.Conn.enter_sack_recovery iR iM eR eM row ece ended else ok row
      else ok row
     else ok row) = ok next) :
    AckSackStageOutcome eR eM lwE row next oldUna ack hasSack := by
  by_cases changed : next = row
  · exact Or.inl changed
  · by_cases active : hasSack = true ∧ oldUna ≤ ack ∧ ack ≤ row.send.max
    · simp only [active.1, active.2.1, active.2.2, ↓reduceIte] at run
      exact Or.inr ⟨active.1, active.2.1, active.2.2,
        enter_sack_recovery_retained_loss iR iM eR eM lwE mask board floor ceiling congestionOk run changed⟩
    · exfalso
      apply changed
      apply (TcpLayerArrive.ok_inj ?_).symm
      by_cases enabled : hasSack = true
      · by_cases lower : oldUna ≤ ack
        · have upper : ¬ ack ≤ row.send.max := fun upper => active ⟨enabled, lower, upper⟩
          simpa only [enabled, lower, upper, ↓reduceIte] using run
        · simpa only [enabled, lower, ↓reduceIte] using run
      · simpa only [enabled, Bool.false_eq_true, ↓reduceIte] using run

/-- The ACK stage keeps the previous send count or obtains it from SACK ingestion. -/
def AckPreRoundCount (before prepared : conn.Conn B E)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) : Prop :=
  prepared.send_cold.ep_seg_sent = before.send_cold.ep_seg_sent ∨
    ∃ input : conn.Conn B E, ∃ inspect learned ingested,
      input.send.una = before.send.una ∧
      input.send.max = before.send.max ∧
      before.agreed.sack = .On ∧
      input.now = before.now ∧
      input.congestion.repair = before.congestion.repair ∧
      input.send_cold = before.send_cold ∧
      arrive.Conn.ingest_sack_blocks iR iM eR eM input sack sack_len inspect =
        ok (learned, ingested) ∧
      prepared.send_cold.ep_seg_sent = ingested.send_cold.ep_seg_sent

/-- The SACK check uses the sender state after the advancing or duplicate ACK
step. The later window and timer updates keep the selected congestion state. -/
def AckSackStage (lwE : PoolProofs.Lawful eR eM) (before row : conn.Conn B E)
    (seg : arrive.Seg) (ack : U64)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) : Prop :=
  let hasSack := (sack_len > 0#u8) &&
    (match before.agreed.sack with | .Off => false | .On => true)
  let ece := (match before.agreed.ecn with | .Off => false | .On => true) &&
    ((seg.flags &&& arrive.ECE) != 0#u8)
  ∃ prepared acked selected : conn.Conn B E,
    EceAckFrame before.congestion prepared.congestion ∧
    prepared.send.una = before.send.una ∧ prepared.send.max = before.send.max ∧
    (before.send.una.val < ack.val →
      arrive.Conn.advance_una_inner iR iM eR eM prepared ack seg.stamps ece = ok acked ∧
      acked.congestion.recover = before.congestion.recover ∧
      (ack.val < before.send.max.val →
        acked.retrans.retry_since = before.now ∧ acked.retrans.retransmissions = 0#u8)) ∧
    (¬ before.send.una.val < ack.val →
      AckDuplicateOutcome prepared acked seg ack ece ∧
      (¬ DuplicateAckEntry prepared seg ack →
        acked.congestion.recover = prepared.congestion.recover ∧
        acked.congestion.recovery = prepared.congestion.recovery)) ∧
    (if hasSack then
      if before.send.una ≤ ack then
        if ack ≤ acked.send.max then
          arrive.Conn.enter_sack_recovery iR iM eR eM acked ece
            (decide (prepared.incarnation.send.una < ack))
        else ok acked
      else ok acked
    else ok acked) = ok selected ∧
    AckSackStageOutcome eR eM lwE acked selected before.send.una ack hasSack ∧
    acked.send.una = (if before.send.una.val < ack.val then ack else before.send.una) ∧
    acked.send.max = before.send.max ∧
    row.congestion = selected.congestion ∧
    (DuplicateAckEntry prepared seg ack ↔ DuplicateAckEntry before seg ack) ∧
    (∃ pre : conn.Conn B E, pre.ecn = before.ecn ∧ pre.send.una = before.send.una ∧
      pre.send.max = before.send.max ∧ pre.send.fin = before.send.fin ∧
      (if ece then arrive.Conn.handle_ece iR iM eR eM pre else ok pre) = ok prepared) ∧
    (before.send.una.val < ack.val → acked.ecn = prepared.ecn) ∧
    (¬ before.send.una.val < ack.val →
      (duplicateAckTest prepared seg ack = true →
        ∃ ns : Bool, arrive.Conn.duplicate iR iM eR eM prepared seg.window ece ns = ok acked ∧
          (ns = true → SackLearned iR iM eR eM before sack sack_len)) ∧
      (duplicateAckTest prepared seg ack ≠ true → acked = prepared)) ∧
    acked.agreed = before.agreed ∧ row.ecn = selected.ecn ∧
    row.recovery_exit = selected.recovery_exit ∧
    row.incarnation.resend = selected.incarnation.resend ∧ row.send_cold = selected.send_cold ∧
    row.send.next = selected.send.next ∧
    TcpLayerTopAckStageGate.limBit row = TcpLayerTopAckStageGate.limBit selected ∧
    prepared.incarnation.resend = before.incarnation.resend ∧ prepared.send.next = before.send.next ∧
    prepared.send_cold = { before.send_cold with ep_seg_sent := prepared.send_cold.ep_seg_sent } ∧
    ((prepared.send_cold.ep_seg_sent = before.send_cold.ep_seg_sent ∨
      prepared.send_cold.ep_seg_sent = 0#u64) ∧
      prepared.now = before.now ∧ AckPreRoundCount iR iM eR eM before prepared sack sack_len) ∧
    (TcpLayerTopAckStageGate.LimitedMask before → TcpLayerTopAckStageGate.LimitedMask prepared) ∧
    row.congestion.repair = before.congestion.repair ∧
    prepared.send.iss = before.send.iss ∧
    TcpLayerTopAckStageGate.iwBit row = TcpLayerTopAckStageGate.iwBit selected ∧
    TcpLayerTopAckStageGate.iwBit prepared = TcpLayerTopAckStageGate.iwBit before ∧
    prepared.has_rx_ack_window = before.has_rx_ack_window ∧
    prepared.last_rx_ack_window = before.last_rx_ack_window ∧
    prepared.agreed = before.agreed

theorem AckSackStage.nonadvancing_initial_window
    {lwE : PoolProofs.Lawful eR eM} {before row : conn.Conn B E}
    {seg : arrive.Seg} {ack : U64} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (stage : AckSackStage iR iM eR eM lwE before row seg ack sack sack_len)
    (mss : before.congestion.mss.val ≤ 65535)
    (notAdvancing : ¬ before.send.una.val < ack.val)
    (notFast : row.congestion.recovery ≠ .Fast) :
    TcpLayerTopAckStageGate.iwBit row = TcpLayerTopAckStageGate.iwBit before ∧
      row.send_cold.iw_sent = before.send_cold.iw_sent := by
  obtain ⟨prepared, acked, selected, frame, _, _, _, _, _, outcome, _, _, rowCong,
    _, _, _, duplicateRun, _, _, _, _, rowCold, _, _, _, _, prepCold, _, _, _, _,
    rowBit, prepBit, _⟩ := stage
  have same : selected = acked := by
    rcases outcome with same | ⟨_, _, _, _, _, _, fast, _⟩
    · exact same
    · exact (notFast (by rw [rowCong]; exact fast)).elim
  have ackedNotFast : acked.congestion.recovery ≠ .Fast := by
    rw [rowCong, same] at notFast
    exact notFast
  have ackedKeep : TcpLayerTopAckStageGate.iwBit acked = TcpLayerTopAckStageGate.iwBit prepared ∧
      acked.send_cold.iw_sent = prepared.send_cold.iw_sent := by
    by_cases test : duplicateAckTest prepared seg ack = true
    · obtain ⟨_, run, _⟩ := (duplicateRun notAdvancing).1 test
      obtain ⟨_, _, _, _, kept⟩ := TcpLayerTopAckStageGate.duplicate_gate iR iM eR eM
        prepared acked _ _ _ (by rw [frame.1]; exact mss) run
      exact (kept ackedNotFast).1
    · rw [(duplicateRun notAdvancing).2 test]
      exact ⟨rfl, rfl⟩
  exact ⟨by rw [rowBit, same, ackedKeep.1, prepBit],
    by rw [rowCold, same, ackedKeep.2, prepCold]⟩

theorem AckSackStage.nonadvancing_credit
    {lwE : PoolProofs.Lawful eR eM} {before row : conn.Conn B E}
    {seg : arrive.Seg} {ack : U64}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (stage : AckSackStage iR iM eR eM lwE before row seg ack sack sack_len)
    (mss : before.congestion.mss.val ≤ 65535)
    (notAdvancing : ¬ before.send.una.val < ack.val)
    (notFast : row.congestion.recovery ≠ .Fast)
    (active : row.send_cold.limited_credit ≠ 0#u8) :
    (¬ CountedDuplicate before seg ack ∧
      row.send_cold.limited_credit = before.send_cold.limited_credit) ∨
    (CountedDuplicate before seg ack ∧ row.congestion.duplicate_acks.val < 3 ∧
      (before.agreed.sack = .Off ∨ SackLearned iR iM eR eM before sack sack_len)) := by
  obtain ⟨prepared, acked, selected, frame, prepUna, prepMax, _, _, _, outcome, _, _, rowCong,
    _, _, _, duplicateRun, _, _, _, _, rowCold, _, _, _, _, prepCold, _, _, _, prepIss,
    _, _, prepSeen, prepWindow, prepAgreed⟩ := stage
  have same : selected = acked := by
    rcases outcome with same | ⟨_, _, _, _, _, _, fast, _⟩
    · exact same
    · exact (notFast (by rw [rowCong]; exact fast)).elim
  have finalCold : row.send_cold = acked.send_cold := rowCold.trans (congrArg
    (fun c : conn.Conn B E => c.send_cold) same)
  have finalCong : row.congestion = acked.congestion := rowCong.trans (congrArg
    (fun c : conn.Conn B E => c.congestion) same)
  have prepCredit : prepared.send_cold.limited_credit = before.send_cold.limited_credit := by
    rw [prepCold]
  have testEq : duplicateAckTest prepared seg ack = duplicateAckTest before seg ack := by
    unfold duplicateAckTest
    rw [prepUna, prepMax, prepIss]
  by_cases test : duplicateAckTest prepared seg ack = true
  · obtain ⟨learned, run, provenance⟩ := (duplicateRun notAdvancing).1 test
    obtain ⟨_, _, _, _, after⟩ := TcpLayerTopAckStageGate.duplicate_gate iR iM eR eM
      prepared acked _ _ _ (by rw [frame.1]; exact mss) run
    have ackedNotFast : acked.congestion.recovery ≠ .Fast := by rw [← finalCong]; exact notFast
    have ackedCredit : acked.send_cold.limited_credit ≠ 0#u8 := by rw [← finalCold]; exact active
    have beforeTest : duplicateAckTest before seg ack = true := testEq.symm.trans test
    rcases (after ackedNotFast).2 ackedCredit with ⟨changed, retained⟩ | ⟨counted, count, fresh⟩
    · rw [prepSeen, prepWindow] at changed
      exact Or.inl ⟨fun duplicate => changed duplicate.2, by rw [finalCold, retained, prepCredit]⟩
    · rw [prepSeen, prepWindow] at counted
      rw [prepAgreed] at fresh
      exact Or.inr ⟨⟨beforeTest, counted⟩, by rw [finalCong]; exact count, fresh.imp id provenance⟩
  · have noTest : duplicateAckTest before seg ack ≠ true := by rw [← testEq]; exact test
    have ackedSame := (duplicateRun notAdvancing).2 test
    exact Or.inl ⟨fun duplicate => noTest duplicate.1, by rw [finalCold, ackedSame, prepCredit]⟩

/-- A new-data ACK keeps the recovery point unless the SACK stage starts
a loss episode. That entry requires an outstanding flight and sets its
recovery point to the last octet sent. -/
theorem AckSackStage.advancing_recovery
    {lwE : PoolProofs.Lawful eR eM} {before row : conn.Conn B E}
    {seg : arrive.Seg} {ack : U64}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (stage : AckSackStage iR iM eR eM lwE before row seg ack sack sack_len)
    (advancing : before.send.una.val < ack.val) :
    row.congestion.recover = before.congestion.recover ∨
      (before.congestion.recover.val < ack.val ∧ ack.val < before.send.max.val ∧
        row.congestion.recovery = .Fast ∧
        row.congestion.recover.val + 1 = before.send.max.val) := by
  obtain ⟨prepared, acked, selected, _, _, _, advance, _, _, outcome, una, max, congestion, _⟩ := stage
  have recover := (advance advancing).2.1
  have ackedUna : acked.send.una = ack := by simpa only [advancing, ↓reduceIte] using una
  rcases outcome with same | ⟨_, _, _, _, guard, flight, fast, _, _, _, boundary, _⟩
  · exact Or.inl (by rw [congestion, same]; exact recover)
  · rw [recover, ackedUna] at guard
    rw [ackedUna, max] at flight
    rw [max] at boundary
    exact Or.inr ⟨by omega, flight, by rw [congestion]; exact fast, by rw [congestion]; exact boundary⟩

/-- A non-advancing ACK can start fast recovery either through the duplicate
guard or through the SACK loss check. Both entry paths use the last octet
sent as the recovery point. -/
theorem AckSackStage.nonadvancing_recovery
    {lwE : PoolProofs.Lawful eR eM} {before row : conn.Conn B E}
    {seg : arrive.Seg} {ack : U64}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (stage : AckSackStage iR iM eR eM lwE before row seg ack sack sack_len)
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
  obtain ⟨prepared, acked, selected, frame, _, preparedMax, _, duplicate, _, outcome, una,
    max, congestion, sameEntry, -⟩ := stage
  obtain ⟨duplicateOutcome, kept⟩ := duplicate notAdvancing
  by_cases first : DuplicateAckEntry before seg ack
  · obtain ⟨source, guard⟩ := sameEntry.mpr first
    obtain ⟨_, _, _, fresh, _⟩ := duplicateOutcome
    obtain ⟨_, _, _, _, fast, point, _⟩ := fresh source guard
    have flight : prepared.send.una.val < prepared.send.max.val := by
      simp only [duplicateAckTest, Bool.and_eq_true, decide_eq_true_eq] at source
      exact source.1.2
    rw [preparedMax] at point flight
    rcases outcome with same | ⟨_, _, _, idle, _⟩
    · exact Or.inl ⟨first, by rw [congestion, same]; exact fast,
        by rw [congestion, same]; omega⟩
    · rw [fast] at idle
      cases idle
  · refine Or.inr ⟨first, ?_⟩
    obtain ⟨recover, recovery⟩ := kept (fun entered => first (sameEntry.mp entered))
    have recover := recover.trans frame.2.1
    have recovery := recovery.trans frame.2.2.1
    rcases outcome with same | ⟨_, lower, _, idle, guard, flight, fast, _, _, _, point, _⟩
    · rw [congestion, same]
      exact Or.inl ⟨recover, recovery⟩
    · have ackedUna : acked.send.una = before.send.una := by
        simpa only [notAdvancing, ↓reduceIte] using una
      have eqAck : ack = before.send.una := UScalar.eq_of_val_eq (by
        change before.send.una.val ≤ ack.val at lower
        omega)
      rw [recover, ackedUna] at guard
      rw [ackedUna, max] at flight
      rw [max] at point
      exact Or.inr ⟨eqAck, recovery.symm.trans idle, by omega, flight, by rw [congestion]; exact fast,
        by rw [congestion]; exact point⟩

/-- The advancing, duplicate or no-op ACK stage of `arrive_ack_with` (after the SACK and
ECE steps, on the row `self2` they leave): the row it returns, its kept invariants and fields,
and its timers: the delayed-ACK, persist and TIME-WAIT timers and the TIME-WAIT far flag kept,
and the wake time exact or the timers as they were. -/
theorem ack_stage_spec
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg) (ack mw' : U64) (ece_on newSack : Bool)
    (sk1 : assemble.Runs E) (segments : U64) (cm1 cm2 : U8)
    (tm2 : conn.Timers) (cg2 : congestion.Congestion)
    (ecn2 : conn.EcnState) (cb2 : congestion.Cubic)
    (hack_le : ack.val ≤ c.send.max.val)
    (hcms2 : ColdMaskSound ({ c with
      sacked := sk1, incarnation.send.max_window := mw', incarnation.send_cold.ep_seg_sent := segments,
      incarnation.cold_mask := cm2, incarnation.timers := tm2,
      incarnation.congestion := cg2, incarnation.ecn := ecn2,
      incarnation.cc.cubic := cb2 } : conn.Conn B E))
    (hsend_buf : RingWf lwB c.send_buffer)
    (hsk1_inv : TcpLayerSackInv.RunsInv lwE sk1 (c.send.una.val + 1) c.send.max.val)
    (hsk1_cap : (lwE.view sk1.rows).length = (lwE.view c.sacked.rows).length)
    (hiss_lo : seq.CYCLE.val ≤ c.send.iss.val) (hiss_hi : c.send.iss.val < seq.LIMIT.val)
    (huna_ge : c.send.iss.val ≤ c.send.una.val)
    (hmax_lim : c.send.max.val ≤ seq.LIMIT.val)
    (hflight_usize : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits)
    (hwf2 : CongestionWf cg2 cb2)
    (hvalid : (RttProofs.config c.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.rtt).Bounded)
    (hdef2 : (cm2.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val))
    (he2_1 : ecn2.enabled = c.ecn.enabled) (he2_2 : ecn2.ece_owed = c.ecn.ece_owed)
    (h2_persist : tm2.persist = c.timers.persist) (h2_ack : tm2.ack = c.timers.ack)
    (h2_tw : tm2.time_wait = c.timers.time_wait)
    (h2_wake : tm2.wake.val = min tm2.retransmit.val
        (min tm2.ack.val (min tm2.time_wait.val (min tm2.persist.val tm2.idle.val))) ∨
      tm2 = c.timers) :
    let c0 : conn.Conn B E := { c with incarnation.send := { c.send with max_window := mw' }, recovery_exit := none }
    let self1 : conn.Conn B E := { c0 with
      sacked := sk1, incarnation.send_cold.ep_seg_sent := segments, incarnation.cold_mask := cm1 }
    let self2 : conn.Conn B E := { self1 with
      incarnation.cold_mask := cm2, incarnation.timers := tm2, incarnation.congestion := cg2,
      incarnation.ecn := ecn2, incarnation.cc := { self1.cc with cubic := cb2 } }
    ∃ self3 : conn.Conn B E,
    (if (self2.send.una < ack) && (ack <= self2.send.max) then
      arrive.Conn.advance_una_inner iR iM eR eM self2 ack seg.stamps ece_on
     else do
      let b5 ← arrive.has seg.flags arrive.FIN
      if ((((ack = self2.send.una) && (seg.text = 0#usize)) && (¬ b5)) &&
          (self2.send.max > self2.send.una)) && (self2.send.una > self2.send.iss) then
        arrive.Conn.duplicate iR iM eR eM self2 seg.window ece_on newSack
      else ok self2) = ok self3 ∧
    ColdMaskSound self3 ∧
    (self3.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
    CongestionWf self3.congestion self3.cc.cubic ∧
    (RttProofs.tcp self3.rtt).Bounded ∧ self3.rtt_config = c.rtt_config ∧
    RingWf lwB self3.send_buffer ∧
    (lwB.view self3.send_buffer.storage).length = (lwB.view c.send_buffer.storage).length ∧
    TcpLayerSackInv.RunsInv lwE self3.sacked (self3.send.una.val + 1) self3.send.max.val ∧
    (lwE.view self3.sacked.rows).length = (lwE.view c.sacked.rows).length ∧
    self3.state = c.state ∧ self3.owes = c.owes ∧ self3.ack_owed = c.ack_owed ∧
    self3.nagle = c.nagle ∧ self3.idle = c.idle ∧ self3.keep_alive_owed = c.keep_alive_owed ∧
    self3.ts_recent = c.ts_recent ∧ self3.now = c.now ∧ self3.last_ack_sent = c.last_ack_sent ∧
    self3.last_send = c.last_send ∧ self3.ack_delay_ms = c.ack_delay_ms ∧ self3.ends = c.ends ∧
    self3.tx_base_sum = c.tx_base_sum ∧ self3.tx_max_len = c.tx_max_len ∧ self3.agreed = c.agreed ∧
    self3.send.iss = c.send.iss ∧
    self3.send.una = (if c.send.una.val < ack.val then ack else c.send.una) ∧
    self3.send.next = (if c.send.una.val < ack.val then
      (if c.send.next < ack then ack else c.send.next) else c.send.next) ∧
    self3.send.max = c.send.max ∧ self3.send.max_window = mw' ∧ self3.send.fin = c.send.fin ∧
    self3.recv = c.recv ∧ self3.opened = c.opened ∧ self3.isn = c.isn ∧
    self3.probes_unanswered = c.probes_unanswered ∧ self3.bound = c.bound ∧ self3.reset = c.reset ∧
    self3.keep_alive_ms = c.keep_alive_ms ∧ self3.user_timeout_ms = c.user_timeout_ms ∧
    self3.last_heard = c.last_heard ∧ self3.keep_alive_from = c.keep_alive_from ∧
    self3.soft_error = c.soft_error ∧ self3.generation = c.generation ∧
    self3.tos = c.tos ∧ self3.hop_limit = c.hop_limit ∧ self3.reports = c.reports ∧
    self3.challenge = c.challenge ∧ self3.recv_cold = c.recv_cold ∧
    self3.settings.algorithm = c.settings.algorithm ∧ self3.offer_timestamps = c.offer_timestamps ∧
    self3.settings = c.settings ∧ self3.settings.r2_ms = c.settings.r2_ms ∧
    self3.retrans.r2_syn_ms = c.retrans.r2_syn_ms ∧
    self3.retrans.probe_seen = c.retrans.probe_seen ∧
    self3.retrans.negative_advice_owed = c.retrans.negative_advice_owed ∧
    self3.send_cold.urgent = c.send_cold.urgent ∧ self3.send_cold.path_mss = c.send_cold.path_mss ∧
    self3.send_cold.ts_bytes_at = c.send_cold.ts_bytes_at ∧
    self3.send_cold.ts_bytes = c.send_cold.ts_bytes ∧
    self3.send_cold.ts_offset = c.send_cold.ts_offset ∧
    self3.ecn.enabled = c.ecn.enabled ∧ self3.ecn.ece_owed = c.ecn.ece_owed ∧
    self3.timers.persist = c.timers.persist ∧ self3.timers.ack = c.timers.ack ∧
    self3.timers.time_wait = c.timers.time_wait ∧ self3.incarnation.tw_at_far = c.incarnation.tw_at_far ∧
    (self3.timers.wake.val = min self3.timers.retransmit.val
      (min self3.timers.ack.val (min self3.timers.time_wait.val
        (min self3.timers.persist.val self3.timers.idle.val))) ∨
     self3.timers = c.timers) ∧
    self3.send.window = c.send.window ∧ self3.send.wl1 = c.send.wl1 ∧
    self3.send.wl2 = c.send.wl2 ∧
    (c.send.una.val < ack.val →
      self3.send_buffer.len.val = c.send_buffer.len.val -
        (min ack.val (match c.send.fin with
          | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
          max c.send.una.val (c.send.iss.val + 1)) ∧
      ∀ k, k < self3.send_buffer.len.val →
        ringByteAt lwB self3.send_buffer k = ringByteAt lwB c.send_buffer
          ((min ack.val (match c.send.fin with
            | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
            max c.send.una.val (c.send.iss.val + 1)) + k)) ∧
    (¬ c.send.una.val < ack.val → self3.send_buffer = c.send_buffer) ∧
    (¬ c.send.una.val < ack.val →
      self3.timers = tm2 ∧ self3.rtt = c.rtt ∧ self3.reopen = c.reopen ∧
      self3.retrans = c.retrans ∧ self3.outstanding_since = c.outstanding_since ∧
      self3.keep_alive_at = c.keep_alive_at ∧ self3.user_timeout_at = c.user_timeout_at ∧
      self3.send_cold.urgent_active = c.send_cold.urgent_active ∧
      self3.ecn.timer_hold = ecn2.timer_hold) ∧
    (¬ c.send.una.val < ack.val →
      AckDuplicateOutcome self2 self3 seg ack ece_on ∧
      (¬ DuplicateAckEntry self2 seg ack →
        self3.congestion.recover = self2.congestion.recover ∧
        self3.congestion.recovery = self2.congestion.recovery)) ∧
    (c.send.una.val < ack.val → ack = c.send.max →
      (self2.ecn.timer_hold = true ∨ self3.ecn.timer_hold = true) →
      (core.num.U64.saturating_add self3.now (connRtoU64 self3)).val ≤ self3.timers.retransmit.val) ∧
    self3.probe_answered = c.probe_answered ∧ self3.congestion.repair = cg2.repair ∧
    self3.congestion.mss = cg2.mss ∧
    self3.ecn.timer_hold = ecn2.timer_hold ∧
    (c.send.una.val < ack.val → ack = c.send.max → ecn2.timer_hold = false →
      self3.timers.retransmit = seq.FAR) ∧
    (c.send.una.val < ack.val →
      assemble.Runs.prune_below eR eM sk1 ack = ok self3.sacked ∨
        (self3.sacked = sk1 ∧ sk1.len.val = 0)) ∧
    (¬ c.send.una.val < ack.val → self3.sacked = sk1) ∧
    (c.send.una.val < ack.val → self3.ecn = ecn2) ∧
    (¬ c.send.una.val < ack.val →
      (duplicateAckTest self2 seg ack = true →
        arrive.Conn.duplicate iR iM eR eM self2 seg.window ece_on newSack = ok self3) ∧
      (duplicateAckTest self2 seg ack ≠ true → self3 = self2)) := by
  intro c0 self1 self2
  by_cases hadv : c.send.una.val < ack.val
  · have hcond : ((self2.send.una < ack) && (ack <= self2.send.max)) = true := by
      simp only [self2, self1, c0, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hadv, hack_le⟩
    have hacked_u : min ack.val (match self2.send.fin with | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
        max self2.send.una.val (self2.send.iss.val + 1) < 2 ^ UScalarTy.Usize.numBits := by
      change min ack.val _ - max c.send.una.val (c.send.iss.val + 1) < _
      have : min ack.val (match c.send.fin with | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) ≤ ack.val := Nat.min_le_left _ _
      have : c.send.una.val ≤ max c.send.una.val (c.send.iss.val + 1) := Nat.le_max_left _ _
      omega
    obtain ⟨s3, hs3_run, h_st, h_ow, h_ao, _, h_na, h_id, h_kao, h_tsr, h_def3, h_cms3,
      _, _, h_now, h_las, h_ls, h_ad, h_en, h_tbs, h_tml, h_ag,
      h_ack3, h_tw3, h_persist, _, h_wake3, h_iss, h_una, h_nxt, h_max, h_win, h_wl1, h_wl2, h_mw, h_fin,
      h_bwf, h_bcap, h_blen, h_bbytes, h_rcv, h_wf3, h_bd3, h_rcfg, h_op, h_isn, h_pu, h_pa,
      h_bnd, h_rst, h_kam, h_utm, h_lh, h_kaf, _, _, h_se, h_gen,
      h_r1m, h_r2m, h_r2sm, h_ps, h_nao, h_tos, h_hl, h_rep, h_ch, h_ecn3, h_rcold,
      h_alg, h_ots, _, h_twf3, _, h_sk3, h_skcap3, h_scu, _, h_scpm, h_sctba, h_sctb, h_scto, repair⟩ :=
      advance_una_inner_total_spec iR iM eR eM lwB lwE self2 ack seg.stamps ece_on
        hcms2 hsend_buf hsk1_inv hiss_lo hiss_hi huna_ge hadv hack_le hmax_lim
        hwf2 hvalid hbound hacked_u
    obtain ⟨seen, seenRun, -, -, mssAdv, stopped, pruned⟩ :=
      advance_una_inner_keeps_recovery_point iR iM eR eM lwB lwE self2 ack seg.stamps ece_on
        hcms2 hsend_buf hsk1_inv hiss_lo hiss_hi huna_ge hadv hack_le hmax_lim
        hwf2 hvalid hbound hacked_u
    have hseen : seen = s3 := TcpLayerArrive.ok_inj (seenRun.symm.trans hs3_run)
    rw [hseen] at mssAdv stopped pruned
    refine ⟨s3, by simp only [hcond, ↓reduceIte, hs3_run], h_cms3, h_def3.trans hdef2,
      h_wf3, h_bd3, h_rcfg, h_bwf, h_bcap,
      by rw [h_una, h_max]; exact h_sk3, h_skcap3.trans hsk1_cap,
      h_st, h_ow, h_ao, h_na, h_id, h_kao, h_tsr, h_now, h_las, h_ls, h_ad, h_en,
      h_tbs, h_tml, h_ag, h_iss, by rw [h_una]; simp only [hadv, ↓reduceIte],
      by rw [h_nxt]; simp only [hadv, ↓reduceIte]; rfl, h_max, h_mw, h_fin,
      h_rcv, h_op, h_isn, h_pu, h_bnd, h_rst, h_kam, h_utm, h_lh, h_kaf, h_se, h_gen,
      h_tos, h_hl, h_rep, h_ch, h_rcold, h_alg, h_ots, h_r1m, h_r2m, h_r2sm, h_ps, h_nao,
      h_scu, h_scpm, h_sctba, h_sctb, h_scto,
      (congrArg conn.EcnState.enabled h_ecn3).trans he2_1,
      (congrArg conn.EcnState.ece_owed h_ecn3).trans he2_2,
      h_persist.trans h2_persist, h_ack3.trans h2_ack,
      h_tw3.trans h2_tw, h_twf3,
      (by rcases h_wake3 with h | h
          · exact Or.inl h
          · simp only [conn.Conn.timers, h]; exact h2_wake), h_win, h_wl1, h_wl2,
      fun _ => ⟨h_blen, h_bbytes⟩, fun h => absurd hadv h, fun h => absurd hadv h, fun h => absurd hadv h, ?_,
      h_pa, repair, mssAdv, congrArg conn.EcnState.timer_hold h_ecn3, fun _ => stopped,
      fun _ => pruned, fun h => absurd hadv h, fun _ => h_ecn3, fun h => absurd hadv h⟩
    intro _ full hold
    obtain ⟨actual, actualRun, timer⟩ := advance_una_inner_full_ack_timer iR iM eR eM lwB lwE
      self2 ack seg.stamps ece_on hcms2 hsend_buf hsk1_inv hiss_lo hiss_hi huna_ge hadv hack_le hmax_lim
      hwf2 hvalid hbound hacked_u
    obtain rfl := TcpLayerArrive.ok_inj (actualRun.symm.trans hs3_run)
    have held : self2.ecn.timer_hold = true :=
      hold.elim id (fun after => (congrArg conn.EcnState.timer_hold h_ecn3).symm.trans after)
    rcases timer full held with
      ⟨_, deadline⟩ | allocated
    · exact deadline
    · rw [allocated]
  · have hcond : ((self2.send.una < ack) && (ack <= self2.send.max)) = false := by
      simp only [self2, self1, c0, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      exact Or.inl hadv
    simp only [hcond, Bool.false_eq_true, ↓reduceIte, arrive_has_spec, bind_ok]
    by_cases hdup : ((((ack = self2.send.una) && (seg.text = 0#usize)) &&
        (¬ ((seg.flags &&& arrive.FIN) != 0#u8))) && (self2.send.max > self2.send.una)) &&
        (self2.send.una > self2.send.iss)
    · have hlt_m : self2.send.una.val < self2.send.max.val := by
        have guard := hdup
        simp only [Bool.and_eq_true, decide_eq_true_eq] at guard
        exact guard.1.2
      obtain ⟨cm3, rs3, cg3, ka3, ecn3, sc3, cb3, hdup_run, hwf3, hdef3, hcms3,
        he3_1, he3_2, he3_hold, hu3, hua3, hpm3, htba3, htb3, hto3, fresh, notFresh, cap, repair, recovery, mssDup, -⟩ :=
        duplicate_total_cap_spec iR iM eR eM lwE self2 seg.window ece_on newSack hcms2 hsk1_inv
          (by change seq.CYCLE.val ≤ c.send.una.val; omega) hlt_m hmax_lim hwf2
      refine ⟨{ self2 with
          incarnation.cold_mask := cm3, incarnation.resend := rs3, incarnation.congestion := cg3,
          incarnation.karn := { self2.karn with active := ka3 },
          incarnation.ecn := ecn3, incarnation.send_cold := sc3,
          incarnation.cc := { self2.cc with cubic := cb3 } },
        by simp only [hdup, ↓reduceIte, hdup_run], hcms3, hdef3.trans hdef2,
        hwf3, hbound, rfl, hsend_buf, rfl, hsk1_inv, hsk1_cap,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, by simp only [hadv, ↓reduceIte]; rfl, by simp only [hadv, ↓reduceIte]; rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        hu3, hpm3, htba3, htb3, hto3, he3_1.trans he2_1, he3_2.trans he2_2, h2_persist, h2_ack, h2_tw, rfl, h2_wake,
        rfl, rfl, rfl, fun h => absurd h hadv, fun _ => rfl,
        fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hua3, he3_hold⟩, ?_, fun advancing => (hadv advancing).elim,
        rfl, repair, mssDup, he3_hold, fun h => absurd h hadv, fun h => absurd h hadv, fun _ => rfl,
        fun h => absurd h hadv, fun _ => ⟨fun _ => hdup_run, fun h => absurd hdup h⟩⟩
      have source : duplicateAckTest self2 seg ack = true := hdup
      intro _
      refine ⟨⟨rfl, rfl, ?_, fun _ guard => fresh guard, fun _ guard capped => cap guard capped⟩, ?_⟩
      · rintro (impossible | notGuard)
        · exact (impossible source).elim
        · exact notFresh notGuard
      · exact fun noEntry => recovery (fun guard => noEntry ⟨source, guard⟩)
    · refine ⟨self2, by simp only [hdup, Bool.false_eq_true, ↓reduceIte], hcms2, hdef2, hwf2, hbound, rfl, hsend_buf, rfl,
        hsk1_inv, hsk1_cap,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, by simp only [hadv, ↓reduceIte]; rfl, by simp only [hadv, ↓reduceIte]; rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, he2_1, he2_2, h2_persist, h2_ack, h2_tw, rfl, h2_wake,
        rfl, rfl, rfl, fun h => absurd h hadv, fun _ => rfl,
        fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_, fun advancing => (hadv advancing).elim,
        rfl, rfl, rfl, rfl, fun h => absurd h hadv, fun h => absurd h hadv, fun _ => rfl,
        fun h => absurd h hadv, fun _ => ⟨fun h => absurd h hdup, fun _ => rfl⟩⟩
      have noSource : duplicateAckTest self2 seg ack ≠ true := hdup
      intro _
      exact ⟨⟨rfl, rfl, fun _ => rfl, fun impossible _ => (noSource impossible).elim,
        fun impossible _ _ => (noSource impossible).elim⟩, fun _ => ⟨rfl, rfl⟩⟩

/-- The identity and coverage of a Karn marker after an advancing ACK. -/
def AckAdvancingKarn (before after : conn.Conn B E) (ack : U64) : Prop :=
  after.karn.seq = before.karn.seq ∧ after.karn.sent_at = before.karn.sent_at ∧
  (after.karn.active = true →
    before.karn.active = true ∧ ack.val < before.karn.seq.val ∧ before.agreed.stamps = .Off)

theorem advancing_ack_stage_spec
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (row next : conn.Conn B E) (ack : U64) (seg : arrive.Seg) (ece : Bool)
    (fallback : Result (conn.Conn B E))
    (run : (if (row.send.una < ack) && (ack <= row.send.max) then
      arrive.Conn.advance_una_inner iR iM eR eM row ack seg.stamps ece
      else fallback) = ok next)
    (mask : ColdMaskSound row) (ring : RingWf lwB row.send_buffer)
    (sack : TcpLayerSackInv.RunsInv lwE row.sacked (row.send.una.val + 1) row.send.max.val)
    (issLo : seq.CYCLE.val ≤ row.send.iss.val) (issHi : row.send.iss.val < seq.LIMIT.val)
    (una : row.send.iss.val ≤ row.send.una.val) (ackMax : ack.val ≤ row.send.max.val)
    (maxLim : row.send.max.val ≤ seq.LIMIT.val)
    (congestion : CongestionWf row.congestion row.cc.cubic)
    (valid : (RttProofs.config row.rtt_config).Valid) (bounded : (RttProofs.tcp row.rtt).Bounded)
    (flight : row.send.max.val - row.send.una.val < 2 ^ UScalarTy.Usize.numBits)
    (advancing : row.send.una.val < ack.val) :
    (ack.val < row.send.max.val → next.timers.retransmit ≠ seq.FAR ∨
      seq.FAR.val ≤ next.now.val + max 1000 next.rtt.rto.val ∨
      (next.ecn.timer_hold = true ∧ row.ecn.timer_hold = true ∧
        next.timers.retransmit = row.timers.retransmit)) ∧
    AckAdvancingKarn row next ack ∧
    (row.send.iss.val < row.send.una.val →
      AckRttObservation iR iM eR eM row seg.stamps ack next.rtt valid) ∧
    (next.ecn.timer_hold = true → next.timers.retransmit = seq.FAR →
      (row.ecn.timer_hold = true ∧ row.timers.retransmit = seq.FAR) ∨
        seq.FAR.val ≤ next.now.val + max 1000 next.rtt.rto.val) := by
  have copied : min ack.val (match row.send.fin with
        | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
      max row.send.una.val (row.send.iss.val + 1) < 2 ^ UScalarTy.Usize.numBits := by
    have ackBound := Nat.min_le_left ack.val (match row.send.fin with
      | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val)
    have startBound := Nat.le_max_left row.send.una.val (row.send.iss.val + 1)
    omega
  have chosen : ((row.send.una < ack) && (ack <= row.send.max)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨advancing, ackMax⟩
  obtain ⟨actual, actualRun, armed, seqEq, sentEq, active, observed, holdSource⟩ := advance_una_inner_retransmit_karn
    iR iM eR eM lwB lwE row ack seg.stamps ece mask ring sack issLo issHi una advancing ackMax
    maxLim congestion valid bounded copied
  simp only [chosen, ↓reduceIte, actualRun] at run
  obtain rfl := TcpLayerArrive.ok_inj run
  exact ⟨armed, ⟨seqEq, sentEq, active⟩, observed, holdSource⟩

/-- An active Karn marker an advancing ACK does not cover stays active with Timestamps off
(RFC 6298 section 3: no sample is taken before the timed segment is acknowledged). -/
def AckKarnKept (before after : conn.Conn B E) (ack : U64) : Prop :=
  before.agreed.stamps = .Off → before.karn.active = true → ack.val < before.karn.seq.val →
    after.karn.active = true

theorem advancing_ack_stage_kept
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (row next : conn.Conn B E) (ack : U64) (seg : arrive.Seg) (ece : Bool)
    (fallback : Result (conn.Conn B E))
    (run : (if (row.send.una < ack) && (ack <= row.send.max) then
      arrive.Conn.advance_una_inner iR iM eR eM row ack seg.stamps ece
      else fallback) = ok next)
    (mask : ColdMaskSound row) (ring : RingWf lwB row.send_buffer)
    (sack : TcpLayerSackInv.RunsInv lwE row.sacked (row.send.una.val + 1) row.send.max.val)
    (issLo : seq.CYCLE.val ≤ row.send.iss.val) (issHi : row.send.iss.val < seq.LIMIT.val)
    (una : row.send.iss.val ≤ row.send.una.val) (ackMax : ack.val ≤ row.send.max.val)
    (maxLim : row.send.max.val ≤ seq.LIMIT.val)
    (congestion : CongestionWf row.congestion row.cc.cubic)
    (valid : (RttProofs.config row.rtt_config).Valid) (bounded : (RttProofs.tcp row.rtt).Bounded)
    (flight : row.send.max.val - row.send.una.val < 2 ^ UScalarTy.Usize.numBits)
    (advancing : row.send.una.val < ack.val) :
    AckKarnKept row next ack := by
  have copied : min ack.val (match row.send.fin with
        | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
      max row.send.una.val (row.send.iss.val + 1) < 2 ^ UScalarTy.Usize.numBits := by
    have ackBound := Nat.min_le_left ack.val (match row.send.fin with
      | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val)
    have startBound := Nat.le_max_left row.send.una.val (row.send.iss.val + 1)
    omega
  have chosen : ((row.send.una < ack) && (ack <= row.send.max)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨advancing, ackMax⟩
  obtain ⟨actual, actualRun, kept⟩ := advance_una_inner_karn_kept
    iR iM eR eM lwB lwE row ack seg.stamps ece mask ring sack issLo issHi una advancing ackMax
    maxLim congestion valid bounded copied
  simp only [chosen, ↓reduceIte, actualRun] at run
  obtain rfl := TcpLayerArrive.ok_inj run
  exact kept

theorem advancing_ack_stage_syn
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (row next : conn.Conn B E) (ack : U64) (seg : arrive.Seg) (ece : Bool)
    (fallback : Result (conn.Conn B E))
    (run : (if (row.send.una < ack) && (ack <= row.send.max) then
      arrive.Conn.advance_una_inner iR iM eR eM row ack seg.stamps ece
      else fallback) = ok next)
    (mask : ColdMaskSound row) (ring : RingWf lwB row.send_buffer)
    (sack : TcpLayerSackInv.RunsInv lwE row.sacked (row.send.una.val + 1) row.send.max.val)
    (issLo : seq.CYCLE.val ≤ row.send.iss.val) (issHi : row.send.iss.val < seq.LIMIT.val)
    (una : row.send.iss.val ≤ row.send.una.val) (ackMax : ack.val ≤ row.send.max.val)
    (maxLim : row.send.max.val ≤ seq.LIMIT.val)
    (congestion : CongestionWf row.congestion row.cc.cubic)
    (valid : (RttProofs.config row.rtt_config).Valid) (bounded : (RttProofs.tcp row.rtt).Bounded)
    (flight : row.send.max.val - row.send.una.val < 2 ^ UScalarTy.Usize.numBits)
    (advancing : row.send.una.val < ack.val) :
    row.incarnation.send.una = row.incarnation.send.iss →
      ∃ (x : conn.Conn B E) (valid : (RttProofs.config x.incarnation.rtt_config).Valid),
        x.incarnation.rtt_config = row.incarnation.rtt_config ∧
        fictionet_core.rtt.Tcp.begin_data row.incarnation.rtt = ok x.incarnation.rtt ∧
        AckRttObservation iR iM eR eM x seg.stamps ack next.incarnation.rtt valid ∧
          x.now = row.now ∧ x.incarnation.karn = row.incarnation.karn ∧
          x.incarnation.agreed = row.incarnation.agreed ∧
          x.incarnation.send_cold.ts_offset = row.incarnation.send_cold.ts_offset := by
  have copied : min ack.val (match row.send.fin with
        | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
      max row.send.una.val (row.send.iss.val + 1) < 2 ^ UScalarTy.Usize.numBits := by
    have ackBound := Nat.min_le_left ack.val (match row.send.fin with
      | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val)
    have startBound := Nat.le_max_left row.send.una.val (row.send.iss.val + 1)
    omega
  have chosen : ((row.send.una < ack) && (ack <= row.send.max)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨advancing, ackMax⟩
  obtain ⟨actual, actualRun, syn⟩ := advance_una_inner_syn_observation
    iR iM eR eM lwB lwE row ack seg.stamps ece mask ring sack issLo issHi una advancing ackMax
    maxLim congestion valid bounded copied
  simp only [chosen, ↓reduceIte, actualRun] at run
  obtain rfl := TcpLayerArrive.ok_inj run
  exact syn

/-- The retransmission clocks, the idle deadlines and the TIME-WAIT reopen flag after an
advancing ACK on an ESTABLISHED row: `AdvanceUnaTimers` carried through `take_window`,
`zwp_acked`, `arm_idle` and `after_ack`, the idle timer and its deadlines kept when idle is off,
the reopen flag cleared, and with the send window zero the probe time cleared (`zwp_acked`,
RFC 9293 section 3.8.6.1). -/
def AckAdvancingTimers (before after : conn.Conn B E) (ack : U64) (ece : Bool) : Prop :=
  AdvanceUnaTimers before after ack ece ∧
  (before.idle = .Off → after.timers.idle = before.timers.idle ∧
    after.keep_alive_at = before.keep_alive_at ∧ after.user_timeout_at = before.user_timeout_at) ∧
  after.reopen.from_tw = false ∧
  (after.send.window = 0#u64 → after.retrans.probe_since = seq.FAR)

theorem advancing_ack_stage_timers
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (row next : conn.Conn B E) (ack : U64) (seg : arrive.Seg) (ece : Bool)
    (fallback : Result (conn.Conn B E))
    (run : (if (row.send.una < ack) && (ack <= row.send.max) then
      arrive.Conn.advance_una_inner iR iM eR eM row ack seg.stamps ece
      else fallback) = ok next)
    (mask : ColdMaskSound row) (ring : RingWf lwB row.send_buffer)
    (sack : TcpLayerSackInv.RunsInv lwE row.sacked (row.send.una.val + 1) row.send.max.val)
    (issLo : seq.CYCLE.val ≤ row.send.iss.val) (issHi : row.send.iss.val < seq.LIMIT.val)
    (una : row.send.iss.val ≤ row.send.una.val) (ackMax : ack.val ≤ row.send.max.val)
    (maxLim : row.send.max.val ≤ seq.LIMIT.val)
    (congestion : CongestionWf row.congestion row.cc.cubic)
    (valid : (RttProofs.config row.rtt_config).Valid) (bounded : (RttProofs.tcp row.rtt).Bounded)
    (flight : row.send.max.val - row.send.una.val < 2 ^ UScalarTy.Usize.numBits)
    (advancing : row.send.una.val < ack.val) :
    AdvanceUnaTimers row next ack ece ∧ next.timers.idle = row.timers.idle ∧
      next.keep_alive_at = row.keep_alive_at ∧ next.user_timeout_at = row.user_timeout_at ∧
      next.reopen.from_tw = false := by
  have copied : min ack.val (match row.send.fin with
        | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
      max row.send.una.val (row.send.iss.val + 1) < 2 ^ UScalarTy.Usize.numBits := by
    have ackBound := Nat.min_le_left ack.val (match row.send.fin with
      | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val)
    have startBound := Nat.le_max_left row.send.una.val (row.send.iss.val + 1)
    omega
  have chosen : ((row.send.una < ack) && (ack <= row.send.max)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨advancing, ackMax⟩
  obtain ⟨actual, actualRun, timers⟩ := advance_una_inner_timer_frame iR iM eR eM lwB lwE row ack
    seg.stamps ece mask ring sack issLo issHi una advancing ackMax maxLim congestion valid bounded copied
  obtain ⟨other, otherRun, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, idle, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, keepAlive, userTimeout, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, fromTw, _⟩ :=
    advance_una_inner_total_spec iR iM eR eM lwB lwE row ack seg.stamps ece mask ring sack issLo
      issHi una advancing ackMax maxLim congestion valid bounded copied
  simp only [chosen, ↓reduceIte, actualRun] at run
  obtain rfl := TcpLayerArrive.ok_inj run
  obtain rfl := TcpLayerArrive.ok_inj (otherRun.symm.trans actualRun)
  exact ⟨timers, idle, keepAlive, userTimeout, fromTw⟩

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
