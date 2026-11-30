import TcpLayerTopCloseArriveUnaSpec
import TcpLayerTopCloseArriveAckOfSynSpec

/-! # Phase 3 (close): total 2H Aeneas `*_spec` for `arrive.Conn.arrive_ack_with` on non-`TimeWait` synchronized states

Covers `Established`, `FinWait1`, `FinWait2`, `CloseWait`, `Closing`, `LastAck`
in a single unified total theorem `arrive_ack_with_sync_total_spec`.
-/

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

private theorem or3_mono {a b c x y : Bool} (hxy : x = true → y = true) :
    (((a || x) || b) || c) = true → (((a || y) || b) || c) = true := by
  cases a <;> cases x <;> cases y <;> cases b <;> cases c <;> simp_all

private theorem or_mono {a b c d : Bool} (h1 : a = true → c = true) (h2 : b = true → d = true) :
    (a || b) = true → (c || d) = true := by
  cases a <;> cases b <;> simp_all

private theorem coldMaskSound_of_window_nz {c c' : conn.Conn B E}
    (hc : ColdMaskSound c)
    (h1 : c'.tos = c.tos) (h2 : c'.hop_limit = c.hop_limit) (h3 : c'.ecn = c.ecn)
    (h4 : c'.agreed = c.agreed) (h5 : c'.send_cold.urgent_active = c.send_cold.urgent_active)
    (h6 : c'.send_cold.prev_loss_end = c.send_cold.prev_loss_end)
    (h7 : c'.congestion.recovery = c.congestion.recovery)
    (h8 : c'.state = c.state)
    (h9 : c'.send.window = 0#u64 → c.send.window = 0#u64)
    (h10 : c'.early.len = c.early.len) (h11 : c'.settings.algorithm = c.settings.algorithm)
    (h12 : c'.sacked.len = c.sacked.len) (h13 : c'.reopen.from_tw = c.reopen.from_tw)
    (h14 : c'.retrans.r1_advised = c.retrans.r1_advised)
    (h15 : c'.recv_cold.urgent_signaled = c.recv_cold.urgent_signaled)
    (h16 : c'.cold_mask = c.cold_mask) :
    ColdMaskSound c' := by
  constructor
  · intro htx
    rw [h16]; apply hc.1
    unfold coldTx at htx ⊢
    rw [h1, h2, h3, h4, h5, h6, h7, h8, h10, h11] at htx
    exact or3_mono (fun hx => by
      rw [Bool.and_eq_true] at hx ⊢
      exact ⟨hx.1, beq_iff_eq.mpr (h9 (beq_iff_eq.mp hx.2))⟩) htx
  · intro hrx
    rw [h16]; apply hc.2
    unfold coldRx at hrx ⊢
    rwa [h5, h6, h7, h12, h13, h14, h3, h4, h11, h15] at hrx

private theorem coldMaskSound_of_state_change {c c' : conn.Conn B E}
    (hc : ColdMaskSound c)
    (h1 : c'.tos = c.tos) (h2 : c'.hop_limit = c.hop_limit) (h3 : c'.ecn = c.ecn)
    (h4 : c'.agreed = c.agreed) (h5 : c'.send_cold.urgent_active = c.send_cold.urgent_active)
    (h6 : c'.send_cold.prev_loss_end = c.send_cold.prev_loss_end)
    (h7 : c'.congestion.recovery = c.congestion.recovery)
    (h8 : (match c'.state with | .Closed | .Listen | .SynSent => false | _ => true) = true →
          (match c.state with | .Closed | .Listen | .SynSent => false | _ => true) = true)
    (h9 : c'.send.window = c.send.window)
    (h10 : c'.early.len = c.early.len) (h11 : c'.settings.algorithm = c.settings.algorithm)
    (h12 : c'.sacked.len = c.sacked.len) (h13 : c'.reopen.from_tw = c.reopen.from_tw)
    (h14 : c'.retrans.r1_advised = c.retrans.r1_advised)
    (h15 : c'.recv_cold.urgent_signaled = c.recv_cold.urgent_signaled)
    (h16 : (c'.cold_mask.val &&& conn.COLD_TX.val) = (c.cold_mask.val &&& conn.COLD_TX.val))
    (h17 : (c'.cold_mask.val &&& conn.COLD_RX.val) = (c.cold_mask.val &&& conn.COLD_RX.val)) :
    ColdMaskSound c' := by
  constructor
  · intro htx
    rw [h16]; apply hc.1
    unfold coldTx at htx ⊢
    rw [h1, h2, h3, h4, h5, h6, h7, h9, h10, h11] at htx
    exact or3_mono (fun hx => by
      rw [Bool.and_eq_true] at hx ⊢
      exact ⟨h8 hx.1, hx.2⟩) htx
  · intro hrx
    rw [h17]; apply hc.2
    unfold coldRx at hrx ⊢
    rwa [h5, h6, h7, h12, h13, h14, h3, h4, h11, h15] at hrx

private theorem mask_tx_rx_of_clear_close_bits (m : U8) :
    ((m &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW)).val &&& conn.COLD_TX.val) = (m.val &&& conn.COLD_TX.val) ∧
    ((m &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW)).val &&& conn.COLD_RX.val) = (m.val &&& conn.COLD_RX.val) := by
  have htx : (~~~(conn.COLD_DEFERRED ||| conn.COLD_IW)).val &&& conn.COLD_TX.val = conn.COLD_TX.val := by
    unfold conn.COLD_DEFERRED conn.COLD_IW conn.COLD_TX; decide
  have hrx : (~~~(conn.COLD_DEFERRED ||| conn.COLD_IW)).val &&& conn.COLD_RX.val = conn.COLD_RX.val := by
    unfold conn.COLD_DEFERRED conn.COLD_IW conn.COLD_RX; decide
  have ha : (m &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW)).val = m.val &&& (~~~(conn.COLD_DEFERRED ||| conn.COLD_IW)).val :=
    BitVec.toNat_and m.bv (~~~(conn.COLD_DEFERRED ||| conn.COLD_IW)).bv
  constructor
  · rw [ha, Nat.and_assoc, htx]
  · rw [ha, Nat.and_assoc, hrx]

/-- An ACK transition that retains an active state keeps the retransmission clock and RTT. -/
private theorem after_ack_retransmit_frame (c : conn.Conn B E)
    {step : arrive.Step} {final : conn.Conn B E}
    (run : arrive.Conn.after_ack iR iM eR eM c = ok (step, final))
    (notClosed : final.state ≠ .Closed) (notWait : final.state ≠ .TimeWait) :
    final.timers.retransmit = c.timers.retransmit ∧ final.now = c.now ∧ final.rtt = c.rtt ∧
      final.ecn.timer_hold = c.ecn.timer_hold := by
  obtain ⟨actualStep, actual, eq, normal, finished⟩ := after_ack_spec iR iM eR eM c
  rw [run] at eq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj eq)
  by_cases fin : (match c.send.fin with | .Sent at' => c.send.una.val > at'.val | _ => false)
  · obtain ⟨wait, closing, last, other⟩ := finished fin
    by_cases isWait : c.state = .FinWait1
    · obtain ⟨_, off, on⟩ := wait isWait
      cases idle : c.idle with
      | Off => rw [off idle]; exact ⟨rfl, rfl, rfl, rfl⟩
      | On =>
        obtain ⟨idl, w, same, _, _⟩ := on idle
        rw [same]; exact ⟨rfl, rfl, rfl, rfl⟩
    · by_cases isClosing : c.state = .Closing
      · obtain ⟨_, tm, same, _⟩ := closing isClosing
        exact False.elim (notWait (by rw [same]))
      · by_cases isLast : c.state = .LastAck
        · obtain ⟨_, same⟩ := last isLast
          exact False.elim (notClosed (by rw [same]))
        · rw [(other isWait isClosing isLast).2]
          exact ⟨rfl, rfl, rfl, rfl⟩
  · rw [(normal fin).2]
    exact ⟨rfl, rfl, rfl, rfl⟩

/-- `after_ack` never writes the RTT state. -/
private theorem after_ack_rtt (c : conn.Conn B E)
    {step : arrive.Step} {final : conn.Conn B E}
    (run : arrive.Conn.after_ack iR iM eR eM c = ok (step, final)) :
    final.incarnation.rtt = c.incarnation.rtt := by
  obtain ⟨actualStep, actual, eq, normal, finished⟩ := after_ack_spec iR iM eR eM c
  rw [run] at eq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj eq)
  by_cases fin : (match c.send.fin with | .Sent at' => c.send.una.val > at'.val | _ => false)
  · obtain ⟨wait, closing, last, other⟩ := finished fin
    by_cases isWait : c.state = .FinWait1
    · obtain ⟨_, off, on⟩ := wait isWait
      cases idle : c.idle with
      | Off => rw [off idle]
      | On =>
        obtain ⟨idl, w, same, _, _⟩ := on idle
        rw [same]
    · by_cases isClosing : c.state = .Closing
      · obtain ⟨_, tm, same, _⟩ := closing isClosing
        rw [same]
      · by_cases isLast : c.state = .LastAck
        · obtain ⟨_, same⟩ := last isLast
          rw [same]
        · rw [(other isWait isClosing isLast).2]
  · rw [(normal fin).2]

/-- Fields used by the ACK proofs survive the final state transition. -/
private theorem after_ack_sender_frame (c : conn.Conn B E)
    {step : arrive.Step} {final : conn.Conn B E}
    (run : arrive.Conn.after_ack iR iM eR eM c = ok (step, final)) :
    final.incarnation.karn = c.incarnation.karn ∧
      final.send.window = c.send.window ∧
      final.retrans.una_since = c.retrans.una_since ∧
      final.retrans.retransmissions = c.retrans.retransmissions ∧
      final.send.iss = c.send.iss ∧ final.send.una = c.send.una ∧
      final.send.max = c.send.max ∧ final.congestion = c.congestion ∧ final.ecn = c.ecn := by
  obtain ⟨actualStep, actual, eq, normal, finished⟩ := after_ack_spec iR iM eR eM c
  rw [run] at eq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj eq)
  by_cases fin : (match c.send.fin with | .Sent at' => c.send.una.val > at'.val | _ => false)
  · obtain ⟨wait, closing, last, other⟩ := finished fin
    by_cases isWait : c.state = .FinWait1
    · obtain ⟨_, off, on⟩ := wait isWait
      cases idle : c.idle with
      | Off => rw [off idle]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      | On =>
        obtain ⟨idl, w, same, _, _⟩ := on idle
        rw [same]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · by_cases isClosing : c.state = .Closing
      · obtain ⟨_, tm, same, _⟩ := closing isClosing
        rw [same]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · by_cases isLast : c.state = .LastAck
        · obtain ⟨_, same⟩ := last isLast
          rw [same]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · rw [(other isWait isClosing isLast).2]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [(normal fin).2]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The duplicate decision reads the actual row after ECE handling. The
source test and the fresh congestion guard are both needed to start a loss. -/
def duplicateAckTest (before : conn.Conn B E) (seg : arrive.Seg) (ack : U64) : Bool :=
  ((((ack = before.send.una) && (seg.text = 0#usize)) &&
    (¬ ((seg.flags &&& arrive.FIN) != 0#u8))) && (before.send.max > before.send.una)) &&
      (before.send.una > before.send.iss)

/-- Source guard for entering fast recovery on a duplicate ACK. -/
def DuplicateAckEntry (before : conn.Conn B E) (seg : arrive.Seg) (ack : U64) : Prop :=
  duplicateAckTest before seg ack = true ∧ DuplicateFirstGuard before seg.window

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

private theorem ack_duplicate_after_sack (before acked next : conn.Conn B E) (seg : arrive.Seg)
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

private theorem ack_sack_stage_spec (lwE : PoolProofs.Lawful eR eM) (row : conn.Conn B E)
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
      · obtain ⟨_, _, _, _, _, _, _, _, _, k1, k2, k3, k4, k5, k6, -⟩ := entered short
        exact ⟨k1, k2, k3, k4, k5, k6⟩
    have mssKept : next.congestion.mss = row.congestion.mss := by
      by_cases short : row.incarnation.congestion.recovery ≠ .None ∨
        row.send.una.val - 1 < row.congestion.recover.val ∨
        row.send.max.val ≤ row.send.una.val ∨ edge.val ≤ row.send.una.val
      · rw [stopped short]
      · obtain ⟨_, _, _, _, m, _⟩ := entered short
        exact m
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

/-- The SACK check uses the sender state after the advancing or duplicate ACK
step. The later window and timer updates keep the selected congestion state. -/
def AckSackStage (lwE : PoolProofs.Lawful eR eM) (before row : conn.Conn B E)
    (seg : arrive.Seg) (ack : U64) (sack_len : U8) : Prop :=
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
        acked.retrans.una_since = before.now ∧ acked.retrans.retransmissions = 0#u8)) ∧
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
        ∃ ns : Bool, arrive.Conn.duplicate iR iM eR eM prepared seg.window ece ns = ok acked) ∧
      (duplicateAckTest prepared seg ack ≠ true → acked = prepared)) ∧
    acked.agreed = before.agreed ∧ row.ecn = selected.ecn ∧
    row.recovery_exit = selected.recovery_exit

/-- A new-data ACK keeps the recovery point unless the SACK stage starts
a loss episode. That entry requires an outstanding flight and sets its
recovery point to the last octet sent. -/
theorem AckSackStage.advancing_recovery
    {lwE : PoolProofs.Lawful eR eM} {before row : conn.Conn B E}
    {seg : arrive.Seg} {ack : U64} {sack_len : U8}
    (stage : AckSackStage iR iM eR eM lwE before row seg ack sack_len)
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
    {seg : arrive.Seg} {ack : U64} {sack_len : U8}
    (stage : AckSackStage iR iM eR eM lwE before row seg ack sack_len)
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
private theorem ack_stage_spec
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
    (hsk1_inv : TcpLayerSackInv.RunsInv lwE sk1 c.send.una.val c.send.max.val)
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
    TcpLayerSackInv.RunsInv lwE self3.sacked self3.send.una.val self3.send.max.val ∧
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
        he3_1, he3_2, he3_hold, hu3, hua3, hpm3, htba3, htb3, hto3, fresh, notFresh, cap, repair, recovery, mssDup⟩ :=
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

private theorem advancing_ack_stage_spec
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (row next : conn.Conn B E) (ack : U64) (seg : arrive.Seg) (ece : Bool)
    (fallback : Result (conn.Conn B E))
    (run : (if (row.send.una < ack) && (ack <= row.send.max) then
      arrive.Conn.advance_una_inner iR iM eR eM row ack seg.stamps ece
      else fallback) = ok next)
    (mask : ColdMaskSound row) (ring : RingWf lwB row.send_buffer)
    (sack : TcpLayerSackInv.RunsInv lwE row.sacked row.send.una.val row.send.max.val)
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

private theorem advancing_ack_stage_kept
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (row next : conn.Conn B E) (ack : U64) (seg : arrive.Seg) (ece : Bool)
    (fallback : Result (conn.Conn B E))
    (run : (if (row.send.una < ack) && (ack <= row.send.max) then
      arrive.Conn.advance_una_inner iR iM eR eM row ack seg.stamps ece
      else fallback) = ok next)
    (mask : ColdMaskSound row) (ring : RingWf lwB row.send_buffer)
    (sack : TcpLayerSackInv.RunsInv lwE row.sacked row.send.una.val row.send.max.val)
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

private theorem advancing_ack_stage_syn
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (row next : conn.Conn B E) (ack : U64) (seg : arrive.Seg) (ece : Bool)
    (fallback : Result (conn.Conn B E))
    (run : (if (row.send.una < ack) && (ack <= row.send.max) then
      arrive.Conn.advance_una_inner iR iM eR eM row ack seg.stamps ece
      else fallback) = ok next)
    (mask : ColdMaskSound row) (ring : RingWf lwB row.send_buffer)
    (sack : TcpLayerSackInv.RunsInv lwE row.sacked row.send.una.val row.send.max.val)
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

private theorem advancing_ack_stage_timers
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (row next : conn.Conn B E) (ack : U64) (seg : arrive.Seg) (ece : Bool)
    (fallback : Result (conn.Conn B E))
    (run : (if (row.send.una < ack) && (ack <= row.send.max) then
      arrive.Conn.advance_una_inner iR iM eR eM row ack seg.stamps ece
      else fallback) = ok next)
    (mask : ColdMaskSound row) (ring : RingWf lwB row.send_buffer)
    (sack : TcpLayerSackInv.RunsInv lwE row.sacked row.send.una.val row.send.max.val)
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
    after.retrans.una_since = before.now ∧ after.retrans.retransmissions = 0#u8) ∧
  (¬ before.send.una.val < ack.val →
    let probe := before.send.iss.val < before.send.una.val ∧
      (before.send.window = 0#u64 ∨ after.send.window = 0#u64)
    (probe → after.retrans.una_since = before.now ∧ after.retrans.retransmissions = 0#u8) ∧
    (¬ probe → after.retrans.una_since = before.retrans.una_since ∧
      after.retrans.retransmissions = before.retrans.retransmissions))

/-- The walk of `accept_ack` up to `after_ack`: the ACK stage's row `r`, the facts
`accept_ack_stage_detail_spec` states about it, and the row facts `accept_ack_sync_detail_spec`
carries through `after_ack`. -/
private theorem accept_ack_stage_core
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ack : U64)
    (hir : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val)
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
              c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hcms : ColdMaskSound c)
    (hsend_buf : RingWf lwB c.send_buffer)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked c.send.una.val c.send.max.val)
    (hiss_lo : seq.CYCLE.val ≤ c.send.iss.val) (hiss_hi : c.send.iss.val < seq.LIMIT.val)
    (huna_ge : c.send.iss.val ≤ c.send.una.val) (_huna_le_max : c.send.una.val ≤ c.send.max.val)
    (hmax_lim : c.send.max.val ≤ seq.LIMIT.val) (huna_lim : c.send.una.val < seq.LIMIT.val)
    (hrx_lim : c.recv.next.val < seq.LIMIT.val)
    (hsh : c.agreed.send_shift.val ≤ 14)
    (hwf : CongestionWf c.congestion c.cc.cubic)
    (hvalid : (RttProofs.config c.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.rtt).Bounded)
    (hflight_usize : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits) :
    ∃ (step : arrive.Step) (c' r : conn.Conn B E),
      (arrive.Conn.accept_ack iR iM eR eM c seg sack sack_len ack = ok (step, c') ∧
      r.state = c.state ∧ r.now = c.now ∧ r.owes = c.owes ∧ r.ack_owed = c.ack_owed ∧
      r.reports = c.reports ∧ r.send.fin = c.send.fin ∧ r.keep_alive_owed = c.keep_alive_owed ∧
      r.timers.ack = c.timers.ack ∧ r.timers.persist = c.timers.persist ∧
      (r.timers.time_wait = c.timers.time_wait ∧ r.incarnation.tw_at_far = c.incarnation.tw_at_far ∧
        (r.timers.wake.val = min r.timers.retransmit.val
          (min r.timers.ack.val (min r.timers.time_wait.val
            (min r.timers.persist.val r.timers.idle.val))) ∨
         r.timers = c.timers)) ∧
      (¬ c.send.una.val < ack.val →
        r.rtt = c.rtt ∧ r.reopen = c.reopen ∧
        (r.send_cold.urgent = c.send_cold.urgent ∧
          r.send_cold.urgent_active = c.send_cold.urgent_active) ∧
        ((r.timers.retransmit = c.timers.retransmit ∨
           r.timers.retransmit = core.num.U64.saturating_add c.now (connRtoU64 c)) ∧
          (c.timers.retransmit ≠ seq.FAR →
            c.timers.retransmit.val ≤ r.timers.retransmit.val)) ∧
        (r.retrans.una_since = c.retrans.una_since ∨ r.retrans.una_since = c.now) ∧
        (r.retrans.probe_since = c.retrans.probe_since ∨ r.retrans.probe_since = seq.FAR) ∧
        (r.outstanding_since = c.outstanding_since ∨ r.outstanding_since = c.now) ∧
        (c.idle = .Off → r.timers.idle = c.timers.idle ∧ r.keep_alive_at = c.keep_alive_at ∧
          r.user_timeout_at = c.user_timeout_at) ∧
        (c.idle = .On → r.keep_alive_at = keepAliveVal r ∧ r.user_timeout_at = userTimeoutVal r ∧
          r.timers.idle.val = min (keepAliveVal r).val (userTimeoutVal r).val)) ∧
      (¬ c.send.una.val < ack.val →
        ∃ (mw : U64) (before : conn.Conn B E),
          mw.val = max c.send.max_window.val (seg.window.val * 2 ^ c.agreed.send_shift.val) ∧
          (do
            let initialRow := { c with incarnation.send := { c.send with max_window := mw }, recovery_exit := none }
            let (prepared, _) ← if (sack_len > 0#u8) &&
                (match c.agreed.sack with | .Off => false | .On => true) then
              do
                let (found, next) ← arrive.Conn.ingest_sack_blocks iR iM eR eM initialRow sack sack_len
                  ((ack = c.send.una) && (c.congestion.duplicate_acks < 2#u64))
                ok (next, found)
              else ok (initialRow, false)
            if (match c.agreed.ecn with | .Off => false | .On => true) &&
                ((seg.flags &&& arrive.ECE) != 0#u8) then
              arrive.Conn.handle_ece iR iM eR eM prepared
              else ok prepared) = ok before ∧
          before.send.una = c.send.una ∧ before.send.max = c.send.max ∧
          before.send.iss = c.send.iss ∧
          before.karn = c.karn ∧ before.settings.algorithm = c.settings.algorithm ∧
          before.send_cold = { c.send_cold with ep_seg_sent := before.send_cold.ep_seg_sent } ∧
          EceAckFrame c.congestion before.congestion ∧
          AckDuplicateOutcome before r seg ack
            ((match c.agreed.ecn with | .Off => false | .On => true) &&
              ((seg.flags &&& arrive.ECE) != 0#u8))) ∧
      (c.send.iss.val < c.send.una.val → c.send.una.val < ack.val →
        AckAdvancingKarn c r ack ∧ AckRttObservation iR iM eR eM c seg.stamps ack r.rtt hvalid) ∧
      (c.send.una.val < ack.val → ack = c.send.max →
        ((((match c.agreed.ecn with | .Off => false | .On => true) &&
          ((seg.flags &&& arrive.ECE) != 0#u8)) = false ∧ c.ecn.timer_hold = true) ∨
          r.ecn.timer_hold = true) →
        (core.num.U64.saturating_add r.now (connRtoU64 r)).val ≤ r.timers.retransmit.val) ∧
      (c.send.una.val < ack.val →
        AckAdvancingTimers c r ack ((match c.agreed.ecn with | .Off => false | .On => true) &&
          ((seg.flags &&& arrive.ECE) != 0#u8))) ∧
      (let finAcked : Bool := match c.send.fin with
         | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
         | _ => false
       (finAcked = false → step = .Go ∧ c' = r) ∧
       (finAcked = true → c.state = .FinWait1 → step = .Go ∧
         (r.idle = .Off → c' = { r with incarnation.state := .FinWait2, changed := true }) ∧
         (r.idle = .On → ∃ idl w : U64,
           c' = { r with
             incarnation.state := .FinWait2, changed := true,
             incarnation.timers := { r.incarnation.timers with idle := idl, wake := w },
             incarnation.keep_alive_at := keepAliveVal { r with incarnation.state := .FinWait2 },
             incarnation.user_timeout_at := userTimeoutVal { r with incarnation.state := .FinWait2 } } ∧
           idl.val = min (keepAliveVal { r with incarnation.state := .FinWait2 }).val
             (userTimeoutVal { r with incarnation.state := .FinWait2 }).val ∧
           w.val = min r.incarnation.timers.retransmit.val
             (min r.incarnation.timers.ack.val (min r.incarnation.timers.time_wait.val
               (min r.incarnation.timers.persist.val idl.val))))) ∧
       (finAcked = true → c.state = .Closing → step = .Go ∧
         ∃ tm : conn.Timers,
           c' = { r with
             incarnation.state := .TimeWait, changed := true, incarnation.timers := tm,
             incarnation.keep_alive_at := seq.FAR, incarnation.user_timeout_at := seq.FAR,
             incarnation.tw_at_far := decide (r.now.val + 2 * TcpProtoSpec.mslMs = seq.FAR.val) } ∧
           tm.retransmit = seq.FAR ∧ tm.ack = seq.FAR ∧ tm.persist = seq.FAR ∧ tm.idle = seq.FAR ∧
           tm.time_wait.val = min (r.now.val + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
           tm.wake = tm.time_wait))) ∧
      arrive.Conn.after_ack iR iM eR eM r = ok (step, c') ∧
      (AckSackStage iR iM eR eM lwE c r seg ack sack_len ∧ AckStall c r ack) ∧
      (c.incarnation.send.una = c.incarnation.send.iss → c.send.una.val < ack.val →
        ∃ (x : conn.Conn B E) (valid : (RttProofs.config x.incarnation.rtt_config).Valid),
          x.incarnation.rtt_config = c.incarnation.rtt_config ∧
          fictionet_core.rtt.Tcp.begin_data c.incarnation.rtt = ok x.incarnation.rtt ∧
          AckRttObservation iR iM eR eM x seg.stamps ack r.incarnation.rtt valid ∧
          x.now = c.now ∧ x.incarnation.karn = c.incarnation.karn ∧
          x.incarnation.agreed = c.incarnation.agreed ∧
          x.incarnation.send_cold.ts_offset = c.incarnation.send_cold.ts_offset) ∧
      ColdMaskSound r ∧
      (r.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      CongestionWf r.congestion r.cc.cubic ∧
      (RttProofs.tcp r.rtt).Bounded ∧ r.rtt_config = c.rtt_config ∧
      RingWf lwB r.send_buffer ∧
      (lwB.view r.send_buffer.storage).length = (lwB.view c.send_buffer.storage).length ∧
      TcpLayerSackInv.RunsInv lwE r.sacked r.send.una.val r.send.max.val ∧
      (lwE.view r.sacked.rows).length = (lwE.view c.sacked.rows).length ∧
      r.send.iss = c.send.iss ∧
      r.send.una = (if c.send.una.val < ack.val then ack else c.send.una) ∧
      r.send.max = c.send.max ∧
      r.send.next = (if c.send.una.val < ack.val then
        (if c.send.next < ack then ack else c.send.next) else c.send.next) ∧
      r.send.max_window.val = max c.send.max_window.val (seg.window.val * 2 ^ c.agreed.send_shift.val) ∧
      r.recv = c.recv ∧
      r.now = c.now ∧ r.ends = c.ends ∧ r.agreed = c.agreed ∧
      r.tx_base_sum = c.tx_base_sum ∧ r.tx_max_len = c.tx_max_len ∧
      r.nagle = c.nagle ∧ r.idle = c.idle ∧ r.ts_recent = c.ts_recent ∧
      r.last_ack_sent = c.last_ack_sent ∧ r.last_send = c.last_send ∧
      r.ack_delay_ms = c.ack_delay_ms ∧ r.opened = c.opened ∧ r.isn = c.isn ∧
      r.probes_unanswered = c.probes_unanswered ∧ r.bound = c.bound ∧ r.reset = c.reset ∧
      r.keep_alive_ms = c.keep_alive_ms ∧ r.user_timeout_ms = c.user_timeout_ms ∧
      r.last_heard = c.last_heard ∧ r.keep_alive_from = c.keep_alive_from ∧
      r.soft_error = c.soft_error ∧ r.generation = c.generation ∧
      r.tos = c.tos ∧ r.hop_limit = c.hop_limit ∧ r.challenge = c.challenge ∧
      r.recv_cold = c.recv_cold ∧ r.settings.algorithm = c.settings.algorithm ∧
      r.offer_timestamps = c.offer_timestamps ∧
      r.settings = c.settings ∧ r.settings.r2_ms = c.settings.r2_ms ∧
      r.retrans.r2_syn_ms = c.retrans.r2_syn_ms ∧
      r.retrans.probe_seen = c.retrans.probe_seen ∧
      r.retrans.negative_advice_owed = c.retrans.negative_advice_owed ∧
      r.send_cold.urgent = c.send_cold.urgent ∧ r.send_cold.path_mss = c.send_cold.path_mss ∧
      r.send_cold.ts_bytes_at = c.send_cold.ts_bytes_at ∧
      r.send_cold.ts_bytes = c.send_cold.ts_bytes ∧
      r.send_cold.ts_offset = c.send_cold.ts_offset ∧
      r.ecn.enabled = c.ecn.enabled ∧ r.ecn.ece_owed = c.ecn.ece_owed ∧
      r.has_rx_ack_window = true ∧ r.last_rx_ack_window = seg.window ∧
      ((c.send.una.val ≤ ack.val →
          ∃ pos : U64, seq.lift_seq c.recv.next seg.seq = ok pos ∧
            ((TcpProtoSpec.lt32 (UInt32.ofNat c.send.wl1.val) (UInt32.ofNat pos.val) ||
              (decide (UInt32.ofNat c.send.wl1.val = UInt32.ofNat pos.val) &&
               TcpProtoSpec.le32 (UInt32.ofNat c.send.wl2.val) (UInt32.ofNat ack.val))) = true →
              r.send.window.val = seg.window.val * 2 ^ c.agreed.send_shift.val ∧
              r.send.wl1 = pos ∧ r.send.wl2 = ack) ∧
            ((TcpProtoSpec.lt32 (UInt32.ofNat c.send.wl1.val) (UInt32.ofNat pos.val) ||
              (decide (UInt32.ofNat c.send.wl1.val = UInt32.ofNat pos.val) &&
               TcpProtoSpec.le32 (UInt32.ofNat c.send.wl2.val) (UInt32.ofNat ack.val))) = false →
              r.send.window.val = (if c.send.wl1 = pos ∧ c.send.wl2 = ack then c.send.window.val
                else c.send.window.val - (ack.val - c.send.una.val)) ∧
              r.send.wl1 = c.send.wl1 ∧ r.send.wl2 = c.send.wl2)) ∧
        (ack.val < c.send.una.val →
          r.send.window = c.send.window ∧ r.send.wl1 = c.send.wl1 ∧ r.send.wl2 = c.send.wl2) ∧
        (c.send.una.val < ack.val →
          r.send_buffer.len.val = c.send_buffer.len.val -
            (min ack.val (match c.send.fin with
              | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
              max c.send.una.val (c.send.iss.val + 1)) ∧
          ∀ k, k < r.send_buffer.len.val →
            ringByteAt lwB r.send_buffer k = ringByteAt lwB c.send_buffer
              ((min ack.val (match c.send.fin with
                | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
                max c.send.una.val (c.send.iss.val + 1)) + k)) ∧
        (¬ c.send.una.val < ack.val → r.send_buffer = c.send_buffer)) ∧
      (c.send.una.val < ack.val → ack.val < c.send.max.val →
        AckRtoArmed c r) ∧
      AckProbeAnswer c r ∧
      (c.send.una.val < ack.val → AckKarnKept c r ack) ∧
      (c.send.una.val < ack.val → AckAdvancingKarn c r ack) ∧
      r.recv_buffer = c.recv_buffer ∧ r.early = c.early ∧
      AckHoldSource c r ∧ r.congestion.repair = c.congestion.repair ∧
      r.congestion.mss = c.congestion.mss ∧
      ((c.ecn.timer_hold = true → r.ecn.timer_hold = true) ∧
      (r.send.window = 0#u64 → r.retrans.probe_since = seq.FAR) ∧
      (¬ c.send.una.val < ack.val →
        r.timers.retransmit = c.timers.retransmit ∨ r.ecn.timer_hold = true) ∧
      (c.send.una.val < ack.val → ack = c.send.max → r.ecn.timer_hold = false →
        r.timers.retransmit = seq.FAR) ∧
      (∃ (mw : U64) (sk1 : assemble.Runs E),
        mw.val = max c.send.max_window.val (seg.window.val * 2 ^ c.agreed.send_shift.val) ∧
        ((((sack_len > 0#u8) && (match c.agreed.sack with | .Off => false | .On => true)) = false ∧
            sk1 = c.sacked) ∨
          (((sack_len > 0#u8) && (match c.agreed.sack with | .Off => false | .On => true)) = true ∧
            ∃ (learned : Bool) (c1 : conn.Conn B E),
              arrive.Conn.ingest_sack_blocks iR iM eR eM
                ({ c with incarnation.send := { c.send with max_window := mw }, recovery_exit := none } : conn.Conn B E)
                sack sack_len ((ack = c.send.una) && (c.congestion.duplicate_acks < 2#u64)) =
                ok (learned, c1) ∧ sk1 = c1.sacked)) ∧
        (¬ c.send.una.val < ack.val → r.sacked = sk1) ∧
        (c.send.una.val < ack.val →
          assemble.Runs.prune_below eR eM sk1 ack = ok r.sacked ∨
            (r.sacked = sk1 ∧ sk1.len.val = 0)))) := by
    have hlim62 : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide
    have hw_lt : seg.window.val < 65536 := by
      have hb := seg.window.hBounds; simp [UScalarTy.numBits] at hb; omega
    have hcast_w : (core.convert.num.FromU64U16.from seg.window).val = seg.window.val := by
      change (UScalar.cast .U64 seg.window).val = seg.window.val
      rw [UScalar.cast_val_eq]; simp [UScalarTy.numBits]; omega
    obtain ⟨offered, hoff, hoffv, -⟩ := ok_of_spec
      (UScalar.ShiftLeft_spec (x := core.convert.num.FromU64U16.from seg.window)
        (y := c.agreed.send_shift) (UScalar.size .U64) (by simp [UScalarTy.numBits]; omega) rfl)
    have hoff_eq : offered.val = seg.window.val * 2 ^ c.agreed.send_shift.val := by
      rw [hoffv, hcast_w, Nat.shiftLeft_eq]
      have hpow : 2 ^ c.agreed.send_shift.val ≤ 2 ^ 14 := Nat.pow_le_pow_right (by omega) hsh
      exact Nat.mod_eq_of_lt (by rw [UScalar.size_def]; simp [UScalarTy.numBits]; nlinarith)
    set mw' : U64 := if offered > c.send.max_window then offered else c.send.max_window
    have hmw_ok : (if offered > c.send.max_window then ok offered else ok c.send.max_window) = ok mw' := by
      dsimp only [mw']; split <;> rfl
    have hmw_val : mw'.val = max c.send.max_window.val (seg.window.val * 2 ^ c.agreed.send_shift.val) := by
      dsimp only [mw']; split
      · rename_i h; have : c.send.max_window.val < offered.val := h; omega
      · rename_i h; have : ¬ (c.send.max_window.val < offered.val) := h; omega
    -- Step 1: SACK ingestion
    let c0 : conn.Conn B E := { c with incarnation.send := { c.send with max_window := mw' }, recovery_exit := none }
    have hcms0 : ColdMaskSound c0 :=
      coldMaskSound_of_window_nz hcms rfl rfl rfl rfl rfl rfl rfl rfl id rfl rfl rfl rfl rfl rfl rfl
    set sack_on : Bool := match c.agreed.sack with | .Off => false | .On => true
    let inspectNew : Bool := (ack = c.send.una) && (c.congestion.duplicate_acks < 2#u64)
    have hs1 : ∃ (learned : Bool) (sk1 : assemble.Runs E) (segments : U64) (cm1 : U8),
        let row := { c0 with
          sacked := sk1, incarnation.send_cold.ep_seg_sent := segments, incarnation.cold_mask := cm1 }
        (if (sack_len > 0#u8) && sack_on then
          do
            let (found, next) ← arrive.Conn.ingest_sack_blocks iR iM eR eM c0 sack sack_len inspectNew
            ok (next, found)
         else ok (c0, false)) = ok (row, learned) ∧
        TcpLayerSackInv.RunsInv lwE sk1 c.send.una.val c.send.max.val ∧
        (lwE.view sk1.rows).length = (lwE.view c.sacked.rows).length ∧
        (cm1.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
        ColdMaskSound row ∧
        ((((sack_len > 0#u8) && sack_on) = false ∧ sk1 = c.sacked) ∨
          (((sack_len > 0#u8) && sack_on) = true ∧
            ∃ c1 : conn.Conn B E,
              arrive.Conn.ingest_sack_blocks iR iM eR eM c0 sack sack_len inspectNew =
                ok (learned, c1) ∧ sk1 = c1.sacked)) := by
      by_cases hsl : (sack_len > 0#u8) && sack_on
      · obtain ⟨found, sk1, segments, cm1, hing, hinv1, hcap1, hdef1, hcms1⟩ :=
          ingest_sack_blocks_total_spec iR iM eR eM lwE c0 sack sack_len inspectNew hsacked huna_lim
        exact ⟨found, sk1, segments, cm1,
          by simp only [hsl, ↓reduceIte, hing, bind_ok, uncurry_apply_pair], hinv1, hcap1, hdef1, hcms1,
          Or.inr ⟨hsl, _, hing, rfl⟩⟩
      · exact ⟨false, c.sacked, c.send_cold.ep_seg_sent, c.cold_mask,
          by simp only [hsl, Bool.false_eq_true, ↓reduceIte]; rfl,
          hsacked, rfl, rfl, hcms0, Or.inl ⟨Bool.eq_false_iff.mpr hsl, rfl⟩⟩
    obtain ⟨learned, sk1, segments, cm1, hs1_ok, hsk1_inv, hsk1_cap, hdef1, hcms1, h1_src⟩ := hs1
    let self1 : conn.Conn B E := { c0 with
      sacked := sk1, incarnation.send_cold.ep_seg_sent := segments, incarnation.cold_mask := cm1 }
    -- Step 2: ECE handling
    set ecn_on : Bool := match c.agreed.ecn with | .Off => false | .On => true
    set ece_on : Bool := ecn_on && ((seg.flags &&& arrive.ECE) != 0#u8)
    have hs2 : ∃ (cm2 : U8) (tm2 : conn.Timers) (cg2 : congestion.Congestion)
        (ecn2 : conn.EcnState) (cb2 : congestion.Cubic),
        (if ece_on then arrive.Conn.handle_ece iR iM eR eM self1 else ok self1) =
        ok { self1 with
              incarnation.cold_mask := cm2, incarnation.timers := tm2, incarnation.congestion := cg2, incarnation.ecn := ecn2,
              incarnation.cc := { self1.cc with cubic := cb2 } } ∧
        CongestionWf cg2 cb2 ∧
        (cm2.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
        ColdMaskSound { self1 with
              incarnation.cold_mask := cm2, incarnation.timers := tm2, incarnation.congestion := cg2, incarnation.ecn := ecn2,
              incarnation.cc := { self1.cc with cubic := cb2 } } ∧
        ecn2.enabled = c.ecn.enabled ∧ ecn2.ece_owed = c.ecn.ece_owed ∧
        tm2.persist = c.timers.persist ∧ tm2.ack = c.timers.ack ∧
        tm2.time_wait = c.timers.time_wait ∧
        (tm2.wake.val = min tm2.retransmit.val
          (min tm2.ack.val (min tm2.time_wait.val (min tm2.persist.val tm2.idle.val))) ∨
         tm2 = c.timers) ∧
        tm2.idle = c.timers.idle ∧
        (tm2.retransmit = c.timers.retransmit ∨
         tm2.retransmit = core.num.U64.saturating_add c.now (connRtoU64 c)) ∧
        (c.timers.retransmit ≠ seq.FAR → c.timers.retransmit.val ≤ tm2.retransmit.val) ∧
        EceAckFrame c.congestion cg2 ∧
        (ece_on = false → tm2 = c.timers ∧ ecn2 = c.ecn) ∧
        (c.ecn.timer_hold = true → ecn2.timer_hold = true) ∧
        (tm2.retransmit = c.timers.retransmit ∨ ecn2.timer_hold = true) := by
      by_cases he : ece_on
      · obtain ⟨cm2, tm2, cg2, ecn2, cb2, hhe, hwf2, hdef2, hcms2, hack2, htw2, hpersist, hidle2,
          hrt2, hwake2, he1, he2, hdeadline, hframe⟩ := handle_ece_total_frame_spec iR iM eR eM self1 hwf
        exact ⟨cm2, tm2, cg2, ecn2, cb2, by simp only [he, ↓reduceIte, hhe],
          hwf2, hdef2.trans hdef1, hcms2 hcms1, he1, he2, hpersist, hack2, htw2, hwake2, hidle2, hrt2, (fun finite => hdeadline (Or.inl finite)), hframe,
          fun off => absurd (he.symm.trans off) (by decide), (handle_ece_hold hhe).2.1,
          handle_ece_rearm_held hhe⟩
      · exact ⟨cm1, c.timers, c.congestion, c.ecn, c.cc.cubic,
          by simp only [he, Bool.false_eq_true, ↓reduceIte]; rfl, hwf, hdef1, hcms1, rfl, rfl, rfl, rfl, rfl,
          Or.inr rfl, rfl, Or.inl rfl, fun _ => Nat.le_refl _, ⟨rfl, rfl, rfl, rfl, le_rfl, le_rfl, rfl⟩,
          fun _ => ⟨rfl, rfl⟩, id, Or.inl rfl⟩
    obtain ⟨cm2, tm2, cg2, ecn2, cb2, hs2_ok, hwf2, hdef2, hcms2, he2_1, he2_2, h2_persist, h2_ack,
      h2_tw, h2_wake, h2_idle, h2_rt, h2_deadline, h2_frame, h2_off, h2_mono, h2_rearm⟩ := hs2
    let self2 : conn.Conn B E := { self1 with
      incarnation.cold_mask := cm2, incarnation.timers := tm2, incarnation.congestion := cg2,
      incarnation.ecn := ecn2, incarnation.cc := { self1.cc with cubic := cb2 } }
    -- Step 3: advance_una_inner OR duplicate OR unchanged
    obtain ⟨acked, hs3_ok, ackedMask, ackedDeferred, ackedCongestion, h3_bd, h3_rcfg, h3_bwf, h3_bcap,
      h3_sk, h3_skcap, h3_st, h3_ow, h3_ao, h3_na, h3_id, h3_kao, h3_tsr, h3_now,
      h3_las, h3_ls, h3_ad, h3_en, h3_tbs, h3_tml, h3_ag, h3_iss, h3_una, h3_nxt,
      h3_max, h3_mw, h3_fin, h3_rcv, h3_op, h3_isn, h3_pu, h3_bnd, h3_rst,
      h3_kam, h3_utm, h3_lh, h3_kaf, h3_se, h3_gen, h3_tos, h3_hl, h3_rep, h3_ch,
      h3_rcold, h3_alg, h3_ots, h3_r1m, h3_r2m, h3_r2sm, h3_ps, h3_nao,
      ackedUrgent, ackedPath, ackedBytesAt, ackedBytes, ackedOffset, h3_e1, h3_e2, h3_persist, h3_ack,
      h3_tw, h3_twf, h3_wake,
      h3_win, h3_wl1, h3_wl2, h3_buf_adv, h3_buf_keep, h3_same, ackedDuplicate, h3_deadline, h3_pa, ackedRepair, ackedMss,
      h3_hold, h3_stop, h3_prune, h3_skkeep, h3_ecnAdv, h3_dupRun⟩ :=
      ack_stage_spec iR iM eR eM lwB lwE c seg ack mw' ece_on learned sk1 segments cm1 cm2 tm2 cg2 ecn2 cb2
        hir.2 hcms2 hsend_buf hsk1_inv hsk1_cap hiss_lo hiss_hi huna_ge hmax_lim hflight_usize hwf2
        hvalid hbound hdef2 he2_1 he2_2 h2_persist h2_ack h2_tw h2_wake
    have advanceStage (adv : c.send.una.val < ack.val) :=
      advancing_ack_stage_spec iR iM eR eM lwB lwE self2 acked ack seg ece_on _ hs3_ok
        hcms2 hsend_buf hsk1_inv hiss_lo hiss_hi huna_ge hir.2 hmax_lim hwf2
        hvalid hbound hflight_usize adv
    have ackedFloor : seq.CYCLE.val ≤ acked.send.una.val := by
      rw [h3_una]
      split <;> rename_i branch <;> omega
    have ackedCeiling : acked.send.max.val ≤ seq.LIMIT.val := by rw [h3_max]; exact hmax_lim
    obtain ⟨cm3, cg3, cc3, sc3, resend3, ecn3, re3, recoveryRun, h3_cms, h3_wf, recoveryDeferred,
      recoveryKept, keptEnabled, keptEceOwed, keptTimerHold,
      keptUrgent, keptActive, keptPath, keptBytesAt, keptBytes, keptOffset, sackRepair, sackMss⟩ :=
      ack_sack_stage_spec iR iM eR eM lwE acked self2.send.una ack
        ((sack_len > 0#u8) && sack_on) ece_on (decide (self2.incarnation.send.una < ack)) ackedMask h3_sk ackedFloor ackedCeiling ackedCongestion
    let self3 := { acked with
      incarnation.cold_mask := cm3, incarnation.congestion := cg3, incarnation.cc := cc3,
      incarnation.send_cold := sc3, incarnation.resend := resend3, incarnation.ecn := ecn3,
      recovery_exit := re3 }
    have h3_def := recoveryDeferred.trans ackedDeferred
    have h3_scu := keptUrgent.trans ackedUrgent
    have h3_scpm := keptPath.trans ackedPath
    have h3_sctba := keptBytesAt.trans ackedBytesAt
    have h3_sctb := keptBytes.trans ackedBytes
    have h3_scto := keptOffset.trans ackedOffset
    have h3_duplicate (notAdvancing : ¬ c.send.una.val < ack.val) :
        AckDuplicateOutcome self2 self3 seg ack ece_on :=
      ack_duplicate_after_sack self2 acked self3 seg ack ece_on rfl recoveryKept (ackedDuplicate notAdvancing).1
    have h3_rcv : self3.recv = c.recv := h3_rcv
    have h3_max : self3.send.max = c.send.max := h3_max
    have h3_win : self3.send.window = c.send.window := h3_win
    -- Step 4: take_window (the update of §3.10.7.4, else the shrink that keeps the right
    -- edge, with `zwp_acked` when the shrink leaves the window zero)
    let s3_rx : conn.Conn B E := { self3 with incarnation.has_rx_ack_window := true, incarnation.last_rx_ack_window := seg.window }
    have hs4 : ∃ (w4 wl1_4 wl2_4 : U64) (cm4 : U8) (pa4 : conn.Answered) (os4 : U64)
        (ret4 : conn.RetransLimits),
        (if (self2.send.una <= ack) && (ack <= self3.send.max) then do
          let position ← seq.lift_seq self3.recv.next seg.seq
          arrive.Conn.take_window iR iM eR eM s3_rx position self2.send.una ack offered
         else ok s3_rx) =
        ok { s3_rx with
          incarnation.send := { self3.send with window := w4, wl1 := wl1_4, wl2 := wl2_4 }
          incarnation.cold_mask := cm4, incarnation.probe_answered := pa4, incarnation.outstanding_since := os4, incarnation.retrans := ret4 } ∧
        (c.send.una.val ≤ ack.val →
          ∃ pos : U64, seq.lift_seq c.recv.next seg.seq = ok pos ∧
            ((TcpProtoSpec.lt32 (UInt32.ofNat c.send.wl1.val) (UInt32.ofNat pos.val) ||
              (decide (UInt32.ofNat c.send.wl1.val = UInt32.ofNat pos.val) &&
               TcpProtoSpec.le32 (UInt32.ofNat c.send.wl2.val) (UInt32.ofNat ack.val))) = true →
              w4.val = seg.window.val * 2 ^ c.agreed.send_shift.val ∧ wl1_4 = pos ∧ wl2_4 = ack) ∧
            ((TcpProtoSpec.lt32 (UInt32.ofNat c.send.wl1.val) (UInt32.ofNat pos.val) ||
              (decide (UInt32.ofNat c.send.wl1.val = UInt32.ofNat pos.val) &&
               TcpProtoSpec.le32 (UInt32.ofNat c.send.wl2.val) (UInt32.ofNat ack.val))) = false →
              w4.val = (if c.send.wl1 = pos ∧ c.send.wl2 = ack then c.send.window.val
                else c.send.window.val - (ack.val - c.send.una.val)) ∧
              wl1_4 = c.send.wl1 ∧ wl2_4 = c.send.wl2)) ∧
        (ack.val < c.send.una.val → w4 = c.send.window ∧ wl1_4 = c.send.wl1 ∧ wl2_4 = c.send.wl2) ∧
        ((cm4 = self3.cold_mask ∧ pa4 = self3.probe_answered ∧ os4 = self3.outstanding_since ∧
            ret4 = self3.retrans) ∨
          (w4 = 0#u64 ∧
            (cm4.val &&& conn.COLD_DEFERRED.val) = (self3.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
            ret4.r2_syn_ms = self3.retrans.r2_syn_ms ∧ ret4.probe_seen = self3.retrans.probe_seen ∧
            ret4.negative_advice_owed = self3.retrans.negative_advice_owed ∧
            (ret4.r1_advised = true → self3.retrans.r1_advised = true) ∧
            (pa4 = self3.probe_answered ∨
              (pa4 = conn.Answered.Yes ∧ self3.retrans.probe_seen = true)))) ∧
        (¬ self3.send.iss.val < self3.send.una.val →
          ret4.una_since = self3.retrans.una_since ∧
          ret4.r1_advised = self3.retrans.r1_advised ∧ os4 = self3.outstanding_since ∧
          ret4.retransmissions = self3.retrans.retransmissions) := by
      by_cases huw : (self2.send.una <= ack) && (ack <= self3.send.max)
      · obtain ⟨i2, hi2, _⟩ := ok_of_spec (lift_seq_spec self3.recv.next seg.seq (by rw [h3_rcv]; omega))
        have hle : c.send.una.val ≤ ack.val := by
          have h := huw; simp only [self2, self1, c0, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1
        have hu2 : self2.send.una = c.send.una := by simp only [self2, self1, c0]
        have hi2' : seq.lift_seq c.recv.next seg.seq = ok i2 := by rw [← h3_rcv]; exact hi2
        have hwl1 : s3_rx.send.wl1 = c.send.wl1 := h3_wl1
        have hwl2 : s3_rx.send.wl2 = c.send.wl2 := h3_wl2
        have hua : self2.send.una.val ≤ ack.val := by rw [hu2]; exact hle
        obtain ⟨c4, hup, hc4⟩ := update_window_scaled_spec iR iM eR eM s3_rx i2 ack offered
        dsimp only at hc4
        obtain ⟨hkept, hshr⟩ := take_window_spec iR iM eR eM s3_rx c4 i2 self2.send.una ack offered hua hup
        by_cases hnew : (TcpProtoSpec.lt32 (UInt32.ofNat s3_rx.send.wl1.val) (UInt32.ofNat i2.val) ||
            (decide (UInt32.ofNat s3_rx.send.wl1.val = UInt32.ofNat i2.val) &&
             TcpProtoSpec.le32 (UInt32.ofNat s3_rx.send.wl2.val) (UInt32.ofNat ack.val))) = true
        · simp only [hnew, ↓reduceIte] at hc4
          subst hc4
          have hk := hkept ⟨rfl, rfl⟩
          refine ⟨offered, i2, ack, self3.cold_mask, self3.probe_answered, self3.outstanding_since,
            self3.retrans, by simp only [huw, ↓reduceIte, hi2, bind_ok, hk]; rfl,
            fun _ => ⟨i2, hi2', fun _ => ⟨hoff_eq, rfl, rfl⟩, fun hf => ?_⟩,
            fun h => absurd hle (by omega), Or.inl ⟨rfl, rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩
          rw [hwl1, hwl2] at hnew
          rw [hnew] at hf; cases hf
        · simp only [hnew, Bool.false_eq_true, ↓reduceIte] at hc4
          subst hc4
          rw [hwl1, hwl2] at hnew
          have hnotT : ∀ (h : (TcpProtoSpec.lt32 (UInt32.ofNat c.send.wl1.val) (UInt32.ofNat i2.val) ||
              (decide (UInt32.ofNat c.send.wl1.val = UInt32.ofNat i2.val) &&
               TcpProtoSpec.le32 (UInt32.ofNat c.send.wl2.val) (UInt32.ofNat ack.val))) = true), False :=
            fun h => hnew h
          by_cases hk : s3_rx.send.wl1 = i2 ∧ s3_rx.send.wl2 = ack
          · have hkc : c.send.wl1 = i2 ∧ c.send.wl2 = ack := ⟨hwl1 ▸ hk.1, hwl2 ▸ hk.2⟩
            refine ⟨self3.send.window, self3.send.wl1, self3.send.wl2, self3.cold_mask,
              self3.probe_answered, self3.outstanding_since, self3.retrans,
              by simp only [huw, ↓reduceIte, hi2, bind_ok, hkept hk]; rfl,
              fun _ => ⟨i2, hi2', fun ht => (hnotT ht).elim,
                fun _ => ⟨by simp only [hkc.1, hkc.2, and_self, ↓reduceIte]; rw [h3_win], h3_wl1, h3_wl2⟩⟩,
              fun h => absurd hle (by omega), Or.inl ⟨rfl, rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩
          · have hkc : ¬ (c.send.wl1 = i2 ∧ c.send.wl2 = ack) := fun h => hk ⟨hwl1 ▸ h.1, hwl2 ▸ h.2⟩
            obtain ⟨w, hwv, hnz, hz⟩ := hshr hk
            have hwv' : w.val = c.send.window.val - (ack.val - c.send.una.val) := by
              rw [hwv, hu2]; rw [show s3_rx.send.window = c.send.window from h3_win]
            by_cases hw0 : w.val = 0
            · by_cases acked : self3.send.iss.val < self3.send.una.val
              · obtain ⟨cm, hzwp, hdef, -⟩ :=
                  zwp_acked_spec iR iM eR eM { s3_rx with incarnation.send := { s3_rx.send with window := w } } acked
                refine ⟨w, self3.send.wl1, self3.send.wl2, cm,
                  (if self3.retrans.probe_seen then conn.Answered.Yes else self3.probe_answered),
                  self3.now,
                  { self3.retrans with
                    una_since := self3.now,
                    probe_since := seq.FAR,
                    retransmissions := 0#u8,
                    r1_advised := false },
                  by simp only [huw, ↓reduceIte, hi2, bind_ok, hz hw0, hzwp]; rfl,
                  fun _ => ⟨i2, hi2', fun ht => (hnotT ht).elim,
                    fun _ => ⟨by simp only [hkc, ↓reduceIte]; exact hwv', h3_wl1, h3_wl2⟩⟩,
                  fun h => absurd hle (by omega),
                  Or.inr ⟨UScalar.eq_of_val_eq (by rw [hw0]; rfl), hdef, rfl, rfl, rfl,
                    (fun h => by cases h), ?_⟩, fun h => (h acked).elim⟩
                cases hs : self3.retrans.probe_seen
                · exact Or.inl (by simp [hs])
                · exact Or.inr ⟨by simp [hs], rfl⟩
              · obtain ⟨cm, hzwp, hdef, -⟩ :=
                  zwp_acked_before_syn_ack iR iM eR eM
                    { s3_rx with incarnation.send := { s3_rx.send with window := w } }
                    (Nat.le_of_not_gt acked)
                refine ⟨w, self3.send.wl1, self3.send.wl2, cm, self3.probe_answered,
                  self3.outstanding_since, { self3.retrans with probe_since := seq.FAR },
                  by simp only [huw, ↓reduceIte, hi2, bind_ok, hz hw0, hzwp]; rfl,
                  fun _ => ⟨i2, hi2', fun ht => (hnotT ht).elim,
                    fun _ => ⟨by simp only [hkc, ↓reduceIte]; exact hwv', h3_wl1, h3_wl2⟩⟩,
                  fun h => absurd hle (by omega),
                  Or.inr ⟨UScalar.eq_of_val_eq (by rw [hw0]; rfl), hdef, rfl, rfl, rfl, id, Or.inl rfl⟩, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩
            · refine ⟨w, self3.send.wl1, self3.send.wl2, self3.cold_mask,
                self3.probe_answered, self3.outstanding_since, self3.retrans,
                by simp only [huw, ↓reduceIte, hi2, bind_ok, hnz hw0]; rfl,
                fun _ => ⟨i2, hi2', fun ht => (hnotT ht).elim,
                  fun _ => ⟨by simp only [hkc, ↓reduceIte]; exact hwv', h3_wl1, h3_wl2⟩⟩,
                fun h => absurd hle (by omega), Or.inl ⟨rfl, rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩
      · have hnot : ¬ c.send.una.val ≤ ack.val := by
          intro hle
          apply huw
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          have hm : ack.val ≤ self3.send.max.val := by rw [h3_max]; exact hir.2
          simp only [self2, self1, c0]
          exact ⟨hle, hm⟩
        exact ⟨self3.send.window, self3.send.wl1, self3.send.wl2, self3.cold_mask,
          self3.probe_answered, self3.outstanding_since, self3.retrans,
          by simp only [huw, Bool.false_eq_true, ↓reduceIte]; rfl,
          fun h => absurd h hnot, fun _ => ⟨h3_win, h3_wl1, h3_wl2⟩, Or.inl ⟨rfl, rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩
    obtain ⟨w4, wl1_4, wl2_4, cm4, pa4, os4, ret4, hs4_ok, h4_upd, h4_low, h4_zwp, ret4_before_syn⟩ := hs4
    let self4 : conn.Conn B E := { s3_rx with
      incarnation.send := { self3.send with window := w4, wl1 := wl1_4, wl2 := wl2_4 },
      incarnation.cold_mask := cm4, incarnation.probe_answered := pa4, incarnation.outstanding_since := os4, incarnation.retrans := ret4 }
    -- Step 5: zwp_acked (refreshes cold_mask whenever self3.window = 0 || w4 = 0!)
    have hs5 : ∃ (cm5 : U8) (pa5 : conn.Answered) (os5 : U64) (ret5 : conn.RetransLimits),
        (if (self3.send.window = 0#u64) || (self4.send.window = 0#u64) then
          alive.Conn.zwp_acked iR iM eR eM self4
         else ok self4) =
        ok { self4 with incarnation.cold_mask := cm5, incarnation.probe_answered := pa5, incarnation.outstanding_since := os5, incarnation.retrans := ret5 } ∧
        (cm5.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
        ColdMaskSound { self4 with incarnation.cold_mask := cm5, incarnation.probe_answered := pa5, incarnation.outstanding_since := os5, incarnation.retrans := ret5 } ∧
        ret5.r2_syn_ms = c.retrans.r2_syn_ms ∧ ret5.probe_seen = c.retrans.probe_seen ∧
        ret5.negative_advice_owed = c.retrans.negative_advice_owed ∧
        (ret5.una_since = self3.retrans.una_since ∨ ret5.una_since = c.now) ∧
        (ret5.probe_since = self3.retrans.probe_since ∨ ret5.probe_since = seq.FAR) ∧
        (os5 = self3.outstanding_since ∨ os5 = c.now) ∧
        (ret5.r1_advised = true → self3.retrans.r1_advised = true) ∧
        ((self3.send.window = 0#u64 ∨ w4 = 0#u64) → ret5.probe_since = seq.FAR) ∧
        (pa5 = self3.probe_answered ∨ (pa5 = conn.Answered.Yes ∧ c.retrans.probe_seen = true)) ∧
        (self4.send.iss.val < self4.send.una.val →
          w4 = 0#u64 → c.retrans.probe_seen = true → pa5 = conn.Answered.Yes) ∧
        (let probe := self4.send.iss.val < self4.send.una.val ∧
            (self3.send.window = 0#u64 ∨ w4 = 0#u64)
         (probe → ret5.una_since = c.now ∧ ret5.retransmissions = 0#u8) ∧
         (¬ probe → ret5.una_since = self3.retrans.una_since ∧
           ret5.retransmissions = self3.retrans.retransmissions)) := by
      have hpa4 : pa4 = self3.probe_answered ∨
          (pa4 = conn.Answered.Yes ∧ c.retrans.probe_seen = true) := by
        rcases h4_zwp with ⟨-, h, -⟩ | ⟨-, -, -, -, -, -, h⟩
        · exact Or.inl h
        · exact h.imp id (fun ⟨yes, seen⟩ => ⟨yes, h3_ps.symm.trans seen⟩)
      have hdef4 : (cm4.val &&& conn.COLD_DEFERRED.val) =
          (self3.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
        rcases h4_zwp with ⟨h, -⟩ | ⟨-, h, -⟩
        · rw [h]
        · exact h
      have hret4 : ret4.r2_syn_ms = c.retrans.r2_syn_ms ∧ ret4.probe_seen = c.retrans.probe_seen ∧
          ret4.negative_advice_owed = c.retrans.negative_advice_owed := by
        rcases h4_zwp with ⟨-, -, -, h⟩ | ⟨-, -, syn, seen, advice, -⟩
        · rw [h]; exact ⟨h3_r2sm, h3_ps, h3_nao⟩
        · exact ⟨syn.trans h3_r2sm, seen.trans h3_ps, advice.trans h3_nao⟩
      by_cases hz : (self3.send.window = 0#u64) || (self4.send.window = 0#u64)
      · by_cases acked : self4.send.iss.val < self4.send.una.val
        · obtain ⟨cm5, hzwp, hdef5, hcms5⟩ := zwp_acked_spec iR iM eR eM self4 acked
          refine ⟨cm5,
            (if self4.retrans.probe_seen then conn.Answered.Yes else self4.probe_answered),
            self4.now,
            { self4.retrans with
              una_since := self4.now,
              probe_since := seq.FAR,
              retransmissions := 0#u8,
              r1_advised := false },
            by simp only [hz, ↓reduceIte, hzwp], hdef5.trans (hdef4.trans h3_def), hcms5,
            hret4.1, hret4.2.1, hret4.2.2, Or.inr h3_now, Or.inr rfl, Or.inr h3_now,
            (fun h => by cases h), fun _ => rfl, ?_, ?_, ?_⟩
          · have hseen4 : self4.retrans.probe_seen = c.retrans.probe_seen := hret4.2.1
            cases hc : c.retrans.probe_seen
            · rw [hseen4, hc]
              rcases hpa4 with h | ⟨-, h⟩
              · simp only [Bool.false_eq_true, ↓reduceIte]
                exact Or.inl h
              · rw [hc] at h; cases h
            · rw [hseen4, hc]
              exact Or.inr ⟨by simp, rfl⟩
          · intro _ _ hs
            have hseen4 : self4.retrans.probe_seen = c.retrans.probe_seen := hret4.2.1
            rw [hseen4, hs]
            simp
          · have zero : self3.send.window = 0#u64 ∨ w4 = 0#u64 := by
              simpa only [Bool.or_eq_true, decide_eq_true_eq] using hz
            exact ⟨fun _ => ⟨h3_now, rfl⟩, fun noProbe => (noProbe ⟨acked, zero⟩).elim⟩
        · obtain ⟨cm5, hzwp, hdef5, hcms5⟩ :=
            zwp_acked_before_syn_ack iR iM eR eM self4 (Nat.le_of_not_gt acked)
          obtain ⟨unaKept, r1Kept, osKept, countKept⟩ := ret4_before_syn acked
          exact ⟨cm5, pa4, os4, { ret4 with probe_since := seq.FAR },
            by simp only [hz, ↓reduceIte, hzwp]; rfl,
            hdef5.trans (hdef4.trans h3_def), hcms5, hret4.1, hret4.2.1, hret4.2.2,
            Or.inl unaKept, Or.inr rfl, Or.inl osKept,
            by change ret4.r1_advised = true → _; rw [r1Kept]; exact id,
            fun _ => rfl, hpa4, fun h => (acked h).elim,
            ⟨fun probe => (acked probe.1).elim, fun _ => ⟨unaKept, countKept⟩⟩⟩
      · have hw4_nz : self4.send.window ≠ 0#u64 := by
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hz; exact hz.2
        rcases h4_zwp with ⟨e1, e2, e3, e4⟩ | ⟨hw0, -⟩
        · subst e1 e2 e3 e4
          have hcms4 : ColdMaskSound self4 :=
            coldMaskSound_of_window_nz h3_cms rfl rfl rfl rfl rfl rfl rfl rfl
              (fun h => absurd h hw4_nz) rfl rfl rfl rfl rfl rfl rfl
          exact ⟨self3.cold_mask, self3.probe_answered, self4.outstanding_since, self3.retrans,
            by simp only [hz, Bool.false_eq_true, ↓reduceIte]; rfl,
            h3_def, hcms4, h3_r2sm, h3_ps, h3_nao, Or.inl rfl, Or.inl rfl, Or.inl rfl,
            id, fun h => (hz (by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact h)).elim,
            Or.inl rfl, fun _ h => absurd h hw4_nz,
            ⟨fun probe => (hz (by simpa only [Bool.or_eq_true, decide_eq_true_eq] using probe.2)).elim,
              fun _ => ⟨rfl, rfl⟩⟩⟩
        · exact absurd hw0 hw4_nz
    obtain ⟨cm5, pa5, os5, ret5, hs5_ok, h5_def, h5_cms, h5_r2sm, h5_ps, h5_nao,
      h5_us, h5_prs, h5_os, h5_r1, h5_probe, h5_pa, h5_zero, windowStall⟩ := hs5
    let self5 : conn.Conn B E := { self4 with incarnation.cold_mask := cm5, incarnation.probe_answered := pa5, incarnation.outstanding_since := os5, incarnation.retrans := ret5 }
    -- Step 6: arm_idle if idle_on
    have hs6 : ∃ (b5 : Bool) (tm6 : conn.Timers) (ka6 ut6 : U64),
        alive.Conn.idle_on iR iM eR eM self5 = ok b5 ∧
        (if b5 then alive.Conn.arm_idle iR iM eR eM self5 else ok self5) =
        ok { self5 with incarnation.timers := tm6, incarnation.keep_alive_at := ka6, incarnation.user_timeout_at := ut6 } ∧
        tm6.persist = self5.timers.persist ∧ tm6.ack = self5.timers.ack ∧
        tm6.time_wait = self5.timers.time_wait ∧
        (tm6.wake.val = min tm6.retransmit.val
          (min tm6.ack.val (min tm6.time_wait.val (min tm6.persist.val tm6.idle.val))) ∨
         tm6 = self5.timers) ∧
        tm6.retransmit = self5.timers.retransmit ∧
        (self5.idle = .Off →
          tm6 = self5.timers ∧ ka6 = self5.keep_alive_at ∧ ut6 = self5.user_timeout_at) ∧
        (self5.idle = .On →
          ka6 = keepAliveVal self5 ∧ ut6 = userTimeoutVal self5 ∧
          tm6.idle.val = min (keepAliveVal self5).val (userTimeoutVal self5).val) := by
      have hion : alive.Conn.idle_on iR iM eR eM self5 =
          ok (match self5.idle with | .Off => false | .On => true) := by
        unfold alive.Conn.idle_on
        simp only [conn.Conn.idle]
        cases self5.incarnation.idle <;> rfl
      cases hb : (match self5.idle with | .Off => false | .On => true) with
      | false =>
        rw [hb] at hion
        exact ⟨false, self5.timers, self5.keep_alive_at, self5.user_timeout_at,
          hion, (by simp only [Bool.false_eq_true, ↓reduceIte]), rfl, rfl, rfl, Or.inr rfl,
          rfl, (fun _ => ⟨rfl, rfl, rfl⟩), (fun hon => by rw [hon] at hb; cases hb)⟩
      | true =>
        rw [hb] at hion
        obtain ⟨idl, w, harm, hidl, hw⟩ := arm_idle_general_spec iR iM eR eM self5
        exact ⟨true, { self5.timers with idle := idl, wake := w }, keepAliveVal self5, userTimeoutVal self5,
          hion, (by simp only [↓reduceIte, harm]), rfl, rfl, rfl, Or.inl hw,
          rfl, (fun hoff => by rw [hoff] at hb; cases hb), fun _ => ⟨rfl, rfl, hidl⟩⟩
    obtain ⟨b5, tm6, ka6, ut6, hb5_ok, hs6_ok, h6_persist, h6_ack, h6_tw, h6_wake,
      h6_rt, h6_off, h6_on⟩ := hs6
    let self6 : conn.Conn B E := { self5 with incarnation.timers := tm6, incarnation.keep_alive_at := ka6, incarnation.user_timeout_at := ut6 }
    have recvStorage : self6.recv_buffer = c.recv_buffer ∧ self6.early = c.early := by
      exact TcpLayerArrive.una_step_receive_storage iR iM eR eM self2 seg ack _
        (fun fin => ((((ack = self2.send.una) && (seg.text = 0#usize)) && !fin) &&
          (self2.send.max > self2.send.una)) && (self2.send.una > self2.send.iss))
        ece_on learned acked hs3_ok
    -- Step 7: after_ack
    obtain ⟨step, c', haa, hna, hfa⟩ := after_ack_spec iR iM eR eM self6
    have hrun_all : arrive.Conn.accept_ack iR iM eR eM c seg sack sack_len ack = ok (step, c') := by
      unfold arrive.Conn.accept_ack
      simp only [lift, bind_ok, hoff, hmw_ok]
      refine (congrArg (fun x => Std.bind x _) (?_ : _ = ok (c.incarnation.state, false))).trans ?_
      · rcases hstate with h | h | h | h | h | h <;> change c.incarnation.state = _ at h <;> rw [h]
      simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
      refine (congrArg (fun x => Std.bind x _) (?_ : _ = ok (c.agreed.sack, sack_on))).trans ?_
      · dsimp only [sack_on]; cases c.agreed.sack <;> rfl
      simp only [bind_ok, uncurry_apply_pair]
      refine (congrArg (fun x => Std.bind x _) (?_ : _ = ok (self1, learned))).trans ?_
      · exact hs1_ok
      simp only [bind_ok, uncurry_apply_pair]
      refine (congrArg (fun x => Std.bind x _) (?_ : _ = ok (c.agreed.ecn, ecn_on))).trans ?_
      · dsimp only [self1, c0, ecn_on]; cases c.agreed.ecn <;> rfl
      simp only [bind_ok, uncurry_apply_pair, arrive_has_spec]
      refine (congrArg (fun x => Std.bind x _) (?_ : _ = ok self2)).trans ?_
      · exact hs2_ok
      rw [bind_ok]
      refine (congrArg (fun x => Std.bind x _) (?_ : _ = ok acked)).trans ?_
      · dsimp only [ece_on] at hs3_ok
        simpa only [arrive_has_spec, bind_ok] using hs3_ok
      rw [bind_ok]
      refine (congrArg (fun x => Std.bind x _) (?_ : _ = ok self3)).trans ?_
      · exact recoveryRun
      rw [bind_ok]
      refine (congrArg (fun x => Std.bind x _) (?_ : _ = ok self4)).trans ?_
      · exact hs4_ok
      rw [bind_ok]
      refine (congrArg (fun x => Std.bind x _) (?_ : _ = ok self5)).trans ?_
      · exact hs5_ok
      rw [bind_ok, hb5_ok, bind_ok]
      refine (congrArg (fun x => Std.bind x _) (?_ : _ = ok self6)).trans ?_
      · exact hs6_ok
      rw [bind_ok]
      exact haa
    have postEceRun : (do
        let (prepared, _) ← if (sack_len > 0#u8) && sack_on then
          do
            let (found, next) ← arrive.Conn.ingest_sack_blocks iR iM eR eM c0 sack sack_len inspectNew
            ok (next, found)
          else ok (c0, false)
        if ece_on then arrive.Conn.handle_ece iR iM eR eM prepared else ok prepared) = ok self2 := by
      simp only [hs1_ok, bind_ok, uncurry_apply_pair]
      exact hs2_ok
    have h6_cms : ColdMaskSound self6 :=
      coldMaskSound_of_window_nz h5_cms rfl rfl rfl rfl rfl rfl rfl rfl id rfl rfl rfl rfl rfl rfl rfl
    have h6_fin : self6.send.fin = c.send.fin := h3_fin
    have h6_una : self6.send.una = (if c.send.una.val < ack.val then ack else c.send.una) := h3_una
    have h6_una_val : self6.send.una.val = (if c.send.una.val < ack.val then ack.val else c.send.una.val) := by
      rw [h6_una]; split <;> rfl
    have hfa_iff : (match self6.send.fin with | .Sent at' => decide (self6.send.una.val > at'.val) | _ => false) =
        (match c.send.fin with | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val) | _ => false) := by
      rw [h6_fin, h6_una_val]
    have hna' (unacked : (match c.send.fin with
        | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
        | _ => false) = false) :
        ¬ (match self6.send.fin with | .Sent at' => self6.send.una.val > at'.val | _ => false) := by
      have h1 : (match self6.send.fin with | .Sent at' => decide (self6.send.una.val > at'.val) | _ => false) = false :=
        hfa_iff.trans unacked
      cases hf : self6.send.fin with
      | None => simp
      | Queued => simp
      | Sent at' => simpa [hf] using h1
    have basePersist : self6.timers.persist = c.timers.persist :=
      h6_persist.trans h3_persist
    have baseAck : self6.timers.ack = c.timers.ack := h6_ack.trans h3_ack
    have baseTw : self6.timers.time_wait = c.timers.time_wait := h6_tw.trans h3_tw
    have baseWake : (tm6.wake.val = min tm6.retransmit.val
          (min tm6.ack.val (min tm6.time_wait.val (min tm6.persist.val tm6.idle.val))) ∨
        tm6 = c.timers) := by
      rcases h6_wake with h | h
      · exact Or.inl h
      · rw [h]; exact h3_wake
    have sameAck : ¬ c.send.una.val < ack.val →
        self6.rtt = c.rtt ∧ self6.reopen = c.reopen ∧
        (self6.send_cold.urgent = c.send_cold.urgent ∧
          self6.send_cold.urgent_active = c.send_cold.urgent_active) ∧
        ((self6.timers.retransmit = c.timers.retransmit ∨
           self6.timers.retransmit = core.num.U64.saturating_add c.now (connRtoU64 c)) ∧
          (c.timers.retransmit ≠ seq.FAR →
            c.timers.retransmit.val ≤ self6.timers.retransmit.val)) ∧
        (self6.retrans.una_since = c.retrans.una_since ∨ self6.retrans.una_since = c.now) ∧
        (self6.retrans.probe_since = c.retrans.probe_since ∨ self6.retrans.probe_since = seq.FAR) ∧
        (self6.outstanding_since = c.outstanding_since ∨ self6.outstanding_since = c.now) ∧
        (c.idle = .Off → self6.timers.idle = c.timers.idle ∧ self6.keep_alive_at = c.keep_alive_at ∧
          self6.user_timeout_at = c.user_timeout_at) ∧
        (c.idle = .On → self6.keep_alive_at = keepAliveVal self6 ∧
          self6.user_timeout_at = userTimeoutVal self6 ∧
          self6.timers.idle.val = min (keepAliveVal self6).val (userTimeoutVal self6).val) := by
      intro hnadv
      obtain ⟨s_tm, s_rtt, s_ro, s_ret, s_os, s_ka, s_ut, s_urg, _⟩ := h3_same hnadv
      have hid5 : self5.idle = c.idle := h3_id
      refine ⟨s_rtt, s_ro, ⟨h3_scu, keptActive.trans s_urg⟩, ?_, ?_, ?_, ?_, fun hoff => ?_, fun hon => ?_⟩
      · change (tm6.retransmit = _ ∨ tm6.retransmit = _) ∧
          (_ → c.timers.retransmit.val ≤ tm6.retransmit.val)
        rw [h6_rt, s_tm]
        exact ⟨h2_rt, h2_deadline⟩
      · show ret5.una_since = _ ∨ ret5.una_since = _
        rw [← s_ret]; exact h5_us
      · show ret5.probe_since = _ ∨ ret5.probe_since = _
        rw [← s_ret]; exact h5_prs
      · show os5 = _ ∨ os5 = _
        rw [← s_os]; exact h5_os
      · obtain ⟨t, k, u⟩ := h6_off (hid5.trans hoff)
        refine ⟨?_, ?_, ?_⟩
        · show tm6.idle = _
          rw [t]
          show self3.timers.idle = _
          rw [s_tm]; exact h2_idle
        · show ka6 = _
          rw [k]; exact s_ka
        · show ut6 = _
          rw [u]; exact s_ut
      · exact h6_on (hid5.trans hon)
    have timerHoldKept : self6.ecn.timer_hold = acked.ecn.timer_hold := keptTimerHold
    have duplicateAfter (hnadv : ¬ c.send.una.val < ack.val) :
        AckDuplicateOutcome self2 self6 seg ack ece_on := by
      change AckDuplicateOutcome self2 self3 seg ack ece_on
      exact h3_duplicate hnadv
    have advancingObservation (data : c.send.iss.val < c.send.una.val) (adv : c.send.una.val < ack.val) :
        AckAdvancingKarn c self6 ack ∧ AckRttObservation iR iM eR eM c seg.stamps ack self6.rtt hvalid :=
      ⟨(advanceStage adv).2.1, (advanceStage adv).2.2.1 data⟩
    have fullHeldDeadline (adv : c.send.una.val < ack.val) (full : ack = c.send.max)
        (hold : (ece_on = false ∧ c.ecn.timer_hold = true) ∨ self6.ecn.timer_hold = true) :
        (core.num.U64.saturating_add self6.now (connRtoU64 self6)).val ≤ self6.timers.retransmit.val := by
      change (core.num.U64.saturating_add self3.now (connRtoU64 self3)).val ≤ tm6.retransmit.val
      rw [h6_rt]
      apply h3_deadline adv full
      rcases hold with ⟨noEcho, before⟩ | after
      · obtain ⟨_, sameEcn⟩ := h2_off noEcho
        exact Or.inl ((congrArg conn.EcnState.timer_hold sameEcn).trans before)
      · exact Or.inr (timerHoldKept.symm.trans after)
    have advancingTimers (adv : c.send.una.val < ack.val) : AckAdvancingTimers c self6 ack ece_on := by
      obtain ⟨⟨t_us, t_ps, t_os, t_rt, t_part, t_urg⟩, t_idle, t_ka, t_ut, t_tw⟩ :=
        advancing_ack_stage_timers iR iM eR eM lwB lwE self2 acked ack seg ece_on _ hs3_ok
          hcms2 hsend_buf hsk1_inv hiss_lo hiss_hi huna_ge hir.2 hmax_lim hwf2
          hvalid hbound hflight_usize adv
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, keptActive.trans t_urg⟩, fun hoff => ?_, t_tw, ?_⟩
      · show ret5.una_since = _ ∨ ret5.una_since = _
        rcases h5_us with h | h
        · rw [h]; exact t_us
        · exact Or.inr h
      · show ret5.probe_since = _ ∨ ret5.probe_since = _
        rcases h5_prs with h | h
        · rw [h]; exact t_ps
        · exact Or.inr h
      · show os5 = _ ∨ os5 = _
        rcases h5_os with h | h
        · rw [h]; exact t_os
        · exact Or.inr h
      · show tm6.retransmit = _ ∨ _ ≤ tm6.retransmit.val ∨ _
        rw [h6_rt]
        rcases t_rt with h | h | ⟨full, off, hold, kept⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · obtain ⟨tmEq, ecnEq⟩ := h2_off off
          refine Or.inr (Or.inr ⟨full, off, ?_, ?_⟩)
          · exact (congrArg conn.EcnState.timer_hold ecnEq).symm.trans hold
          · exact kept.trans (congrArg conn.Timers.retransmit tmEq)
      · intro partialAck
        obtain ⟨u3, r3, o3⟩ := t_part partialAck
        refine ⟨?_, ?_, fun hon => ?_⟩
        · show ret5.una_since = _
          rcases h5_us with h | h
          · rw [h]; exact u3
          · exact h
        · show ret5.r1_advised = false
          cases h : ret5.r1_advised
          · rfl
          · have h' := h5_r1 h
            rw [r3] at h'
            cases h'
        · show os5 = _
          rcases h5_os with h | h
          · rw [h]; exact o3 hon
          · exact h
      · obtain ⟨t, k, u⟩ := h6_off (h3_id.trans hoff)
        refine ⟨?_, ?_, ?_⟩
        · show tm6.idle = _
          rw [t]
          show self3.timers.idle = _
          rw [t_idle]; exact h2_idle
        · show ka6 = _
          rw [k]; exact t_ka
        · show ut6 = _
          rw [u]; exact t_ut
      · intro hw
        show ret5.probe_since = seq.FAR
        exact h5_probe (Or.inr hw)
    have hfa' (acked : (match c.send.fin with
        | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
        | _ => false) = true) :
        match self6.send.fin with | .Sent at' => self6.send.una.val > at'.val | _ => false := by
      have h1 : (match self6.send.fin with | .Sent at' => decide (self6.send.una.val > at'.val) | _ => false) = true :=
        hfa_iff.trans acked
      cases hf : self6.send.fin with
      | None => simp [hf] at h1
      | Queued => simp [hf] at h1
      | Sent at' => simpa [hf] using h1
    have eceHoldSource (held : self2.ecn.timer_hold = true) (far : self2.timers.retransmit = seq.FAR) :
        EcnHoldSource c := by
      by_cases seen : ece_on
      · have ece : arrive.Conn.handle_ece iR iM eR eM self1 = ok self2 := by
          simpa only [seen, ↓reduceIte] using hs2_ok
        have hwf1 : CongestionWf self1.congestion self1.cc.cubic := hwf
        rcases handle_ece_hold_source ece hwf1 held far with ⟨h1, h2⟩ | h3
        · exact Or.inl ⟨h1, h2⟩
        · right
          have hnow : self1.now = c.now := rfl
          have hrto : self1.rtt.rto = c.rtt.rto := rfl
          change core.num.U64.saturating_add self1.now
            (if self1.rtt.rto > UScalar.cast .U128 seq.FAR then seq.FAR else UScalar.cast .U64 self1.rtt.rto) = seq.FAR at h3
          rw [hnow, hrto] at h3
          exact h3
      · obtain ⟨timer, state⟩ := h2_off (Bool.eq_false_iff.mpr seen)
        change ecn2.timer_hold = true at held
        change tm2.retransmit = seq.FAR at far
        have sameDeadline := congrArg conn.Timers.retransmit timer
        exact Or.inl ⟨by rw [← state]; exact held, sameDeadline.symm.trans far⟩
    have stageArmed (adv : c.send.una.val < ack.val) (notFull : ack.val < c.send.max.val) :
        AckRtoArmed c self6 := by
      unfold AckRtoArmed
      change tm6.retransmit ≠ seq.FAR ∨
        seq.FAR.val ≤ acked.now.val + max 1000 acked.rtt.rto.val ∨
        (self6.ecn.timer_hold = true ∧ EcnHoldSource c)
      rw [h6_rt, timerHoldKept]
      change acked.timers.retransmit ≠ seq.FAR ∨
        seq.FAR.val ≤ acked.now.val + max 1000 acked.rtt.rto.val ∨
        (acked.ecn.timer_hold = true ∧ EcnHoldSource c)
      by_cases far : acked.timers.retransmit = seq.FAR
      · rcases ((advanceStage adv).1 notFull).resolve_left (fun finite => finite far)
          with allocated | ⟨held, oldHeld, kept⟩
        · exact Or.inr (Or.inl allocated)
        · exact Or.inr (Or.inr ⟨held, eceHoldSource oldHeld (kept.symm.trans far)⟩)
      · exact Or.inl far
    have stageHold : AckHoldSource c self6 := by
      unfold AckHoldSource
      change self6.ecn.timer_hold = true → tm6.retransmit = seq.FAR →
        EcnHoldSource c ∨ seq.FAR.val ≤ acked.now.val + max 1000 acked.rtt.rto.val
      rw [h6_rt, timerHoldKept]
      intro held far
      by_cases adv : c.send.una.val < ack.val
      · have source := (advanceStage adv).2.2.2 held far
        exact source.imp (fun ⟨oldHeld, oldFar⟩ => eceHoldSource oldHeld oldFar) id
      · obtain ⟨s_tm, _, _, _, _, _, _, _, s_hold⟩ := h3_same adv
        exact Or.inl (eceHoldSource (s_hold.symm.trans held)
          ((congrArg conn.Timers.retransmit s_tm).symm.trans far))
    have stageProbe : AckProbeAnswer c self6 := by
      refine ⟨?_, fun acked hw hs => h5_zero acked hw hs⟩
      rcases h5_pa with h | h
      · exact Or.inl (h.trans h3_pa)
      · exact Or.inr h
    have stageSyn (synEdge : c.incarnation.send.una = c.incarnation.send.iss)
        (adv : c.send.una.val < ack.val) :
        ∃ (x : conn.Conn B E) (valid : (RttProofs.config x.incarnation.rtt_config).Valid),
          x.incarnation.rtt_config = c.incarnation.rtt_config ∧
          fictionet_core.rtt.Tcp.begin_data c.incarnation.rtt = ok x.incarnation.rtt ∧
          AckRttObservation iR iM eR eM x seg.stamps ack self6.incarnation.rtt valid ∧
          x.now = c.now ∧ x.incarnation.karn = c.incarnation.karn ∧
          x.incarnation.agreed = c.incarnation.agreed ∧
          x.incarnation.send_cold.ts_offset = c.incarnation.send_cold.ts_offset :=
      advancing_ack_stage_syn iR iM eR eM lwB lwE self2 acked ack seg ece_on _ hs3_ok
        hcms2 hsend_buf hsk1_inv hiss_lo hiss_hi huna_ge hir.2 hmax_lim hwf2
        hvalid hbound hflight_usize adv synEdge
    have stageKept (adv : c.send.una.val < ack.val) : AckKarnKept c self6 ack :=
      advancing_ack_stage_kept iR iM eR eM lwB lwE self2 acked ack seg ece_on _ hs3_ok
        hcms2 hsend_buf hsk1_inv hiss_lo hiss_hi huna_ge hir.2 hmax_lim hwf2
        hvalid hbound hflight_usize adv
    have eceFrame := h2_frame
    obtain ⟨eceMss, _, _, _, _, _, eceRepair⟩ := eceFrame
    have repair : self6.congestion.repair = c.congestion.repair :=
      sackRepair.trans (ackedRepair.trans eceRepair)
    have mss : self6.congestion.mss = c.congestion.mss :=
      sackMss.trans (ackedMss.trans eceMss)
    have nativeAdvance (strict : c.send.una.val < ack.val) :
        arrive.Conn.advance_una_inner iR iM eR eM self2 ack seg.stamps ece_on = ok acked ∧
        acked.congestion.recover = c.congestion.recover ∧
        (ack.val < c.send.max.val →
          acked.retrans.una_since = c.now ∧ acked.retrans.retransmissions = 0#u8) := by
      have low : c.send.una < ack := strict
      have high : ack ≤ c.send.max := hir.2
      have run : arrive.Conn.advance_una_inner iR iM eR eM self2 ack seg.stamps ece_on = ok acked := by
        simpa only [low, high, decide_true, Bool.and_self, ↓reduceIte] using hs3_ok
      have copied : min ack.val (match c.send.fin with
          | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
          max c.send.una.val (c.send.iss.val + 1) < 2 ^ UScalarTy.Usize.numBits := by
        have upper := Nat.min_le_left ack.val (match c.send.fin with
          | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val)
        have lower := Nat.le_max_left c.send.una.val (c.send.iss.val + 1)
        exact (Nat.sub_le_sub_right upper _).trans_lt
          ((Nat.sub_le_sub_left lower _).trans_lt
            ((Nat.sub_le_sub_right hir.2 _).trans_lt hflight_usize))
      obtain ⟨seen, seenRun, recover, stall, -⟩ :=
        advance_una_inner_keeps_recovery_point iR iM eR eM lwB lwE self2 ack seg.stamps ece_on
          hcms2 hsend_buf hsk1_inv hiss_lo hiss_hi huna_ge strict hir.2 hmax_lim hwf2
          hvalid hbound copied
      obtain rfl := TcpLayerArrive.ok_inj (seenRun.symm.trans run)
      exact ⟨run, recover.trans h2_frame.2.1, stall⟩
    have stageSack : AckSackStage iR iM eR eM lwE c self6 seg ack sack_len := by
      refine ⟨self2, acked, self3, h2_frame, rfl, rfl, nativeAdvance, ackedDuplicate, recoveryRun,
        ack_sack_stage_outcome iR iM eR eM lwE _ _ _ _ _ ackedMask h3_sk
          ackedFloor ackedCeiling ackedCongestion recoveryRun,
        h3_una, h3_max, rfl, ?_, ⟨self1, rfl, rfl, rfl, rfl, hs2_ok⟩, h3_ecnAdv,
        fun hn => ⟨fun hd => ⟨_, (h3_dupRun hn).1 hd⟩, (h3_dupRun hn).2⟩, h3_ag, rfl, rfl⟩
      have source : duplicateAckTest self2 seg ack = duplicateAckTest c seg ack := rfl
      have windowSeen : self2.incarnation.has_rx_ack_window = c.incarnation.has_rx_ack_window := rfl
      have window : self2.incarnation.last_rx_ack_window = c.incarnation.last_rx_ack_window := rfl
      have una : self2.send.una = c.send.una := rfl
      have recover : self2.incarnation.congestion.recover = c.incarnation.congestion.recover :=
        h2_frame.2.1
      have recovery : self2.incarnation.congestion.recovery = c.incarnation.congestion.recovery :=
        h2_frame.2.2.1
      have count : self2.incarnation.congestion.duplicate_acks =
          c.incarnation.congestion.duplicate_acks := h2_frame.2.2.2.1
      simp only [DuplicateAckEntry, DuplicateFirstGuard, DupFirstGuard, source, windowSeen, window,
        recover, recovery, count, una]
    have stageRearm (hnadv : ¬ c.send.una.val < ack.val) :
        self6.timers.retransmit = c.timers.retransmit ∨ self6.ecn.timer_hold = true := by
      obtain ⟨s_tm, -⟩ := h3_same hnadv
      exact h2_rearm.imp (fun same => by change tm6.retransmit = _; rw [h6_rt, s_tm]; exact same)
        (fun held => timerHoldKept.trans (h3_hold.trans held))
    have stageStop (adv : c.send.una.val < ack.val) (full : ack = c.send.max)
        (free : self6.ecn.timer_hold = false) : self6.timers.retransmit = seq.FAR := by
      change tm6.retransmit = seq.FAR
      rw [h6_rt]
      exact h3_stop adv full (h3_hold.symm.trans (timerHoldKept.symm.trans free))
    have ackStall : AckStall c self6 ack := by
      constructor
      · intro advancing partialAck
        have reset := (nativeAdvance advancing).2.2 partialAck
        -- The selected row has the ACK-stage retransmission state.
        change ret5.una_since = c.now ∧ ret5.retransmissions = 0#u8
        by_cases probe : self4.send.iss.val < self4.send.una.val ∧
            (self3.send.window = 0#u64 ∨ w4 = 0#u64)
        · exact windowStall.1 probe
        · have kept := windowStall.2 probe
          exact ⟨kept.1.trans reset.1, kept.2.trans reset.2⟩
      · intro notAdvancing
        have synAcked : self4.send.iss.val < self4.send.una.val ↔ c.send.iss.val < c.send.una.val := by
          change acked.send.iss.val < acked.send.una.val ↔ _
          simp only [h3_iss, h3_una, notAdvancing, ↓reduceIte]
        have kept := (h3_same notAdvancing).2.2.2.1
        change (c.send.iss.val < c.send.una.val ∧ (c.send.window = 0#u64 ∨ w4 = 0#u64) →
            ret5.una_since = c.now ∧ ret5.retransmissions = 0#u8) ∧
          (¬ (c.send.iss.val < c.send.una.val ∧ (c.send.window = 0#u64 ∨ w4 = 0#u64)) →
            ret5.una_since = c.retrans.una_since ∧ ret5.retransmissions = c.retrans.retransmissions)
        dsimp only at windowStall
        rw [synAcked, h3_win] at windowStall
        refine ⟨windowStall.1, fun noProbe => ?_⟩
        have same := windowStall.2 noProbe
        change acked.retrans = c.retrans at kept
        change ret5.una_since = acked.retrans.una_since ∧
          ret5.retransmissions = acked.retrans.retransmissions at same
        rwa [kept] at same
    exact ⟨step, c', self6, ⟨hrun_all, h3_st, h3_now, h3_ow, h3_ao, h3_rep, h3_fin, h3_kao, baseAck,
      basePersist, ⟨baseTw, h3_twf, baseWake⟩, sameAck,
      (fun hnadv => ⟨mw', self2, hmw_val, postEceRun, rfl, rfl, rfl, rfl, rfl, rfl, h2_frame,
        duplicateAfter hnadv⟩),
      advancingObservation, fullHeldDeadline, advancingTimers,
      fun unacked => hna (hna' unacked), fun acked waiting => (hfa (hfa' acked)).1 (h3_st.trans waiting),
      fun acked closing => (hfa (hfa' acked)).2.1 (h3_st.trans closing)⟩,
      haa, ⟨stageSack, ackStall⟩, stageSyn, h6_cms, h5_def, h3_wf, h3_bd, h3_rcfg,
      h3_bwf, h3_bcap, h3_sk, h3_skcap, h3_iss, h3_una, h3_max, h3_nxt,
      by rw [show self6.send.max_window = mw' from h3_mw]; exact hmw_val,
      h3_rcv, h3_now, h3_en, h3_ag, h3_tbs, h3_tml, h3_na, h3_id, h3_tsr,
      h3_las, h3_ls, h3_ad, h3_op, h3_isn, h3_pu, h3_bnd, h3_rst, h3_kam, h3_utm,
      h3_lh, h3_kaf, h3_se, h3_gen, h3_tos, h3_hl, h3_ch, h3_rcold, h3_alg, h3_ots,
      h3_r1m, h3_r2m, h5_r2sm, h5_ps, h5_nao, h3_scu, h3_scpm, h3_sctba, h3_sctb, h3_scto,
      keptEnabled.trans h3_e1, keptEceOwed.trans h3_e2, rfl, rfl,
      ⟨fun hle => h4_upd hle, fun hlt => h4_low hlt, fun hadv => h3_buf_adv hadv,
        fun hn => h3_buf_keep hn⟩,
      stageArmed, stageProbe, stageKept, fun adv => (advanceStage adv).2.1,
      recvStorage.1, recvStorage.2, stageHold, repair, mss,
      ⟨fun held => timerHoldKept.trans (h3_hold.trans (h2_mono held)),
        fun zero => h5_probe (Or.inr zero), stageRearm, stageStop,
        ⟨mw', sk1, hmw_val, h1_src.imp id (fun ⟨b, c1, run, eq⟩ => ⟨b, learned, c1, run, eq⟩),
          h3_skkeep, h3_prune⟩⟩⟩

/-- `accept_ack` on any non-`TimeWait` synchronized state (`Established`,
`FinWait1`, `FinWait2`, `CloseWait`, `Closing`, `LastAck`) for an ACK inside
`[SND.UNA - MAX.SND.WND, SND.NXT]`: the exact post-`after_ack` transitions and
all preserved `SlotWf`/`RowsInv` invariants. -/
private theorem accept_ack_sync_detail_spec
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ack : U64)
    (hir : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val)
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
              c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hcms : ColdMaskSound c)
    (hsend_buf : RingWf lwB c.send_buffer)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked c.send.una.val c.send.max.val)
    (hiss_lo : seq.CYCLE.val ≤ c.send.iss.val) (hiss_hi : c.send.iss.val < seq.LIMIT.val)
    (huna_ge : c.send.iss.val ≤ c.send.una.val) (_huna_le_max : c.send.una.val ≤ c.send.max.val)
    (hmax_lim : c.send.max.val ≤ seq.LIMIT.val) (huna_lim : c.send.una.val < seq.LIMIT.val)
    (hrx_lim : c.recv.next.val < seq.LIMIT.val)
    (hsh : c.agreed.send_shift.val ≤ 14)
    (hwf : CongestionWf c.congestion c.cc.cubic)
    (hvalid : (RttProofs.config c.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.rtt).Bounded)
    (hflight_usize : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits) :
    ∃ (step : arrive.Step) (c' : conn.Conn B E),
      arrive.Conn.accept_ack iR iM eR eM c seg sack sack_len ack = ok (step, c') ∧
      (ColdMaskSound c' ∧
        (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
          (match c'.state with | .Closed => 0 | _ => (c.cold_mask.val &&& conn.COLD_DEFERRED.val)) ∧
        CongestionWf c'.congestion c'.cc.cubic ∧
        (RttProofs.tcp c'.rtt).Bounded ∧ c'.rtt_config = c.rtt_config ∧
        RingWf lwB c'.send_buffer ∧
        (lwB.view c'.send_buffer.storage).length = (lwB.view c.send_buffer.storage).length ∧
        TcpLayerSackInv.RunsInv lwE c'.sacked c'.send.una.val c'.send.max.val ∧
        (lwE.view c'.sacked.rows).length = (lwE.view c.sacked.rows).length ∧
        c'.send.iss = c.send.iss ∧
        c'.send.una = (if c.send.una.val < ack.val then ack else c.send.una) ∧
        c'.send.max = c.send.max ∧
        c'.send.next = (if c.send.una.val < ack.val then
          (if c.send.next < ack then ack else c.send.next) else c.send.next) ∧
        c'.send.max_window.val = max c.send.max_window.val (seg.window.val * 2 ^ c.agreed.send_shift.val) ∧
        c'.recv = c.recv ∧
        c'.now = c.now ∧ c'.ends = c.ends ∧ c'.agreed = c.agreed ∧
        c'.tx_base_sum = c.tx_base_sum ∧ c'.tx_max_len = c.tx_max_len ∧
        c'.nagle = c.nagle ∧ c'.idle = c.idle ∧ c'.ts_recent = c.ts_recent ∧
        c'.last_ack_sent = c.last_ack_sent ∧ c'.last_send = c.last_send ∧
        c'.ack_delay_ms = c.ack_delay_ms ∧ c'.opened = c.opened ∧ c'.isn = c.isn ∧
        c'.probes_unanswered = c.probes_unanswered ∧ c'.bound = c.bound ∧ c'.reset = c.reset ∧
        c'.keep_alive_ms = c.keep_alive_ms ∧ c'.user_timeout_ms = c.user_timeout_ms ∧
        c'.last_heard = c.last_heard ∧ c'.keep_alive_from = c.keep_alive_from ∧
        c'.soft_error = c.soft_error ∧ c'.generation = c.generation ∧
        c'.tos = c.tos ∧ c'.hop_limit = c.hop_limit ∧ c'.challenge = c.challenge ∧
        c'.recv_cold = c.recv_cold ∧ c'.settings.algorithm = c.settings.algorithm ∧
        c'.offer_timestamps = c.offer_timestamps ∧
        c'.settings = c.settings ∧ c'.settings.r2_ms = c.settings.r2_ms ∧
        c'.retrans.r2_syn_ms = c.retrans.r2_syn_ms ∧
        c'.retrans.probe_seen = c.retrans.probe_seen ∧
        c'.retrans.negative_advice_owed = c.retrans.negative_advice_owed ∧
        c'.send_cold.urgent = c.send_cold.urgent ∧ c'.send_cold.path_mss = c.send_cold.path_mss ∧
        c'.send_cold.ts_bytes_at = c.send_cold.ts_bytes_at ∧
        c'.send_cold.ts_bytes = c.send_cold.ts_bytes ∧
        c'.send_cold.ts_offset = c.send_cold.ts_offset ∧
        c'.ecn.enabled = c.ecn.enabled ∧ c'.ecn.ece_owed = c.ecn.ece_owed ∧
        c'.has_rx_ack_window = true ∧ c'.last_rx_ack_window = seg.window ∧
        (let finAcked : Bool := match c.send.fin with
           | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
           | _ => false
         (finAcked = false →
           step = .Go ∧ c'.state = c.state ∧ c'.owes = c.owes ∧ c'.ack_owed = c.ack_owed ∧
           c'.reports = c.reports ∧ c'.send.fin = c.send.fin ∧ c'.keep_alive_owed = c.keep_alive_owed) ∧
         (finAcked = true →
           (c.state = .FinWait1 →
             step = .Go ∧ c'.state = .FinWait2 ∧ c'.changed = true ∧ c'.owes = c.owes ∧
             c'.ack_owed = c.ack_owed ∧ c'.reports = c.reports ∧ c'.send.fin = c.send.fin ∧
             c'.keep_alive_owed = c.keep_alive_owed) ∧
           (c.state = .Closing →
             step = .Go ∧ c'.state = .TimeWait ∧ c'.changed = true ∧ c'.owes = c.owes ∧
             c'.ack_owed = c.ack_owed ∧ c'.reports = c.reports ∧ c'.send.fin = c.send.fin ∧
             c'.keep_alive_owed = c.keep_alive_owed ∧
             c'.timers.retransmit = seq.FAR ∧ c'.timers.ack = seq.FAR ∧
             c'.timers.persist = seq.FAR ∧ c'.timers.idle = seq.FAR ∧
             c'.timers.time_wait.val = min (c.now.val + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
             c'.timers.wake = c'.timers.time_wait ∧
             c'.keep_alive_at = seq.FAR ∧ c'.user_timeout_at = seq.FAR ∧
             c'.incarnation.tw_at_far = decide (c.now.val + 2 * TcpProtoSpec.mslMs = seq.FAR.val)) ∧
           (c.state = .LastAck →
             step = .Drop ∧ c'.state = .Closed ∧ c'.changed = true ∧
             c'.owes = resetOwes c.reset ∧ c'.ack_owed = false ∧
             c'.timers = conn.Timers.NONE ∧ c'.send.fin = .None ∧
             c'.keep_alive_at = seq.FAR ∧ c'.user_timeout_at = seq.FAR ∧
             c'.keep_alive_owed = conn.KeepAlive.No ∧ c'.reopen = reopenStateNoneVal ∧
             c'.reports = { c.reports with close := .Normal, pending := true } ∧
             c'.recv_buffer = c.recv_buffer ∧ c'.early = c.early ∧ c'.tw_at_far = false) ∧
           (c.state ≠ .FinWait1 → c.state ≠ .Closing → c.state ≠ .LastAck →
             step = .Go ∧ c'.state = c.state ∧ c'.owes = c.owes ∧ c'.ack_owed = c.ack_owed ∧
             c'.reports = c.reports ∧ c'.send.fin = c.send.fin ∧ c'.keep_alive_owed = c.keep_alive_owed)))) ∧
      (c.send.una.val < ack.val → ack.val < c.send.max.val →
        c'.state ≠ .Closed → c'.state ≠ .TimeWait →
        AckRtoArmed c c') ∧
      (c'.timers.persist = c.timers.persist ∨ c'.timers.persist = seq.FAR) ∧
      -- The delayed-ACK timer: kept, except where CLOSING and LAST-ACK clear it above.
      (c.state ≠ .Closing → c.state ≠ .LastAck → c'.timers.ack = c.timers.ack) ∧
      -- The TIME-WAIT timer and its far flag kept, and the wake time exact or the timers as
      -- they were, except where CLOSING and LAST-ACK set them above.
      (c.state ≠ .Closing → c.state ≠ .LastAck →
        c'.timers.time_wait = c.timers.time_wait ∧ c'.incarnation.tw_at_far = c.incarnation.tw_at_far ∧
        (c'.timers.wake.val = min c'.timers.retransmit.val
          (min c'.timers.ack.val (min c'.timers.time_wait.val
            (min c'.timers.persist.val c'.timers.idle.val))) ∨
         c'.timers = c.timers)) ∧
      -- In-range ACK: SND.WND, SND.WL1, SND.WL2 after `take_window` (taken from the
      -- segment when SND.UNA ≤ SEG.ACK and it is newer than the last update; else
      -- SND.WL1 and SND.WL2 unchanged and SND.WND shrunk by the octets acknowledged
      -- unless they already name this segment), and the send buffer after
      -- `advance_una_inner`.
      ((c.send.una.val ≤ ack.val →
          ∃ pos : U64, seq.lift_seq c.recv.next seg.seq = ok pos ∧
            ((TcpProtoSpec.lt32 (UInt32.ofNat c.send.wl1.val) (UInt32.ofNat pos.val) ||
              (decide (UInt32.ofNat c.send.wl1.val = UInt32.ofNat pos.val) &&
               TcpProtoSpec.le32 (UInt32.ofNat c.send.wl2.val) (UInt32.ofNat ack.val))) = true →
              c'.send.window.val = seg.window.val * 2 ^ c.agreed.send_shift.val ∧
              c'.send.wl1 = pos ∧ c'.send.wl2 = ack) ∧
            ((TcpProtoSpec.lt32 (UInt32.ofNat c.send.wl1.val) (UInt32.ofNat pos.val) ||
              (decide (UInt32.ofNat c.send.wl1.val = UInt32.ofNat pos.val) &&
               TcpProtoSpec.le32 (UInt32.ofNat c.send.wl2.val) (UInt32.ofNat ack.val))) = false →
              c'.send.window.val = (if c.send.wl1 = pos ∧ c.send.wl2 = ack then c.send.window.val
                else c.send.window.val - (ack.val - c.send.una.val)) ∧
              c'.send.wl1 = c.send.wl1 ∧ c'.send.wl2 = c.send.wl2)) ∧
        (ack.val < c.send.una.val →
          c'.send.window = c.send.window ∧ c'.send.wl1 = c.send.wl1 ∧ c'.send.wl2 = c.send.wl2) ∧
        (c.send.una.val < ack.val →
          c'.send_buffer.len.val = c.send_buffer.len.val -
            (min ack.val (match c.send.fin with
              | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
              max c.send.una.val (c.send.iss.val + 1)) ∧
          ∀ k, k < c'.send_buffer.len.val →
            ringByteAt lwB c'.send_buffer k = ringByteAt lwB c.send_buffer
              ((min ack.val (match c.send.fin with
                | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
                max c.send.una.val (c.send.iss.val + 1)) + k)) ∧
        (¬ c.send.una.val < ack.val → c'.send_buffer = c.send_buffer)) ∧
      -- In-range ACK that acknowledges nothing new (SEG.ACK ≤ SND.UNA), outside FIN-WAIT-1,
      -- CLOSING and LAST-ACK: the RTT state and the reopen state kept; the retransmission
      -- timer kept or armed by `handle_ece` (RFC 3168 section 6.1.2, cwnd at one segment) at
      -- now + RTO; SND.UNA's time and the outstanding time kept or set to now and the probe
      -- time kept or cleared by `zwp_acked`; the idle timer and its deadlines kept when idle
      -- is off and set by `arm_idle` when it is on.
      (c.state ≠ .FinWait1 → c.state ≠ .Closing → c.state ≠ .LastAck →
        ¬ c.send.una.val < ack.val →
        c'.rtt = c.rtt ∧ c'.reopen = c.reopen ∧
        (c'.send_cold.urgent = c.send_cold.urgent ∧
          c'.send_cold.urgent_active = c.send_cold.urgent_active) ∧
        ((c'.timers.retransmit = c.timers.retransmit ∨
           c'.timers.retransmit = core.num.U64.saturating_add c.now (connRtoU64 c)) ∧
          (c.timers.retransmit ≠ seq.FAR →
            c.timers.retransmit.val ≤ c'.timers.retransmit.val)) ∧
        (c'.retrans.una_since = c.retrans.una_since ∨ c'.retrans.una_since = c.now) ∧
        (c'.retrans.probe_since = c.retrans.probe_since ∨ c'.retrans.probe_since = seq.FAR) ∧
        (c'.outstanding_since = c.outstanding_since ∨ c'.outstanding_since = c.now) ∧
        (c.idle = .Off → c'.timers.idle = c.timers.idle ∧ c'.keep_alive_at = c.keep_alive_at ∧
          c'.user_timeout_at = c.user_timeout_at) ∧
        (c.idle = .On → c'.keep_alive_at = keepAliveVal c' ∧ c'.user_timeout_at = userTimeoutVal c' ∧
          c'.timers.idle.val = min (keepAliveVal c').val (userTimeoutVal c').val)) ∧
      (c.state ≠ .FinWait1 → c.state ≠ .Closing → c.state ≠ .LastAck →
        ¬ c.send.una.val < ack.val →
        ∃ (mw : U64) (before : conn.Conn B E),
          mw.val = max c.send.max_window.val (seg.window.val * 2 ^ c.agreed.send_shift.val) ∧
          (do
            let initialRow := { c with incarnation.send := { c.send with max_window := mw }, recovery_exit := none }
            let (prepared, _) ← if (sack_len > 0#u8) &&
                (match c.agreed.sack with | .Off => false | .On => true) then
              do
                let (found, next) ← arrive.Conn.ingest_sack_blocks iR iM eR eM initialRow sack sack_len
                  ((ack = c.send.una) && (c.congestion.duplicate_acks < 2#u64))
                ok (next, found)
              else ok (initialRow, false)
            if (match c.agreed.ecn with | .Off => false | .On => true) &&
                ((seg.flags &&& arrive.ECE) != 0#u8) then
              arrive.Conn.handle_ece iR iM eR eM prepared
              else ok prepared) = ok before ∧
          before.send.una = c.send.una ∧ before.send.max = c.send.max ∧
          before.send.iss = c.send.iss ∧
          before.karn = c.karn ∧ before.settings.algorithm = c.settings.algorithm ∧
          before.send_cold = { c.send_cold with ep_seg_sent := before.send_cold.ep_seg_sent } ∧
          EceAckFrame c.congestion before.congestion ∧
          AckDuplicateOutcome before c' seg ack
            ((match c.agreed.ecn with | .Off => false | .On => true) &&
              ((seg.flags &&& arrive.ECE) != 0#u8))) ∧
      (c.state = .Established → c.send.iss.val < c.send.una.val →
        c.send.una.val < ack.val → AckAdvancingKarn c c' ack ∧
          AckRttObservation iR iM eR eM c seg.stamps ack c'.rtt hvalid) ∧
      (c.state = .Established → c.send.una.val < ack.val → ack = c.send.max →
        ((((match c.agreed.ecn with | .Off => false | .On => true) &&
          ((seg.flags &&& arrive.ECE) != 0#u8)) = false ∧ c.ecn.timer_hold = true) ∨
          c'.ecn.timer_hold = true) →
        (core.num.U64.saturating_add c'.now (connRtoU64 c')).val ≤ c'.timers.retransmit.val) ∧
      (c.state = .Established → c.send.una.val < ack.val →
        AckAdvancingTimers c c' ack ((match c.agreed.ecn with | .Off => false | .On => true) &&
          ((seg.flags &&& arrive.ECE) != 0#u8))) ∧
      (c.state = .Established → c'.timers.persist = c.timers.persist) ∧
      AckProbeAnswer c c' ∧
      (c.send.una.val < ack.val → AckKarnKept c c' ack) ∧
      (c'.state ≠ .Closed → c'.state ≠ .TimeWait →
        AckHoldSource c c') ∧
      c'.congestion.repair = c.congestion.repair ∧ c'.congestion.mss = c.congestion.mss := by
    obtain ⟨step, c', r, ⟨hrun_all, h3_st, -, h3_ow, h3_ao, h3_rep, h3_fin, h3_kao, baseAck,
        basePersist, ⟨baseTw, h3_twf, baseWake⟩, stageSame, stageDuplicate, stageObservation,
        stageHeld, stageTimers, -⟩,
      haa, -, -, h6_cms, h5_def, h3_wf, h3_bd, h3_rcfg,
      h3_bwf, h3_bcap, h3_sk, h3_skcap, h3_iss, h3_una, h3_max, h3_nxt, h_mw,
      h3_rcv, h3_now, h3_en, h3_ag, h3_tbs, h3_tml, h3_na, h3_id, h3_tsr,
      h3_las, h3_ls, h3_ad, h3_op, h3_isn, h3_pu, h3_bnd, h3_rst, h3_kam, h3_utm,
      h3_lh, h3_kaf, h3_se, h3_gen, h3_tos, h3_hl, h3_ch, h3_rcold, h3_alg, h3_ots,
      h3_r1m, h3_r2m, h5_r2sm, h5_ps, h5_nao, h3_scu, h3_scpm, h3_sctba, h3_sctb, h3_scto,
      h3_e1, h3_e2, h_rx1, h_rx2,
      ⟨h4_upd, h4_low, h3_buf_adv, h3_buf_keep⟩,
      stageArmed, stageProbe, stageKept, -, bufferStorage, earlyStorage, stageHold, stageRepair, stageMss,
      -⟩ :=
      accept_ack_stage_core iR iM eR eM lwB lwE c seg sack sack_len ack hir hstate hcms hsend_buf
        hsacked hiss_lo hiss_hi huna_ge _huna_le_max hmax_lim huna_lim hrx_lim hsh hwf hvalid hbound
        hflight_usize
    have recvStorage := And.intro bufferStorage earlyStorage
    obtain ⟨step', c'', haa', hna, hfa⟩ := after_ack_spec iR iM eR eM r
    rw [haa] at haa'
    obtain ⟨sameStep, sameRow⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj haa')
    subst sameStep
    subst sameRow
    have h6_st : r.state = c.state := h3_st
    have h6_una_val : r.send.una.val = (if c.send.una.val < ack.val then ack.val else c.send.una.val) := by
      rw [h3_una]; split <;> rfl
    have hfa_iff : (match r.send.fin with | .Sent at' => decide (r.send.una.val > at'.val) | _ => false) =
        (match c.send.fin with | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val) | _ => false) := by
      rw [h3_fin, h6_una_val]
    have persists : c'.timers.persist = c.timers.persist ∨ c'.timers.persist = seq.FAR := by
      by_cases fin : (match r.send.fin with
          | .Sent at' => r.send.una.val > at'.val | _ => false)
      · obtain ⟨wait, closing, last, other⟩ := hfa fin
        by_cases isWait : r.state = .FinWait1
        · obtain ⟨_, idleOff, idleOn⟩ := wait isWait
          cases idle : r.idle with
          | Off =>
            have same := idleOff idle
            exact Or.inl (by rw [same]; exact basePersist)
          | On =>
            obtain ⟨timer, wake, same, _, _⟩ := idleOn idle
            exact Or.inl (by rw [same]; exact basePersist)
        · by_cases isClosing : r.state = .Closing
          · obtain ⟨_, timers, same, _, _, cleared, _⟩ := closing isClosing
            exact Or.inr (by rw [same]; exact cleared)
          · by_cases isLast : r.state = .LastAck
            · obtain ⟨_, same⟩ := last isLast
              exact Or.inr (by rw [same]; simp [conn.Timers.NONE])
            · obtain ⟨_, same⟩ := other isWait isClosing isLast
              exact Or.inl (by rw [same]; exact basePersist)
      · obtain ⟨_, same⟩ := hna fin
        exact Or.inl (by rw [same]; exact basePersist)
    have ackKept : c.state ≠ .Closing → c.state ≠ .LastAck → c'.timers.ack = c.timers.ack := by
      intro hnc hnl
      by_cases fin : (match r.send.fin with
          | .Sent at' => r.send.una.val > at'.val | _ => false)
      · obtain ⟨wait, -, -, other⟩ := hfa fin
        by_cases isWait : r.state = .FinWait1
        · obtain ⟨_, idleOff, idleOn⟩ := wait isWait
          cases idle : r.idle with
          | Off => rw [idleOff idle]; exact baseAck
          | On =>
            obtain ⟨_, _, same, _, _⟩ := idleOn idle
            rw [same]; exact baseAck
        · obtain ⟨_, same⟩ := other isWait (fun state => hnc (h6_st.symm.trans state)) (fun state => hnl (h6_st.symm.trans state))
          rw [same]; exact baseAck
      · obtain ⟨_, same⟩ := hna fin
        rw [same]; exact baseAck
    have twKept : c.state ≠ .Closing → c.state ≠ .LastAck →
        c'.timers.time_wait = c.timers.time_wait ∧ c'.incarnation.tw_at_far = c.incarnation.tw_at_far ∧
        (c'.timers.wake.val = min c'.timers.retransmit.val
          (min c'.timers.ack.val (min c'.timers.time_wait.val
            (min c'.timers.persist.val c'.timers.idle.val))) ∨
         c'.timers = c.timers) := by
      intro hnc hnl
      by_cases fin : (match r.send.fin with
          | .Sent at' => r.send.una.val > at'.val | _ => false)
      · obtain ⟨wait, -, -, other⟩ := hfa fin
        by_cases isWait : r.state = .FinWait1
        · obtain ⟨_, idleOff, idleOn⟩ := wait isWait
          cases idle : r.idle with
          | Off => rw [idleOff idle]; exact ⟨baseTw, h3_twf, baseWake⟩
          | On =>
            obtain ⟨_, _, same, _, hw⟩ := idleOn idle
            rw [same]; exact ⟨baseTw, h3_twf, Or.inl hw⟩
        · obtain ⟨_, same⟩ := other isWait (fun state => hnc (h6_st.symm.trans state)) (fun state => hnl (h6_st.symm.trans state))
          rw [same]; exact ⟨baseTw, h3_twf, baseWake⟩
      · obtain ⟨_, same⟩ := hna fin
        rw [same]; exact ⟨baseTw, h3_twf, baseWake⟩
    have ordinaryAfterAckRow (hn1 : c.state ≠ .FinWait1) (hnc : c.state ≠ .Closing)
        (hnl : c.state ≠ .LastAck) : c' = r := by
      by_cases fin : (match r.send.fin with
          | .Sent at' => r.send.una.val > at'.val | _ => false)
      · obtain ⟨-, -, -, other⟩ := hfa fin
        exact (other (fun state => hn1 (h6_st.symm.trans state)) (fun state => hnc (h6_st.symm.trans state))
          (fun state => hnl (h6_st.symm.trans state))).2
      · exact (hna fin).2
    -- `after_ack` keeps the Karn marker: FIN-WAIT-1 whose FIN this ACK covers moves to
    -- FIN-WAIT-2 with the idle deadlines rewritten, CLOSING to TIME-WAIT with its timers set,
    -- LAST-ACK to CLOSED, and every other row is kept; none of them writes the marker.
    have karnSame : c'.karn = r.karn := by
      by_cases fin : (match r.send.fin with
          | .Sent at' => r.send.una.val > at'.val | _ => false)
      · obtain ⟨wait, closing, last, other⟩ := hfa fin
        by_cases isWait : r.state = .FinWait1
        · obtain ⟨_, idleOff, idleOn⟩ := wait isWait
          cases idle : r.idle with
          | Off =>
            have e := congrArg (fun y : conn.Conn B E => y.karn) (idleOff idle)
            exact e
          | On =>
            obtain ⟨_, _, same, _, _⟩ := idleOn idle
            have e := congrArg (fun y : conn.Conn B E => y.karn) same
            exact e
        · by_cases isClosing : r.state = .Closing
          · obtain ⟨_, _, same, _⟩ := closing isClosing
            rw [same]
          · by_cases isLast : r.state = .LastAck
            · obtain ⟨_, same⟩ := last isLast
              rw [same]
            · obtain ⟨_, same⟩ := other isWait isClosing isLast
              rw [same]
      · obtain ⟨_, same⟩ := hna fin
        rw [same]
    have establishedPersist (established : c.state = .Established) :
        c'.timers.persist = c.timers.persist := by
      rw [ordinaryAfterAckRow (by simp [established]) (by simp [established])
        (by simp [established])]
      exact basePersist
    have establishedRow (established : c.state = .Established) : c' = r :=
      ordinaryAfterAckRow (by simp [established]) (by simp [established]) (by simp [established])
    have sendAfter : c'.send.window = r.send.window ∧ c'.send.wl1 = r.send.wl1 ∧
        c'.send.wl2 = r.send.wl2 ∧ c'.send_buffer = r.send_buffer ∧
        c'.send.iss = r.send.iss ∧ c'.send.una = r.send.una := by
      by_cases fin : (match r.send.fin with
          | .Sent at' => r.send.una.val > at'.val | _ => false)
      · obtain ⟨wait, closing, last, other⟩ := hfa fin
        by_cases isWait : r.state = .FinWait1
        · obtain ⟨_, idleOff, idleOn⟩ := wait isWait
          cases idle : r.idle with
          | Off => rw [idleOff idle]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
          | On =>
            obtain ⟨_, _, same, _, _⟩ := idleOn idle
            rw [same]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · by_cases isClosing : r.state = .Closing
          · obtain ⟨_, _, same, _⟩ := closing isClosing
            rw [same]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
          · by_cases isLast : r.state = .LastAck
            · obtain ⟨_, same⟩ := last isLast
              rw [same]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
            · obtain ⟨_, same⟩ := other isWait isClosing isLast
              rw [same]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      · obtain ⟨_, same⟩ := hna fin
        rw [same]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    have armedFinal (adv : c.send.una.val < ack.val) (notFull : ack.val < c.send.max.val)
        (notClosed : c'.state ≠ .Closed) (notWait : c'.state ≠ .TimeWait) :
        AckRtoArmed c c' := by
      obtain ⟨timer, clock, rtt, hold⟩ := after_ack_retransmit_frame iR iM eR eM r haa notClosed notWait
      unfold AckRtoArmed
      rw [timer, clock, rtt, hold]
      exact stageArmed adv notFull
    have holdFinal
        (notClosed : c'.state ≠ .Closed) (notWait : c'.state ≠ .TimeWait) :
        AckHoldSource c c' := by
      obtain ⟨timer, clock, rtt, hold⟩ := after_ack_retransmit_frame iR iM eR eM r haa notClosed notWait
      unfold AckHoldSource
      rw [timer, clock, rtt, hold]
      exact stageHold
    have afterAckFields : c'.probe_answered = r.probe_answered ∧
        c'.congestion.repair = r.congestion.repair ∧ c'.congestion.mss = r.congestion.mss := by
      by_cases fin : (match r.send.fin with
          | .Sent at' => r.send.una.val > at'.val | _ => false)
      · obtain ⟨wait, closing, last, other⟩ := hfa fin
        by_cases isWait : r.state = .FinWait1
        · obtain ⟨_, idleOff, idleOn⟩ := wait isWait
          cases idle : r.idle with
          | Off => rw [idleOff idle]; exact ⟨rfl, rfl, rfl⟩
          | On =>
            obtain ⟨_, _, same, _, _⟩ := idleOn idle
            rw [same]; exact ⟨rfl, rfl, rfl⟩
        · by_cases isClosing : r.state = .Closing
          · obtain ⟨_, _, same, _⟩ := closing isClosing
            rw [same]; exact ⟨rfl, rfl, rfl⟩
          · by_cases isLast : r.state = .LastAck
            · obtain ⟨_, same⟩ := last isLast
              rw [same]; exact ⟨rfl, rfl, rfl⟩
            · obtain ⟨_, same⟩ := other isWait isClosing isLast
              rw [same]; exact ⟨rfl, rfl, rfl⟩
      · obtain ⟨_, same⟩ := hna fin
        rw [same]; exact ⟨rfl, rfl, rfl⟩
    obtain ⟨probeAfter, repairAfter, mssAfter⟩ := afterAckFields
    have probeAnswer : AckProbeAnswer c c' := by
      obtain ⟨kept, zero⟩ := stageProbe
      obtain ⟨window, _, _, _, iss, una⟩ := sendAfter
      refine ⟨?_, fun acked hw hs => ?_⟩
      · rw [probeAfter]; exact kept
      · rw [iss, una] at acked
        rw [probeAfter]
        exact zero acked (window.symm.trans hw) hs
    obtain ⟨hw', hl1', hl2', hb', _, _⟩ := sendAfter
    refine ⟨step, c', hrun_all, ?_, armedFinal, persists, ackKept, twKept,
      ⟨fun hle => ?winUp, fun hlt => ?winLow, fun hadv => ?bufAdv, fun hn => ?bufKeep⟩,
      (fun hn1 hnc hnl hnadv => by rw [ordinaryAfterAckRow hn1 hnc hnl]; exact stageSame hnadv),
      (fun hn1 hnc hnl hnadv => by rw [ordinaryAfterAckRow hn1 hnc hnl]; exact stageDuplicate hnadv),
      (fun established data adv => by rw [establishedRow established]; exact stageObservation data adv),
      (fun established adv full hold => by
        rw [establishedRow established] at hold ⊢; exact stageHeld adv full hold),
      (fun established adv => by rw [establishedRow established]; exact stageTimers adv),
      establishedPersist, probeAnswer,
      (fun adv off active below => by
        rw [karnSame]; exact stageKept adv off active below), holdFinal, repairAfter.trans stageRepair,
      mssAfter.trans stageMss⟩
    case winUp =>
      obtain ⟨pos, hpos, hT, hF⟩ := h4_upd hle
      refine ⟨pos, hpos, fun h => ?_, fun h => ?_⟩
      · obtain ⟨a, b, d⟩ := hT h
        exact ⟨by rw [hw']; exact a, hl1'.trans b, hl2'.trans d⟩
      · obtain ⟨a, b, d⟩ := hF h
        exact ⟨by rw [hw']; exact a, hl1'.trans b, hl2'.trans d⟩
    case winLow =>
      obtain ⟨a, b, d⟩ := h4_low hlt
      exact ⟨hw'.trans a, hl1'.trans b, hl2'.trans d⟩
    case bufAdv => rw [hb']; exact h3_buf_adv hadv
    case bufKeep => rw [hb']; exact h3_buf_keep hn
    set finAcked := match c.send.fin with
      | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
      | _ => false
    cases hfinb : finAcked with
    | false =>
      have hna' : ¬ (match r.send.fin with | .Sent at' => r.send.una.val > at'.val | _ => false) := by
        have h1 : (match r.send.fin with | .Sent at' => decide (r.send.una.val > at'.val) | _ => false) = false :=
          hfa_iff.trans hfinb
        cases hf : r.send.fin with
        | None => simp
        | Queued => simp
        | Sent at' => simpa [hf] using h1
      obtain ⟨rfl, rfl⟩ := hna hna'
      refine ⟨h6_cms, by rw [h6_st]; rcases hstate with h | h | h | h | h | h <;> (rw [h]; exact h5_def), h3_wf, h3_bd, h3_rcfg,
        h3_bwf, h3_bcap, h3_sk, h3_skcap, h3_iss, h3_una, h3_max, h3_nxt,
        h_mw,
        h3_rcv, h3_now, h3_en, h3_ag, h3_tbs, h3_tml, h3_na, h3_id, h3_tsr,
        h3_las, h3_ls, h3_ad, h3_op, h3_isn, h3_pu, h3_bnd, h3_rst, h3_kam, h3_utm,
        h3_lh, h3_kaf, h3_se, h3_gen, h3_tos, h3_hl, h3_ch, h3_rcold, h3_alg, h3_ots,
        h3_r1m, h3_r2m, h5_r2sm, h5_ps, h5_nao, h3_scu, h3_scpm, h3_sctba, h3_sctb, h3_scto,
        h3_e1, h3_e2, h_rx1, h_rx2,
        ⟨fun _ => ⟨rfl, h3_st, h3_ow, h3_ao, h3_rep, h3_fin, h3_kao⟩, fun h => by cases h⟩⟩
    | true =>
      have hfa' : match r.send.fin with | .Sent at' => r.send.una.val > at'.val | _ => false := by
        have h1 : (match r.send.fin with | .Sent at' => decide (r.send.una.val > at'.val) | _ => false) = true :=
          hfa_iff.trans hfinb
        cases hf : r.send.fin with
        | None => simp [hf] at h1
        | Queued => simp [hf] at h1
        | Sent at' => simpa [hf] using h1
      obtain ⟨hfw1, hcl, hla, hoth⟩ := hfa hfa'
      rcases hstate with hst | hst | hst | hst | hst | hst
      · -- Established
        obtain ⟨rfl, rfl⟩ := hoth (fun h => by cases (h6_st.trans hst).symm.trans h)
          (fun h => by cases (h6_st.trans hst).symm.trans h)
          (fun h => by cases (h6_st.trans hst).symm.trans h)
        refine ⟨h6_cms, by rw [h6_st, hst]; exact h5_def, h3_wf, h3_bd, h3_rcfg,
          h3_bwf, h3_bcap, h3_sk, h3_skcap, h3_iss, h3_una, h3_max, h3_nxt,
          h_mw,
          h3_rcv, h3_now, h3_en, h3_ag, h3_tbs, h3_tml, h3_na, h3_id, h3_tsr,
          h3_las, h3_ls, h3_ad, h3_op, h3_isn, h3_pu, h3_bnd, h3_rst, h3_kam, h3_utm,
          h3_lh, h3_kaf, h3_se, h3_gen, h3_tos, h3_hl, h3_ch, h3_rcold, h3_alg, h3_ots,
          h3_r1m, h3_r2m, h5_r2sm, h5_ps, h5_nao, h3_scu, h3_scpm, h3_sctba, h3_sctb, h3_scto,
          h3_e1, h3_e2, h_rx1, h_rx2,
          ⟨(fun h => by cases h), fun _ => ⟨(fun h => by rw [hst] at h; cases h),
            (fun h => by rw [hst] at h; cases h), (fun h => by rw [hst] at h; cases h),
            fun _ _ _ => ⟨rfl, h3_st, h3_ow, h3_ao, h3_rep, h3_fin, h3_kao⟩⟩⟩⟩
      · -- FinWait1 -> FinWait2
        obtain ⟨rfl, hoff_fw, hon_fw⟩ := hfw1 (h6_st.trans hst)
        have hc'_shape : ∃ tm ka ut, c' = { r with
            incarnation.state := .FinWait2, changed := true,
            incarnation.timers := tm, incarnation.keep_alive_at := ka, incarnation.user_timeout_at := ut } := by
          cases hid : r.idle with
          | Off => exact ⟨r.timers, r.keep_alive_at, r.user_timeout_at, by rw [hoff_fw hid]⟩
          | On =>
            obtain ⟨idl, w, heq, _, _⟩ := hon_fw hid
            exact ⟨{ r.timers with idle := idl, wake := w },
              keepAliveVal { r with incarnation.state := .FinWait2 },
              userTimeoutVal { r with incarnation.state := .FinWait2 },
              by rw [heq]⟩
        obtain ⟨tm', ka', ut', hc'_eq⟩ := hc'_shape
        have hcms' : ColdMaskSound c' := by
          rw [hc'_eq]
          exact coldMaskSound_of_state_change h6_cms rfl rfl rfl rfl rfl rfl rfl
            (fun _ => by rw [h6_st, hst]) rfl rfl rfl rfl rfl rfl rfl rfl rfl
        refine ⟨hcms', by rw [hc'_eq]; exact h5_def,
          by rw [hc'_eq]; exact h3_wf, by rw [hc'_eq]; exact h3_bd, by rw [hc'_eq]; exact h3_rcfg,
          by rw [hc'_eq]; exact h3_bwf, by rw [hc'_eq]; exact h3_bcap,
          by rw [hc'_eq]; exact h3_sk, by rw [hc'_eq]; exact h3_skcap,
          by rw [hc'_eq]; exact h3_iss, by rw [hc'_eq]; exact h3_una,
          by rw [hc'_eq]; exact h3_max, by rw [hc'_eq]; exact h3_nxt,
          by rw [hc'_eq]; exact h_mw,
          by rw [hc'_eq]; exact h3_rcv, by rw [hc'_eq]; exact h3_now, by rw [hc'_eq]; exact h3_en,
          by rw [hc'_eq]; exact h3_ag, by rw [hc'_eq]; exact h3_tbs, by rw [hc'_eq]; exact h3_tml,
          by rw [hc'_eq]; exact h3_na, by rw [hc'_eq]; exact h3_id, by rw [hc'_eq]; exact h3_tsr,
          by rw [hc'_eq]; exact h3_las, by rw [hc'_eq]; exact h3_ls, by rw [hc'_eq]; exact h3_ad,
          by rw [hc'_eq]; exact h3_op, by rw [hc'_eq]; exact h3_isn, by rw [hc'_eq]; exact h3_pu,
          by rw [hc'_eq]; exact h3_bnd, by rw [hc'_eq]; exact h3_rst, by rw [hc'_eq]; exact h3_kam,
          by rw [hc'_eq]; exact h3_utm, by rw [hc'_eq]; exact h3_lh, by rw [hc'_eq]; exact h3_kaf,
          by rw [hc'_eq]; exact h3_se, by rw [hc'_eq]; exact h3_gen, by rw [hc'_eq]; exact h3_tos,
          by rw [hc'_eq]; exact h3_hl, by rw [hc'_eq]; exact h3_ch, by rw [hc'_eq]; exact h3_rcold,
          by rw [hc'_eq]; exact h3_alg, by rw [hc'_eq]; exact h3_ots,
          by rw [hc'_eq]; exact h3_r1m, by rw [hc'_eq]; exact h3_r2m, by rw [hc'_eq]; exact h5_r2sm,
          by rw [hc'_eq]; exact h5_ps, by rw [hc'_eq]; exact h5_nao,
          by rw [hc'_eq]; exact h3_scu, by rw [hc'_eq]; exact h3_scpm,
          by rw [hc'_eq]; exact h3_sctba, by rw [hc'_eq]; exact h3_sctb, by rw [hc'_eq]; exact h3_scto,
          by rw [hc'_eq]; exact h3_e1, by rw [hc'_eq]; exact h3_e2,
          by rw [hc'_eq]; exact h_rx1, by rw [hc'_eq]; exact h_rx2,
          ⟨(fun h => by cases h), fun _ =>
            ⟨fun _ => ⟨rfl, by rw [hc'_eq], by rw [hc'_eq], by rw [hc'_eq]; exact h3_ow,
                by rw [hc'_eq]; exact h3_ao, by rw [hc'_eq]; exact h3_rep,
                by rw [hc'_eq]; exact h3_fin, by rw [hc'_eq]; exact h3_kao⟩,
             (fun h => by rw [hst] at h; cases h), (fun h => by rw [hst] at h; cases h),
             fun h _ _ => absurd hst h⟩⟩⟩
      · -- FinWait2
        obtain ⟨rfl, rfl⟩ := hoth (fun h => by cases (h6_st.trans hst).symm.trans h)
          (fun h => by cases (h6_st.trans hst).symm.trans h)
          (fun h => by cases (h6_st.trans hst).symm.trans h)
        refine ⟨h6_cms, by rw [h6_st, hst]; exact h5_def, h3_wf, h3_bd, h3_rcfg,
          h3_bwf, h3_bcap, h3_sk, h3_skcap, h3_iss, h3_una, h3_max, h3_nxt,
          h_mw,
          h3_rcv, h3_now, h3_en, h3_ag, h3_tbs, h3_tml, h3_na, h3_id, h3_tsr,
          h3_las, h3_ls, h3_ad, h3_op, h3_isn, h3_pu, h3_bnd, h3_rst, h3_kam, h3_utm,
          h3_lh, h3_kaf, h3_se, h3_gen, h3_tos, h3_hl, h3_ch, h3_rcold, h3_alg, h3_ots,
          h3_r1m, h3_r2m, h5_r2sm, h5_ps, h5_nao, h3_scu, h3_scpm, h3_sctba, h3_sctb, h3_scto,
          h3_e1, h3_e2, h_rx1, h_rx2,
          ⟨(fun h => by cases h), fun _ => ⟨(fun h => by rw [hst] at h; cases h),
            (fun h => by rw [hst] at h; cases h), (fun h => by rw [hst] at h; cases h),
            fun _ _ _ => ⟨rfl, h3_st, h3_ow, h3_ao, h3_rep, h3_fin, h3_kao⟩⟩⟩⟩
      · -- CloseWait
        obtain ⟨rfl, rfl⟩ := hoth (fun h => by cases (h6_st.trans hst).symm.trans h)
          (fun h => by cases (h6_st.trans hst).symm.trans h)
          (fun h => by cases (h6_st.trans hst).symm.trans h)
        refine ⟨h6_cms, by rw [h6_st, hst]; exact h5_def, h3_wf, h3_bd, h3_rcfg,
          h3_bwf, h3_bcap, h3_sk, h3_skcap, h3_iss, h3_una, h3_max, h3_nxt,
          h_mw,
          h3_rcv, h3_now, h3_en, h3_ag, h3_tbs, h3_tml, h3_na, h3_id, h3_tsr,
          h3_las, h3_ls, h3_ad, h3_op, h3_isn, h3_pu, h3_bnd, h3_rst, h3_kam, h3_utm,
          h3_lh, h3_kaf, h3_se, h3_gen, h3_tos, h3_hl, h3_ch, h3_rcold, h3_alg, h3_ots,
          h3_r1m, h3_r2m, h5_r2sm, h5_ps, h5_nao, h3_scu, h3_scpm, h3_sctba, h3_sctb, h3_scto,
          h3_e1, h3_e2, h_rx1, h_rx2,
          ⟨(fun h => by cases h), fun _ => ⟨(fun h => by rw [hst] at h; cases h),
            (fun h => by rw [hst] at h; cases h), (fun h => by rw [hst] at h; cases h),
            fun _ _ _ => ⟨rfl, h3_st, h3_ow, h3_ao, h3_rep, h3_fin, h3_kao⟩⟩⟩⟩
      · -- Closing -> TimeWait
        obtain ⟨rfl, tm', hc'_eq, hrt, ha, hp, hi, htwv, hwk⟩ := hcl (h6_st.trans hst)
        have hcms' : ColdMaskSound c' := by
          rw [hc'_eq]
          exact coldMaskSound_of_state_change h6_cms rfl rfl rfl rfl rfl rfl rfl
            (fun _ => by rw [h6_st, hst]) rfl rfl rfl rfl rfl rfl rfl rfl rfl
        refine ⟨hcms', by rw [hc'_eq]; exact h5_def,
          by rw [hc'_eq]; exact h3_wf, by rw [hc'_eq]; exact h3_bd, by rw [hc'_eq]; exact h3_rcfg,
          by rw [hc'_eq]; exact h3_bwf, by rw [hc'_eq]; exact h3_bcap,
          by rw [hc'_eq]; exact h3_sk, by rw [hc'_eq]; exact h3_skcap,
          by rw [hc'_eq]; exact h3_iss, by rw [hc'_eq]; exact h3_una,
          by rw [hc'_eq]; exact h3_max, by rw [hc'_eq]; exact h3_nxt,
          by rw [hc'_eq]; exact h_mw,
          by rw [hc'_eq]; exact h3_rcv, by rw [hc'_eq]; exact h3_now, by rw [hc'_eq]; exact h3_en,
          by rw [hc'_eq]; exact h3_ag, by rw [hc'_eq]; exact h3_tbs, by rw [hc'_eq]; exact h3_tml,
          by rw [hc'_eq]; exact h3_na, by rw [hc'_eq]; exact h3_id, by rw [hc'_eq]; exact h3_tsr,
          by rw [hc'_eq]; exact h3_las, by rw [hc'_eq]; exact h3_ls, by rw [hc'_eq]; exact h3_ad,
          by rw [hc'_eq]; exact h3_op, by rw [hc'_eq]; exact h3_isn, by rw [hc'_eq]; exact h3_pu,
          by rw [hc'_eq]; exact h3_bnd, by rw [hc'_eq]; exact h3_rst, by rw [hc'_eq]; exact h3_kam,
          by rw [hc'_eq]; exact h3_utm, by rw [hc'_eq]; exact h3_lh, by rw [hc'_eq]; exact h3_kaf,
          by rw [hc'_eq]; exact h3_se, by rw [hc'_eq]; exact h3_gen, by rw [hc'_eq]; exact h3_tos,
          by rw [hc'_eq]; exact h3_hl, by rw [hc'_eq]; exact h3_ch, by rw [hc'_eq]; exact h3_rcold,
          by rw [hc'_eq]; exact h3_alg, by rw [hc'_eq]; exact h3_ots,
          by rw [hc'_eq]; exact h3_r1m, by rw [hc'_eq]; exact h3_r2m, by rw [hc'_eq]; exact h5_r2sm,
          by rw [hc'_eq]; exact h5_ps, by rw [hc'_eq]; exact h5_nao,
          by rw [hc'_eq]; exact h3_scu, by rw [hc'_eq]; exact h3_scpm,
          by rw [hc'_eq]; exact h3_sctba, by rw [hc'_eq]; exact h3_sctb, by rw [hc'_eq]; exact h3_scto,
          by rw [hc'_eq]; exact h3_e1, by rw [hc'_eq]; exact h3_e2,
          by rw [hc'_eq]; exact h_rx1, by rw [hc'_eq]; exact h_rx2,
          ⟨(fun h => by cases h), fun _ =>
            ⟨(fun h => by rw [hst] at h; cases h),
             fun _ => ⟨rfl, by rw [hc'_eq], by rw [hc'_eq], by rw [hc'_eq]; exact h3_ow,
               by rw [hc'_eq]; exact h3_ao, by rw [hc'_eq]; exact h3_rep,
               by rw [hc'_eq]; exact h3_fin, by rw [hc'_eq]; exact h3_kao,
               by rw [hc'_eq]; exact hrt, by rw [hc'_eq]; exact ha,
               by rw [hc'_eq]; exact hp, by rw [hc'_eq]; exact hi,
               by rw [hc'_eq]; simpa [show r.now = c.now from h3_now] using htwv,
               by rw [hc'_eq]; exact hwk, by rw [hc'_eq], by rw [hc'_eq],
               by rw [hc'_eq]; simp [show r.now = c.now from h3_now]⟩,
             (fun h => by rw [hst] at h; cases h),
             fun _ h _ => absurd hst h⟩⟩⟩
      · -- LastAck -> Closed
        obtain ⟨rfl, hc'_eq⟩ := hla (h6_st.trans hst)
        have htxrx := mask_tx_rx_of_clear_close_bits r.cold_mask
        have hcms' : ColdMaskSound c' := by
          rw [hc'_eq]
          have htx_c : ColdMaskSound { r with incarnation.state := .Closed, incarnation.cold_mask := r.cold_mask &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW) } :=
            coldMaskSound_of_state_change h6_cms rfl rfl rfl rfl rfl rfl rfl
              (fun h => by cases h) rfl rfl rfl rfl rfl rfl rfl htxrx.1 htxrx.2
          constructor
          · intro htx; exact htx_c.1 htx
          · intro hrx
            rw [htxrx.2]; apply h6_cms.2
            unfold coldRx at hrx ⊢
            have hftw_f : reopenStateNoneVal.from_tw = false := rfl
            rw [hftw_f] at hrx
            cases hftw : r.reopen.from_tw
            · simpa only [hftw, Bool.or_false, Bool.false_or] using hrx
            · simp only [hftw, Bool.or_true, Bool.true_or]
        have hdef0 : (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 := by
          rw [hc'_eq]
          have h1 : (r.cold_mask &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW)).val =
              r.cold_mask.val &&& (~~~(conn.COLD_DEFERRED ||| conn.COLD_IW)).val :=
            BitVec.toNat_and r.cold_mask.bv (~~~(conn.COLD_DEFERRED ||| conn.COLD_IW)).bv
          have h2 : (~~~(conn.COLD_DEFERRED ||| conn.COLD_IW)).val &&& conn.COLD_DEFERRED.val = 0 := by
            unfold conn.COLD_DEFERRED conn.COLD_IW; decide
          rw [h1, Nat.and_assoc, h2, Nat.and_zero]
        refine ⟨hcms', by rw [hdef0, hc'_eq],
          by rw [hc'_eq]; exact h3_wf, by rw [hc'_eq]; exact h3_bd, by rw [hc'_eq]; exact h3_rcfg,
          by rw [hc'_eq]; exact h3_bwf, by rw [hc'_eq]; exact h3_bcap,
          by rw [hc'_eq]; exact h3_sk, by rw [hc'_eq]; exact h3_skcap,
          by rw [hc'_eq]; exact h3_iss, by rw [hc'_eq]; exact h3_una,
          by rw [hc'_eq]; exact h3_max, by rw [hc'_eq]; exact h3_nxt,
          by rw [hc'_eq]; exact h_mw,
          by rw [hc'_eq]; exact h3_rcv, by rw [hc'_eq]; exact h3_now, by rw [hc'_eq]; exact h3_en,
          by rw [hc'_eq]; exact h3_ag, by rw [hc'_eq]; exact h3_tbs, by rw [hc'_eq]; exact h3_tml,
          by rw [hc'_eq]; exact h3_na, by rw [hc'_eq]; exact h3_id, by rw [hc'_eq]; exact h3_tsr,
          by rw [hc'_eq]; exact h3_las, by rw [hc'_eq]; exact h3_ls, by rw [hc'_eq]; exact h3_ad,
          by rw [hc'_eq]; exact h3_op, by rw [hc'_eq]; exact h3_isn, by rw [hc'_eq]; exact h3_pu,
          by rw [hc'_eq]; exact h3_bnd, by rw [hc'_eq]; exact h3_rst, by rw [hc'_eq]; exact h3_kam,
          by rw [hc'_eq]; exact h3_utm, by rw [hc'_eq]; exact h3_lh, by rw [hc'_eq]; exact h3_kaf,
          by rw [hc'_eq]; exact h3_se, by rw [hc'_eq]; exact h3_gen, by rw [hc'_eq]; exact h3_tos,
          by rw [hc'_eq]; exact h3_hl, by rw [hc'_eq]; exact h3_ch, by rw [hc'_eq]; exact h3_rcold,
          by rw [hc'_eq]; exact h3_alg, by rw [hc'_eq]; exact h3_ots,
          by rw [hc'_eq]; exact h3_r1m, by rw [hc'_eq]; exact h3_r2m, by rw [hc'_eq]; exact h5_r2sm,
          by rw [hc'_eq]; exact h5_ps, by rw [hc'_eq]; exact h5_nao,
          by rw [hc'_eq]; exact h3_scu, by rw [hc'_eq]; exact h3_scpm,
          by rw [hc'_eq]; exact h3_sctba, by rw [hc'_eq]; exact h3_sctb, by rw [hc'_eq]; exact h3_scto,
          by rw [hc'_eq]; exact h3_e1, by rw [hc'_eq]; exact h3_e2,
          by rw [hc'_eq]; exact h_rx1, by rw [hc'_eq]; exact h_rx2,
          ⟨(fun h => by cases h), fun _ =>
            ⟨(fun h => by rw [hst] at h; cases h),
             (fun h => by rw [hst] at h; cases h),
             fun _ => ⟨rfl, by rw [hc'_eq], by rw [hc'_eq],
               by rw [hc'_eq]; simp [show r.reset = c.reset from h3_rst],
               by rw [hc'_eq], by rw [hc'_eq], by rw [hc'_eq], by rw [hc'_eq],
               by rw [hc'_eq], by rw [hc'_eq], by rw [hc'_eq],
               by rw [hc'_eq]; simp [show r.reports = c.reports from h3_rep],
               by rw [hc'_eq]; exact recvStorage.1,
               by rw [hc'_eq]; exact recvStorage.2, by rw [hc'_eq]⟩,
             fun _ _ h => absurd hst h⟩⟩⟩


/-- Execute the accepted ACK on the row produced by the SYN acknowledgment. -/
theorem accept_ack_after_syn_spec
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sackLen : U8) (ack : U64)
    (advancing : c.send.una.val < ack.val) (ackMax : ack.val ≤ c.send.max.val)
    (opened : c.state = .Established ∨ c.state = .FinWait1)
    (mask : ColdMaskSound c) (ring : RingWf lwB c.send_buffer)
    (board : TcpLayerSackInv.SackBoardInv lwE c)
    (issFloor : seq.CYCLE.val ≤ c.send.iss.val) (unaFloor : c.send.iss.val ≤ c.send.una.val)
    (maxLimit : c.send.max.val < seq.LIMIT.val) (recvLimit : c.recv.next.val < seq.LIMIT.val)
    (shift : c.agreed.send_shift.val ≤ 14) (congestionOk : CongestionWf c.congestion c.cc.cubic)
    (rttConfig : (RttProofs.config c.rtt_config).Valid) (rtt : (RttProofs.tcp c.rtt).Bounded)
    (flight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits) :
    ∃ step next, arrive.Conn.accept_ack iR iM eR eM c seg sack sackLen ack = ok (step, next) ∧
      (step = .Go → ColdMaskSound next ∧ next.recv = c.recv ∧ next.state ≠ .SynReceived) := by
  have inRange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val :=
    ⟨le_trans (Nat.sub_le _ _) (Nat.le_of_lt advancing), ackMax⟩
  have state : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := by
    rcases opened with established | waiting
    · exact Or.inl established
    · exact Or.inr (Or.inl waiting)
  have unaMax := (Nat.le_of_lt advancing).trans ackMax
  have unaLimit := unaMax.trans_lt maxLimit
  obtain ⟨step, next, run, frame, _⟩ := accept_ack_sync_detail_spec iR iM eR eM lwB lwE
    c seg sack sackLen ack inRange state mask ring board issFloor (unaFloor.trans_lt unaLimit)
    unaFloor unaMax (Nat.le_of_lt maxLimit) unaLimit recvLimit shift congestionOk rttConfig rtt flight
  obtain ⟨nextMask, _, _, _, _, _, _, _, _, _, _, _, _, _, receiving,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, afterAck⟩ := frame
  let finAcked : Bool := match c.send.fin with
    | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
    | _ => false
  refine ⟨step, next, run, fun _ => ⟨nextMask, receiving, ?_⟩⟩
  cases done : finAcked with
  | false =>
    have same := (afterAck.1 done).2.1
    rw [same]
    rcases opened with established | waiting
    · rw [established]; nofun
    · rw [waiting]; nofun
  | true =>
    rcases opened with established | waiting
    · have same := ((afterAck.2 done).2.2.2 (by rw [established]; nofun)
        (by rw [established]; nofun) (by rw [established]; nofun)).2.1
      rw [same, established]
      nofun
    · have advanced := ((afterAck.2 done).1 waiting).2.1
      rw [advanced]
      nofun

/-- A full advancing ACK with an active hold retains the post-sample deadline
comparison through window bookkeeping and the final row transition. -/
theorem arrive_ack_with_full_held_deadline
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ack : U64)
    (hir : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val)
    (hcms : ColdMaskSound c)
    (hsend_buf : RingWf lwB c.send_buffer)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked c.send.una.val c.send.max.val)
    (hiss_lo : seq.CYCLE.val ≤ c.send.iss.val) (hiss_hi : c.send.iss.val < seq.LIMIT.val)
    (huna_ge : c.send.iss.val ≤ c.send.una.val) (huna_le_max : c.send.una.val ≤ c.send.max.val)
    (hmax_lim : c.send.max.val ≤ seq.LIMIT.val) (huna_lim : c.send.una.val < seq.LIMIT.val)
    (hrx_lim : c.recv.next.val < seq.LIMIT.val)
    (hsh : c.agreed.send_shift.val ≤ 14)
    (hwf : CongestionWf c.congestion c.cc.cubic)
    (hvalid : (RttProofs.config c.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.rtt).Bounded)
    (hflight_usize : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits)
    (result : conn.Conn B E) (established : c.state = .Established)
    (synAcked : c.send.iss.val < c.send.una.val)
    (advancing : c.send.una.val < ack.val) (full : ack = c.send.max)
    (lifted : seq.lift_seq c.send.una seg.ack = ok ack)
    (run : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (.Go, result))
    (hold : ((((match c.agreed.ecn with | .Off => false | .On => true) &&
      ((seg.flags &&& arrive.ECE) != 0#u8)) = false) ∧ c.ecn.timer_hold = true) ∨
      result.ecn.timer_hold = true) :
    (core.num.U64.saturating_add result.now (connRtoU64 result)).val ≤ result.timers.retransmit.val := by
  obtain ⟨low, lowRun, lowVal⟩ := seq_sub0_spec c.send.una c.send.max_window
  have inside : ((ack < low) || (ack > c.send.max)) = false := by
    have below : ¬ ack < low := by
      change ¬ ack.val < low.val
      omega
    have above : ¬ ack > c.send.max := by
      change ¬ c.send.max.val < ack.val
      omega
    simp [below, above]
  have notSynReceived : c.state ≠ .SynReceived := by rw [established]; intro h; cases h
  have notInitial : ¬ (c.send.una = c.send.iss ∧ c.send.una.val < ack.val) := by
    rintro ⟨same, _⟩
    rw [same] at synAcked
    exact Nat.lt_irrefl _ synAcked
  obtain ⟨wrapper, _⟩ := TcpLayerTopCloseArriveAckOfSynSpec.arrive_ack_with_accept_spec
    iR iM eR eM c seg sack sack_len ack low lifted lowRun inside notSynReceived
  obtain ⟨step, actual, accepted, _, _, _, _, _, _, _, _, _, deadline, _⟩ :=
    accept_ack_sync_detail_spec iR iM eR eM lwB lwE c seg sack sack_len ack hir
      (Or.inl established) hcms hsend_buf hsacked hiss_lo hiss_hi huna_ge huna_le_max
      hmax_lim huna_lim hrx_lim hsh hwf hvalid hbound hflight_usize
  have selected := run.symm.trans ((wrapper notInitial).trans accepted)
  obtain ⟨sameStep, sameRow⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj selected)
  subst sameStep sameRow
  exact deadline established advancing full hold


#print axioms arrive_ack_with_full_held_deadline

theorem arrive_ack_with_full_ece_deadline
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ack : U64)
    (hir : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val)
    (hcms : ColdMaskSound c)
    (hsend_buf : RingWf lwB c.send_buffer)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked c.send.una.val c.send.max.val)
    (hiss_lo : seq.CYCLE.val ≤ c.send.iss.val) (hiss_hi : c.send.iss.val < seq.LIMIT.val)
    (huna_ge : c.send.iss.val ≤ c.send.una.val) (huna_le_max : c.send.una.val ≤ c.send.max.val)
    (hmax_lim : c.send.max.val ≤ seq.LIMIT.val) (huna_lim : c.send.una.val < seq.LIMIT.val)
    (hrx_lim : c.recv.next.val < seq.LIMIT.val)
    (hsh : c.agreed.send_shift.val ≤ 14)
    (hwf : CongestionWf c.congestion c.cc.cubic)
    (hvalid : (RttProofs.config c.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.rtt).Bounded)
    (hflight_usize : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits)
    (result : conn.Conn B E) (established : c.state = .Established)
    (synAcked : c.send.iss.val < c.send.una.val)
    (advancing : c.send.una.val < ack.val) (full : ack = c.send.max)
    (lifted : seq.lift_seq c.send.una seg.ack = ok ack)
    (run : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (.Go, result))
    (_ece : ((match c.agreed.ecn with | .Off => false | .On => true) &&
      ((seg.flags &&& arrive.ECE) != 0#u8)) = true)
    (hold : result.ecn.timer_hold = true) :
    (core.num.U64.saturating_add result.now (connRtoU64 result)).val ≤ result.timers.retransmit.val :=
  arrive_ack_with_full_held_deadline iR iM eR eM lwB lwE c seg sack sack_len ack hir
    hcms hsend_buf hsacked hiss_lo hiss_hi huna_ge huna_le_max hmax_lim huna_lim hrx_lim hsh hwf
    hvalid hbound hflight_usize result established synAcked advancing full lifted run (Or.inr hold)

#print axioms arrive_ack_with_full_ece_deadline

/-- The accepted ACK that advances SND.UNA on an ESTABLISHED row: what `accept_ack` leaves in
the retransmission clocks (`AckAdvancingTimers`): SND.UNA's time, the probe time and the
outstanding time kept or set (cleared for the probe time), the retransmission timer off, at
least now plus the post-sample RTO, or the RFC 3168 hold timer kept on a full ACK without
ECN-Echo; the idle deadlines kept when idle is off; the TIME-WAIT reopen flag cleared. -/
theorem arrive_ack_with_advancing_timers
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ack : U64)
    (hcms : ColdMaskSound c)
    (hsend_buf : RingWf lwB c.send_buffer)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked c.send.una.val c.send.max.val)
    (hiss_lo : seq.CYCLE.val ≤ c.send.iss.val) (hiss_hi : c.send.iss.val < seq.LIMIT.val)
    (huna_ge : c.send.iss.val ≤ c.send.una.val) (huna_le_max : c.send.una.val ≤ c.send.max.val)
    (hmax_lim : c.send.max.val ≤ seq.LIMIT.val) (huna_lim : c.send.una.val < seq.LIMIT.val)
    (hrx_lim : c.recv.next.val < seq.LIMIT.val)
    (hsh : c.agreed.send_shift.val ≤ 14)
    (hwf : CongestionWf c.congestion c.cc.cubic)
    (hvalid : (RttProofs.config c.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.rtt).Bounded)
    (hflight_usize : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits)
    (result : conn.Conn B E) (established : c.state = .Established)
    (synAcked : c.send.iss.val < c.send.una.val)
    (advancing : c.send.una.val < ack.val) (hack_le : ack.val ≤ c.send.max.val)
    (lifted : seq.lift_seq c.send.una seg.ack = ok ack)
    (run : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (.Go, result)) :
    AckAdvancingTimers c result ack ((match c.agreed.ecn with | .Off => false | .On => true) &&
      ((seg.flags &&& arrive.ECE) != 0#u8)) := by
  have hir : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val :=
    ⟨by omega, hack_le⟩
  obtain ⟨low, lowRun, lowVal⟩ := seq_sub0_spec c.send.una c.send.max_window
  have inside : ((ack < low) || (ack > c.send.max)) = false := by
    have below : ¬ ack < low := by
      change ¬ ack.val < low.val
      omega
    have above : ¬ ack > c.send.max := by
      change ¬ c.send.max.val < ack.val
      omega
    simp [below, above]
  have notSynReceived : c.state ≠ .SynReceived := by rw [established]; intro h; cases h
  have notInitial : ¬ (c.send.una = c.send.iss ∧ c.send.una.val < ack.val) := by
    rintro ⟨same, _⟩
    rw [same] at synAcked
    exact Nat.lt_irrefl _ synAcked
  obtain ⟨wrapper, _⟩ := TcpLayerTopCloseArriveAckOfSynSpec.arrive_ack_with_accept_spec
    iR iM eR eM c seg sack sack_len ack low lifted lowRun inside notSynReceived
  obtain ⟨step, actual, accepted, _, _, _, _, _, _, _, _, _, _, timers, _⟩ :=
    accept_ack_sync_detail_spec iR iM eR eM lwB lwE c seg sack sack_len ack hir
      (Or.inl established) hcms hsend_buf hsacked hiss_lo hiss_hi huna_ge huna_le_max
      hmax_lim huna_lim hrx_lim hsh hwf hvalid hbound hflight_usize
  have selected := run.symm.trans ((wrapper notInitial).trans accepted)
  obtain ⟨sameStep, sameRow⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj selected)
  subst sameStep sameRow
  exact timers established advancing

#print axioms arrive_ack_with_advancing_timers

/-- **The Karn marker an advancing ACK does not cover stays active** (RFC 6298 section 3):
on a synchronized row with Timestamps off, `arrive_ack_with` answering `Go` for
an ACK below the timed segment's end leaves an active marker active. -/
theorem arrive_ack_with_karn_kept
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ack : U64)
    (hcms : ColdMaskSound c)
    (hsend_buf : RingWf lwB c.send_buffer)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked c.send.una.val c.send.max.val)
    (hiss_lo : seq.CYCLE.val ≤ c.send.iss.val) (hiss_hi : c.send.iss.val < seq.LIMIT.val)
    (huna_ge : c.send.iss.val ≤ c.send.una.val) (huna_le_max : c.send.una.val ≤ c.send.max.val)
    (hmax_lim : c.send.max.val ≤ seq.LIMIT.val) (huna_lim : c.send.una.val < seq.LIMIT.val)
    (hrx_lim : c.recv.next.val < seq.LIMIT.val)
    (hsh : c.agreed.send_shift.val ≤ 14)
    (hwf : CongestionWf c.congestion c.cc.cubic)
    (hvalid : (RttProofs.config c.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.rtt).Bounded)
    (hflight_usize : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits)
    (result : conn.Conn B E)
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (synAcked : c.send.iss.val < c.send.una.val)
    (advancing : c.send.una.val < ack.val) (hack_le : ack.val ≤ c.send.max.val)
    (lifted : seq.lift_seq c.send.una seg.ack = ok ack)
    (run : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (.Go, result)) :
    AckKarnKept c result ack := by
  have hir : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val :=
    ⟨by omega, hack_le⟩
  obtain ⟨low, lowRun, lowVal⟩ := seq_sub0_spec c.send.una c.send.max_window
  have inside : ((ack < low) || (ack > c.send.max)) = false := by
    have below : ¬ ack < low := by
      change ¬ ack.val < low.val
      omega
    have above : ¬ ack > c.send.max := by
      change ¬ c.send.max.val < ack.val
      omega
    simp [below, above]
  have notSynReceived : c.state ≠ .SynReceived := by
    rcases hstate with h | h | h | h | h | h <;> rw [h] <;> intro e <;> cases e
  have notInitial : ¬ (c.send.una = c.send.iss ∧ c.send.una.val < ack.val) := by
    rintro ⟨same, _⟩
    rw [same] at synAcked
    exact Nat.lt_irrefl _ synAcked
  obtain ⟨wrapper, _⟩ := TcpLayerTopCloseArriveAckOfSynSpec.arrive_ack_with_accept_spec
    iR iM eR eM c seg sack sack_len ack low lifted lowRun inside notSynReceived
  obtain ⟨step, actual, accepted, _, _, _, _, _, _, _, _, _, _, _, _, _, kept, _⟩ :=
    accept_ack_sync_detail_spec iR iM eR eM lwB lwE c seg sack sack_len ack hir
      hstate hcms hsend_buf hsacked hiss_lo hiss_hi huna_ge
      huna_le_max hmax_lim huna_lim hrx_lim hsh hwf hvalid hbound hflight_usize
  have selected := run.symm.trans ((wrapper notInitial).trans accepted)
  obtain ⟨sameStep, sameRow⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj selected)
  subst sameStep sameRow
  exact kept advancing

#print axioms arrive_ack_with_karn_kept

/-- **The Karn marker an ACK of our SYN does not cover stays** (RFC 6298 section 3): the
same as `arrive_ack_with_karn_kept` when SND.UNA = ISS, where `arrive_ack_with` first runs
`ack_of_syn`, which writes only the send window and the cold mask, and then `accept_ack`
(`TcpLayerTopCloseArriveAckOfSynSpec.arrive_ack_with_accept_spec`). -/
theorem arrive_ack_with_karn_kept_syn
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ack pos : U64)
    (hsend_buf : RingWf lwB c.send_buffer)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked c.send.una.val c.send.max.val)
    (hiss_lo : seq.CYCLE.val ≤ c.send.iss.val) (hiss_hi : c.send.iss.val < seq.LIMIT.val)
    (huna_ge : c.send.iss.val ≤ c.send.una.val) (huna_le_max : c.send.una.val ≤ c.send.max.val)
    (hmax_lim : c.send.max.val ≤ seq.LIMIT.val) (huna_lim : c.send.una.val < seq.LIMIT.val)
    (hrx_lim : c.recv.next.val < seq.LIMIT.val)
    (hsh : c.agreed.send_shift.val ≤ 14)
    (hwf : CongestionWf c.congestion c.cc.cubic)
    (hvalid : (RttProofs.config c.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.rtt).Bounded)
    (hflight_usize : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits)
    (result : conn.Conn B E)
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (synEdge : c.send.una = c.send.iss)
    (advancing : c.send.una.val < ack.val) (hack_le : ack.val ≤ c.send.max.val)
    (lifted : seq.lift_seq c.send.una seg.ack = ok ack)
    (hpos : seq.lift_seq c.recv.next seg.seq = ok pos)
    (run : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (.Go, result)) :
    AckKarnKept c result ack := by
  obtain ⟨low, lowRun, lowVal⟩ := seq_sub0_spec c.send.una c.send.max_window
  have inside : ((ack < low) || (ack > c.send.max)) = false := by
    have below : ¬ ack < low := by
      change ¬ ack.val < low.val
      omega
    have above : ¬ ack > c.send.max := by
      change ¬ c.send.max.val < ack.val
      omega
    simp [below, above]
  have notSynReceived : c.state ≠ .SynReceived := by
    rcases hstate with h | h | h | h | h | h <;> rw [h] <;> intro e <;> cases e
  obtain ⟨_, initial⟩ := TcpLayerTopCloseArriveAckOfSynSpec.arrive_ack_with_accept_spec
    iR iM eR eM c seg sack sack_len ack low lifted lowRun inside notSynReceived
  obtain ⟨wnd, hwnd, -⟩ :=
    TcpLayerTopCloseArriveAckOfSynSpec.window_shift_spec seg.window c.agreed.send_shift hsh
  obtain ⟨cm, -, -, hcms1, hrun⟩ := initial ⟨synEdge, advancing⟩ wnd pos hpos hwnd
  obtain ⟨step, actual, accepted, _, _, _, _, _, _, _, _, _, _, _, _, _, kept, _⟩ :=
    accept_ack_sync_detail_spec iR iM eR eM lwB lwE
      { c with incarnation.cold_mask := cm, incarnation.send := { c.incarnation.send with
        window := wnd, wl1 := pos, wl2 := ack,
        max_window := if wnd > c.incarnation.send.max_window then wnd
          else c.incarnation.send.max_window } }
      seg sack sack_len ack ⟨Nat.le_trans (Nat.sub_le _ _) (Nat.le_of_lt advancing), hack_le⟩
      hstate hcms1 hsend_buf hsacked hiss_lo hiss_hi huna_ge
      huna_le_max hmax_lim huna_lim hrx_lim hsh hwf hvalid hbound hflight_usize
  have selected := run.symm.trans (hrun.trans accepted)
  obtain ⟨sameStep, sameRow⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj selected)
  subst sameStep sameRow
  exact kept advancing

#print axioms arrive_ack_with_karn_kept_syn



theorem accept_ack_sync_retransmit_spec
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ack : U64)
    (hir : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val)
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
              c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hcms : ColdMaskSound c)
    (hsend_buf : RingWf lwB c.send_buffer)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked c.send.una.val c.send.max.val)
    (hiss_lo : seq.CYCLE.val ≤ c.send.iss.val) (hiss_hi : c.send.iss.val < seq.LIMIT.val)
    (huna_ge : c.send.iss.val ≤ c.send.una.val) (huna_le_max : c.send.una.val ≤ c.send.max.val)
    (hmax_lim : c.send.max.val ≤ seq.LIMIT.val) (huna_lim : c.send.una.val < seq.LIMIT.val)
    (hrx_lim : c.recv.next.val < seq.LIMIT.val)
    (hsh : c.agreed.send_shift.val ≤ 14)
    (hwf : CongestionWf c.congestion c.cc.cubic)
    (hvalid : (RttProofs.config c.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.rtt).Bounded)
    (hflight_usize : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits) :
    ∃ (step : arrive.Step) (c' : conn.Conn B E),
      arrive.Conn.accept_ack iR iM eR eM c seg sack sack_len ack = ok (step, c') ∧
      -- Core invariants and exact post-`after_ack` transitions
      (ColdMaskSound c' ∧
        (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
          (match c'.state with | .Closed => 0 | _ => (c.cold_mask.val &&& conn.COLD_DEFERRED.val)) ∧
        CongestionWf c'.congestion c'.cc.cubic ∧
        (RttProofs.tcp c'.rtt).Bounded ∧ c'.rtt_config = c.rtt_config ∧
        RingWf lwB c'.send_buffer ∧
        (lwB.view c'.send_buffer.storage).length = (lwB.view c.send_buffer.storage).length ∧
        TcpLayerSackInv.RunsInv lwE c'.sacked c'.send.una.val c'.send.max.val ∧
        (lwE.view c'.sacked.rows).length = (lwE.view c.sacked.rows).length ∧
        c'.send.iss = c.send.iss ∧
        c'.send.una = (if c.send.una.val < ack.val then ack else c.send.una) ∧
        c'.send.max = c.send.max ∧
        c'.send.next = (if c.send.una.val < ack.val then
          (if c.send.next < ack then ack else c.send.next) else c.send.next) ∧
        c'.send.max_window.val = max c.send.max_window.val (seg.window.val * 2 ^ c.agreed.send_shift.val) ∧
        c'.recv = c.recv ∧
        c'.now = c.now ∧ c'.ends = c.ends ∧ c'.agreed = c.agreed ∧
        c'.tx_base_sum = c.tx_base_sum ∧ c'.tx_max_len = c.tx_max_len ∧
        c'.nagle = c.nagle ∧ c'.idle = c.idle ∧ c'.ts_recent = c.ts_recent ∧
        c'.last_ack_sent = c.last_ack_sent ∧ c'.last_send = c.last_send ∧
        c'.ack_delay_ms = c.ack_delay_ms ∧ c'.opened = c.opened ∧ c'.isn = c.isn ∧
        c'.probes_unanswered = c.probes_unanswered ∧ c'.bound = c.bound ∧ c'.reset = c.reset ∧
        c'.keep_alive_ms = c.keep_alive_ms ∧ c'.user_timeout_ms = c.user_timeout_ms ∧
        c'.last_heard = c.last_heard ∧ c'.keep_alive_from = c.keep_alive_from ∧
        c'.soft_error = c.soft_error ∧ c'.generation = c.generation ∧
        c'.tos = c.tos ∧ c'.hop_limit = c.hop_limit ∧ c'.challenge = c.challenge ∧
        c'.recv_cold = c.recv_cold ∧ c'.settings.algorithm = c.settings.algorithm ∧
        c'.offer_timestamps = c.offer_timestamps ∧
        c'.settings = c.settings ∧ c'.settings.r2_ms = c.settings.r2_ms ∧
        c'.retrans.r2_syn_ms = c.retrans.r2_syn_ms ∧
        c'.retrans.probe_seen = c.retrans.probe_seen ∧
        c'.retrans.negative_advice_owed = c.retrans.negative_advice_owed ∧
        c'.send_cold.urgent = c.send_cold.urgent ∧ c'.send_cold.path_mss = c.send_cold.path_mss ∧
        c'.send_cold.ts_bytes_at = c.send_cold.ts_bytes_at ∧
        c'.send_cold.ts_bytes = c.send_cold.ts_bytes ∧
        c'.send_cold.ts_offset = c.send_cold.ts_offset ∧
        c'.ecn.enabled = c.ecn.enabled ∧ c'.ecn.ece_owed = c.ecn.ece_owed ∧
        c'.has_rx_ack_window = true ∧ c'.last_rx_ack_window = seg.window ∧
        (let finAcked : Bool := match c.send.fin with
           | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
           | _ => false
         (finAcked = false →
           step = .Go ∧ c'.state = c.state ∧ c'.owes = c.owes ∧ c'.ack_owed = c.ack_owed ∧
           c'.reports = c.reports ∧ c'.send.fin = c.send.fin ∧ c'.keep_alive_owed = c.keep_alive_owed) ∧
         (finAcked = true →
           (c.state = .FinWait1 →
             step = .Go ∧ c'.state = .FinWait2 ∧ c'.changed = true ∧ c'.owes = c.owes ∧
             c'.ack_owed = c.ack_owed ∧ c'.reports = c.reports ∧ c'.send.fin = c.send.fin ∧
             c'.keep_alive_owed = c.keep_alive_owed) ∧
           (c.state = .Closing →
             step = .Go ∧ c'.state = .TimeWait ∧ c'.changed = true ∧ c'.owes = c.owes ∧
             c'.ack_owed = c.ack_owed ∧ c'.reports = c.reports ∧ c'.send.fin = c.send.fin ∧
             c'.keep_alive_owed = c.keep_alive_owed ∧
             c'.timers.retransmit = seq.FAR ∧ c'.timers.ack = seq.FAR ∧
             c'.timers.persist = seq.FAR ∧ c'.timers.idle = seq.FAR ∧
             c'.timers.time_wait.val = min (c.now.val + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
             c'.timers.wake = c'.timers.time_wait ∧
             c'.keep_alive_at = seq.FAR ∧ c'.user_timeout_at = seq.FAR ∧
             c'.incarnation.tw_at_far = decide (c.now.val + 2 * TcpProtoSpec.mslMs = seq.FAR.val)) ∧
           (c.state = .LastAck →
             step = .Drop ∧ c'.state = .Closed ∧ c'.changed = true ∧
             c'.owes = resetOwes c.reset ∧ c'.ack_owed = false ∧
             c'.timers = conn.Timers.NONE ∧ c'.send.fin = .None ∧
             c'.keep_alive_at = seq.FAR ∧ c'.user_timeout_at = seq.FAR ∧
             c'.keep_alive_owed = conn.KeepAlive.No ∧ c'.reopen = reopenStateNoneVal ∧
             c'.reports = { c.reports with close := .Normal, pending := true } ∧
             c'.recv_buffer = c.recv_buffer ∧ c'.early = c.early ∧ c'.tw_at_far = false) ∧
           (c.state ≠ .FinWait1 → c.state ≠ .Closing → c.state ≠ .LastAck →
             step = .Go ∧ c'.state = c.state ∧ c'.owes = c.owes ∧ c'.ack_owed = c.ack_owed ∧
             c'.reports = c.reports ∧ c'.send.fin = c.send.fin ∧ c'.keep_alive_owed = c.keep_alive_owed)))) ∧
      (c.send.una.val < ack.val → ack.val < c.send.max.val →
        c'.state ≠ .Closed → c'.state ≠ .TimeWait →
        AckRtoArmed c c') ∧
      (c'.timers.persist = c.timers.persist ∨ c'.timers.persist = seq.FAR) ∧
      -- In-range ACK: SND.WND, SND.WL1, SND.WL2 after `take_window` (taken from the
      -- segment when SND.UNA ≤ SEG.ACK and it is newer than the last update; else
      -- SND.WL1 and SND.WL2 unchanged and SND.WND shrunk by the octets acknowledged
      -- unless they already name this segment), and the send buffer after
      -- `advance_una_inner`.
      (
        (c.send.una.val ≤ ack.val →
          ∃ pos : U64, seq.lift_seq c.recv.next seg.seq = ok pos ∧
            ((TcpProtoSpec.lt32 (UInt32.ofNat c.send.wl1.val) (UInt32.ofNat pos.val) ||
              (decide (UInt32.ofNat c.send.wl1.val = UInt32.ofNat pos.val) &&
               TcpProtoSpec.le32 (UInt32.ofNat c.send.wl2.val) (UInt32.ofNat ack.val))) = true →
              c'.send.window.val = seg.window.val * 2 ^ c.agreed.send_shift.val ∧
              c'.send.wl1 = pos ∧ c'.send.wl2 = ack) ∧
            ((TcpProtoSpec.lt32 (UInt32.ofNat c.send.wl1.val) (UInt32.ofNat pos.val) ||
              (decide (UInt32.ofNat c.send.wl1.val = UInt32.ofNat pos.val) &&
               TcpProtoSpec.le32 (UInt32.ofNat c.send.wl2.val) (UInt32.ofNat ack.val))) = false →
              c'.send.window.val = (if c.send.wl1 = pos ∧ c.send.wl2 = ack then c.send.window.val
                else c.send.window.val - (ack.val - c.send.una.val)) ∧
              c'.send.wl1 = c.send.wl1 ∧ c'.send.wl2 = c.send.wl2)) ∧
        (ack.val < c.send.una.val →
          c'.send.window = c.send.window ∧ c'.send.wl1 = c.send.wl1 ∧ c'.send.wl2 = c.send.wl2) ∧
        (c.send.una.val < ack.val →
          c'.send_buffer.len.val = c.send_buffer.len.val -
            (min ack.val (match c.send.fin with
              | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
              max c.send.una.val (c.send.iss.val + 1)) ∧
          ∀ k, k < c'.send_buffer.len.val →
            ringByteAt lwB c'.send_buffer k = ringByteAt lwB c.send_buffer
              ((min ack.val (match c.send.fin with
                | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
                max c.send.una.val (c.send.iss.val + 1)) + k)) ∧
        (¬ c.send.una.val < ack.val → c'.send_buffer = c.send_buffer)) ∧
      c'.congestion.repair = c.congestion.repair := by
  obtain ⟨step, final, run, facts, armed, persist, _, _, window, _, _, _, _, _, _, _, _, _, repair, _⟩ :=
    accept_ack_sync_detail_spec iR iM eR eM lwB lwE c seg sack sack_len ack hir
      hstate hcms hsend_buf hsacked hiss_lo hiss_hi huna_ge huna_le_max hmax_lim
      huna_lim hrx_lim hsh hwf hvalid hbound hflight_usize
  exact ⟨step, final, run, facts, armed, persist, window, repair⟩

/-- The live ACK result records where a saturated held deadline was allocated. -/
theorem accept_ack_sync_hold_source
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ack : U64)
    (hir : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val)
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
              c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hcms : ColdMaskSound c)
    (hsend_buf : RingWf lwB c.send_buffer)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked c.send.una.val c.send.max.val)
    (hiss_lo : seq.CYCLE.val ≤ c.send.iss.val) (hiss_hi : c.send.iss.val < seq.LIMIT.val)
    (huna_ge : c.send.iss.val ≤ c.send.una.val) (huna_le_max : c.send.una.val ≤ c.send.max.val)
    (hmax_lim : c.send.max.val ≤ seq.LIMIT.val) (huna_lim : c.send.una.val < seq.LIMIT.val)
    (hrx_lim : c.recv.next.val < seq.LIMIT.val)
    (hsh : c.agreed.send_shift.val ≤ 14)
    (hwf : CongestionWf c.congestion c.cc.cubic)
    (hvalid : (RttProofs.config c.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.rtt).Bounded)
    (hflight_usize : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits) :
    ∃ (step : arrive.Step) (c' : conn.Conn B E),
      arrive.Conn.accept_ack iR iM eR eM c seg sack sack_len ack = ok (step, c') ∧
      (c.send.una.val < ack.val → c'.state ≠ .Closed → c'.state ≠ .TimeWait →
        AckHoldSource c c') := by
  obtain ⟨step, final, run, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hold, _⟩ :=
    accept_ack_sync_detail_spec iR iM eR eM lwB lwE c seg sack sack_len ack hir
      hstate hcms hsend_buf hsacked hiss_lo hiss_hi huna_ge huna_le_max hmax_lim
      huna_lim hrx_lim hsh hwf hvalid hbound hflight_usize
  exact ⟨step, final, run, fun _ => hold⟩

/-- The live ACK result records where a saturated held deadline was allocated,
for any in-range ACK (advancing or non-advancing). -/
theorem accept_ack_sync_hold_source_any
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ack : U64)
    (hir : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val)
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
              c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hcms : ColdMaskSound c)
    (hsend_buf : RingWf lwB c.send_buffer)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked c.send.una.val c.send.max.val)
    (hiss_lo : seq.CYCLE.val ≤ c.send.iss.val) (hiss_hi : c.send.iss.val < seq.LIMIT.val)
    (huna_ge : c.send.iss.val ≤ c.send.una.val) (huna_le_max : c.send.una.val ≤ c.send.max.val)
    (hmax_lim : c.send.max.val ≤ seq.LIMIT.val) (huna_lim : c.send.una.val < seq.LIMIT.val)
    (hrx_lim : c.recv.next.val < seq.LIMIT.val)
    (hsh : c.agreed.send_shift.val ≤ 14)
    (hwf : CongestionWf c.congestion c.cc.cubic)
    (hvalid : (RttProofs.config c.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.rtt).Bounded)
    (hflight_usize : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits) :
    ∃ (step : arrive.Step) (c' : conn.Conn B E),
      arrive.Conn.accept_ack iR iM eR eM c seg sack sack_len ack = ok (step, c') ∧
      (c'.state ≠ .Closed → c'.state ≠ .TimeWait → AckHoldSource c c') := by
  obtain ⟨step, final, run, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hold, _⟩ :=
    accept_ack_sync_detail_spec iR iM eR eM lwB lwE c seg sack sack_len ack hir
      hstate hcms hsend_buf hsacked hiss_lo hiss_hi huna_ge huna_le_max hmax_lim
      huna_lim hrx_lim hsh hwf hvalid hbound hflight_usize
  exact ⟨step, final, run, hold⟩

theorem accept_ack_sync_persist_spec
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ack : U64)
    (hir : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val)
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
              c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hcms : ColdMaskSound c)
    (hsend_buf : RingWf lwB c.send_buffer)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked c.send.una.val c.send.max.val)
    (hiss_lo : seq.CYCLE.val ≤ c.send.iss.val) (hiss_hi : c.send.iss.val < seq.LIMIT.val)
    (huna_ge : c.send.iss.val ≤ c.send.una.val) (huna_le_max : c.send.una.val ≤ c.send.max.val)
    (hmax_lim : c.send.max.val ≤ seq.LIMIT.val) (huna_lim : c.send.una.val < seq.LIMIT.val)
    (hrx_lim : c.recv.next.val < seq.LIMIT.val)
    (hsh : c.agreed.send_shift.val ≤ 14)
    (hwf : CongestionWf c.congestion c.cc.cubic)
    (hvalid : (RttProofs.config c.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.rtt).Bounded)
    (hflight_usize : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits) :
    ∃ (step : arrive.Step) (c' : conn.Conn B E),
      arrive.Conn.accept_ack iR iM eR eM c seg sack sack_len ack = ok (step, c') ∧
      -- Core invariants and exact post-`after_ack` transitions
      (ColdMaskSound c' ∧
        (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
          (match c'.state with | .Closed => 0 | _ => (c.cold_mask.val &&& conn.COLD_DEFERRED.val)) ∧
        CongestionWf c'.congestion c'.cc.cubic ∧
        (RttProofs.tcp c'.rtt).Bounded ∧ c'.rtt_config = c.rtt_config ∧
        RingWf lwB c'.send_buffer ∧
        (lwB.view c'.send_buffer.storage).length = (lwB.view c.send_buffer.storage).length ∧
        TcpLayerSackInv.RunsInv lwE c'.sacked c'.send.una.val c'.send.max.val ∧
        (lwE.view c'.sacked.rows).length = (lwE.view c.sacked.rows).length ∧
        c'.send.iss = c.send.iss ∧
        c'.send.una = (if c.send.una.val < ack.val then ack else c.send.una) ∧
        c'.send.max = c.send.max ∧
        c'.send.next = (if c.send.una.val < ack.val then
          (if c.send.next < ack then ack else c.send.next) else c.send.next) ∧
        c'.send.max_window.val = max c.send.max_window.val (seg.window.val * 2 ^ c.agreed.send_shift.val) ∧
        c'.recv = c.recv ∧
        c'.now = c.now ∧ c'.ends = c.ends ∧ c'.agreed = c.agreed ∧
        c'.tx_base_sum = c.tx_base_sum ∧ c'.tx_max_len = c.tx_max_len ∧
        c'.nagle = c.nagle ∧ c'.idle = c.idle ∧ c'.ts_recent = c.ts_recent ∧
        c'.last_ack_sent = c.last_ack_sent ∧ c'.last_send = c.last_send ∧
        c'.ack_delay_ms = c.ack_delay_ms ∧ c'.opened = c.opened ∧ c'.isn = c.isn ∧
        c'.probes_unanswered = c.probes_unanswered ∧ c'.bound = c.bound ∧ c'.reset = c.reset ∧
        c'.keep_alive_ms = c.keep_alive_ms ∧ c'.user_timeout_ms = c.user_timeout_ms ∧
        c'.last_heard = c.last_heard ∧ c'.keep_alive_from = c.keep_alive_from ∧
        c'.soft_error = c.soft_error ∧ c'.generation = c.generation ∧
        c'.tos = c.tos ∧ c'.hop_limit = c.hop_limit ∧ c'.challenge = c.challenge ∧
        c'.recv_cold = c.recv_cold ∧ c'.settings.algorithm = c.settings.algorithm ∧
        c'.offer_timestamps = c.offer_timestamps ∧
        c'.settings = c.settings ∧ c'.settings.r2_ms = c.settings.r2_ms ∧
        c'.retrans.r2_syn_ms = c.retrans.r2_syn_ms ∧
        c'.retrans.probe_seen = c.retrans.probe_seen ∧
        c'.retrans.negative_advice_owed = c.retrans.negative_advice_owed ∧
        c'.send_cold.urgent = c.send_cold.urgent ∧ c'.send_cold.path_mss = c.send_cold.path_mss ∧
        c'.send_cold.ts_bytes_at = c.send_cold.ts_bytes_at ∧
        c'.send_cold.ts_bytes = c.send_cold.ts_bytes ∧
        c'.send_cold.ts_offset = c.send_cold.ts_offset ∧
        c'.ecn.enabled = c.ecn.enabled ∧ c'.ecn.ece_owed = c.ecn.ece_owed ∧
        c'.has_rx_ack_window = true ∧ c'.last_rx_ack_window = seg.window ∧
        (let finAcked : Bool := match c.send.fin with
           | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
           | _ => false
         (finAcked = false →
           step = .Go ∧ c'.state = c.state ∧ c'.owes = c.owes ∧ c'.ack_owed = c.ack_owed ∧
           c'.reports = c.reports ∧ c'.send.fin = c.send.fin ∧ c'.keep_alive_owed = c.keep_alive_owed) ∧
         (finAcked = true →
           (c.state = .FinWait1 →
             step = .Go ∧ c'.state = .FinWait2 ∧ c'.changed = true ∧ c'.owes = c.owes ∧
             c'.ack_owed = c.ack_owed ∧ c'.reports = c.reports ∧ c'.send.fin = c.send.fin ∧
             c'.keep_alive_owed = c.keep_alive_owed) ∧
           (c.state = .Closing →
             step = .Go ∧ c'.state = .TimeWait ∧ c'.changed = true ∧ c'.owes = c.owes ∧
             c'.ack_owed = c.ack_owed ∧ c'.reports = c.reports ∧ c'.send.fin = c.send.fin ∧
             c'.keep_alive_owed = c.keep_alive_owed ∧
             c'.timers.retransmit = seq.FAR ∧ c'.timers.ack = seq.FAR ∧
             c'.timers.persist = seq.FAR ∧ c'.timers.idle = seq.FAR ∧
             c'.timers.time_wait.val = min (c.now.val + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
             c'.timers.wake = c'.timers.time_wait ∧
             c'.keep_alive_at = seq.FAR ∧ c'.user_timeout_at = seq.FAR ∧
             c'.incarnation.tw_at_far = decide (c.now.val + 2 * TcpProtoSpec.mslMs = seq.FAR.val)) ∧
           (c.state = .LastAck →
             step = .Drop ∧ c'.state = .Closed ∧ c'.changed = true ∧
             c'.owes = resetOwes c.reset ∧ c'.ack_owed = false ∧
             c'.timers = conn.Timers.NONE ∧ c'.send.fin = .None ∧
             c'.keep_alive_at = seq.FAR ∧ c'.user_timeout_at = seq.FAR ∧
             c'.keep_alive_owed = conn.KeepAlive.No ∧ c'.reopen = reopenStateNoneVal ∧
             c'.reports = { c.reports with close := .Normal, pending := true } ∧
             c'.recv_buffer = c.recv_buffer ∧ c'.early = c.early ∧ c'.tw_at_far = false) ∧
           (c.state ≠ .FinWait1 → c.state ≠ .Closing → c.state ≠ .LastAck →
             step = .Go ∧ c'.state = c.state ∧ c'.owes = c.owes ∧ c'.ack_owed = c.ack_owed ∧
             c'.reports = c.reports ∧ c'.send.fin = c.send.fin ∧ c'.keep_alive_owed = c.keep_alive_owed)))) ∧
      (c'.timers.persist = c.timers.persist ∨ c'.timers.persist = seq.FAR) ∧
      -- In-range ACK: SND.WND, SND.WL1, SND.WL2 after `update_window` (taken from the
      -- segment when SND.UNA ≤ SEG.ACK and it is newer than the last update, else
      -- unchanged), and the send buffer after `advance_una_inner`.
      (
        (c.send.una.val ≤ ack.val →
          ∃ pos : U64, seq.lift_seq c.recv.next seg.seq = ok pos ∧
            ((TcpProtoSpec.lt32 (UInt32.ofNat c.send.wl1.val) (UInt32.ofNat pos.val) ||
              (decide (UInt32.ofNat c.send.wl1.val = UInt32.ofNat pos.val) &&
               TcpProtoSpec.le32 (UInt32.ofNat c.send.wl2.val) (UInt32.ofNat ack.val))) = true →
              c'.send.window.val = seg.window.val * 2 ^ c.agreed.send_shift.val ∧
              c'.send.wl1 = pos ∧ c'.send.wl2 = ack) ∧
            ((TcpProtoSpec.lt32 (UInt32.ofNat c.send.wl1.val) (UInt32.ofNat pos.val) ||
              (decide (UInt32.ofNat c.send.wl1.val = UInt32.ofNat pos.val) &&
               TcpProtoSpec.le32 (UInt32.ofNat c.send.wl2.val) (UInt32.ofNat ack.val))) = false →
              c'.send.window.val = (if c.send.wl1 = pos ∧ c.send.wl2 = ack then c.send.window.val
                else c.send.window.val - (ack.val - c.send.una.val)) ∧
              c'.send.wl1 = c.send.wl1 ∧ c'.send.wl2 = c.send.wl2)) ∧
        (ack.val < c.send.una.val →
          c'.send.window = c.send.window ∧ c'.send.wl1 = c.send.wl1 ∧ c'.send.wl2 = c.send.wl2) ∧
        (c.send.una.val < ack.val →
          c'.send_buffer.len.val = c.send_buffer.len.val -
            (min ack.val (match c.send.fin with
              | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
              max c.send.una.val (c.send.iss.val + 1)) ∧
          ∀ k, k < c'.send_buffer.len.val →
            ringByteAt lwB c'.send_buffer k = ringByteAt lwB c.send_buffer
              ((min ack.val (match c.send.fin with
                | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
                max c.send.una.val (c.send.iss.val + 1)) + k)) ∧
        (¬ c.send.una.val < ack.val → c'.send_buffer = c.send_buffer)) := by
  obtain ⟨step, final, run, facts, _, persist, window, _⟩ :=
    accept_ack_sync_retransmit_spec iR iM eR eM lwB lwE c seg sack sack_len ack hir
      hstate hcms hsend_buf hsacked hiss_lo hiss_hi huna_ge huna_le_max hmax_lim
      huna_lim hrx_lim hsh hwf hvalid hbound hflight_usize
  exact ⟨step, final, run, facts, persist, window⟩

/-- The ACK of our SYN on a synchronized row other than TIME-WAIT (SND.UNA = ISS < SEG.ACK, a
CLOSE in SYN-RECEIVED having moved the row on): `ack_of_syn` takes the window from the
segment (RFC 9293 section 3.10.7.4, SYN-RECEIVED), then `accept_ack` runs on that row. -/
private theorem arrive_ack_with_sync_take_spec
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8)
    (ack low : U64) (hack : seq.lift_seq c.send.una seg.ack = ok ack)
    (hlow : seq.sub0 c.send.una c.send.max_window = ok low)
    (hin : ((ack < low) || (ack > c.send.max)) = false)
    (hir : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val)
    (ht : c.send.una = c.send.iss ∧ c.send.una.val < ack.val)
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
              c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hsend_buf : RingWf lwB c.send_buffer)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked c.send.una.val c.send.max.val)
    (hiss_lo : seq.CYCLE.val ≤ c.send.iss.val) (hiss_hi : c.send.iss.val < seq.LIMIT.val)
    (huna_ge : c.send.iss.val ≤ c.send.una.val) (huna_le_max : c.send.una.val ≤ c.send.max.val)
    (hmax_lim : c.send.max.val ≤ seq.LIMIT.val) (huna_lim : c.send.una.val < seq.LIMIT.val)
    (hrx_lim : c.recv.next.val < seq.LIMIT.val)
    (hsh : c.agreed.send_shift.val ≤ 14)
    (hwf : CongestionWf c.congestion c.cc.cubic)
    (hvalid : (RttProofs.config c.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.rtt).Bounded)
    (hflight_usize : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits) :
    ∃ (step : arrive.Step) (c' : conn.Conn B E),
      arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (step, c') ∧
      (
        ColdMaskSound c' ∧
        (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
          (match c'.state with | .Closed => 0 | _ => (c.cold_mask.val &&& conn.COLD_DEFERRED.val)) ∧
        CongestionWf c'.congestion c'.cc.cubic ∧
        (RttProofs.tcp c'.rtt).Bounded ∧ c'.rtt_config = c.rtt_config ∧
        RingWf lwB c'.send_buffer ∧
        (lwB.view c'.send_buffer.storage).length = (lwB.view c.send_buffer.storage).length ∧
        TcpLayerSackInv.RunsInv lwE c'.sacked c'.send.una.val c'.send.max.val ∧
        (lwE.view c'.sacked.rows).length = (lwE.view c.sacked.rows).length ∧
        c'.send.iss = c.send.iss ∧
        c'.send.una = (if c.send.una.val < ack.val then ack else c.send.una) ∧
        c'.send.max = c.send.max ∧
        c'.send.next = (if c.send.una.val < ack.val then
          (if c.send.next < ack then ack else c.send.next) else c.send.next) ∧
        c'.send.max_window.val = max c.send.max_window.val (seg.window.val * 2 ^ c.agreed.send_shift.val) ∧
        c'.recv = c.recv ∧
        c'.now = c.now ∧ c'.ends = c.ends ∧ c'.agreed = c.agreed ∧
        c'.tx_base_sum = c.tx_base_sum ∧ c'.tx_max_len = c.tx_max_len ∧
        c'.nagle = c.nagle ∧ c'.idle = c.idle ∧ c'.ts_recent = c.ts_recent ∧
        c'.last_ack_sent = c.last_ack_sent ∧ c'.last_send = c.last_send ∧
        c'.ack_delay_ms = c.ack_delay_ms ∧ c'.opened = c.opened ∧ c'.isn = c.isn ∧
        c'.probes_unanswered = c.probes_unanswered ∧ c'.bound = c.bound ∧ c'.reset = c.reset ∧
        c'.keep_alive_ms = c.keep_alive_ms ∧ c'.user_timeout_ms = c.user_timeout_ms ∧
        c'.last_heard = c.last_heard ∧ c'.keep_alive_from = c.keep_alive_from ∧
        c'.soft_error = c.soft_error ∧ c'.generation = c.generation ∧
        c'.tos = c.tos ∧ c'.hop_limit = c.hop_limit ∧ c'.challenge = c.challenge ∧
        c'.recv_cold = c.recv_cold ∧ c'.settings.algorithm = c.settings.algorithm ∧
        c'.offer_timestamps = c.offer_timestamps ∧
        c'.settings = c.settings ∧ c'.settings.r2_ms = c.settings.r2_ms ∧
        c'.retrans.r2_syn_ms = c.retrans.r2_syn_ms ∧
        c'.retrans.probe_seen = c.retrans.probe_seen ∧
        c'.retrans.negative_advice_owed = c.retrans.negative_advice_owed ∧
        c'.send_cold.urgent = c.send_cold.urgent ∧ c'.send_cold.path_mss = c.send_cold.path_mss ∧
        c'.send_cold.ts_bytes_at = c.send_cold.ts_bytes_at ∧
        c'.send_cold.ts_bytes = c.send_cold.ts_bytes ∧
        c'.send_cold.ts_offset = c.send_cold.ts_offset ∧
        c'.ecn.enabled = c.ecn.enabled ∧ c'.ecn.ece_owed = c.ecn.ece_owed ∧
        c'.has_rx_ack_window = true ∧ c'.last_rx_ack_window = seg.window ∧
        (let finAcked : Bool := match c.send.fin with
           | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
           | _ => false
         (finAcked = false →
           step = .Go ∧ c'.state = c.state ∧ c'.owes = c.owes ∧ c'.ack_owed = c.ack_owed ∧
           c'.reports = c.reports ∧ c'.send.fin = c.send.fin ∧ c'.keep_alive_owed = c.keep_alive_owed) ∧
         (finAcked = true →
           (c.state = .FinWait1 →
             step = .Go ∧ c'.state = .FinWait2 ∧ c'.changed = true ∧ c'.owes = c.owes ∧
             c'.ack_owed = c.ack_owed ∧ c'.reports = c.reports ∧ c'.send.fin = c.send.fin ∧
             c'.keep_alive_owed = c.keep_alive_owed) ∧
           (c.state = .Closing →
             step = .Go ∧ c'.state = .TimeWait ∧ c'.changed = true ∧ c'.owes = c.owes ∧
             c'.ack_owed = c.ack_owed ∧ c'.reports = c.reports ∧ c'.send.fin = c.send.fin ∧
             c'.keep_alive_owed = c.keep_alive_owed ∧
             c'.timers.retransmit = seq.FAR ∧ c'.timers.ack = seq.FAR ∧
             c'.timers.persist = seq.FAR ∧ c'.timers.idle = seq.FAR ∧
             c'.timers.time_wait.val = min (c.now.val + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
             c'.timers.wake = c'.timers.time_wait ∧
             c'.keep_alive_at = seq.FAR ∧ c'.user_timeout_at = seq.FAR ∧
             c'.incarnation.tw_at_far = decide (c.now.val + 2 * TcpProtoSpec.mslMs = seq.FAR.val)) ∧
           (c.state = .LastAck →
             step = .Drop ∧ c'.state = .Closed ∧ c'.changed = true ∧
             c'.owes = resetOwes c.reset ∧ c'.ack_owed = false ∧
             c'.timers = conn.Timers.NONE ∧ c'.send.fin = .None ∧
             c'.keep_alive_at = seq.FAR ∧ c'.user_timeout_at = seq.FAR ∧
             c'.keep_alive_owed = conn.KeepAlive.No ∧ c'.reopen = reopenStateNoneVal ∧
             c'.reports = { c.reports with close := .Normal, pending := true } ∧
             c'.recv_buffer = c.recv_buffer ∧ c'.early = c.early ∧ c'.tw_at_far = false) ∧
           (c.state ≠ .FinWait1 → c.state ≠ .Closing → c.state ≠ .LastAck →
             step = .Go ∧ c'.state = c.state ∧ c'.owes = c.owes ∧ c'.ack_owed = c.ack_owed ∧
             c'.reports = c.reports ∧ c'.send.fin = c.send.fin ∧ c'.keep_alive_owed = c.keep_alive_owed)))) ∧
      (c.send.una.val < ack.val → ack.val < c.send.max.val →
        c'.state ≠ .Closed → c'.state ≠ .TimeWait →
        AckRtoArmed c c') ∧
      (c'.timers.persist = c.timers.persist ∨ c'.timers.persist = seq.FAR) ∧
      (c.state ≠ .Closing → c.state ≠ .LastAck → c'.timers.ack = c.timers.ack) ∧
      -- The TIME-WAIT timer and its far flag kept, and the wake time exact or the timers as
      -- they were, except where CLOSING and LAST-ACK set them above.
      (c.state ≠ .Closing → c.state ≠ .LastAck →
        c'.timers.time_wait = c.timers.time_wait ∧ c'.incarnation.tw_at_far = c.incarnation.tw_at_far ∧
        (c'.timers.wake.val = min c'.timers.retransmit.val
          (min c'.timers.ack.val (min c'.timers.time_wait.val
            (min c'.timers.persist.val c'.timers.idle.val))) ∨
         c'.timers = c.timers)) ∧
      -- In-range ACK: SND.WND, SND.WL1, SND.WL2 (taken from the segment when the ACK
      -- acknowledges our SYN, SND.UNA = ISS < SEG.ACK, as RFC 9293 section 3.10.7.4
      -- SYN-RECEIVED says, or when SND.UNA ≤ SEG.ACK and it is newer than the last
      -- update; else SND.WL1 and SND.WL2 unchanged and SND.WND shrunk by the octets
      -- acknowledged unless they already name this segment, as `take_window` does), and
      -- the send buffer after `advance_una_inner`.
      (
        (c.send.una.val ≤ ack.val →
          ∃ pos : U64, seq.lift_seq c.recv.next seg.seq = ok pos ∧
            ((c.send.una = c.send.iss ∧ c.send.una.val < ack.val) ∨
              (TcpProtoSpec.lt32 (UInt32.ofNat c.send.wl1.val) (UInt32.ofNat pos.val) ||
                (decide (UInt32.ofNat c.send.wl1.val = UInt32.ofNat pos.val) &&
                 TcpProtoSpec.le32 (UInt32.ofNat c.send.wl2.val) (UInt32.ofNat ack.val))) = true →
              c'.send.window.val = seg.window.val * 2 ^ c.agreed.send_shift.val ∧
              c'.send.wl1 = pos ∧ c'.send.wl2 = ack) ∧
            (¬ (c.send.una = c.send.iss ∧ c.send.una.val < ack.val) →
              (TcpProtoSpec.lt32 (UInt32.ofNat c.send.wl1.val) (UInt32.ofNat pos.val) ||
                (decide (UInt32.ofNat c.send.wl1.val = UInt32.ofNat pos.val) &&
                 TcpProtoSpec.le32 (UInt32.ofNat c.send.wl2.val) (UInt32.ofNat ack.val))) = false →
              c'.send.window.val = (if c.send.wl1 = pos ∧ c.send.wl2 = ack then c.send.window.val
                else c.send.window.val - (ack.val - c.send.una.val)) ∧
              c'.send.wl1 = c.send.wl1 ∧ c'.send.wl2 = c.send.wl2)) ∧
        (ack.val < c.send.una.val →
          c'.send.window = c.send.window ∧ c'.send.wl1 = c.send.wl1 ∧ c'.send.wl2 = c.send.wl2) ∧
        (c.send.una.val < ack.val →
          c'.send_buffer.len.val = c.send_buffer.len.val -
            (min ack.val (match c.send.fin with
              | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
              max c.send.una.val (c.send.iss.val + 1)) ∧
          ∀ k, k < c'.send_buffer.len.val →
            ringByteAt lwB c'.send_buffer k = ringByteAt lwB c.send_buffer
              ((min ack.val (match c.send.fin with
                | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
                max c.send.una.val (c.send.iss.val + 1)) + k)) ∧
        (¬ c.send.una.val < ack.val → c'.send_buffer = c.send_buffer)) ∧
      (c.state = .Established → c'.timers.persist = c.timers.persist) ∧
      AckProbeAnswer c c' ∧ c'.congestion.repair = c.congestion.repair ∧
      c'.congestion.mss = c.congestion.mss := by
  have hlim62 : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide
  have hns : c.state ≠ .SynReceived := by
    rcases hstate with h | h | h | h | h | h <;> rw [h] <;> intro e <;> cases e
  obtain ⟨-, ht_run⟩ :=
    TcpLayerTopCloseArriveAckOfSynSpec.arrive_ack_with_accept_spec iR iM eR eM c seg sack sack_len
      ack low hack hlow hin hns
  obtain ⟨pos, hpos, -⟩ := ok_of_spec (lift_seq_spec c.recv.next seg.seq (by omega))
  obtain ⟨wnd, hwnd, hwndv⟩ :=
    TcpLayerTopCloseArriveAckOfSynSpec.window_shift_spec seg.window c.agreed.send_shift hsh
  obtain ⟨cm, -, hdef1, hcms1, hrun⟩ := ht_run ht wnd pos hpos hwnd
  set mw : U64 := if wnd > c.send.max_window then wnd else c.send.max_window with hmw
  have hmwv : mw.val = max c.send.max_window.val wnd.val :=
    TcpLayerTopCloseArriveAckOfSynSpec.max_if_val wnd c.send.max_window
  have hir1 : c.send.una.val - mw.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    have := hir.1; omega
  have hmax_eq : max mw.val (seg.window.val * 2 ^ c.agreed.send_shift.val) =
      max c.send.max_window.val (seg.window.val * 2 ^ c.agreed.send_shift.val) := by
    omega
  have hnot_low : ¬ ack.val < c.send.una.val := Nat.lt_asymm ht.2
  have hnewer : (TcpProtoSpec.lt32 (UInt32.ofNat pos.val) (UInt32.ofNat pos.val) ||
      (decide (UInt32.ofNat pos.val = UInt32.ofNat pos.val) &&
       TcpProtoSpec.le32 (UInt32.ofNat ack.val) (UInt32.ofNat ack.val))) = true := by
    simp [TcpProtoSpec.le32]
  obtain ⟨step, c', hacc, hin', harmed, hpers, hAck, hTimeWait, hwin, _, _, _, _, _, hExactPersist,
      hProbe, _, _, repair, mss⟩ :=
    accept_ack_sync_detail_spec iR iM eR eM lwB lwE
    { c with incarnation.cold_mask := cm, incarnation.send := { c.send with window := wnd, wl1 := pos, wl2 := ack, max_window := mw } }
    seg sack sack_len ack hir1 hstate hcms1 hsend_buf hsacked hiss_lo hiss_hi huna_ge
    huna_le_max hmax_lim huna_lim hrx_lim hsh hwf hvalid hbound hflight_usize
  dsimp only at hin'
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, rest⟩ := hin'
  obtain ⟨hup, -, hbadv, hbkeep⟩ := hwin
  have a2' : (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (match c'.state with | .Closed => 0 | _ => (c.cold_mask.val &&& conn.COLD_DEFERRED.val)) := by
    rw [a2, hdef1]
  have a14' : c'.send.max_window.val =
      max c.send.max_window.val (seg.window.val * 2 ^ c.agreed.send_shift.val) := by
    rw [a14, hmax_eq]
  have hwin' : c.send.una.val ≤ ack.val →
      ∃ pos : U64, seq.lift_seq c.recv.next seg.seq = ok pos ∧
        ((c.send.una = c.send.iss ∧ c.send.una.val < ack.val) ∨
          (TcpProtoSpec.lt32 (UInt32.ofNat c.send.wl1.val) (UInt32.ofNat pos.val) ||
            (decide (UInt32.ofNat c.send.wl1.val = UInt32.ofNat pos.val) &&
             TcpProtoSpec.le32 (UInt32.ofNat c.send.wl2.val) (UInt32.ofNat ack.val))) = true →
          c'.send.window.val = seg.window.val * 2 ^ c.agreed.send_shift.val ∧
          c'.send.wl1 = pos ∧ c'.send.wl2 = ack) ∧
        (¬ (c.send.una = c.send.iss ∧ c.send.una.val < ack.val) →
          (TcpProtoSpec.lt32 (UInt32.ofNat c.send.wl1.val) (UInt32.ofNat pos.val) ||
            (decide (UInt32.ofNat c.send.wl1.val = UInt32.ofNat pos.val) &&
             TcpProtoSpec.le32 (UInt32.ofNat c.send.wl2.val) (UInt32.ofNat ack.val))) = false →
          c'.send.window.val = (if c.send.wl1 = pos ∧ c.send.wl2 = ack then c.send.window.val
            else c.send.window.val - (ack.val - c.send.una.val)) ∧
          c'.send.wl1 = c.send.wl1 ∧ c'.send.wl2 = c.send.wl2) := by
    intro hle
    obtain ⟨pos', hpos', hT, -⟩ := hup hle
    have hpp : pos' = pos := by
      rw [hpos] at hpos'
      exact (Result.ok_injective hpos').symm
    subst hpp
    obtain ⟨a, b, d⟩ := hT hnewer
    exact ⟨pos', hpos, fun _ => ⟨a, b, d⟩, fun hn => absurd ht hn⟩
  exact ⟨step, c', hrun.trans hacc,
    ⟨a1, a2', a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14', rest⟩, harmed, hpers, hAck, hTimeWait,
    ⟨hwin', fun hlt => absurd hlt hnot_low, hbadv, hbkeep⟩, hExactPersist, hProbe, repair, mss⟩

/-- Total 2H spec for `arrive.Conn.arrive_ack_with` on any non-`TimeWait`
synchronized state (`Established`, `FinWait1`, `FinWait2`, `CloseWait`,
`Closing`, `LastAck`). Returns the exact outcome (`Drop` out-of-range vs
in-range `after_ack`) and all preserved `SlotWf`/`RowsInv` invariants. -/
theorem arrive_ack_with_sync_total_detail_spec
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8)
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
              c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hcms : ColdMaskSound c)
    (hsend_buf : RingWf lwB c.send_buffer)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked c.send.una.val c.send.max.val)
    (hiss_lo : seq.CYCLE.val ≤ c.send.iss.val) (hiss_hi : c.send.iss.val < seq.LIMIT.val)
    (huna_ge : c.send.iss.val ≤ c.send.una.val) (huna_le_max : c.send.una.val ≤ c.send.max.val)
    (hmax_lim : c.send.max.val ≤ seq.LIMIT.val) (huna_lim : c.send.una.val < seq.LIMIT.val)
    (hrx_lim : c.recv.next.val < seq.LIMIT.val)
    (hsh : c.agreed.send_shift.val ≤ 14)
    (hwf : CongestionWf c.congestion c.cc.cubic)
    (hvalid : (RttProofs.config c.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.rtt).Bounded)
    (hflight_usize : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits) :
    ∃ (ack : U64) (step : arrive.Step) (c' : conn.Conn B E),
      arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (step, c') ∧
      seq.lift_seq c.send.una seg.ack = ok ack ∧
      -- Out-of-range ACK
      ((ack.val < c.send.una.val - c.send.max_window.val ∨ c.send.max.val < ack.val) →
        step = .Drop ∧ c' = { c with incarnation.ack_owed := true }) ∧
      -- In-range ACK: core invariants and exact post-`after_ack` transitions
      (c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val →
        ColdMaskSound c' ∧
        (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
          (match c'.state with | .Closed => 0 | _ => (c.cold_mask.val &&& conn.COLD_DEFERRED.val)) ∧
        CongestionWf c'.congestion c'.cc.cubic ∧
        (RttProofs.tcp c'.rtt).Bounded ∧ c'.rtt_config = c.rtt_config ∧
        RingWf lwB c'.send_buffer ∧
        (lwB.view c'.send_buffer.storage).length = (lwB.view c.send_buffer.storage).length ∧
        TcpLayerSackInv.RunsInv lwE c'.sacked c'.send.una.val c'.send.max.val ∧
        (lwE.view c'.sacked.rows).length = (lwE.view c.sacked.rows).length ∧
        c'.send.iss = c.send.iss ∧
        c'.send.una = (if c.send.una.val < ack.val then ack else c.send.una) ∧
        c'.send.max = c.send.max ∧
        c'.send.next = (if c.send.una.val < ack.val then
          (if c.send.next < ack then ack else c.send.next) else c.send.next) ∧
        c'.send.max_window.val = max c.send.max_window.val (seg.window.val * 2 ^ c.agreed.send_shift.val) ∧
        c'.recv = c.recv ∧
        c'.now = c.now ∧ c'.ends = c.ends ∧ c'.agreed = c.agreed ∧
        c'.tx_base_sum = c.tx_base_sum ∧ c'.tx_max_len = c.tx_max_len ∧
        c'.nagle = c.nagle ∧ c'.idle = c.idle ∧ c'.ts_recent = c.ts_recent ∧
        c'.last_ack_sent = c.last_ack_sent ∧ c'.last_send = c.last_send ∧
        c'.ack_delay_ms = c.ack_delay_ms ∧ c'.opened = c.opened ∧ c'.isn = c.isn ∧
        c'.probes_unanswered = c.probes_unanswered ∧ c'.bound = c.bound ∧ c'.reset = c.reset ∧
        c'.keep_alive_ms = c.keep_alive_ms ∧ c'.user_timeout_ms = c.user_timeout_ms ∧
        c'.last_heard = c.last_heard ∧ c'.keep_alive_from = c.keep_alive_from ∧
        c'.soft_error = c.soft_error ∧ c'.generation = c.generation ∧
        c'.tos = c.tos ∧ c'.hop_limit = c.hop_limit ∧ c'.challenge = c.challenge ∧
        c'.recv_cold = c.recv_cold ∧ c'.settings.algorithm = c.settings.algorithm ∧
        c'.offer_timestamps = c.offer_timestamps ∧
        c'.settings = c.settings ∧ c'.settings.r2_ms = c.settings.r2_ms ∧
        c'.retrans.r2_syn_ms = c.retrans.r2_syn_ms ∧
        c'.retrans.probe_seen = c.retrans.probe_seen ∧
        c'.retrans.negative_advice_owed = c.retrans.negative_advice_owed ∧
        c'.send_cold.urgent = c.send_cold.urgent ∧ c'.send_cold.path_mss = c.send_cold.path_mss ∧
        c'.send_cold.ts_bytes_at = c.send_cold.ts_bytes_at ∧
        c'.send_cold.ts_bytes = c.send_cold.ts_bytes ∧
        c'.send_cold.ts_offset = c.send_cold.ts_offset ∧
        c'.ecn.enabled = c.ecn.enabled ∧ c'.ecn.ece_owed = c.ecn.ece_owed ∧
        c'.has_rx_ack_window = true ∧ c'.last_rx_ack_window = seg.window ∧
        (let finAcked : Bool := match c.send.fin with
           | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
           | _ => false
         (finAcked = false →
           step = .Go ∧ c'.state = c.state ∧ c'.owes = c.owes ∧ c'.ack_owed = c.ack_owed ∧
           c'.reports = c.reports ∧ c'.send.fin = c.send.fin ∧ c'.keep_alive_owed = c.keep_alive_owed) ∧
         (finAcked = true →
           (c.state = .FinWait1 →
             step = .Go ∧ c'.state = .FinWait2 ∧ c'.changed = true ∧ c'.owes = c.owes ∧
             c'.ack_owed = c.ack_owed ∧ c'.reports = c.reports ∧ c'.send.fin = c.send.fin ∧
             c'.keep_alive_owed = c.keep_alive_owed) ∧
           (c.state = .Closing →
             step = .Go ∧ c'.state = .TimeWait ∧ c'.changed = true ∧ c'.owes = c.owes ∧
             c'.ack_owed = c.ack_owed ∧ c'.reports = c.reports ∧ c'.send.fin = c.send.fin ∧
             c'.keep_alive_owed = c.keep_alive_owed ∧
             c'.timers.retransmit = seq.FAR ∧ c'.timers.ack = seq.FAR ∧
             c'.timers.persist = seq.FAR ∧ c'.timers.idle = seq.FAR ∧
             c'.timers.time_wait.val = min (c.now.val + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
             c'.timers.wake = c'.timers.time_wait ∧
             c'.keep_alive_at = seq.FAR ∧ c'.user_timeout_at = seq.FAR ∧
             c'.incarnation.tw_at_far = decide (c.now.val + 2 * TcpProtoSpec.mslMs = seq.FAR.val)) ∧
           (c.state = .LastAck →
             step = .Drop ∧ c'.state = .Closed ∧ c'.changed = true ∧
             c'.owes = resetOwes c.reset ∧ c'.ack_owed = false ∧
             c'.timers = conn.Timers.NONE ∧ c'.send.fin = .None ∧
             c'.keep_alive_at = seq.FAR ∧ c'.user_timeout_at = seq.FAR ∧
             c'.keep_alive_owed = conn.KeepAlive.No ∧ c'.reopen = reopenStateNoneVal ∧
             c'.reports = { c.reports with close := .Normal, pending := true } ∧
             c'.recv_buffer = c.recv_buffer ∧ c'.early = c.early ∧ c'.tw_at_far = false) ∧
           (c.state ≠ .FinWait1 → c.state ≠ .Closing → c.state ≠ .LastAck →
             step = .Go ∧ c'.state = c.state ∧ c'.owes = c.owes ∧ c'.ack_owed = c.ack_owed ∧
             c'.reports = c.reports ∧ c'.send.fin = c.send.fin ∧ c'.keep_alive_owed = c.keep_alive_owed)))) ∧
      (c.send.una.val < ack.val → ack.val < c.send.max.val →
        c'.state ≠ .Closed → c'.state ≠ .TimeWait →
        AckRtoArmed c c') ∧
      (c'.timers.persist = c.timers.persist ∨ c'.timers.persist = seq.FAR) ∧
      (c.state ≠ .Closing → c.state ≠ .LastAck → c'.timers.ack = c.timers.ack) ∧
      -- The TIME-WAIT timer and its far flag kept, and the wake time exact or the timers as
      -- they were, except where CLOSING and LAST-ACK set them above.
      (c.state ≠ .Closing → c.state ≠ .LastAck →
        c'.timers.time_wait = c.timers.time_wait ∧ c'.incarnation.tw_at_far = c.incarnation.tw_at_far ∧
        (c'.timers.wake.val = min c'.timers.retransmit.val
          (min c'.timers.ack.val (min c'.timers.time_wait.val
            (min c'.timers.persist.val c'.timers.idle.val))) ∨
         c'.timers = c.timers)) ∧
      -- In-range ACK: SND.WND, SND.WL1, SND.WL2 (taken from the segment when the ACK
      -- acknowledges our SYN, SND.UNA = ISS < SEG.ACK, as RFC 9293 section 3.10.7.4
      -- SYN-RECEIVED says, or when SND.UNA ≤ SEG.ACK and it is newer than the last
      -- update; else unchanged), and the send buffer after `advance_una_inner`.
      (c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val →
        (c.send.una.val ≤ ack.val →
          ∃ pos : U64, seq.lift_seq c.recv.next seg.seq = ok pos ∧
            ((c.send.una = c.send.iss ∧ c.send.una.val < ack.val) ∨
              (TcpProtoSpec.lt32 (UInt32.ofNat c.send.wl1.val) (UInt32.ofNat pos.val) ||
                (decide (UInt32.ofNat c.send.wl1.val = UInt32.ofNat pos.val) &&
                 TcpProtoSpec.le32 (UInt32.ofNat c.send.wl2.val) (UInt32.ofNat ack.val))) = true →
              c'.send.window.val = seg.window.val * 2 ^ c.agreed.send_shift.val ∧
              c'.send.wl1 = pos ∧ c'.send.wl2 = ack) ∧
            (¬ (c.send.una = c.send.iss ∧ c.send.una.val < ack.val) →
              (TcpProtoSpec.lt32 (UInt32.ofNat c.send.wl1.val) (UInt32.ofNat pos.val) ||
                (decide (UInt32.ofNat c.send.wl1.val = UInt32.ofNat pos.val) &&
                 TcpProtoSpec.le32 (UInt32.ofNat c.send.wl2.val) (UInt32.ofNat ack.val))) = false →
              c'.send.window.val = (if c.send.wl1 = pos ∧ c.send.wl2 = ack then c.send.window.val
                else c.send.window.val - (ack.val - c.send.una.val)) ∧
              c'.send.wl1 = c.send.wl1 ∧ c'.send.wl2 = c.send.wl2)) ∧
        (ack.val < c.send.una.val →
          c'.send.window = c.send.window ∧ c'.send.wl1 = c.send.wl1 ∧ c'.send.wl2 = c.send.wl2) ∧
        (c.send.una.val < ack.val →
          c'.send_buffer.len.val = c.send_buffer.len.val -
            (min ack.val (match c.send.fin with
              | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
              max c.send.una.val (c.send.iss.val + 1)) ∧
          ∀ k, k < c'.send_buffer.len.val →
            ringByteAt lwB c'.send_buffer k = ringByteAt lwB c.send_buffer
              ((min ack.val (match c.send.fin with
                | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
                max c.send.una.val (c.send.iss.val + 1)) + k)) ∧
        (¬ c.send.una.val < ack.val → c'.send_buffer = c.send_buffer)) ∧
      -- In-range ACK that acknowledges nothing new (SEG.ACK ≤ SND.UNA), outside FIN-WAIT-1,
      -- CLOSING and LAST-ACK: the RTT state and the reopen state kept; the retransmission
      -- timer kept or armed by `handle_ece` (RFC 3168 section 6.1.2, cwnd at one segment) at
      -- now + RTO; SND.UNA's time and the outstanding time kept or set to now and the probe
      -- time kept or cleared by `zwp_acked`; the idle timer and its deadlines kept when idle
      -- is off and set by `arm_idle` when it is on.
      (c.state ≠ .FinWait1 → c.state ≠ .Closing → c.state ≠ .LastAck →
        c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val →
        ¬ c.send.una.val < ack.val →
        c'.rtt = c.rtt ∧ c'.reopen = c.reopen ∧
        (c'.send_cold.urgent = c.send_cold.urgent ∧
          c'.send_cold.urgent_active = c.send_cold.urgent_active) ∧
        ((c'.timers.retransmit = c.timers.retransmit ∨
           c'.timers.retransmit = core.num.U64.saturating_add c.now (connRtoU64 c)) ∧
          (c.timers.retransmit ≠ seq.FAR →
            c.timers.retransmit.val ≤ c'.timers.retransmit.val)) ∧
        (c'.retrans.una_since = c.retrans.una_since ∨ c'.retrans.una_since = c.now) ∧
        (c'.retrans.probe_since = c.retrans.probe_since ∨ c'.retrans.probe_since = seq.FAR) ∧
        (c'.outstanding_since = c.outstanding_since ∨ c'.outstanding_since = c.now) ∧
        (c.idle = .Off → c'.timers.idle = c.timers.idle ∧ c'.keep_alive_at = c.keep_alive_at ∧
          c'.user_timeout_at = c.user_timeout_at) ∧
        (c.idle = .On → c'.keep_alive_at = keepAliveVal c' ∧ c'.user_timeout_at = userTimeoutVal c' ∧
          c'.timers.idle.val = min (keepAliveVal c').val (userTimeoutVal c').val)) ∧
      (c.state ≠ .FinWait1 → c.state ≠ .Closing → c.state ≠ .LastAck →
        c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val →
        ¬ c.send.una.val < ack.val →
        ∃ (mw : U64) (before : conn.Conn B E),
          mw.val = max c.send.max_window.val (seg.window.val * 2 ^ c.agreed.send_shift.val) ∧
          (do
            let initialRow := { c with incarnation.send := { c.send with max_window := mw }, recovery_exit := none }
            let (prepared, _) ← if (sack_len > 0#u8) &&
                (match c.agreed.sack with | .Off => false | .On => true) then
              do
                let (found, next) ← arrive.Conn.ingest_sack_blocks iR iM eR eM initialRow sack sack_len
                  ((ack = c.send.una) && (c.congestion.duplicate_acks < 2#u64))
                ok (next, found)
              else ok (initialRow, false)
            if (match c.agreed.ecn with | .Off => false | .On => true) &&
                ((seg.flags &&& arrive.ECE) != 0#u8) then
              arrive.Conn.handle_ece iR iM eR eM prepared
              else ok prepared) = ok before ∧
          before.send.una = c.send.una ∧ before.send.max = c.send.max ∧
          before.send.iss = c.send.iss ∧
          before.karn = c.karn ∧ before.settings.algorithm = c.settings.algorithm ∧
          before.send_cold = { c.send_cold with ep_seg_sent := before.send_cold.ep_seg_sent } ∧
          EceAckFrame c.congestion before.congestion ∧
          AckDuplicateOutcome before c' seg ack
            ((match c.agreed.ecn with | .Off => false | .On => true) &&
              ((seg.flags &&& arrive.ECE) != 0#u8))) ∧
      (c.state = .Established → c.send.iss.val < c.send.una.val →
        c.send.una.val < ack.val → step = .Go → AckAdvancingKarn c c' ack ∧
          AckRttObservation iR iM eR eM c seg.stamps ack c'.rtt hvalid) ∧
      (c.state = .Established → c'.timers.persist = c.timers.persist) ∧
      c'.congestion.repair = c.congestion.repair := by
  have hlim62 : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide
  obtain ⟨ack, hack, _⟩ := ok_of_spec (lift_seq_spec c.send.una seg.ack (by omega))
  obtain ⟨low, hlow, hlowv⟩ := seq_sub0_spec c.send.una c.send.max_window
  by_cases hoor : (ack < low) || (ack > c.send.max)
  · have hoor_p : ack.val < c.send.una.val - c.send.max_window.val ∨ c.send.max.val < ack.val := by
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hoor
      rcases hoor with h | h
      · left; have : ack.val < low.val := h; omega
      · right; exact h
    refine ⟨ack, .Drop, { c with incarnation.ack_owed := true }, ?_, hack,
      fun _ => ⟨rfl, rfl⟩, (fun h => by omega), (by intro ha hb; omega), Or.inl rfl, (fun _ _ => rfl),
      (fun _ _ => ⟨rfl, rfl, Or.inr rfl⟩), (fun h => by omega),
      (fun _ _ _ h _ => by omega), (fun _ _ _ h _ => by omega), (fun _ _ _ go => by cases go), (fun _ => rfl), rfl⟩
    unfold arrive.Conn.arrive_ack_with
    rw [hack, bind_ok, hlow, bind_ok]
    simp only [hoor, ↓reduceIte]
  · have hir : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hoor
      have h1 : ¬ (ack.val < low.val) := hoor.1
      have h2 : ¬ (c.send.max.val < ack.val) := hoor.2
      omega
    have hnot_out : ¬ (ack.val < c.send.una.val - c.send.max_window.val ∨ c.send.max.val < ack.val) := by
      omega
    have hin : ((ack < low) || (ack > c.send.max)) = false := Bool.eq_false_iff.mpr hoor
    by_cases ht : c.send.una = c.send.iss ∧ c.send.una.val < ack.val
    · -- The ACK of our SYN: `ack_of_syn` takes the window, then `accept_ack`.
      obtain ⟨step, c', hrun, hbig, harmed, hpers, hAck, hTimeWait, hwin, hExactPersist, _, repair, _⟩ :=
        arrive_ack_with_sync_take_spec iR iM eR eM
        lwB lwE c seg sack sack_len ack low hack hlow hin hir ht hstate hsend_buf hsacked
        hiss_lo hiss_hi huna_ge huna_le_max hmax_lim huna_lim hrx_lim hsh hwf hvalid hbound
        hflight_usize
      exact ⟨ack, step, c', hrun, hack, (fun h => absurd h hnot_out), fun _ => hbig, harmed, hpers,
        hAck, hTimeWait, (fun _ => hwin),
        (fun _ _ _ _ e => absurd ht.2 e), (fun _ _ _ _ e => absurd ht.2 e),
        (fun _ data _ _ => by rw [ht.1] at data; exact (Nat.lt_irrefl _ data).elim), hExactPersist, repair⟩
    · -- Any other ACK: `accept_ack` on the row as it is.
      have hns : c.state ≠ .SynReceived := by
        rcases hstate with h | h | h | h | h | h <;> rw [h] <;> intro e <;> cases e
      obtain ⟨hnt_run, -⟩ :=
        TcpLayerTopCloseArriveAckOfSynSpec.arrive_ack_with_accept_spec iR iM eR eM c seg sack
          sack_len ack low hack hlow hin hns
      obtain ⟨step, c', hacc, hin', harmed, hpers, hAck, hTimeWait, hwin, hSame, hDuplicate, hKarn,
          _, _, hExactPersist, _, _, _, repair, _⟩ :=
        accept_ack_sync_detail_spec iR iM eR eM lwB lwE
        c seg sack sack_len ack hir hstate hcms hsend_buf hsacked hiss_lo hiss_hi huna_ge
        huna_le_max hmax_lim huna_lim hrx_lim hsh hwf hvalid hbound hflight_usize
      obtain ⟨hup, hlow', hbadv, hbkeep⟩ := hwin
      refine ⟨ack, step, c', (hnt_run ht).trans hacc, hack, (fun h => absurd h hnot_out),
        fun _ => hin', harmed, hpers, hAck, hTimeWait,
        (fun _ => ⟨fun hle => ?_, hlow', hbadv, hbkeep⟩),
        (fun a b d _ e => hSame a b d e), (fun a b d _ e => hDuplicate a b d e),
        (fun established data advancing _ => hKarn established data advancing), hExactPersist, repair⟩
      obtain ⟨pos, hpos, hT, hF⟩ := hup hle
      exact ⟨pos, hpos, fun h => hT (h.resolve_left ht), fun _ hf => hF hf⟩

/-- **The probe answer of `accept_ack`** (RFC 9293 section 3.8.6.1), on an in-range ACK of a
non-`TimeWait` synchronized row (the row `ack_of_syn` leaves from SYN-RECEIVED included): the
stage keeps `probe_answered` or sets it to `Yes` on a row that had seen a zero-window probe,
and with the send window zero after it on such a row the probes are answered. -/
theorem accept_ack_probe_answer_spec
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ack : U64)
    (hir : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val)
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
              c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hcms : ColdMaskSound c)
    (hsend_buf : RingWf lwB c.send_buffer)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked c.send.una.val c.send.max.val)
    (hiss_lo : seq.CYCLE.val ≤ c.send.iss.val) (hiss_hi : c.send.iss.val < seq.LIMIT.val)
    (huna_ge : c.send.iss.val ≤ c.send.una.val) (huna_le_max : c.send.una.val ≤ c.send.max.val)
    (hmax_lim : c.send.max.val ≤ seq.LIMIT.val) (huna_lim : c.send.una.val < seq.LIMIT.val)
    (hrx_lim : c.recv.next.val < seq.LIMIT.val)
    (hsh : c.agreed.send_shift.val ≤ 14)
    (hwf : CongestionWf c.congestion c.cc.cubic)
    (hvalid : (RttProofs.config c.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.rtt).Bounded)
    (hflight_usize : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits)
    {step : arrive.Step} {c' : conn.Conn B E}
    (hrun : arrive.Conn.accept_ack iR iM eR eM c seg sack sack_len ack = ok (step, c')) :
    AckProbeAnswer c c' := by
  obtain ⟨step', c'', hacc, _, _, _, _, _, _, _, _, _, _, _, _, hP, _⟩ :=
    accept_ack_sync_detail_spec iR iM eR eM lwB lwE
    c seg sack sack_len ack hir hstate hcms hsend_buf hsacked hiss_lo hiss_hi huna_ge
    huna_le_max hmax_lim huna_lim hrx_lim hsh hwf hvalid hbound hflight_usize
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj (hrun.symm.trans hacc))
  exact hP

#print axioms accept_ack_probe_answer_spec

/-- **The probe answer of `arrive_ack_with`** (RFC 9293 section 3.8.6.1). On any
non-`TimeWait` synchronized row, the ACK stage keeps `probe_answered` or sets it to `Yes`
(`zwp_acked`) on a row that had seen a zero-window probe; and when it goes on (`Go`, an
in-range ACK) with the send window zero after it on a row that had seen a probe, the probes
are answered. -/
theorem arrive_ack_with_probe_answer_spec
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8)
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
              c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hcms : ColdMaskSound c)
    (hsend_buf : RingWf lwB c.send_buffer)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked c.send.una.val c.send.max.val)
    (hiss_lo : seq.CYCLE.val ≤ c.send.iss.val) (hiss_hi : c.send.iss.val < seq.LIMIT.val)
    (huna_ge : c.send.iss.val ≤ c.send.una.val) (huna_le_max : c.send.una.val ≤ c.send.max.val)
    (hmax_lim : c.send.max.val ≤ seq.LIMIT.val) (huna_lim : c.send.una.val < seq.LIMIT.val)
    (hrx_lim : c.recv.next.val < seq.LIMIT.val)
    (hsh : c.agreed.send_shift.val ≤ 14)
    (hwf : CongestionWf c.congestion c.cc.cubic)
    (hvalid : (RttProofs.config c.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.rtt).Bounded)
    (hflight_usize : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits)
    {step : arrive.Step} {c' : conn.Conn B E}
    (hrun : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (step, c')) :
    (c'.probe_answered = c.probe_answered ∨
      (c'.probe_answered = conn.Answered.Yes ∧ c.retrans.probe_seen = true)) ∧
    (step = .Go → c'.send.iss.val < c'.send.una.val →
      c'.send.window = 0#u64 → c.retrans.probe_seen = true →
      c'.probe_answered = conn.Answered.Yes) ∧
    c'.congestion.mss = c.congestion.mss := by
  have hlim62 : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide
  obtain ⟨ack, hack, _⟩ := ok_of_spec (lift_seq_spec c.send.una seg.ack (by omega))
  obtain ⟨low, hlow, hlowv⟩ := seq_sub0_spec c.send.una c.send.max_window
  by_cases hoor : (ack < low) || (ack > c.send.max)
  · have hdrop : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len =
        ok (.Drop, { c with incarnation.ack_owed := true }) := by
      unfold arrive.Conn.arrive_ack_with
      rw [hack, bind_ok, hlow, bind_ok]
      simp only [hoor, ↓reduceIte]
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj (hrun.symm.trans hdrop))
    exact ⟨Or.inl rfl, (fun h => by cases h), rfl⟩
  · have hir : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hoor
      have h1 : ¬ (ack.val < low.val) := hoor.1
      have h2 : ¬ (c.send.max.val < ack.val) := hoor.2
      omega
    have hin : ((ack < low) || (ack > c.send.max)) = false := Bool.eq_false_iff.mpr hoor
    by_cases ht : c.send.una = c.send.iss ∧ c.send.una.val < ack.val
    · obtain ⟨step', c'', hrun', _, _, _, _, _, _, _, hP, _, hM⟩ := arrive_ack_with_sync_take_spec iR iM eR eM
        lwB lwE c seg sack sack_len ack low hack hlow hin hir ht hstate hsend_buf hsacked
        hiss_lo hiss_hi huna_ge huna_le_max hmax_lim huna_lim hrx_lim hsh hwf hvalid hbound
        hflight_usize
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj (hrun.symm.trans hrun'))
      exact ⟨hP.1, fun _ => hP.2, hM⟩
    · have hns : c.state ≠ .SynReceived := by
        rcases hstate with h | h | h | h | h | h <;> rw [h] <;> intro e <;> cases e
      obtain ⟨hnt_run, -⟩ :=
        TcpLayerTopCloseArriveAckOfSynSpec.arrive_ack_with_accept_spec iR iM eR eM c seg sack
          sack_len ack low hack hlow hin hns
      obtain ⟨step', c'', hacc, _, _, _, _, _, _, _, _, _, _, _, _, hP, _, _, _, hM⟩ :=
        accept_ack_sync_detail_spec iR iM eR eM lwB lwE
        c seg sack sack_len ack hir hstate hcms hsend_buf hsacked hiss_lo hiss_hi huna_ge
        huna_le_max hmax_lim huna_lim hrx_lim hsh hwf hvalid hbound hflight_usize
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj (hrun.symm.trans ((hnt_run ht).trans hacc)))
      exact ⟨hP.1, fun _ => hP.2, hM⟩

#print axioms arrive_ack_with_probe_answer_spec

theorem arrive_ack_with_sync_total_retransmit_spec
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8)
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
              c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hcms : ColdMaskSound c)
    (hsend_buf : RingWf lwB c.send_buffer)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked c.send.una.val c.send.max.val)
    (hiss_lo : seq.CYCLE.val ≤ c.send.iss.val) (hiss_hi : c.send.iss.val < seq.LIMIT.val)
    (huna_ge : c.send.iss.val ≤ c.send.una.val) (huna_le_max : c.send.una.val ≤ c.send.max.val)
    (hmax_lim : c.send.max.val ≤ seq.LIMIT.val) (huna_lim : c.send.una.val < seq.LIMIT.val)
    (hrx_lim : c.recv.next.val < seq.LIMIT.val)
    (hsh : c.agreed.send_shift.val ≤ 14)
    (hwf : CongestionWf c.congestion c.cc.cubic)
    (hvalid : (RttProofs.config c.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.rtt).Bounded)
    (hflight_usize : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits) :
    ∃ (ack : U64) (step : arrive.Step) (c' : conn.Conn B E),
      arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (step, c') ∧
      seq.lift_seq c.send.una seg.ack = ok ack ∧
      -- Out-of-range ACK
      ((ack.val < c.send.una.val - c.send.max_window.val ∨ c.send.max.val < ack.val) →
        step = .Drop ∧ c' = { c with incarnation.ack_owed := true }) ∧
      -- In-range ACK: core invariants and exact post-`after_ack` transitions
      (c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val →
        ColdMaskSound c' ∧
        (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
          (match c'.state with | .Closed => 0 | _ => (c.cold_mask.val &&& conn.COLD_DEFERRED.val)) ∧
        CongestionWf c'.congestion c'.cc.cubic ∧
        (RttProofs.tcp c'.rtt).Bounded ∧ c'.rtt_config = c.rtt_config ∧
        RingWf lwB c'.send_buffer ∧
        (lwB.view c'.send_buffer.storage).length = (lwB.view c.send_buffer.storage).length ∧
        TcpLayerSackInv.RunsInv lwE c'.sacked c'.send.una.val c'.send.max.val ∧
        (lwE.view c'.sacked.rows).length = (lwE.view c.sacked.rows).length ∧
        c'.send.iss = c.send.iss ∧
        c'.send.una = (if c.send.una.val < ack.val then ack else c.send.una) ∧
        c'.send.max = c.send.max ∧
        c'.send.next = (if c.send.una.val < ack.val then
          (if c.send.next < ack then ack else c.send.next) else c.send.next) ∧
        c'.send.max_window.val = max c.send.max_window.val (seg.window.val * 2 ^ c.agreed.send_shift.val) ∧
        c'.recv = c.recv ∧
        c'.now = c.now ∧ c'.ends = c.ends ∧ c'.agreed = c.agreed ∧
        c'.tx_base_sum = c.tx_base_sum ∧ c'.tx_max_len = c.tx_max_len ∧
        c'.nagle = c.nagle ∧ c'.idle = c.idle ∧ c'.ts_recent = c.ts_recent ∧
        c'.last_ack_sent = c.last_ack_sent ∧ c'.last_send = c.last_send ∧
        c'.ack_delay_ms = c.ack_delay_ms ∧ c'.opened = c.opened ∧ c'.isn = c.isn ∧
        c'.probes_unanswered = c.probes_unanswered ∧ c'.bound = c.bound ∧ c'.reset = c.reset ∧
        c'.keep_alive_ms = c.keep_alive_ms ∧ c'.user_timeout_ms = c.user_timeout_ms ∧
        c'.last_heard = c.last_heard ∧ c'.keep_alive_from = c.keep_alive_from ∧
        c'.soft_error = c.soft_error ∧ c'.generation = c.generation ∧
        c'.tos = c.tos ∧ c'.hop_limit = c.hop_limit ∧ c'.challenge = c.challenge ∧
        c'.recv_cold = c.recv_cold ∧ c'.settings.algorithm = c.settings.algorithm ∧
        c'.offer_timestamps = c.offer_timestamps ∧
        c'.settings = c.settings ∧ c'.settings.r2_ms = c.settings.r2_ms ∧
        c'.retrans.r2_syn_ms = c.retrans.r2_syn_ms ∧
        c'.retrans.probe_seen = c.retrans.probe_seen ∧
        c'.retrans.negative_advice_owed = c.retrans.negative_advice_owed ∧
        c'.send_cold.urgent = c.send_cold.urgent ∧ c'.send_cold.path_mss = c.send_cold.path_mss ∧
        c'.send_cold.ts_bytes_at = c.send_cold.ts_bytes_at ∧
        c'.send_cold.ts_bytes = c.send_cold.ts_bytes ∧
        c'.send_cold.ts_offset = c.send_cold.ts_offset ∧
        c'.ecn.enabled = c.ecn.enabled ∧ c'.ecn.ece_owed = c.ecn.ece_owed ∧
        c'.has_rx_ack_window = true ∧ c'.last_rx_ack_window = seg.window ∧
        (let finAcked : Bool := match c.send.fin with
           | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
           | _ => false
         (finAcked = false →
           step = .Go ∧ c'.state = c.state ∧ c'.owes = c.owes ∧ c'.ack_owed = c.ack_owed ∧
           c'.reports = c.reports ∧ c'.send.fin = c.send.fin ∧ c'.keep_alive_owed = c.keep_alive_owed) ∧
         (finAcked = true →
           (c.state = .FinWait1 →
             step = .Go ∧ c'.state = .FinWait2 ∧ c'.changed = true ∧ c'.owes = c.owes ∧
             c'.ack_owed = c.ack_owed ∧ c'.reports = c.reports ∧ c'.send.fin = c.send.fin ∧
             c'.keep_alive_owed = c.keep_alive_owed) ∧
           (c.state = .Closing →
             step = .Go ∧ c'.state = .TimeWait ∧ c'.changed = true ∧ c'.owes = c.owes ∧
             c'.ack_owed = c.ack_owed ∧ c'.reports = c.reports ∧ c'.send.fin = c.send.fin ∧
             c'.keep_alive_owed = c.keep_alive_owed ∧
             c'.timers.retransmit = seq.FAR ∧ c'.timers.ack = seq.FAR ∧
             c'.timers.persist = seq.FAR ∧ c'.timers.idle = seq.FAR ∧
             c'.timers.time_wait.val = min (c.now.val + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
             c'.timers.wake = c'.timers.time_wait ∧
             c'.keep_alive_at = seq.FAR ∧ c'.user_timeout_at = seq.FAR ∧
             c'.incarnation.tw_at_far = decide (c.now.val + 2 * TcpProtoSpec.mslMs = seq.FAR.val)) ∧
           (c.state = .LastAck →
             step = .Drop ∧ c'.state = .Closed ∧ c'.changed = true ∧
             c'.owes = resetOwes c.reset ∧ c'.ack_owed = false ∧
             c'.timers = conn.Timers.NONE ∧ c'.send.fin = .None ∧
             c'.keep_alive_at = seq.FAR ∧ c'.user_timeout_at = seq.FAR ∧
             c'.keep_alive_owed = conn.KeepAlive.No ∧ c'.reopen = reopenStateNoneVal ∧
             c'.reports = { c.reports with close := .Normal, pending := true } ∧
             c'.recv_buffer = c.recv_buffer ∧ c'.early = c.early ∧ c'.tw_at_far = false) ∧
           (c.state ≠ .FinWait1 → c.state ≠ .Closing → c.state ≠ .LastAck →
             step = .Go ∧ c'.state = c.state ∧ c'.owes = c.owes ∧ c'.ack_owed = c.ack_owed ∧
             c'.reports = c.reports ∧ c'.send.fin = c.send.fin ∧ c'.keep_alive_owed = c.keep_alive_owed)))) ∧
      (c.send.una.val < ack.val → ack.val < c.send.max.val →
        c'.state ≠ .Closed → c'.state ≠ .TimeWait →
        AckRtoArmed c c') ∧
      (c'.timers.persist = c.timers.persist ∨ c'.timers.persist = seq.FAR) ∧
      -- In-range ACK: SND.WND, SND.WL1, SND.WL2 (taken from the segment when the ACK
      -- acknowledges our SYN, SND.UNA = ISS < SEG.ACK, as RFC 9293 section 3.10.7.4
      -- SYN-RECEIVED says, or when SND.UNA ≤ SEG.ACK and it is newer than the last
      -- update; else unchanged), and the send buffer after `advance_una_inner`.
      (c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val →
        (c.send.una.val ≤ ack.val →
          ∃ pos : U64, seq.lift_seq c.recv.next seg.seq = ok pos ∧
            ((c.send.una = c.send.iss ∧ c.send.una.val < ack.val) ∨
              (TcpProtoSpec.lt32 (UInt32.ofNat c.send.wl1.val) (UInt32.ofNat pos.val) ||
                (decide (UInt32.ofNat c.send.wl1.val = UInt32.ofNat pos.val) &&
                 TcpProtoSpec.le32 (UInt32.ofNat c.send.wl2.val) (UInt32.ofNat ack.val))) = true →
              c'.send.window.val = seg.window.val * 2 ^ c.agreed.send_shift.val ∧
              c'.send.wl1 = pos ∧ c'.send.wl2 = ack) ∧
            (¬ (c.send.una = c.send.iss ∧ c.send.una.val < ack.val) →
              (TcpProtoSpec.lt32 (UInt32.ofNat c.send.wl1.val) (UInt32.ofNat pos.val) ||
                (decide (UInt32.ofNat c.send.wl1.val = UInt32.ofNat pos.val) &&
                 TcpProtoSpec.le32 (UInt32.ofNat c.send.wl2.val) (UInt32.ofNat ack.val))) = false →
              c'.send.window.val = (if c.send.wl1 = pos ∧ c.send.wl2 = ack then c.send.window.val
                else c.send.window.val - (ack.val - c.send.una.val)) ∧
              c'.send.wl1 = c.send.wl1 ∧ c'.send.wl2 = c.send.wl2)) ∧
        (ack.val < c.send.una.val →
          c'.send.window = c.send.window ∧ c'.send.wl1 = c.send.wl1 ∧ c'.send.wl2 = c.send.wl2) ∧
        (c.send.una.val < ack.val →
          c'.send_buffer.len.val = c.send_buffer.len.val -
            (min ack.val (match c.send.fin with
              | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
              max c.send.una.val (c.send.iss.val + 1)) ∧
          ∀ k, k < c'.send_buffer.len.val →
            ringByteAt lwB c'.send_buffer k = ringByteAt lwB c.send_buffer
              ((min ack.val (match c.send.fin with
                | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
                max c.send.una.val (c.send.iss.val + 1)) + k)) ∧
        (¬ c.send.una.val < ack.val → c'.send_buffer = c.send_buffer)) := by
  obtain ⟨ack, step, final, run, lifted, outside, inside, armed, persist, _, _, window, _, _⟩ :=
    arrive_ack_with_sync_total_detail_spec iR iM eR eM lwB lwE c seg sack sack_len
      hstate hcms hsend_buf hsacked hiss_lo hiss_hi huna_ge huna_le_max hmax_lim
      huna_lim hrx_lim hsh hwf hvalid hbound hflight_usize
  exact ⟨ack, step, final, run, lifted, outside, inside, armed, persist, window⟩

theorem arrive_ack_with_sync_total_persist_spec
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8)
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
              c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hcms : ColdMaskSound c)
    (hsend_buf : RingWf lwB c.send_buffer)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked c.send.una.val c.send.max.val)
    (hiss_lo : seq.CYCLE.val ≤ c.send.iss.val) (hiss_hi : c.send.iss.val < seq.LIMIT.val)
    (huna_ge : c.send.iss.val ≤ c.send.una.val) (huna_le_max : c.send.una.val ≤ c.send.max.val)
    (hmax_lim : c.send.max.val ≤ seq.LIMIT.val) (huna_lim : c.send.una.val < seq.LIMIT.val)
    (hrx_lim : c.recv.next.val < seq.LIMIT.val)
    (hsh : c.agreed.send_shift.val ≤ 14)
    (hwf : CongestionWf c.congestion c.cc.cubic)
    (hvalid : (RttProofs.config c.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.rtt).Bounded)
    (hflight_usize : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits) :
    ∃ (ack : U64) (step : arrive.Step) (c' : conn.Conn B E),
      arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (step, c') ∧
      seq.lift_seq c.send.una seg.ack = ok ack ∧
      -- Out-of-range ACK
      ((ack.val < c.send.una.val - c.send.max_window.val ∨ c.send.max.val < ack.val) →
        step = .Drop ∧ c' = { c with incarnation.ack_owed := true }) ∧
      -- In-range ACK: core invariants and exact post-`after_ack` transitions
      (c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val →
        ColdMaskSound c' ∧
        (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
          (match c'.state with | .Closed => 0 | _ => (c.cold_mask.val &&& conn.COLD_DEFERRED.val)) ∧
        CongestionWf c'.congestion c'.cc.cubic ∧
        (RttProofs.tcp c'.rtt).Bounded ∧ c'.rtt_config = c.rtt_config ∧
        RingWf lwB c'.send_buffer ∧
        (lwB.view c'.send_buffer.storage).length = (lwB.view c.send_buffer.storage).length ∧
        TcpLayerSackInv.RunsInv lwE c'.sacked c'.send.una.val c'.send.max.val ∧
        (lwE.view c'.sacked.rows).length = (lwE.view c.sacked.rows).length ∧
        c'.send.iss = c.send.iss ∧
        c'.send.una = (if c.send.una.val < ack.val then ack else c.send.una) ∧
        c'.send.max = c.send.max ∧
        c'.send.next = (if c.send.una.val < ack.val then
          (if c.send.next < ack then ack else c.send.next) else c.send.next) ∧
        c'.send.max_window.val = max c.send.max_window.val (seg.window.val * 2 ^ c.agreed.send_shift.val) ∧
        c'.recv = c.recv ∧
        c'.now = c.now ∧ c'.ends = c.ends ∧ c'.agreed = c.agreed ∧
        c'.tx_base_sum = c.tx_base_sum ∧ c'.tx_max_len = c.tx_max_len ∧
        c'.nagle = c.nagle ∧ c'.idle = c.idle ∧ c'.ts_recent = c.ts_recent ∧
        c'.last_ack_sent = c.last_ack_sent ∧ c'.last_send = c.last_send ∧
        c'.ack_delay_ms = c.ack_delay_ms ∧ c'.opened = c.opened ∧ c'.isn = c.isn ∧
        c'.probes_unanswered = c.probes_unanswered ∧ c'.bound = c.bound ∧ c'.reset = c.reset ∧
        c'.keep_alive_ms = c.keep_alive_ms ∧ c'.user_timeout_ms = c.user_timeout_ms ∧
        c'.last_heard = c.last_heard ∧ c'.keep_alive_from = c.keep_alive_from ∧
        c'.soft_error = c.soft_error ∧ c'.generation = c.generation ∧
        c'.tos = c.tos ∧ c'.hop_limit = c.hop_limit ∧ c'.challenge = c.challenge ∧
        c'.recv_cold = c.recv_cold ∧ c'.settings.algorithm = c.settings.algorithm ∧
        c'.offer_timestamps = c.offer_timestamps ∧
        c'.settings = c.settings ∧ c'.settings.r2_ms = c.settings.r2_ms ∧
        c'.retrans.r2_syn_ms = c.retrans.r2_syn_ms ∧
        c'.retrans.probe_seen = c.retrans.probe_seen ∧
        c'.retrans.negative_advice_owed = c.retrans.negative_advice_owed ∧
        c'.send_cold.urgent = c.send_cold.urgent ∧ c'.send_cold.path_mss = c.send_cold.path_mss ∧
        c'.send_cold.ts_bytes_at = c.send_cold.ts_bytes_at ∧
        c'.send_cold.ts_bytes = c.send_cold.ts_bytes ∧
        c'.send_cold.ts_offset = c.send_cold.ts_offset ∧
        c'.ecn.enabled = c.ecn.enabled ∧ c'.ecn.ece_owed = c.ecn.ece_owed ∧
        c'.has_rx_ack_window = true ∧ c'.last_rx_ack_window = seg.window ∧
        (let finAcked : Bool := match c.send.fin with
           | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
           | _ => false
         (finAcked = false →
           step = .Go ∧ c'.state = c.state ∧ c'.owes = c.owes ∧ c'.ack_owed = c.ack_owed ∧
           c'.reports = c.reports ∧ c'.send.fin = c.send.fin ∧ c'.keep_alive_owed = c.keep_alive_owed) ∧
         (finAcked = true →
           (c.state = .FinWait1 →
             step = .Go ∧ c'.state = .FinWait2 ∧ c'.changed = true ∧ c'.owes = c.owes ∧
             c'.ack_owed = c.ack_owed ∧ c'.reports = c.reports ∧ c'.send.fin = c.send.fin ∧
             c'.keep_alive_owed = c.keep_alive_owed) ∧
           (c.state = .Closing →
             step = .Go ∧ c'.state = .TimeWait ∧ c'.changed = true ∧ c'.owes = c.owes ∧
             c'.ack_owed = c.ack_owed ∧ c'.reports = c.reports ∧ c'.send.fin = c.send.fin ∧
             c'.keep_alive_owed = c.keep_alive_owed ∧
             c'.timers.retransmit = seq.FAR ∧ c'.timers.ack = seq.FAR ∧
             c'.timers.persist = seq.FAR ∧ c'.timers.idle = seq.FAR ∧
             c'.timers.time_wait.val = min (c.now.val + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
             c'.timers.wake = c'.timers.time_wait ∧
             c'.keep_alive_at = seq.FAR ∧ c'.user_timeout_at = seq.FAR ∧
             c'.incarnation.tw_at_far = decide (c.now.val + 2 * TcpProtoSpec.mslMs = seq.FAR.val)) ∧
           (c.state = .LastAck →
             step = .Drop ∧ c'.state = .Closed ∧ c'.changed = true ∧
             c'.owes = resetOwes c.reset ∧ c'.ack_owed = false ∧
             c'.timers = conn.Timers.NONE ∧ c'.send.fin = .None ∧
             c'.keep_alive_at = seq.FAR ∧ c'.user_timeout_at = seq.FAR ∧
             c'.keep_alive_owed = conn.KeepAlive.No ∧ c'.reopen = reopenStateNoneVal ∧
             c'.reports = { c.reports with close := .Normal, pending := true } ∧
             c'.recv_buffer = c.recv_buffer ∧ c'.early = c.early ∧ c'.tw_at_far = false) ∧
           (c.state ≠ .FinWait1 → c.state ≠ .Closing → c.state ≠ .LastAck →
             step = .Go ∧ c'.state = c.state ∧ c'.owes = c.owes ∧ c'.ack_owed = c.ack_owed ∧
             c'.reports = c.reports ∧ c'.send.fin = c.send.fin ∧ c'.keep_alive_owed = c.keep_alive_owed)))) ∧
      (c'.timers.persist = c.timers.persist ∨ c'.timers.persist = seq.FAR) ∧
      -- In-range ACK: SND.WND, SND.WL1, SND.WL2 (taken from the segment when the ACK
      -- acknowledges our SYN, SND.UNA = ISS < SEG.ACK, as RFC 9293 section 3.10.7.4
      -- SYN-RECEIVED says, or when SND.UNA ≤ SEG.ACK and it is newer than the last
      -- update; else SND.WL1 and SND.WL2 unchanged and SND.WND shrunk by the octets
      -- acknowledged unless they already name this segment, as `take_window` does), and
      -- the send buffer after `advance_una_inner`.
      (c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val →
        (c.send.una.val ≤ ack.val →
          ∃ pos : U64, seq.lift_seq c.recv.next seg.seq = ok pos ∧
            ((c.send.una = c.send.iss ∧ c.send.una.val < ack.val) ∨
              (TcpProtoSpec.lt32 (UInt32.ofNat c.send.wl1.val) (UInt32.ofNat pos.val) ||
                (decide (UInt32.ofNat c.send.wl1.val = UInt32.ofNat pos.val) &&
                 TcpProtoSpec.le32 (UInt32.ofNat c.send.wl2.val) (UInt32.ofNat ack.val))) = true →
              c'.send.window.val = seg.window.val * 2 ^ c.agreed.send_shift.val ∧
              c'.send.wl1 = pos ∧ c'.send.wl2 = ack) ∧
            (¬ (c.send.una = c.send.iss ∧ c.send.una.val < ack.val) →
              (TcpProtoSpec.lt32 (UInt32.ofNat c.send.wl1.val) (UInt32.ofNat pos.val) ||
                (decide (UInt32.ofNat c.send.wl1.val = UInt32.ofNat pos.val) &&
                 TcpProtoSpec.le32 (UInt32.ofNat c.send.wl2.val) (UInt32.ofNat ack.val))) = false →
              c'.send.window.val = (if c.send.wl1 = pos ∧ c.send.wl2 = ack then c.send.window.val
                else c.send.window.val - (ack.val - c.send.una.val)) ∧
              c'.send.wl1 = c.send.wl1 ∧ c'.send.wl2 = c.send.wl2)) ∧
        (ack.val < c.send.una.val →
          c'.send.window = c.send.window ∧ c'.send.wl1 = c.send.wl1 ∧ c'.send.wl2 = c.send.wl2) ∧
        (c.send.una.val < ack.val →
          c'.send_buffer.len.val = c.send_buffer.len.val -
            (min ack.val (match c.send.fin with
              | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
              max c.send.una.val (c.send.iss.val + 1)) ∧
          ∀ k, k < c'.send_buffer.len.val →
            ringByteAt lwB c'.send_buffer k = ringByteAt lwB c.send_buffer
              ((min ack.val (match c.send.fin with
                | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
                max c.send.una.val (c.send.iss.val + 1)) + k)) ∧
        (¬ c.send.una.val < ack.val → c'.send_buffer = c.send_buffer)) := by
  obtain ⟨ack, step, final, run, lifted, outside, inside, _, persist, window⟩ :=
    arrive_ack_with_sync_total_retransmit_spec iR iM eR eM lwB lwE c seg sack sack_len
      hstate hcms hsend_buf hsacked hiss_lo hiss_hi huna_ge huna_le_max hmax_lim
      huna_lim hrx_lim hsh hwf hvalid hbound hflight_usize
  exact ⟨ack, step, final, run, lifted, outside, inside, persist, window⟩

/-- The original total ACK contract, retaining its existing caller interface. -/
theorem arrive_ack_with_sync_total_spec
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8)
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
              c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hcms : ColdMaskSound c)
    (hsend_buf : RingWf lwB c.send_buffer)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked c.send.una.val c.send.max.val)
    (hiss_lo : seq.CYCLE.val ≤ c.send.iss.val) (hiss_hi : c.send.iss.val < seq.LIMIT.val)
    (huna_ge : c.send.iss.val ≤ c.send.una.val) (huna_le_max : c.send.una.val ≤ c.send.max.val)
    (hmax_lim : c.send.max.val ≤ seq.LIMIT.val) (huna_lim : c.send.una.val < seq.LIMIT.val)
    (hrx_lim : c.recv.next.val < seq.LIMIT.val)
    (hsh : c.agreed.send_shift.val ≤ 14)
    (hwf : CongestionWf c.congestion c.cc.cubic)
    (hvalid : (RttProofs.config c.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.rtt).Bounded)
    (hflight_usize : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits) :
    ∃ (ack : U64) (step : arrive.Step) (c' : conn.Conn B E),
      arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (step, c') ∧
      seq.lift_seq c.send.una seg.ack = ok ack ∧
      -- Out-of-range ACK
      ((ack.val < c.send.una.val - c.send.max_window.val ∨ c.send.max.val < ack.val) →
        step = .Drop ∧ c' = { c with incarnation.ack_owed := true }) ∧
      -- In-range ACK: core invariants and exact post-`after_ack` transitions
      (c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val →
        ColdMaskSound c' ∧
        (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
          (match c'.state with | .Closed => 0 | _ => (c.cold_mask.val &&& conn.COLD_DEFERRED.val)) ∧
        CongestionWf c'.congestion c'.cc.cubic ∧
        (RttProofs.tcp c'.rtt).Bounded ∧ c'.rtt_config = c.rtt_config ∧
        RingWf lwB c'.send_buffer ∧
        (lwB.view c'.send_buffer.storage).length = (lwB.view c.send_buffer.storage).length ∧
        TcpLayerSackInv.RunsInv lwE c'.sacked c'.send.una.val c'.send.max.val ∧
        (lwE.view c'.sacked.rows).length = (lwE.view c.sacked.rows).length ∧
        c'.send.iss = c.send.iss ∧
        c'.send.una = (if c.send.una.val < ack.val then ack else c.send.una) ∧
        c'.send.max = c.send.max ∧
        c'.send.next = (if c.send.una.val < ack.val then
          (if c.send.next < ack then ack else c.send.next) else c.send.next) ∧
        c'.send.max_window.val = max c.send.max_window.val (seg.window.val * 2 ^ c.agreed.send_shift.val) ∧
        c'.recv = c.recv ∧
        c'.now = c.now ∧ c'.ends = c.ends ∧ c'.agreed = c.agreed ∧
        c'.tx_base_sum = c.tx_base_sum ∧ c'.tx_max_len = c.tx_max_len ∧
        c'.nagle = c.nagle ∧ c'.idle = c.idle ∧ c'.ts_recent = c.ts_recent ∧
        c'.last_ack_sent = c.last_ack_sent ∧ c'.last_send = c.last_send ∧
        c'.ack_delay_ms = c.ack_delay_ms ∧ c'.opened = c.opened ∧ c'.isn = c.isn ∧
        c'.probes_unanswered = c.probes_unanswered ∧ c'.bound = c.bound ∧ c'.reset = c.reset ∧
        c'.keep_alive_ms = c.keep_alive_ms ∧ c'.user_timeout_ms = c.user_timeout_ms ∧
        c'.last_heard = c.last_heard ∧ c'.keep_alive_from = c.keep_alive_from ∧
        c'.soft_error = c.soft_error ∧ c'.generation = c.generation ∧
        c'.tos = c.tos ∧ c'.hop_limit = c.hop_limit ∧ c'.challenge = c.challenge ∧
        c'.recv_cold = c.recv_cold ∧ c'.settings.algorithm = c.settings.algorithm ∧
        c'.offer_timestamps = c.offer_timestamps ∧
        c'.settings = c.settings ∧ c'.settings.r2_ms = c.settings.r2_ms ∧
        c'.retrans.r2_syn_ms = c.retrans.r2_syn_ms ∧
        c'.retrans.probe_seen = c.retrans.probe_seen ∧
        c'.retrans.negative_advice_owed = c.retrans.negative_advice_owed ∧
        c'.send_cold.urgent = c.send_cold.urgent ∧ c'.send_cold.path_mss = c.send_cold.path_mss ∧
        c'.send_cold.ts_bytes_at = c.send_cold.ts_bytes_at ∧
        c'.send_cold.ts_bytes = c.send_cold.ts_bytes ∧
        c'.send_cold.ts_offset = c.send_cold.ts_offset ∧
        c'.ecn.enabled = c.ecn.enabled ∧ c'.ecn.ece_owed = c.ecn.ece_owed ∧
        c'.has_rx_ack_window = true ∧ c'.last_rx_ack_window = seg.window ∧
        (let finAcked : Bool := match c.send.fin with
           | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
           | _ => false
         (finAcked = false →
           step = .Go ∧ c'.state = c.state ∧ c'.owes = c.owes ∧ c'.ack_owed = c.ack_owed ∧
           c'.reports = c.reports ∧ c'.send.fin = c.send.fin ∧ c'.keep_alive_owed = c.keep_alive_owed) ∧
         (finAcked = true →
           (c.state = .FinWait1 →
             step = .Go ∧ c'.state = .FinWait2 ∧ c'.changed = true ∧ c'.owes = c.owes ∧
             c'.ack_owed = c.ack_owed ∧ c'.reports = c.reports ∧ c'.send.fin = c.send.fin ∧
             c'.keep_alive_owed = c.keep_alive_owed) ∧
           (c.state = .Closing →
             step = .Go ∧ c'.state = .TimeWait ∧ c'.changed = true ∧ c'.owes = c.owes ∧
             c'.ack_owed = c.ack_owed ∧ c'.reports = c.reports ∧ c'.send.fin = c.send.fin ∧
             c'.keep_alive_owed = c.keep_alive_owed ∧
             c'.timers.retransmit = seq.FAR ∧ c'.timers.ack = seq.FAR ∧
             c'.timers.persist = seq.FAR ∧ c'.timers.idle = seq.FAR ∧
             c'.timers.time_wait.val = min (c.now.val + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
             c'.timers.wake = c'.timers.time_wait ∧
             c'.keep_alive_at = seq.FAR ∧ c'.user_timeout_at = seq.FAR ∧
             c'.incarnation.tw_at_far = decide (c.now.val + 2 * TcpProtoSpec.mslMs = seq.FAR.val)) ∧
           (c.state = .LastAck →
             step = .Drop ∧ c'.state = .Closed ∧ c'.changed = true ∧
             c'.owes = resetOwes c.reset ∧ c'.ack_owed = false ∧
             c'.timers = conn.Timers.NONE ∧ c'.send.fin = .None ∧
             c'.keep_alive_at = seq.FAR ∧ c'.user_timeout_at = seq.FAR ∧
             c'.keep_alive_owed = conn.KeepAlive.No ∧ c'.reopen = reopenStateNoneVal ∧
             c'.reports = { c.reports with close := .Normal, pending := true } ∧
             c'.recv_buffer = c.recv_buffer ∧ c'.early = c.early ∧ c'.tw_at_far = false) ∧
           (c.state ≠ .FinWait1 → c.state ≠ .Closing → c.state ≠ .LastAck →
             step = .Go ∧ c'.state = c.state ∧ c'.owes = c.owes ∧ c'.ack_owed = c.ack_owed ∧
             c'.reports = c.reports ∧ c'.send.fin = c.send.fin ∧ c'.keep_alive_owed = c.keep_alive_owed)))) := by
  obtain ⟨ack, step, final, run, lifted, outside, inside, _⟩ :=
    arrive_ack_with_sync_total_persist_spec iR iM eR eM lwB lwE c seg sack sack_len
      hstate hcms hsend_buf hsacked hiss_lo hiss_hi huna_ge huna_le_max hmax_lim
      huna_lim hrx_lim hsh hwf hvalid hbound hflight_usize
  exact ⟨ack, step, final, run, lifted, outside, inside⟩

/-- **The ACK stage's row of `accept_ack`, in every state** (RFC 9293 section 3.10.7.4, fifth
check). On any non-`TimeWait` synchronized row (`Established`, `FinWait1`, `FinWait2`,
`CloseWait`, `Closing`, `LastAck`) and an ACK inside `[SND.UNA - MAX.SND.WND, SND.NXT]`, the row
`r` that `accept_ack` hands to `after_ack` keeps the state, the clock, `owes`, the ACK owed, the
reports, our FIN and the keep-alive state, and carries the ACK stage's timer facts that
`accept_ack_sync_detail_spec` states for ESTABLISHED only: the delayed-ACK and persist timers
kept, the TIME-WAIT timer and its far flag kept with the wake time exact or the timers as they
were, the same-ACK frame and the duplicate-ACK outcome, the Karn marker and the RTT
observation, the full-ACK hold deadline, and `AckAdvancingTimers`. `after_ack` leaves `r` as
it is when the ACK leaves our FIN unacknowledged (`finAcked = false`), in every state, and in
CLOSING with our FIN acknowledged moves it to TIME-WAIT, its timers off but the 2 MSL timer at
now + 2 MSL. -/
theorem accept_ack_stage_detail_spec
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ack : U64)
    (hir : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val)
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
              c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hcms : ColdMaskSound c)
    (hsend_buf : RingWf lwB c.send_buffer)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked c.send.una.val c.send.max.val)
    (hiss_lo : seq.CYCLE.val ≤ c.send.iss.val) (hiss_hi : c.send.iss.val < seq.LIMIT.val)
    (huna_ge : c.send.iss.val ≤ c.send.una.val) (_huna_le_max : c.send.una.val ≤ c.send.max.val)
    (hmax_lim : c.send.max.val ≤ seq.LIMIT.val) (huna_lim : c.send.una.val < seq.LIMIT.val)
    (hrx_lim : c.recv.next.val < seq.LIMIT.val)
    (hsh : c.agreed.send_shift.val ≤ 14)
    (hwf : CongestionWf c.congestion c.cc.cubic)
    (hvalid : (RttProofs.config c.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.rtt).Bounded)
    (hflight_usize : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits) :
    ∃ (step : arrive.Step) (c' r : conn.Conn B E),
      arrive.Conn.accept_ack iR iM eR eM c seg sack sack_len ack = ok (step, c') ∧
      r.state = c.state ∧ r.now = c.now ∧ r.owes = c.owes ∧ r.ack_owed = c.ack_owed ∧
      r.reports = c.reports ∧ r.send.fin = c.send.fin ∧ r.keep_alive_owed = c.keep_alive_owed ∧
      r.timers.ack = c.timers.ack ∧ r.timers.persist = c.timers.persist ∧
      (r.timers.time_wait = c.timers.time_wait ∧ r.incarnation.tw_at_far = c.incarnation.tw_at_far ∧
        (r.timers.wake.val = min r.timers.retransmit.val
          (min r.timers.ack.val (min r.timers.time_wait.val
            (min r.timers.persist.val r.timers.idle.val))) ∨
         r.timers = c.timers)) ∧
      (¬ c.send.una.val < ack.val →
        r.rtt = c.rtt ∧ r.reopen = c.reopen ∧
        (r.send_cold.urgent = c.send_cold.urgent ∧
          r.send_cold.urgent_active = c.send_cold.urgent_active) ∧
        ((r.timers.retransmit = c.timers.retransmit ∨
           r.timers.retransmit = core.num.U64.saturating_add c.now (connRtoU64 c)) ∧
          (c.timers.retransmit ≠ seq.FAR →
            c.timers.retransmit.val ≤ r.timers.retransmit.val)) ∧
        (r.retrans.una_since = c.retrans.una_since ∨ r.retrans.una_since = c.now) ∧
        (r.retrans.probe_since = c.retrans.probe_since ∨ r.retrans.probe_since = seq.FAR) ∧
        (r.outstanding_since = c.outstanding_since ∨ r.outstanding_since = c.now) ∧
        (c.idle = .Off → r.timers.idle = c.timers.idle ∧ r.keep_alive_at = c.keep_alive_at ∧
          r.user_timeout_at = c.user_timeout_at) ∧
        (c.idle = .On → r.keep_alive_at = keepAliveVal r ∧ r.user_timeout_at = userTimeoutVal r ∧
          r.timers.idle.val = min (keepAliveVal r).val (userTimeoutVal r).val)) ∧
      (¬ c.send.una.val < ack.val →
        ∃ (mw : U64) (before : conn.Conn B E),
          mw.val = max c.send.max_window.val (seg.window.val * 2 ^ c.agreed.send_shift.val) ∧
          (do
            let initialRow := { c with incarnation.send := { c.send with max_window := mw }, recovery_exit := none }
            let (prepared, _) ← if (sack_len > 0#u8) &&
                (match c.agreed.sack with | .Off => false | .On => true) then
              do
                let (found, next) ← arrive.Conn.ingest_sack_blocks iR iM eR eM initialRow sack sack_len
                  ((ack = c.send.una) && (c.congestion.duplicate_acks < 2#u64))
                ok (next, found)
              else ok (initialRow, false)
            if (match c.agreed.ecn with | .Off => false | .On => true) &&
                ((seg.flags &&& arrive.ECE) != 0#u8) then
              arrive.Conn.handle_ece iR iM eR eM prepared
              else ok prepared) = ok before ∧
          before.send.una = c.send.una ∧ before.send.max = c.send.max ∧
          before.send.iss = c.send.iss ∧
          before.karn = c.karn ∧ before.settings.algorithm = c.settings.algorithm ∧
          before.send_cold = { c.send_cold with ep_seg_sent := before.send_cold.ep_seg_sent } ∧
          EceAckFrame c.congestion before.congestion ∧
          AckDuplicateOutcome before r seg ack
            ((match c.agreed.ecn with | .Off => false | .On => true) &&
              ((seg.flags &&& arrive.ECE) != 0#u8))) ∧
      (c.send.iss.val < c.send.una.val → c.send.una.val < ack.val →
        AckAdvancingKarn c r ack ∧ AckRttObservation iR iM eR eM c seg.stamps ack r.rtt hvalid) ∧
      (c.send.una.val < ack.val → ack = c.send.max →
        ((((match c.agreed.ecn with | .Off => false | .On => true) &&
          ((seg.flags &&& arrive.ECE) != 0#u8)) = false ∧ c.ecn.timer_hold = true) ∨
          r.ecn.timer_hold = true) →
        (core.num.U64.saturating_add r.now (connRtoU64 r)).val ≤ r.timers.retransmit.val) ∧
      (c.send.una.val < ack.val →
        AckAdvancingTimers c r ack ((match c.agreed.ecn with | .Off => false | .On => true) &&
          ((seg.flags &&& arrive.ECE) != 0#u8))) ∧
      (let finAcked : Bool := match c.send.fin with
         | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
         | _ => false
       (finAcked = false → step = .Go ∧ c' = r) ∧
       (finAcked = true → c.state = .FinWait1 → step = .Go ∧
         (r.idle = .Off → c' = { r with incarnation.state := .FinWait2, changed := true }) ∧
         (r.idle = .On → ∃ idl w : U64,
           c' = { r with
             incarnation.state := .FinWait2, changed := true,
             incarnation.timers := { r.incarnation.timers with idle := idl, wake := w },
             incarnation.keep_alive_at := keepAliveVal { r with incarnation.state := .FinWait2 },
             incarnation.user_timeout_at := userTimeoutVal { r with incarnation.state := .FinWait2 } } ∧
           idl.val = min (keepAliveVal { r with incarnation.state := .FinWait2 }).val
             (userTimeoutVal { r with incarnation.state := .FinWait2 }).val ∧
           w.val = min r.incarnation.timers.retransmit.val
             (min r.incarnation.timers.ack.val (min r.incarnation.timers.time_wait.val
               (min r.incarnation.timers.persist.val idl.val))))) ∧
       (finAcked = true → c.state = .Closing → step = .Go ∧
         ∃ tm : conn.Timers,
           c' = { r with
             incarnation.state := .TimeWait, changed := true, incarnation.timers := tm,
             incarnation.keep_alive_at := seq.FAR, incarnation.user_timeout_at := seq.FAR,
             incarnation.tw_at_far := decide (r.now.val + 2 * TcpProtoSpec.mslMs = seq.FAR.val) } ∧
           tm.retransmit = seq.FAR ∧ tm.ack = seq.FAR ∧ tm.persist = seq.FAR ∧ tm.idle = seq.FAR ∧
           tm.time_wait.val = min (r.now.val + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
           tm.wake = tm.time_wait)) := by
  obtain ⟨step, c', r, facts, -⟩ := accept_ack_stage_core iR iM eR eM lwB lwE c seg sack sack_len ack
    hir hstate hcms hsend_buf hsacked hiss_lo hiss_hi huna_ge _huna_le_max hmax_lim huna_lim hrx_lim
    hsh hwf hvalid hbound hflight_usize
  exact ⟨step, c', r, facts⟩

#print axioms accept_ack_stage_detail_spec

/-- **The ACK stage's row through `arrive_ack_with`, in every state** (RFC 9293 section 3.10.7.4,
fifth check). For an in-range ACK on any non-`TimeWait` synchronized row, `arrive_ack_with` runs
`accept_ack` (after `ack_of_syn` when the ACK first acknowledges our SYN, which writes only the
send window and the cold mask), and its ACK-stage row `r` meets `accept_ack_stage_detail_spec`'s
facts against the row before the ACK: `after_ack` leaves it when our FIN stays unacknowledged
and moves a CLOSING row whose FIN it acknowledges to TIME-WAIT. -/
theorem arrive_ack_with_stage_detail_spec
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ack : U64)
    (lifted : seq.lift_seq c.send.una seg.ack = ok ack)
    (hir : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val)
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
              c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hcms : ColdMaskSound c)
    (hsend_buf : RingWf lwB c.send_buffer)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked c.send.una.val c.send.max.val)
    (hiss_lo : seq.CYCLE.val ≤ c.send.iss.val) (hiss_hi : c.send.iss.val < seq.LIMIT.val)
    (huna_ge : c.send.iss.val ≤ c.send.una.val) (huna_le_max : c.send.una.val ≤ c.send.max.val)
    (hmax_lim : c.send.max.val ≤ seq.LIMIT.val) (huna_lim : c.send.una.val < seq.LIMIT.val)
    (hrx_lim : c.recv.next.val < seq.LIMIT.val)
    (hsh : c.agreed.send_shift.val ≤ 14)
    (hwf : CongestionWf c.congestion c.cc.cubic)
    (hvalid : (RttProofs.config c.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.rtt).Bounded)
    (hflight_usize : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits) :
    ∃ (step : arrive.Step) (c' r : conn.Conn B E),
      arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (step, c') ∧
      r.state = c.state ∧ r.now = c.now ∧ r.owes = c.owes ∧ r.ack_owed = c.ack_owed ∧
      r.reports = c.reports ∧ r.send.fin = c.send.fin ∧ r.keep_alive_owed = c.keep_alive_owed ∧
      r.timers.ack = c.timers.ack ∧ r.timers.persist = c.timers.persist ∧
      (r.timers.time_wait = c.timers.time_wait ∧ r.incarnation.tw_at_far = c.incarnation.tw_at_far ∧
        (r.timers.wake.val = min r.timers.retransmit.val
          (min r.timers.ack.val (min r.timers.time_wait.val
            (min r.timers.persist.val r.timers.idle.val))) ∨
         r.timers = c.timers)) ∧
      (¬ c.send.una.val < ack.val →
        r.rtt = c.rtt ∧ r.reopen = c.reopen ∧
        (r.send_cold.urgent = c.send_cold.urgent ∧
          r.send_cold.urgent_active = c.send_cold.urgent_active) ∧
        ((r.timers.retransmit = c.timers.retransmit ∨
           r.timers.retransmit = core.num.U64.saturating_add c.now (connRtoU64 c)) ∧
          (c.timers.retransmit ≠ seq.FAR →
            c.timers.retransmit.val ≤ r.timers.retransmit.val)) ∧
        (r.retrans.una_since = c.retrans.una_since ∨ r.retrans.una_since = c.now) ∧
        (r.retrans.probe_since = c.retrans.probe_since ∨ r.retrans.probe_since = seq.FAR) ∧
        (r.outstanding_since = c.outstanding_since ∨ r.outstanding_since = c.now) ∧
        (c.idle = .Off → r.timers.idle = c.timers.idle ∧ r.keep_alive_at = c.keep_alive_at ∧
          r.user_timeout_at = c.user_timeout_at) ∧
        (c.idle = .On → r.keep_alive_at = keepAliveVal r ∧ r.user_timeout_at = userTimeoutVal r ∧
          r.timers.idle.val = min (keepAliveVal r).val (userTimeoutVal r).val)) ∧
      (¬ c.send.una.val < ack.val →
        ∃ (mw : U64) (before : conn.Conn B E),
          mw.val = max c.send.max_window.val (seg.window.val * 2 ^ c.agreed.send_shift.val) ∧
          (do
            let initialRow := { c with incarnation.send := { c.send with max_window := mw }, recovery_exit := none }
            let (prepared, _) ← if (sack_len > 0#u8) &&
                (match c.agreed.sack with | .Off => false | .On => true) then
              do
                let (found, next) ← arrive.Conn.ingest_sack_blocks iR iM eR eM initialRow sack sack_len
                  ((ack = c.send.una) && (c.congestion.duplicate_acks < 2#u64))
                ok (next, found)
              else ok (initialRow, false)
            if (match c.agreed.ecn with | .Off => false | .On => true) &&
                ((seg.flags &&& arrive.ECE) != 0#u8) then
              arrive.Conn.handle_ece iR iM eR eM prepared
              else ok prepared) = ok before ∧
          before.send.una = c.send.una ∧ before.send.max = c.send.max ∧
          before.send.iss = c.send.iss ∧
          before.karn = c.karn ∧ before.settings.algorithm = c.settings.algorithm ∧
          before.send_cold = { c.send_cold with ep_seg_sent := before.send_cold.ep_seg_sent } ∧
          EceAckFrame c.congestion before.congestion ∧
          AckDuplicateOutcome before r seg ack
            ((match c.agreed.ecn with | .Off => false | .On => true) &&
              ((seg.flags &&& arrive.ECE) != 0#u8))) ∧
      (c.send.iss.val < c.send.una.val → c.send.una.val < ack.val →
        AckAdvancingKarn c r ack ∧ AckRttObservation iR iM eR eM c seg.stamps ack r.rtt hvalid) ∧
      (c.send.una.val < ack.val → ack = c.send.max →
        ((((match c.agreed.ecn with | .Off => false | .On => true) &&
          ((seg.flags &&& arrive.ECE) != 0#u8)) = false ∧ c.ecn.timer_hold = true) ∨
          r.ecn.timer_hold = true) →
        (core.num.U64.saturating_add r.now (connRtoU64 r)).val ≤ r.timers.retransmit.val) ∧
      (c.send.una.val < ack.val →
        AckAdvancingTimers c r ack ((match c.agreed.ecn with | .Off => false | .On => true) &&
          ((seg.flags &&& arrive.ECE) != 0#u8))) ∧
      (let finAcked : Bool := match c.send.fin with
         | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
         | _ => false
       (finAcked = false → step = .Go ∧ c' = r) ∧
       (finAcked = true → c.state = .FinWait1 → step = .Go ∧
         (r.idle = .Off → c' = { r with incarnation.state := .FinWait2, changed := true }) ∧
         (r.idle = .On → ∃ idl w : U64,
           c' = { r with
             incarnation.state := .FinWait2, changed := true,
             incarnation.timers := { r.incarnation.timers with idle := idl, wake := w },
             incarnation.keep_alive_at := keepAliveVal { r with incarnation.state := .FinWait2 },
             incarnation.user_timeout_at := userTimeoutVal { r with incarnation.state := .FinWait2 } } ∧
           idl.val = min (keepAliveVal { r with incarnation.state := .FinWait2 }).val
             (userTimeoutVal { r with incarnation.state := .FinWait2 }).val ∧
           w.val = min r.incarnation.timers.retransmit.val
             (min r.incarnation.timers.ack.val (min r.incarnation.timers.time_wait.val
               (min r.incarnation.timers.persist.val idl.val))))) ∧
       (finAcked = true → c.state = .Closing → step = .Go ∧
         ∃ tm : conn.Timers,
           c' = { r with
             incarnation.state := .TimeWait, changed := true, incarnation.timers := tm,
             incarnation.keep_alive_at := seq.FAR, incarnation.user_timeout_at := seq.FAR,
             incarnation.tw_at_far := decide (r.now.val + 2 * TcpProtoSpec.mslMs = seq.FAR.val) } ∧
           tm.retransmit = seq.FAR ∧ tm.ack = seq.FAR ∧ tm.persist = seq.FAR ∧ tm.idle = seq.FAR ∧
           tm.time_wait.val = min (r.now.val + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
           tm.wake = tm.time_wait)) := by

  have hlim62 : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide
  obtain ⟨low, lowRun, lowVal⟩ := seq_sub0_spec c.send.una c.send.max_window
  have inside : ((ack < low) || (ack > c.send.max)) = false := by
    have below : ¬ ack < low := by
      change ¬ ack.val < low.val
      omega
    have above : ¬ ack > c.send.max := by
      change ¬ c.send.max.val < ack.val
      omega
    simp [below, above]
  have notSynReceived : c.state ≠ .SynReceived := by
    rcases hstate with h | h | h | h | h | h <;> rw [h] <;> intro e <;> cases e
  obtain ⟨wrapper, initial⟩ := TcpLayerTopCloseArriveAckOfSynSpec.arrive_ack_with_accept_spec
    iR iM eR eM c seg sack sack_len ack low lifted lowRun inside notSynReceived
  by_cases synAck : c.send.una = c.send.iss ∧ c.send.una.val < ack.val
  · obtain ⟨pos, hpos, -⟩ := ok_of_spec (lift_seq_spec c.recv.next seg.seq (by omega))
    obtain ⟨wnd, hwnd, -⟩ :=
      TcpLayerTopCloseArriveAckOfSynSpec.window_shift_spec seg.window c.agreed.send_shift hsh
    obtain ⟨cm, -, -, hcms1, hrun⟩ := initial synAck wnd pos hpos hwnd
    set mw : U64 := if wnd > c.send.max_window then wnd else c.send.max_window with hmw
    have hmwv : mw.val = max c.send.max_window.val wnd.val :=
      TcpLayerTopCloseArriveAckOfSynSpec.max_if_val wnd c.send.max_window
    have hir1 : c.send.una.val - mw.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
      have := hir.1; omega
    obtain ⟨step, c', r, hacc, state, clock, owes, ackOwed, reports, fin, keepAlive, ackTimer,
        persist, timeWait, -, -, -, held, timers, after⟩ :=
      accept_ack_stage_detail_spec iR iM eR eM lwB lwE
        { c with incarnation.cold_mask := cm, incarnation.send := { c.send with window := wnd, wl1 := pos, wl2 := ack, max_window := mw } }
        seg sack sack_len ack hir1 hstate hcms1 hsend_buf hsacked hiss_lo hiss_hi huna_ge
        huna_le_max hmax_lim huna_lim hrx_lim hsh hwf hvalid hbound hflight_usize
    exact ⟨step, c', r, hrun.trans hacc, state, clock, owes, ackOwed, reports, fin, keepAlive,
      ackTimer, persist, timeWait, fun same => absurd synAck.2 same, fun same => absurd synAck.2 same,
      fun data _ => absurd data (by rw [synAck.1]; exact Nat.lt_irrefl _), held, timers, after⟩
  · obtain ⟨step, c', r, hacc, facts⟩ :=
      accept_ack_stage_detail_spec iR iM eR eM lwB lwE c seg sack sack_len ack hir hstate hcms
        hsend_buf hsacked hiss_lo hiss_hi huna_ge huna_le_max hmax_lim huna_lim hrx_lim hsh hwf
        hvalid hbound hflight_usize
    exact ⟨step, c', r, (wrapper synAck).trans hacc, facts⟩

#print axioms arrive_ack_with_stage_detail_spec

/-- **The Karn marker after a non-advancing in-range ACK through `arrive_ack_with`, in
every synchronized state** (RFC 6298 section 3): `accept_ack`'s duplicate path keeps the
marker's end and send time, and leaves it active only if it was (the third duplicate,
`duplicate`, clears it; `AckDuplicateOutcome`); the SACK and ECE steps before it do not
write the marker, and `after_ack` keeps it. -/
theorem arrive_ack_with_nonadvancing_karn_spec
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ack : U64)
    (lifted : seq.lift_seq c.send.una seg.ack = ok ack)
    (hir : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val)
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
              c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hcms : ColdMaskSound c)
    (hsend_buf : RingWf lwB c.send_buffer)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked c.send.una.val c.send.max.val)
    (hiss_lo : seq.CYCLE.val ≤ c.send.iss.val) (hiss_hi : c.send.iss.val < seq.LIMIT.val)
    (huna_ge : c.send.iss.val ≤ c.send.una.val) (huna_le_max : c.send.una.val ≤ c.send.max.val)
    (hmax_lim : c.send.max.val ≤ seq.LIMIT.val) (huna_lim : c.send.una.val < seq.LIMIT.val)
    (hrx_lim : c.recv.next.val < seq.LIMIT.val)
    (hsh : c.agreed.send_shift.val ≤ 14)
    (hwf : CongestionWf c.congestion c.cc.cubic)
    (hvalid : (RttProofs.config c.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.rtt).Bounded)
    (hflight_usize : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits)
    (notAdvancing : ¬ c.send.una.val < ack.val) :
    ∃ (step : arrive.Step) (c' : conn.Conn B E),
      arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (step, c') ∧
      c'.karn.seq = c.karn.seq ∧ c'.karn.sent_at = c.karn.sent_at ∧
      (c'.karn.active = true → c.karn.active = true) := by
  obtain ⟨low, lowRun, lowVal⟩ := seq_sub0_spec c.send.una c.send.max_window
  have inside : ((ack < low) || (ack > c.send.max)) = false := by
    have below : ¬ ack < low := by
      change ¬ ack.val < low.val
      omega
    have above : ¬ ack > c.send.max := by
      change ¬ c.send.max.val < ack.val
      omega
    simp [below, above]
  have notSynReceived : c.state ≠ .SynReceived := by
    rcases hstate with h | h | h | h | h | h <;> rw [h] <;> intro e <;> cases e
  obtain ⟨wrapper, -⟩ := TcpLayerTopCloseArriveAckOfSynSpec.arrive_ack_with_accept_spec
    iR iM eR eM c seg sack sack_len ack low lifted lowRun inside notSynReceived
  have synAck : ¬ (c.send.una = c.send.iss ∧ c.send.una.val < ack.val) :=
    fun h => notAdvancing h.2
  obtain ⟨step, c', r, ⟨hacc, -, -, -, -, -, -, -, -, -, -, -, duplicate, -⟩, after, -⟩ :=
    accept_ack_stage_core iR iM eR eM lwB lwE c seg sack sack_len ack hir hstate hcms
      hsend_buf hsacked hiss_lo hiss_hi huna_ge huna_le_max hmax_lim huna_lim hrx_lim hsh hwf
      hvalid hbound hflight_usize
  obtain ⟨_, before, -, -, -, -, -, beforeKarn, -, -, -, outcome⟩ := duplicate notAdvancing
  obtain ⟨finalKarn, -⟩ := after_ack_sender_frame iR iM eR eM r after
  dsimp only [AckDuplicateOutcome] at outcome
  obtain ⟨seqKept, sentKept, untouched, fresh, -⟩ := outcome
  refine ⟨step, c', (wrapper synAck).trans hacc, ?_, ?_, ?_⟩
  · exact (congrArg conn.KarnRtt.seq finalKarn).trans
      (seqKept.trans (congrArg conn.KarnRtt.seq beforeKarn))
  · exact (congrArg conn.KarnRtt.sent_at finalKarn).trans
      (sentKept.trans (congrArg conn.KarnRtt.sent_at beforeKarn))
  · intro active0
    have active : r.karn.active = true :=
      (congrArg conn.KarnRtt.active finalKarn).symm.trans active0
    by_cases entry : duplicateAckTest before seg ack = true ∧ DuplicateFirstGuard before seg.window
    · obtain ⟨_, cleared, -⟩ := fresh entry.1 entry.2
      rw [cleared] at active
      cases active
    · have same : r.karn.active = before.karn.active := by
        apply untouched
        by_cases d : duplicateAckTest before seg ack = true
        · exact Or.inr (fun g => entry ⟨d, g⟩)
        · exact Or.inl d
      rw [← beforeKarn, ← same]
      exact active

#print axioms arrive_ack_with_nonadvancing_karn_spec

/-- The in-range ACK path exposes the native SACK decision and the actual
`after_ack` run, including when the ACK first acknowledges our SYN. -/
theorem arrive_ack_with_sack_stage_spec
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ack : U64)
    (lifted : seq.lift_seq c.send.una seg.ack = ok ack)
    (hir : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val)
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
              c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hcms : ColdMaskSound c)
    (hsend_buf : RingWf lwB c.send_buffer)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked c.send.una.val c.send.max.val)
    (hiss_lo : seq.CYCLE.val ≤ c.send.iss.val) (hiss_hi : c.send.iss.val < seq.LIMIT.val)
    (huna_ge : c.send.iss.val ≤ c.send.una.val) (huna_le_max : c.send.una.val ≤ c.send.max.val)
    (hmax_lim : c.send.max.val ≤ seq.LIMIT.val) (huna_lim : c.send.una.val < seq.LIMIT.val)
    (hrx_lim : c.recv.next.val < seq.LIMIT.val)
    (hsh : c.agreed.send_shift.val ≤ 14)
    (hwf : CongestionWf c.congestion c.cc.cubic)
    (hvalid : (RttProofs.config c.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.rtt).Bounded)
    (hflight_usize : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits) :
    ∃ (step : arrive.Step) (c' r : conn.Conn B E),
      arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (step, c') ∧
      arrive.Conn.after_ack iR iM eR eM r = ok (step, c') ∧
      AckSackStage iR iM eR eM lwE c r seg ack sack_len ∧ AckStall c c' ack ∧
      c'.send.iss = c.send.iss ∧
      c'.send.una = (if c.send.una.val < ack.val then ack else c.send.una) ∧
      c'.send.max = c.send.max ∧ c'.congestion = r.congestion ∧ c'.ecn = r.ecn := by
  have finalStall {before row final : conn.Conn B E} {step : arrive.Step}
      (after : arrive.Conn.after_ack iR iM eR eM row = ok (step, final))
      (stall : AckStall before row ack) : AckStall before final ack := by
    obtain ⟨_, window, time, count, _⟩ := after_ack_sender_frame iR iM eR eM row after
    unfold AckStall
    rw [window, time, count]
    exact stall
  have hlim62 : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide
  obtain ⟨low, lowRun, lowVal⟩ := seq_sub0_spec c.send.una c.send.max_window
  have inside : ((ack < low) || (ack > c.send.max)) = false := by
    have below : ¬ ack < low := by
      change ¬ ack.val < low.val
      omega
    have above : ¬ ack > c.send.max := by
      change ¬ c.send.max.val < ack.val
      omega
    simp [below, above]
  have notSynReceived : c.state ≠ .SynReceived := by
    rcases hstate with h | h | h | h | h | h <;> rw [h] <;> intro e <;> cases e
  obtain ⟨wrapper, initial⟩ := TcpLayerTopCloseArriveAckOfSynSpec.arrive_ack_with_accept_spec
    iR iM eR eM c seg sack sack_len ack low lifted lowRun inside notSynReceived
  by_cases synAck : c.send.una = c.send.iss ∧ c.send.una.val < ack.val
  · obtain ⟨pos, hpos, -⟩ := ok_of_spec (lift_seq_spec c.recv.next seg.seq (by omega))
    obtain ⟨wnd, hwnd, -⟩ :=
      TcpLayerTopCloseArriveAckOfSynSpec.window_shift_spec seg.window c.agreed.send_shift hsh
    obtain ⟨cm, -, -, hcms1, hrun⟩ := initial synAck wnd pos hpos hwnd
    set mw : U64 := if wnd > c.send.max_window then wnd else c.send.max_window with hmw
    have hmwv : mw.val = max c.send.max_window.val wnd.val :=
      TcpLayerTopCloseArriveAckOfSynSpec.max_if_val wnd c.send.max_window
    have hir1 : c.send.una.val - mw.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
      have := hir.1
      omega
    obtain ⟨step, c', r, ⟨run, -⟩, after, ⟨stage, stall⟩,
      _, _, _, _, _, _, _, _, _, _, iss, una, max, _⟩ :=
      accept_ack_stage_core iR iM eR eM lwB lwE
        { c with incarnation.cold_mask := cm, incarnation.send := { c.send with window := wnd, wl1 := pos, wl2 := ack, max_window := mw } }
        seg sack sack_len ack hir1 hstate hcms1 hsend_buf hsacked hiss_lo hiss_hi huna_ge
        huna_le_max hmax_lim huna_lim hrx_lim hsh hwf hvalid hbound hflight_usize
    have original : AckStall c r ack := ⟨stall.1, fun notAdvancing => (notAdvancing synAck.2).elim⟩
    obtain ⟨_, _, _, _, finalIss, finalUna, finalMax, finalCongestion, finalEcn⟩ :=
      after_ack_sender_frame iR iM eR eM r after
    exact ⟨step, c', r, hrun.trans run, after, stage, finalStall after original,
      finalIss.trans iss, finalUna.trans una, finalMax.trans max, finalCongestion, finalEcn⟩
  · obtain ⟨step, c', r, ⟨run, -⟩, after, ⟨stage, stall⟩,
      _, _, _, _, _, _, _, _, _, _, iss, una, max, _⟩ :=
      accept_ack_stage_core iR iM eR eM lwB lwE c seg sack sack_len ack hir hstate hcms
        hsend_buf hsacked hiss_lo hiss_hi huna_ge huna_le_max hmax_lim huna_lim hrx_lim hsh hwf
        hvalid hbound hflight_usize
    obtain ⟨_, _, _, _, finalIss, finalUna, finalMax, finalCongestion, finalEcn⟩ :=
      after_ack_sender_frame iR iM eR eM r after
    exact ⟨step, c', r, (wrapper synAck).trans run, after, stage, finalStall after stall,
      finalIss.trans iss, finalUna.trans una, finalMax.trans max, finalCongestion, finalEcn⟩

#print axioms arrive_ack_with_sack_stage_spec

/-- `seq.FAR` is the largest `u64`. -/
private theorem eq_far_of_le {x : U64} (h : seq.FAR.val ≤ x.val) : x = seq.FAR := by
  have hfar : seq.FAR.val = 18446744073709551615 := by
    simp [seq.FAR, core.num.U64.MAX, U64.rMax]
  have hx : x.val < 2 ^ 64 := by have := x.hBounds; simpa using this
  exact UScalar.eq_of_val_eq (by omega)

/-- `now.saturating_add(d)` at `now = seq.FAR` is `seq.FAR`. -/
private theorem saturating_add_far (d : U64) :
    core.num.U64.saturating_add seq.FAR d = seq.FAR := by
  have hfar : seq.FAR.val = 18446744073709551615 := by
    simp [seq.FAR, core.num.U64.MAX, U64.rMax]
  have hmax : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
    rw [UScalar.max_def]; simp [UScalarTy.numBits]
  apply eq_far_of_le
  rw [core.num.U64.saturating_add_val_eq, hmax, hfar]
  omega

/-- SND.UNA's time and, at the clock's last value, the retransmission deadline from the ACK
stage's row through `after_ack`: the stage keeps `una_since` or sets it to the clock, and arms
only `now.saturating_add(rto)` (`seq.FAR` at `now = seq.FAR`) or keeps the old deadline, the
latter on a partial ACK never; `after_ack` keeps both or stops the timer. -/
private theorem ack_timers_of_stage {c r c' : conn.Conn B E} {step : arrive.Step}
    {ack : U64} {ece : Bool}
    (nonadv : ¬ c.send.una.val < ack.val →
      (r.timers.retransmit = c.timers.retransmit ∨
        r.timers.retransmit = core.num.U64.saturating_add c.now (connRtoU64 c)) ∧
      (r.retrans.una_since = c.retrans.una_since ∨ r.retrans.una_since = c.now))
    (adv : c.send.una.val < ack.val → AdvanceUnaTimers c r ack ece)
    (after : arrive.Conn.after_ack iR iM eR eM r = ok (step, c')) :
    (c'.retrans.una_since = c.retrans.una_since ∨ c'.retrans.una_since = c.now) ∧
    (c.now = seq.FAR → c'.timers.retransmit = seq.FAR ∨
      (c'.timers.retransmit = c.timers.retransmit ∧
        (c.send.una.val < ack.val → ack = c.send.max))) := by
  have since : r.retrans.una_since = c.retrans.una_since ∨ r.retrans.una_since = c.now := by
    by_cases a : c.send.una.val < ack.val
    · exact (adv a).1
    · exact (nonadv a).2
  have stage (far : c.now = seq.FAR) : r.timers.retransmit = seq.FAR ∨
      (r.timers.retransmit = c.timers.retransmit ∧
        (c.send.una.val < ack.val → ack = c.send.max)) := by
    by_cases a : c.send.una.val < ack.val
    · rcases (adv a).2.2.2.1 with h | h | ⟨full, -, -, h⟩
      · exact Or.inl h
      · left
        rw [far, saturating_add_far] at h
        exact eq_far_of_le h
      · exact Or.inr ⟨h, fun _ => full⟩
    · rcases (nonadv a).1 with h | h
      · exact Or.inr ⟨h, fun h' => absurd h' a⟩
      · left; rw [h, far, saturating_add_far]
  obtain ⟨actualStep, actual, eq, normal, finished⟩ := after_ack_spec iR iM eR eM r
  rw [after] at eq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj eq)
  by_cases fin : (match r.send.fin with | .Sent at' => r.send.una.val > at'.val | _ => false)
  · obtain ⟨wait, closing, last, other⟩ := finished fin
    by_cases isWait : r.state = .FinWait1
    · obtain ⟨_, off, on⟩ := wait isWait
      cases idle : r.idle with
      | Off => rw [off idle]; exact ⟨since, stage⟩
      | On =>
        obtain ⟨idl, w, same, _, _⟩ := on idle
        rw [same]; exact ⟨since, stage⟩
    · by_cases isClosing : r.state = .Closing
      · obtain ⟨_, tm, same, retransmit, _⟩ := closing isClosing
        rw [same]; exact ⟨since, fun _ => Or.inl retransmit⟩
      · by_cases isLast : r.state = .LastAck
        · obtain ⟨_, same⟩ := last isLast
          rw [same]; exact ⟨since, fun _ => Or.inl (by unfold conn.Timers.NONE; rfl)⟩
        · rw [(other isWait isClosing isLast).2]
          exact ⟨since, stage⟩
  · rw [(normal fin).2]
    exact ⟨since, stage⟩

/-- **SND.UNA's time and the retransmission deadline after an in-range ACK at the clock's
last value** (RFC 6298 section 5.3; arrive.rs `advance_una_inner`, `zwp_acked`,
`handle_ece`, `after_ack`). `arrive_ack_with` keeps `una_since` or sets it to the clock. At
`now = seq.FAR` every deadline the ACK stage arms, `now.saturating_add(rto)`, is `seq.FAR`, so
the deadline after it is `seq.FAR` or the old one, and the old one only when the ACK is not
partial: it acknowledges nothing new, or everything (`SEG.ACK = SND.MAX`, the ECN timer hold
keeping the deadline). A partial ACK leaves `seq.FAR`. -/
theorem arrive_ack_with_retransmit_at_far
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ack : U64)
    (lifted : seq.lift_seq c.send.una seg.ack = ok ack)
    (hir : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val)
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
              c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hcms : ColdMaskSound c)
    (hsend_buf : RingWf lwB c.send_buffer)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked c.send.una.val c.send.max.val)
    (hiss_lo : seq.CYCLE.val ≤ c.send.iss.val) (hiss_hi : c.send.iss.val < seq.LIMIT.val)
    (huna_ge : c.send.iss.val ≤ c.send.una.val) (huna_le_max : c.send.una.val ≤ c.send.max.val)
    (hmax_lim : c.send.max.val ≤ seq.LIMIT.val) (huna_lim : c.send.una.val < seq.LIMIT.val)
    (hrx_lim : c.recv.next.val < seq.LIMIT.val)
    (hsh : c.agreed.send_shift.val ≤ 14)
    (hwf : CongestionWf c.congestion c.cc.cubic)
    (hvalid : (RttProofs.config c.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.rtt).Bounded)
    (hflight_usize : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits)
    {step : arrive.Step} {c' : conn.Conn B E}
    (run : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (step, c')) :
    (c'.retrans.una_since = c.retrans.una_since ∨ c'.retrans.una_since = c.now) ∧
    (c.now = seq.FAR → c'.timers.retransmit = seq.FAR ∨
      (c'.timers.retransmit = c.timers.retransmit ∧
        (c.send.una.val < ack.val → ack = c.send.max))) := by
  have hlim62 : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide
  obtain ⟨low, lowRun, lowVal⟩ := seq_sub0_spec c.send.una c.send.max_window
  have inside : ((ack < low) || (ack > c.send.max)) = false := by
    have below : ¬ ack < low := by
      change ¬ ack.val < low.val
      omega
    have above : ¬ ack > c.send.max := by
      change ¬ c.send.max.val < ack.val
      omega
    simp [below, above]
  have notSynReceived : c.state ≠ .SynReceived := by
    rcases hstate with h | h | h | h | h | h <;> rw [h] <;> intro e <;> cases e
  obtain ⟨wrapper, initial⟩ := TcpLayerTopCloseArriveAckOfSynSpec.arrive_ack_with_accept_spec
    iR iM eR eM c seg sack sack_len ack low lifted lowRun inside notSynReceived
  by_cases synAck : c.send.una = c.send.iss ∧ c.send.una.val < ack.val
  · obtain ⟨pos, hpos, -⟩ := ok_of_spec (lift_seq_spec c.recv.next seg.seq (by omega))
    obtain ⟨wnd, hwnd, -⟩ :=
      TcpLayerTopCloseArriveAckOfSynSpec.window_shift_spec seg.window c.agreed.send_shift hsh
    obtain ⟨cm, -, -, hcms1, hrun⟩ := initial synAck wnd pos hpos hwnd
    set mw : U64 := if wnd > c.send.max_window then wnd else c.send.max_window with hmw
    have hmwv : mw.val = max c.send.max_window.val wnd.val :=
      TcpLayerTopCloseArriveAckOfSynSpec.max_if_val wnd c.send.max_window
    have hir1 : c.send.una.val - mw.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
      have := hir.1
      omega
    obtain ⟨step', c'', r, ⟨acc, -, -, -, -, -, -, -, -, -, -, nonadv, -, -, -, adv, -⟩, after, -⟩ :=
      accept_ack_stage_core iR iM eR eM lwB lwE
        { c with incarnation.cold_mask := cm, incarnation.send := { c.send with window := wnd, wl1 := pos, wl2 := ack, max_window := mw } }
        seg sack sack_len ack hir1 hstate hcms1 hsend_buf hsacked hiss_lo hiss_hi huna_ge
        huna_le_max hmax_lim huna_lim hrx_lim hsh hwf hvalid hbound hflight_usize
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj (run.symm.trans (hrun.trans acc)))
    exact ack_timers_of_stage iR iM eR eM (fun a => ⟨(nonadv a).2.2.2.1.1, (nonadv a).2.2.2.2.1⟩)
      (fun a => (adv a).1) after
  · obtain ⟨step', c'', r, ⟨acc, -, -, -, -, -, -, -, -, -, -, nonadv, -, -, -, adv, -⟩, after, -⟩ :=
      accept_ack_stage_core iR iM eR eM lwB lwE c seg sack sack_len ack hir hstate hcms
        hsend_buf hsacked hiss_lo hiss_hi huna_ge huna_le_max hmax_lim huna_lim hrx_lim hsh hwf
        hvalid hbound hflight_usize
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj (run.symm.trans ((wrapper synAck).trans acc)))
    exact ack_timers_of_stage iR iM eR eM (fun a => ⟨(nonadv a).2.2.2.1.1, (nonadv a).2.2.2.2.1⟩)
      (fun a => (adv a).1) after

#print axioms arrive_ack_with_retransmit_at_far

/-- `after_ack` keeps the ECN state and the SACK scoreboard, and keeps the retransmission
deadline or stops it (CLOSING to TIME-WAIT, LAST-ACK to CLOSED). -/
private theorem after_ack_hold_sack {r c' : conn.Conn B E} {step : arrive.Step}
    (after : arrive.Conn.after_ack iR iM eR eM r = ok (step, c')) :
    c'.ecn = r.ecn ∧ c'.sacked = r.sacked ∧
    (c'.timers.retransmit = r.timers.retransmit ∨ c'.timers.retransmit = seq.FAR) ∧
    c'.send.window = r.send.window ∧ c'.retrans.probe_since = r.retrans.probe_since ∧
    c'.send.una = r.send.una ∧
    (c'.state = r.state ∨ ∃ at' : U64, r.send.fin = .Sent at' ∧ at'.val < r.send.una.val) := by
  obtain ⟨actualStep, actual, eq, normal, finished⟩ := after_ack_spec iR iM eR eM r
  rw [after] at eq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj eq)
  by_cases fin : (match r.send.fin with | .Sent at' => r.send.una.val > at'.val | _ => false)
  · have sent : ∃ at' : U64, r.send.fin = .Sent at' ∧ at'.val < r.send.una.val := by
      revert fin
      cases hf : r.send.fin with
      | Sent at' => intro fin; exact ⟨at', rfl, fin⟩
      | _ => intro fin; simp at fin
    obtain ⟨wait, closing, last, other⟩ := finished fin
    by_cases isWait : r.state = .FinWait1
    · obtain ⟨_, off, on⟩ := wait isWait
      cases idle : r.idle with
      | Off => rw [off idle]; exact ⟨rfl, rfl, Or.inl rfl, rfl, rfl, rfl, Or.inr sent⟩
      | On =>
        obtain ⟨idl, w, same, _, _⟩ := on idle
        rw [same]; exact ⟨rfl, rfl, Or.inl rfl, rfl, rfl, rfl, Or.inr sent⟩
    · by_cases isClosing : r.state = .Closing
      · obtain ⟨_, tm, same, retransmit, _⟩ := closing isClosing
        rw [same]; exact ⟨rfl, rfl, Or.inr retransmit, rfl, rfl, rfl, Or.inr sent⟩
      · by_cases isLast : r.state = .LastAck
        · obtain ⟨_, same⟩ := last isLast
          rw [same]
          exact ⟨rfl, rfl, Or.inr (by unfold conn.Timers.NONE; rfl), rfl, rfl, rfl, Or.inr sent⟩
        · rw [(other isWait isClosing isLast).2]
          exact ⟨rfl, rfl, Or.inl rfl, rfl, rfl, rfl, Or.inl rfl⟩
  · rw [(normal fin).2]
    exact ⟨rfl, rfl, Or.inl rfl, rfl, rfl, rfl, Or.inl rfl⟩

/-- The ECN hold and the SACK scoreboard after `accept_ack` (`accept_ack_stage_core`'s last
conjunct) carried through `after_ack`, on any row the ACK stage starts from whose ECN state,
retransmission deadline, scoreboard, SND.UNA, SND.MAX and agreement are `c`'s. -/
private theorem ack_hold_sack_of_stage {c x r c' : conn.Conn B E} {step : arrive.Step}
    {seg : arrive.Seg} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {ack : U64}
    (ecn : x.ecn = c.ecn) (timer : x.timers.retransmit = c.timers.retransmit)
    (sacked : x.sacked = c.sacked) (una : x.send.una = c.send.una) (smax : x.send.max = c.send.max)
    (agreed : x.agreed = c.agreed) (xstate : x.state = c.state) (xfin : x.send.fin = c.send.fin)
    (rstate : r.state = x.state) (rfin : r.send.fin = x.send.fin)
    (xprobe : x.retrans.probe_since = c.retrans.probe_since)
    (probeKept : ¬ x.send.una.val < ack.val →
      r.retrans.probe_since = x.retrans.probe_since ∨ r.retrans.probe_since = seq.FAR)
    (stage : (x.ecn.timer_hold = true → r.ecn.timer_hold = true) ∧
      (r.send.window = 0#u64 → r.retrans.probe_since = seq.FAR) ∧
      (¬ x.send.una.val < ack.val →
        r.timers.retransmit = x.timers.retransmit ∨ r.ecn.timer_hold = true) ∧
      (x.send.una.val < ack.val → ack = x.send.max → r.ecn.timer_hold = false →
        r.timers.retransmit = seq.FAR) ∧
      (∃ (mw : U64) (sk1 : assemble.Runs E),
        mw.val = max x.send.max_window.val (seg.window.val * 2 ^ x.agreed.send_shift.val) ∧
        ((((sack_len > 0#u8) && (match x.agreed.sack with | .Off => false | .On => true)) = false ∧
            sk1 = x.sacked) ∨
          (((sack_len > 0#u8) && (match x.agreed.sack with | .Off => false | .On => true)) = true ∧
            ∃ (learned : Bool) (c1 : conn.Conn B E),
              arrive.Conn.ingest_sack_blocks iR iM eR eM
                ({ x with incarnation.send := { x.send with max_window := mw }, recovery_exit := none } : conn.Conn B E)
                sack sack_len ((ack = x.send.una) && (x.congestion.duplicate_acks < 2#u64)) =
                ok (learned, c1) ∧ sk1 = c1.sacked)) ∧
        (¬ x.send.una.val < ack.val → r.sacked = sk1) ∧
        (x.send.una.val < ack.val →
          assemble.Runs.prune_below eR eM sk1 ack = ok r.sacked ∨
            (r.sacked = sk1 ∧ sk1.len.val = 0))))
    (after : arrive.Conn.after_ack iR iM eR eM r = ok (step, c')) :
    (c.ecn.timer_hold = true → c'.ecn.timer_hold = true) ∧
    (c'.send.window = 0#u64 → c'.retrans.probe_since = seq.FAR) ∧
    (c'.state = c.state ∨ ∃ at' : U64, c.send.fin = .Sent at' ∧ at'.val < c'.send.una.val) ∧
    (¬ c.send.una.val < ack.val → c'.timers.retransmit = c.timers.retransmit ∨
      c'.timers.retransmit = seq.FAR ∨ c'.ecn.timer_hold = true) ∧
    (c.send.una.val < ack.val → ack = c.send.max → c'.ecn.timer_hold = false →
      c'.timers.retransmit = seq.FAR) ∧
    (¬ c.send.una.val < ack.val →
      c'.retrans.probe_since = c.retrans.probe_since ∨ c'.retrans.probe_since = seq.FAR) ∧
    (∃ (row : conn.Conn B E) (sk1 : assemble.Runs E),
      row.sacked = c.sacked ∧ row.send.una = c.send.una ∧ row.send.max = c.send.max ∧
      ((((sack_len > 0#u8) && (match c.agreed.sack with | .Off => false | .On => true)) = false ∧
          sk1 = c.sacked) ∨
        (((sack_len > 0#u8) && (match c.agreed.sack with | .Off => false | .On => true)) = true ∧
          ∃ (inspect learned : Bool) (c1 : conn.Conn B E),
            arrive.Conn.ingest_sack_blocks iR iM eR eM row sack sack_len inspect =
              ok (learned, c1) ∧ sk1 = c1.sacked)) ∧
      (¬ c.send.una.val < ack.val → c'.sacked = sk1) ∧
      (c.send.una.val < ack.val →
        assemble.Runs.prune_below eR eM sk1 ack = ok c'.sacked ∨
          (c'.sacked = sk1 ∧ sk1.len.val = 0))) := by
  obtain ⟨sameEcn, sameSack, sameTimer, sameWindow, sameProbe, sameUna, sameState⟩ :=
    after_ack_hold_sack iR iM eR eM after
  have probeAfter : ¬ c.send.una.val < ack.val →
      c'.retrans.probe_since = c.retrans.probe_since ∨ c'.retrans.probe_since = seq.FAR := by
    intro notAdv
    rcases probeKept (by rw [una]; exact notAdv) with kept | far
    · exact Or.inl (sameProbe.trans (kept.trans xprobe))
    · exact Or.inr (sameProbe.trans far)
  obtain ⟨mono, probe, rearm, stop, mw, sk1, -, source, keep, prune⟩ := stage
  have hold : c'.ecn.timer_hold = r.ecn.timer_hold := congrArg conn.EcnState.timer_hold sameEcn
  rw [ecn] at mono
  rw [una, timer] at rearm
  rw [una, smax] at stop
  rw [una] at keep prune
  refine ⟨fun held => hold.trans (mono held),
    fun zero => sameProbe.trans (probe (sameWindow.symm.trans zero)), ?_, fun notAdv => ?_,
    fun adv full free => ?_, probeAfter,
    ⟨{ x with incarnation.send := { x.send with max_window := mw }, recovery_exit := none }, sk1, sacked, una, smax,
      ?_, fun notAdv => sameSack.trans (keep notAdv), fun adv => ?_⟩⟩
  · rcases sameState with same | ⟨at', sent, above⟩
    · exact Or.inl (same.trans (rstate.trans xstate))
    · exact Or.inr ⟨at', xfin.symm.trans (rfin.symm.trans sent), by rw [sameUna]; exact above⟩
  · rcases rearm notAdv with same | held
    · rcases sameTimer with kept | far
      · exact Or.inl (kept.trans same)
      · exact Or.inr (Or.inl far)
    · exact Or.inr (Or.inr (hold.trans held))
  · rcases sameTimer with kept | far
    · exact kept.trans (stop adv full (hold.symm.trans free))
    · exact far
  · have flag : ((sack_len > 0#u8) && (match x.agreed.sack with | .Off => false | .On => true)) =
        ((sack_len > 0#u8) && (match c.agreed.sack with | .Off => false | .On => true)) := by
      rw [agreed]
    exact source.imp (fun ⟨off, eq⟩ => ⟨flag.symm.trans off, eq.trans sacked⟩)
      (fun ⟨on, learned, c1, run, eq⟩ => ⟨flag.symm.trans on, _, learned, c1, run, eq⟩)
  · rw [sameSack]; exact prune adv

/-- **The ECN hold and the SACK scoreboard after an in-range ACK** (arrive.rs `accept_ack`,
`handle_ece`, `advance_una_inner`, `advance_una_cold`, `after_ack`). The RFC 3168 hold is never
lowered. An ACK that acknowledges nothing new keeps the retransmission deadline, stops it, or
holds it (`handle_ece` re-arms it only while setting the hold), and keeps the probe clock or
clears it (`zwp_acked`). A full ACK without the hold
stops it. The scoreboard is the old one or the one `ingest_sack_blocks` leaves on a row with
the old SND.UNA, SND.MAX and scoreboard (`sk1`); a non-advancing ACK keeps `sk1`, an advancing
one prunes it below the new SND.UNA (`prune_below`), or keeps it when it is empty (the hot
path). -/
theorem arrive_ack_with_hold_sack
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ack : U64)
    (lifted : seq.lift_seq c.send.una seg.ack = ok ack)
    (hir : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val)
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
              c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hcms : ColdMaskSound c)
    (hsend_buf : RingWf lwB c.send_buffer)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked c.send.una.val c.send.max.val)
    (hiss_lo : seq.CYCLE.val ≤ c.send.iss.val) (hiss_hi : c.send.iss.val < seq.LIMIT.val)
    (huna_ge : c.send.iss.val ≤ c.send.una.val) (huna_le_max : c.send.una.val ≤ c.send.max.val)
    (hmax_lim : c.send.max.val ≤ seq.LIMIT.val) (huna_lim : c.send.una.val < seq.LIMIT.val)
    (hrx_lim : c.recv.next.val < seq.LIMIT.val)
    (hsh : c.agreed.send_shift.val ≤ 14)
    (hwf : CongestionWf c.congestion c.cc.cubic)
    (hvalid : (RttProofs.config c.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.rtt).Bounded)
    (hflight_usize : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits)
    {step : arrive.Step} {c' : conn.Conn B E}
    (run : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (step, c')) :
    (c.ecn.timer_hold = true → c'.ecn.timer_hold = true) ∧
    (c'.send.window = 0#u64 → c'.retrans.probe_since = seq.FAR) ∧
    (c'.state = c.state ∨ ∃ at' : U64, c.send.fin = .Sent at' ∧ at'.val < c'.send.una.val) ∧
    (¬ c.send.una.val < ack.val → c'.timers.retransmit = c.timers.retransmit ∨
      c'.timers.retransmit = seq.FAR ∨ c'.ecn.timer_hold = true) ∧
    (c.send.una.val < ack.val → ack = c.send.max → c'.ecn.timer_hold = false →
      c'.timers.retransmit = seq.FAR) ∧
    (¬ c.send.una.val < ack.val →
      c'.retrans.probe_since = c.retrans.probe_since ∨ c'.retrans.probe_since = seq.FAR) ∧
    (∃ (row : conn.Conn B E) (sk1 : assemble.Runs E),
      row.sacked = c.sacked ∧ row.send.una = c.send.una ∧ row.send.max = c.send.max ∧
      ((((sack_len > 0#u8) && (match c.agreed.sack with | .Off => false | .On => true)) = false ∧
          sk1 = c.sacked) ∨
        (((sack_len > 0#u8) && (match c.agreed.sack with | .Off => false | .On => true)) = true ∧
          ∃ (inspect learned : Bool) (c1 : conn.Conn B E),
            arrive.Conn.ingest_sack_blocks iR iM eR eM row sack sack_len inspect =
              ok (learned, c1) ∧ sk1 = c1.sacked)) ∧
      (¬ c.send.una.val < ack.val → c'.sacked = sk1) ∧
      (c.send.una.val < ack.val →
        assemble.Runs.prune_below eR eM sk1 ack = ok c'.sacked ∨
          (c'.sacked = sk1 ∧ sk1.len.val = 0))) := by
  have hlim62 : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide
  obtain ⟨low, lowRun, lowVal⟩ := seq_sub0_spec c.send.una c.send.max_window
  have inside : ((ack < low) || (ack > c.send.max)) = false := by
    have below : ¬ ack < low := by
      change ¬ ack.val < low.val
      omega
    have above : ¬ ack > c.send.max := by
      change ¬ c.send.max.val < ack.val
      omega
    simp [below, above]
  have notSynReceived : c.state ≠ .SynReceived := by
    rcases hstate with h | h | h | h | h | h <;> rw [h] <;> intro e <;> cases e
  obtain ⟨wrapper, initial⟩ := TcpLayerTopCloseArriveAckOfSynSpec.arrive_ack_with_accept_spec
    iR iM eR eM c seg sack sack_len ack low lifted lowRun inside notSynReceived
  by_cases synAck : c.send.una = c.send.iss ∧ c.send.una.val < ack.val
  · obtain ⟨pos, hpos, -⟩ := ok_of_spec (lift_seq_spec c.recv.next seg.seq (by omega))
    obtain ⟨wnd, hwnd, -⟩ :=
      TcpLayerTopCloseArriveAckOfSynSpec.window_shift_spec seg.window c.agreed.send_shift hsh
    obtain ⟨cm, -, -, hcms1, hrun⟩ := initial synAck wnd pos hpos hwnd
    set mw : U64 := if wnd > c.send.max_window then wnd else c.send.max_window with hmw
    have hmwv : mw.val = max c.send.max_window.val wnd.val :=
      TcpLayerTopCloseArriveAckOfSynSpec.max_if_val wnd c.send.max_window
    have hir1 : c.send.una.val - mw.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
      have := hir.1
      omega
    obtain ⟨step', c'', r, ⟨acc, rstate, -, -, -, -, rfin, -, -, -, -, nonadv, -⟩, after, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, stage⟩ :=
      accept_ack_stage_core iR iM eR eM lwB lwE
        { c with incarnation.cold_mask := cm, incarnation.send := { c.send with window := wnd, wl1 := pos, wl2 := ack, max_window := mw } }
        seg sack sack_len ack hir1 hstate hcms1 hsend_buf hsacked hiss_lo hiss_hi huna_ge
        huna_le_max hmax_lim huna_lim hrx_lim hsh hwf hvalid hbound hflight_usize
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj (run.symm.trans (hrun.trans acc)))
    exact ack_hold_sack_of_stage iR iM eR eM
      (x := { c with incarnation.cold_mask := cm, incarnation.send := { c.send with window := wnd, wl1 := pos, wl2 := ack, max_window := mw } })
      rfl rfl rfl rfl rfl rfl rfl rfl rstate rfin rfl (fun a => (nonadv a).2.2.2.2.2.1) stage after
  · obtain ⟨step', c'', r, ⟨acc, rstate, -, -, -, -, rfin, -, -, -, -, nonadv, -⟩, after, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, stage⟩ :=
      accept_ack_stage_core iR iM eR eM lwB lwE c seg sack sack_len ack hir hstate hcms
        hsend_buf hsacked hiss_lo hiss_hi huna_ge huna_le_max hmax_lim huna_lim hrx_lim hsh hwf
        hvalid hbound hflight_usize
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj (run.symm.trans ((wrapper synAck).trans acc)))
    exact ack_hold_sack_of_stage iR iM eR eM (x := c) rfl rfl rfl rfl rfl rfl rfl rfl rstate rfin rfl
      (fun a => (nonadv a).2.2.2.2.2.1) stage after

#print axioms arrive_ack_with_hold_sack

/-- **The RTT state after the ACK of our SYN** (RFC 6298 sections 2.1 to 2.5 and 5.7). On the
rows of `accept_ack_stage_detail_spec`, an ACK with SND.UNA = ISS < SEG.ACK first ends the
handshake's RTT state (`begin_data`), then observes the ACK's RTT sample, if any, on that row
`x` (`AckRttObservation`); `after_ack` keeps it. -/
theorem accept_ack_syn_observation_spec
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ack : U64)
    (hir : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val)
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
              c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hcms : ColdMaskSound c)
    (hsend_buf : RingWf lwB c.send_buffer)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked c.send.una.val c.send.max.val)
    (hiss_lo : seq.CYCLE.val ≤ c.send.iss.val) (hiss_hi : c.send.iss.val < seq.LIMIT.val)
    (huna_ge : c.send.iss.val ≤ c.send.una.val) (_huna_le_max : c.send.una.val ≤ c.send.max.val)
    (hmax_lim : c.send.max.val ≤ seq.LIMIT.val) (huna_lim : c.send.una.val < seq.LIMIT.val)
    (hrx_lim : c.recv.next.val < seq.LIMIT.val)
    (hsh : c.agreed.send_shift.val ≤ 14)
    (hwf : CongestionWf c.congestion c.cc.cubic)
    (hvalid : (RttProofs.config c.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.rtt).Bounded)
    (hflight_usize : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits) :
    ∃ (step : arrive.Step) (c' : conn.Conn B E),
      arrive.Conn.accept_ack iR iM eR eM c seg sack sack_len ack = ok (step, c') ∧
      (c.incarnation.send.una = c.incarnation.send.iss → c.send.una.val < ack.val →
        ∃ (x : conn.Conn B E) (valid : (RttProofs.config x.incarnation.rtt_config).Valid),
          x.incarnation.rtt_config = c.incarnation.rtt_config ∧
          fictionet_core.rtt.Tcp.begin_data c.incarnation.rtt = ok x.incarnation.rtt ∧
          AckRttObservation iR iM eR eM x seg.stamps ack c'.incarnation.rtt valid ∧
          x.now = c.now ∧ x.incarnation.karn = c.incarnation.karn ∧
          x.incarnation.agreed = c.incarnation.agreed ∧
          x.incarnation.send_cold.ts_offset = c.incarnation.send_cold.ts_offset) := by
  obtain ⟨step, c', r, ⟨run, -⟩, haa, -, syn, -⟩ := accept_ack_stage_core iR iM eR eM lwB lwE c seg
    sack sack_len ack hir hstate hcms hsend_buf hsacked hiss_lo hiss_hi huna_ge _huna_le_max hmax_lim
    huna_lim hrx_lim hsh hwf hvalid hbound hflight_usize
  refine ⟨step, c', run, fun synEdge adv => ?_⟩
  rw [after_ack_rtt iR iM eR eM r haa]
  exact syn synEdge adv

#print axioms accept_ack_syn_observation_spec

/-- **The Karn marker after an advancing ACK through `accept_ack`, in any synchronized
state** (RFC 6298 section 3, Karn's algorithm: the timed segment's sample is taken or the
marker cleared once the ACK covers it): `AckAdvancingKarn`, the marker's sequence number and
send time kept, and a marker active after the ACK active before, not covered by it
(SEG.ACK < its end), with Timestamps off. Unlike the RTT observation this needs no
acknowledged SYN, so it holds for the ACK of our SYN as well. -/
theorem accept_ack_advancing_karn_spec
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ack : U64)
    (hir : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val)
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
              c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hcms : ColdMaskSound c)
    (hsend_buf : RingWf lwB c.send_buffer)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked c.send.una.val c.send.max.val)
    (hiss_lo : seq.CYCLE.val ≤ c.send.iss.val) (hiss_hi : c.send.iss.val < seq.LIMIT.val)
    (huna_ge : c.send.iss.val ≤ c.send.una.val) (huna_le_max : c.send.una.val ≤ c.send.max.val)
    (hmax_lim : c.send.max.val ≤ seq.LIMIT.val) (huna_lim : c.send.una.val < seq.LIMIT.val)
    (hrx_lim : c.recv.next.val < seq.LIMIT.val)
    (hsh : c.agreed.send_shift.val ≤ 14)
    (hwf : CongestionWf c.congestion c.cc.cubic)
    (hvalid : (RttProofs.config c.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.rtt).Bounded)
    (hflight_usize : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits)
    {step : arrive.Step} {c' : conn.Conn B E}
    (hrun : arrive.Conn.accept_ack iR iM eR eM c seg sack sack_len ack = ok (step, c'))
    (advancing : c.send.una.val < ack.val) :
    AckAdvancingKarn c c' ack := by
  obtain ⟨step0, c0, r, ⟨run, -⟩, haa, -, -, -, -, -, -, -,
      -, -, -, -, -, -, -, -, -,
      -, -, -, -, -, -, -, -, -,
      -, -, -, -, -, -, -, -, -, -,
      -, -, -, -, -, -, -, -, -, -,
      -, -, -, -, -, -, -, -, -, -,
      -, -, -, -,
      -,
      -, -, -, karn, -⟩ :=
      accept_ack_stage_core iR iM eR eM lwB lwE c seg
    sack sack_len ack hir hstate hcms hsend_buf hsacked hiss_lo hiss_hi huna_ge huna_le_max hmax_lim
    huna_lim hrx_lim hsh hwf hvalid hbound hflight_usize
  rw [hrun] at run
  have hc0 : c' = c0 := (Prod.mk.inj (TcpLayerArrive.ok_inj run)).2
  rw [← hc0] at haa
  have e := (after_ack_sender_frame iR iM eR eM r haa).1
  obtain ⟨kseq, ksent, kact⟩ := karn advancing
  refine ⟨?_, ?_, fun hact => kact ?_⟩
  · show c'.incarnation.karn.seq = _
    rw [e]; exact kseq
  · show c'.incarnation.karn.sent_at = _
    rw [e]; exact ksent
  · change c'.incarnation.karn.active = true at hact
    rw [e] at hact
    exact hact

#print axioms accept_ack_advancing_karn_spec

/-- **The RTT state after the ACK of our SYN, through `arrive_ack_with`**: as
`accept_ack_syn_observation_spec`, after `ack_of_syn`, which writes only the send window and
the cold mask. -/
theorem arrive_ack_with_syn_observation_spec
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ack : U64)
    (lifted : seq.lift_seq c.send.una seg.ack = ok ack)
    (hir : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val)
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
              c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hcms : ColdMaskSound c)
    (hsend_buf : RingWf lwB c.send_buffer)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked c.send.una.val c.send.max.val)
    (hiss_lo : seq.CYCLE.val ≤ c.send.iss.val) (hiss_hi : c.send.iss.val < seq.LIMIT.val)
    (huna_ge : c.send.iss.val ≤ c.send.una.val) (huna_le_max : c.send.una.val ≤ c.send.max.val)
    (hmax_lim : c.send.max.val ≤ seq.LIMIT.val) (huna_lim : c.send.una.val < seq.LIMIT.val)
    (hrx_lim : c.recv.next.val < seq.LIMIT.val)
    (hsh : c.agreed.send_shift.val ≤ 14)
    (hwf : CongestionWf c.congestion c.cc.cubic)
    (hvalid : (RttProofs.config c.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.rtt).Bounded)
    (hflight_usize : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits) :
    ∃ (step : arrive.Step) (c' : conn.Conn B E),
      arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (step, c') ∧
      (c.incarnation.send.una = c.incarnation.send.iss → c.send.una.val < ack.val →
        ∃ (x : conn.Conn B E) (valid : (RttProofs.config x.incarnation.rtt_config).Valid),
          x.incarnation.rtt_config = c.incarnation.rtt_config ∧
          fictionet_core.rtt.Tcp.begin_data c.incarnation.rtt = ok x.incarnation.rtt ∧
          AckRttObservation iR iM eR eM x seg.stamps ack c'.incarnation.rtt valid ∧
          x.now = c.now ∧ x.incarnation.karn = c.incarnation.karn ∧
          x.incarnation.agreed = c.incarnation.agreed ∧
          x.incarnation.send_cold.ts_offset = c.incarnation.send_cold.ts_offset) := by
  have hlim62 : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide
  obtain ⟨low, lowRun, lowVal⟩ := seq_sub0_spec c.send.una c.send.max_window
  have inside : ((ack < low) || (ack > c.send.max)) = false := by
    have below : ¬ ack < low := by
      change ¬ ack.val < low.val
      omega
    have above : ¬ ack > c.send.max := by
      change ¬ c.send.max.val < ack.val
      omega
    simp [below, above]
  have notSynReceived : c.state ≠ .SynReceived := by
    rcases hstate with h | h | h | h | h | h <;> rw [h] <;> intro e <;> cases e
  obtain ⟨wrapper, initial⟩ := TcpLayerTopCloseArriveAckOfSynSpec.arrive_ack_with_accept_spec
    iR iM eR eM c seg sack sack_len ack low lifted lowRun inside notSynReceived
  by_cases synAck : c.send.una = c.send.iss ∧ c.send.una.val < ack.val
  · obtain ⟨pos, hpos, -⟩ := ok_of_spec (lift_seq_spec c.recv.next seg.seq (by omega))
    obtain ⟨wnd, hwnd, -⟩ :=
      TcpLayerTopCloseArriveAckOfSynSpec.window_shift_spec seg.window c.agreed.send_shift hsh
    obtain ⟨cm, -, -, hcms1, hrun⟩ := initial synAck wnd pos hpos hwnd
    set mw : U64 := if wnd > c.send.max_window then wnd else c.send.max_window with hmw
    have hmwv : mw.val = max c.send.max_window.val wnd.val :=
      TcpLayerTopCloseArriveAckOfSynSpec.max_if_val wnd c.send.max_window
    have hir1 : c.send.una.val - mw.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
      have := hir.1; omega
    obtain ⟨step, c', hacc, syn⟩ :=
      accept_ack_syn_observation_spec iR iM eR eM lwB lwE
        { c with incarnation.cold_mask := cm, incarnation.send := { c.send with window := wnd, wl1 := pos, wl2 := ack, max_window := mw } }
        seg sack sack_len ack hir1 hstate hcms1 hsend_buf hsacked hiss_lo hiss_hi huna_ge
        huna_le_max hmax_lim huna_lim hrx_lim hsh hwf hvalid hbound hflight_usize
    exact ⟨step, c', hrun.trans hacc, syn⟩
  · obtain ⟨step, c', hacc, -⟩ :=
      accept_ack_syn_observation_spec iR iM eR eM lwB lwE c seg sack sack_len ack hir hstate hcms
        hsend_buf hsacked hiss_lo hiss_hi huna_ge huna_le_max hmax_lim huna_lim hrx_lim hsh hwf
        hvalid hbound hflight_usize
    exact ⟨step, c', (wrapper synAck).trans hacc, fun synEdge adv => absurd ⟨synEdge, adv⟩ synAck⟩

#print axioms arrive_ack_with_syn_observation_spec

/-- **The Karn marker after an advancing ACK through `arrive_ack_with`, in any synchronized
state, the ACK of our SYN included** (RFC 6298 section 3): `accept_ack_advancing_karn_spec`,
after `ack_of_syn` when the ACK first acknowledges our SYN, which writes only the send window
and the cold mask, not the Karn marker or the Agreed options. -/
theorem arrive_ack_with_advancing_karn_spec
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ack : U64)
    (lifted : seq.lift_seq c.send.una seg.ack = ok ack)
    (hir : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val)
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
              c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hcms : ColdMaskSound c)
    (hsend_buf : RingWf lwB c.send_buffer)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked c.send.una.val c.send.max.val)
    (hiss_lo : seq.CYCLE.val ≤ c.send.iss.val) (hiss_hi : c.send.iss.val < seq.LIMIT.val)
    (huna_ge : c.send.iss.val ≤ c.send.una.val) (huna_le_max : c.send.una.val ≤ c.send.max.val)
    (hmax_lim : c.send.max.val ≤ seq.LIMIT.val) (huna_lim : c.send.una.val < seq.LIMIT.val)
    (hrx_lim : c.recv.next.val < seq.LIMIT.val)
    (hsh : c.agreed.send_shift.val ≤ 14)
    (hwf : CongestionWf c.congestion c.cc.cubic)
    (hvalid : (RttProofs.config c.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.rtt).Bounded)
    (hflight_usize : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits)
    (advancing : c.send.una.val < ack.val) :
    ∃ (step : arrive.Step) (c' : conn.Conn B E),
      arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (step, c') ∧
      AckAdvancingKarn c c' ack := by
  have hlim62 : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide
  obtain ⟨low, lowRun, lowVal⟩ := seq_sub0_spec c.send.una c.send.max_window
  have inside : ((ack < low) || (ack > c.send.max)) = false := by
    have below : ¬ ack < low := by
      change ¬ ack.val < low.val
      omega
    have above : ¬ ack > c.send.max := by
      change ¬ c.send.max.val < ack.val
      omega
    simp [below, above]
  have notSynReceived : c.state ≠ .SynReceived := by
    rcases hstate with h | h | h | h | h | h <;> rw [h] <;> intro e <;> cases e
  obtain ⟨wrapper, initial⟩ := TcpLayerTopCloseArriveAckOfSynSpec.arrive_ack_with_accept_spec
    iR iM eR eM c seg sack sack_len ack low lifted lowRun inside notSynReceived
  by_cases synAck : c.send.una = c.send.iss ∧ c.send.una.val < ack.val
  · obtain ⟨pos, hpos, -⟩ := ok_of_spec (lift_seq_spec c.recv.next seg.seq (by omega))
    obtain ⟨wnd, hwnd, -⟩ :=
      TcpLayerTopCloseArriveAckOfSynSpec.window_shift_spec seg.window c.agreed.send_shift hsh
    obtain ⟨cm, -, -, hcms1, hrun⟩ := initial synAck wnd pos hpos hwnd
    set mw : U64 := if wnd > c.send.max_window then wnd else c.send.max_window with hmw
    have hmwv : mw.val = max c.send.max_window.val wnd.val :=
      TcpLayerTopCloseArriveAckOfSynSpec.max_if_val wnd c.send.max_window
    have hir1 : c.send.una.val - mw.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
      have := hir.1; omega
    obtain ⟨step, c', hacc, -⟩ :=
      accept_ack_syn_observation_spec iR iM eR eM lwB lwE
        { c with incarnation.cold_mask := cm, incarnation.send := { c.send with window := wnd, wl1 := pos, wl2 := ack, max_window := mw } }
        seg sack sack_len ack hir1 hstate hcms1 hsend_buf hsacked hiss_lo hiss_hi huna_ge
        huna_le_max hmax_lim huna_lim hrx_lim hsh hwf hvalid hbound hflight_usize
    exact ⟨step, c', hrun.trans hacc,
      accept_ack_advancing_karn_spec iR iM eR eM lwB lwE
        { c with incarnation.cold_mask := cm, incarnation.send := { c.send with window := wnd, wl1 := pos, wl2 := ack, max_window := mw } }
        seg sack sack_len ack hir1 hstate hcms1 hsend_buf hsacked hiss_lo hiss_hi huna_ge
        huna_le_max hmax_lim huna_lim hrx_lim hsh hwf hvalid hbound hflight_usize hacc advancing⟩
  · obtain ⟨step, c', hacc, -⟩ :=
      accept_ack_syn_observation_spec iR iM eR eM lwB lwE c seg sack sack_len ack hir hstate hcms
        hsend_buf hsacked hiss_lo hiss_hi huna_ge huna_le_max hmax_lim huna_lim hrx_lim hsh hwf
        hvalid hbound hflight_usize
    exact ⟨step, c', (wrapper synAck).trans hacc,
      accept_ack_advancing_karn_spec iR iM eR eM lwB lwE c seg sack sack_len ack hir hstate hcms
        hsend_buf hsacked hiss_lo hiss_hi huna_ge huna_le_max hmax_lim huna_lim hrx_lim hsh hwf
        hvalid hbound hflight_usize hacc advancing⟩

#print axioms arrive_ack_with_advancing_karn_spec

/-- The live `arrive_ack_with` result records where a saturated held deadline was allocated,
for any synchronized state and any in-range ACK (advancing or non-advancing, including
the initial ACK of our SYN). -/
theorem arrive_ack_with_sync_hold_source
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ack : U64)
    (lifted : seq.lift_seq c.send.una seg.ack = ok ack)
    (hir : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val)
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
              c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hcms : ColdMaskSound c)
    (hsend_buf : RingWf lwB c.send_buffer)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked c.send.una.val c.send.max.val)
    (hiss_lo : seq.CYCLE.val ≤ c.send.iss.val) (hiss_hi : c.send.iss.val < seq.LIMIT.val)
    (huna_ge : c.send.iss.val ≤ c.send.una.val) (huna_le_max : c.send.una.val ≤ c.send.max.val)
    (hmax_lim : c.send.max.val ≤ seq.LIMIT.val) (huna_lim : c.send.una.val < seq.LIMIT.val)
    (hrx_lim : c.recv.next.val < seq.LIMIT.val)
    (hsh : c.agreed.send_shift.val ≤ 14)
    (hwf : CongestionWf c.congestion c.cc.cubic)
    (hvalid : (RttProofs.config c.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.rtt).Bounded)
    (hflight_usize : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits) :
    ∃ (step : arrive.Step) (c' : conn.Conn B E),
      arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (step, c') ∧
      (c'.state ≠ .Closed → c'.state ≠ .TimeWait → AckHoldSource c c') := by
  have hlim62 : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide
  obtain ⟨low, lowRun, lowVal⟩ := seq_sub0_spec c.send.una c.send.max_window
  have inside : ((ack < low) || (ack > c.send.max)) = false := by
    have below : ¬ ack < low := by
      change ¬ ack.val < low.val
      omega
    have above : ¬ ack > c.send.max := by
      change ¬ c.send.max.val < ack.val
      omega
    simp [below, above]
  have notSynReceived : c.state ≠ .SynReceived := by
    rcases hstate with h | h | h | h | h | h <;> rw [h] <;> intro e <;> cases e
  obtain ⟨wrapper, initial⟩ := TcpLayerTopCloseArriveAckOfSynSpec.arrive_ack_with_accept_spec
    iR iM eR eM c seg sack sack_len ack low lifted lowRun inside notSynReceived
  by_cases synAck : c.send.una = c.send.iss ∧ c.send.una.val < ack.val
  · obtain ⟨pos, hpos, -⟩ := ok_of_spec (lift_seq_spec c.recv.next seg.seq (by omega))
    obtain ⟨wnd, hwnd, -⟩ :=
      TcpLayerTopCloseArriveAckOfSynSpec.window_shift_spec seg.window c.agreed.send_shift hsh
    obtain ⟨cm, -, -, hcms1, hrun⟩ := initial synAck wnd pos hpos hwnd
    set mw : U64 := if wnd > c.send.max_window then wnd else c.send.max_window with hmw
    have hmwv : mw.val = max c.send.max_window.val wnd.val :=
      TcpLayerTopCloseArriveAckOfSynSpec.max_if_val wnd c.send.max_window
    have hir1 : c.send.una.val - mw.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
      have := hir.1; omega
    obtain ⟨step, c', hacc, hold⟩ :=
      accept_ack_sync_hold_source_any iR iM eR eM lwB lwE
        { c with incarnation.cold_mask := cm, incarnation.send := { c.send with window := wnd, wl1 := pos, wl2 := ack, max_window := mw } }
        seg sack sack_len ack hir1 hstate hcms1 hsend_buf hsacked hiss_lo hiss_hi huna_ge
        huna_le_max hmax_lim huna_lim hrx_lim hsh hwf hvalid hbound hflight_usize
    exact ⟨step, c', hrun.trans hacc, hold⟩
  · obtain ⟨step, c', hacc, hold⟩ :=
      accept_ack_sync_hold_source_any iR iM eR eM lwB lwE c seg sack sack_len ack hir hstate hcms
        hsend_buf hsacked hiss_lo hiss_hi huna_ge huna_le_max hmax_lim huna_lim hrx_lim hsh hwf
        hvalid hbound hflight_usize
    exact ⟨step, c', (wrapper synAck).trans hacc, hold⟩

#print axioms arrive_ack_with_sync_hold_source

end SyncAck

#print axioms TcpLayerTopCloseArriveAckSyncSpec.accept_ack_sync_persist_spec
#print axioms TcpLayerTopCloseArriveAckSyncSpec.accept_ack_sync_retransmit_spec
#print axioms TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec
#print axioms TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_retransmit_spec
#print axioms TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_persist_spec
#print axioms TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec

end TcpLayerTopCloseArriveAckSyncSpec
