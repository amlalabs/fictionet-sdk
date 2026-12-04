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
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.AckStage.Gate.AdvanceUnaInnerGate
import TcpLayer.Lemmas.AckStage.Gate.OfRecoveryAcked
import TcpLayer.Lemmas.Close.Arrive.Ack.OfSynSpec
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Core
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Frames
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.CcSpec.CubicKMsTotalSpec
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.DupCaps.ClearLimitedTransmitTotal
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaTimers
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard

/-! # TcpLayerTopCloseArriveAckSyncSpec: stage detail, non-advancing Karn and SACK stage specs of arrive_ack_with -/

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
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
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
        (ackClocks r.retrans = ackClocks c.retrans ∨ ackClocks r.retrans = (c.now, c.now)) ∧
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
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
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
        (ackClocks r.retrans = ackClocks c.retrans ∨ ackClocks r.retrans = (c.now, c.now)) ∧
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
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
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

/-- **The resend owed and the timer-resent frontier after a non-advancing in-range ACK
through `arrive_ack_with`**: unless the row is left in fast recovery, neither moves
(`duplicate` and the SACK entry write them only on entering fast recovery or in it). -/
theorem arrive_ack_with_nonadvancing_resend_spec
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ack : U64)
    (lifted : seq.lift_seq c.send.una seg.ack = ok ack)
    (hir : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val)
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
              c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hcms : ColdMaskSound c)
    (hsend_buf : RingWf lwB c.send_buffer)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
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
      (c'.congestion.recovery ≠ .Fast →
        c'.incarnation.resend = c.incarnation.resend ∧
          c'.send_cold.timer_resent_end = c.send_cold.timer_resent_end ∧
          c'.congestion.recovery = c.congestion.recovery) := by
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
  obtain ⟨step, c', r, ⟨hacc, -⟩, after, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, frame⟩ :=
    accept_ack_stage_core iR iM eR eM lwB lwE c seg sack sack_len ack hir hstate hcms
      hsend_buf hsacked hiss_lo hiss_hi huna_ge huna_le_max hmax_lim huna_lim hrx_lim hsh hwf
      hvalid hbound hflight_usize
  obtain ⟨finalResend, finalEnd, finalCong⟩ := after_ack_resend_frame iR iM eR eM r after
  refine ⟨step, c', (wrapper synAck).trans hacc, fun notFast => ?_⟩
  have notFastR : r.congestion.recovery ≠ .Fast := by
    intro f; apply notFast
    exact (congrArg congestion.Congestion.recovery finalCong).trans f
  obtain ⟨e1, e2, e3⟩ := frame notAdvancing notFastR
  exact ⟨finalResend.trans e1, finalEnd.trans e2,
    (congrArg congestion.Congestion.recovery finalCong).trans e3⟩

#print axioms arrive_ack_with_nonadvancing_resend_spec

/-- **A non-advancing in-range ACK clears an active Karn marker only by entering fast
recovery** (RFC 6298 section 3, RFC 5681 section 3.2): `accept_ack`'s duplicate path keeps the
marker unless the third duplicate (`DuplicateFirstGuard`, outside fast recovery) starts fast
retransmit, which sets `Recovery::Fast`; the SACK and ECE steps before it keep the recovery
state (`EceAckFrame`) and `after_ack` keeps the congestion state. -/
theorem arrive_ack_with_nonadvancing_karn_cleared
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ack : U64)
    (lifted : seq.lift_seq c.send.una seg.ack = ok ack)
    (hir : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val)
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
              c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hcms : ColdMaskSound c)
    (hsend_buf : RingWf lwB c.send_buffer)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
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
      (c'.karn.active = false → c.karn.active = true →
        c'.congestion.recovery = .Fast ∧ c.congestion.recovery ≠ .Fast ∧
        c.send.iss.val < c.send.una.val) := by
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
  obtain ⟨_, before, -, -, bu, -, bi, beforeKarn, -, -, eceFrame, outcome⟩ := duplicate notAdvancing
  obtain ⟨finalKarn, -, -, -, -, -, -, finalCong, -⟩ := after_ack_sender_frame iR iM eR eM r after
  dsimp only [AckDuplicateOutcome] at outcome
  obtain ⟨-, -, untouched, fresh, -⟩ := outcome
  refine ⟨step, c', (wrapper synAck).trans hacc, fun cleared0 active => ?_⟩
  have cleared : r.karn.active = false :=
    (congrArg conn.KarnRtt.active finalKarn).symm.trans cleared0
  by_cases entry : duplicateAckTest before seg ack = true ∧ DuplicateFirstGuard before seg.window
  · obtain ⟨-, -, -, -, fast, -⟩ := fresh entry.1 entry.2
    refine ⟨by rw [finalCong]; exact fast, ?_⟩
    have guard := entry.2.2.2.1
    obtain ⟨-, -, sameRecovery, -⟩ := eceFrame
    refine ⟨fun hc => guard (sameRecovery.trans hc), ?_⟩
    have d := entry.1
    simp only [duplicateAckTest, Bool.and_eq_true, decide_eq_true_eq] at d
    have hlt : before.send.iss.val < before.send.una.val := d.2
    rw [bu, bi] at hlt
    exact hlt
  · have same : r.karn.active = before.karn.active := by
      apply untouched
      by_cases d : duplicateAckTest before seg ack = true
      · exact Or.inr (fun g => entry ⟨d, g⟩)
      · exact Or.inl d
    rw [same, beforeKarn] at cleared
    rw [cleared] at active
    cases active

#print axioms arrive_ack_with_nonadvancing_karn_cleared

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
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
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
      AckSackStage iR iM eR eM lwE c r seg ack sack sack_len ∧ AckStall c c' ack ∧
      c'.send.iss = c.send.iss ∧
      c'.send.una = (if c.send.una.val < ack.val then ack else c.send.una) ∧
      c'.send.max = c.send.max ∧ c'.congestion = r.congestion ∧ c'.ecn = r.ecn := by
  have finalStall {before row final : conn.Conn B E} {step : arrive.Step}
      (after : arrive.Conn.after_ack iR iM eR eM row = ok (step, final))
      (stall : AckStall before row ack) : AckStall before final ack := by
    obtain ⟨_, window, time, count, _⟩ := after_ack_sender_frame iR iM eR eM row after
    have r1 := after_ack_r1_frame iR iM eR eM row after
    unfold AckStall
    rw [window, time, count, r1]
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
    obtain ⟨cm, hrefresh, -, hcms1, hrun⟩ := initial synAck wnd pos hpos hwnd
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
    obtain ⟨_, _, bitEq⟩ := TcpLayerTopAckStageGate.refresh_gate iR iM eR eM _ _ hrefresh
    obtain ⟨_, _, iwEq⟩ := TcpLayerTopAckStageGate.refresh_gate_iw iR iM eR eM _ _ hrefresh
    have stage' : AckSackStage iR iM eR eM lwE c r seg ack sack sack_len := by
      unfold AckSackStage at stage ⊢
      dsimp only at stage ⊢
      obtain ⟨p1, p2, p3, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16,
        z17, z18, z19, z20, z21, z22, z23, z24, z25, z26, z27, initialIss, initialBit, prepBit, prepWindow⟩ := stage
      exact ⟨p1, p2, p3, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17,
        z18, z19, z20, z21, z22, z23, z24, z25, fun hl => z26 (hl.of_eq rfl bitEq), z27,
        initialIss, initialBit, prepBit.trans iwEq, prepWindow⟩
    exact ⟨step, c', r, hrun.trans run, after, stage', finalStall after original,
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

end SyncAck

end TcpLayerTopCloseArriveAckSyncSpec
