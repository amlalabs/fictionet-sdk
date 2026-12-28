import TcpLayer.Effect.Arrive.AckOfSyn
import TcpLayer.Lemmas.Row.Edge.Taken
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.InRange
import TcpLayer.Lemmas.Arrive.AdvanceUnaColdAckStorage
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Conn.RtoMs
import TcpLayer.Effect.Arrive.ArriveAckWith

/-! # Synchronized TCP acknowledgment and retransmission proofs -/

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

/-- Execute the accepted ACK on the row produced by the SYN acknowledgment. -/
theorem accept_ack_after_syn_spec
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sackLen : U8) (ack : U64)
    (advancing : c.send.una.val < ack.val) (ackMax : ack.val ≤ c.send.max.val)
    (opened : c.state = .Established ∨ c.state = .FinWait1)
    (mask : ColdMaskSound c) (ring : RingWf lwB c.send_buffer)
    (flightWf : PlanningFlightWf lwE c)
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
    c seg sack sackLen ack inRange state mask ring flightWf board issFloor (unaFloor.trans_lt unaLimit)
    unaFloor unaMax (Nat.le_of_lt maxLimit) unaLimit recvLimit shift congestionOk rttConfig rtt flight
  have inRangeFacts := frame
  have nextMask := inRangeFacts.cold_mask_sound
  have receiving := inRangeFacts.recv_kept
  have afterAck := inRangeFacts.fin_transition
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

/-- The ACK of our SYN on a synchronized row other than TIME-WAIT (SND.UNA = ISS < SEG.ACK, a
CLOSE in SYN-RECEIVED having moved the row on): `ack_of_syn` takes the window from the
segment (RFC 9293 section 3.10.7.4, SYN-RECEIVED), then `accept_ack` runs on that row. -/
private theorem arrive_ack_with_sync_take_spec
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8)
    (ack : U64) (hack : seq.lift_seq c.send.una seg.ack = ok ack)
    (hin : TcpEffect.AckInside c ack)
    (hir : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val)
    (ht : c.send.una = c.send.iss ∧ c.send.una.val < ack.val)
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
              c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hsend_buf : RingWf lwB c.send_buffer)
    (flightWf : PlanningFlightWf lwE c)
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
    ∃ (step : arrive.Step) (c' : conn.Conn B E),
      arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (step, c') ∧
      (
        AckInRange iR iM eR eM lwB lwE c c' seg ack step) ∧
      (c.send.una.val < ack.val → ack.val < c.send.max.val →
        c'.state ≠ .Closed → c'.state ≠ .TimeWait →
        AckRtoArmed c c') ∧
      (PersistWaited c c' ∨ c'.timers.persist = seq.FAR) ∧
      (c.state ≠ .Closing → c.state ≠ .LastAck → c'.timers.ack = c.timers.ack) ∧
      -- A retained closing timer keeps its flag and exact wake time.
      (c.state ≠ .Closing → c.state ≠ .LastAck →
        ((c.state ≠ .FinWait1 ∨ c'.state ≠ .FinWait2 ∨ c'.orphaned = false) →
          c'.timers.time_wait = c.timers.time_wait ∧ c'.incarnation.tw_at_far = c.incarnation.tw_at_far) ∧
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
              c'.send.window.val = TcpEffect.offeredWindow c.agreed.send_shift seg ∧
              c'.send.wl1 = pos ∧ c'.send.wl2 = ack ∧
              TcpLayerEdge.Took c.send c'.send ack (TcpEffect.offeredWindow c.agreed.send_shift seg)) ∧
            (¬ (c.send.una = c.send.iss ∧ c.send.una.val < ack.val) →
              (TcpProtoSpec.lt32 (UInt32.ofNat c.send.wl1.val) (UInt32.ofNat pos.val) ||
                (decide (UInt32.ofNat c.send.wl1.val = UInt32.ofNat pos.val) &&
                 TcpProtoSpec.le32 (UInt32.ofNat c.send.wl2.val) (UInt32.ofNat ack.val))) = false →
              c'.send.window.val = (if c.send.wl1 = pos ∧ c.send.wl2 = ack then c.send.window.val
                else c.send.window.val - (ack.val - c.send.una.val)) ∧
              c'.send.wl1 = c.send.wl1 ∧ c'.send.wl2 = c.send.wl2 ∧
              TcpLayerEdge.Left c.send c'.send ack (TcpEffect.offeredWindow c.agreed.send_shift seg))) ∧
        (ack.val < c.send.una.val →
          c'.send.window = c.send.window ∧ c'.send.wl1 = c.send.wl1 ∧ c'.send.wl2 = c.send.wl2 ∧
          TcpLayerEdge.Same c.send c'.send) ∧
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
      (c.state = .Established → PersistWaited c c') ∧
      AckProbeAnswer c c' ∧ c'.congestion.repair = c.congestion.repair ∧
      c'.congestion.mss = c.congestion.mss := by
  have hlim62 : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
  have hns : c.state ≠ .SynReceived := by
    rcases hstate with h | h | h | h | h | h <;> rw [h] <;> intro e <;> cases e
  obtain ⟨-, ht_run⟩ :=
    TcpLayerTopCloseArriveAckOfSynSpec.arrive_ack_with_accept_spec iR iM eR eM c seg sack sack_len
      ack hack hin hns
  obtain ⟨pos, hpos, -⟩ := ok_of_spec (lift_seq_spec c.recv.next seg.seq (by omega))
  obtain ⟨wnd, hwnd, hwndv⟩ :=
    TcpEffect.offered_by_val iR iM eR eM c seg hsh
  change wnd.val = TcpEffect.offeredWindow c.agreed.send_shift seg at hwndv
  obtain ⟨cm, -, hdef1, hcms1, hrun⟩ := ht_run ht wnd pos hpos hwnd
  set mw : U64 := if wnd > c.send.max_window then wnd else c.send.max_window with hmw
  have hmwv : mw.val = max c.send.max_window.val wnd.val :=
    TcpLayerTopCloseArriveAckOfSynSpec.max_if_val wnd c.send.max_window
  have hir1 : c.send.una.val - mw.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    have := hir.1; omega
  have hmax_eq : max mw.val (TcpEffect.offeredWindow c.agreed.send_shift seg) =
      max c.send.max_window.val (TcpEffect.offeredWindow c.agreed.send_shift seg) := by
    omega
  have hnot_low : ¬ ack.val < c.send.una.val := Nat.lt_asymm ht.2
  have hnewer : (TcpProtoSpec.lt32 (UInt32.ofNat pos.val) (UInt32.ofNat pos.val) ||
      (decide (UInt32.ofNat pos.val = UInt32.ofNat pos.val) &&
       TcpProtoSpec.le32 (UInt32.ofNat ack.val) (UInt32.ofNat ack.val))) = true := by
    simp [TcpProtoSpec.le32]
  obtain ⟨step, c', hacc, hin', harmed, hpers, hAck, hTimeWait, hwin, _, _, _, _, _, hExactPersist,
      hProbe, _, _, repair, mss⟩ :=
    accept_ack_sync_detail_spec iR iM eR eM lwB lwE
    { c with incarnation.cold_mask := cm, incarnation.congestion := TcpEffect.initialThreshold c.incarnation.congestion, incarnation.send := { TcpEffect.ackOfSynSend c.send wnd pos ack with max_window := mw } }
    seg sack sack_len ack hir1 hstate hcms1 hsend_buf ⟨flightWf.bounds, flightWf.beforeSyn⟩ hsacked hiss_lo hiss_hi huna_ge
    huna_le_max hmax_lim huna_lim hrx_lim hsh hwf hvalid hbound hflight_usize
  dsimp only at hin'
  obtain ⟨hup, -, hbadv, hbkeep⟩ := hwin
  have a2' : (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (match c'.state with | .Closed => 0 | _ => (c.cold_mask.val &&& conn.COLD_DEFERRED.val)) := by
    have deferred := hin'.deferred_mask
    change (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (match c'.state with | .Closed => 0 | _ => (cm.val &&& conn.COLD_DEFERRED.val)) at deferred
    rw [deferred, hdef1]
  have a14' : c'.send.max_window.val =
      max c.send.max_window.val (TcpEffect.offeredWindow c.agreed.send_shift seg) := by
    rw [hin'.max_window_after, hmax_eq]
  have hwin' : c.send.una.val ≤ ack.val →
      ∃ pos : U64, seq.lift_seq c.recv.next seg.seq = ok pos ∧
        ((c.send.una = c.send.iss ∧ c.send.una.val < ack.val) ∨
          (TcpProtoSpec.lt32 (UInt32.ofNat c.send.wl1.val) (UInt32.ofNat pos.val) ||
            (decide (UInt32.ofNat c.send.wl1.val = UInt32.ofNat pos.val) &&
             TcpProtoSpec.le32 (UInt32.ofNat c.send.wl2.val) (UInt32.ofNat ack.val))) = true →
          c'.send.window.val = TcpEffect.offeredWindow c.agreed.send_shift seg ∧
          c'.send.wl1 = pos ∧ c'.send.wl2 = ack ∧
              TcpLayerEdge.Took c.send c'.send ack (TcpEffect.offeredWindow c.agreed.send_shift seg)) ∧
        (¬ (c.send.una = c.send.iss ∧ c.send.una.val < ack.val) →
          (TcpProtoSpec.lt32 (UInt32.ofNat c.send.wl1.val) (UInt32.ofNat pos.val) ||
            (decide (UInt32.ofNat c.send.wl1.val = UInt32.ofNat pos.val) &&
             TcpProtoSpec.le32 (UInt32.ofNat c.send.wl2.val) (UInt32.ofNat ack.val))) = false →
          c'.send.window.val = (if c.send.wl1 = pos ∧ c.send.wl2 = ack then c.send.window.val
            else c.send.window.val - (ack.val - c.send.una.val)) ∧
          c'.send.wl1 = c.send.wl1 ∧ c'.send.wl2 = c.send.wl2 ∧
              TcpLayerEdge.Left c.send c'.send ack (TcpEffect.offeredWindow c.agreed.send_shift seg)) := by
    intro hle
    obtain ⟨pos', hpos', hT, -⟩ := hup hle
    have hpp : pos' = pos := by
      rw [hpos] at hpos'
      exact (Result.ok_injective hpos').symm
    subst hpp
    obtain ⟨a, b, d⟩ := hT hnewer
    exact ⟨pos', hpos, fun _ => ⟨a, b, d.1, d.2.of_ack_of_syn hwndv⟩, fun hn => absurd ht hn⟩
  exact ⟨step, c', hrun.trans hacc,
    {
      cold_mask_sound := hin'.cold_mask_sound
      deferred_mask := a2'
      congestion_wf := hin'.congestion_wf
      rtt_bounded := hin'.rtt_bounded
      rtt_config_kept := hin'.rtt_config_kept
      next_rtt_config_kept := hin'.next_rtt_config_kept
      send_ring := hin'.send_ring
      send_storage_length := hin'.send_storage_length
      sacked_runs := hin'.sacked_runs
      sack_storage_length := hin'.sack_storage_length
      iss_kept := hin'.iss_kept
      una_after := hin'.una_after
      max_kept := hin'.max_kept
      next_after := hin'.next_after
      max_window_after := a14'
      recv_kept := hin'.recv_kept
      clock_kept := hin'.clock_kept
      ends_kept := hin'.ends_kept
      agreed_kept := hin'.agreed_kept
      tx_base_sum_kept := hin'.tx_base_sum_kept
      tx_max_len_kept := hin'.tx_max_len_kept
      nagle_kept := hin'.nagle_kept
      idle_kept := hin'.idle_kept
      ts_recent_kept := hin'.ts_recent_kept
      last_ack_sent_kept := hin'.last_ack_sent_kept
      last_send_kept := hin'.last_send_kept
      ack_delay_kept := hin'.ack_delay_kept
      opened_kept := hin'.opened_kept
      isn_kept := hin'.isn_kept
      probes_unanswered_kept := hin'.probes_unanswered_kept
      bound_kept := hin'.bound_kept
      reset_kept := hin'.reset_kept
      keep_alive_ms_kept := hin'.keep_alive_ms_kept
      user_timeout_ms_kept := hin'.user_timeout_ms_kept
      last_heard_kept := hin'.last_heard_kept
      keep_alive_from_kept := hin'.keep_alive_from_kept
      soft_error_kept := hin'.soft_error_kept
      generation_kept := hin'.generation_kept
      tos_kept := hin'.tos_kept
      hop_limit_kept := hin'.hop_limit_kept
      challenge_kept := hin'.challenge_kept
      recv_cold_kept := hin'.recv_cold_kept
      algorithm_kept := hin'.algorithm_kept
      offer_timestamps_kept := hin'.offer_timestamps_kept
      settings_kept := hin'.settings_kept
      orphaned_kept := hin'.orphaned_kept
      r2_ms_kept := hin'.r2_ms_kept
      r2_syn_ms_kept := hin'.r2_syn_ms_kept
      probe_seen_kept := hin'.probe_seen_kept
      negative_advice_kept := hin'.negative_advice_kept
      urgent_send_kept := hin'.urgent_send_kept
      path_mss_kept := hin'.path_mss_kept
      ts_bytes_at_kept := hin'.ts_bytes_at_kept
      ts_bytes_kept := hin'.ts_bytes_kept
      ts_bytes_offset_kept := hin'.ts_bytes_offset_kept
      ecn_enabled_kept := hin'.ecn_enabled_kept
      ece_owed_kept := hin'.ece_owed_kept
      has_rx_ack_window := hin'.has_rx_ack_window
      last_rx_ack_window := hin'.last_rx_ack_window
      flight_stage := by
        obtain ⟨beforeFin, post, owed⟩ := hin'.flight_stage
        exact ⟨beforeFin, post.of_before_reads rfl rfl rfl, owed⟩
      receive_storage := hin'.receive_storage
      fin_transition := hin'.fin_transition
    }, harmed, hpers, hAck, hTimeWait,
    ⟨hwin', fun hlt => absurd hlt hnot_low, hbadv, hbkeep⟩, hExactPersist, hProbe, repair, mss⟩

/-- Total spec for `arrive.Conn.arrive_ack_with` on any non-`TimeWait`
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
    (flightWf : PlanningFlightWf lwE c)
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
    ∃ (ack : U64) (step : arrive.Step) (c' : conn.Conn B E),
      arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (step, c') ∧
      seq.lift_seq c.send.una seg.ack = ok ack ∧
      -- Out-of-range ACK
      (¬ TcpEffect.AckInside c ack →
        step = .Drop ∧ c' = TcpEffect.dropBadAckRow c seg) ∧
      -- In-range ACK: core invariants and exact post-`after_ack` transitions
      (TcpEffect.AckInside c ack →
        AckInRange iR iM eR eM lwB lwE c c' seg ack step) ∧
      (c.send.una.val < ack.val → ack.val < c.send.max.val →
        c'.state ≠ .Closed → c'.state ≠ .TimeWait →
        AckRtoArmed c c') ∧
      (PersistWaited c c' ∨ c'.timers.persist = seq.FAR) ∧
      (c.state ≠ .Closing → c.state ≠ .LastAck → c'.timers.ack = c.timers.ack) ∧
      -- A retained closing timer keeps its flag and exact wake time.
      (c.state ≠ .Closing → c.state ≠ .LastAck →
        ((c.state ≠ .FinWait1 ∨ c'.state ≠ .FinWait2 ∨ c'.orphaned = false) →
          c'.timers.time_wait = c.timers.time_wait ∧ c'.incarnation.tw_at_far = c.incarnation.tw_at_far) ∧
        (c'.timers.wake.val = min c'.timers.retransmit.val
          (min c'.timers.ack.val (min c'.timers.time_wait.val
            (min c'.timers.persist.val c'.timers.idle.val))) ∨
         c'.timers = c.timers)) ∧
      -- In-range ACK: SND.WND, SND.WL1, SND.WL2 (taken from the segment when the ACK
      -- acknowledges our SYN, SND.UNA = ISS < SEG.ACK, as RFC 9293 section 3.10.7.4
      -- SYN-RECEIVED says, or when SND.UNA ≤ SEG.ACK and it is newer than the last
      -- update; else unchanged), and the send buffer after `advance_una_inner`.
      (TcpEffect.AckInside c ack →
        (c.send.una.val ≤ ack.val →
          ∃ pos : U64, seq.lift_seq c.recv.next seg.seq = ok pos ∧
            ((c.send.una = c.send.iss ∧ c.send.una.val < ack.val) ∨
              (TcpProtoSpec.lt32 (UInt32.ofNat c.send.wl1.val) (UInt32.ofNat pos.val) ||
                (decide (UInt32.ofNat c.send.wl1.val = UInt32.ofNat pos.val) &&
                 TcpProtoSpec.le32 (UInt32.ofNat c.send.wl2.val) (UInt32.ofNat ack.val))) = true →
              c'.send.window.val = TcpEffect.offeredWindow c.agreed.send_shift seg ∧
              c'.send.wl1 = pos ∧ c'.send.wl2 = ack ∧
              TcpLayerEdge.Took c.send c'.send ack (TcpEffect.offeredWindow c.agreed.send_shift seg)) ∧
            (¬ (c.send.una = c.send.iss ∧ c.send.una.val < ack.val) →
              (TcpProtoSpec.lt32 (UInt32.ofNat c.send.wl1.val) (UInt32.ofNat pos.val) ||
                (decide (UInt32.ofNat c.send.wl1.val = UInt32.ofNat pos.val) &&
                 TcpProtoSpec.le32 (UInt32.ofNat c.send.wl2.val) (UInt32.ofNat ack.val))) = false →
              c'.send.window.val = (if c.send.wl1 = pos ∧ c.send.wl2 = ack then c.send.window.val
                else c.send.window.val - (ack.val - c.send.una.val)) ∧
              c'.send.wl1 = c.send.wl1 ∧ c'.send.wl2 = c.send.wl2 ∧
              TcpLayerEdge.Left c.send c'.send ack (TcpEffect.offeredWindow c.agreed.send_shift seg))) ∧
        (ack.val < c.send.una.val →
          c'.send.window = c.send.window ∧ c'.send.wl1 = c.send.wl1 ∧ c'.send.wl2 = c.send.wl2 ∧
          TcpLayerEdge.Same c.send c'.send) ∧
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
        TcpEffect.AckInside c ack →
        ¬ c.send.una.val < ack.val →
        c'.rtt = c.rtt ∧ c'.reopen = c.reopen ∧
        (c'.send_cold.urgent = c.send_cold.urgent ∧
          c'.send_cold.urgent_active = c.send_cold.urgent_active) ∧
        ((c'.timers.retransmit = c.timers.retransmit ∨
           c'.timers.retransmit = core.num.U64.saturating_add c.now (TcpEffect.rtoMs c)) ∧
          (c.timers.retransmit ≠ seq.FAR →
            c.timers.retransmit.val ≤ c'.timers.retransmit.val)) ∧
        StallClocks c.now c.retrans c'.retrans ∧
        (c'.retrans.probe_since = c.retrans.probe_since ∨ c'.retrans.probe_since = seq.FAR) ∧
        (c'.retrans.retry_since = c.retrans.retry_since ∨ c'.retrans.retry_since = c.now) ∧
        (c.idle = .Off → c'.timers.idle = c.timers.idle ∧ c'.keep_alive_at = c.keep_alive_at ∧
          c'.user_timeout_at = c.user_timeout_at) ∧
        (c.idle = .On → c'.keep_alive_at = keepAliveVal c' ∧ c'.user_timeout_at = userTimeoutVal c' ∧
          c'.timers.idle.val = min (keepAliveVal c').val (userTimeoutVal c').val)) ∧
      (c.state ≠ .FinWait1 → c.state ≠ .Closing → c.state ≠ .LastAck →
        TcpEffect.AckInside c ack →
        ¬ c.send.una.val < ack.val →
        ∃ (mw : U64) (before : conn.Conn B E),
          mw.val = max c.send.max_window.val (TcpEffect.offeredWindow c.agreed.send_shift seg) ∧
          (do
            let initialRow := { c with incarnation.send := { c.send with max_window := mw }, recovery_exit := none }
            let (prepared, _) ← if (sack_len > 0#u8) &&
                (match c.agreed.sack with | .Off => false | .On => true) then
              do
                let (found, next) ← arrive.Conn.ingest_sack_blocks iR iM eR eM initialRow sack sack_len
                  (((c.send.una ≤ ack) && (ack ≤ c.send.max)) &&
                    ((!(match c.congestion.recovery with | .Fast => true | _ => false)) ||
                      (ack > c.congestion.recover))) ack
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
          AckRttObservation iR iM eR eM c seg.stamps c.incarnation.send.una ack c'.rtt hvalid) ∧
      (c.state = .Established → PersistWaited c c') ∧
      c'.congestion.repair = c.congestion.repair := by
  have hlim62 : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
  obtain ⟨ack, hack, _⟩ := ok_of_spec (lift_seq_spec c.send.una seg.ack (by omega))
  have hlowWin : c.send.una.val - c.send.max_window.val ≤ TcpEffect.ackLow c :=
    TcpEffect.window_low_le_ackLow c
  by_cases hoor : ¬ TcpEffect.AckInside c ack
  · have hoor_p : ack.val < TcpEffect.ackLow c ∨ c.send.max.val < ack.val := by
      by_contra hn; exact hoor ⟨by omega, (by omega : ack.val ≤ c.send.max.val)⟩
    have hframe := TcpEffect.dropBadAckRow_frame c seg
    refine ⟨ack, .Drop, TcpEffect.dropBadAckRow c seg, ?_, hack,
      fun _ => ⟨rfl, rfl⟩, (fun h => absurd h hoor),
      (fun advancing sent => absurd (.of_advancing huna_ge advancing (Nat.le_of_lt sent)) hoor),
      Or.inl (.of_eq (by rw [hframe])), (fun _ _ => by rw [hframe]),
      (fun _ _ => ⟨fun _ => ⟨by rw [hframe], by rw [hframe]⟩, Or.inr (by rw [hframe])⟩),
      (fun h => absurd h hoor),
      (fun _ _ _ h _ => absurd h hoor), (fun _ _ _ h _ => absurd h hoor),
      (fun _ _ _ go => by cases go), (fun _ => .of_eq (by rw [hframe])), by rw [hframe]⟩
    exact (TcpEffect.arrive_ack_with_effect iR iM eR eM c seg sack sack_len _).mpr (.drop hack hoor fun _ => by
      show c.send.iss.val + 1 < _; omega)
  · have hin : TcpEffect.AckInside c ack := Classical.not_not.mp hoor
    have hir : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val :=
      ⟨Nat.le_trans hlowWin hin.low, hin.high⟩
    by_cases ht : c.send.una = c.send.iss ∧ c.send.una.val < ack.val
    · -- The ACK of our SYN: `ack_of_syn` takes the window, then `accept_ack`.
      obtain ⟨step, c', hrun, hbig, harmed, hpers, hAck, hTimeWait, hwin, hExactPersist, _, repair, _⟩ :=
        arrive_ack_with_sync_take_spec iR iM eR eM
        lwB lwE c seg sack sack_len ack hack hin hir ht hstate hsend_buf flightWf hsacked
        hiss_lo hiss_hi huna_ge huna_le_max hmax_lim huna_lim hrx_lim hsh hwf hvalid hbound
        hflight_usize
      exact ⟨ack, step, c', hrun, hack, (fun h => absurd hin h), fun _ => hbig, harmed, hpers,
        hAck, hTimeWait, (fun _ => hwin),
        (fun _ _ _ _ e => absurd ht.2 e), (fun _ _ _ _ e => absurd ht.2 e),
        (fun _ data _ _ => by rw [ht.1] at data; exact (Nat.lt_irrefl _ data).elim), hExactPersist, repair⟩
    · -- Any other ACK: `accept_ack` on the row as it is.
      have hns : c.state ≠ .SynReceived := by
        rcases hstate with h | h | h | h | h | h <;> rw [h] <;> intro e <;> cases e
      obtain ⟨hnt_run, -⟩ :=
        TcpLayerTopCloseArriveAckOfSynSpec.arrive_ack_with_accept_spec iR iM eR eM c seg sack
          sack_len ack hack hin hns
      obtain ⟨step, c', hacc, hin', harmed, hpers, hAck, hTimeWait, hwin, hSame, hDuplicate, hKarn,
          _, _, hExactPersist, _, _, _, repair, _⟩ :=
        accept_ack_sync_detail_spec iR iM eR eM lwB lwE
        c seg sack sack_len ack hir hstate hcms hsend_buf flightWf hsacked hiss_lo hiss_hi huna_ge
        huna_le_max hmax_lim huna_lim hrx_lim hsh hwf hvalid hbound hflight_usize
      obtain ⟨hup, hlow', hbadv, hbkeep⟩ := hwin
      refine ⟨ack, step, c', (hnt_run ht).trans hacc, hack, (fun h => absurd hin h),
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
    (flightWf : PlanningFlightWf lwE c)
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
    {step : arrive.Step} {c' : conn.Conn B E}
    (hrun : arrive.Conn.accept_ack iR iM eR eM c seg sack sack_len ack = ok (step, c')) :
    AckProbeAnswer c c' := by
  obtain ⟨step', c'', hacc, _, _, _, _, _, _, _, _, _, _, _, _, hP, _⟩ :=
    accept_ack_sync_detail_spec iR iM eR eM lwB lwE
    c seg sack sack_len ack hir hstate hcms hsend_buf flightWf hsacked hiss_lo hiss_hi huna_ge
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
    (flightWf : PlanningFlightWf lwE c)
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
    {step : arrive.Step} {c' : conn.Conn B E}
    (hrun : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (step, c')) :
    (c'.probe_answered = c.probe_answered ∨
      (c'.probe_answered = conn.Answered.Yes ∧ c.retrans.probe_seen = true)) ∧
    (step = .Go → c'.send.iss.val < c'.send.una.val →
      c'.send.window = 0#u64 → c.retrans.probe_seen = true →
      c'.probe_answered = conn.Answered.Yes) ∧
    c'.congestion.mss = c.congestion.mss := by
  have hlim62 : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
  obtain ⟨ack, hack, _⟩ := ok_of_spec (lift_seq_spec c.send.una seg.ack (by omega))
  by_cases hoor : ¬ TcpEffect.AckInside c ack
  · have hdrop : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len =
        ok (.Drop, TcpEffect.dropBadAckRow c seg) :=
      (TcpEffect.arrive_ack_with_effect iR iM eR eM c seg sack sack_len _).mpr (.drop hack hoor fun _ => by
      show c.send.iss.val + 1 < _; omega)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj (hrun.symm.trans hdrop))
    have hframe := TcpEffect.dropBadAckRow_frame c seg
    exact ⟨Or.inl (by rw [hframe]), (fun h => by cases h), by rw [hframe]⟩
  · have hin : TcpEffect.AckInside c ack := Classical.not_not.mp hoor
    have hir : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val :=
      ⟨Nat.le_trans (TcpEffect.window_low_le_ackLow c) hin.low, hin.high⟩
    by_cases ht : c.send.una = c.send.iss ∧ c.send.una.val < ack.val
    · obtain ⟨step', c'', hrun', _, _, _, _, _, _, _, hP, _, hM⟩ := arrive_ack_with_sync_take_spec iR iM eR eM
        lwB lwE c seg sack sack_len ack hack hin hir ht hstate hsend_buf flightWf hsacked
        hiss_lo hiss_hi huna_ge huna_le_max hmax_lim huna_lim hrx_lim hsh hwf hvalid hbound
        hflight_usize
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj (hrun.symm.trans hrun'))
      exact ⟨hP.1, fun _ => hP.2, hM⟩
    · have hns : c.state ≠ .SynReceived := by
        rcases hstate with h | h | h | h | h | h <;> rw [h] <;> intro e <;> cases e
      obtain ⟨hnt_run, -⟩ :=
        TcpLayerTopCloseArriveAckOfSynSpec.arrive_ack_with_accept_spec iR iM eR eM c seg sack
          sack_len ack hack hin hns
      obtain ⟨step', c'', hacc, _, _, _, _, _, _, _, _, _, _, _, _, hP, _, _, _, hM⟩ :=
        accept_ack_sync_detail_spec iR iM eR eM lwB lwE
        c seg sack sack_len ack hir hstate hcms hsend_buf flightWf hsacked hiss_lo hiss_hi huna_ge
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
    (flightWf : PlanningFlightWf lwE c)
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
    ∃ (ack : U64) (step : arrive.Step) (c' : conn.Conn B E),
      arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (step, c') ∧
      seq.lift_seq c.send.una seg.ack = ok ack ∧
      -- Out-of-range ACK
      (¬ TcpEffect.AckInside c ack →
        step = .Drop ∧ c' = TcpEffect.dropBadAckRow c seg) ∧
      -- In-range ACK: core invariants and exact post-`after_ack` transitions
      (TcpEffect.AckInside c ack →
        AckInRange iR iM eR eM lwB lwE c c' seg ack step) ∧
      (c.send.una.val < ack.val → ack.val < c.send.max.val →
        c'.state ≠ .Closed → c'.state ≠ .TimeWait →
        AckRtoArmed c c') ∧
      (PersistWaited c c' ∨ c'.timers.persist = seq.FAR) ∧
      -- In-range ACK: SND.WND, SND.WL1, SND.WL2 (taken from the segment when the ACK
      -- acknowledges our SYN, SND.UNA = ISS < SEG.ACK, as RFC 9293 section 3.10.7.4
      -- SYN-RECEIVED says, or when SND.UNA ≤ SEG.ACK and it is newer than the last
      -- update; else unchanged), and the send buffer after `advance_una_inner`.
      (TcpEffect.AckInside c ack →
        (c.send.una.val ≤ ack.val →
          ∃ pos : U64, seq.lift_seq c.recv.next seg.seq = ok pos ∧
            ((c.send.una = c.send.iss ∧ c.send.una.val < ack.val) ∨
              (TcpProtoSpec.lt32 (UInt32.ofNat c.send.wl1.val) (UInt32.ofNat pos.val) ||
                (decide (UInt32.ofNat c.send.wl1.val = UInt32.ofNat pos.val) &&
                 TcpProtoSpec.le32 (UInt32.ofNat c.send.wl2.val) (UInt32.ofNat ack.val))) = true →
              c'.send.window.val = TcpEffect.offeredWindow c.agreed.send_shift seg ∧
              c'.send.wl1 = pos ∧ c'.send.wl2 = ack ∧
              TcpLayerEdge.Took c.send c'.send ack (TcpEffect.offeredWindow c.agreed.send_shift seg)) ∧
            (¬ (c.send.una = c.send.iss ∧ c.send.una.val < ack.val) →
              (TcpProtoSpec.lt32 (UInt32.ofNat c.send.wl1.val) (UInt32.ofNat pos.val) ||
                (decide (UInt32.ofNat c.send.wl1.val = UInt32.ofNat pos.val) &&
                 TcpProtoSpec.le32 (UInt32.ofNat c.send.wl2.val) (UInt32.ofNat ack.val))) = false →
              c'.send.window.val = (if c.send.wl1 = pos ∧ c.send.wl2 = ack then c.send.window.val
                else c.send.window.val - (ack.val - c.send.una.val)) ∧
              c'.send.wl1 = c.send.wl1 ∧ c'.send.wl2 = c.send.wl2 ∧
              TcpLayerEdge.Left c.send c'.send ack (TcpEffect.offeredWindow c.agreed.send_shift seg))) ∧
        (ack.val < c.send.una.val →
          c'.send.window = c.send.window ∧ c'.send.wl1 = c.send.wl1 ∧ c'.send.wl2 = c.send.wl2 ∧
          TcpLayerEdge.Same c.send c'.send) ∧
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
      hstate hcms hsend_buf flightWf hsacked hiss_lo hiss_hi huna_ge huna_le_max hmax_lim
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
    (flightWf : PlanningFlightWf lwE c)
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
    ∃ (ack : U64) (step : arrive.Step) (c' : conn.Conn B E),
      arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (step, c') ∧
      seq.lift_seq c.send.una seg.ack = ok ack ∧
      -- Out-of-range ACK
      (¬ TcpEffect.AckInside c ack →
        step = .Drop ∧ c' = TcpEffect.dropBadAckRow c seg) ∧
      -- In-range ACK: core invariants and exact post-`after_ack` transitions
      (TcpEffect.AckInside c ack →
        AckInRange iR iM eR eM lwB lwE c c' seg ack step) ∧
      (PersistWaited c c' ∨ c'.timers.persist = seq.FAR) ∧
      -- In-range ACK: SND.WND, SND.WL1, SND.WL2 (taken from the segment when the ACK
      -- acknowledges our SYN, SND.UNA = ISS < SEG.ACK, as RFC 9293 section 3.10.7.4
      -- SYN-RECEIVED says, or when SND.UNA ≤ SEG.ACK and it is newer than the last
      -- update; else SND.WL1 and SND.WL2 unchanged and SND.WND shrunk by the octets
      -- acknowledged unless they already name this segment, as `take_window` does), and
      -- the send buffer after `advance_una_inner`.
      (TcpEffect.AckInside c ack →
        (c.send.una.val ≤ ack.val →
          ∃ pos : U64, seq.lift_seq c.recv.next seg.seq = ok pos ∧
            ((c.send.una = c.send.iss ∧ c.send.una.val < ack.val) ∨
              (TcpProtoSpec.lt32 (UInt32.ofNat c.send.wl1.val) (UInt32.ofNat pos.val) ||
                (decide (UInt32.ofNat c.send.wl1.val = UInt32.ofNat pos.val) &&
                 TcpProtoSpec.le32 (UInt32.ofNat c.send.wl2.val) (UInt32.ofNat ack.val))) = true →
              c'.send.window.val = TcpEffect.offeredWindow c.agreed.send_shift seg ∧
              c'.send.wl1 = pos ∧ c'.send.wl2 = ack ∧
              TcpLayerEdge.Took c.send c'.send ack (TcpEffect.offeredWindow c.agreed.send_shift seg)) ∧
            (¬ (c.send.una = c.send.iss ∧ c.send.una.val < ack.val) →
              (TcpProtoSpec.lt32 (UInt32.ofNat c.send.wl1.val) (UInt32.ofNat pos.val) ||
                (decide (UInt32.ofNat c.send.wl1.val = UInt32.ofNat pos.val) &&
                 TcpProtoSpec.le32 (UInt32.ofNat c.send.wl2.val) (UInt32.ofNat ack.val))) = false →
              c'.send.window.val = (if c.send.wl1 = pos ∧ c.send.wl2 = ack then c.send.window.val
                else c.send.window.val - (ack.val - c.send.una.val)) ∧
              c'.send.wl1 = c.send.wl1 ∧ c'.send.wl2 = c.send.wl2 ∧
              TcpLayerEdge.Left c.send c'.send ack (TcpEffect.offeredWindow c.agreed.send_shift seg))) ∧
        (ack.val < c.send.una.val →
          c'.send.window = c.send.window ∧ c'.send.wl1 = c.send.wl1 ∧ c'.send.wl2 = c.send.wl2 ∧
          TcpLayerEdge.Same c.send c'.send) ∧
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
      hstate hcms hsend_buf flightWf hsacked hiss_lo hiss_hi huna_ge huna_le_max hmax_lim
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
    (flightWf : PlanningFlightWf lwE c)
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
    ∃ (ack : U64) (step : arrive.Step) (c' : conn.Conn B E),
      arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (step, c') ∧
      seq.lift_seq c.send.una seg.ack = ok ack ∧
      -- Out-of-range ACK
      (¬ TcpEffect.AckInside c ack →
        step = .Drop ∧ c' = TcpEffect.dropBadAckRow c seg) ∧
      -- In-range ACK: core invariants and exact post-`after_ack` transitions
      (TcpEffect.AckInside c ack →
        AckInRange iR iM eR eM lwB lwE c c' seg ack step) := by
  obtain ⟨ack, step, final, run, lifted, outside, inside, _⟩ :=
    arrive_ack_with_sync_total_persist_spec iR iM eR eM lwB lwE c seg sack sack_len
      hstate hcms hsend_buf flightWf hsacked hiss_lo hiss_hi huna_ge huna_le_max hmax_lim
      huna_lim hrx_lim hsh hwf hvalid hbound hflight_usize
  exact ⟨ack, step, final, run, lifted, outside, inside⟩

/-- Both an accepted ACK and a rejected ACK on a synchronized row preserve
flight bounds for the actual returned row. -/
theorem arrive_ack_with_sync_preserves_planning_flight
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8)
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
              c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hcms : ColdMaskSound c)
    (hsend_buf : RingWf lwB c.send_buffer)
    (flightWf : PlanningFlightWf lwE c)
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
    {step : arrive.Step} {out : conn.Conn B E}
    (native : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (step, out)) :
    PlanningFlightWf lwE out := by
  obtain ⟨ack, observedStep, observedRow, observed, _, outside, inside⟩ :=
    arrive_ack_with_sync_total_spec iR iM eR eM lwB lwE c seg sack sack_len
      hstate hcms hsend_buf flightWf hsacked hiss_lo hiss_hi huna_ge huna_le_max hmax_lim
      huna_lim hrx_lim hsh hwf hvalid hbound hflight_usize
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj (native.symm.trans observed))
  by_cases accepted : TcpEffect.AckInside c ack
  · obtain ⟨_, stage, _⟩ := (inside accepted).flight_stage
    exact stage.afterFin
  · obtain ⟨_, rfl⟩ := outside accepted
    rw [TcpEffect.dropBadAckRow_frame]
    exact flightWf.kept rfl rfl rfl

end SyncAck

#print axioms TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec

#print axioms TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_retransmit_spec

#print axioms TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_persist_spec

#print axioms TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec

end TcpLayerTopCloseArriveAckSyncSpec
