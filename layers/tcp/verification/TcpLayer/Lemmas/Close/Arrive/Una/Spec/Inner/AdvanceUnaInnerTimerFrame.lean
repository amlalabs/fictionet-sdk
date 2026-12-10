import FictionetLayerTcp
import TcpLayer.Effect.Ring.Clear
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
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.CcSpec.InitRecoveryBudgetValueSpec
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Cold
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Cold.Mask
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaTimers
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Ring
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Scoreboard
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Totals
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Alive.IdleOn
import TcpLayer.Effect.Conn.Constants
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Seq.Max64
import TcpLayer.Effect.Conn.RtoMs
import TcpLayer.Lemmas.Congestion.HyStartOnly
import TcpLayer.Lemmas.Arrive.UnaStepReceiveStorage
import TcpLayer.Lemmas.Flight.Mutate

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopInv TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec
open TcpLayerTopCloseArriveSyncSpec TcpLayerTopCloseArriveAckSpec
open TcpLayerTopCloseArriveCcSpec
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveUnaSpec

section ConnUna
variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

private theorem advance_una_inner_total_with_timer (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (ack : U64) (stamps : Option (U32 × U32)) (ece_block : Bool)
    (hcms : ColdMaskSound c)
    (hsend_buf : RingWf lwB c.send_buffer)
    (flightWf : RowFlightWf lwE c)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.incarnation.send.una.val + 1) c.incarnation.send.max.val)
    (_hiss_lo : seq.CYCLE.val ≤ c.incarnation.send.iss.val) (hiss_hi : c.incarnation.send.iss.val < seq.LIMIT.val)
    (huna_ge : c.incarnation.send.iss.val ≤ c.incarnation.send.una.val)
    (huna_lt : c.incarnation.send.una.val < ack.val) (hack_le : ack.val ≤ c.incarnation.send.max.val)
    (hmax_lim : c.incarnation.send.max.val ≤ seq.LIMIT.val)
    (hwf : CongestionWf c.incarnation.congestion c.incarnation.cc.cubic)
    (hvalid : (RttProofs.config c.incarnation.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.incarnation.rtt).Bounded)
    (hacked_usize :
      min ack.val (match c.incarnation.send.fin with | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
        max c.incarnation.send.una.val (c.incarnation.send.iss.val + 1) < 2 ^ UScalarTy.Usize.numBits) :
    let finAt := match c.incarnation.send.fin with | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val
    let ackedNat := min ack.val finAt - max c.incarnation.send.una.val (c.incarnation.send.iss.val + 1)
    ∃ (c' : conn.Conn B E),
      (c'.congestion.recover = c.congestion.recover ∧ c'.congestion.mss = c.congestion.mss ∧
        (ack.val < c.send.max.val →
          c'.retrans.retry_since = c.now ∧ c'.retrans.retransmissions = 0#u8)) ∧
      (arrive.Conn.advance_una_inner iR iM eR eM c ack stamps ece_block = ok c' ∧
      c'.incarnation.state = c.incarnation.state ∧
      TcpLayerArrive.AdvanceUnaFlightPost iR iM eR eM c c' ack ∧
      c'.incarnation.ack_owed = c.incarnation.ack_owed ∧ c'.changed = true ∧
      c'.nagle = c.nagle ∧ c'.incarnation.idle = c.incarnation.idle ∧ c'.incarnation.keep_alive_owed = c.incarnation.keep_alive_owed ∧
      c'.incarnation.ts_recent = c.incarnation.ts_recent ∧
      (c'.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      ColdMaskSound c' ∧
      c'.incarnation.has_rx_ack_window = c.incarnation.has_rx_ack_window ∧ c'.incarnation.last_rx_ack_window = c.incarnation.last_rx_ack_window ∧
      c'.now = c.now ∧ c'.incarnation.last_ack_sent = c.incarnation.last_ack_sent ∧ c'.incarnation.last_send = c.incarnation.last_send ∧
      c'.ack_delay_ms = c.ack_delay_ms ∧ c'.incarnation.ends = c.incarnation.ends ∧
      c'.incarnation.tx_base_sum = c.incarnation.tx_base_sum ∧ c'.incarnation.tx_max_len = c.incarnation.tx_max_len ∧ c'.incarnation.agreed = c.incarnation.agreed ∧
      c'.incarnation.timers.ack = c.incarnation.timers.ack ∧ c'.incarnation.timers.time_wait = c.incarnation.timers.time_wait ∧
      c'.incarnation.timers.persist = c.incarnation.timers.persist ∧ c'.incarnation.timers.idle = c.incarnation.timers.idle ∧
      (c'.incarnation.timers.wake.val = min c'.incarnation.timers.retransmit.val
        (min c'.incarnation.timers.ack.val (min c'.incarnation.timers.time_wait.val (min c'.incarnation.timers.persist.val c'.incarnation.timers.idle.val))) ∨
       c'.incarnation.timers = c.incarnation.timers) ∧
      c'.incarnation.send.iss = c.incarnation.send.iss ∧ c'.incarnation.send.una = ack ∧
      c'.incarnation.send.next = (if c.incarnation.send.next < ack then ack else c.incarnation.send.next) ∧
      c'.incarnation.send.max = c.incarnation.send.max ∧ c'.incarnation.send.window = c.incarnation.send.window ∧
      c'.incarnation.send.wl1 = c.incarnation.send.wl1 ∧ c'.incarnation.send.wl2 = c.incarnation.send.wl2 ∧
      c'.incarnation.send.max_window = c.incarnation.send.max_window ∧ c'.incarnation.send.fin = c.incarnation.send.fin ∧
      RingWf lwB c'.send_buffer ∧
      (lwB.view c'.send_buffer.storage).length = (lwB.view c.send_buffer.storage).length ∧
      c'.send_buffer.len.val = c.send_buffer.len.val - ackedNat ∧
      (∀ k, k < c'.send_buffer.len.val →
        ringByteAt lwB c'.send_buffer k = ringByteAt lwB c.send_buffer (ackedNat + k)) ∧
      c'.incarnation.recv = c.incarnation.recv ∧
      CongestionWf c'.incarnation.congestion c'.incarnation.cc.cubic ∧
      (RttProofs.tcp c'.incarnation.rtt).Bounded ∧ c'.incarnation.rtt_config = c.incarnation.rtt_config ∧
      c'.incarnation.opened = c.incarnation.opened ∧ c'.incarnation.isn = c.incarnation.isn ∧
      c'.incarnation.probes_unanswered = c.incarnation.probes_unanswered ∧ c'.incarnation.probe_answered = c.incarnation.probe_answered ∧
      c'.bound = c.bound ∧ c'.reset = c.reset ∧
      c'.keep_alive_ms = c.keep_alive_ms ∧ c'.user_timeout_ms = c.user_timeout_ms ∧
      c'.incarnation.last_heard = c.incarnation.last_heard ∧ c'.incarnation.keep_alive_from = c.incarnation.keep_alive_from ∧
      c'.incarnation.keep_alive_at = c.incarnation.keep_alive_at ∧ c'.incarnation.user_timeout_at = c.incarnation.user_timeout_at ∧
      c'.incarnation.soft_error = c.incarnation.soft_error ∧ c'.generation = c.generation ∧
      c'.settings = c.settings ∧ c'.settings.r2_ms = c.settings.r2_ms ∧
      c'.incarnation.retrans.r2_syn_ms = c.incarnation.retrans.r2_syn_ms ∧
      c'.incarnation.retrans.probe_seen = c.incarnation.retrans.probe_seen ∧
      c'.incarnation.retrans.negative_advice_owed = c.incarnation.retrans.negative_advice_owed ∧
      c'.tos = c.tos ∧ c'.hop_limit = c.hop_limit ∧ c'.reports = c.reports ∧
      c'.incarnation.challenge = c.incarnation.challenge ∧ c'.incarnation.ecn = c.incarnation.ecn ∧ c'.incarnation.recv_cold = c.incarnation.recv_cold ∧
      c'.settings.algorithm = c.settings.algorithm ∧ c'.offer_timestamps = c.offer_timestamps ∧
      c'.reopen.from_tw = false ∧ c'.incarnation.tw_at_far = c.incarnation.tw_at_far ∧
      c'.reopen.prev_max = c.reopen.prev_max ∧
      TcpLayerSackInv.RunsInv lwE c'.sacked (ack.val + 1) c.incarnation.send.max.val ∧
      (lwE.view c'.sacked.rows).length = (lwE.view c.sacked.rows).length ∧
      c'.incarnation.send_cold.urgent = c.incarnation.send_cold.urgent ∧
      c'.incarnation.send_cold.rxt = c.incarnation.send_cold.rxt ∧ c'.incarnation.send_cold.path_mss = c.incarnation.send_cold.path_mss ∧
      c'.incarnation.send_cold.ts_bytes_at = c.incarnation.send_cold.ts_bytes_at ∧
      c'.incarnation.send_cold.ts_bytes = c.incarnation.send_cold.ts_bytes ∧
      c'.incarnation.send_cold.ts_offset = c.incarnation.send_cold.ts_offset ∧
      c'.congestion.repair = c.congestion.repair) ∧
      (ack.val < c.incarnation.send.max.val → c'.incarnation.timers.retransmit ≠ seq.FAR ∨
        seq.FAR.val ≤ c'.now.val + max 1000 c'.incarnation.rtt.rto.val ∨
        (c.incarnation.ecn.timer_hold = true ∧
          c'.incarnation.timers.retransmit = c.incarnation.timers.retransmit)) ∧
      (ack = c.incarnation.send.max → (c.incarnation.cold_mask &&& conn.COLD_RX) ≠ 0#u8 →
        c.incarnation.ecn.timer_hold = true →
        (c'.incarnation.timers.retransmit = c.incarnation.timers.retransmit ∧
          (core.num.U64.saturating_add c'.now (TcpEffect.rtoMs c')).val ≤ c'.incarnation.timers.retransmit.val) ∨
        c'.incarnation.timers.retransmit = core.num.U64.saturating_add c'.now (TcpEffect.rtoMs c')) ∧
      c'.incarnation.karn.seq = c.incarnation.karn.seq ∧ c'.incarnation.karn.sent_at = c.incarnation.karn.sent_at ∧
      (c'.incarnation.karn.active = true ↔ c.incarnation.karn.active = true ∧ ack.val < c.incarnation.karn.seq.val) ∧
      (c.incarnation.send.iss.val < c.incarnation.send.una.val → AckRttObservation iR iM eR eM c stamps ack c'.incarnation.rtt hvalid) ∧
      AdvanceUnaTimers c c' ack ece_block ∧
      (c.incarnation.send.una = c.incarnation.send.iss →
        ∃ (x : conn.Conn B E) (valid : (RttProofs.config x.incarnation.rtt_config).Valid),
          x.incarnation.rtt_config = c.incarnation.rtt_config ∧
          fictionet_core.rtt.Tcp.begin_data c.incarnation.rtt = ok x.incarnation.rtt ∧
          AckRttObservation iR iM eR eM x stamps ack c'.incarnation.rtt valid ∧
          x.now = c.now ∧ x.incarnation.karn = c.incarnation.karn ∧
          x.incarnation.agreed = c.incarnation.agreed ∧
          x.incarnation.send_cold.ts_offset = c.incarnation.send_cold.ts_offset) ∧
      (ack = c.incarnation.send.max → c.incarnation.ecn.timer_hold = false →
        c'.incarnation.timers.retransmit = seq.FAR) ∧
      (assemble.Runs.prune_below eR eM c.sacked ack = ok c'.sacked ∨
        (c'.sacked = c.sacked ∧ c.sacked.len.val = 0)) ∧
      c'.next_rtt_config = c.next_rtt_config ∧ c'.orphaned = c.orphaned := by
  intro finAt ackedNat
  unfold arrive.Conn.advance_una_inner
  set fin_at : U64 := match c.incarnation.send.fin with | .None => seq.FAR | .Queued => seq.FAR | .Sent at' => at'
  have hfin_v : fin_at.val = finAt := by dsimp only [fin_at, finAt]; cases c.incarnation.send.fin <;> rfl
  have hlim : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
  have h1_64 : (1#u64).val = 1 := rfl
  obtain ⟨iss1, hiss1, hiss1v⟩ := ok_of_spec
    (UScalar.add_spec (x := c.incarnation.send.iss) (y := 1#u64) (by rw [u64_max_eq]; omega))
  obtain ⟨ts, hts, htsv⟩ := TcpEffect.max64_exists c.incarnation.send.una iss1
  obtain ⟨te, hte, htev⟩ := TcpEffect.min64_exists ack fin_at
  obtain ⟨acked, hacked, hackedv⟩ := seq_sub0_spec te ts
  have hacked_eq : acked.val = ackedNat := by dsimp only [ackedNat]; omega
  have hbuf_le_cap : c.send_buffer.len.val ≤ (lwB.view c.send_buffer.storage).length := hsend_buf.2.1
  have hbuf : ∃ r : ring.Ring B,
      (if UScalar.cast .Usize acked >= c.send_buffer.len then ring.Ring.clear iR iM c.send_buffer
       else ring.Ring.consume iR iM c.send_buffer (UScalar.cast .Usize acked)) = ok r ∧
      RingWf lwB r ∧ (lwB.view r.storage).length = (lwB.view c.send_buffer.storage).length ∧
      r.len.val = c.send_buffer.len.val - ackedNat ∧
      (∀ k, k < r.len.val → ringByteAt lwB r k = ringByteAt lwB c.send_buffer (ackedNat + k)) := by
    have hcast_eq : (UScalar.cast .Usize acked).val = acked.val % 2 ^ UScalarTy.Usize.numBits := by
      rw [UScalar.cast_val_eq]
    by_cases hge : UScalar.cast .Usize acked >= c.send_buffer.len
    · have hgev : c.send_buffer.len.val ≤ (UScalar.cast .Usize acked).val := hge
      have hle_mod : (UScalar.cast .Usize acked).val ≤ acked.val := by rw [hcast_eq]; exact Nat.mod_le _ _
      simp only [TcpEffect.ring_clear_eq]
      refine ⟨{ c.send_buffer with start := 0#usize, len := 0#usize }, by simp [hge],
        ⟨hsend_buf.1, Nat.zero_le _, fun hpos => hpos, fun _ => ⟨rfl, rfl⟩⟩,
        rfl, by change 0 = _; omega, fun k hk => by change k < 0 at hk; omega⟩
    · have hlt : (UScalar.cast .Usize acked).val < c.send_buffer.len.val := by
        have : ¬ (c.send_buffer.len.val ≤ (UScalar.cast .Usize acked).val) := hge; omega
      have hcast_id : (UScalar.cast .Usize acked).val = acked.val := by
        rw [hcast_eq]
        exact Nat.mod_eq_of_lt (by rw [hacked_eq]; exact hacked_usize)
      obtain ⟨r, hcons, hstor_r, hlen_r, hwf_r, hbyte_r⟩ :=
        ring_consume_spec lwB c.send_buffer (UScalar.cast .Usize acked) hsend_buf
      exact ⟨r, by simp only [hge, ↓reduceIte, hcons], hwf_r, by rw [hstor_r], by omega,
        fun k hk => by
          have hb := hbyte_r k hk
          have heq_idx : k + min (UScalar.cast .Usize acked).val c.send_buffer.len.val = ackedNat + k := by omega
          rw [← heq_idx]; exact hb⟩
  obtain ⟨r, hbuf_ok, hwf_r, hcap_r, hlen_r, hbyte_r⟩ := hbuf
  obtain ⟨pending, tracked, flightAck, _⟩ :=
    TcpLayerFlight.flight_acknowledge_total flightWf hmax_lim ack
  let flightBase := TcpEffect.advanceUnaFlight c (pending, tracked)
  have debt : (if pending then ok true else ok c.owes) = ok flightBase.owes := by
    cases pending <;> rfl
  set nxt' : U64 := if c.incarnation.send.next < ack then ack else c.incarnation.send.next
  have hnxt_m : (if c.incarnation.send.next < ack then ok ack else ok c.incarnation.send.next) = ok nxt' := by
    dsimp only [nxt']; split <;> rfl
  have hrtt : ∃ t : fictionet_core.rtt.Tcp,
      (if c.incarnation.send.una = c.incarnation.send.iss then if ack > c.incarnation.send.iss then fictionet_core.rtt.Tcp.begin_data c.incarnation.rtt else ok c.incarnation.rtt
       else ok c.incarnation.rtt) = ok t ∧ (RttProofs.tcp t).Bounded ∧
      (c.incarnation.send.iss.val < c.incarnation.send.una.val → t = c.incarnation.rtt) ∧
      (c.incarnation.send.una = c.incarnation.send.iss →
        fictionet_core.rtt.Tcp.begin_data c.incarnation.rtt = ok t) := by
    by_cases h1 : c.incarnation.send.una = c.incarnation.send.iss
    · by_cases h2 : ack > c.incarnation.send.iss
      · obtain ⟨t, ht, hbt⟩ := begin_data_total c.incarnation.rtt hbound
        exact ⟨t, by simp [h1, h2, ht], hbt, fun h => by rw [h1] at h; omega, fun _ => ht⟩
      · exact absurd (show ack > c.incarnation.send.iss from by
          change c.incarnation.send.iss.val < ack.val; rw [← h1]; exact huna_lt) h2
    · exact ⟨c.incarnation.rtt, by simp [h1], hbound, fun _ => rfl, fun h => absurd h h1⟩
  obtain ⟨t0, hrtt_ok, hbound_t0, dataRtt0, synRtt0⟩ := hrtt
  -- SND.UNA leaves ISS or ISS + 1 (`left_handshake_edge`): RTT measurement of data
  -- begins, and `COLD_IW` says whether SND.UNA = ISS + 1; no other bit changes.
  have hedge : ∃ (t : fictionet_core.rtt.Tcp) (cm0 : U8),
      (if c.incarnation.send.una ≤ iss1 then
          arrive.Conn.left_handshake_edge iR iM eR eM
            { flightBase with incarnation.send := { c.incarnation.send with una := ack, next := nxt', fin := c.incarnation.send.fin }, send_buffer := r }
            c.incarnation.send.una ack
        else ok { flightBase with incarnation.send := { c.incarnation.send with una := ack, next := nxt', fin := c.incarnation.send.fin }, send_buffer := r }) =
        ok { flightBase with incarnation.send := { c.incarnation.send with una := ack, next := nxt', fin := c.incarnation.send.fin }, send_buffer := r, incarnation.rtt := t, incarnation.cold_mask := cm0 } ∧
      (RttProofs.tcp t).Bounded ∧
      (cm0 &&& (conn.COLD_RX ||| conn.COLD_LIMITED)) =
        (c.incarnation.cold_mask &&& (conn.COLD_RX ||| conn.COLD_LIMITED)) ∧
      (cm0 &&& conn.COLD_RX) = (c.incarnation.cold_mask &&& conn.COLD_RX) ∧
      (cm0.val &&& conn.COLD_TX.val) = (c.incarnation.cold_mask.val &&& conn.COLD_TX.val) ∧
      (cm0.val &&& conn.COLD_DEFERRED.val) = (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      (c.incarnation.send.iss.val < c.incarnation.send.una.val → t = c.incarnation.rtt) ∧
      (c.incarnation.send.una = c.incarnation.send.iss →
        fictionet_core.rtt.Tcp.begin_data c.incarnation.rtt = ok t) := by
    have hbit : ∀ (x : U8) (k : Nat), x.val &&& k = 0 → 247 &&& k = k →
        (((c.incarnation.cold_mask &&& ~~~conn.COLD_IW) ||| x).val &&& k) = (c.incarnation.cold_mask.val &&& k) := by
      intro x k hx hk
      have hn : (~~~conn.COLD_IW : U8).val = 247 := by rewrite [conn.COLD_IW_eq]; decide
      rw [UScalar.val_or, UScalar.val_and, hn, Nat.and_or_distrib_right, hx, Nat.or_zero, Nat.and_assoc, hk]
    by_cases hle : c.incarnation.send.una ≤ iss1
    · simp only [hle, ↓reduceIte]
      unfold arrive.Conn.left_handshake_edge
      dsimp only
      rw [hrtt_ok, bind_ok, hiss1, bind_ok]
      simp only [lift, bind_ok]
      have hcb : ∀ b : Bool, (UScalar.cast_fromBool .U8 b).val ≤ 1 := by intro b; cases b <;> decide
      obtain ⟨i4, hi4, hi4v, -⟩ := ok_of_spec
        (UScalar.ShiftLeft_IScalar_spec (UScalar.cast_fromBool .U8 (decide (ack = iss1))) 3#i32
          (UScalar.size .U8) (by decide) (by decide) rfl)
      rw [hi4, bind_ok]
      have hsz : UScalar.size .U8 = 256 := by scalar_tac
      have hto : (3#i32).toNat = 3 := by decide
      have hi4c : i4.val = 0 ∨ i4.val = 8 := by
        rw [hi4v, hsz, hto, Nat.shiftLeft_eq]
        rcases (by have := hcb (decide (ack = iss1)); omega :
          (UScalar.cast_fromBool .U8 (decide (ack = iss1))).val = 0 ∨
          (UScalar.cast_fromBool .U8 (decide (ack = iss1))).val = 1) with h0 | h0 <;> rw [h0] <;> decide
      refine ⟨t0, _, rfl, hbound_t0, ?_, ?_, ?_, ?_, dataRtt0, synRtt0⟩
      · apply UScalar.eq_of_val_eq
        rw [UScalar.val_and, UScalar.val_and]
        have maskValue : (conn.COLD_RX ||| conn.COLD_LIMITED).val = 18 := by
          rw [UScalar.val_or]
          rewrite [conn.COLD_RX_eq, conn.COLD_LIMITED_eq]
          decide
        rw [maskValue]
        exact hbit i4 18 (by rcases hi4c with h | h <;> rw [h] <;> decide) (by decide)
      · apply UScalar.eq_of_val_eq
        rw [UScalar.val_and, UScalar.val_and]
        exact hbit _ _ (by rcases hi4c with h | h <;> rw [h] <;> rewrite [conn.COLD_RX_eq] <;> decide)
          (by rewrite [conn.COLD_RX_eq]; decide)
      · exact hbit _ _ (by rcases hi4c with h | h <;> rw [h] <;> rewrite [conn.COLD_TX_eq] <;> decide)
          (by rewrite [conn.COLD_TX_eq]; decide)
      · exact hbit _ _ (by rcases hi4c with h | h <;> rw [h] <;> rewrite [conn.COLD_DEFERRED_eq] <;> decide)
          (by rewrite [conn.COLD_DEFERRED_eq]; decide)
    · simp only [hle, ↓reduceIte]
      refine ⟨c.incarnation.rtt, c.incarnation.cold_mask, rfl, hbound, rfl, rfl, rfl, rfl, fun _ => rfl,
        fun h => absurd (show c.incarnation.send.una ≤ iss1 from by
          change c.incarnation.send.una.val ≤ iss1.val; rw [h]; omega) hle⟩
  obtain ⟨t, cm0, hedge_ok, hbound_t, hcm0_guard, hcm0_rx, hcm0_tx, hcm0_def, dataRtt, synRtt⟩ := hedge
  have hcms1 : ColdMaskSound { c with incarnation.cold_mask := cm0 } := by
    have hrxv : (cm0.val &&& conn.COLD_RX.val) = (c.incarnation.cold_mask.val &&& conn.COLD_RX.val) := by
      have := congrArg UScalar.val hcm0_rx
      rwa [UScalar.val_and, UScalar.val_and] at this
    exact ⟨fun h => by dsimp only; rw [hcm0_tx]; exact hcms.1 h,
      fun h => by dsimp only; rw [hrxv]; exact hcms.2 h⟩
  let c1 : conn.Conn B E := { flightBase with
    incarnation.send := { c.incarnation.send with una := ack, next := nxt', fin := c.incarnation.send.fin }, send_buffer := r, incarnation.rtt := t, incarnation.cold_mask := cm0 }
  have hs1 : ∃ (self1 : conn.Conn B E),
      ((((c.incarnation.cold_mask &&& (conn.COLD_RX ||| conn.COLD_LIMITED)) != 0#u8) || ece_block) = true →
        arrive.Conn.advance_una_cold iR iM eR eM c1 c.incarnation.send.una ack acked stamps ece_block = ok self1) ∧
      ((((c.incarnation.cold_mask &&& (conn.COLD_RX ||| conn.COLD_LIMITED)) != 0#u8) || ece_block) = false →
        ∃ (rtt' : fictionet_core.rtt.Tcp) (minRtt : Option U64) (ka : Bool) (cgS cg : congestion.Congestion),
          arrive.Conn.sample_from_ack iR iM eR eM c1 stamps ack =
            ok { c1 with
              incarnation.rtt := rtt'
              incarnation.min_rtt_sample := minRtt
              incarnation.karn := { c1.incarnation.karn with active := ka }
              incarnation.congestion := cgS } ∧
          cgS.recovery = c.incarnation.congestion.recovery ∧
          c.incarnation.congestion.recovery ≠ congestion.Recovery.Fast ∧
          congestion.open_ack { cgS with recovery := c.incarnation.congestion.recovery } acked c.incarnation.send.una c.incarnation.send.max = ok cg ∧
          self1 = { c1 with
            incarnation.rtt := rtt'
            incarnation.min_rtt_sample := minRtt
            incarnation.karn := { c1.incarnation.karn with active := ka }
            incarnation.congestion := cg }) ∧
      self1.incarnation.state = c.incarnation.state ∧ self1.owes = flightBase.owes ∧ self1.incarnation.ack_owed = c.incarnation.ack_owed ∧
      self1.nagle = c.nagle ∧ self1.incarnation.idle = c.incarnation.idle ∧ self1.incarnation.keep_alive_owed = c.incarnation.keep_alive_owed ∧
      self1.incarnation.ts_recent = c.incarnation.ts_recent ∧
      (self1.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      ColdMaskSound self1 ∧
      self1.incarnation.has_rx_ack_window = c.incarnation.has_rx_ack_window ∧ self1.incarnation.last_rx_ack_window = c.incarnation.last_rx_ack_window ∧
      self1.now = c.now ∧ self1.incarnation.last_ack_sent = c.incarnation.last_ack_sent ∧ self1.incarnation.last_send = c.incarnation.last_send ∧
      self1.ack_delay_ms = c.ack_delay_ms ∧ self1.incarnation.ends = c.incarnation.ends ∧
      self1.incarnation.tx_base_sum = c.incarnation.tx_base_sum ∧ self1.incarnation.tx_max_len = c.incarnation.tx_max_len ∧ self1.incarnation.agreed = c.incarnation.agreed ∧
      self1.incarnation.timers = c.incarnation.timers ∧ self1.incarnation.send = c1.incarnation.send ∧ self1.incarnation.recv = c.incarnation.recv ∧
      CongestionWf self1.incarnation.congestion self1.incarnation.cc.cubic ∧
      (RttProofs.tcp self1.incarnation.rtt).Bounded ∧ (self1.incarnation.rtt_config = c.incarnation.rtt_config ∧ self1.next_rtt_config = c.next_rtt_config ∧ self1.orphaned = c.orphaned) ∧
      self1.incarnation.opened = c.incarnation.opened ∧ self1.incarnation.isn = c.incarnation.isn ∧
      self1.incarnation.probes_unanswered = c.incarnation.probes_unanswered ∧ self1.incarnation.probe_answered = c.incarnation.probe_answered ∧
      self1.bound = c.bound ∧ self1.reset = c.reset ∧
      self1.keep_alive_ms = c.keep_alive_ms ∧ self1.user_timeout_ms = c.user_timeout_ms ∧
      self1.incarnation.last_heard = c.incarnation.last_heard ∧ self1.incarnation.keep_alive_from = c.incarnation.keep_alive_from ∧
      self1.incarnation.keep_alive_at = c.incarnation.keep_alive_at ∧ self1.incarnation.user_timeout_at = c.incarnation.user_timeout_at ∧
      self1.incarnation.soft_error = c.incarnation.soft_error ∧ self1.generation = c.generation ∧
      self1.settings = c.settings ∧ self1.settings.r2_ms = c.settings.r2_ms ∧
      self1.incarnation.retrans.r2_syn_ms = c.incarnation.retrans.r2_syn_ms ∧
      self1.incarnation.retrans.probe_seen = c.incarnation.retrans.probe_seen ∧
      self1.incarnation.retrans.negative_advice_owed = c.incarnation.retrans.negative_advice_owed ∧
      self1.tos = c.tos ∧ self1.hop_limit = c.hop_limit ∧ self1.reports = c.reports ∧
      self1.incarnation.challenge = c.incarnation.challenge ∧ self1.incarnation.ecn = c.incarnation.ecn ∧ self1.incarnation.recv_cold = c.incarnation.recv_cold ∧
      self1.settings.algorithm = c.settings.algorithm ∧ self1.offer_timestamps = c.offer_timestamps ∧
      self1.reopen.from_tw = false ∧ self1.incarnation.tw_at_far = c.incarnation.tw_at_far ∧
      self1.reopen.prev_max = c.reopen.prev_max ∧
      TcpLayerSackInv.RunsInv lwE self1.sacked (ack.val + 1) c.incarnation.send.max.val ∧
      (lwE.view self1.sacked.rows).length = (lwE.view c.sacked.rows).length ∧
      self1.incarnation.send_cold.urgent = c.incarnation.send_cold.urgent ∧ self1.incarnation.send_cold.rxt = c.incarnation.send_cold.rxt ∧
      self1.incarnation.send_cold.path_mss = c.incarnation.send_cold.path_mss ∧
      self1.incarnation.send_cold.ts_bytes_at = c.incarnation.send_cold.ts_bytes_at ∧
      self1.incarnation.send_cold.ts_bytes = c.incarnation.send_cold.ts_bytes ∧
      self1.incarnation.send_cold.ts_offset = c.incarnation.send_cold.ts_offset ∧
      self1.incarnation.karn.seq = c.incarnation.karn.seq ∧ self1.incarnation.karn.sent_at = c.incarnation.karn.sent_at ∧
      (self1.incarnation.karn.active = true ↔ c.incarnation.karn.active = true ∧ ack.val < c.incarnation.karn.seq.val) ∧
      AckRttObservation iR iM eR eM c1 stamps ack self1.incarnation.rtt hvalid ∧
      ackClocks self1.retrans = ackClocks c.retrans ∧
      self1.incarnation.retrans.probe_since = c.incarnation.retrans.probe_since ∧
      self1.incarnation.outstanding_since = c.incarnation.outstanding_since ∧
      self1.incarnation.send_cold.urgent_active =
        (if c.incarnation.send_cold.urgent_active && (ack >= c.incarnation.send_cold.urgent) then false
         else c.incarnation.send_cold.urgent_active) ∧
      self1.send_buffer = r ∧ self1.congestion.repair = c.congestion.repair ∧
      self1.congestion.recover = c.congestion.recover ∧ self1.congestion.mss = c.congestion.mss ∧
      (assemble.Runs.prune_below eR eM c.sacked ack = ok self1.sacked ∨
        (self1.sacked = c.sacked ∧ c.sacked.len.val = 0)) := by
    by_cases hcold : ((c.incarnation.cold_mask &&& (conn.COLD_RX ||| conn.COLD_LIMITED)) != 0#u8) || ece_block
    · obtain ⟨cm, rs, cg, rtt', minRtt, ka, reop, sc, sk, cb, hrun, hwf', hbd', hsk', hcap', hdef',
        hftw, htwf, hact, hu, hua, hrxt, hpm, htba, htb, hto, hsound, keepsActive, observed, repair, recover, mss,
        pruned⟩ :=
        advance_una_cold_total_keep iR iM eR eM lwE c1 c.incarnation.send.una ack acked stamps ece_block
          rfl hsacked (by omega) hack_le hmax_lim hwf hvalid hbound_t
      refine ⟨{ c1 with
          incarnation.cold_mask := cm, incarnation.resend := rs, incarnation.congestion := cg, incarnation.rtt := rtt',
          incarnation.min_rtt_sample := minRtt,
          incarnation.retrans := { c1.incarnation.retrans with r1_advised := false, retransmissions := 0#u8 },
          incarnation.karn := { c1.incarnation.karn with active := ka },
          reopen := reop, incarnation.send_cold := sc, sacked := sk,
          incarnation.cc := { c1.incarnation.cc with cubic := cb } },
        (fun _ => hrun), (fun hf => by rw [hcold] at hf; cases hf),
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, hdef'.trans hcm0_def, hsound, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, hwf', hbd', ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        hftw, htwf, hact, hsk', hcap', hu, hrxt, hpm, htba, htb, hto, rfl, rfl, keepsActive, observed,
        rfl, rfl, rfl, hua, rfl, repair, recover, mss, Or.inl pruned⟩
    · have hrx0 : (c.incarnation.cold_mask &&& conn.COLD_RX) = 0#u8 := by
        simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, not_not] at hcold
        have hm := congrArg UScalar.val hcold.1
        rw [UScalar.val_and, UScalar.val_or, Nat.and_or_distrib_left] at hm
        have hz := Nat.or_eq_zero_iff.mp hm
        apply UScalar.eq_of_val_eq
        rw [UScalar.val_and]
        exact hz.1
      have hcrx : coldRx c = false := coldRx_false_of_mask_zero hcms hrx0
      unfold coldRx at hcrx
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Nat.not_lt] at hcrx
      have hua0 : c.incarnation.send_cold.urgent_active = false := by
        cases hua : c.incarnation.send_cold.urgent_active
        · rfl
        · have h0 := coldRx_false_of_mask_zero hcms hrx0
          simp [coldRx, hua] at h0
      have hsk0 : c.sacked.len.val = 0 := by omega
      have hftw0 : c.reopen.from_tw = false := hcrx.1.1.1.1.1.2
      have hnot_fast : (match c.incarnation.congestion.recovery with | .Fast => true | _ => false) = false :=
        hcrx.1.1.1.1.1.1.1.2
      have hsk_inv : TcpLayerSackInv.RunsInv lwE c.sacked (ack.val + 1) c.incarnation.send.max.val :=
        ⟨hsacked.len_le, hsacked.apart, fun x hx => by simp [TcpLayerSackInv.boardOf, hsk0] at hx⟩
      obtain ⟨rtt', minRtt, ka, rs, hsamp, hbd', on, off, observed⟩ :=
        sample_from_ack_observation_spec iR iM eR eM c1 stamps ack hvalid hbound_t
      obtain ⟨cgS, hcgS⟩ : ∃ cgS : congestion.Congestion,
          TcpEffect.hyAcked c1.incarnation.congestion ack c1.incarnation.send.max rs = cgS := ⟨_, rfl⟩
      rw [hcgS] at hsamp
      have hS : TcpLayerCongestionHyStartOnly.HyStartOnly c.incarnation.congestion cgS := by
        rw [← hcgS]; exact TcpLayerCongestionHyStartOnly.hyAcked _ _ _ rs
      have hrecovS : cgS.recovery = c.incarnation.congestion.recovery := by rw [hS]
      have hrepS : cgS.repair = c.congestion.repair := by rw [hS]
      have hrecoverS : cgS.recover = c.congestion.recover := by rw [hS]
      have hmssS : cgS.mss = c.congestion.mss := by rw [hS]
      have keepsActive : ka = true ↔ c.incarnation.karn.active = true ∧ ack.val < c.incarnation.karn.seq.val :=
        active_karn_after_sample_iff (c := c1) (ack := ack) (fun covered => (on covered).1)
          (fun later => (off later).1)
      let s2 : conn.Conn B E := { c1 with
        incarnation.rtt := rtt'
        incarnation.min_rtt_sample := minRtt
        incarnation.karn := { c.incarnation.karn with active := ka }
        incarnation.congestion := cgS }
      cases hrec : c.incarnation.congestion.recovery with
      | Fast => simp [hrec] at hnot_fast
      | None | Timeout =>
        obtain ⟨cg, hcg, hm_eq, hrec_eq, repair, _hssthresh, _hdups, hrec_none⟩ :=
          open_ack_total_spec { cgS with recovery := c.incarnation.congestion.recovery } acked c.incarnation.send.una c.incarnation.send.max
        have hwf' : CongestionWf cg c.incarnation.cc.cubic :=
          ⟨by rw [hm_eq, hmssS]; exact hwf.1, by rw [hrec_eq, hrecoverS]; exact hwf.2.1,
            by rw [hrec_eq, hrecoverS]; exact hwf.2.2⟩
        have hsound : ColdMaskSound { s2 with incarnation.congestion := cg } :=
          coldMaskSound_of_fields hcms1 rfl rfl rfl rfl rfl rfl
            (by
              change (match cg.recovery with | .Fast => true | _ => false) = true → _
              rw [hrec_none]
              intro h
              cases h)
            (by
              change cg.recovery = .Timeout → _
              rw [hrec_none]
              intro h
              cases h)
            rfl rfl rfl rfl rfl rfl id rfl rfl
        refine ⟨{ s2 with incarnation.congestion := cg },
          (fun ht => absurd ht hcold),
          (fun _ => ⟨rtt', minRtt, ka, cgS, cg, hsamp, hrecovS.trans hrec, (by intro h; cases h), (by rw [← hrec]; exact hcg), rfl⟩),
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcm0_def, hsound, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, hwf', hbd', ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          hftw0, rfl, rfl, hsk_inv, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, keepsActive, observed,
          rfl, rfl, rfl, (by dsimp only [s2, c1, flightBase]; simp [hua0]), rfl, repair.trans hrepS, hrec_eq.trans hrecoverS, hm_eq.trans hmssS,
          Or.inr ⟨rfl, hsk0⟩⟩
  obtain ⟨self1, hs1_t, hs1_f,
    h_st, _, h_ao, h_na, h_id, h_kao, h_tsr, h_def, h_cms1,
    h_hrx, h_lrx, h_now, h_las, h_ls, h_ad, h_en, h_tbs, h_tml, h_ag,
    h_tm, h_snd, h_rcv, h_wf1, h_bd1, ⟨h_rcfg, h_nrtt, h_owner⟩, h_op, h_isn, h_pu, h_pa,
    h_bnd, h_rst, h_kam, h_utm, h_lh, h_kaf, h_kaa, h_uta, h_se, h_gen,
    h_settings, h_r2m, h_r2sm, h_ps, h_nao, h_tos, h_hl, h_rep, h_ch, h_ecn, h_rcold,
    h_alg, h_ots, h_ftw, h_twf, h_sact, h_sk1, h_skcap1,
    h_scu, h_scr, h_scpm, h_sctba, h_sctb, h_scto, karnSeq, karnTime, karnActive, observed,
    s1_us, s1_ps, s1_os, s1_ua, h_buffer, repair, recover, mss1, sackRun⟩ := hs1
  have hs1_max : self1.incarnation.send.max = c.incarnation.send.max := by rw [h_snd]
  let fullAck := { self1 with
    incarnation.retrans := { self1.incarnation.retrans with probe_since := seq.FAR },
    incarnation.send_cold := { self1.incarnation.send_cold with largest_flight_segment := 0#u64 } }
  let partialAck := { self1 with
    incarnation.retrans := { self1.incarnation.retrans with
      una_since := self1.now, retry_since := self1.now, retransmissions := 0#u8, r1_advised := false } }
  let tailCold :=
    if ack >= self1.incarnation.send.max then fullAck.incarnation.send_cold
    else self1.incarnation.send_cold
  have tailColdFields :
      tailCold.urgent = self1.incarnation.send_cold.urgent ∧
      tailCold.urgent_active = self1.incarnation.send_cold.urgent_active ∧
      tailCold.prev_loss_end = self1.incarnation.send_cold.prev_loss_end ∧
      tailCold.rxt = self1.incarnation.send_cold.rxt ∧
      tailCold.path_mss = self1.incarnation.send_cold.path_mss ∧
      tailCold.ts_bytes_at = self1.incarnation.send_cold.ts_bytes_at ∧
      tailCold.ts_bytes = self1.incarnation.send_cold.ts_bytes ∧
      tailCold.ts_offset = self1.incarnation.send_cold.ts_offset := by
    unfold tailCold
    split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨coldUrgent, coldActive, coldLoss, coldRxt, coldMss, coldBytesAt, coldBytes,
    coldOffset⟩ := tailColdFields
  have htail : ∃ c' : conn.Conn B E,
      (if ack >= self1.incarnation.send.max then do
        let i4 ← lift (self1.incarnation.cold_mask &&& conn.COLD_RX)
        if i4 = 0#u8 then do
          let self2 ← conn.Conn.set_retransmit iR iM eR eM
            fullAck seq.FAR
          ok { self2 with changed := true }
        else if self1.incarnation.ecn.timer_hold then
          let rto ← conn.Conn.rto_ms iR iM eR eM fullAck
          let at_ ← lift (core.num.U64.saturating_add self1.now rto)
          if ((self1.incarnation.timers.retransmit = seq.FAR) && (¬ self1.incarnation.ecn.timer_hold)) ||
            (at_ > self1.incarnation.timers.retransmit) then do
            let self2 ← conn.Conn.set_retransmit iR iM eR eM fullAck at_
            ok { self2 with changed := true }
          else ok { fullAck with changed := true }
        else do
          let self2 ← conn.Conn.set_retransmit iR iM eR eM
            fullAck seq.FAR
          ok { self2 with changed := true }
       else do
        let i4 ← conn.Conn.rto_ms iR iM eR eM
          partialAck
        let at_ ← lift (core.num.U64.saturating_add self1.now i4)
        let i5 ← lift (self1.incarnation.cold_mask &&& conn.COLD_RX)
        let self2 ← if i5 = 0#u8 then
            conn.Conn.set_retransmit iR iM eR eM
              partialAck at_
          else if self1.incarnation.ecn.timer_hold then
            if (self1.incarnation.timers.retransmit = seq.FAR) && (¬ self1.incarnation.ecn.timer_hold) then
              conn.Conn.set_retransmit iR iM eR eM
                partialAck at_
            else if at_ > self1.incarnation.timers.retransmit then
              conn.Conn.set_retransmit iR iM eR eM
                partialAck at_
            else ok partialAck
          else
            conn.Conn.set_retransmit iR iM eR eM
              partialAck at_
        let b ← alive.Conn.idle_on iR iM eR eM self2
        if b then ok { self2 with changed := true, incarnation.outstanding_since := self2.now }
        else ok { self2 with changed := true }) = ok c' ∧
      ∃ (tm : conn.Timers) (ret : conn.RetransLimits) (os : U64),
        c' = { self1 with
          changed := true, incarnation.timers := tm, incarnation.retrans := ret,
          incarnation.outstanding_since := os, incarnation.send_cold := tailCold } ∧
        tm.ack = self1.incarnation.timers.ack ∧ tm.time_wait = self1.incarnation.timers.time_wait ∧
        tm.persist = self1.incarnation.timers.persist ∧ tm.idle = self1.incarnation.timers.idle ∧
        (tm.wake.val = min tm.retransmit.val
          (min tm.ack.val (min tm.time_wait.val (min tm.persist.val tm.idle.val))) ∨
         tm = self1.incarnation.timers) ∧
        ret.r2_syn_ms = self1.incarnation.retrans.r2_syn_ms ∧ ret.probe_seen = self1.incarnation.retrans.probe_seen ∧
        ret.negative_advice_owed = self1.incarnation.retrans.negative_advice_owed ∧
        (ret.r1_advised = true → self1.incarnation.retrans.r1_advised = true) ∧
        (ack.val < self1.incarnation.send.max.val → tm.retransmit ≠ seq.FAR ∨
          seq.FAR.val ≤ self1.now.val + max 1000 self1.incarnation.rtt.rto.val ∨
            (self1.incarnation.ecn.timer_hold = true ∧
              tm.retransmit = self1.incarnation.timers.retransmit)) ∧
        (ack = self1.incarnation.send.max → (self1.incarnation.cold_mask &&& conn.COLD_RX) ≠ 0#u8 →
          self1.incarnation.ecn.timer_hold = true →
            (tm.retransmit = self1.incarnation.timers.retransmit ∧
              (core.num.U64.saturating_add self1.now (TcpEffect.rtoMs self1)).val ≤ tm.retransmit.val) ∨
            tm.retransmit = core.num.U64.saturating_add self1.now (TcpEffect.rtoMs self1)) ∧
        (ackClocks ret = ackClocks self1.retrans ∨ ackClocks ret = (self1.now, self1.now)) ∧
        (ret.probe_since = self1.incarnation.retrans.probe_since ∨ ret.probe_since = seq.FAR) ∧
        (os = self1.incarnation.outstanding_since ∨ os = self1.now) ∧
        (tm.retransmit = seq.FAR ∨
          (core.num.U64.saturating_add self1.now (TcpEffect.rtoMs self1)).val ≤ tm.retransmit.val ∨
          (ack = self1.incarnation.send.max ∧ ece_block = false ∧ self1.incarnation.ecn.timer_hold = true ∧
            tm.retransmit = self1.incarnation.timers.retransmit)) ∧
        (ack.val < self1.incarnation.send.max.val → ackClocks ret = (self1.now, self1.now) ∧
          ret.retransmissions = 0#u8 ∧ ret.r1_advised = false ∧
          (self1.incarnation.idle = .On → os = self1.now)) ∧
        (ack = self1.incarnation.send.max → self1.incarnation.ecn.timer_hold = false →
          tm.retransmit = seq.FAR) := by
    by_cases hge : ack >= self1.incarnation.send.max
    · have noPartial : ¬ ack.val < self1.incarnation.send.max.val := by
        have ge : self1.incarnation.send.max.val ≤ ack.val := hge
        omega
      simp only [hge, ↓reduceIte, lift, bind_ok]
      let base := fullAck
      by_cases hrx : (self1.incarnation.cold_mask &&& conn.COLD_RX) = 0#u8
      · obtain ⟨tm, hsr, hre, ha, htw, hp, hi, hw⟩ := set_retransmit_total iR iM eR eM base seq.FAR
        exact ⟨{ base with changed := true, incarnation.timers := tm },
          by simp only [hrx, ↓reduceIte]; change Std.bind (conn.Conn.set_retransmit iR iM eR eM base seq.FAR) _ = _; rw [hsr, bind_ok],
          tm, base.incarnation.retrans, self1.incarnation.outstanding_since,
          (by simp only [tailCold, hge, ↓reduceIte]; rfl), ha, htw, hp, hi, Or.inl (by rw [hre, ha, htw, hp, hi]; exact hw), rfl, rfl, rfl, id, ⟨fun partialAck => (noPartial partialAck).elim, fun _ rx _ => (rx hrx).elim,
            Or.inl rfl, Or.inr rfl, Or.inl rfl, Or.inl hre, fun p => (noPartial p).elim, fun _ _ => hre⟩⟩
      · simp only [hrx, ↓reduceIte]
        cases hth : self1.incarnation.ecn.timer_hold with
        | false =>
          obtain ⟨tm, hsr, hre, ha, htw, hp, hi, hw⟩ := set_retransmit_total iR iM eR eM base seq.FAR
          exact ⟨{ base with changed := true, incarnation.timers := tm },
            by simp only [Bool.false_eq_true, ↓reduceIte]; change Std.bind (conn.Conn.set_retransmit iR iM eR eM base seq.FAR) _ = _; rw [hsr, bind_ok],
            tm, base.incarnation.retrans,
            self1.incarnation.outstanding_since, (by simp only [tailCold, hge, ↓reduceIte]; rfl), ha, htw, hp, hi,
            Or.inl (by rw [hre, ha, htw, hp, hi]; exact hw), rfl, rfl, rfl, id, ⟨fun partialAck => (noPartial partialAck).elim, fun _ _ hold => by simp only [hth, Bool.false_eq_true] at hold,
              Or.inl rfl, Or.inr rfl, Or.inl rfl, Or.inl hre, fun p => (noPartial p).elim, fun _ _ => hre⟩⟩
        | true =>
          simp only [↓reduceIte]
          obtain ⟨rto, hrto, -⟩ := TcpEffect.rto_ms_exists iR iM eR eM base
          set at_ := core.num.U64.saturating_add self1.now rto
          have rtoEq : rto = TcpEffect.rtoMs self1 := by
            have values := hrto.symm.trans (TcpEffect.rto_ms_eq iR iM eR eM base)
            simpa only [Result.ok.injEq, TcpEffect.rtoMs, base] using values
          dsimp only [base] at hrto
          simp only [↓reduceIte, hrto, bind_ok, lift]
          have noRearm : (decide (¬ True) : Bool) = false := by decide
          by_cases hc2 : at_ > self1.incarnation.timers.retransmit
          · obtain ⟨tm, hsr, hre, ha, htw, hp, hi, hw⟩ := set_retransmit_total iR iM eR eM base at_
            dsimp only [at_] at hc2
            exact ⟨{ base with changed := true, incarnation.timers := tm },
              by simp only [noRearm, Bool.and_false, Bool.false_or, decide_eq_true_eq, hc2, ↓reduceIte]; change Std.bind (conn.Conn.set_retransmit iR iM eR eM base at_) _ = _; rw [hsr, bind_ok],
              tm, base.incarnation.retrans, self1.incarnation.outstanding_since,
              (by simp only [tailCold, hge, ↓reduceIte]; rfl), ha, htw, hp, hi, Or.inl (by rw [hre, ha, htw, hp, hi]; exact hw), rfl, rfl, rfl, id, ⟨fun partialAck => (noPartial partialAck).elim, fun _ _ _ => Or.inr (by rw [hre]; change at_ = core.num.U64.saturating_add self1.now (TcpEffect.rtoMs self1); rw [← rtoEq]),
                Or.inl rfl, Or.inr rfl, Or.inl rfl, Or.inr (Or.inl (Nat.le_of_eq (congrArg UScalar.val
                  (by rw [hre, ← rtoEq])))), fun p => (noPartial p).elim,
                fun _ free => absurd free (by decide)⟩⟩
          · have deadlineLe : (core.num.U64.saturating_add self1.now (TcpEffect.rtoMs self1)).val ≤
                self1.incarnation.timers.retransmit.val := by
              have bound : at_.val ≤ self1.incarnation.timers.retransmit.val :=
                Nat.le_of_not_gt hc2
              simpa only [at_, rtoEq] using bound
            dsimp only [at_] at hc2
            exact ⟨{ base with changed := true }, by simp only [noRearm, Bool.and_false, Bool.false_or, decide_eq_true_eq, hc2, ↓reduceIte]; rfl,
              self1.incarnation.timers, base.incarnation.retrans, self1.incarnation.outstanding_since,
              (by simp only [tailCold, hge, ↓reduceIte]; rfl), rfl, rfl, rfl, rfl, Or.inr rfl, rfl, rfl, rfl, id, ⟨fun partialAck => (noPartial partialAck).elim, fun _ _ _ => Or.inl ⟨rfl, deadlineLe⟩,
                Or.inl rfl, Or.inr rfl, Or.inl rfl, Or.inr (Or.inl deadlineLe), fun p => (noPartial p).elim,
                fun _ free => absurd free (by decide)⟩⟩
    · simp only [hge, ↓reduceIte]
      let base := partialAck
      obtain ⟨rto, hrto, -⟩ := TcpEffect.rto_ms_exists iR iM eR eM base
      set at_ := core.num.U64.saturating_add self1.now rto
      have rtoLe : rto.val ≤ self1.incarnation.rtt.rto.val := by
        have same : rto = TcpEffect.rtoMs base := by
          have values := hrto.symm.trans (TcpEffect.rto_ms_eq iR iM eR eM base)
          simpa only [Result.ok.injEq] using values
        rw [same]
        unfold TcpEffect.rtoMs
        split
        · rename_i large
          have bound : (UScalar.cast .U128 seq.FAR).val < self1.incarnation.rtt.rto.val := large
          have castFar : (UScalar.cast .U128 seq.FAR).val = seq.FAR.val := by rfl
          rw [castFar] at bound
          omega
        · rw [UScalar.cast_val_eq]
          exact Nat.mod_le _ _
      have armed : at_ ≠ seq.FAR ∨
          seq.FAR.val ≤ self1.now.val + max 1000 self1.incarnation.rtt.rto.val := by
        by_cases finite : at_ ≠ seq.FAR
        · exact Or.inl finite
        · have far : at_ = seq.FAR := Classical.not_not.mp finite
          have bound := Nat.min_le_right (UScalar.max .U64) (self1.now.val + rto.val)
          rw [← core.num.U64.saturating_add_val_eq] at bound
          change at_.val ≤ self1.now.val + rto.val at bound
          rw [far] at bound
          have rtoBound := Nat.le_max_right 1000 self1.incarnation.rtt.rto.val
          exact Or.inr (by omega)
      have hs2 : ∃ (tm : conn.Timers),
          (if (self1.incarnation.cold_mask &&& conn.COLD_RX) = 0#u8 then conn.Conn.set_retransmit iR iM eR eM base at_
           else if self1.incarnation.ecn.timer_hold then
             if (self1.incarnation.timers.retransmit = seq.FAR) && (¬ self1.incarnation.ecn.timer_hold) then conn.Conn.set_retransmit iR iM eR eM base at_
             else if at_ > self1.incarnation.timers.retransmit then conn.Conn.set_retransmit iR iM eR eM base at_
             else ok base
           else conn.Conn.set_retransmit iR iM eR eM base at_) = ok { base with incarnation.timers := tm } ∧
          tm.ack = self1.incarnation.timers.ack ∧ tm.time_wait = self1.incarnation.timers.time_wait ∧
          tm.persist = self1.incarnation.timers.persist ∧ tm.idle = self1.incarnation.timers.idle ∧
          (tm.wake.val = min tm.retransmit.val
            (min tm.ack.val (min tm.time_wait.val (min tm.persist.val tm.idle.val))) ∨ tm = self1.incarnation.timers) ∧
          (tm.retransmit ≠ seq.FAR ∨
            seq.FAR.val ≤ self1.now.val + max 1000 self1.incarnation.rtt.rto.val ∨
            (self1.incarnation.ecn.timer_hold = true ∧
              tm.retransmit = self1.incarnation.timers.retransmit)) ∧
          at_.val ≤ tm.retransmit.val := by
        obtain ⟨tm, hsr, hre, ha, htw, hp, hi, hw⟩ := set_retransmit_total iR iM eR eM base at_
        have atLe : at_.val ≤ tm.retransmit.val := Nat.le_of_eq (congrArg UScalar.val hre.symm)
        have hw' : tm.wake.val = min tm.retransmit.val
            (min tm.ack.val (min tm.time_wait.val (min tm.persist.val tm.idle.val))) := by
          rw [hre, ha, htw, hp, hi]; exact hw
        have timerArmed : tm.retransmit ≠ seq.FAR ∨
            seq.FAR.val ≤ self1.now.val + max 1000 self1.incarnation.rtt.rto.val := by
          rw [hre]
          exact armed
        by_cases hrx : (self1.incarnation.cold_mask &&& conn.COLD_RX) = 0#u8
        · exact ⟨tm, by simp [hrx, hsr], ha, htw, hp, hi, Or.inl hw', timerArmed.imp id Or.inl, atLe⟩
        · cases hth : self1.incarnation.ecn.timer_hold with
          | false => exact ⟨tm, by simp [hrx, hth, hsr], ha, htw, hp, hi, Or.inl hw', timerArmed.imp id Or.inl, atLe⟩
          | true =>
            by_cases hgt : at_ > self1.incarnation.timers.retransmit
            · exact ⟨tm, by simp [hrx, hth, hgt, hsr], ha, htw, hp, hi, Or.inl hw', timerArmed.imp id Or.inl, atLe⟩
            · exact ⟨self1.incarnation.timers, by simp [hrx, hth, hgt]; rfl,
                rfl, rfl, rfl, rfl, Or.inr rfl, Or.inr (Or.inr ⟨rfl, rfl⟩), Nat.le_of_not_gt hgt⟩
      obtain ⟨tm, hs2_ok, ha, htw, hp, hi, hw, timerArmed, atLe⟩ := hs2
      have sameRto : rto = TcpEffect.rtoMs self1 := by
        have values := hrto.symm.trans (TcpEffect.rto_ms_eq iR iM eR eM base)
        simpa only [Result.ok.injEq, TcpEffect.rtoMs, base] using values
      have deadlineLe : (core.num.U64.saturating_add self1.now (TcpEffect.rtoMs self1)).val ≤
          tm.retransmit.val := by
        rw [← sameRto]; exact atLe
      have hidle : ∃ b : Bool, alive.Conn.idle_on iR iM eR eM { base with incarnation.timers := tm } = ok b := by
        exact ⟨_, TcpLayerIdleOn.idle_on_eq _ _ _ _ _⟩
      obtain ⟨b, hb⟩ := hidle
      dsimp only [base] at hrto hs2_ok hb
      cases b with
      | false =>
        refine ⟨{ base with changed := true, incarnation.timers := tm }, ?_,
          tm, base.incarnation.retrans, self1.incarnation.outstanding_since,
          (by simp only [tailCold, hge, ↓reduceIte]; rfl), ha, htw, hp, hi, hw, rfl, rfl, rfl, (fun h => by cases h), ⟨fun _ => timerArmed, fun full _ _ => (hge (by rw [full])).elim,
            Or.inr rfl, Or.inl rfl, Or.inl rfl, Or.inr (Or.inl deadlineLe),
            fun _ => ⟨rfl, rfl, rfl, fun hon => by rw [TcpLayerIdleOn.idle_on_eq] at hb; simp [TcpLayerIdleOn.idleOn, partialAck, hon] at hb⟩,
            fun full _ => (hge (by rw [full])).elim⟩⟩
        rw [hrto, bind_ok]
        simp only [lift, bind_ok]
        rw [hs2_ok, bind_ok, hb, bind_ok]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rfl
      | true =>
        refine ⟨{ base with changed := true, incarnation.timers := tm, incarnation.outstanding_since := self1.now }, ?_,
          tm, base.incarnation.retrans, self1.now,
          (by simp only [tailCold, hge, ↓reduceIte]; rfl), ha, htw, hp, hi, hw, rfl, rfl, rfl, (fun h => by cases h), ⟨fun _ => timerArmed, fun full _ _ => (hge (by rw [full])).elim,
            Or.inr rfl, Or.inl rfl, Or.inr rfl, Or.inr (Or.inl deadlineLe),
            fun _ => ⟨rfl, rfl, rfl, fun _ => rfl⟩, fun full _ => (hge (by rw [full])).elim⟩⟩
        rw [hrto, bind_ok]
        simp only [lift, bind_ok]
        rw [hs2_ok, bind_ok, hb, bind_ok]
        simp only [↓reduceIte]
        rfl
  obtain ⟨c', htail_ok, tm, ret, os, hc'_eq, ha, htw, hp, hi, hw_or,
    hr2s, hps, hnao, hr1a, timerArmed, timerTail, t_us, t_ps, t_os, t_rt, t_part, t_far⟩ := htail
  have hcms' : ColdMaskSound c' := by
    rw [hc'_eq]
    exact coldMaskSound_of_fields h_cms1 rfl rfl rfl rfl coldActive coldLoss id id rfl rfl rfl rfl rfl rfl hr1a rfl rfl
  have hrun_all : arrive.Conn.advance_una_inner iR iM eR eM c ack stamps ece_block = ok c' := by
    unfold arrive.Conn.advance_una_inner
    refine (congrArg (fun x => Std.bind x _) (?_ : _ = ok (c.incarnation.send.fin, fin_at))).trans ?_
    · dsimp only [fin_at]; cases c.incarnation.send.fin <;> rfl
    simp only [bind_ok, uncurry_apply_pair, hiss1, hts, hte, hacked, lift, hbuf_ok, flightAck, debt, hnxt_m]
    rw [hedge_ok, bind_ok]
    simp only [hcm0_guard]
    refine (congrArg (fun x => Std.bind x _) (?_ : _ = ok self1)).trans ?_
    · cases hcold : ((c.incarnation.cold_mask &&& (conn.COLD_RX ||| conn.COLD_LIMITED)) != 0#u8) || ece_block with
      | true =>
        simp only [↓reduceIte]
        exact hs1_t hcold
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨rtt', minRtt, ka, cgS, cg, hsamp, hrecovS, hnf, hcg, hself1_eq⟩ := hs1_f hcold
        rw [hsamp, bind_ok]
        refine (congrArg (fun x => Std.bind x _) (?_ : _ = ok (c.incarnation.congestion.recovery, false))).trans ?_
        · dsimp only
          rw [hrecovS]
          cases hrc : c.incarnation.congestion.recovery with
          | Fast => exact absurd hrc hnf
          | None | Timeout => rfl
        simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
        change Std.bind (congestion.open_ack { cgS with recovery := c.incarnation.congestion.recovery } acked c.incarnation.send.una c.incarnation.send.max) _ = _
        rw [hcg, bind_ok, hself1_eq]
    rw [bind_ok]
    simp only [lift, bind_ok] at htail_ok
    simpa only [fullAck, partialAck, lift, bind_ok] using htail_ok
  have partialStall (partialAck : ack.val < c.send.max.val) :
      c'.retrans.retry_since = c.now ∧ c'.retrans.retransmissions = 0#u8 := by
    obtain ⟨time, count, _, _⟩ := t_part (by rw [hs1_max]; exact partialAck)
    rw [hc'_eq]
    exact ⟨(congrArg Prod.snd time).trans h_now, count⟩
  refine ⟨c', ⟨by rw [hc'_eq]; exact recover, by rw [hc'_eq]; exact mss1, partialStall⟩, ⟨hrun_all,
    by rw [hc'_eq]; exact h_st,
    TcpLayerArrive.advance_una_inner_flight_post iR iM eR eM c c' ack stamps ece_block hrun_all,
    by rw [hc'_eq]; exact h_ao,
    by rw [hc'_eq], by rw [hc'_eq]; exact h_na, by rw [hc'_eq]; exact h_id,
    by rw [hc'_eq]; exact h_kao, by rw [hc'_eq]; exact h_tsr,
    by rw [hc'_eq]; exact h_def, hcms',
    by rw [hc'_eq]; exact h_hrx, by rw [hc'_eq]; exact h_lrx,
    by rw [hc'_eq]; exact h_now, by rw [hc'_eq]; exact h_las, by rw [hc'_eq]; exact h_ls,
    by rw [hc'_eq]; exact h_ad, by rw [hc'_eq]; exact h_en,
    by rw [hc'_eq]; exact h_tbs, by rw [hc'_eq]; exact h_tml, by rw [hc'_eq]; exact h_ag,
    by rw [hc'_eq, ha, h_tm], by rw [hc'_eq, htw, h_tm],
    by rw [hc'_eq, hp, h_tm], by rw [hc'_eq, hi, h_tm],
    by rw [hc'_eq]; exact hw_or.elim Or.inl (fun h => Or.inr (h.trans h_tm)),
    by rw [hc'_eq, h_snd], by rw [hc'_eq, h_snd], by rw [hc'_eq, h_snd],
    by rw [hc'_eq, h_snd], by rw [hc'_eq, h_snd], by rw [hc'_eq, h_snd],
    by rw [hc'_eq, h_snd], by rw [hc'_eq, h_snd], by rw [hc'_eq, h_snd],
    by rw [hc'_eq]; simpa only [h_buffer] using hwf_r, by rw [hc'_eq]; simpa only [h_buffer] using hcap_r,
    by rw [hc'_eq]; simpa only [h_buffer] using hlen_r, by rw [hc'_eq]; simpa only [h_buffer] using hbyte_r,
    by rw [hc'_eq]; exact h_rcv,
    by rw [hc'_eq]; exact h_wf1, by rw [hc'_eq]; exact h_bd1, by rw [hc'_eq]; exact h_rcfg,
    by rw [hc'_eq]; exact h_op, by rw [hc'_eq]; exact h_isn,
    by rw [hc'_eq]; exact h_pu, by rw [hc'_eq]; exact h_pa,
    by rw [hc'_eq]; exact h_bnd, by rw [hc'_eq]; exact h_rst,
    by rw [hc'_eq]; exact h_kam, by rw [hc'_eq]; exact h_utm,
    by rw [hc'_eq]; exact h_lh, by rw [hc'_eq]; exact h_kaf,
    by rw [hc'_eq]; exact h_kaa, by rw [hc'_eq]; exact h_uta,
    by rw [hc'_eq]; exact h_se, by rw [hc'_eq]; exact h_gen,
    by rw [hc'_eq]; exact h_settings, by rw [hc'_eq]; exact h_r2m, by rw [hc'_eq, hr2s, h_r2sm],
    by rw [hc'_eq, hps, h_ps], by rw [hc'_eq, hnao, h_nao],
    by rw [hc'_eq]; exact h_tos, by rw [hc'_eq]; exact h_hl, by rw [hc'_eq]; exact h_rep,
    by rw [hc'_eq]; exact h_ch, by rw [hc'_eq]; exact h_ecn, by rw [hc'_eq]; exact h_rcold,
    by rw [hc'_eq]; exact h_alg, by rw [hc'_eq]; exact h_ots,
    by rw [hc'_eq]; exact h_ftw, by rw [hc'_eq]; exact h_twf, by rw [hc'_eq]; exact h_sact,
    by rw [hc'_eq]; exact h_sk1, by rw [hc'_eq]; exact h_skcap1,
    by rw [hc'_eq]; exact coldUrgent.trans h_scu, by rw [hc'_eq]; exact coldRxt.trans h_scr, by rw [hc'_eq]; exact coldMss.trans h_scpm,
    by rw [hc'_eq]; exact coldBytesAt.trans h_sctba, by rw [hc'_eq]; exact coldBytes.trans h_sctb, by rw [hc'_eq]; exact coldOffset.trans h_scto,
    by rw [hc'_eq]; exact repair⟩, ?_⟩
  constructor
  · intro partialAck
    have armed := timerArmed (by rw [hs1_max]; exact partialAck)
    rw [hc'_eq]
    rw [← h_ecn, ← h_tm]
    exact armed
  · refine ⟨?_, ?_⟩
    · intro full cold hold
      have coldSelf : (self1.incarnation.cold_mask &&& conn.COLD_RX) ≠ 0#u8 := by
        intro zero
        have hrx := h_cms1.2 (by simp only [coldRx, h_ecn, hold, Bool.or_true, Bool.true_or])
        exact hrx (congrArg UScalar.val zero)
      have tail := timerTail (by rw [hs1_max]; exact full) coldSelf (by rw [h_ecn]; exact hold)
      rw [hc'_eq]
      simpa only [h_tm, TcpEffect.rtoMs] using tail
    · rw [hc'_eq]
      refine ⟨karnSeq, karnTime, karnActive, ?_, ?_, ?_, ?_, ?_⟩
      · intro data
        dsimp only [c1] at observed
        rw [dataRtt data] at observed
        exact observed
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [← s1_us, ← h_now]; exact t_us
        · rw [← s1_ps]; exact t_ps
        · rw [← s1_os, ← h_now]; exact t_os
        · rcases t_rt with h | h | ⟨full, ece, hold, kept⟩
          · exact Or.inl h
          · exact Or.inr (Or.inl (by rw [← h_now]; exact h))
          · exact Or.inr (Or.inr ⟨full.trans hs1_max, ece, by rw [← h_ecn]; exact hold,
              by rw [kept, h_tm]⟩)
        · intro partialAck
          obtain ⟨u, _, r, o⟩ := t_part (by rw [hs1_max]; exact partialAck)
          exact ⟨by rw [← h_now]; exact u, r, fun hon => (o (h_id.trans hon)).trans h_now⟩
        · exact coldActive.trans s1_ua
      · intro synEdge
        exact ⟨c1, hvalid, rfl, synRtt synEdge, observed, rfl, rfl, rfl, rfl⟩
      · intro full free
        exact t_far (by rw [hs1_max]; exact full) (by rw [h_ecn]; exact free)
      · exact ⟨sackRun, h_nrtt, h_owner⟩

/-- Advancing SND.UNA keeps the recovery point and resets the stall clock
and retransmission count when data remains outstanding. A full ACK without the
RFC 3168 hold stops the retransmission timer (arrive.rs `advance_una_inner`:
`set_retransmit(FAR)`). The SACK scoreboard is pruned below the new SND.UNA
(`advance_una_cold`: `prune_below(ack)`), or, on the hot path, kept and empty. -/
theorem advance_una_inner_keeps_recovery_point (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (ack : U64) (stamps : Option (U32 × U32)) (ece_block : Bool)
    (hcms : ColdMaskSound c)
    (hsend_buf : RingWf lwB c.send_buffer)
    (flightWf : RowFlightWf lwE c)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.incarnation.send.una.val + 1) c.incarnation.send.max.val)
    (_hiss_lo : seq.CYCLE.val ≤ c.incarnation.send.iss.val) (hiss_hi : c.incarnation.send.iss.val < seq.LIMIT.val)
    (huna_ge : c.incarnation.send.iss.val ≤ c.incarnation.send.una.val)
    (huna_lt : c.incarnation.send.una.val < ack.val) (hack_le : ack.val ≤ c.incarnation.send.max.val)
    (hmax_lim : c.incarnation.send.max.val ≤ seq.LIMIT.val)
    (hwf : CongestionWf c.incarnation.congestion c.incarnation.cc.cubic)
    (hvalid : (RttProofs.config c.incarnation.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.incarnation.rtt).Bounded)
    (hacked_usize :
      min ack.val (match c.incarnation.send.fin with | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
        max c.incarnation.send.una.val (c.incarnation.send.iss.val + 1) < 2 ^ UScalarTy.Usize.numBits) :
    ∃ row : conn.Conn B E,
      arrive.Conn.advance_una_inner iR iM eR eM c ack stamps ece_block = ok row ∧
      row.congestion.recover = c.congestion.recover ∧
      (ack.val < c.send.max.val →
        row.retrans.retry_since = c.now ∧ row.retrans.retransmissions = 0#u8) ∧
      row.congestion.mss = c.congestion.mss ∧
      (ack = c.incarnation.send.max → c.incarnation.ecn.timer_hold = false →
        row.incarnation.timers.retransmit = seq.FAR) ∧
      (assemble.Runs.prune_below eR eM c.sacked ack = ok row.sacked ∨
        (row.sacked = c.sacked ∧ c.sacked.len.val = 0)) := by
  obtain ⟨row, ⟨recover, mss, stall⟩, facts, _, _, _, _, _, _, _, _, stopped, pruned, _⟩ :=
    advance_una_inner_total_with_timer iR iM eR eM lwB lwE c ack stamps ece_block
      hcms hsend_buf flightWf hsacked _hiss_lo hiss_hi huna_ge huna_lt hack_le hmax_lim hwf hvalid hbound hacked_usize
  exact ⟨row, facts.1, recover, stall, mss, stopped, pruned⟩

theorem advance_una_inner_host_frame (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (ack : U64) (stamps : Option (U32 × U32)) (ece_block : Bool)
    (hcms : ColdMaskSound c)
    (hsend_buf : RingWf lwB c.send_buffer)
    (flightWf : RowFlightWf lwE c)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.incarnation.send.una.val + 1) c.incarnation.send.max.val)
    (_hiss_lo : seq.CYCLE.val ≤ c.incarnation.send.iss.val) (hiss_hi : c.incarnation.send.iss.val < seq.LIMIT.val)
    (huna_ge : c.incarnation.send.iss.val ≤ c.incarnation.send.una.val)
    (huna_lt : c.incarnation.send.una.val < ack.val) (hack_le : ack.val ≤ c.incarnation.send.max.val)
    (hmax_lim : c.incarnation.send.max.val ≤ seq.LIMIT.val)
    (hwf : CongestionWf c.incarnation.congestion c.incarnation.cc.cubic)
    (hvalid : (RttProofs.config c.incarnation.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.incarnation.rtt).Bounded)
    (hacked_usize :
      min ack.val (match c.incarnation.send.fin with | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
        max c.incarnation.send.una.val (c.incarnation.send.iss.val + 1) < 2 ^ UScalarTy.Usize.numBits) :
    ∃ row : conn.Conn B E,
      arrive.Conn.advance_una_inner iR iM eR eM c ack stamps ece_block = ok row ∧
      row.next_rtt_config = c.next_rtt_config ∧ row.orphaned = c.orphaned := by
  obtain ⟨row, -, facts, _, _, _, _, _, _, _, _, _, _, hnrtt⟩ :=
    advance_una_inner_total_with_timer iR iM eR eM lwB lwE c ack stamps ece_block
      hcms hsend_buf flightWf hsacked _hiss_lo hiss_hi huna_ge huna_lt hack_le hmax_lim hwf hvalid hbound hacked_usize
  exact ⟨row, facts.1, hnrtt⟩

theorem advance_una_inner_total_spec (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (ack : U64) (stamps : Option (U32 × U32)) (ece_block : Bool)
    (hcms : ColdMaskSound c)
    (hsend_buf : RingWf lwB c.send_buffer)
    (flightWf : RowFlightWf lwE c)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.incarnation.send.una.val + 1) c.incarnation.send.max.val)
    (_hiss_lo : seq.CYCLE.val ≤ c.incarnation.send.iss.val) (hiss_hi : c.incarnation.send.iss.val < seq.LIMIT.val)
    (huna_ge : c.incarnation.send.iss.val ≤ c.incarnation.send.una.val)
    (huna_lt : c.incarnation.send.una.val < ack.val) (hack_le : ack.val ≤ c.incarnation.send.max.val)
    (hmax_lim : c.incarnation.send.max.val ≤ seq.LIMIT.val)
    (hwf : CongestionWf c.incarnation.congestion c.incarnation.cc.cubic)
    (hvalid : (RttProofs.config c.incarnation.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.incarnation.rtt).Bounded)
    (hacked_usize :
      min ack.val (match c.incarnation.send.fin with | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
        max c.incarnation.send.una.val (c.incarnation.send.iss.val + 1) < 2 ^ UScalarTy.Usize.numBits) :
    let finAt := match c.incarnation.send.fin with | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val
    let ackedNat := min ack.val finAt - max c.incarnation.send.una.val (c.incarnation.send.iss.val + 1)
    ∃ (c' : conn.Conn B E),
      arrive.Conn.advance_una_inner iR iM eR eM c ack stamps ece_block = ok c' ∧
      c'.incarnation.state = c.incarnation.state ∧
      TcpLayerArrive.AdvanceUnaFlightPost iR iM eR eM c c' ack ∧
      c'.incarnation.ack_owed = c.incarnation.ack_owed ∧ c'.changed = true ∧
      c'.nagle = c.nagle ∧ c'.incarnation.idle = c.incarnation.idle ∧ c'.incarnation.keep_alive_owed = c.incarnation.keep_alive_owed ∧
      c'.incarnation.ts_recent = c.incarnation.ts_recent ∧
      (c'.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      ColdMaskSound c' ∧
      c'.incarnation.has_rx_ack_window = c.incarnation.has_rx_ack_window ∧ c'.incarnation.last_rx_ack_window = c.incarnation.last_rx_ack_window ∧
      c'.now = c.now ∧ c'.incarnation.last_ack_sent = c.incarnation.last_ack_sent ∧ c'.incarnation.last_send = c.incarnation.last_send ∧
      c'.ack_delay_ms = c.ack_delay_ms ∧ c'.incarnation.ends = c.incarnation.ends ∧
      c'.incarnation.tx_base_sum = c.incarnation.tx_base_sum ∧ c'.incarnation.tx_max_len = c.incarnation.tx_max_len ∧ c'.incarnation.agreed = c.incarnation.agreed ∧
      c'.incarnation.timers.ack = c.incarnation.timers.ack ∧ c'.incarnation.timers.time_wait = c.incarnation.timers.time_wait ∧
      c'.incarnation.timers.persist = c.incarnation.timers.persist ∧ c'.incarnation.timers.idle = c.incarnation.timers.idle ∧
      (c'.incarnation.timers.wake.val = min c'.incarnation.timers.retransmit.val
        (min c'.incarnation.timers.ack.val (min c'.incarnation.timers.time_wait.val (min c'.incarnation.timers.persist.val c'.incarnation.timers.idle.val))) ∨
       c'.incarnation.timers = c.incarnation.timers) ∧
      c'.incarnation.send.iss = c.incarnation.send.iss ∧ c'.incarnation.send.una = ack ∧
      c'.incarnation.send.next = (if c.incarnation.send.next < ack then ack else c.incarnation.send.next) ∧
      c'.incarnation.send.max = c.incarnation.send.max ∧ c'.incarnation.send.window = c.incarnation.send.window ∧
      c'.incarnation.send.wl1 = c.incarnation.send.wl1 ∧ c'.incarnation.send.wl2 = c.incarnation.send.wl2 ∧
      c'.incarnation.send.max_window = c.incarnation.send.max_window ∧ c'.incarnation.send.fin = c.incarnation.send.fin ∧
      RingWf lwB c'.send_buffer ∧
      (lwB.view c'.send_buffer.storage).length = (lwB.view c.send_buffer.storage).length ∧
      c'.send_buffer.len.val = c.send_buffer.len.val - ackedNat ∧
      (∀ k, k < c'.send_buffer.len.val →
        ringByteAt lwB c'.send_buffer k = ringByteAt lwB c.send_buffer (ackedNat + k)) ∧
      c'.incarnation.recv = c.incarnation.recv ∧
      CongestionWf c'.incarnation.congestion c'.incarnation.cc.cubic ∧
      (RttProofs.tcp c'.incarnation.rtt).Bounded ∧ c'.incarnation.rtt_config = c.incarnation.rtt_config ∧
      c'.incarnation.opened = c.incarnation.opened ∧ c'.incarnation.isn = c.incarnation.isn ∧
      c'.incarnation.probes_unanswered = c.incarnation.probes_unanswered ∧ c'.incarnation.probe_answered = c.incarnation.probe_answered ∧
      c'.bound = c.bound ∧ c'.reset = c.reset ∧
      c'.keep_alive_ms = c.keep_alive_ms ∧ c'.user_timeout_ms = c.user_timeout_ms ∧
      c'.incarnation.last_heard = c.incarnation.last_heard ∧ c'.incarnation.keep_alive_from = c.incarnation.keep_alive_from ∧
      c'.incarnation.keep_alive_at = c.incarnation.keep_alive_at ∧ c'.incarnation.user_timeout_at = c.incarnation.user_timeout_at ∧
      c'.incarnation.soft_error = c.incarnation.soft_error ∧ c'.generation = c.generation ∧
      c'.settings = c.settings ∧ c'.settings.r2_ms = c.settings.r2_ms ∧
      c'.incarnation.retrans.r2_syn_ms = c.incarnation.retrans.r2_syn_ms ∧
      c'.incarnation.retrans.probe_seen = c.incarnation.retrans.probe_seen ∧
      c'.incarnation.retrans.negative_advice_owed = c.incarnation.retrans.negative_advice_owed ∧
      c'.tos = c.tos ∧ c'.hop_limit = c.hop_limit ∧ c'.reports = c.reports ∧
      c'.incarnation.challenge = c.incarnation.challenge ∧ c'.incarnation.ecn = c.incarnation.ecn ∧ c'.incarnation.recv_cold = c.incarnation.recv_cold ∧
      c'.settings.algorithm = c.settings.algorithm ∧ c'.offer_timestamps = c.offer_timestamps ∧
      c'.reopen.from_tw = false ∧ c'.incarnation.tw_at_far = c.incarnation.tw_at_far ∧
      c'.reopen.prev_max = c.reopen.prev_max ∧
      TcpLayerSackInv.RunsInv lwE c'.sacked (ack.val + 1) c.incarnation.send.max.val ∧
      (lwE.view c'.sacked.rows).length = (lwE.view c.sacked.rows).length ∧
      c'.incarnation.send_cold.urgent = c.incarnation.send_cold.urgent ∧
      c'.incarnation.send_cold.rxt = c.incarnation.send_cold.rxt ∧ c'.incarnation.send_cold.path_mss = c.incarnation.send_cold.path_mss ∧
      c'.incarnation.send_cold.ts_bytes_at = c.incarnation.send_cold.ts_bytes_at ∧
      c'.incarnation.send_cold.ts_bytes = c.incarnation.send_cold.ts_bytes ∧
      c'.incarnation.send_cold.ts_offset = c.incarnation.send_cold.ts_offset ∧
      c'.congestion.repair = c.congestion.repair := by
  obtain ⟨row, -, facts, _⟩ := advance_una_inner_total_with_timer iR iM eR eM lwB lwE c ack stamps ece_block
      hcms hsend_buf flightWf hsacked _hiss_lo hiss_hi huna_ge huna_lt hack_le hmax_lim hwf hvalid hbound hacked_usize
  exact ⟨row, facts⟩

/-- A partial ACK retains a finite retransmission timer or allocates its actual post-sample RTO. -/
theorem advance_una_inner_retransmit_armed (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (ack : U64) (stamps : Option (U32 × U32)) (ece_block : Bool)
    (hcms : ColdMaskSound c)
    (hsend_buf : RingWf lwB c.send_buffer)
    (flightWf : RowFlightWf lwE c)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.incarnation.send.una.val + 1) c.incarnation.send.max.val)
    (_hiss_lo : seq.CYCLE.val ≤ c.incarnation.send.iss.val) (hiss_hi : c.incarnation.send.iss.val < seq.LIMIT.val)
    (huna_ge : c.incarnation.send.iss.val ≤ c.incarnation.send.una.val)
    (huna_lt : c.incarnation.send.una.val < ack.val) (hack_le : ack.val ≤ c.incarnation.send.max.val)
    (hmax_lim : c.incarnation.send.max.val ≤ seq.LIMIT.val)
    (hwf : CongestionWf c.incarnation.congestion c.incarnation.cc.cubic)
    (hvalid : (RttProofs.config c.incarnation.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.incarnation.rtt).Bounded)
    (hacked_usize :
      min ack.val (match c.incarnation.send.fin with | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
        max c.incarnation.send.una.val (c.incarnation.send.iss.val + 1) < 2 ^ UScalarTy.Usize.numBits) :
    ∃ row : conn.Conn B E,
      arrive.Conn.advance_una_inner iR iM eR eM c ack stamps ece_block = ok row ∧
      (ack.val < c.incarnation.send.max.val → row.incarnation.timers.retransmit ≠ seq.FAR ∨
        seq.FAR.val ≤ row.now.val + max 1000 row.incarnation.rtt.rto.val ∨
        (row.incarnation.ecn.timer_hold = true ∧ c.incarnation.ecn.timer_hold = true ∧
          row.incarnation.timers.retransmit = c.incarnation.timers.retransmit)) := by
  obtain ⟨row, -, facts, armed, _⟩ := advance_una_inner_total_with_timer iR iM eR eM lwB lwE c ack stamps ece_block
      hcms hsend_buf flightWf hsacked _hiss_lo hiss_hi huna_ge huna_lt hack_le hmax_lim hwf hvalid hbound hacked_usize
  have run := facts.1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, sameEcn, _⟩ := facts
  have held : row.incarnation.ecn.timer_hold = c.incarnation.ecn.timer_hold :=
    congrArg conn.EcnState.timer_hold sameEcn
  exact ⟨row, run, fun partialAck => (armed partialAck).imp_right fun rest =>
    rest.imp_right fun ⟨state, timer⟩ => ⟨held.trans state, state, timer⟩⟩

/-- Full advancing ACKs expose exact retention or their actual post-update timer allocation. -/
theorem advance_una_inner_full_ack_timer (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (ack : U64) (stamps : Option (U32 × U32)) (ece_block : Bool)
    (hcms : ColdMaskSound c)
    (hsend_buf : RingWf lwB c.send_buffer)
    (flightWf : RowFlightWf lwE c)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.incarnation.send.una.val + 1) c.incarnation.send.max.val)
    (_hiss_lo : seq.CYCLE.val ≤ c.incarnation.send.iss.val) (hiss_hi : c.incarnation.send.iss.val < seq.LIMIT.val)
    (huna_ge : c.incarnation.send.iss.val ≤ c.incarnation.send.una.val)
    (huna_lt : c.incarnation.send.una.val < ack.val) (hack_le : ack.val ≤ c.incarnation.send.max.val)
    (hmax_lim : c.incarnation.send.max.val ≤ seq.LIMIT.val)
    (hwf : CongestionWf c.incarnation.congestion c.incarnation.cc.cubic)
    (hvalid : (RttProofs.config c.incarnation.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.incarnation.rtt).Bounded)
    (hacked_usize :
      min ack.val (match c.incarnation.send.fin with | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
        max c.incarnation.send.una.val (c.incarnation.send.iss.val + 1) < 2 ^ UScalarTy.Usize.numBits) :
    ∃ row : conn.Conn B E,
      arrive.Conn.advance_una_inner iR iM eR eM c ack stamps ece_block = ok row ∧
      (ack = c.incarnation.send.max → c.incarnation.ecn.timer_hold = true →
        (row.incarnation.timers.retransmit = c.incarnation.timers.retransmit ∧
          (core.num.U64.saturating_add row.now (TcpEffect.rtoMs row)).val ≤ row.incarnation.timers.retransmit.val) ∨
        row.incarnation.timers.retransmit = core.num.U64.saturating_add row.now (TcpEffect.rtoMs row)) := by
  obtain ⟨row, -, facts, _, tail, _⟩ := advance_una_inner_total_with_timer iR iM eR eM lwB lwE c ack stamps ece_block
      hcms hsend_buf flightWf hsacked _hiss_lo hiss_hi huna_ge huna_lt hack_le hmax_lim hwf hvalid hbound hacked_usize
  refine ⟨row, facts.1, ?_⟩
  intro full hold
  have cold : (c.incarnation.cold_mask &&& conn.COLD_RX) ≠ 0#u8 := by
    intro zero
    have hrx := hcms.2 (by simp only [coldRx, hold, Bool.or_true, Bool.true_or])
    exact hrx (congrArg UScalar.val zero)
  exact tail full cold hold

/-- A full advancing ECE ACK with the hold active retains a timer at
least as late as its actual post-sample timeout allocation. -/
theorem advance_una_inner_full_ack_ece_deadline (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (ack : U64) (stamps : Option (U32 × U32))
    (hcms : ColdMaskSound c)
    (hsend_buf : RingWf lwB c.send_buffer)
    (flightWf : RowFlightWf lwE c)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.incarnation.send.una.val + 1) c.incarnation.send.max.val)
    (_hiss_lo : seq.CYCLE.val ≤ c.incarnation.send.iss.val) (hiss_hi : c.incarnation.send.iss.val < seq.LIMIT.val)
    (huna_ge : c.incarnation.send.iss.val ≤ c.incarnation.send.una.val)
    (huna_lt : c.incarnation.send.una.val < ack.val) (hack_le : ack.val ≤ c.incarnation.send.max.val)
    (hmax_lim : c.incarnation.send.max.val ≤ seq.LIMIT.val)
    (hwf : CongestionWf c.incarnation.congestion c.incarnation.cc.cubic)
    (hvalid : (RttProofs.config c.incarnation.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.incarnation.rtt).Bounded)
    (hacked_usize :
      min ack.val (match c.incarnation.send.fin with | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
        max c.incarnation.send.una.val (c.incarnation.send.iss.val + 1) < 2 ^ UScalarTy.Usize.numBits) :
    ∃ row : conn.Conn B E,
      arrive.Conn.advance_una_inner iR iM eR eM c ack stamps true = ok row ∧
      (ack = c.incarnation.send.max → c.incarnation.ecn.timer_hold = true →
        (core.num.U64.saturating_add row.now (TcpEffect.rtoMs row)).val ≤ row.incarnation.timers.retransmit.val) := by
  obtain ⟨row, run, timer⟩ := advance_una_inner_full_ack_timer iR iM eR eM lwB lwE c ack stamps true
    hcms hsend_buf flightWf hsacked _hiss_lo hiss_hi huna_ge huna_lt hack_le hmax_lim hwf hvalid hbound hacked_usize
  refine ⟨row, run, ?_⟩
  intro full hold
  have result := timer full hold
  rcases result with ⟨_, bound⟩ | allocated
  · exact bound
  · rw [allocated]

/-- An advancing ACK can keep only a previously active Karn marker beyond its edge. -/
theorem advance_una_inner_retransmit_karn (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (ack : U64) (stamps : Option (U32 × U32)) (ece_block : Bool)
    (hcms : ColdMaskSound c)
    (hsend_buf : RingWf lwB c.send_buffer)
    (flightWf : RowFlightWf lwE c)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.incarnation.send.una.val + 1) c.incarnation.send.max.val)
    (_hiss_lo : seq.CYCLE.val ≤ c.incarnation.send.iss.val) (hiss_hi : c.incarnation.send.iss.val < seq.LIMIT.val)
    (huna_ge : c.incarnation.send.iss.val ≤ c.incarnation.send.una.val)
    (huna_lt : c.incarnation.send.una.val < ack.val) (hack_le : ack.val ≤ c.incarnation.send.max.val)
    (hmax_lim : c.incarnation.send.max.val ≤ seq.LIMIT.val)
    (hwf : CongestionWf c.incarnation.congestion c.incarnation.cc.cubic)
    (hvalid : (RttProofs.config c.incarnation.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.incarnation.rtt).Bounded)
    (hacked_usize :
      min ack.val (match c.incarnation.send.fin with | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
        max c.incarnation.send.una.val (c.incarnation.send.iss.val + 1) < 2 ^ UScalarTy.Usize.numBits) :
    ∃ row : conn.Conn B E,
      arrive.Conn.advance_una_inner iR iM eR eM c ack stamps ece_block = ok row ∧
      (ack.val < c.incarnation.send.max.val → row.incarnation.timers.retransmit ≠ seq.FAR ∨
        seq.FAR.val ≤ row.now.val + max 1000 row.incarnation.rtt.rto.val ∨
        (row.incarnation.ecn.timer_hold = true ∧ c.incarnation.ecn.timer_hold = true ∧
          row.incarnation.timers.retransmit = c.incarnation.timers.retransmit)) ∧
      row.incarnation.karn.seq = c.incarnation.karn.seq ∧ row.incarnation.karn.sent_at = c.incarnation.karn.sent_at ∧
      (row.incarnation.karn.active = true → c.incarnation.karn.active = true ∧ ack.val < c.incarnation.karn.seq.val) ∧
      (c.incarnation.send.iss.val < c.incarnation.send.una.val →
        AckRttObservation iR iM eR eM c stamps ack row.incarnation.rtt hvalid) ∧
      (row.ecn.timer_hold = true → row.timers.retransmit = seq.FAR →
        (c.ecn.timer_hold = true ∧ c.timers.retransmit = seq.FAR) ∨
          seq.FAR.val ≤ row.now.val + max 1000 row.rtt.rto.val) := by
  obtain ⟨row, -, facts, armed, full, k1, k2, k3, k4, _⟩ := advance_una_inner_total_with_timer iR iM eR eM lwB lwE c ack stamps ece_block
      hcms hsend_buf flightWf hsacked _hiss_lo hiss_hi huna_ge huna_lt hack_le hmax_lim hwf hvalid hbound hacked_usize
  have run := facts.1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, sameEcn, _⟩ := facts
  have held : row.incarnation.ecn.timer_hold = c.incarnation.ecn.timer_hold :=
    congrArg conn.EcnState.timer_hold sameEcn
  refine ⟨row, run, (fun partialAck => (armed partialAck).imp_right fun rest =>
    rest.imp_right fun ⟨state, timer⟩ => ⟨held.trans state, state, timer⟩), k1, k2, k3.mp, k4, ?_⟩
  intro hold far
  have before := held.symm.trans hold
  by_cases whole : ack = c.send.max
  · have cold : (c.incarnation.cold_mask &&& conn.COLD_RX) ≠ 0#u8 := by
      intro zero
      have hrx := hcms.2 (by simp only [coldRx, before, Bool.or_true, Bool.true_or])
      exact hrx (congrArg UScalar.val zero)
    rcases full whole cold before with ⟨kept, _⟩ | allocated
    · exact Or.inl ⟨before, kept.symm.trans far⟩
    · right
      have sat := congrArg UScalar.val (allocated.symm.trans far)
      rw [core.num.U64.saturating_add_val_eq,
        TcpEffect.rtoMs_val] at sat
      have bound := Nat.min_le_right (UScalar.max .U64)
        (row.now.val + min row.rtt.rto.val seq.FAR.val)
      rw [sat] at bound
      omega
  · have partialAck : ack.val < c.send.max.val := by
      have different : ack.val ≠ c.send.max.val := fun equal => whole (UScalar.eq_of_val_eq equal)
      exact Nat.lt_of_le_of_ne (show ack.val ≤ c.send.max.val from hack_le) different
    rcases (armed partialAck).resolve_left (fun finite => finite far) with allocated | ⟨oldHold, kept⟩
    · exact Or.inr allocated
    · exact Or.inl ⟨oldHold, kept.symm.trans far⟩

/-- An advancing ACK keeps an active Karn marker it does not cover, with Timestamps off
(RFC 6298 section 3: the timed segment is not yet acknowledged, so no sample is taken). -/
theorem advance_una_inner_karn_kept (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (ack : U64) (stamps : Option (U32 × U32)) (ece_block : Bool)
    (hcms : ColdMaskSound c)
    (hsend_buf : RingWf lwB c.send_buffer)
    (flightWf : RowFlightWf lwE c)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.incarnation.send.una.val + 1) c.incarnation.send.max.val)
    (_hiss_lo : seq.CYCLE.val ≤ c.incarnation.send.iss.val) (hiss_hi : c.incarnation.send.iss.val < seq.LIMIT.val)
    (huna_ge : c.incarnation.send.iss.val ≤ c.incarnation.send.una.val)
    (huna_lt : c.incarnation.send.una.val < ack.val) (hack_le : ack.val ≤ c.incarnation.send.max.val)
    (hmax_lim : c.incarnation.send.max.val ≤ seq.LIMIT.val)
    (hwf : CongestionWf c.incarnation.congestion c.incarnation.cc.cubic)
    (hvalid : (RttProofs.config c.incarnation.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.incarnation.rtt).Bounded)
    (hacked_usize :
      min ack.val (match c.incarnation.send.fin with | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
        max c.incarnation.send.una.val (c.incarnation.send.iss.val + 1) < 2 ^ UScalarTy.Usize.numBits) :
    ∃ row : conn.Conn B E,
      arrive.Conn.advance_una_inner iR iM eR eM c ack stamps ece_block = ok row ∧
      (c.incarnation.agreed.stamps = .Off → c.incarnation.karn.active = true →
        ack.val < c.incarnation.karn.seq.val → row.incarnation.karn.active = true) := by
  obtain ⟨row, -, facts, _, _, _, _, active, _⟩ := advance_una_inner_total_with_timer iR iM eR eM lwB lwE c ack stamps ece_block
      hcms hsend_buf flightWf hsacked _hiss_lo hiss_hi huna_ge huna_lt hack_le hmax_lim hwf hvalid hbound hacked_usize
  exact ⟨row, facts.1, fun _ wasActive beyond => active.mpr ⟨wasActive, beyond⟩⟩

/-- The ACK that acknowledges our SYN (SND.UNA = ISS before it, RFC 6298 sections 2.1 to 2.5
and 5.7): `left_handshake_edge` first ends the handshake's RTT state (`begin_data`: the RTO
is 3 s when the SYN timed out, else as it was), then the ACK's RTT sample, if any, is
observed on that row `x` (`AckRttObservation`, which leaves the RTO of `x` when there is
no sample). -/
theorem advance_una_inner_syn_observation (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (ack : U64) (stamps : Option (U32 × U32)) (ece_block : Bool)
    (hcms : ColdMaskSound c)
    (hsend_buf : RingWf lwB c.send_buffer)
    (flightWf : RowFlightWf lwE c)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.incarnation.send.una.val + 1) c.incarnation.send.max.val)
    (_hiss_lo : seq.CYCLE.val ≤ c.incarnation.send.iss.val) (hiss_hi : c.incarnation.send.iss.val < seq.LIMIT.val)
    (huna_ge : c.incarnation.send.iss.val ≤ c.incarnation.send.una.val)
    (huna_lt : c.incarnation.send.una.val < ack.val) (hack_le : ack.val ≤ c.incarnation.send.max.val)
    (hmax_lim : c.incarnation.send.max.val ≤ seq.LIMIT.val)
    (hwf : CongestionWf c.incarnation.congestion c.incarnation.cc.cubic)
    (hvalid : (RttProofs.config c.incarnation.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.incarnation.rtt).Bounded)
    (hacked_usize :
      min ack.val (match c.incarnation.send.fin with | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
        max c.incarnation.send.una.val (c.incarnation.send.iss.val + 1) < 2 ^ UScalarTy.Usize.numBits) :
    ∃ row : conn.Conn B E,
      arrive.Conn.advance_una_inner iR iM eR eM c ack stamps ece_block = ok row ∧
      (c.incarnation.send.una = c.incarnation.send.iss →
        ∃ (x : conn.Conn B E) (valid : (RttProofs.config x.incarnation.rtt_config).Valid),
          x.incarnation.rtt_config = c.incarnation.rtt_config ∧
          fictionet_core.rtt.Tcp.begin_data c.incarnation.rtt = ok x.incarnation.rtt ∧
          AckRttObservation iR iM eR eM x stamps ack row.incarnation.rtt valid ∧
          x.now = c.now ∧ x.incarnation.karn = c.incarnation.karn ∧
          x.incarnation.agreed = c.incarnation.agreed ∧
          x.incarnation.send_cold.ts_offset = c.incarnation.send_cold.ts_offset) := by
  obtain ⟨row, -, facts, _, _, _, _, _, _, _, syn, -⟩ := advance_una_inner_total_with_timer iR iM eR eM lwB lwE c ack stamps ece_block
      hcms hsend_buf flightWf hsacked _hiss_lo hiss_hi huna_ge huna_lt hack_le hmax_lim hwf hvalid hbound hacked_usize
  exact ⟨row, facts.1, syn⟩

/-- The retransmission clocks an advancing ACK leaves (`AdvanceUnaTimers`). -/
theorem advance_una_inner_timer_frame (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (ack : U64) (stamps : Option (U32 × U32)) (ece_block : Bool)
    (hcms : ColdMaskSound c)
    (hsend_buf : RingWf lwB c.send_buffer)
    (flightWf : RowFlightWf lwE c)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.incarnation.send.una.val + 1) c.incarnation.send.max.val)
    (_hiss_lo : seq.CYCLE.val ≤ c.incarnation.send.iss.val) (hiss_hi : c.incarnation.send.iss.val < seq.LIMIT.val)
    (huna_ge : c.incarnation.send.iss.val ≤ c.incarnation.send.una.val)
    (huna_lt : c.incarnation.send.una.val < ack.val) (hack_le : ack.val ≤ c.incarnation.send.max.val)
    (hmax_lim : c.incarnation.send.max.val ≤ seq.LIMIT.val)
    (hwf : CongestionWf c.incarnation.congestion c.incarnation.cc.cubic)
    (hvalid : (RttProofs.config c.incarnation.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.incarnation.rtt).Bounded)
    (hacked_usize :
      min ack.val (match c.incarnation.send.fin with | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
        max c.incarnation.send.una.val (c.incarnation.send.iss.val + 1) < 2 ^ UScalarTy.Usize.numBits) :
    ∃ row : conn.Conn B E,
      arrive.Conn.advance_una_inner iR iM eR eM c ack stamps ece_block = ok row ∧
      AdvanceUnaTimers c row ack ece_block := by
  obtain ⟨row, -, facts, _, _, _, _, _, _, timers, _⟩ := advance_una_inner_total_with_timer iR iM eR eM lwB lwE c ack stamps ece_block
      hcms hsend_buf flightWf hsacked _hiss_lo hiss_hi huna_ge huna_lt hack_le hmax_lim hwf hvalid hbound hacked_usize
  exact ⟨row, facts.1, timers⟩

end ConnUna

#print axioms TcpLayerTopCloseArriveUnaSpec.advance_una_inner_total_spec

#print axioms TcpLayerTopCloseArriveUnaSpec.advance_una_inner_retransmit_armed

#print axioms TcpLayerTopCloseArriveUnaSpec.advance_una_inner_retransmit_karn

#print axioms TcpLayerTopCloseArriveUnaSpec.advance_una_inner_karn_kept

end TcpLayerTopCloseArriveUnaSpec

#print axioms TcpLayerTopCloseArriveUnaSpec.advance_una_inner_full_ack_ece_deadline

#print axioms TcpLayerTopCloseArriveUnaSpec.advance_una_inner_full_ack_timer
