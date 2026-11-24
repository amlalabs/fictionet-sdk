import TcpLayerTopTimersTickRow
import TcpLayerCongestion
import TcpLayerCubic

/-! # Phase 4 RTO expiry and `Conn::tick` specifications (`TcpLayerTopTimersTickRto`)

Exact specifications and invariant/RFC bridges for:
* `conn.Conn.unsent`
* `arrive.Conn.listen_again` and `arrive.Conn.restore_time_wait` (`T5` SynReceived R2 recovery)
* `congestion.flight`, `congestion.loss_threshold`, `congestion.cubic_ssthresh`,
  `congestion.timeout`, `congestion.cubic_timeout`
* `fictionet_core.rtt.Tcp.expire` (totality, `Bounded`, `[1000, 60000]` bounds, and `rtoAfter` step)
* `output.Conn.retransmit_timeout` (all 4 branches: `restore_time_wait`, `listen_again`,
  R2 `close_row`, and non-closing RTO backoff)
* `output.Conn.tick` and `tick_if_not_deferred` (full branch decomposition)
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)
open TcpLayerTopTimersTickRow

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersTickRto

/-! ## 1. `conn.Conn.unsent`, `listen_again`, and `restore_time_wait` -/

theorem conn_unsent_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) :
    ∃ u : U64, conn.Conn.unsent bR bM eR eM row = ok u ∧
      u.val = row.send.buffer.len.val - (row.send.next.val - row.send.una.val) := by
  unfold conn.Conn.unsent
  obtain ⟨sent, hsent, hsentv⟩ := seq_sub0_spec row.send.next row.send.una
  rw [hsent, bind_ok]
  simp only [lift, bind_ok]
  obtain ⟨u, hu, huv⟩ := seq_sub0_spec (UScalar.cast .U64 row.send.buffer.len) sent
  refine ⟨u, hu, ?_⟩
  have hcast : (UScalar.cast .U64 row.send.buffer.len).val = row.send.buffer.len.val := by
    rw [UScalar.cast_val_eq]
    have hlt : row.send.buffer.len.val < 2 ^ UScalarTy.U64.numBits := by
      have hb := row.send.buffer.len.hBounds
      have : UScalar.max .Usize ≤ 2 ^ 64 - 1 := by
        cases hsz : System.Platform.numBits_eq <;> simp [UScalar.max, hsz]
      simp only [UScalarTy.numBits]
      omega
    exact Nat.mod_eq_of_lt hlt
  omega

theorem listen_again_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) :
    ∃ rs row', conn.ReopenState.NONE = ok rs ∧
      arrive.Conn.listen_again bR bM eR eM row = ok row' ∧
      row' = { row with
        state := conn.State.Listen,
        ack_owed := false,
        keep_alive_owed := conn.KeepAlive.No,
        cold_mask := row.cold_mask &&& ~~~ conn.COLD_DEFERRED,
        timers := conn.Timers.NONE,
        send := { row.send with
          buffer := { row.send.buffer with start := 0#usize, len := 0#usize },
          fin := conn.Fin.None },
        recv := { row.recv with
          buffer := { row.recv.buffer with start := 0#usize, len := 0#usize },
          fin := false,
          early := { row.recv.early with len := 0#usize } },
        keep_alive_at := seq.FAR,
        user_timeout_at := seq.FAR,
        reopen := rs } ∧
      (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 ∧
      row'.timers.wake = seq.FAR ∧
      rs.from_tw = false ∧ rs.tw_at_far = false := by
  obtain ⟨rs, hrs_eq, htw, hftw⟩ := reopenState_none_total
  have hcm_zero : ((row.cold_mask &&& ~~~ conn.COLD_DEFERRED).val &&& conn.COLD_DEFERRED.val) = 0 := by
    have hval : (row.cold_mask &&& ~~~ conn.COLD_DEFERRED).val =
        (row.cold_mask.bv &&& ~~~ conn.COLD_DEFERRED.bv).toNat := rfl
    have hbv : (row.cold_mask.bv &&& ~~~ conn.COLD_DEFERRED.bv) &&& conn.COLD_DEFERRED.bv = 0#8 := by
      rw [BitVec.and_assoc, BitVec.not_and_self]; simp
    rw [hval]
    have hnat := congrArg BitVec.toNat hbv
    simpa [BitVec.toNat_and] using hnat
  refine ⟨rs, { row with
        state := conn.State.Listen,
        ack_owed := false,
        keep_alive_owed := conn.KeepAlive.No,
        cold_mask := row.cold_mask &&& ~~~ conn.COLD_DEFERRED,
        timers := conn.Timers.NONE,
        send := { row.send with
          buffer := { row.send.buffer with start := 0#usize, len := 0#usize },
          fin := conn.Fin.None },
        recv := { row.recv with
          buffer := { row.recv.buffer with start := 0#usize, len := 0#usize },
          fin := false,
          early := { row.recv.early with len := 0#usize } },
        keep_alive_at := seq.FAR,
        user_timeout_at := seq.FAR,
        reopen := rs }, hrs_eq, ?_, rfl, hcm_zero, by simp [conn.Timers.NONE], hftw, htw⟩
  unfold arrive.Conn.listen_again
  simp only [ring.Ring.clear, assemble.Runs.clear, bind_ok]
  rw [hrs_eq, bind_ok]
  simp only [lift, bind_ok]

theorem restore_time_wait_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) :
    let sv := row.reopen.saved
    ∃ tws (mask : U8) (wake_t : U64) row',
      conn.TimeWaitSaved.NONE = ok tws ∧
      arrive.Conn.restore_time_wait bR bM eR eM row = ok row' ∧
      wake_t.val = sv.time_wait_at.val ∧
      (mask.val &&& conn.COLD_DEFERRED.val) = (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      row' = { row with
        state := conn.State.TimeWait,
        ack_owed := false,
        changed := true,
        cold_mask := mask,
        nagle := sv.nagle,
        idle := if (sv.keep_alive_ms &&& sv.user_timeout_ms) = seq.FAR
          then conn.Idle.Off else conn.Idle.On,
        ts_recent := sv.ts_recent,
        has_rx_ack_window := sv.has_rx_ack_window,
        last_rx_ack_window := sv.last_rx_ack_window,
        last_ack_sent := sv.last_ack_sent,
        agreed := sv.agreed,
        timers := { conn.Timers.NONE with time_wait := sv.time_wait_at, wake := wake_t },
        send := {
          iss := sv.send_iss,
          una := sv.send_max,
          next := sv.send_max,
          max := sv.send_max,
          window := sv.send_window,
          wl1 := sv.send_wl1,
          wl2 := sv.send_wl2,
          max_window := sv.send_max_window,
          buffer := { row.send.buffer with start := 0#usize, len := 0#usize },
          fin := sv.send_fin },
        recv := { row.recv with
          next := sv.recv_next,
          edge := sv.recv_edge,
          buffer := { row.recv.buffer with start := 0#usize, len := 0#usize },
          irs := sv.recv_irs,
          urgent := sv.recv_urgent,
          fin := true,
          early := { row.recv.early with len := 0#usize } },
        congestion := sv.cc_state,
        rtt := sv.rtt,
        opened := sv.opened,
        probe_answered := sv.probe_answered,
        keep_alive_ms := sv.keep_alive_ms,
        user_timeout_ms := sv.user_timeout_ms,
        keep_alive_at := seq.FAR,
        user_timeout_at := seq.FAR,
        retrans := { row.retrans with r2_ms := sv.r2_ms },
        tos := sv.tos,
        hop_limit := sv.hop_limit,
        reports := { row.reports with enabled := sv.reports_enabled },
        reopen := { row.reopen with saved := tws, from_tw := false, tw_at_far := sv.tw_at_far },
        ecn := sv.ecn,
        send_cold := sv.send_cold,
        recv_cold := { row.recv_cold with ts_recent_at := sv.ts_recent_at },
        cc := { row.cc with algorithm := sv.algorithm } } := by
  dsimp only
  obtain ⟨tws, htws_eq⟩ := timeWaitSaved_none_total
  refine ⟨tws, ?_⟩
  have hbody : ∃ (mask : U8) (wake_t : U64) row',
      arrive.Conn.restore_time_wait bR bM eR eM row = ok row' ∧
      wake_t.val = row.reopen.saved.time_wait_at.val ∧
      (mask.val &&& conn.COLD_DEFERRED.val) = (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      row' = { row with
        state := conn.State.TimeWait,
        ack_owed := false,
        changed := true,
        cold_mask := mask,
        nagle := row.reopen.saved.nagle,
        idle := if (row.reopen.saved.keep_alive_ms &&& row.reopen.saved.user_timeout_ms) = seq.FAR
          then conn.Idle.Off else conn.Idle.On,
        ts_recent := row.reopen.saved.ts_recent,
        has_rx_ack_window := row.reopen.saved.has_rx_ack_window,
        last_rx_ack_window := row.reopen.saved.last_rx_ack_window,
        last_ack_sent := row.reopen.saved.last_ack_sent,
        agreed := row.reopen.saved.agreed,
        timers := { conn.Timers.NONE with time_wait := row.reopen.saved.time_wait_at, wake := wake_t },
        send := {
          iss := row.reopen.saved.send_iss,
          una := row.reopen.saved.send_max,
          next := row.reopen.saved.send_max,
          max := row.reopen.saved.send_max,
          window := row.reopen.saved.send_window,
          wl1 := row.reopen.saved.send_wl1,
          wl2 := row.reopen.saved.send_wl2,
          max_window := row.reopen.saved.send_max_window,
          buffer := { row.send.buffer with start := 0#usize, len := 0#usize },
          fin := row.reopen.saved.send_fin },
        recv := { row.recv with
          next := row.reopen.saved.recv_next,
          edge := row.reopen.saved.recv_edge,
          buffer := { row.recv.buffer with start := 0#usize, len := 0#usize },
          irs := row.reopen.saved.recv_irs,
          urgent := row.reopen.saved.recv_urgent,
          fin := true,
          early := { row.recv.early with len := 0#usize } },
        congestion := row.reopen.saved.cc_state,
        rtt := row.reopen.saved.rtt,
        opened := row.reopen.saved.opened,
        probe_answered := row.reopen.saved.probe_answered,
        keep_alive_ms := row.reopen.saved.keep_alive_ms,
        user_timeout_ms := row.reopen.saved.user_timeout_ms,
        keep_alive_at := seq.FAR,
        user_timeout_at := seq.FAR,
        retrans := { row.retrans with r2_ms := row.reopen.saved.r2_ms },
        tos := row.reopen.saved.tos,
        hop_limit := row.reopen.saved.hop_limit,
        reports := { row.reports with enabled := row.reopen.saved.reports_enabled },
        reopen := { row.reopen with saved := tws, from_tw := false, tw_at_far := row.reopen.saved.tw_at_far },
        ecn := row.reopen.saved.ecn,
        send_cold := row.reopen.saved.send_cold,
        recv_cold := { row.recv_cold with ts_recent_at := row.reopen.saved.ts_recent_at },
        cc := { row.cc with algorithm := row.reopen.saved.algorithm } } := by
    unfold arrive.Conn.restore_time_wait
    rw [htws_eq, bind_ok]
    simp only [lift, bind_ok]
    set sv := row.reopen.saved
    set idle' : conn.Idle :=
      if (sv.keep_alive_ms &&& sv.user_timeout_ms) = seq.FAR
      then conn.Idle.Off else conn.Idle.On
    have hidle_eq : (if (sv.keep_alive_ms &&& sv.user_timeout_ms) = seq.FAR
        then ok conn.Idle.Off else ok conn.Idle.On) = ok idle' := by
      by_cases h : (sv.keep_alive_ms &&& sv.user_timeout_ms) = seq.FAR <;> simp [idle', h]
    rw [hidle_eq, bind_ok]
    obtain ⟨wake_t, hwake, hwakev⟩ := timers_settle_spec { conn.Timers.NONE with time_wait := sv.time_wait_at }
    rw [hwake, bind_ok]
    have hwake_sv : wake_t.val = sv.time_wait_at.val := by
      have hb := u64_val_le_far sv.time_wait_at
      simp only [conn.Timers.NONE] at hwakev
      omega
    simp only [ring.Ring.clear, assemble.Runs.clear, bind_ok]
    set rowMid : conn.Conn B E :=
      { row with
        state := conn.State.TimeWait,
        ack_owed := false,
        nagle := sv.nagle,
        idle := idle',
        ts_recent := sv.ts_recent,
        has_rx_ack_window := sv.has_rx_ack_window,
        last_rx_ack_window := sv.last_rx_ack_window,
        last_ack_sent := sv.last_ack_sent,
        agreed := sv.agreed,
        timers := { conn.Timers.NONE with time_wait := sv.time_wait_at, wake := wake_t },
        send := {
          iss := sv.send_iss,
          una := sv.send_max,
          next := sv.send_max,
          max := sv.send_max,
          window := sv.send_window,
          wl1 := sv.send_wl1,
          wl2 := sv.send_wl2,
          max_window := sv.send_max_window,
          buffer := { row.send.buffer with start := 0#usize, len := 0#usize },
          fin := sv.send_fin },
        recv := { row.recv with
          next := sv.recv_next,
          edge := sv.recv_edge,
          buffer := { row.recv.buffer with start := 0#usize, len := 0#usize },
          irs := sv.recv_irs,
          urgent := sv.recv_urgent,
          fin := true,
          early := { row.recv.early with len := 0#usize } },
        congestion := sv.cc_state,
        rtt := sv.rtt,
        opened := sv.opened,
        probe_answered := sv.probe_answered,
        keep_alive_ms := sv.keep_alive_ms,
        user_timeout_ms := sv.user_timeout_ms,
        keep_alive_at := seq.FAR,
        user_timeout_at := seq.FAR,
        retrans := { row.retrans with r2_ms := sv.r2_ms },
        tos := sv.tos,
        hop_limit := sv.hop_limit,
        reports := { row.reports with enabled := sv.reports_enabled },
        reopen := { row.reopen with saved := tws, from_tw := false, tw_at_far := sv.tw_at_far },
        ecn := sv.ecn,
        send_cold := sv.send_cold,
        recv_cold := { row.recv_cold with ts_recent_at := sv.ts_recent_at },
        cc := { row.cc with algorithm := sv.algorithm } }
    obtain ⟨mask, hmask, hcm_eq⟩ := refresh_cold_mask_spec bR bM eR eM rowMid
    rw [hmask, bind_ok]
    exact ⟨mask, wake_t, { rowMid with cold_mask := mask, changed := true }, rfl, hwake_sv, hcm_eq, rfl⟩
  obtain ⟨mask, wake_t, row', h1, h2, h3, h4⟩ := hbody
  exact ⟨mask, wake_t, row', htws_eq, h1, h2, h3, h4⟩

/-! ## 2. `congestion.flight`, `loss_threshold`, `cubic_ssthresh`, `timeout`, `cubic_timeout` -/

theorem congestion_flight_spec (una next : U64) :
    ∃ f : U64, congestion.flight una next = ok f ∧ f.val = next.val - una.val := by
  unfold congestion.flight
  exact seq_sub0_spec next una

theorem congestion_loss_threshold_spec (flight mss : U64) (hmss : mss.val ≤ 65535) :
    ∃ th : U64, congestion.loss_threshold flight mss = ok th ∧
      th.val = max (flight.val / 2) (2 * mss.val) := by
  unfold congestion.loss_threshold
  obtain ⟨i, hi, hiv⟩ := UScalar.div_spec flight (y := 2#u64) (by decide)
  have hlt : (2#u64).val * mss.val ≤ U64.max := by simp [U64.max, UScalar.max, U64.numBits]; omega
  obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (UScalar.mul_spec (x := 2#u64) (y := mss) hlt)
  rw [hi, bind_ok, hi1, bind_ok]
  obtain ⟨m, hm, hmv⟩ := seq_max64_spec i i1
  exact ⟨m, hm, by omega⟩

theorem congestion_cubic_ssthresh_spec (flight mss : U64)
    (hfl : flight.val ≤ 1073741826) (hmss : mss.val ≤ 65535) :
    ∃ th : U64, congestion.cubic_ssthresh flight mss = ok th ∧
      th.val = max (flight.val * 7 / 10) (2 * mss.val) := by
  unfold congestion.cubic_ssthresh
  simp only [lift, bind_ok]
  have hcast1 : (UScalar.cast .U128 flight).val = flight.val := by
    rw [UScalar.cast_val_eq]
    have hlt : flight.val < 2 ^ UScalarTy.U128.numBits := by
      simp only [UScalarTy.numBits]; omega
    exact Nat.mod_eq_of_lt hlt
  have hle : (UScalar.cast .U128 flight).val * (7#u128).val ≤ U128.max := by
    rw [hcast1]; simp [U128.max, UScalar.max, U128.numBits]; omega
  obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (UScalar.mul_spec (x := UScalar.cast .U128 flight) (y := 7#u128) hle)
  rw [hi1, bind_ok]
  obtain ⟨i2, hi2, hi2v⟩ := UScalar.div_spec i1 (y := 10#u128) (by decide)
  rw [hi2, bind_ok]
  have hi2v' : i2.val = flight.val * 7 / 10 := by rw [hi2v, hi1v, hcast1]; rfl
  have hcast2 : (UScalar.cast .U64 i2).val = flight.val * 7 / 10 := by
    rw [UScalar.cast_val_eq]
    have hlt : i2.val < 2 ^ UScalarTy.U64.numBits := by
      simp only [UScalarTy.numBits]; omega
    rw [Nat.mod_eq_of_lt hlt, hi2v']
  have hlt2 : (2#u64).val * mss.val ≤ U64.max := by simp [U64.max, UScalar.max, U64.numBits]; omega
  obtain ⟨i3, hi3, hi3v⟩ := ok_of_spec (UScalar.mul_spec (x := 2#u64) (y := mss) hlt2)
  rw [hi3, bind_ok]
  obtain ⟨m, hm, hmv⟩ := seq_max64_spec (UScalar.cast .U64 i2) i3
  exact ⟨m, hm, by omega⟩

theorem congestion_timeout_spec (c : congestion.Congestion) (flight next : U64)
    (hmss : c.mss.val ≤ 65535) :
    ∃ c' : congestion.Congestion,
      congestion.timeout c flight next = ok c' ∧
      c'.cwnd = c.mss ∧
      c'.mss = c.mss ∧
      c'.duplicate_acks = 0#u64 ∧
      c'.recovery = congestion.Recovery.Timeout ∧
      c'.recover.val = next.val - 1 ∧
      c'.ssthresh.val =
        (match c.recovery with
         | .Timeout => c.ssthresh.val
         | _ => max (flight.val / 2) (2 * c.mss.val)) := by
  unfold congestion.timeout
  cases hr : c.recovery with
  | Timeout =>
    simp only [bind_ok, ↓reduceIte]
    obtain ⟨rec, hrec, hrecv⟩ := seq_sub0_spec next 1#u64
    rw [hrec, bind_ok]
    exact ⟨_, rfl, rfl, rfl, rfl, rfl, hrecv, rfl⟩
  | None | Fast =>
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨th, hth, hthv⟩ := congestion_loss_threshold_spec flight c.mss hmss
    rw [hth, bind_ok]
    obtain ⟨rec, hrec, hrecv⟩ := seq_sub0_spec next 1#u64
    rw [hrec, bind_ok]
    exact ⟨_, rfl, rfl, rfl, rfl, rfl, hrecv, hthv⟩

theorem congestion_cubic_timeout_spec (c : congestion.Congestion) (cb : congestion.Cubic)
    (flight next : U64) (hfl : flight.val ≤ 1073741826) (hmss : c.mss.val ≤ 65535) :
    ∃ c' cb',
      congestion.cubic_timeout c cb flight next = ok (c', cb') ∧
      c'.cwnd = c.mss ∧
      c'.mss = c.mss ∧
      c'.duplicate_acks = 0#u64 ∧
      c'.recovery = congestion.Recovery.Timeout ∧
      c'.recover.val = next.val - 1 ∧
      c'.ssthresh.val =
        (match c.recovery with
         | .Timeout => c.ssthresh.val
         | _ => max (flight.val * 7 / 10) (2 * c.mss.val)) := by
  unfold congestion.cubic_timeout
  cases hr : c.recovery with
  | Timeout =>
    simp only [bind_ok, ↓reduceIte]
    obtain ⟨rec, hrec, hrecv⟩ := seq_sub0_spec next 1#u64
    rw [hrec, bind_ok]
    exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, hrecv, rfl⟩
  | None | Fast =>
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨th, hth, hthv⟩ := congestion_cubic_ssthresh_spec flight c.mss hfl hmss
    rw [hth, bind_ok]
    obtain ⟨rec, hrec, hrecv⟩ := seq_sub0_spec next 1#u64
    rw [hrec, bind_ok]
    exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, hrecv, hthv⟩

/-! ## 3. `fictionet_core.rtt.Tcp.expire` and `rtoAfter` step -/

theorem rtoAfter_snoc_timerExpired {M : Type} (p : RtoProfile) (a : Agreed)
    (tr : List (Entry M)) (t : Nat)
    (heo : (earliestOutstanding a (proj tr)).isSome = true) :
    let rt := rtoAfter p a tr
    rtoAfter p a (tr ++ [.timerExpired t]) =
      { rt with
        rto := match p.cap with | none => 2 * rt.rto | some c => min c (2 * rt.rto)
        backoffs := rt.backoffs + 1
        shortSyn := rt.shortSyn || (awaitingSynAck a (proj tr) && decide (rt.rto < 3000)) } := by
  unfold rtoAfter
  rw [TcpLayerTopTimersUserTimeout.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  unfold rtoStep
  have hproj : proj (tr ++ [Entry.timerExpired t]) = proj tr := by
    rw [TcpLayerTopDataRfc.proj_append]; simp [proj]
  rw [hproj, heo]
  simp only [↓reduceIte, Bool.and_not_self, Bool.and_false, Bool.false_eq_true]

theorem rtt_expire_spec (cfg : rtt.TcpConfig) (before : rtt.Tcp) (syn : Bool)
    (hcfg : cfg = { granularity := 1#u64, initial_rto := 1000#u64,
                    minimum := 1000#u64, maximum := some 60000#u64 })
    (hvalid : (RttProofs.config cfg).Valid)
    (hbounded : (RttProofs.tcp before).Bounded)
    (hlo : 1000 ≤ before.rto.val) (hhi : before.rto.val ≤ 60000) :
    ∃ after : rtt.Tcp,
      fictionet_core.rtt.Tcp.expire cfg before syn = ok after ∧
      (RttProofs.tcp after).Bounded ∧
      after.rto.val = min 60000 (2 * before.rto.val) ∧
      1000 ≤ after.rto.val ∧ after.rto.val ≤ 60000 ∧
      after.short_syn_timeout = (before.short_syn_timeout || syn) := by
  obtain ⟨after, hex, htcp⟩ := ok_of_spec (RttProofs.tcp_expire_spec cfg before syn hvalid hbounded)
  have hrto_eq : after.rto.val =
      (RttSpec.FiniteTcp.expire ⟨RttProofs.config cfg, hvalid⟩ (RttProofs.tcp before) syn).rto := by
    have := congrArg RttSpec.FiniteTcp.State.rto htcp
    simpa [RttProofs.tcp] using this
  have hss_eq : after.short_syn_timeout =
      (RttSpec.FiniteTcp.expire ⟨RttProofs.config cfg, hvalid⟩ (RttProofs.tcp before) syn).shortSynTimeout := by
    have := congrArg RttSpec.FiniteTcp.State.shortSynTimeout htcp
    simpa [RttProofs.tcp] using this
  have hbo_eq : after.backoffs.val =
      (RttSpec.FiniteTcp.expire ⟨RttProofs.config cfg, hvalid⟩ (RttProofs.tcp before) syn).backoffs := by
    have := congrArg RttSpec.FiniteTcp.State.backoffs htcp
    simpa [RttProofs.tcp] using this
  have hest_eq : (RttProofs.tcp after).estimate = (RttProofs.tcp before).estimate := by
    rw [htcp]; rfl
  have hto : RttSpec.Tcp.timeout ⟨RttProofs.config cfg, hvalid⟩ (2 * ((before.rto.val : Nat) : Rat)) =
      min 60000 (2 * before.rto.val) := by
    subst hcfg
    unfold RttSpec.Tcp.timeout RttSpec.Tcp.clamp RttProofs.config
    dsimp only
    have hceil : Int.toNat ⌈(2 * (before.rto.val : Rat))⌉ = 2 * before.rto.val := by
      have hq : (2 * (before.rto.val : Rat)) = ((2 * before.rto.val : Nat) : Rat) := by push_cast; rfl
      rw [hq, Rat.ceil_natCast]; simp
    rw [hceil]
    omega
  have hrto_val : after.rto.val = min 60000 (2 * before.rto.val) := by
    rw [hrto_eq]
    unfold RttSpec.FiniteTcp.expire
    dsimp only [RttProofs.tcp]
    rw [hto]
    have hclk : 60000 ≤ RttSpec.clockLimit := by decide
    omega
  have hss_val : after.short_syn_timeout = (before.short_syn_timeout || syn) := by
    rw [hss_eq]
    unfold RttSpec.FiniteTcp.expire
    subst hcfg
    simp [RttProofs.tcp, RttProofs.config]
  have hbound' : (RttProofs.tcp after).Bounded := by
    refine ⟨?_, ?_, ?_⟩
    · have hclk : 60000 ≤ RttSpec.clockLimit := by decide
      dsimp only [RttProofs.tcp]; omega
    · dsimp only [RttProofs.tcp]; rw [hbo_eq]
      unfold RttSpec.FiniteTcp.expire; dsimp only; omega
    · intro est hest
      rw [hest_eq] at hest
      exact hbounded.2.2 est hest
  exact ⟨after, hex, hbound', hrto_val, by omega, by omega, hss_val⟩

theorem rtt_expire_preserves_rto_sync {M : Type} (a : Agreed) (tr : List (Entry M))
    (t : Nat) (before after : rtt.Tcp) (syn : Bool)
    (heo : (earliestOutstanding a (proj tr)).isSome = true)
    (hsyn_eq : syn = awaitingSynAck a (proj tr))
    (hrto_before : (rtoAfter tcpEndpointConfig.rto a tr).rto ≤ (before.rto.val : Rat))
    (hss_before : before.short_syn_timeout = (rtoAfter tcpEndpointConfig.rto a tr).shortSyn)
    (hafter_rto : after.rto.val = min 60000 (2 * before.rto.val))
    (hafter_ss : after.short_syn_timeout = (before.short_syn_timeout || syn))
    (hshort_or : (rtoAfter tcpEndpointConfig.rto a tr).shortSyn = true ∨
      awaitingSynAck a (proj tr) = false ∨
      (rtoAfter tcpEndpointConfig.rto a tr).rto < 3000) :
    let rt' := rtoAfter tcpEndpointConfig.rto a (tr ++ [.timerExpired t])
    rt'.rto ≤ (after.rto.val : Rat) ∧ after.short_syn_timeout = rt'.shortSyn := by
  dsimp only
  rw [rtoAfter_snoc_timerExpired tcpEndpointConfig.rto a tr t heo]
  dsimp only [tcpEndpointConfig]
  constructor
  · rw [hafter_rto]
    by_cases hcap : 60000 ≤ 2 * before.rto.val
    · have hmin : min 60000 (2 * before.rto.val) = 60000 := by omega
      rw [hmin]
      exact min_le_left _ _
    · have hmin : min 60000 (2 * before.rto.val) = 2 * before.rto.val := by omega
      rw [hmin]
      have h2 : 2 * (rtoAfter tcpEndpointConfig.rto a tr).rto ≤ ((2 * before.rto.val : Nat) : Rat) := by
        push_cast; linarith
      exact le_trans (min_le_right _ _) h2
  · rw [hafter_ss, hss_before, hsyn_eq]
    rcases hshort_or with h1 | h2 | h3
    · simp [h1]
    · simp [h2]
    · simp [h3]

/-! ## 4. `output.Conn.retransmit_timeout` -/

/-- Branch outcome classification for `output.Conn.retransmit_timeout`. -/
inductive RtoOutcome {B E : Type} (row : conn.Conn B E) (now : U64) where
  /-- R2 reached on a TIME-WAIT-reopened `SynReceived`: restored to `TimeWait`. -/
  | restoreTimeWait (row' : conn.Conn B E)
  /-- R2 reached on a passive `SynReceived`: returned to `Listen`. -/
  | listenAgain (row' : conn.Conn B E)
  /-- R2 reached on any other connection: closed with `CloseReport.Aborted`. -/
  | closeR2 (row' : conn.Conn B E)
  /-- Non-closing RTO backoff: SACK/Karn/ECN-hold cleared, CC/RTT backed off, timer re-armed. -/
  | backoff (row' : conn.Conn B E) (zwp : Bool) (c' : congestion.Congestion)
      (cb' : congestion.Cubic) (rtt' : rtt.Tcp) (mask : U8)

theorem retransmit_timeout_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (now : U64)
    (huna : row.send.una.val ≤ row.send.max.val)
    (hdiff : row.send.max.val - row.send.una.val ≤ 1073741826)
    (hmss : row.congestion.mss.val ≤ 65535)
    (hcfg : row.rtt_config = { granularity := 1#u64, initial_rto := 1000#u64,
                               minimum := 1000#u64, maximum := some 60000#u64 })
    (hvalid : (RttProofs.config row.rtt_config).Valid)
    (hbounded : (RttProofs.tcp row.rtt).Bounded)
    (hrto_lo : 1000 ≤ row.rtt.rto.val) (hrto_hi : row.rtt.rto.val ≤ 60000) :
    let syn : Bool := decide (row.send.una = row.send.iss)
    let zwp : Bool := !syn && (row.send.window == 0#u64)
    let zwpAnswered : Prop :=
      row.send.una ≠ row.send.iss ∧ row.send.window = 0#u64 ∧ row.probe_answered = conn.Answered.Yes
    let since : U64 := if zwp then row.retrans.probe_since else row.retrans.una_since
    let r2 : U64 := if syn then row.retrans.r2_syn_ms else row.retrans.r2_ms
    let elapsed : Nat := now.val - since.val
    let r1Hit : Prop := since.val < seq.FAR.val ∧ row.retrans.r1_ms.val ≤ elapsed ∧ ¬ zwpAnswered
    let r2Hit : Prop := since.val < seq.FAR.val ∧ r2.val < seq.FAR.val ∧ r2.val ≤ elapsed ∧ ¬ zwpAnswered
    let rowR1 : conn.Conn B E :=
      if r1Hit then
        { row with
          retrans := { row.retrans with r1_advised := true, negative_advice_owed := true },
          reports :=
            match row.retrans.r1_advised, row.reports.enabled with
            | false, conn.ReportSwitch.On => { row.reports with r1 := true, pending := true }
            | _, _ => row.reports }
      else row
    ∃ row',
      output.Conn.retransmit_timeout bR bM eR eM row now = ok row' ∧
      (r2Hit →
        (row.state = .SynReceived ∧ row.reopen.from_tw = true ∧ row.reopen.saved.active = true →
          arrive.Conn.restore_time_wait bR bM eR eM rowR1 = ok row') ∧
        (row.state = .SynReceived ∧ ¬ (row.reopen.from_tw = true ∧ row.reopen.saved.active = true) ∧
          row.opened = conn.Opened.Passive →
          arrive.Conn.listen_again bR bM eR eM rowR1 = ok row') ∧
        (¬ (row.state = .SynReceived ∧
            ((row.reopen.from_tw = true ∧ row.reopen.saved.active = true) ∨
              row.opened = conn.Opened.Passive)) →
          ∃ rs, conn.ReopenState.NONE = ok rs ∧
            row' = { rowR1 with
              state := conn.State.Closed,
              owes := match rowR1.reset with | conn.Reset.None => false | conn.Reset.Owed .. => true,
              ack_owed := false,
              changed := true,
              keep_alive_owed := conn.KeepAlive.No,
              cold_mask := rowR1.cold_mask &&& ~~~ conn.COLD_DEFERRED,
              timers := conn.Timers.NONE,
              send := { rowR1.send with
                buffer := { rowR1.send.buffer with start := 0#usize, len := 0#usize },
                fin := conn.Fin.None },
              recv := { rowR1.recv with
                buffer := { rowR1.recv.buffer with start := 0#usize, len := 0#usize },
                early := { rowR1.recv.early with len := 0#usize } },
              sacked := { rowR1.sacked with len := 0#usize },
              reports := { rowR1.reports with close := conn.CloseReport.Aborted, pending := true },
              keep_alive_at := seq.FAR,
              user_timeout_at := seq.FAR,
              reopen := rs })) ∧
      (¬ r2Hit →
        ∃ (c' : congestion.Congestion) (cb' : congestion.Cubic) (rtt' : rtt.Tcp) (mask : U8)
          (cwr_owed' : Bool) (red_until' pls' ple' next' persist' retrans' : U64),
          (mask.val &&& conn.COLD_DEFERRED.val) = (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
          (RttProofs.tcp rtt').Bounded ∧
          rtt'.rto.val = min 60000 (2 * row.rtt.rto.val) ∧
          1000 ≤ rtt'.rto.val ∧ rtt'.rto.val ≤ 60000 ∧
          rtt'.short_syn_timeout = (row.rtt.short_syn_timeout || syn) ∧
          next' = (if syn then row.send.iss else row.send.una) ∧
          retrans'.val = min (now.val + rtt'.rto.val) seq.FAR.val ∧
          (zwp = true →
            c' = { row.congestion with duplicate_acks := 0#u64, recovery := congestion.Recovery.None } ∧
            cb' = row.cc.cubic ∧
            cwr_owed' = row.ecn.cwr_owed ∧ red_until' = row.ecn.reduced_until ∧
            pls' = row.send_cold.prev_loss_start ∧ ple' = row.send_cold.prev_loss_end) ∧
          (zwp = false →
            (row.agreed.ecn = .On → cwr_owed' = true ∧ red_until' = row.send.max) ∧
            (row.agreed.ecn = .Off → cwr_owed' = row.ecn.cwr_owed ∧ red_until' = row.ecn.reduced_until) ∧
            (row.congestion.recovery = .Fast →
              pls'.val = min (row.congestion.recover.val + 1) seq.FAR.val ∧
              ple'.val = min (row.send.max.val + max row.send_cold.loss_flight.val 1) seq.FAR.val) ∧
            (row.congestion.recovery ≠ .Fast →
              pls' = row.send_cold.prev_loss_start ∧ ple' = row.send_cold.prev_loss_end) ∧
            (row.cc.algorithm = .Reno →
              ∃ fl, congestion.flight row.send.una row.send.max = ok fl ∧
                fl.val = row.send.max.val - row.send.una.val ∧
                congestion.timeout row.congestion fl row.send.max = ok c' ∧
                cb' = row.cc.cubic) ∧
            (row.cc.algorithm = .Cubic →
              ∃ fl, congestion.flight row.send.una row.send.max = ok fl ∧
                fl.val = row.send.max.val - row.send.una.val ∧
                congestion.cubic_timeout row.congestion row.cc.cubic fl row.send.max = ok (c', cb'))) ∧
          (persist' = if (row.send.window = 0#u64) ∧ !syn ∧
              0 < row.send.buffer.len.val - (next'.val - row.send.una.val)
            then now else row.timers.persist) ∧
          row' = { rowR1 with
            cold_mask := mask,
            resend := conn.Resend.No,
            timers := { rowR1.timers with persist := persist', retransmit := retrans' },
            send := { rowR1.send with next := next' },
            congestion := c',
            rtt := rtt',
            karn := { rowR1.karn with active := false },
            ecn := { rowR1.ecn with cwr_owed := cwr_owed', reduced_until := red_until', timer_hold := false },
            send_cold := { rowR1.send_cold with
              prev_loss_start := pls', prev_loss_end := ple',
              sack_resent := 0#u64, ep_seg_budget := 0#u64,
              ep_seg_sent := 0#u64, ep_round_end := 0#u64 },
            sacked := { rowR1.sacked with len := 0#usize },
            cc := { rowR1.cc with cubic := cb' } }) := by
  dsimp only
  unfold output.Conn.retransmit_timeout
  set syn : Bool := decide (row.send.una = row.send.iss)
  set zwp : Bool := !syn && (row.send.window == 0#u64)
  set since : U64 := if zwp then row.retrans.probe_since else row.retrans.una_since
  have hsince_eq : (if (decide (¬ (row.send.una = row.send.iss)) && decide (row.send.window = 0#u64)) = true
      then ok row.retrans.probe_since else ok row.retrans.una_since) = ok since := by
    by_cases h1 : row.send.una = row.send.iss <;> by_cases h2 : row.send.window = 0#u64 <;>
      simp [since, zwp, syn, h1, h2]
  rw [hsince_eq, bind_ok]
  obtain ⟨el, hel, helv⟩ := seq_sub0_spec now since
  rw [hel, bind_ok]
  set r2 : U64 := if syn then row.retrans.r2_syn_ms else row.retrans.r2_ms
  have hr2_eq : (if row.send.una = row.send.iss
      then ok row.retrans.r2_syn_ms else ok row.retrans.r2_ms) = ok r2 := by
    by_cases h1 : row.send.una = row.send.iss <;> simp [r2, syn, h1]
  rw [hr2_eq, bind_ok]
  set pa : Bool := match row.probe_answered with | .Yes => true | .No => false
  have hpa_iff : pa = true ↔ row.probe_answered = conn.Answered.Yes := by
    dsimp only [pa]; cases row.probe_answered <;> simp
  have hb_eq : (match row.probe_answered with | .No => ok false | .Yes => ok true) =
      ok pa := by
    dsimp only [pa]; cases row.probe_answered <;> rfl
  rw [hb_eq, bind_ok]
  set zwpAns : Prop :=
    row.send.una ≠ row.send.iss ∧ row.send.window = 0#u64 ∧ row.probe_answered = conn.Answered.Yes
  have hza_iff : (((decide (¬ (row.send.una = row.send.iss)) && decide (row.send.window = 0#u64)) &&
      pa) = true) ↔ zwpAns := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, hpa_iff, zwpAns]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
  set r1Hit : Prop := since.val < seq.FAR.val ∧ row.retrans.r1_ms.val ≤ now.val - since.val ∧ ¬ zwpAns
  set r2Hit : Prop := since.val < seq.FAR.val ∧ r2.val < seq.FAR.val ∧ r2.val ≤ now.val - since.val ∧ ¬ zwpAns
  set rowR1 : conn.Conn B E :=
    if r1Hit then
      { row with
        retrans := { row.retrans with r1_advised := true, negative_advice_owed := true },
        reports :=
          match row.retrans.r1_advised, row.reports.enabled with
          | false, conn.ReportSwitch.On => { row.reports with r1 := true, pending := true }
          | _, _ => row.reports }
    else row
  have hr1_cond_iff :
      (((decide (since < seq.FAR) && decide (el >= row.retrans.r1_ms)) &&
        !((decide (¬ (row.send.una = row.send.iss)) && decide (row.send.window = 0#u64)) &&
          pa)) = true) ↔ r1Hit := by
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, UScalar.lt_equiv, uscalar_ge_iff,
      helv, r1Hit]
    rw [← Bool.ne_true_iff_eq_false, ne_eq, hza_iff]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
  have hr1_step :
      (if (((since < seq.FAR) && (el >= row.retrans.r1_ms)) &&
          (¬ (((¬ (row.send.una = row.send.iss)) && (row.send.window = 0#u64)) &&
            pa))) = true
       then do
         let (b3, r1) ←
           if row.retrans.r1_advised = true then ok (row.retrans.r1_advised, row.reports)
           else do
             let b4 ← match row.reports.enabled with | .Off => ok false | .On => ok true
             let (b5, b6) ← if b4 = true then ok (true, true) else ok (row.reports.r1, row.reports.pending)
             ok (true, { row.reports with r1 := b5, pending := b6 })
         ok (b3, true, r1)
       else ok (row.retrans.r1_advised, row.retrans.negative_advice_owed, row.reports)) =
      ok (rowR1.retrans.r1_advised, rowR1.retrans.negative_advice_owed, rowR1.reports) := by
    by_cases h1 : r1Hit
    · have ht := hr1_cond_iff.mpr h1
      simp only [ht, ↓reduceIte, rowR1, h1]
      cases ha : row.retrans.r1_advised with
      | true => simp [ha]
      | false =>
        cases he : row.reports.enabled with
        | Off => simp [ha, he]
        | On => simp [ha, he]
    · have hf : ¬ ((((decide (since < seq.FAR) && decide (el >= row.retrans.r1_ms)) &&
          !((decide (¬ (row.send.una = row.send.iss)) && decide (row.send.window = 0#u64)) &&
            pa)) = true)) :=
        fun ht => h1 (hr1_cond_iff.mp ht)
      simp [hf, rowR1, h1]
  rw [hr1_step, bind_ok]
  have hr2_cond_iff :
      ((((decide (since < seq.FAR) && decide (r2 < seq.FAR)) && decide (el >= r2)) &&
        !((decide (¬ (row.send.una = row.send.iss)) && decide (row.send.window = 0#u64)) &&
          pa)) = true) ↔ r2Hit := by
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, UScalar.lt_equiv, uscalar_ge_iff,
      helv, r2Hit]
    rw [← Bool.ne_true_iff_eq_false, ne_eq, hza_iff]
    exact ⟨fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩,
           fun ⟨h1, h2, h3, h4⟩ => ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩⟩
  have hrowR1_eq : { row with
      state := row.state,
      retrans := { row.retrans with
        r1_advised := rowR1.retrans.r1_advised,
        negative_advice_owed := rowR1.retrans.negative_advice_owed },
      reports := rowR1.reports } = rowR1 := by
    dsimp only [rowR1]; split <;> rfl
  have hrowR1_eq2 : { row with
      state := row.state,
      opened := row.opened,
      retrans := { row.retrans with
        r1_advised := rowR1.retrans.r1_advised,
        negative_advice_owed := rowR1.retrans.negative_advice_owed },
      reports := rowR1.reports } = rowR1 := by
    dsimp only [rowR1]; split <;> rfl
  by_cases h2 : r2Hit
  · have ht2 := hr2_cond_iff.mpr h2
    simp only [ht2, ↓reduceIte]
    set isSynRx : Bool := match row.state with | .SynReceived => true | _ => false
    have hisSynRx_iff : isSynRx = true ↔ row.state = conn.State.SynReceived := by
      dsimp only [isSynRx]; cases row.state <;> simp
    have hst_m : (match row.state with
        | .Closed => ok (conn.State.Closed, false)
        | .Listen => ok (conn.State.Listen, false)
        | .SynSent => ok (conn.State.SynSent, false)
        | .SynReceived => ok (conn.State.SynReceived, true)
        | .Established => ok (conn.State.Established, false)
        | .FinWait1 => ok (conn.State.FinWait1, false)
        | .FinWait2 => ok (conn.State.FinWait2, false)
        | .CloseWait => ok (conn.State.CloseWait, false)
        | .Closing => ok (conn.State.Closing, false)
        | .LastAck => ok (conn.State.LastAck, false)
        | .TimeWait => ok (conn.State.TimeWait, false)) =
        ok (row.state, isSynRx) := by
      dsimp only [isSynRx]; cases row.state <;> rfl
    rw [hst_m, bind_ok]
    by_cases hrtw : row.state = .SynReceived ∧ row.reopen.from_tw = true ∧ row.reopen.saved.active = true
    · have hrtw_b : ((isSynRx && row.reopen.from_tw) &&
          row.reopen.saved.active) = true := by simp [hisSynRx_iff.mpr hrtw.1, hrtw.2.1, hrtw.2.2]
      simp only [hrtw_b, ↓reduceIte, hrowR1_eq]
      obtain ⟨_, _, _, row', _, hres, _, _, _⟩ := restore_time_wait_spec bR bM eR eM rowR1
      refine ⟨row', hres, fun _ => ⟨fun _ => hres, fun h => absurd ⟨hrtw.2.1, hrtw.2.2⟩ h.2.1,
        fun h => absurd ⟨hrtw.1, Or.inl ⟨hrtw.2.1, hrtw.2.2⟩⟩ h⟩, fun h => absurd h2 h⟩
    · have hrtw_b : ¬ (((isSynRx && row.reopen.from_tw) &&
          row.reopen.saved.active) = true) := by
        simp only [Bool.and_eq_true, hisSynRx_iff]
        rintro ⟨⟨h1, h2'⟩, h3⟩; exact hrtw ⟨h1, h2', h3⟩
      simp only [hrtw_b, ↓reduceIte]
      have hst_m2 : (match row.state with
          | .Closed => ok false | .Listen => ok false | .SynSent => ok false
          | .SynReceived => ok true | .Established => ok false | .FinWait1 => ok false
          | .FinWait2 => ok false | .CloseWait => ok false | .Closing => ok false
          | .LastAck => ok false | .TimeWait => ok false) =
          ok isSynRx := by
        dsimp only [isSynRx]; cases row.state <;> rfl
      set isPass : Bool := match row.opened with | .Passive => true | .Active => false
      have hisPass_iff : isPass = true ↔ row.opened = conn.Opened.Passive := by
        dsimp only [isPass]; cases row.opened <;> simp
      have hop_m : (match row.opened with
          | .Active => ok (conn.Opened.Active, false)
          | .Passive => ok (conn.Opened.Passive, true)) =
          ok (row.opened, isPass) := by
        dsimp only [isPass]; cases row.opened <;> rfl
      rw [hst_m2, bind_ok, hop_m, bind_ok]
      by_cases hpas : row.state = .SynReceived ∧ row.opened = conn.Opened.Passive
      · have hpas_b : (isSynRx && isPass) = true := by
          simp [hisSynRx_iff.mpr hpas.1, hisPass_iff.mpr hpas.2]
        simp only [hpas_b, ↓reduceIte, hrowR1_eq2]
        obtain ⟨_, row', _, hres, _, _, _, _, _⟩ := listen_again_spec bR bM eR eM rowR1
        refine ⟨row', hres, fun _ => ⟨fun h => absurd h hrtw, fun _ => hres,
          fun h => absurd ⟨hpas.1, Or.inr hpas.2⟩ h⟩, fun h => absurd h2 h⟩
      · have hpas_b : ¬ ((isSynRx && isPass) = true) := by
          simp only [Bool.and_eq_true, hisSynRx_iff, hisPass_iff]; exact hpas
        simp only [hpas_b, ↓reduceIte, ring.Ring.clear, assemble.Runs.clear, bind_ok]
        set rowMid : conn.Conn B E :=
          { rowR1 with
            send := { rowR1.send with buffer := { rowR1.send.buffer with start := 0#usize, len := 0#usize } },
            recv := { rowR1.recv with
              buffer := { rowR1.recv.buffer with start := 0#usize, len := 0#usize },
              early := { rowR1.recv.early with len := 0#usize } },
            reports := { rowR1.reports with close := conn.CloseReport.Aborted, pending := true },
            sacked := { rowR1.sacked with len := 0#usize } }
        have hmid_eq : { row with
            state := row.state,
            send := { row.send with buffer := { row.send.buffer with start := 0#usize, len := 0#usize } },
            recv := { row.recv with
              buffer := { row.recv.buffer with start := 0#usize, len := 0#usize },
              early := { row.recv.early with len := 0#usize } },
            opened := row.opened,
            retrans := { row.retrans with
              r1_advised := rowR1.retrans.r1_advised,
              negative_advice_owed := rowR1.retrans.negative_advice_owed },
            reports := { rowR1.reports with close := conn.CloseReport.Aborted, pending := true },
            sacked := { row.sacked with len := 0#usize } } = rowMid := by
          dsimp only [rowMid, rowR1]; split <;> rfl
        rw [hmid_eq]
        obtain ⟨rs, row', hrs_eq, hcl_eq, hrow'_eq, _, _, _, _⟩ := close_row_spec bR bM eR eM rowMid
        refine ⟨row', hcl_eq, fun _ => ⟨fun h => absurd h hrtw, fun h => absurd ⟨h.1, h.2.2⟩ hpas,
          fun _ => ⟨rs, hrs_eq, hrow'_eq⟩⟩, fun h => absurd h2 h⟩
  · have hf2 : ¬ (((((decide (since < seq.FAR) && decide (r2 < seq.FAR)) && decide (el >= r2)) &&
        !((decide (¬ (row.send.una = row.send.iss)) && decide (row.send.window = 0#u64)) &&
          pa)) = true)) :=
      fun ht => h2 (hr2_cond_iff.mp ht)
    simp only [hf2, ↓reduceIte, assemble.Runs.clear, bind_ok]
    -- Inner CC / ECN / prev_loss update branch (`zwp` vs `!zwp`).
    have hcc_branch : ∃ (c' : congestion.Congestion) (cb' : congestion.Cubic)
        (cwr_owed' : Bool) (red_until' pls' ple' : U64),
        (if (decide (¬ (row.send.una = row.send.iss)) && decide (row.send.window = 0#u64)) = true
         then ok (row.agreed,
           { row.congestion with duplicate_acks := 0#u64, recovery := congestion.Recovery.None },
           row.ecn.cwr_owed, row.ecn.reduced_until,
           row.send_cold.prev_loss_start, row.send_cold.prev_loss_end, row.cc)
         else do
           let (e, b4) ← match row.agreed.ecn with | .Off => ok (conn.Ecn.Off, false) | .On => ok (conn.Ecn.On, true)
           let (b5, i3) ← if b4 = true then ok (true, row.send.max) else ok (row.ecn.cwr_owed, row.ecn.reduced_until)
           let (r3, b6) ← match row.congestion.recovery with
             | .None => ok (congestion.Recovery.None, false)
             | .Fast => ok (congestion.Recovery.Fast, true)
             | .Timeout => ok (congestion.Recovery.Timeout, false)
           let (i4, i5) ← if b6 = true then do
               let i6 ← lift (core.num.U64.saturating_add row.congestion.recover 1#u64)
               let span ← seq.max64 row.send_cold.loss_flight 1#u64
               let i7 ← lift (core.num.U64.saturating_add row.send.max span)
               ok (i6, i7)
             else ok (row.send_cold.prev_loss_start, row.send_cold.prev_loss_end)
           let fl ← congestion.flight row.send.una row.send.max
           let (c2, c3) ← match row.cc.algorithm with
             | .Reno => do
                 let c4 ← congestion.timeout { row.congestion with recovery := r3 } fl row.send.max
                 ok (c4, row.cc.cubic)
             | .Cubic => congestion.cubic_timeout { row.congestion with recovery := r3 } row.cc.cubic fl row.send.max
           ok ({ row.agreed with ecn := e }, c2, b5, i3, i4, i5, { row.cc with cubic := c3 })) =
        ok (row.agreed, c', cwr_owed', red_until', pls', ple', { row.cc with cubic := cb' }) ∧
        (zwp = true →
          c' = { row.congestion with duplicate_acks := 0#u64, recovery := congestion.Recovery.None } ∧
          cb' = row.cc.cubic ∧
          cwr_owed' = row.ecn.cwr_owed ∧ red_until' = row.ecn.reduced_until ∧
          pls' = row.send_cold.prev_loss_start ∧ ple' = row.send_cold.prev_loss_end) ∧
        (zwp = false →
          (row.agreed.ecn = .On → cwr_owed' = true ∧ red_until' = row.send.max) ∧
          (row.agreed.ecn = .Off → cwr_owed' = row.ecn.cwr_owed ∧ red_until' = row.ecn.reduced_until) ∧
          (row.congestion.recovery = .Fast →
            pls'.val = min (row.congestion.recover.val + 1) seq.FAR.val ∧
            ple'.val = min (row.send.max.val + max row.send_cold.loss_flight.val 1) seq.FAR.val) ∧
          (row.congestion.recovery ≠ .Fast →
            pls' = row.send_cold.prev_loss_start ∧ ple' = row.send_cold.prev_loss_end) ∧
          (row.cc.algorithm = .Reno →
            ∃ fl, congestion.flight row.send.una row.send.max = ok fl ∧
              fl.val = row.send.max.val - row.send.una.val ∧
              congestion.timeout row.congestion fl row.send.max = ok c' ∧
              cb' = row.cc.cubic) ∧
          (row.cc.algorithm = .Cubic →
            ∃ fl, congestion.flight row.send.una row.send.max = ok fl ∧
              fl.val = row.send.max.val - row.send.una.val ∧
              congestion.cubic_timeout row.congestion row.cc.cubic fl row.send.max = ok (c', cb'))) := by
      have hzwp_eq : (decide (¬ (row.send.una = row.send.iss)) && decide (row.send.window = 0#u64)) = zwp := by
        by_cases h1 : row.send.una = row.send.iss <;> by_cases h2' : row.send.window = 0#u64 <;>
          simp [zwp, syn, h1, h2']
      rw [hzwp_eq]
      cases hz : zwp with
      | true =>
        refine ⟨_, row.cc.cubic, row.ecn.cwr_owed, row.ecn.reduced_until,
          row.send_cold.prev_loss_start, row.send_cold.prev_loss_end,
          by simp, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, fun h => by cases h⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        set ecnOn : Bool := match row.agreed.ecn with | .On => true | .Off => false
        have hecn_m : (match row.agreed.ecn with | .Off => ok (conn.Ecn.Off, false) | .On => ok (conn.Ecn.On, true)) =
            ok (row.agreed.ecn, ecnOn) := by
          dsimp only [ecnOn]; cases row.agreed.ecn <;> rfl
        rw [hecn_m, bind_ok]
        set cwr_owed' : Bool := if row.agreed.ecn = .On then true else row.ecn.cwr_owed
        set red_until' : U64 := if row.agreed.ecn = .On then row.send.max else row.ecn.reduced_until
        have hcwr_eq : (if ecnOn = true
            then ok (true, row.send.max) else ok (row.ecn.cwr_owed, row.ecn.reduced_until)) =
            ok (cwr_owed', red_until') := by
          dsimp only [ecnOn, cwr_owed', red_until']; cases row.agreed.ecn <;> simp
        rw [hcwr_eq, bind_ok]
        set recFast : Bool := match row.congestion.recovery with | .Fast => true | _ => false
        have hrec_m : (match row.congestion.recovery with
            | .None => ok (congestion.Recovery.None, false)
            | .Fast => ok (congestion.Recovery.Fast, true)
            | .Timeout => ok (congestion.Recovery.Timeout, false)) =
            ok (row.congestion.recovery, recFast) := by
          dsimp only [recFast]; cases row.congestion.recovery <;> rfl
        rw [hrec_m, bind_ok]
        obtain ⟨span, hspan, hspanv⟩ := seq_max64_spec row.send_cold.loss_flight 1#u64
        set pls' : U64 := if row.congestion.recovery = .Fast
          then core.num.U64.saturating_add row.congestion.recover 1#u64
          else row.send_cold.prev_loss_start
        set ple' : U64 := if row.congestion.recovery = .Fast
          then core.num.U64.saturating_add row.send.max span
          else row.send_cold.prev_loss_end
        have hpl_eq : (if recFast = true then do
              let i6 ← lift (core.num.U64.saturating_add row.congestion.recover 1#u64)
              let sp ← seq.max64 row.send_cold.loss_flight 1#u64
              let i7 ← lift (core.num.U64.saturating_add row.send.max sp)
              ok (i6, i7)
            else ok (row.send_cold.prev_loss_start, row.send_cold.prev_loss_end)) =
            ok (pls', ple') := by
          dsimp only [recFast, pls', ple']; cases hr : row.congestion.recovery <;> simp [lift, hspan]
        rw [hpl_eq, bind_ok]
        obtain ⟨fl, hfl, hflv⟩ := congestion_flight_spec row.send.una row.send.max
        rw [hfl, bind_ok]
        have hfl_le : fl.val ≤ 1073741826 := by omega
        have hcong_eq : { row.congestion with recovery := row.congestion.recovery } = row.congestion := rfl
        have hag_eq : { row.agreed with ecn := row.agreed.ecn } = row.agreed := rfl
        cases halg : row.cc.algorithm with
        | Reno =>
          obtain ⟨c', hc', _, _, _, _, _, _⟩ := congestion_timeout_spec row.congestion fl row.send.max hmss
          rw [hcong_eq, hc', bind_ok, hag_eq]
          refine ⟨c', row.cc.cubic, cwr_owed', red_until', pls', ple', rfl,
            (fun h => by cases h), (fun _ => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩)⟩
          · intro h; simp [cwr_owed', red_until', h]
          · intro h; simp [cwr_owed', red_until', h]
          · intro h; simp only [pls', ple', h, ↓reduceIte, u64_sat_add_val, hspanv]
            exact ⟨rfl, rfl⟩
          · intro h; simp [pls', ple', h]
          · intro _; exact ⟨fl, hfl, hflv, hc', rfl⟩
          · intro h; cases h
        | Cubic =>
          obtain ⟨c', cb', hc', _, _, _, _, _, _⟩ :=
            congestion_cubic_timeout_spec row.congestion row.cc.cubic fl row.send.max hfl_le hmss
          rw [hcong_eq, hc', bind_ok, hag_eq]
          refine ⟨c', cb', cwr_owed', red_until', pls', ple', rfl,
            (fun h => by cases h), (fun _ => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩)⟩
          · intro h; simp [cwr_owed', red_until', h]
          · intro h; simp [cwr_owed', red_until', h]
          · intro h; simp only [pls', ple', h, ↓reduceIte, u64_sat_add_val, hspanv]
            exact ⟨rfl, rfl⟩
          · intro h; simp [pls', ple', h]
          · intro h; cases h
          · intro _; exact ⟨fl, hfl, hflv, hc',⟩
    obtain ⟨c', cb', cwr_owed', red_until', pls', ple', hcc_eq, hcc_zwp, hcc_nzwp⟩ := hcc_branch
    rw [hcc_eq, bind_ok]
    set rowPreMask : conn.Conn B E :=
      { rowR1 with
        congestion := c',
        karn := { rowR1.karn with active := false },
        ecn := { rowR1.ecn with cwr_owed := cwr_owed', reduced_until := red_until', timer_hold := false },
        send_cold := { rowR1.send_cold with
          prev_loss_start := pls', prev_loss_end := ple',
          sack_resent := 0#u64, ep_seg_budget := 0#u64,
          ep_seg_sent := 0#u64, ep_round_end := 0#u64 },
        sacked := { rowR1.sacked with len := 0#usize },
        cc := { rowR1.cc with cubic := cb' } }
    have hpm_eq : { row with
        agreed := row.agreed,
        congestion := c',
        retrans := { row.retrans with
          r1_advised := rowR1.retrans.r1_advised,
          negative_advice_owed := rowR1.retrans.negative_advice_owed },
        karn := { row.karn with active := false },
        reports := rowR1.reports,
        ecn := { row.ecn with cwr_owed := cwr_owed', reduced_until := red_until', timer_hold := false },
        send_cold := { row.send_cold with
          prev_loss_start := pls', prev_loss_end := ple',
          sack_resent := 0#u64, ep_seg_budget := 0#u64,
          ep_seg_sent := 0#u64, ep_round_end := 0#u64 },
        sacked := { row.sacked with len := 0#usize },
        cc := { row.cc with cubic := cb' } } = rowPreMask := by
      dsimp only [rowPreMask, rowR1]; split <;> rfl
    rw [hpm_eq]
    obtain ⟨mask, hmask, hcm_eq⟩ := refresh_cold_mask_spec bR bM eR eM rowPreMask
    rw [hmask, bind_ok]
    have hcm_orig : (mask.val &&& conn.COLD_DEFERRED.val) = (row.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
      have hpm_cm : rowPreMask.cold_mask = row.cold_mask := by dsimp only [rowPreMask, rowR1]; split <;> rfl
      rwa [hpm_cm] at hcm_eq
    have hcfg_pm : rowPreMask.rtt_config = row.rtt_config := by dsimp only [rowPreMask, rowR1]; split <;> rfl
    have hrtt_pm : rowPreMask.rtt = row.rtt := by dsimp only [rowPreMask, rowR1]; split <;> rfl
    obtain ⟨rtt', hrtt_ex, hrtt_bd, hrtt_v, hrtt_lo, hrtt_hi, hrtt_ss⟩ :=
      rtt_expire_spec row.rtt_config row.rtt syn hcfg hvalid hbounded hrto_lo hrto_hi
    have hex_eq : fictionet_core.rtt.Tcp.expire rowPreMask.rtt_config rowPreMask.rtt
        (decide (row.send.una = row.send.iss)) = ok rtt' := by
      rw [hcfg_pm, hrtt_pm]; exact hrtt_ex
    rw [hex_eq, bind_ok]
    have hsend_pm : rowPreMask.send = row.send := by dsimp only [rowPreMask, rowR1]; split <;> rfl
    set next' : U64 := if syn then row.send.iss else row.send.una
    have hnext_eq : (if row.send.una = row.send.iss then ok rowPreMask.send.iss else ok rowPreMask.send.una) =
        ok next' := by
      rw [hsend_pm]; by_cases h1 : row.send.una = row.send.iss <;> simp [next', syn, h1]
    rw [hnext_eq, bind_ok]
    set rowUns : conn.Conn B E :=
      { rowPreMask with cold_mask := mask, resend := conn.Resend.No,
        send := { rowPreMask.send with next := next' }, rtt := rtt' }
    obtain ⟨u, hu, huv⟩ := conn_unsent_spec bR bM eR eM rowUns
    rw [hu, bind_ok]
    have huv' : u.val = row.send.buffer.len.val - (next'.val - row.send.una.val) := by
      simpa [rowUns, hsend_pm] using huv
    set persist' : U64 :=
      if (row.send.window = 0#u64) ∧ !syn ∧
         0 < row.send.buffer.len.val - (next'.val - row.send.una.val)
      then now else row.timers.persist
    have htim_pm : rowPreMask.timers = row.timers := by dsimp only [rowPreMask, rowR1]; split <;> rfl
    have hpers_eq :
        (if ((decide (rowPreMask.send.window = 0#u64) && decide (u > 0#u64)) &&
            decide (¬ (row.send.una = row.send.iss))) = true
         then ok { rowPreMask.timers with persist := now }
         else ok rowPreMask.timers) =
        ok { rowR1.timers with persist := persist' } := by
      have htim_r1 : rowR1.timers = row.timers := by dsimp only [rowR1]; split <;> rfl
      rw [hsend_pm, htim_pm, htim_r1]
      by_cases hcond : (row.send.window = 0#u64) ∧ !syn ∧
          0 < row.send.buffer.len.val - (next'.val - row.send.una.val)
      · have hcb : ((decide (row.send.window = 0#u64) && decide (u > 0#u64)) &&
            decide (¬ (row.send.una = row.send.iss))) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq, uscalar_gt_iff, huv']
          have hns : row.send.una ≠ row.send.iss := by
            have := hcond.2.1; simp [syn] at this; exact this
          exact ⟨⟨hcond.1, hcond.2.2⟩, hns⟩
        simp [hcb, persist', hcond]
      · have hcb : ¬ (((decide (row.send.window = 0#u64) && decide (u > 0#u64)) &&
            decide (¬ (row.send.una = row.send.iss))) = true) := by
          simp only [Bool.and_eq_true, decide_eq_true_eq, uscalar_gt_iff, huv']
          rintro ⟨⟨h1, h2'⟩, h3⟩
          exact hcond ⟨h1, by simp [syn, h3], h2'⟩
        simp [hcb, persist', hcond]
    rw [hpers_eq, bind_ok]
    set rowRto : conn.Conn B E :=
      { rowPreMask with cold_mask := mask, resend := conn.Resend.No,
        timers := { rowR1.timers with persist := persist' },
        send := { rowPreMask.send with next := next' }, rtt := rtt' }
    obtain ⟨rto_u64, hrto_ms, hrto_ms_v⟩ := conn_rto_ms_spec bR bM eR eM rowRto
    rw [hrto_ms, bind_ok]
    simp only [lift, bind_ok]
    set retrans' := core.num.U64.saturating_add now rto_u64
    have hretrans_v : retrans'.val = min (now.val + rtt'.rto.val) seq.FAR.val := by
      have hfar : rtt'.rto.val ≤ seq.FAR.val := by rw [seq_FAR_val]; simp [U64.max]; omega
      have hms_eq : rto_u64.val = rtt'.rto.val := by
        have : rowRto.rtt = rtt' := rfl
        rw [this] at hrto_ms_v; omega
      rw [show retrans' = core.num.U64.saturating_add now rto_u64 from rfl, u64_sat_add_val, hms_eq]
    refine ⟨_, rfl, fun h => absurd h h2, fun _ =>
      ⟨c', cb', rtt', mask, cwr_owed', red_until', pls', ple', next', persist', retrans',
       hcm_orig, hrtt_bd, hrtt_v, hrtt_lo, hrtt_hi, hrtt_ss, rfl, hretrans_v,
       hcc_zwp, hcc_nzwp, rfl, ?_⟩⟩
    dsimp only [rowPreMask, rowR1]; split <;> rfl

/-! ## 5. `output.Conn.tick` and `tick_if_not_deferred` -/

/-- Exact branch decomposition of `output.Conn.tick`:
1. Early return (neither `timers.wake` reached nor `time_wait_due`): only `now := max row.now now`.
2. `time_wait_due = true`: closes row via `close_row` with `CloseReport.Normal`, `pending = true`.
3. `idle_due` closes (`closed = true`): returns the closed row from `idle_due`.
4. Non-closing tick: runs `idle_due` (`closed = false`), optional `retransmit_timeout` (when
   `una < max`) or ECN-hold clear (when `una = max`), optional `ack_owed := true` (`timers.ack := FAR`),
   optional `timers.persist := FAR`, and `Timers.settle`. -/
theorem output_tick_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (now : U64)
    (hiss : HasFourTuple row.state → row.send.iss.val ≤ row.send.una.val)
    (huna : row.send.una.val ≤ row.send.max.val)
    (hdiff : row.send.max.val - row.send.una.val ≤ 1073741826)
    (hmss : row.congestion.mss.val ≤ 65535)
    (hcfg : row.rtt_config = { granularity := 1#u64, initial_rto := 1000#u64,
                               minimum := 1000#u64, maximum := some 60000#u64 })
    (hvalid : (RttProofs.config row.rtt_config).Valid)
    (hbounded : (RttProofs.tcp row.rtt).Bounded)
    (hrto_lo : 1000 ≤ row.rtt.rto.val) (hrto_hi : row.rtt.rto.val ≤ 60000)
    (hidle_exact :
      row.timers.idle.val = min row.keep_alive_at.val row.user_timeout_at.val ∧
      (row.idle = conn.Idle.Off →
        row.keep_alive_at = seq.FAR ∧ row.user_timeout_at = seq.FAR) ∧
      (row.idle = conn.Idle.On →
        row.keep_alive_at.val = keepAliveDeadline row ∧
        row.user_timeout_at.val = userTimeoutDeadline row)) :
    let now' : U64 := if row.now.val < now.val then now else row.now
    let row0 : conn.Conn B E := { row with now := now' }
    let twDue : Prop := row.state = conn.State.TimeWait ∧
      ((row.timers.time_wait.val ≤ now.val ∧ row.timers.time_wait.val < seq.FAR.val) ∨
       (now = seq.FAR ∧ row.reopen.tw_at_far = true))
    let wakeDue : Prop := row.timers.wake.val ≤ now.val ∧ row.timers.wake.val < seq.FAR.val
    ∃ row',
      output.Conn.tick bR bM eR eM row now = ok row' ∧
      (¬ wakeDue ∧ ¬ twDue → row' = row0) ∧
      (twDue →
        arrive.Conn.close_row bR bM eR eM
          { row0 with owes := true,
            reports := { row0.reports with close := conn.CloseReport.Normal, pending := true } } = ok row') ∧
      ((wakeDue ∧ ¬ twDue) →
        ∃ closed row1,
          alive.Conn.idle_due bR bM eR eM { row0 with owes := true } now = ok (closed, row1) ∧
          (closed = true → row' = row1) ∧
          (closed = false →
            ∃ row2,
              (if row1.timers.retransmit.val ≤ now.val ∧ row1.timers.retransmit.val < seq.FAR.val then
                if row1.send.una.val < row1.send.max.val then
                  output.Conn.retransmit_timeout bR bM eR eM row1 now = ok row2
                else
                  conn.Conn.refresh_cold_mask bR bM eR eM
                    { row1 with
                      timers := { row1.timers with retransmit := seq.FAR },
                      ecn := { row1.ecn with timer_hold := false } } = ok row2
               else row2 = row1) ∧
              ∃ (ack_owed' : Bool) (ack_t' persist_t' wake_t' : U64),
                (if row2.timers.ack.val ≤ now.val ∧ row2.timers.ack.val < seq.FAR.val
                 then ack_owed' = true ∧ ack_t' = seq.FAR
                 else ack_owed' = row2.ack_owed ∧ ack_t' = row2.timers.ack) ∧
                (if (row2.timers.persist.val ≤ now.val ∧ row2.timers.persist.val < seq.FAR.val) ∧
                    (row2.send.buffer.len.val - (row2.send.next.val - row2.send.una.val) = 0 ∨
                     row2.send.next ≠ row2.send.una ∨
                     row2.state = .SynSent ∨ row2.state = .SynReceived)
                 then persist_t' = seq.FAR
                 else persist_t' = row2.timers.persist) ∧
                wake_t'.val = min row2.timers.retransmit.val
                  (min ack_t'.val (min row2.timers.time_wait.val
                    (min persist_t'.val row2.timers.idle.val))) ∧
                row' = { row2 with
                  ack_owed := ack_owed',
                  timers := { row2.timers with ack := ack_t', persist := persist_t', wake := wake_t' } })) := by
  dsimp only
  unfold output.Conn.tick
  set now' : U64 := if row.now.val < now.val then now else row.now
  have hnow_eq : (if now > row.now then ok now else ok row.now) = ok now' := by
    by_cases h : row.now.val < now.val
    · have hgt : now > row.now := by simpa [uscalar_gt_iff] using h
      simp [now', h, hgt]
    · have hngt : ¬ (now > row.now) := by simpa [uscalar_gt_iff] using h
      simp [now', h, hngt]
  rw [hnow_eq, bind_ok]
  set row0 : conn.Conn B E := { row with now := now' }
  obtain ⟨tw_b, htw_eq, htw_iff⟩ := time_wait_due_spec bR bM eR eM row0 now
  rw [htw_eq, bind_ok]
  rw [seq_reached_eq, bind_ok]
  set twDue : Prop := row.state = conn.State.TimeWait ∧
    ((row.timers.time_wait.val ≤ now.val ∧ row.timers.time_wait.val < seq.FAR.val) ∨
     (now = seq.FAR ∧ row.reopen.tw_at_far = true))
  have htw_iff' : tw_b = true ↔ twDue := htw_iff
  set wakeDue : Prop := row.timers.wake.val ≤ now.val ∧ row.timers.wake.val < seq.FAR.val
  -- Helper for the active body when `wakeDue ∨ twDue`.
  have hbody_tw : twDue →
      ∃ row', arrive.Conn.close_row bR bM eR eM
        { row0 with owes := true,
          reports := { row0.reports with close := conn.CloseReport.Normal, pending := true } } = ok row' := by
    intro _
    obtain ⟨_, row', _, hcl, _, _, _, _, _⟩ := close_row_spec bR bM eR eM
      { row0 with owes := true,
        reports := { row0.reports with close := conn.CloseReport.Normal, pending := true } }
    exact ⟨row', hcl⟩
  have hbody_not_tw :
      ∃ closed row1,
        alive.Conn.idle_due bR bM eR eM { row0 with owes := true } now = ok (closed, row1) ∧
        (closed = false →
          ∃ row2,
            (if row1.timers.retransmit.val ≤ now.val ∧ row1.timers.retransmit.val < seq.FAR.val then
              if row1.send.una.val < row1.send.max.val then
                output.Conn.retransmit_timeout bR bM eR eM row1 now = ok row2
              else
                conn.Conn.refresh_cold_mask bR bM eR eM
                  { row1 with
                    timers := { row1.timers with retransmit := seq.FAR },
                    ecn := { row1.ecn with timer_hold := false } } = ok row2
             else row2 = row1) ∧
            ∃ (ack_owed' : Bool) (ack_t' persist_t' wake_t' : U64) (row' : conn.Conn B E),
              (do
                let b3 ← seq.reached row2.timers.ack now
                let (b4, i1) ← if b3 = true then ok (true, seq.FAR) else ok (row2.ack_owed, row2.timers.ack)
                let b5 ← seq.reached row2.timers.persist now
                let i2 ← conn.Conn.unsent bR bM eR eM
                  { row2 with ack_owed := b4, timers := { row2.timers with ack := i1 } }
                let (s, b6) ← match row2.state with
                  | .Closed => ok (conn.State.Closed, false)
                  | .Listen => ok (conn.State.Listen, false)
                  | .SynSent => ok (conn.State.SynSent, true)
                  | .SynReceived => ok (conn.State.SynReceived, true)
                  | .Established => ok (conn.State.Established, false)
                  | .FinWait1 => ok (conn.State.FinWait1, false)
                  | .FinWait2 => ok (conn.State.FinWait2, false)
                  | .CloseWait => ok (conn.State.CloseWait, false)
                  | .Closing => ok (conn.State.Closing, false)
                  | .LastAck => ok (conn.State.LastAck, false)
                  | .TimeWait => ok (conn.State.TimeWait, false)
                let i3 ← if (b5 && (((i2 = 0#u64) || (row2.send.next != row2.send.una)) || b6)) = true
                  then ok seq.FAR else ok row2.timers.persist
                let t ← conn.Timers.settle { row2.timers with persist := i3, ack := i1 }
                ok { row2 with state := s, ack_owed := b4, timers := t }) = ok row' ∧
              (if row2.timers.ack.val ≤ now.val ∧ row2.timers.ack.val < seq.FAR.val
               then ack_owed' = true ∧ ack_t' = seq.FAR
               else ack_owed' = row2.ack_owed ∧ ack_t' = row2.timers.ack) ∧
              (if (row2.timers.persist.val ≤ now.val ∧ row2.timers.persist.val < seq.FAR.val) ∧
                  (row2.send.buffer.len.val - (row2.send.next.val - row2.send.una.val) = 0 ∨
                   row2.send.next ≠ row2.send.una ∨
                   row2.state = .SynSent ∨ row2.state = .SynReceived)
               then persist_t' = seq.FAR
               else persist_t' = row2.timers.persist) ∧
              wake_t'.val = min row2.timers.retransmit.val
                (min ack_t'.val (min row2.timers.time_wait.val
                  (min persist_t'.val row2.timers.idle.val))) ∧
              row' = { row2 with
                ack_owed := ack_owed',
                timers := { row2.timers with ack := ack_t', persist := persist_t', wake := wake_t' } }) := by
    have hidle_ex0 :
        ({ row0 with owes := true } : conn.Conn B E).timers.idle.val =
          min ({ row0 with owes := true } : conn.Conn B E).keep_alive_at.val
              ({ row0 with owes := true } : conn.Conn B E).user_timeout_at.val ∧
        (({ row0 with owes := true } : conn.Conn B E).idle = conn.Idle.Off →
          ({ row0 with owes := true } : conn.Conn B E).keep_alive_at = seq.FAR ∧
          ({ row0 with owes := true } : conn.Conn B E).user_timeout_at = seq.FAR) ∧
        (({ row0 with owes := true } : conn.Conn B E).idle = conn.Idle.On →
          ({ row0 with owes := true } : conn.Conn B E).keep_alive_at.val =
            keepAliveDeadline { row0 with owes := true } ∧
          ({ row0 with owes := true } : conn.Conn B E).user_timeout_at.val =
            userTimeoutDeadline { row0 with owes := true }) := by
      simpa [row0, keepAliveDeadline, userTimeoutDeadline] using hidle_exact
    obtain ⟨closed, row1, hidle_eq, _, hidle_f⟩ :=
      idle_due_spec bR bM eR eM { row0 with owes := true } now hiss hidle_ex0
    refine ⟨closed, row1, hidle_eq, fun hcl_f => ?_⟩
    obtain ⟨_, hrow1_shape⟩ := hidle_f hcl_f
    -- `row1` keeps `send`, `congestion`, `rtt_config`, `rtt` unchanged from `row`!
    have hrow1_send : row1.send = row.send := by
      rcases hrow1_shape with ⟨_, rfl⟩ | ⟨_, r1, _, _, _, _, hr1, rfl, _, _, _, _⟩
      · rfl
      · rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> rfl
    have hrow1_cong : row1.congestion = row.congestion := by
      rcases hrow1_shape with ⟨_, rfl⟩ | ⟨_, r1, _, _, _, _, hr1, rfl, _, _, _, _⟩
      · rfl
      · rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> rfl
    have hrow1_cfg : row1.rtt_config = row.rtt_config := by
      rcases hrow1_shape with ⟨_, rfl⟩ | ⟨_, r1, _, _, _, _, hr1, rfl, _, _, _, _⟩
      · rfl
      · rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> rfl
    have hrow1_rtt : row1.rtt = row.rtt := by
      rcases hrow1_shape with ⟨_, rfl⟩ | ⟨_, r1, _, _, _, _, hr1, rfl, _, _, _, _⟩
      · rfl
      · rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> rfl
    have hrow2 : ∃ row2,
        (if row1.timers.retransmit.val ≤ now.val ∧ row1.timers.retransmit.val < seq.FAR.val then
          if row1.send.una.val < row1.send.max.val then
            output.Conn.retransmit_timeout bR bM eR eM row1 now = ok row2
          else
            conn.Conn.refresh_cold_mask bR bM eR eM
              { row1 with
                timers := { row1.timers with retransmit := seq.FAR },
                ecn := { row1.ecn with timer_hold := false } } = ok row2
         else row2 = row1) := by
      by_cases hret : row1.timers.retransmit.val ≤ now.val ∧ row1.timers.retransmit.val < seq.FAR.val
      · simp only [hret, and_self, ↓reduceIte]
        by_cases hmax : row1.send.una.val < row1.send.max.val
        · simp only [hmax, ↓reduceIte]
          obtain ⟨row2, hr2, _, _⟩ := retransmit_timeout_spec bR bM eR eM row1 now
            (by rw [hrow1_send]; exact huna) (by rw [hrow1_send]; exact hdiff)
            (by rw [hrow1_cong]; exact hmss) (by rw [hrow1_cfg]; exact hcfg)
            (by rw [hrow1_cfg]; exact hvalid) (by rw [hrow1_rtt]; exact hbounded)
            (by rw [hrow1_rtt]; exact hrto_lo) (by rw [hrow1_rtt]; exact hrto_hi)
          exact ⟨row2, hr2⟩
        · simp only [hmax, ↓reduceIte]
          obtain ⟨mask, hmask, _⟩ := refresh_cold_mask_spec bR bM eR eM
            { row1 with timers := { row1.timers with retransmit := seq.FAR },
                        ecn := { row1.ecn with timer_hold := false } }
          exact ⟨_, hmask⟩
      · exact ⟨row1, by simp [hret]⟩
    obtain ⟨row2, hrow2_spec⟩ := hrow2
    refine ⟨row2, hrow2_spec, ?_⟩
    set ack_owed' : Bool :=
      if row2.timers.ack.val ≤ now.val ∧ row2.timers.ack.val < seq.FAR.val then true else row2.ack_owed
    set ack_t' : U64 :=
      if row2.timers.ack.val ≤ now.val ∧ row2.timers.ack.val < seq.FAR.val then seq.FAR else row2.timers.ack
    set persist_t' : U64 :=
      if (row2.timers.persist.val ≤ now.val ∧ row2.timers.persist.val < seq.FAR.val) ∧
         (row2.send.buffer.len.val - (row2.send.next.val - row2.send.una.val) = 0 ∨
          row2.send.next ≠ row2.send.una ∨
          row2.state = .SynSent ∨ row2.state = .SynReceived)
      then seq.FAR else row2.timers.persist
    obtain ⟨wake_t', hwake, hwakev⟩ := timers_settle_spec
      { row2.timers with persist := persist_t', ack := ack_t' }
    refine ⟨ack_owed', ack_t', persist_t', wake_t',
      { row2 with ack_owed := ack_owed',
        timers := { row2.timers with ack := ack_t', persist := persist_t', wake := wake_t' } },
      ?_, ?_, ?_, hwakev, rfl⟩
    · rw [seq_reached_eq, bind_ok]
      have hack_step :
          (if decide (row2.timers.ack.val ≤ now.val ∧ row2.timers.ack.val < seq.FAR.val) = true
           then ok (true, seq.FAR) else ok (row2.ack_owed, row2.timers.ack)) =
          ok (ack_owed', ack_t') := by
        by_cases h : row2.timers.ack.val ≤ now.val ∧ row2.timers.ack.val < seq.FAR.val <;>
          simp [ack_owed', ack_t', h]
      rw [hack_step, bind_ok, seq_reached_eq, bind_ok]
      obtain ⟨u, hu, huv⟩ := conn_unsent_spec bR bM eR eM
        { row2 with ack_owed := ack_owed', timers := { row2.timers with ack := ack_t' } }
      rw [hu, bind_ok]
      set isSyn : Bool := match row2.state with | .SynSent | .SynReceived => true | _ => false
      have hst_m : (match row2.state with
          | .Closed => ok (conn.State.Closed, false)
          | .Listen => ok (conn.State.Listen, false)
          | .SynSent => ok (conn.State.SynSent, true)
          | .SynReceived => ok (conn.State.SynReceived, true)
          | .Established => ok (conn.State.Established, false)
          | .FinWait1 => ok (conn.State.FinWait1, false)
          | .FinWait2 => ok (conn.State.FinWait2, false)
          | .CloseWait => ok (conn.State.CloseWait, false)
          | .Closing => ok (conn.State.Closing, false)
          | .LastAck => ok (conn.State.LastAck, false)
          | .TimeWait => ok (conn.State.TimeWait, false)) = ok (row2.state, isSyn) := by
        cases row2.state <;> rfl
      rw [hst_m, bind_ok]
      have hpers_step :
          (if (decide (row2.timers.persist.val ≤ now.val ∧ row2.timers.persist.val < seq.FAR.val) &&
               (((decide (u = 0#u64) || (row2.send.next != row2.send.una)) || isSyn))) = true
           then ok seq.FAR else ok row2.timers.persist) = ok persist_t' := by
        have hu0 : (u = 0#u64) ↔ row2.send.buffer.len.val - (row2.send.next.val - row2.send.una.val) = 0 := by
          constructor
          · intro h; rw [h] at huv; simpa using huv.symm
          · intro h; apply UScalar.eq_of_val_eq; simpa [huv] using h
        have hsyn_iff : isSyn = true ↔ (row2.state = .SynSent ∨ row2.state = .SynReceived) := by
          dsimp only [isSyn]; cases row2.state <;> simp
        by_cases hc : (row2.timers.persist.val ≤ now.val ∧ row2.timers.persist.val < seq.FAR.val) ∧
            (row2.send.buffer.len.val - (row2.send.next.val - row2.send.una.val) = 0 ∨
             row2.send.next ≠ row2.send.una ∨
             row2.state = .SynSent ∨ row2.state = .SynReceived)
        · have hb : (decide (row2.timers.persist.val ≤ now.val ∧ row2.timers.persist.val < seq.FAR.val) &&
              ((decide (u = 0#u64) || (row2.send.next != row2.send.una)) || isSyn)) = true := by
            simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq,
              hu0, hsyn_iff]
            refine ⟨hc.1, ?_⟩
            rcases hc.2 with h1 | h2 | h3 | h4
            · exact Or.inl (Or.inl h1)
            · exact Or.inl (Or.inr h2)
            · exact Or.inr (Or.inl h3)
            · exact Or.inr (Or.inr h4)
          simp [hb, persist_t', hc]
        · have hb : ¬ ((decide (row2.timers.persist.val ≤ now.val ∧ row2.timers.persist.val < seq.FAR.val) &&
              ((decide (u = 0#u64) || (row2.send.next != row2.send.una)) || isSyn)) = true) := by
            simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq,
              hu0, hsyn_iff]
            rintro ⟨h1, (h2 | h3) | (h4 | h5)⟩
            · exact hc ⟨h1, Or.inl h2⟩
            · exact hc ⟨h1, Or.inr (Or.inl h3)⟩
            · exact hc ⟨h1, Or.inr (Or.inr (Or.inl h4))⟩
            · exact hc ⟨h1, Or.inr (Or.inr (Or.inr h5))⟩
          simp [hb, persist_t', hc]
      rw [hpers_step, bind_ok, hwake, bind_ok]
      rfl
    · by_cases h : row2.timers.ack.val ≤ now.val ∧ row2.timers.ack.val < seq.FAR.val <;>
        simp [ack_owed', ack_t', h]
    · by_cases h : (row2.timers.persist.val ≤ now.val ∧ row2.timers.persist.val < seq.FAR.val) ∧
          (row2.send.buffer.len.val - (row2.send.next.val - row2.send.una.val) = 0 ∨
           row2.send.next ≠ row2.send.una ∨
           row2.state = .SynSent ∨ row2.state = .SynReceived) <;>
        simp [persist_t', h]
  -- Dispatch the 4 cases of `(wakeDue, twDue)`.
  by_cases hw : wakeDue
  · simp only [hw, decide_true, ↓reduceIte]
    by_cases htw : twDue
    · have htwt := htw_iff'.mpr htw
      simp only [htwt, ↓reduceIte]
      obtain ⟨row', hcl⟩ := hbody_tw htw
      exact ⟨row', hcl, fun h => absurd hw h.1, fun _ => hcl, fun h => absurd htw h.2⟩
    · have htwf : tw_b = false := by
        cases h : tw_b with
        | false => rfl
        | true => exact absurd (htw_iff'.mp h) htw
      simp only [htwf, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨closed, row1, hidle_eq, hcont⟩ := hbody_not_tw
      rw [hidle_eq, bind_ok]
      cases closed with
      | true =>
        simp only [↓reduceIte]
        exact ⟨row1, rfl, fun h => absurd hw h.1, fun h => absurd h htw,
          fun _ => ⟨true, row1, hidle_eq, fun _ => rfl, fun h => by cases h⟩⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨row2, hrow2_spec, ack_owed', ack_t', persist_t', wake_t', row', htail, hack_s, hpers_s, hwake_s, hrow'_s⟩ :=
          hcont rfl
        rw [seq_reached_eq, bind_ok]
        have hstep2 :
            (if decide (row1.timers.retransmit.val ≤ now.val ∧ row1.timers.retransmit.val < seq.FAR.val) = true
             then
               if row1.send.max > row1.send.una
               then output.Conn.retransmit_timeout bR bM eR eM row1 now
               else conn.Conn.refresh_cold_mask bR bM eR eM
                 { row1 with timers := { row1.timers with retransmit := seq.FAR },
                             ecn := { row1.ecn with timer_hold := false } }
             else ok row1) = ok row2 := by
          by_cases hret : row1.timers.retransmit.val ≤ now.val ∧ row1.timers.retransmit.val < seq.FAR.val
          · simp only [hret, and_self, decide_true, ↓reduceIte] at hrow2_spec ⊢
            by_cases hmax : row1.send.una.val < row1.send.max.val
            · have hgt : row1.send.max > row1.send.una := by simpa [uscalar_gt_iff] using hmax
              simp only [hmax, ↓reduceIte] at hrow2_spec
              simpa [hgt] using hrow2_spec
            · have hngt : ¬ (row1.send.max > row1.send.una) := by simpa [uscalar_gt_iff] using hmax
              simp only [hmax, ↓reduceIte] at hrow2_spec
              simpa [hngt] using hrow2_spec
          · simp only [hret, decide_eq_false_iff_not.mpr hret, Bool.false_eq_true, ↓reduceIte] at hrow2_spec ⊢
            rw [hrow2_spec]
        rw [hstep2, bind_ok]
        exact ⟨row', htail, fun h => absurd hw h.1, fun h => absurd h htw,
          fun _ => ⟨false, row1, hidle_eq, (fun h => by cases h),
            (fun _ => ⟨row2, hrow2_spec, ack_owed', ack_t', persist_t', wake_t',
              hack_s, hpers_s, hwake_s, hrow'_s⟩)⟩⟩
  · simp only [decide_eq_false_iff_not.mpr hw, Bool.false_eq_true, ↓reduceIte]
    by_cases htw : twDue
    · have htwt := htw_iff'.mpr htw
      simp only [htwt, ↓reduceIte]
      obtain ⟨row', hcl⟩ := hbody_tw htw
      exact ⟨row', hcl, fun h => absurd htw h.2, fun _ => hcl, fun h => absurd h.1 hw⟩
    · have htwf : tw_b = false := by
        cases h : tw_b with
        | false => rfl
        | true => exact absurd (htw_iff'.mp h) htw
      simp only [htwf, Bool.false_eq_true, ↓reduceIte]
      exact ⟨row0, rfl, fun _ => rfl, fun h => absurd h htw, fun h => absurd h.1 hw⟩

theorem tick_if_not_deferred_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (now : U64)
    (htick : (row.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 →
      ∃ row1, output.Conn.tick bR bM eR eM row now = ok row1) :
    ((row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 →
      tick_if_not_deferred bR bM eR eM row now = ok ((false, false), row)) ∧
    ((row.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 →
      ∃ row1, output.Conn.tick bR bM eR eM row now = ok row1 ∧
        tick_if_not_deferred bR bM eR eM row now =
          ok ((row1.reports.pending, row1.retrans.negative_advice_owed), row1)) := by
  have hval : (row.cold_mask &&& conn.COLD_DEFERRED).val =
      (row.cold_mask.val &&& conn.COLD_DEFERRED.val) := rfl
  constructor
  · intro hne
    unfold tick_if_not_deferred
    simp only [lift, bind_ok]
    have hne_u8 : row.cold_mask &&& conn.COLD_DEFERRED ≠ 0#u8 := by
      intro h; apply hne; rw [← hval, h]; rfl
    simp [hne_u8]
  · intro hzero
    obtain ⟨row1, htick_eq⟩ := htick hzero
    refine ⟨row1, htick_eq, ?_⟩
    unfold tick_if_not_deferred
    simp only [lift, bind_ok]
    have hzero_u8 : row.cold_mask &&& conn.COLD_DEFERRED = 0#u8 :=
      UScalar.eq_of_val_eq (by simpa [hval] using hzero)
    simp [hzero_u8, htick_eq]

#print axioms conn_unsent_spec
#print axioms listen_again_spec
#print axioms restore_time_wait_spec
#print axioms congestion_timeout_spec
#print axioms congestion_cubic_timeout_spec
#print axioms rtt_expire_spec
#print axioms rtt_expire_preserves_rto_sync
#print axioms retransmit_timeout_spec
#print axioms output_tick_spec
#print axioms tick_if_not_deferred_spec

end TcpLayerTopTimersTickRto
