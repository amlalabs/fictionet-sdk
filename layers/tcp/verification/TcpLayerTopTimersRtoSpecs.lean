import TcpLayerTopTimersTickRow
import TcpLayerCongestion
import TcpLayerCubic

/-! # Phase 4 RTO building-block specifications (`TcpLayerTopTimersRtoSpecs`)

Exact specifications for `conn.Conn.unsent`, `arrive.Conn.listen_again`,
`arrive.Conn.restore_time_wait`, the congestion timeout helpers
(`flight`, `loss_threshold`, `cubic_ssthresh`, `timeout`, `cubic_timeout`),
and `fictionet_core.rtt.Tcp.expire` with its `rtoAfter` step.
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

/-- Marking `COLD_RX` (the R1 write of `retransmit_timeout`) leaves the
`COLD_DEFERRED` bit as it was. -/
theorem or_cold_rx_deferred (m : U8) :
    ((m ||| conn.COLD_RX).val &&& conn.COLD_DEFERRED.val) = (m.val &&& conn.COLD_DEFERRED.val) := by
  have hor : (m ||| conn.COLD_RX).val = m.val ||| conn.COLD_RX.val := rfl
  have hrx : conn.COLD_RX.val = 2 := by simp [conn.COLD_RX]
  have hdef : conn.COLD_DEFERRED.val = 4 := by simp [conn.COLD_DEFERRED]
  rw [hor, hrx, hdef, Nat.and_or_distrib_right]
  have h24 : (2 &&& 4 : Nat) = 0 := by decide
  rw [h24, Nat.or_zero]

/-- The R1 write of `retransmit_timeout`'s cold mask (`COLD_RX` marked when
`r1_advised` is first set) keeps the `COLD_DEFERRED` bit. -/
theorem r1_cold_mask_deferred (adv : Bool) (m : U8) :
    ((if adv then m else m ||| conn.COLD_RX).val &&& conn.COLD_DEFERRED.val) =
      (m.val &&& conn.COLD_DEFERRED.val) := by
  cases adv
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact or_cold_rx_deferred m
  · simp only [↓reduceIte]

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
  have hcast : (UScalar.cast .U64 row.send.buffer.len).val = row.send.buffer.len.val :=
    TcpLayerScoreboard.cast_usize_u64 row.send.buffer.len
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
    ∃ (tws : conn.TimeWaitSaved) (mask : U8) (wake_t : U64) (row' : conn.Conn B E),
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
          unacknowledged := 0#u8,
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
        karn := conn.KarnRtt.OFF,
        tos := sv.tos,
        hop_limit := sv.hop_limit,
        reports := { row.reports with enabled := sv.reports_enabled },
        reopen := { row.reopen with saved := tws, from_tw := false, tw_at_far := sv.tw_at_far },
        ecn := sv.ecn,
        send_cold := sv.send_cold,
        recv_cold := { row.recv_cold with ts_recent_at := sv.ts_recent_at },
        keep_alive_owed := conn.KeepAlive.No,
        probes_unanswered := 0#u8,
        last_heard := row.now,
        keep_alive_from := row.now,
        sacked := { row.sacked with len := 0#usize },
        cc := { row.cc with algorithm := sv.algorithm } } := by
  dsimp only
  obtain ⟨tws, htws_eq⟩ := timeWaitSaved_none_total
  refine ⟨tws, ?_⟩
  have hbody : ∃ (mask : U8) (wake_t : U64) (row' : conn.Conn B E),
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
          unacknowledged := 0#u8,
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
        karn := conn.KarnRtt.OFF,
        tos := row.reopen.saved.tos,
        hop_limit := row.reopen.saved.hop_limit,
        reports := { row.reports with enabled := row.reopen.saved.reports_enabled },
        reopen := { row.reopen with saved := tws, from_tw := false, tw_at_far := row.reopen.saved.tw_at_far },
        ecn := row.reopen.saved.ecn,
        send_cold := row.reopen.saved.send_cold,
        recv_cold := { row.recv_cold with ts_recent_at := row.reopen.saved.ts_recent_at },
        keep_alive_owed := conn.KeepAlive.No,
        probes_unanswered := 0#u8,
        last_heard := row.now,
        keep_alive_from := row.now,
        sacked := { row.sacked with len := 0#usize },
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
          unacknowledged := 0#u8,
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
        karn := conn.KarnRtt.OFF,
        tos := sv.tos,
        hop_limit := sv.hop_limit,
        reports := { row.reports with enabled := sv.reports_enabled },
        reopen := { row.reopen with saved := tws, from_tw := false, tw_at_far := sv.tw_at_far },
        ecn := sv.ecn,
        send_cold := sv.send_cold,
        recv_cold := { row.recv_cold with ts_recent_at := sv.ts_recent_at },
        keep_alive_owed := conn.KeepAlive.No,
        probes_unanswered := 0#u8,
        last_heard := row.now,
        keep_alive_from := row.now,
        sacked := { row.sacked with len := 0#usize },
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
  have h2 : (2#u64).val = 2 := rfl
  have hlt : (2#u64).val * mss.val ≤ UScalar.max UScalarTy.U64 := by
    rw [h2]; simp only [UScalar.max, UScalarTy.numBits]; omega
  obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (UScalar.mul_spec (x := 2#u64) (y := mss) hlt)
  rw [hi, bind_ok, hi1, bind_ok]
  obtain ⟨m, hm, hmv⟩ := seq_max64_spec i i1
  rw [h2] at hiv hi1v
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
  have h7 : (7#u128).val = 7 := rfl
  have h10 : (10#u128).val = 10 := rfl
  have h2 : (2#u64).val = 2 := rfl
  have hle : (UScalar.cast .U128 flight).val * (7#u128).val ≤ UScalar.max UScalarTy.U128 := by
    rw [hcast1, h7]; simp only [UScalar.max, UScalarTy.numBits]; omega
  obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (UScalar.mul_spec (x := UScalar.cast .U128 flight) (y := 7#u128) hle)
  rw [hi1, bind_ok]
  obtain ⟨i2, hi2, hi2v⟩ := UScalar.div_spec i1 (y := 10#u128) (by decide)
  rw [hi2, bind_ok]
  have hi2v' : i2.val = flight.val * 7 / 10 := by rw [hi2v, hi1v, hcast1, h7, h10]
  have hcast2 : (UScalar.cast .U64 i2).val = flight.val * 7 / 10 := by
    rw [UScalar.cast_val_eq]
    have hlt : i2.val < 2 ^ UScalarTy.U64.numBits := by
      simp only [UScalarTy.numBits]; omega
    rw [Nat.mod_eq_of_lt hlt, hi2v']
  have hlt2 : (2#u64).val * mss.val ≤ UScalar.max UScalarTy.U64 := by
    rw [h2]; simp only [UScalar.max, UScalarTy.numBits]; omega
  obtain ⟨i3, hi3, hi3v⟩ := ok_of_spec (UScalar.mul_spec (x := 2#u64) (y := mss) hlt2)
  rw [hi3, bind_ok]
  obtain ⟨m, hm, hmv⟩ := seq_max64_spec (UScalar.cast .U64 i2) i3
  rw [h2] at hi3v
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
  obtain ⟨rec, hrec, hrecv⟩ := seq_sub0_spec next 1#u64
  have h1 : (1#u64).val = 1 := rfl
  rw [h1] at hrecv
  cases hr : c.recovery with
  | Timeout =>
    refine ⟨{ c with
        cwnd := c.mss, duplicate_acks := 0#u64,
        recovery := congestion.Recovery.Timeout, recover := rec },
      ?_, rfl, rfl, rfl, rfl, hrecv, rfl⟩
    simp only [bind_ok, ↓reduceIte, hrec]
  | None | Fast =>
    obtain ⟨th, hth, hthv⟩ := congestion_loss_threshold_spec flight c.mss hmss
    refine ⟨{ c with
        ssthresh := th, cwnd := c.mss, duplicate_acks := 0#u64,
        recovery := congestion.Recovery.Timeout, recover := rec },
      ?_, rfl, rfl, rfl, rfl, hrecv, hthv⟩
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, hth, hrec]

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
  obtain ⟨rec, hrec, hrecv⟩ := seq_sub0_spec next 1#u64
  have h1 : (1#u64).val = 1 := rfl
  rw [h1] at hrecv
  cases hr : c.recovery with
  | Timeout =>
    refine ⟨{ c with
        cwnd := c.mss, duplicate_acks := 0#u64,
        recovery := congestion.Recovery.Timeout, recover := rec },
      { cb with
        w_max := 0#u64, k_ms := 0#u64, epoch_active := false,
        cwnd_cnt := 0#u64, est_rem := 0#u64 },
      ?_, rfl, rfl, rfl, rfl, hrecv, rfl⟩
    simp only [bind_ok, ↓reduceIte, hrec, uncurry_apply_pair]
  | None | Fast =>
    obtain ⟨th, hth, hthv⟩ := congestion_cubic_ssthresh_spec flight c.mss hfl hmss
    refine ⟨{ c with
        ssthresh := th, cwnd := c.mss, duplicate_acks := 0#u64,
        recovery := congestion.Recovery.Timeout, recover := rec },
      { cb with
        cwnd_prior := c.cwnd, w_max := 0#u64, k_ms := 0#u64, epoch_active := false,
        cwnd_cnt := 0#u64, est_rem := 0#u64 },
      ?_, rfl, rfl, rfl, rfl, hrecv, hthv⟩
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, hth, hrec, uncurry_apply_pair]

/-! ## 3. `fictionet_core.rtt.Tcp.expire` and `rtoAfter` step -/

private theorem prefixes_snoc_rto {α : Type} (xs : List α) (e : α) :
    prefixes (xs ++ [e]) = prefixes xs ++ [(xs, e)] := by
  have aux : ∀ acc ys, prefixesAux acc (ys ++ [e]) = prefixesAux acc ys ++ [(acc ++ ys, e)] := by
    intro acc ys; induction ys generalizing acc with
    | nil => simp [prefixesAux]
    | cons y ys ih =>
      simp only [List.cons_append, prefixesAux, List.cons_append]
      rw [ih (acc ++ [y])]; simp [List.append_assoc]
  simpa [prefixes] using aux [] xs

/-- One `.timerExpired` entry with data outstanding doubles the RFC RTO (capped)
and counts a backoff (RFC 6298 §5.5). -/
theorem rtoAfter_snoc_timerExpired {M : Type} (p : RtoProfile) (a : Agreed)
    (tr : List (Entry M)) (t : Nat)
    (heo : (earliestOutstanding a (proj tr)).isSome = true) :
    let rt := rtoAfter p a tr
    rtoAfter p a (tr ++ [.timerExpired t]) =
      { rt with
        rto := match p.cap with | none => 2 * rt.rto | some c => min c (2 * rt.rto)
        backoffs := rt.backoffs + 1
        shortSyn := rt.shortSyn || (awaitingSynAck a (proj tr) && decide (rt.rto < 3000)) } := by
  dsimp only
  unfold rtoAfter
  rw [prefixes_snoc_rto, List.foldl_append, List.foldl_cons, List.foldl_nil]
  generalize (prefixes tr).foldl (rtoStep p a)
    { estimate := none, rto := p.initial, backoffs := 0, shortSyn := false } = st
  have hproj : proj (tr ++ [Entry.timerExpired t]) = proj tr := by
    rw [TcpLayerTopDataRfc.proj_append]; simp [proj, Entry.event?]
  unfold rtoStep
  simp only [hproj, heo, ↓reduceIte, Bool.and_assoc, Bool.and_not_self, Bool.and_false,
    Bool.false_eq_true]
  rfl

/-- `fictionet_core.rtt.Tcp.expire` under the stack's RTT configuration
(`TcpTopInv.rtt_min_floor`): the RTO doubles and is capped at 60 s. -/
theorem rtt_expire_spec (cfg : fictionet_core.rtt.TcpConfig) (before : fictionet_core.rtt.Tcp)
    (syn : Bool)
    (hcfg : cfg = { granularity := 1#u64, initial_rto := 1000#u64,
                    minimum := 1000#u64, maximum := some 60000#u64 })
    (hvalid : (RttProofs.config cfg).Valid)
    (hbounded : (RttProofs.tcp before).Bounded)
    (hlo : 1000 ≤ before.rto.val) (hhi : before.rto.val ≤ 60000) :
    ∃ after : fictionet_core.rtt.Tcp,
      fictionet_core.rtt.Tcp.expire cfg before syn = ok after ∧
      (RttProofs.tcp after).Bounded ∧
      after.rto.val = min 60000 (2 * before.rto.val) ∧
      1000 ≤ after.rto.val ∧ after.rto.val ≤ 60000 ∧
      after.short_syn_timeout = (before.short_syn_timeout || syn) := by
  obtain ⟨after, hex, htcp⟩ := ok_of_spec (RttProofs.tcp_expire_spec cfg before syn hvalid hbounded)
  have hbd : (RttProofs.tcp after).Bounded := by
    rw [htcp]
    unfold RttSpec.FiniteTcp.State.Bounded RttSpec.FiniteTcp.expire
    exact ⟨Nat.min_le_left _ _, Nat.min_le_left _ _, hbounded.2.2⟩
  have htcp' := htcp
  rw [RttFacts.expire_eq] at htcp'
  have hclk : 60000 ≤ RttSpec.clockLimit := by unfold RttSpec.clockLimit; decide
  have hmax : (RttProofs.config cfg).maximum = some 60000 := by subst hcfg; rfl
  have hmin : (RttProofs.config cfg).minimum = 1000 := by subst hcfg; rfl
  have hinit : (RttProofs.config cfg).initialRto = 1000 := by subst hcfg; rfl
  have hrto_eq : after.rto.val = (RttProofs.tcp after).rto := rfl
  have hss_eq : after.short_syn_timeout = (RttProofs.tcp after).shortSynTimeout := rfl
  have hb_rto : (RttProofs.tcp before).rto = before.rto.val := rfl
  have hb_ss : (RttProofs.tcp before).shortSynTimeout = before.short_syn_timeout := rfl
  have hrto_val : after.rto.val = min 60000 (2 * before.rto.val) := by
    rw [hrto_eq, htcp']
    dsimp only
    simp only [hmax, hmin, hb_rto]
    omega
  have hss_val : after.short_syn_timeout = (before.short_syn_timeout || syn) := by
    rw [hss_eq, htcp']
    dsimp only
    simp only [hinit, hb_ss]
    cases syn <;> simp
  exact ⟨after, hex, hbd, hrto_val, by omega, by omega, hss_val⟩

/-- The `rto_sync` invariant survives an RTO expiry: the RFC RTO after the
`.timerExpired` entry is still at most the row's backed-off RTO. -/
theorem rtt_expire_preserves_rto_sync {M : Type} (a : Agreed) (tr : List (Entry M))
    (t : Nat) (before after : fictionet_core.rtt.Tcp) (syn : Bool)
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
  have hcap : tcpEndpointConfig.rto.cap = some 60000 := rfl
  generalize rtoAfter tcpEndpointConfig.rto a tr = rt at hrto_before hss_before hshort_or ⊢
  rw [hcap]
  dsimp only
  constructor
  · rw [hafter_rto]
    push_cast
    exact min_le_min (le_refl _) (by linarith)
  · rw [hafter_ss, hss_before, hsyn_eq]
    rcases hshort_or with h1 | h2 | h3
    · simp [h1]
    · simp [h2]
    · simp [h3]

#print axioms conn_unsent_spec
#print axioms listen_again_spec
#print axioms restore_time_wait_spec
#print axioms congestion_timeout_spec
#print axioms congestion_cubic_timeout_spec
#print axioms rtoAfter_snoc_timerExpired
#print axioms rtt_expire_spec
#print axioms rtt_expire_preserves_rto_sync

end TcpLayerTopTimersTickRto
