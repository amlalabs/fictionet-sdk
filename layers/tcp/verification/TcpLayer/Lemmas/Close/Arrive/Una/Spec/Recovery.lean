import TcpLayer.Lemmas.Close.Arrive.CcSpec
import TcpLayer.Lemmas.Sack.Recovery
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Scoreboard
/-! # TcpLayerTopCloseArriveUnaSpec: SACK recovery, recovery_acked and recovery_ack total specs -/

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

/-! ## 2. SACK recovery (`sack_recovery`, `recovery_acked`, `recovery_ack`) -/

section ConnUna

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

private theorem sack_window_total_spec (c : congestion.Congestion) (flight pipe : U64) :
    ∃ cw' : U64, congestion.sack_window c flight pipe = ok { c with cwnd := cw' } ∧
      cw'.val ≤ c.cwnd.val ∧ min c.cwnd.val c.ssthresh.val ≤ cw'.val := by
  unfold congestion.sack_window
  obtain ⟨i, hi, _⟩ := seq_sub0_spec flight pipe
  obtain ⟨i2, hi2, hi2v⟩ := seq_min64_total c.cwnd (core.num.U64.saturating_add c.ssthresh i)
  refine ⟨i2, by simp only [hi, bind_ok, lift, hi2], by rw [hi2v]; exact Nat.min_le_left _ _, ?_⟩
  rw [hi2v, core.num.U64.saturating_add_val_eq]
  have bound : c.ssthresh.val ≤ UScalar.max .U64 := by scalar_tac
  omega

theorem sack_recovery_total_spec (lwE : PoolProofs.Lawful eR eM) (c : conn.Conn B E)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.incarnation.send.una.val + 1) c.incarnation.send.max.val)
    (huna_max : c.incarnation.send.una.val ≤ c.incarnation.send.max.val) (hmax_lim : c.incarnation.send.max.val ≤ seq.LIMIT.val)
    (hwf : CongestionWf c.incarnation.congestion c.incarnation.cc.cubic) :
    ∃ (rs : conn.Resend) (cw' rm' : U64),
      arrive.Conn.sack_recovery iR iM eR eM c = ok
        { c with
          incarnation.resend := rs,
          incarnation.congestion := { c.incarnation.congestion with cwnd := cw' },
          incarnation.send_cold := { c.incarnation.send_cold with room := rm', sack_resent := 0#u64 } } ∧
      cw'.val ≤ c.incarnation.congestion.cwnd.val ∧
      (c.incarnation.resend = conn.Resend.First → rs = conn.Resend.First) ∧
      min c.congestion.cwnd.val c.congestion.ssthresh.val ≤ cw'.val := by
  unfold arrive.Conn.sack_recovery
  obtain ⟨edge, hedge, _⟩ := runs_lost_edge_total eR eM lwE c.sacked c.incarnation.send.una.val c.incarnation.send.max.val
    (TcpLayerSackInv.runsInv_mono hsacked (Nat.le_succ _) (Nat.le_refl _)) hmax_lim c.incarnation.congestion.mss hwf.1
  obtain ⟨pipe, hpipe, hpipe_le⟩ := runs_pipe_total eR eM lwE c.sacked c.incarnation.send.una c.incarnation.send.max edge
    c.incarnation.send_cold.rxt (TcpLayerSackInv.runsInv_mono hsacked (Nat.le_succ _) (Nat.le_refl _)) huna_max hmax_lim
  obtain ⟨fl, hfl, _⟩ := seq_sub0_spec c.incarnation.send.max c.incarnation.send.una
  have hflight : congestion.flight c.incarnation.send.una c.incarnation.send.max = ok fl := by
    unfold congestion.flight; exact hfl
  obtain ⟨cw', hcw', hcwle, floor⟩ := sack_window_total_spec c.incarnation.congestion fl pipe
  simp only [hedge, bind_ok, hpipe, hflight, hcw']
  cases hrs : c.incarnation.resend with
  | First =>
    exact ⟨conn.Resend.First, cw', c.incarnation.send_cold.room, by simp only [bind_ok, uncurry_apply_pair, ↓reduceIte],
      hcwle, (fun _ => rfl), floor⟩
  | No | Lost =>
    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    by_cases hbud : c.incarnation.send_cold.ep_seg_sent >= c.incarnation.send_cold.ep_seg_budget
    · exact ⟨conn.Resend.No, cw', c.incarnation.send_cold.room, by simp [hbud], hcwle, (fun h => by cases h), floor⟩
    · have hlim : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; decide
      have hm := hwf.1
      obtain ⟨pm, hpm, hpmv⟩ := ok_of_spec
        (UScalar.add_spec (x := pipe) (y := c.incarnation.congestion.mss) (by rw [u64_max_eq]; omega))
      simp only [hbud, ↓reduceIte, hpm, bind_ok]
      by_cases hlt : c.incarnation.congestion.ssthresh < pm
      · exact ⟨conn.Resend.No, cw', c.incarnation.send_cold.room, by simp [hlt], hcwle, (fun h => by cases h), floor⟩
      · obtain ⟨i1, hi1, _⟩ := seq_max64_total c.incarnation.send.una c.incarnation.send_cold.rxt
        obtain ⟨a, b, hfh⟩ := runs_first_hole_total eR eM lwE c.sacked i1 edge hsacked.len_le
        simp only [hlt, ↓reduceIte, hi1, bind_ok, hfh, uncurry_apply_pair]
        by_cases hge : a >= b
        · exact ⟨conn.Resend.No, cw', c.incarnation.send_cold.room, by simp [hge], hcwle, (fun h => by cases h), floor⟩
        · have hge_pm : pm.val ≤ c.incarnation.congestion.ssthresh.val := by
            have : ¬ (c.incarnation.congestion.ssthresh.val < pm.val) := hlt; omega
          obtain ⟨i4, hi4, _⟩ := ok_of_spec (UScalar.sub_spec (x := c.incarnation.congestion.ssthresh) (y := pipe) (by omega))
          exact ⟨conn.Resend.Lost, cw', i4, by simp only [hge, ↓reduceIte, hi4, bind_ok], hcwle,
            (fun h => by cases h), floor⟩

theorem recovery_acked_total_keep (lwE : PoolProofs.Lawful eR eM) (c : conn.Conn B E)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.incarnation.send.una.val + 1) c.incarnation.send.max.val)
    (huna_max : c.incarnation.send.una.val ≤ c.incarnation.send.max.val) (hmax_lim : c.incarnation.send.max.val ≤ seq.LIMIT.val)
    (hwf : CongestionWf c.incarnation.congestion c.incarnation.cc.cubic) :
    ∃ (rs : conn.Resend) (cw' : U64) (ka : Bool) (sc : conn.SendCold),
      arrive.Conn.recovery_acked iR iM eR eM c = ok
        { c with
          incarnation.resend := rs,
          incarnation.congestion := { c.incarnation.congestion with cwnd := cw' },
          incarnation.karn := { c.incarnation.karn with active := ka },
          incarnation.send_cold := sc } ∧
      sc.urgent = c.incarnation.send_cold.urgent ∧ sc.urgent_active = c.incarnation.send_cold.urgent_active ∧
      sc.rxt = c.incarnation.send_cold.rxt ∧ sc.path_mss = c.incarnation.send_cold.path_mss ∧
      sc.ts_bytes_at = c.incarnation.send_cold.ts_bytes_at ∧ sc.ts_bytes = c.incarnation.send_cold.ts_bytes ∧
      sc.ts_offset = c.incarnation.send_cold.ts_offset ∧
      ka = c.incarnation.karn.active := by
  unfold arrive.Conn.recovery_acked
  cases hrec : c.incarnation.congestion.recovery with
  | None | Timeout =>
    refine ⟨conn.Resend.No, c.incarnation.congestion.cwnd, c.incarnation.karn.active, c.incarnation.send_cold, ?_,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    rw [← hrec]
  | Fast =>
    simp only [bind_ok, uncurry_apply_pair, ↓reduceIte]
    cases hrep : c.incarnation.congestion.repair with
    | Sack =>
      have hc_eq : ({ c with incarnation.congestion := { c.incarnation.congestion with recovery := .Fast, repair := .Sack } } : conn.Conn B E) = c := by
        rw [← hrec, ← hrep]
      obtain ⟨rs, cw', rm', hsr, _, _⟩ := sack_recovery_total_spec iR iM eR eM lwE c hsacked huna_max hmax_lim hwf
      refine ⟨rs, cw', c.incarnation.karn.active, { c.incarnation.send_cold with room := rm', sack_resent := 0#u64 }, ?_,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      simp only [bind_ok, uncurry_apply_pair, ↓reduceIte]
      rw [hc_eq, hsr]
      congr 1; simp only [hrec, hrep]
    | Partial =>
      have hc_eq : ({ c.incarnation.congestion with recovery := .Fast, repair := .Partial } : congestion.Congestion) =
          { c.incarnation.congestion with cwnd := c.incarnation.congestion.cwnd } := by rw [← hrec, ← hrep]
      simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, hc_eq]
      by_cases reached : c.incarnation.send.una >= c.incarnation.send_cold.rxt
      · exact ⟨conn.Resend.First, c.incarnation.congestion.cwnd, c.incarnation.karn.active,
          { c.incarnation.send_cold with ep_partial := .Seen },
          by simp only [reached, ↓reduceIte]; congr 1; simp only [hrec, hrep],
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact ⟨conn.Resend.No, c.incarnation.congestion.cwnd, c.incarnation.karn.active,
          { c.incarnation.send_cold with ep_partial := .Seen },
          by simp only [reached, ↓reduceIte]; congr 1; simp only [hrec, hrep],
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem recovery_acked_total_spec (lwE : PoolProofs.Lawful eR eM) (c : conn.Conn B E)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.incarnation.send.una.val + 1) c.incarnation.send.max.val)
    (huna_max : c.incarnation.send.una.val ≤ c.incarnation.send.max.val) (hmax_lim : c.incarnation.send.max.val ≤ seq.LIMIT.val)
    (hwf : CongestionWf c.incarnation.congestion c.incarnation.cc.cubic) :
    ∃ (rs : conn.Resend) (cw' : U64) (ka : Bool) (sc : conn.SendCold),
      arrive.Conn.recovery_acked iR iM eR eM c = ok
        { c with
          incarnation.resend := rs,
          incarnation.congestion := { c.incarnation.congestion with cwnd := cw' },
          incarnation.karn := { c.incarnation.karn with active := ka },
          incarnation.send_cold := sc } ∧
      sc.urgent = c.incarnation.send_cold.urgent ∧ sc.urgent_active = c.incarnation.send_cold.urgent_active ∧
      sc.rxt = c.incarnation.send_cold.rxt ∧ sc.path_mss = c.incarnation.send_cold.path_mss ∧
      sc.ts_bytes_at = c.incarnation.send_cold.ts_bytes_at ∧ sc.ts_bytes = c.incarnation.send_cold.ts_bytes ∧
      sc.ts_offset = c.incarnation.send_cold.ts_offset ∧
      (ka = true → c.incarnation.karn.active = true) := by
  obtain ⟨rs, cw', ka, sc, run, h1, h2, h3, h4, h5, h6, h7, kept⟩ :=
    recovery_acked_total_keep iR iM eR eM lwE c hsacked huna_max hmax_lim hwf
  exact ⟨rs, cw', ka, sc, run, h1, h2, h3, h4, h5, h6, h7, fun h => kept.symm.trans h⟩

theorem finish_fast_recovery_total (c : conn.Conn B E) (ack : U64) :
    ∃ windowEnd : U64,
      arrive.Conn.finish_fast_recovery iR iM eR eM c ack =
        ok { c with
          incarnation.congestion.round_end := c.incarnation.send.max,
          incarnation.send_cold.prev_loss_start := ack,
          incarnation.send_cold.prev_loss_end := windowEnd,
          incarnation.send_cold.sack_resent := 0#u64,
          incarnation.send_cold.ep_seg_budget := 0#u64,
          incarnation.send_cold.ep_seg_sent := 0#u64 } := by
  unfold arrive.Conn.finish_fast_recovery
  split
  · obtain ⟨flight, runFlight, _⟩ := seq_max64_total c.incarnation.send_cold.loss_flight 1#u64
    obtain ⟨windowEnd, runEnd, _⟩ :=
      seq_max64_total (core.num.U64.saturating_add ack flight) c.incarnation.send.max
    exact ⟨windowEnd, by simp only [runFlight, bind_ok, lift, runEnd]⟩
  · exact ⟨0#u64, rfl⟩

theorem recovery_ack_total_spec (lwE : PoolProofs.Lawful eR eM) (c : conn.Conn B E) (acked ack : U64)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.incarnation.send.una.val + 1) c.incarnation.send.max.val)
    (huna_max : c.incarnation.send.una.val ≤ c.incarnation.send.max.val) (hmax_lim : c.incarnation.send.max.val ≤ seq.LIMIT.val)
    (hwf : CongestionWf c.incarnation.congestion c.incarnation.cc.cubic) :
    ∃ (cm : U8) (rs : conn.Resend) (cg : congestion.Congestion) (ka : Bool) (sc : conn.SendCold),
      arrive.Conn.recovery_ack iR iM eR eM c acked ack = ok
        { c with
          incarnation.cold_mask := cm, incarnation.resend := rs, incarnation.congestion := cg,
          incarnation.karn := { c.incarnation.karn with active := ka }, incarnation.send_cold := sc } ∧
      CongestionWf cg c.incarnation.cc.cubic ∧
      (cm.val &&& conn.COLD_DEFERRED.val) = (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      sc.urgent = c.incarnation.send_cold.urgent ∧ sc.urgent_active = c.incarnation.send_cold.urgent_active ∧
      sc.rxt = c.incarnation.send_cold.rxt ∧ sc.path_mss = c.incarnation.send_cold.path_mss ∧
      sc.ts_bytes_at = c.incarnation.send_cold.ts_bytes_at ∧ sc.ts_bytes = c.incarnation.send_cold.ts_bytes ∧
      sc.ts_offset = c.incarnation.send_cold.ts_offset := by
  unfold arrive.Conn.recovery_ack
  obtain ⟨ep_s, hep⟩ := ep_round_ack_total iR iM eR eM c ack
  obtain ⟨cg1, hcg1, hm1, hrec1, _⟩ := TcpLayerTopCloseArriveCcSpec.recovery_ack_total_spec c.incarnation.congestion acked ack
  let c1 : conn.Conn B E := { c with incarnation.congestion := cg1, incarnation.send_cold := { c.incarnation.send_cold with ep_seg_sent := ep_s } }
  have hwf1 : CongestionWf c1.incarnation.congestion c1.incarnation.cc.cubic := ⟨by rw [hm1]; exact hwf.1, by rw [hrec1]; exact hwf.2.1, by rw [hrec1]; exact hwf.2.2⟩
  obtain ⟨rs, cw', ka, sc1, hra, hu, hua, hrxt, hpm, htba, htb, hto, _⟩ :=
    recovery_acked_total_spec iR iM eR eM lwE c1 hsacked huna_max hmax_lim hwf1
  let self1 : conn.Conn B E := { c1 with
    incarnation.resend := rs, incarnation.congestion := { cg1 with cwnd := cw' },
    incarnation.karn := { c.incarnation.karn with active := ka }, incarnation.send_cold := sc1 }
  rw [hep, bind_ok, hcg1, bind_ok, hra, bind_ok]
  by_cases hgt : ack > c.incarnation.congestion.recover
  · obtain ⟨windowEnd, finished⟩ := finish_fast_recovery_total iR iM eR eM self1 ack
    let c2 : conn.Conn B E := { self1 with
      incarnation.congestion.round_end := c.incarnation.send.max,
      incarnation.send_cold.prev_loss_start := ack,
      incarnation.send_cold.prev_loss_end := windowEnd,
      incarnation.send_cold.sack_resent := 0#u64,
      incarnation.send_cold.ep_seg_budget := 0#u64,
      incarnation.send_cold.ep_seg_sent := 0#u64 }
    obtain ⟨cm, hcm, hdef, _⟩ := refresh_cold_mask_spec iR iM eR eM c2
    refine ⟨cm, rs, { cg1 with cwnd := cw', round_end := c.incarnation.send.max }, ka,
      c2.incarnation.send_cold, ?_,
      ⟨by rw [hm1]; exact hwf.1, by rw [hrec1]; exact hwf.2.1, by rw [hrec1]; exact hwf.2.2⟩,
      hdef, hu, hua, hrxt, hpm, htba, htb, hto⟩
    simp only [hgt, ↓reduceIte]
    change Std.bind (arrive.Conn.finish_fast_recovery iR iM eR eM self1 ack) _ = _
    rw [finished, bind_ok]
    exact hcm
  · refine ⟨c.incarnation.cold_mask, rs, { cg1 with cwnd := cw' }, ka, sc1, ?_,
      ⟨by rw [hm1]; exact hwf.1, by rw [hrec1]; exact hwf.2.1, by rw [hrec1]; exact hwf.2.2⟩,
      rfl, hu, hua, hrxt, hpm, htba, htb, hto⟩
    simp only [hgt, ↓reduceIte, self1, c1]

end ConnUna

end TcpLayerTopCloseArriveUnaSpec
