import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Data.Ring.RingReadAtSpec
import TcpLayer.Lemmas.Data.Tick.AliveIdleDueSpec
import TcpLayer.Lemmas.Data.User.UserSendDataSpec
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Seq.Max64
import TcpLayer.Effect.Assemble.LostEdge
import TcpLayer.Effect.Assemble.RunsLostEdge
import TcpLayer.Effect.Assemble.HolePipe
import TcpLayer.Effect.Assemble.Pipe
import TcpLayer.Effect.Assemble.RunsPipe
import TcpLayer.Effect.Assemble.FirstHole
import TcpLayer.Effect.Assemble.RunsFirstHole
import TcpLayer.Effect.Arrive.SackRecovery
import TcpLayer.Effect.Congestion.SackWindow
import TcpLayer.Effect.Conn.Unsent

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopDataRing TcpLayerTopDataUser
open TcpLayerTopDataArriveCore TcpLayerTopDataArriveText TcpLayerTopDataArriveAck
open TcpLayerTopDataTick

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataFast

open TcpLayerArrive (ok_inj bind_ok_inv add_ok sub_ok cast_usize_u64)
open TcpLayerAcceptable (ok_of_spec sub0_spec lift_seq_spec)
open TcpLayerSackInv (RunsInv SackBoardInv SliceRunsOk runsInv_to_sliceRunsOk)

theorem conn_unsent_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) :
    ∃ u : U64, conn.Conn.unsent bR bM eR eM c = ok u ∧
      u.val = c.send_buffer.len.val - (c.incarnation.send.next.val - c.incarnation.send.una.val) := by
  rewrite [conn.Conn.unsent_eq]
  obtain ⟨sent, hsent, hsentv⟩ := ok_of_spec (sub0_spec c.incarnation.send.next c.incarnation.send.una)
  obtain ⟨u, hu, huv⟩ := ok_of_spec (sub0_spec (UScalar.cast .U64 c.send_buffer.len) sent)
  simp only [hsent, lift, hu, bind_ok]
  refine ⟨u, rfl, ?_⟩
  rw [huv, cast_usize_u64, hsentv]

/-! ## Scoreboard totality (`lost_edge`, `pipe`, `first_hole`) and `arrive.Conn.sack_recovery` -/

theorem assemble_lost_edge_spec {E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lw : PoolProofs.Lawful eR eM) (r : assemble.Runs E) (mss : U64) (lo hi : Nat)
    (hinv : RunsInv lw r lo hi)
    (hmss : mss.val ≤ 65535)
    (hspan : hi - lo ≤ 2 ^ 31) :
    ∃ edge : U64, assemble.Runs.lost_edge eR eM r mss = ok edge ∧ edge.val ≤ hi := by
  set rows := lw.view r.rows
  have hok : SliceRunsOk rows.val r.len.val lo hi := runsInv_to_sliceRunsOk hinv
  have hrl : rows.val.length = rows.length := rfl
  have h1s : (1#usize).val = 1 := rfl
  have h1u : (1#u64).val = 1 := rfl
  have h2u : (2#u64).val = 2 := rfl
  have h3u : (3#u64).val = 3 := rfl
  have h0u : (0#u64).val = 0 := rfl
  have h0s : (0#usize).val = 0 := rfl
  have hloop : ∀ (fuel : Nat) (i : Usize) (ab ar : U64),
      i.val ≤ r.len.val → i.val ≤ fuel →
      ar.val ≤ 2 →
      (∀ j (hj : j < r.len.val), j = i.val →
        ab.val + (rows.val[j]'(Nat.lt_of_lt_of_le hj hok.le_len)).start.val ≤ hi) →
      (i.val = r.len.val → ab.val = 0) →
      ∃ e : U64, TcpEffect.LostEdgeLoopRun rows mss r.dropped (ab, ar, i) e ∧ e.val ≤ hi := by
    intro fuel
    induction fuel with
    | zero =>
      intro i ab ar hi_le hfuel _ _ _
      have h0 : ¬ (i > 0#usize) := fun h => by have : 0 < i.val := h; omega
      exact ⟨0#u64, .done (.none h0), Nat.zero_le _⟩
    | succ fuel ih =>
      intro i ab ar hi_le hfuel har hab hab0
      by_cases hgt : i > 0#usize
      · have hgtv : 0 < i.val := hgt
        obtain ⟨i1, hi1, hi1v, -⟩ := ok_of_spec (UScalar.sub_spec (x := i) (y := 1#usize) (by omega))
        obtain ⟨run, hrun, hrunv⟩ := ok_of_spec (Slice.index_usize_spec rows i1 (by have := hok.le_len; omega))
        have hrb := hok.bounds i1.val (by omega)
        rw [← hrunv] at hrb
        have habEnd : ab.val + run.«end».val ≤ hi := by
          by_cases hil : i.val < r.len.val
          · have hap := hok.apart i1.val (by omega)
            rw [← hrunv] at hap
            have hnext := hab (i1.val + 1) (by omega) (by omega)
            omega
          · have := hab0 (by omega)
            omega
        obtain ⟨d, hd, hdv, -⟩ := ok_of_spec (UScalar.sub_spec (x := run.«end») (y := run.start) (by omega))
        obtain ⟨ab1, hab1, hab1v⟩ := ok_of_spec
          (UScalar.add_spec (x := ab) (y := d) (by rw [u64_scalar_max_val]; omega))
        have count : ∃ ar1 : U64, TcpEffect.LostEdgeCount r.dropped ar run ar1 := by
          by_cases eligible : run.start ≥ r.dropped
          · obtain ⟨next, added, _⟩ := ok_of_spec
              (UScalar.add_spec (x := ar) (y := 1#u64) (by rw [u64_scalar_max_val]; omega))
            exact ⟨next, .counted eligible added⟩
          · exact ⟨ar, .skipped eligible⟩
        obtain ⟨ar1, hcount⟩ := count
        by_cases hge3 : ar1 ≥ 3#u64
        · exact ⟨run.start, .done (.byRuns hgt hi1 hrun hd hab1 hcount hge3), by omega⟩
        · obtain ⟨m2, hm2, -⟩ := ok_of_spec
            (UScalar.mul_spec (x := 2#u64) (y := mss) (by rw [h2u, u64_scalar_max_val]; omega))
          by_cases hgt2 : (mss > 0#u64) ∧ (ab1 > m2)
          · exact ⟨run.start, .done (.byBytes hgt hi1 hrun hd hab1 hcount hge3 hm2 hgt2), by omega⟩
          · have har1_le : ar1.val ≤ 2 := by have : ¬ 3 ≤ ar1.val := hge3; omega
            obtain ⟨e, he, hele⟩ := ih i1 ab1 ar1 (by omega) (by omega) har1_le
              (fun j hj hji => by subst hji; rw [← hrunv]; omega)
              (fun _ => by omega)
            exact ⟨e, .step (.mk hgt hi1 hrun hd hab1 hcount hge3 hm2 hgt2) he, hele⟩
      · exact ⟨0#u64, .done (.none hgt), Nat.zero_le _⟩
  obtain ⟨edge, hrun, hle⟩ := hloop r.len.val r.len 0#u64 0#u64 (Nat.le_refl _) (Nat.le_refl _) (by omega)
    (fun _ _ hji => by omega) (fun _ => h0u)
  have hedge := (TcpEffect.lost_edge_effect rows r.len mss r.dropped edge).mpr hrun
  exact ⟨edge, (TcpEffect.runs_lost_edge_effect eR eM r mss edge).mpr (.mk (lw.as_ref r.rows) hedge), hle⟩

theorem assemble_hole_pipe_spec (from_ to_ edge rxt : U64)
    (hle : from_.val ≤ to_.val) (hspan : to_.val - from_.val ≤ 2 ^ 31) :
    ∃ p : U64, assemble.hole_pipe from_ to_ edge rxt = ok p ∧
      p.val ≤ 2 * (to_.val - from_.val) := by
  obtain ⟨m1, hm1, hm1v⟩ := TcpEffect.max64_exists from_ edge
  obtain ⟨live, hlive, hlivev⟩ := ok_of_spec (sub0_spec to_ m1)
  obtain ⟨m2, hm2, hm2v⟩ := TcpEffect.min64_exists to_ rxt
  obtain ⟨ag, hag, hagv⟩ := ok_of_spec (sub0_spec m2 from_)
  obtain ⟨p, hp, hpv⟩ := ok_of_spec
    (UScalar.add_spec (x := live) (y := ag) (by rw [u64_scalar_max_val]; omega))
  exact ⟨p, (TcpEffect.hole_pipe_effect from_ to_ edge rxt p).mpr (.mk hm1 hlive hm2 hag hp), by omega⟩

theorem assemble_pipe_spec {E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lw : PoolProofs.Lawful eR eM) (r : assemble.Runs E) (una max_ edge rxt : U64)
    (hinv : RunsInv lw r una.val max_.val)
    (hle : una.val ≤ max_.val)
    (hspan : max_.val - una.val ≤ 2 ^ 31) :
    ∃ p : U64, assemble.Runs.pipe eR eM r una max_ edge rxt = ok p ∧
      p.val ≤ 2 * (max_.val - una.val) := by
  set rows := lw.view r.rows
  have storageBound : rows.length ≤ Usize.max := Slice.length_ineq rows
  have hok : SliceRunsOk rows.val r.len.val una.val max_.val := runsInv_to_sliceRunsOk hinv
  have hrl : rows.val.length = rows.length := rfl
  have h1s : (1#usize).val = 1 := rfl
  have h0s : (0#usize).val = 0 := rfl
  have h0u : (0#u64).val = 0 := rfl
  have hloop : ∀ (fuel : Nat) (i : Usize) (pipe from_ : U64),
      i.val ≤ r.len.val → r.len.val - i.val ≤ fuel →
      una.val ≤ from_.val → from_.val ≤ max_.val →
      (∀ (hi : i.val < r.len.val), from_.val ≤ (rows.val[i.val]'(Nat.lt_of_lt_of_le hi hok.le_len)).start.val) →
      pipe.val ≤ 2 * (from_.val - una.val) →
      ∃ p f : U64, TcpEffect.PipeLoopRun rows r.len edge rxt i (pipe, from_) (p, f) ∧
        una.val ≤ f.val ∧ f.val ≤ max_.val ∧ p.val ≤ 2 * (f.val - una.val) := by
    intro fuel
    induction fuel with
    | zero =>
      intro i pipe from_ hi_le hfuel huf hfm _ hple
      exact ⟨pipe, from_, .done (by omega), huf, hfm, hple⟩
    | succ fuel ih =>
      intro i pipe from_ hi_le hfuel huf hfm hnext hple
      by_cases hlt : i.val < r.len.val
      · obtain ⟨run, hrun, hrunv⟩ := ok_of_spec (Slice.index_usize_spec rows i (by have := hok.le_len; omega))
        have hrb := hok.bounds i.val hlt
        rw [← hrunv] at hrb
        have hfr_le : from_.val ≤ run.start.val := by
          have := hnext hlt; rwa [← hrunv] at this
        obtain ⟨hp1, hhp1, hhp1v⟩ := assemble_hole_pipe_spec from_ run.start edge rxt hfr_le (by omega)
        obtain ⟨pipe1, hpipe1, hpipe1v⟩ := ok_of_spec
          (UScalar.add_spec (x := pipe) (y := hp1) (by rw [u64_scalar_max_val]; omega))
        obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec
          (UScalar.add_spec (x := i) (y := 1#usize) (by rw [usize_max_eq]; have := hok.le_len; omega))
        have hnext' : ∀ (hi1_lt : i1.val < r.len.val),
            run.«end».val ≤ (rows.val[i1.val]'(Nat.lt_of_lt_of_le hi1_lt hok.le_len)).start.val := by
          intro hi1_lt
          have hap := hok.apart i.val (by omega)
          rw [← hrunv] at hap
          have hidx : i1.val = i.val + 1 := by omega
          have heq_el : rows.val[i1.val]'(Nat.lt_of_lt_of_le hi1_lt hok.le_len) =
              rows.val[i.val + 1]'(Nat.lt_of_lt_of_le (by omega) hok.le_len) := by
            congr 1
          rw [heq_el]; omega
        obtain ⟨p, f, hrest, h1, h2, h3⟩ :=
          ih i1 pipe1 run.«end» (by omega) (by omega) (by omega) hrb.2.2 hnext' (by omega)
        exact ⟨p, f, .step hlt (.mk hrun hhp1 hpipe1) hi1 hrest, h1, h2, h3⟩
      · exact ⟨pipe, from_, .done hlt, huf, hfm, hple⟩
  obtain ⟨p0, f0, hlp, hf_ge, hf_le, hp0_le⟩ :=
    hloop r.len.val 0#usize 0#u64 una (by omega) (by omega) (Nat.le_refl _) hle
      (fun h0 => (hok.bounds 0 h0).1) (by omega)
  obtain ⟨tail, htail, htailv⟩ := assemble_hole_pipe_spec f0 max_ edge rxt hf_le (by omega)
  obtain ⟨p, hp, hpv⟩ := ok_of_spec
    (UScalar.add_spec (x := p0) (y := tail) (by rw [u64_scalar_max_val]; omega))
  have hpipe := (TcpEffect.pipe_effect rows r.len una max_ edge rxt p).mpr (.mk hlp htail hp)
  exact ⟨p, (TcpEffect.runs_pipe_effect eR eM r una max_ edge rxt p).mpr (.mk (lw.as_ref r.rows) hpipe),
    by omega⟩

theorem assemble_first_hole_spec {E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lw : PoolProofs.Lawful eR eM) (r : assemble.Runs E) (from_ max_ : U64)
    (hlen : r.len.val ≤ (lw.view r.rows).length) :
    ∃ a b : U64, assemble.Runs.first_hole eR eM r from_ max_ = ok (a, b) := by
  set rows := lw.view r.rows
  have storageBound : rows.length ≤ Usize.max := Slice.length_ineq rows
  by_cases hge : from_ ≥ max_
  · have hf := (TcpEffect.first_hole_effect rows r.len from_ max_ (from_, from_)).mpr (.empty hge)
    exact ⟨from_, from_, (TcpEffect.runs_first_hole_effect eR eM r from_ max_ (from_, from_)).mpr
      (.mk (lw.as_ref r.rows) hf)⟩
  · have h1s : (1#usize).val = 1 := rfl
    have h0s : (0#usize).val = 0 := rfl
    have hloop : ∀ (fuel : Nat) (i : Usize) (cur : U64),
        i.val ≤ r.len.val → r.len.val - i.val ≤ fuel →
        ∃ a b : U64, TcpEffect.FirstHoleLoopRun rows r.len max_ (cur, i) (a, b) := by
      intro fuel
      induction fuel with
      | zero =>
        intro i cur hi_le hfuel
        have hge' : ¬ (i < r.len) := fun hlt => by have : i.val < r.len.val := hlt; omega
        exact ⟨cur, max_, .done (.past hge')⟩
      | succ fuel ih =>
        intro i cur hi_le hfuel
        by_cases hlt : i < r.len
        · have hltv : i.val < r.len.val := hlt
          obtain ⟨run, hrun, -⟩ := ok_of_spec (Slice.index_usize_spec rows i (by omega))
          by_cases h1 : run.«end» ≤ cur
          · obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec
              (UScalar.add_spec (x := i) (y := 1#usize) (by rw [usize_max_eq]; omega))
            obtain ⟨a, b, hrest⟩ := ih i1 cur (by omega) (by omega)
            exact ⟨a, b, .step (.skip hlt hrun h1 hi1) hrest⟩
          · by_cases h2 : run.start > cur
            · obtain ⟨m, hm, -⟩ := TcpEffect.min64_exists run.start max_
              exact ⟨cur, m, .done (.gap hlt hrun h1 h2 hm)⟩
            · by_cases h3 : run.«end» ≥ max_
              · exact ⟨max_, max_, .done (.covered hlt hrun h1 h2 h3)⟩
              · obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec
                  (UScalar.add_spec (x := i) (y := 1#usize) (by rw [usize_max_eq]; omega))
                obtain ⟨a, b, hrest⟩ := ih i1 run.«end» (by omega) (by omega)
                exact ⟨a, b, .step (.advance hlt hrun h1 h2 h3 hi1) hrest⟩
        · exact ⟨cur, max_, .done (.past hlt)⟩
    obtain ⟨a, b, hrun⟩ := hloop r.len.val 0#usize from_ (by omega) (by omega)
    have hf := (TcpEffect.first_hole_effect rows r.len from_ max_ (a, b)).mpr (.scan hge hrun)
    exact ⟨a, b, (TcpEffect.runs_first_hole_effect eR eM r from_ max_ (a, b)).mpr
      (.mk (lw.as_ref r.rows) hf)⟩

theorem congestion_sack_window_spec (c : congestion.Congestion) (flight pipe : U64) :
    ∃ c', congestion.sack_window c flight pipe = ok c' ∧
      c' = { c with cwnd := c'.cwnd } ∧
      (0 < c.cwnd.val → 0 < c.ssthresh.val → 0 < c'.cwnd.val) := by
  obtain ⟨diff, hdiff, hdiffv⟩ := ok_of_spec (sub0_spec flight pipe)
  set s1 := core.num.U64.saturating_add c.ssthresh diff
  have hs1v : s1.val = min (UScalar.max .U64) (c.ssthresh.val + diff.val) :=
    core.num.U64.saturating_add_val_eq c.ssthresh diff
  have hmax : UScalar.max .U64 = 2 ^ 64 - 1 := u64_scalar_max_val
  obtain ⟨cw, hcw, hcwv⟩ := TcpEffect.min64_exists c.cwnd s1
  exact ⟨{ c with cwnd := cw }, (TcpEffect.Congestion.sack_window_effect _ _ _ _).mpr ⟨diff, cw, hdiff, hcw, rfl⟩, rfl,
    fun hc hs => by
    rw [hcwv, hs1v, hmax]; exact Nat.lt_min.mpr ⟨hc, by omega⟩⟩

theorem arrive_sack_recovery_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwE : PoolProofs.Lawful eR eM) (c : conn.Conn B E)
    (hinv : SackBoardInv lwE c)
    (hle : c.incarnation.send.una.val ≤ c.incarnation.send.max.val)
    (hspan : c.incarnation.send.max.val - c.incarnation.send.una.val ≤ 2 ^ 31)
    (hmss : c.incarnation.congestion.mss.val ≤ 65535) :
    ∃ c', arrive.Conn.sack_recovery bR bM eR eM c = ok c' ∧
      c' = { c with
              incarnation.resend := c'.incarnation.resend,
              incarnation.congestion := c'.incarnation.congestion,
              incarnation.send_cold := c'.incarnation.send_cold } ∧
      c'.incarnation.congestion = { c.incarnation.congestion with cwnd := c'.incarnation.congestion.cwnd } ∧
      (0 < c.incarnation.congestion.cwnd.val → 0 < c.incarnation.congestion.ssthresh.val → 0 < c'.incarnation.congestion.cwnd.val) := by
  obtain ⟨edge, hedge, -⟩ := assemble_lost_edge_spec lwE c.sacked c.incarnation.congestion.mss
    c.incarnation.send.una.val c.incarnation.send.max.val (TcpLayerSackInv.runsInv_mono hinv (Nat.le_succ _) (Nat.le_refl _)) hmss hspan
  obtain ⟨pipe, hpipe, hpipe_le⟩ := assemble_pipe_spec lwE c.sacked c.incarnation.send.una c.incarnation.send.max
    edge c.incarnation.send_cold.rxt (TcpLayerSackInv.runsInv_mono hinv (Nat.le_succ _) (Nat.le_refl _)) hle hspan
  obtain ⟨fl, hfl, hflv⟩ := congestion_flight_spec c.incarnation.send.una c.incarnation.send.max
  obtain ⟨cg, hcg, hcgeq, hcg_pos⟩ := congestion_sack_window_spec c.incarnation.congestion fl pipe
  cases hr : c.incarnation.resend with
  | First =>
    exact ⟨_, (TcpEffect.sack_recovery_effect bR bM eR eM c _).mpr
      (.keep_first hedge hpipe hfl hcg hr), rfl, hcgeq, hcg_pos⟩
  | No | Lost =>
    have hnf : c.incarnation.resend ≠ conn.Resend.First := by rw [hr]; intro h; cases h
    by_cases hcap_ep : c.incarnation.send_cold.ep_seg_budget ≤ c.incarnation.send_cold.ep_seg_sent
    · exact ⟨_, (TcpEffect.sack_recovery_effect bR bM eR eM c _).mpr
        (.budget_exhausted hedge hpipe hfl hcg hnf hcap_ep), rfl, hcgeq, hcg_pos⟩
    · have hunder : c.incarnation.send_cold.ep_seg_sent < c.incarnation.send_cold.ep_seg_budget :=
        Nat.lt_of_not_le hcap_ep
      obtain ⟨pm, hpm, hpmv⟩ := ok_of_spec
        (UScalar.add_spec (x := pipe) (y := c.incarnation.congestion.mss) (by rw [u64_scalar_max_val]; omega))
      by_cases hlt : c.incarnation.congestion.ssthresh < pm
      · exact ⟨_, (TcpEffect.sack_recovery_effect bR bM eR eM c _).mpr
          (.window_full hedge hpipe hfl hcg hnf hunder hpm hlt), rfl, hcgeq, hcg_pos⟩
      · have hwithin : pm ≤ c.incarnation.congestion.ssthresh := Nat.le_of_not_lt hlt
        obtain ⟨m1, hm1, -⟩ := TcpEffect.max64_exists c.incarnation.send.una c.incarnation.send_cold.rxt
        obtain ⟨h0, h1, hfh⟩ := assemble_first_hole_spec lwE c.sacked m1 edge hinv.len_le
        by_cases hge : h1 ≤ h0
        · exact ⟨_, (TcpEffect.sack_recovery_effect bR bM eR eM c _).mpr
            (.no_hole hedge hpipe hfl hcg hnf hunder hpm hwithin hm1 hfh hge), rfl, hcgeq, hcg_pos⟩
        · have hhas : h0 < h1 := Nat.lt_of_not_le hge
          have hwithin_v : pm.val ≤ c.incarnation.congestion.ssthresh.val := hwithin
          have hpipe_le_sst : pipe.val ≤ c.incarnation.congestion.ssthresh.val := by omega
          obtain ⟨rm, hrm, -⟩ := ok_of_spec
            (UScalar.sub_spec (x := c.incarnation.congestion.ssthresh) (y := pipe) hpipe_le_sst)
          exact ⟨_, (TcpEffect.sack_recovery_effect bR bM eR eM c _).mpr
            (.resend_lost hedge hpipe hfl hcg hnf hunder hpm hwithin hm1 hfh hhas hrm), rfl, hcgeq, hcg_pos⟩

#print axioms conn_unsent_spec
#print axioms assemble_lost_edge_spec
#print axioms assemble_hole_pipe_spec
#print axioms assemble_pipe_spec
#print axioms assemble_first_hole_spec
#print axioms congestion_sack_window_spec
#print axioms arrive_sack_recovery_spec

end TcpLayerTopDataFast
