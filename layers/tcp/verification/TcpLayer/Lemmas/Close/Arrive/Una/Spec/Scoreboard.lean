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
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Totals
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Sack.Inv.RunsAddAtInv
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Seq.Max64
import TcpLayer.Effect.Assemble.PruneBelow
import TcpLayer.Effect.Assemble.Remove
import TcpLayer.Effect.Assemble.RunsPruneBelow
import TcpLayer.Effect.Assemble.LostEdge
import TcpLayer.Effect.Assemble.RunsLostEdge
import TcpLayer.Effect.Assemble.HolePipe
import TcpLayer.Effect.Assemble.Pipe
import TcpLayer.Effect.Assemble.RunsPipe
import TcpLayer.Effect.Arrive.EnterSackRecovery

/-! # TcpLayerTopCloseArriveUnaSpec: SACK scoreboard total specs (prune_below, lost_edge, pipe, first_hole, begin_data) -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopInv TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec
open TcpLayerTopCloseArriveSyncSpec TcpLayerTopCloseArriveAckSpec
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveUnaSpec

section Helpers

/-! ## 2. SACK scoreboard total specs (`prune_below`, `lost_edge`, `pipe`, `first_hole`) -/

theorem runs_prune_below_total {E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwE : PoolProofs.Lawful eR eM) (r : assemble.Runs E) (ack : U64) (lo hi : Nat)
    (hinv : TcpLayerSackInv.RunsInv lwE r lo hi) (hle : lo ≤ ack.val + 1) (_hhi : ack.val ≤ hi) :
    ∃ r', assemble.Runs.prune_below eR eM r ack = ok r' ∧
      TcpLayerSackInv.RunsInv lwE r' (ack.val + 1) hi ∧
      (lwE.view r'.rows).length = (lwE.view r.rows).length := by
  obtain ⟨back, hmut, _⟩ := lwE.as_mut r.rows
  have hlen : r.len.val ≤ (lwE.view r.rows).length := hinv.1
  have hmax := usize_max_ge_slice_len (lwE.view r.rows)
  have h1 : (1#usize).val = 1 := rfl
  have h0 : (0#usize).val = 0 := rfl
  have hloop : ∀ k (d : Usize) (c : U64), r.len.val - d.val = k → d.val ≤ r.len.val →
      ∃ drop cut, TcpEffect.PruneBelowLoopRun (lwE.view r.rows) r.len ack (d, c) (drop, cut) ∧
        drop.val ≤ r.len.val := by
    intro k
    induction k with
    | zero =>
      intro d c hk hd
      have hnot : ¬ (d < r.len) := by intro h; have : d.val < r.len.val := h; omega
      exact ⟨d, c, .done (.past hnot), hd⟩
    | succ k' ih =>
      intro d c hk hd
      have hlt : d < r.len := by scalar_tac
      obtain ⟨run, hrun, _⟩ := slice_index_total (lwE.view r.rows) d (by omega)
      by_cases hle' : run.start ≤ ack
      · obtain ⟨d1, hd1, hd1v⟩ := ok_of_spec (UScalar.add_spec (x := d) (y := 1#usize) (by omega))
        obtain ⟨drop, cut, hdrop, hdrople⟩ :=
          ih d1 (if run.«end» > ack then run.«end» else c) (by omega) (by omega)
        exact ⟨drop, cut, .step (.mk hlt hrun hle' hd1) hdrop, hdrople⟩
      · exact ⟨d, c, .done (.above hlt hrun hle'), hd⟩
  obtain ⟨drop, cut, hdrop, hdrople⟩ := hloop r.len.val 0#usize 0#u64 (by omega) (Nat.zero_le _)
  have hrem : ∃ left s1, assemble.remove (lwE.view r.rows) r.len 0#usize drop = ok (left, s1) ∧
      left.val ≤ s1.length ∧ s1.length = (lwE.view r.rows).length := by
    by_cases hd0 : drop = 0#usize
    · exact ⟨r.len, lwE.view r.rows,
        (TcpEffect.remove_effect (lwE.view r.rows) r.len 0#usize drop (r.len, lwE.view r.rows)).mpr
          (.zero hd0), hlen, rfl⟩
    · have hdpos : 0 < drop.val := by
        have : drop.val ≠ 0 := fun hv => hd0 (UScalar.eq_of_val_eq hv); omega
      obtain ⟨s1, hs1, hs1len⟩ := remove_shift_total r.len drop hdpos r.len.val (lwE.view r.rows) 0#usize
        (by omega) hlen (by omega)
      obtain ⟨left, hleft, hleftv⟩ := ok_of_spec (UScalar.sub_spec (x := r.len) (y := drop) hdrople)
      exact ⟨left, s1,
        (TcpEffect.remove_effect (lwE.view r.rows) r.len 0#usize drop (left, s1)).mpr
          (.shifted hd0 hs1 hleft), by omega, hs1len⟩
  obtain ⟨left, s1, hrem, hleft_le, hs1len⟩ := hrem
  have hpb : assemble.prune_below (lwE.view r.rows) r.len ack = ok ((left, cut), s1) :=
    (TcpEffect.prune_below_effect (lwE.view r.rows) r.len ack ((left, cut), s1)).mpr (.mk hdrop hrem)
  have hok : ∃ r', assemble.Runs.prune_below eR eM r ack = ok r' := by
    by_cases hgt : cut > r.dropped
    · exact ⟨_, (TcpEffect.runs_prune_below_effect eR eM r ack _).mpr (.raised hmut hpb hgt)⟩
    · exact ⟨_, (TcpEffect.runs_prune_below_effect eR eM r ack _).mpr (.kept hmut hpb hgt)⟩
  obtain ⟨r', hok⟩ := hok
  obtain ⟨hinv', hcap'⟩ := TcpLayerSackInv.runs_prune_below_inv_above lwE r r' ack lo hi hinv hok
  rw [Nat.max_eq_right hle] at hinv'
  exact ⟨r', hok, hinv', hcap'⟩

private theorem lost_edge_loop_total (rows : Slice assemble.Run) (len : Usize) (lo hi : Nat)
    (hok : TcpLayerSackInv.SliceRunsOk rows.val len.val lo hi)
    (hhi : hi ≤ seq.LIMIT.val) (mss dropped : U64) (hmss : mss.val ≤ 65535) :
    ∀ fuel (above_bytes above_runs : U64) (i : Usize),
      i.val ≤ fuel → i.val ≤ len.val →
      (∀ j (hj : j < len.val), j = i.val →
        above_bytes.val + (rows.val[j]'(Nat.lt_of_lt_of_le hj hok.le_len)).start.val ≤ hi) →
      (i.val = len.val → above_bytes.val = 0) → above_runs.val ≤ 2 →
      ∃ edge : U64, TcpEffect.LostEdgeLoopRun rows mss dropped (above_bytes, above_runs, i) edge ∧
        edge.val ≤ hi := by
  have h0u : (0#usize).val = 0 := rfl
  have h1u : (1#usize).val = 1 := rfl
  have h1_64 : (1#u64).val = 1 := rfl
  have h2_64 : (2#u64).val = 2 := rfl
  have h3_64 : (3#u64).val = 3 := rfl
  intro fuel
  induction fuel with
  | zero =>
    intro above_bytes above_runs i hfuel _ _ _ _
    have hi0 : ¬ (i > 0#usize) := fun h => by have : 0 < i.val := h; omega
    exact ⟨0#u64, .done (.none hi0), Nat.zero_le _⟩
  | succ k ih =>
    intro above_bytes above_runs i hfuel hile hab hab0 har
    by_cases hpos : i > 0#usize
    · have hpv : 0 < i.val := hpos
      obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (UScalar.sub_spec (x := i) (y := 1#usize) (by omega))
      have hi1_lt : i1.val < len.val := by omega
      have hlen_le : len.val ≤ rows.length := hok.le_len
      obtain ⟨run, hrun, hrun_eq⟩ := slice_index_total rows i1 (by omega)
      have hb := hok.bounds i1.val hi1_lt
      have hrun_lo : lo ≤ run.start.val := by simpa [hrun_eq] using hb.1
      have hrun_lt : run.start.val < run.«end».val := by simpa [hrun_eq] using hb.2.1
      have hrun_hi : run.«end».val ≤ hi := by simpa [hrun_eq] using hb.2.2
      have hlim : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
      have habEnd : above_bytes.val + run.«end».val ≤ hi := by
        by_cases hil : i.val < len.val
        · have hap := hok.apart i1.val (by omega)
          rw [← hrun_eq] at hap
          have hnext := hab (i1.val + 1) (by omega) (by omega)
          omega
        · have := hab0 (by omega)
          omega
      obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (UScalar.sub_spec (x := run.«end») (y := run.start) (by omega))
      obtain ⟨ab1, hab1, hab1v⟩ := ok_of_spec
        (UScalar.add_spec (x := above_bytes) (y := i2) (by rw [u64_max_eq]; omega))
      have runCount : ∃ ar1, TcpEffect.LostEdgeCount dropped above_runs run ar1 := by
        by_cases kept : run.start ≥ dropped
        · obtain ⟨ar1, added, _⟩ := ok_of_spec
            (UScalar.add_spec (x := above_runs) (y := 1#u64) (by rw [u64_max_eq]; omega))
          exact ⟨ar1, .counted kept added⟩
        · exact ⟨above_runs, .skipped kept⟩
      obtain ⟨ar1, hcount⟩ := runCount
      by_cases h3 : ar1 ≥ 3#u64
      · exact ⟨run.start, .done (.byRuns hpos hi1 hrun hi2 hab1 hcount h3), by omega⟩
      · have har1_le : ar1.val ≤ 2 := by
          have : ¬ (3 ≤ ar1.val) := h3; omega
        obtain ⟨i3, hi3, -⟩ := ok_of_spec
          (UScalar.mul_spec (x := 2#u64) (y := mss) (by rw [u64_max_eq, h2_64]; omega))
        by_cases hgt : (mss > 0#u64) ∧ (ab1 > i3)
        · exact ⟨run.start, .done (.byBytes hpos hi1 hrun hi2 hab1 hcount h3 hi3 hgt), by omega⟩
        · obtain ⟨edge, hedge, hed_le⟩ := ih ab1 ar1 i1 (by omega) (by omega)
            (fun j hj hji => by
              subst hji
              rw [← hrun_eq]
              omega)
            (fun _ => by omega) har1_le
          exact ⟨edge, .step (.mk hpos hi1 hrun hi2 hab1 hcount h3 hi3 hgt) hedge, hed_le⟩
    · exact ⟨0#u64, .done (.none hpos), Nat.zero_le _⟩

theorem runs_lost_edge_total {E : Type}
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lwE : PoolProofs.Lawful eR eM) (r : assemble.Runs E) (lo hi : Nat)
    (hinv : TcpLayerSackInv.RunsInv lwE r lo hi) (hhi : hi ≤ seq.LIMIT.val)
    (mss : U64) (hmss : mss.val ≤ 65535) :
    ∃ edge : U64, assemble.Runs.lost_edge eR eM r mss = ok edge ∧ edge.val ≤ hi := by
  obtain ⟨edge, hrun, hle⟩ := lost_edge_loop_total (lwE.view r.rows) r.len lo hi
    (TcpLayerSackInv.runsInv_to_sliceRunsOk hinv) hhi mss r.dropped hmss r.len.val 0#u64 0#u64 r.len
    (Nat.le_refl _) (Nat.le_refl _) (fun _ _ hji => by omega) (fun _ => rfl) (by decide)
  have hedge := (TcpEffect.lost_edge_effect (lwE.view r.rows) r.len mss r.dropped edge).mpr hrun
  exact ⟨edge, (TcpEffect.runs_lost_edge_effect eR eM r mss edge).mpr (.mk (lwE.as_ref r.rows) hedge), hle⟩

/-- Entering SACK recovery leaves the post-dup-step row alone when the native loss test stops. -/
theorem enter_sack_recovery_no_change {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row row1 : conn.Conn B E) (ece ended newSack : Bool) (edge : U64)
    (dupStep : TcpEffect.EnterSackDupStep iR iM eR eM row newSack row1)
    (edgeRun : assemble.Runs.lost_edge eR eM row.sacked row.incarnation.congestion.mss = ok edge)
    (stops : row.incarnation.congestion.recovery ≠ .None ∨
      row.incarnation.send.una.val - 1 < row.incarnation.congestion.recover.val ∨
      row.incarnation.send.max.val ≤ row.incarnation.send.una.val ∨
      (row1.incarnation.send_cold.sack_dups.val < 3 ∧ edge.val ≤ row.incarnation.send.una.val)) :
    arrive.Conn.enter_sack_recovery iR iM eR eM row ece ended newSack = ok row1 := by
  refine (TcpEffect.enter_sack_recovery_effect iR iM eR eM row ece ended newSack row1).mpr ?_
  by_cases hrec : row.incarnation.congestion.recovery = .None
  · obtain ⟨previous, previousRun, previousValue⟩ :=
      TcpLayerTopCloseArriveSyncSpec.seq_sub0_spec row.incarnation.send.una 1#u64
    by_cases hprev : previous < row.incarnation.congestion.recover
    · exact .beforeRecover hrec dupStep previousRun hprev
    · have hpast : row.incarnation.congestion.recover ≤ previous := Nat.le_of_not_lt hprev
      by_cases hempty : row.incarnation.send.max ≤ row.incarnation.send.una
      · have hrowEq : row1 = row := by
          cases dupStep with
          | bump_inc _ _ hlt => exact absurd hlt (not_lt.mpr hempty)
          | bump_cap _ _ hlt => exact absurd hlt (not_lt.mpr hempty)
          | keep _ => rfl
        rw [hrowEq]
        exact .noFlight hrec previousRun hpast hempty
      · have hflight : row.incarnation.send.una < row.incarnation.send.max :=
          Nat.lt_of_not_le hempty
        have hcond : row1.incarnation.send_cold.sack_dups < 3#u8 ∧
            edge ≤ row.incarnation.send.una := by
          rcases stops with other | before | noneLeft | atEdge
          · exact absurd hrec other
          · exact absurd (show previous.val < row.incarnation.congestion.recover.val by
              simpa [previousValue] using before) hprev
          · exact absurd noneLeft hempty
          · exact atEdge
        obtain ⟨_, _, hr1⟩ := dupStep.exists_shape
        have edgeRun1 : assemble.Runs.lost_edge eR eM row1.sacked row.incarnation.congestion.mss = ok edge := by
          rw [hr1]; exact edgeRun
        exact .noLostEdge hrec dupStep previousRun hpast hflight edgeRun1 hcond.1 hcond.2
  · have hrowEq : row1 = row := by
      cases dupStep with
      | bump_inc hnone => exact absurd hnone hrec
      | bump_cap hnone => exact absurd hnone hrec
      | keep _ => rfl
    rw [hrowEq]
    exact .inRecovery hrec

private theorem hole_pipe_total (fr to_ edge rxt : U64)
    (hle : fr.val ≤ to_.val) (hdiff : to_.val - fr.val ≤ seq.LIMIT.val) :
    ∃ h : U64, assemble.hole_pipe fr to_ edge rxt = ok h ∧ h.val ≤ 2 * (to_.val - fr.val) := by
  obtain ⟨m1, hm1, hm1v⟩ := TcpEffect.max64_exists fr edge
  obtain ⟨live, hlive, hlivev⟩ := seq_sub0_spec to_ m1
  obtain ⟨m2, hm2, hm2v⟩ := TcpEffect.min64_exists to_ rxt
  obtain ⟨again, hagain, hagainv⟩ := seq_sub0_spec m2 fr
  have hlim : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
  obtain ⟨sum, hsum, hsumv⟩ := ok_of_spec
    (UScalar.add_spec (x := live) (y := again) (by rw [u64_max_eq]; omega))
  exact ⟨sum, (TcpEffect.hole_pipe_effect fr to_ edge rxt sum).mpr
    (.mk hm1 hlive hm2 hagain hsum), by omega⟩

private theorem pipe_loop_total (rows : Slice assemble.Run) (len : Usize) (lo hi : Nat)
    (hok : TcpLayerSackInv.SliceRunsOk rows.val len.val lo hi)
    (_hlo_hi : lo ≤ hi) (hhi : hi ≤ seq.LIMIT.val) (edge rxt : U64) :
    ∀ fuel (pipe fr : U64) (i : Usize),
      len.val - i.val ≤ fuel → i.val ≤ len.val →
      lo ≤ fr.val → fr.val ≤ hi →
      (∀ h : i.val < len.val, fr.val ≤ (rows.val[i.val]'(Nat.lt_of_lt_of_le h hok.le_len)).start.val) →
      pipe.val ≤ 2 * (fr.val - lo) →
      ∃ p fr' : U64, TcpEffect.PipeLoopRun rows len edge rxt i (pipe, fr) (p, fr') ∧
        lo ≤ fr'.val ∧ fr'.val ≤ hi ∧ p.val ≤ 2 * (fr'.val - lo) := by
  intro fuel
  induction fuel with
  | zero =>
    intro pipe fr i hfuel hile hfr_lo hfr_hi _ hpipe
    exact ⟨pipe, fr, .done (by omega), hfr_lo, hfr_hi, hpipe⟩
  | succ k ih =>
    intro pipe fr i hfuel hile hfr_lo hfr_hi hfr_next hpipe
    by_cases hlt : i.val < len.val
    · have hlen_le : len.val ≤ rows.length := hok.le_len
      obtain ⟨run, hrun, hrun_eq⟩ := slice_index_total rows i (by omega)
      have hb := hok.bounds i.val hlt
      have hrun_lt : run.start.val < run.«end».val := by simpa [hrun_eq] using hb.2.1
      have hrun_hi : run.«end».val ≤ hi := by simpa [hrun_eq] using hb.2.2
      have hfr_le : fr.val ≤ run.start.val := by simpa [hrun_eq] using hfr_next hlt
      have hlim : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
      obtain ⟨hp, hhp, hhpv⟩ := hole_pipe_total fr run.start edge rxt hfr_le (by omega)
      obtain ⟨pipe1, hpipe1, hpipe1v⟩ := ok_of_spec
        (UScalar.add_spec (x := pipe) (y := hp) (by rw [u64_max_eq]; omega))
      have hmaxU := usize_max_ge_slice_len rows
      have h1u : (1#usize).val = 1 := rfl
      obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (UScalar.add_spec (x := i) (y := 1#usize) (by omega))
      have hnext' : ∀ h : i2.val < len.val,
          run.«end».val ≤ (rows.val[i2.val]'(Nat.lt_of_lt_of_le h hok.le_len)).start.val := by
        intro h
        have hlen_val : len.val ≤ rows.val.length := hok.le_len
        have hap := hok.apart i.val (by omega)
        have hidx : i.val + 1 = i2.val := by omega
        have hrun_end : run.«end».val = (rows.val[i.val]'(by omega)).«end».val := by simp [hrun_eq]
        have hnxt_eq : (rows.val[i.val + 1]'(by omega)).start.val =
            (rows.val[i2.val]'(Nat.lt_of_lt_of_le h hok.le_len)).start.val := by
          congr 1; simp [hidx]
        omega
      obtain ⟨p, fr', hrec, h1, h2, h3⟩ := ih pipe1 run.«end» i2 (by omega) (by omega)
        (by omega) hrun_hi hnext' (by omega)
      exact ⟨p, fr', .step hlt (.mk hrun hhp hpipe1) hi2 hrec, h1, h2, h3⟩
    · exact ⟨pipe, fr, .done hlt, hfr_lo, hfr_hi, hpipe⟩

theorem runs_pipe_total {E : Type}
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lwE : PoolProofs.Lawful eR eM) (r : assemble.Runs E) (una max edge rxt : U64)
    (hinv : TcpLayerSackInv.RunsInv lwE r una.val max.val)
    (hle : una.val ≤ max.val) (hmax : max.val ≤ seq.LIMIT.val) :
    ∃ pipe : U64, assemble.Runs.pipe eR eM r una max edge rxt = ok pipe ∧
      pipe.val ≤ 2 * (max.val - una.val) := by
  have hok := TcpLayerSackInv.runsInv_to_sliceRunsOk hinv
  have h0_64 : (0#u64).val = 0 := rfl
  have h0u : (0#usize).val = 0 := rfl
  obtain ⟨p, fr', hloop, hfr_lo, hfr_hi, hp_le⟩ :=
    pipe_loop_total (lwE.view r.rows) r.len una.val max.val hok hle hmax edge rxt
      r.len.val 0#u64 una 0#usize (by omega) (Nat.zero_le _) (Nat.le_refl _) hle
      (fun h => (hok.bounds 0 h).1) (by omega)
  have hlim : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
  obtain ⟨hp, hhp, hhpv⟩ := hole_pipe_total fr' max edge rxt hfr_hi (by omega)
  obtain ⟨tot, htot, htotv⟩ := ok_of_spec
    (UScalar.add_spec (x := p) (y := hp) (by rw [u64_max_eq]; omega))
  have hpipe := (TcpEffect.pipe_effect (lwE.view r.rows) r.len una max edge rxt tot).mpr
    (.mk hloop hhp htot)
  exact ⟨tot, (TcpEffect.runs_pipe_effect eR eM r una max edge rxt tot).mpr
    (.mk (lwE.as_ref r.rows) hpipe), by omega⟩

theorem begin_data_total (t : fictionet_core.rtt.Tcp)
    (hbound : (RttProofs.tcp t).Bounded) :
    ∃ t' : fictionet_core.rtt.Tcp, fictionet_core.rtt.Tcp.begin_data t = ok t' ∧
      (RttProofs.tcp t').Bounded := by
  obtain ⟨t', ht', heq⟩ := ok_of_spec (RttProofs.tcp_begin_data_spec t)
  refine ⟨t', ht', ?_⟩
  rw [heq]
  exact RttSpec.FiniteTcp.beginData_bounded (RttProofs.tcp t) hbound

end Helpers

#print axioms TcpLayerTopCloseArriveUnaSpec.runs_prune_below_total

end TcpLayerTopCloseArriveUnaSpec
