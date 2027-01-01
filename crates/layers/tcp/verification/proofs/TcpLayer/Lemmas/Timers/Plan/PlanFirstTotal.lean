import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.Progress
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Scoreboard
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Plan.SendablePickTotal
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Seq.Max64
import TcpLayer.Effect.Assemble.LostEdge
import TcpLayer.Effect.Assemble.RunsLostEdge
import TcpLayer.Effect.Tcp.PullReport
import TcpLayer.Effect.Tcp.PullReportLoop
import TcpLayer.Effect.Output.DataMssCold
import TcpLayer.Effect.Output.NextMss
import TcpLayer.Effect.Output.InitialSegmentsSent
import TcpLayer.Effect.Congestion.InitialWindowSegments
import TcpLayer.Effect.Output.DataMss
import TcpLayer.Effect.Output.LimitedTransmitRoom
import TcpLayer.Effect.Output.PlanLimitedTransmit
import TcpLayer.Effect.Output.PlanFirst
import TcpLayer.Effect.Output.PlanLost

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerStepClock (stepped effNow step_clock_eq effNow_val stepped_clock)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec sub0_val)
open TcpLayerTopTimersTickRow (seq_sub0_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersPlan

section PlanTotal

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

theorem data_mss_cold_total (row : conn.Conn B E) :
    ∃ m, output.Conn.data_mss_cold iR iM eR eM row = ok m ∧ m.val ≤ row.incarnation.agreed.send_mss.val := by
  by_cases hz : TcpEffect.sackBlocksCapNat row true = 0
  · exact ⟨row.incarnation.agreed.send_mss,
      TcpEffect.data_mss_cold_of_run iR iM eR eM (.no_blocks hz), le_refl _⟩
  · have hk4 := TcpEffect.sackBlocksCapNat_le4 row true
    let k := TcpEffect.sackBlocksCapNat row true
    have hlt_u64 : (match row.incarnation.agreed.stamps with | .On => 8 * k | .Off => 4 + 8 * k) <
        2 ^ UScalarTy.U64.numBits := by
      cases row.incarnation.agreed.stamps <;> (simp only [UScalarTy.numBits]; omega)
    let extra : U64 := UScalar.ofNatCore
      (match row.incarnation.agreed.stamps with | .On => 8 * k | .Off => 4 + 8 * k) hlt_u64
    have hex : extra.val = match row.incarnation.agreed.stamps with
        | .On => 8 * k
        | .Off => 4 + 8 * k := UScalar.ofNatCore_val_eq _
    obtain ⟨m, hm, hmv⟩ := sub0_exists row.incarnation.agreed.send_mss extra
    exact ⟨m, TcpEffect.data_mss_cold_of_run iR iM eR eM (.with_blocks hz hex hm), by omega⟩

/-- `Conn::next_mss` answers for a board whose rows are counted right. -/
theorem next_mss_total (lwE : PoolProofs.Lawful eR eM) (row : conn.Conn B E)
    (counted : row.sacked.len.val ≤ (lwE.view row.sacked.rows).length) :
    ∃ mss, output.Conn.next_mss iR iM eR eM row = ok mss := by
  obtain ⟨mss, cold, -⟩ := data_mss_cold_total iR iM eR eM row
  obtain ⟨start, holeEnd, hole, -⟩ := first_hole_total eR eM lwE row.sacked row.incarnation.send.next
    row.incarnation.send.max counted
  by_cases ahead : holeEnd < row.incarnation.send.max
  · obtain ⟨room, left, -⟩ := sub0_exists holeEnd row.incarnation.send.next
    exact ⟨_, (TcpEffect.next_mss_effect iR iM eR eM row _).mpr (.cut cold hole ahead left)⟩
  · exact ⟨_, (TcpEffect.next_mss_effect iR iM eR eM row _).mpr (.whole cold hole ahead)⟩

theorem data_mss_total (row : conn.Conn B E) :
    ∃ m, output.Conn.data_mss iR iM eR eM row = ok m ∧ m.val ≤ row.incarnation.agreed.send_mss.val := by
  by_cases hc : (row.incarnation.cold_mask &&& conn.COLD_TX) = 0#u8
  · exact ⟨row.incarnation.agreed.send_mss, TcpEffect.data_mss_hot iR iM eR eM row hc, le_refl _⟩
  · rw [TcpEffect.data_mss_cold_eq iR iM eR eM row hc]
    exact data_mss_cold_total iR iM eR eM row

theorem lost_edge_total (lwE : PoolProofs.Lawful eR eM) (row : conn.Conn B E)
    (hsack : TcpLayerSackInv.SackBoardInv lwE row)
    (hmss : row.incarnation.congestion.mss.val ≤ 65535)
    (hspan : row.incarnation.send.max.val - row.incarnation.send.una.val ≤ 1073741826) :
    ∃ e, assemble.Runs.lost_edge eR eM row.sacked row.incarnation.congestion.mss = ok e ∧
      e.val ≤ row.incarnation.send.max.val := by
  have hok := TcpLayerSackInv.runsInv_to_sliceRunsOk (TcpLayerSackInv.SackBoardInv.runs hsack)
  obtain ⟨e, hrun, hle⟩ := lost_edge_loop_run_total (lwE.view row.sacked.rows) row.sacked.len
    row.incarnation.congestion.mss row.sacked.dropped row.incarnation.send.una.val
    row.incarnation.send.max.val hok hmss hspan row.sacked.len.val 0#u64 0#u64 row.sacked.len
    (le_refl _) (le_refl _) (fun _ _ hji => by omega) (fun _ => rfl) (by decide)
  have hedge := (TcpEffect.lost_edge_effect (lwE.view row.sacked.rows) row.sacked.len
    row.incarnation.congestion.mss row.sacked.dropped e).mpr hrun
  exact ⟨e, (TcpEffect.runs_lost_edge_effect eR eM row.sacked row.incarnation.congestion.mss e).mpr
    (.mk (lwE.as_ref row.sacked.rows) hedge), hle⟩

/-- `Conn::limited_transmit_room` answers for a well-formed board. -/
theorem limited_transmit_room_total (lwE : PoolProofs.Lawful eR eM) (row : conn.Conn B E)
    (hsack : TcpLayerSackInv.SackBoardInv lwE row)
    (hmss : row.incarnation.congestion.mss.val ≤ 65535)
    (hmax_lt : row.incarnation.send.max.val < seq.LIMIT.val)
    (huna_le : row.incarnation.send.una.val ≤ row.incarnation.send.max.val)
    (hspan : row.incarnation.send.max.val - row.incarnation.send.una.val ≤ 1073741826) :
    ∃ room, output.Conn.limited_transmit_room iR iM eR eM row = ok room := by
  cases sack : row.incarnation.agreed.sack with
  | Off => exact ⟨_, (TcpEffect.limited_transmit_room_effect iR iM eR eM row _).mpr (.no_sack sack)⟩
  | On =>
    obtain ⟨edge, edgeRun, -⟩ := lost_edge_total eR eM lwE row hsack hmss hspan
    obtain ⟨pipe, pipeRun, -⟩ := TcpLayerTopCloseArriveUnaSpec.runs_pipe_total eR eM lwE row.sacked
      row.incarnation.send.una row.incarnation.send.max edge row.incarnation.send.una hsack.runs huna_le
      (Nat.le_of_lt hmax_lt)
    obtain ⟨room, roomRun, -⟩ := sub0_exists row.incarnation.congestion.cwnd pipe
    exact ⟨_, (TcpEffect.limited_transmit_room_effect iR iM eR eM row _).mpr
      (.pipe sack edgeRun pipeRun roomRun)⟩

/-- Limited Transmit planning is total for a valid segment size. -/
theorem plan_limited_transmit_total (row : conn.Conn B E) (unsent : U64)
    (hiss : row.incarnation.send.iss.val < U64.max)
    (hroom : ∃ room, output.Conn.limited_transmit_room iR iM eR eM row = ok room)
    (hmss : row.incarnation.congestion.mss.val ≤ 65535) :
    ∃ p, output.Conn.plan_limited_transmit iR iM eR eM row unsent = ok p := by
  by_cases hcred : row.incarnation.send_cold.limited_credit = 0#u8
  · exact ⟨none, TcpEffect.plan_limited_transmit_of_run iR iM eR eM (.no_credit hcred)⟩
  · obtain ⟨outOctets, hflight, _⟩ := sub0_exists row.incarnation.send.max row.incarnation.send.una
    have hcntEx : ∃ counted, output.Conn.initial_segments_sent iR iM eR eM row = ok counted := by
      rw [TcpEffect.initial_segments_sent_eq]
      have hseg : ∃ s, (if TcpEffect.sendableSingleIwSeg row then ok 1#u64
          else congestion.initial_window_segments row.incarnation.congestion.mss) = ok s := by
        cases hs : TcpEffect.sendableSingleIwSeg row with
        | true => exact ⟨1#u64, rfl⟩
        | false => exact ⟨_, TcpEffect.Congestion.initial_window_segments_eq _⟩
      obtain ⟨s, hs⟩ := hseg
      have hbound : row.incarnation.send.iss.val + (1#u64 : U64).val ≤ UScalar.max .U64 := by
        scalar_tac
      obtain ⟨iss1, hiss1, _⟩ := ok_of_spec (UScalar.add_spec hbound)
      exact ⟨TcpEffect.sendableIwCapGuard row iss1 s, by rw [hs, bind_ok, hiss1, bind_ok]⟩
    obtain ⟨counted, hcnt⟩ := hcntEx
    obtain ⟨pipeRoom, hpipe⟩ := hroom
    cases hskip : TcpEffect.planLimitedTransmitSkipped row outOctets counted pipeRoom with
    | true =>
      exact ⟨none, TcpEffect.plan_limited_transmit_of_run iR iM eR eM
        (.skipped hcred hflight hcnt hpipe hskip)⟩
    | false =>
      obtain ⟨mss, hm, _⟩ := data_mss_cold_total iR iM eR eM row
      obtain ⟨available, ha, _⟩ := TcpEffect.min64_exists unsent mss
      obtain ⟨room, hr⟩ := ts_byte_room_total iR iM eR eM row
      obtain ⟨text, ht, _⟩ := TcpEffect.min64_exists available room
      have hmul : (2#u64).val * row.incarnation.congestion.mss.val ≤ UScalar.max .U64 := by
        rw [uscalar_u64_max]
        change 2 * row.incarnation.congestion.mss.val ≤ 18446744073709551615
        omega
      obtain ⟨bonus, hb, _⟩ := ok_of_spec
        (UScalar.mul_spec (x := 2#u64) (y := row.incarnation.congestion.mss) hmul)
      obtain ⟨limit, hl, _⟩ := TcpEffect.min64_exists row.incarnation.send.window
        (core.num.U64.saturating_add row.incarnation.congestion.cwnd bonus)
      obtain ⟨left, hv, _⟩ := sub0_exists limit outOctets
      obtain ⟨queued, hq, _⟩ := TcpEffect.min64_exists unsent left
      cases hblk : (TcpEffect.planLimitedTransmitBlocked text left ||
        TcpEffect.planLimitedTransmitShortBlocked row unsent mss left queued outOctets) with
      | true =>
        exact ⟨none, TcpEffect.plan_limited_transmit_of_run iR iM eR eM
          (.blocked hcred hflight hcnt hpipe hskip hm ha hr ht hb hl hv hq hblk)⟩
      | false =>
        obtain ⟨hsize, hshort⟩ := Bool.or_eq_false_iff.mp hblk
        exact ⟨_, TcpEffect.plan_limited_transmit_of_run iR iM eR eM
          (.planned hcred hflight hcnt hpipe hskip hm ha hr ht hb hl hv hq hsize hshort)⟩

theorem plan_first_total_with_buffer_bound (lwE : PoolProofs.Lawful eR eM) (row : conn.Conn B E)
    (hsack : TcpLayerSackInv.SackBoardInv lwE row)
    (hmax_lt : row.incarnation.send.max.val < seq.LIMIT.val)
    (huna_le : row.incarnation.send.una.val ≤ row.incarnation.send.max.val) :
    ∃ p, output.Conn.plan_first iR iM eR eM row = ok p ∧
      (∀ plan, p = some plan → plan.text.val ≤ row.send_buffer.len.val) := by
  obtain ⟨u0, hu0, hu0v⟩ := unsent_total iR iM eR eM row
  obtain ⟨d0, hd0, _⟩ := data_mss_total iR iM eR eM row
  cases hprobe : TcpEffect.planFirstZeroWinProbe row u0 d0 with
  | true =>
    have hupos : 0 < u0.val := by
      unfold TcpEffect.planFirstZeroWinProbe at hprobe
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hprobe
      exact hprobe.1.2
    refine ⟨some { seq := row.incarnation.send.una, text := 1#u64, flags := arrive.ACK ||| arrive.PSH },
      TcpEffect.plan_first_of_run iR iM eR eM (.probe hu0 hd0 hprobe), fun plan same => ?_⟩
    obtain rfl := Option.some.inj same
    have hlen : u0.val ≤ row.send_buffer.len.val := by omega
    show (1#u64 : U64).val ≤ row.send_buffer.len.val
    have h1 : (1#u64 : U64).val = 1 := rfl
    omega
  | false =>
    obtain ⟨m0, hm0, hm0v⟩ := TcpEffect.min64_exists row.incarnation.send_cold.rxt row.incarnation.send.max
    obtain ⟨frm, hfrm, hfrmv⟩ := TcpEffect.max64_exists row.incarnation.send.una m0
    obtain ⟨hs, he, hhole, hhb⟩ := first_hole_total eR eM lwE row.sacked frm row.incarnation.send.max hsack.len_le
    have hsa : ∃ st av : U64,
        TcpEffect.PlanFirstSpan row hs he st av ∧
        st.val + av.val ≤ row.incarnation.send.max.val ∧ av.val ≤ row.send_buffer.len.val := by
      cases hc : TcpEffect.planFirstHasHole row hs he with
      | true =>
        have hlt : hs.val < he.val := by
          unfold TcpEffect.planFirstHasHole at hc
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.2
        have ⟨_, hhe_le⟩ := hhb hlt
        obtain ⟨i2, hi2, _⟩ := sub0_exists hs row.incarnation.send.una
        obtain ⟨held, hheld, heldVal⟩ := sub0_exists (UScalar.cast .U64 row.send_buffer.len) i2
        obtain ⟨i3, hi3, hi3v⟩ := ok_of_spec (UScalar.sub_spec (x := he) (y := hs) (by omega))
        have hi3v' : i3.val = he.val - hs.val := by simpa using hi3v.1
        obtain ⟨i4, hi4, hi4v⟩ := TcpEffect.min64_exists i3 held
        have castVal := Library.cast_usize_u64_val row.send_buffer.len
        exact ⟨hs, i4, .hole hc hi2 hheld hi3 hi4, by omega, by omega⟩
      | false =>
        obtain ⟨i1, hi1, hi1v⟩ := sub0_exists row.incarnation.send.max row.incarnation.send.una
        obtain ⟨i3, hi3, hi3v⟩ := TcpEffect.min64_exists i1 (UScalar.cast .U64 row.send_buffer.len)
        have castVal := Library.cast_usize_u64_val row.send_buffer.len
        exact ⟨row.incarnation.send.una, i3, .no_hole hc hi1 hi3, by omega, by omega⟩
    obtain ⟨st, av, hspan, hsum, avBound⟩ := hsa
    obtain ⟨room, hroom, _⟩ := sub0_exists (core.num.U64.saturating_add row.incarnation.send.una row.incarnation.send.window) st
    obtain ⟨txt, htxt, htxtv⟩ := TcpEffect.min64_exists av d0
    obtain ⟨txt', htxt', htxtv'⟩ := TcpEffect.min64_exists txt room
    have hlim := seq.LIMIT_val
    have hu64 := u64_max_val
    obtain ⟨p, hp, textEq⟩ := plan_again_total_with_text iR iM eR eM row st txt' (by omega)
    cases hdrop : TcpEffect.planFirstDropped row st p with
    | true =>
      exact ⟨none, TcpEffect.plan_first_of_run iR iM eR eM
        (.dropped hu0 hd0 hprobe hm0 hfrm hhole hspan hroom htxt htxt' hp hdrop),
        fun _ impossible => by cases impossible⟩
    | false =>
      exact ⟨some p, TcpEffect.plan_first_of_run iR iM eR eM
        (.planned hu0 hd0 hprobe hm0 hfrm hhole hspan hroom htxt htxt' hp hdrop),
        fun plan same => by
          obtain rfl := Option.some.inj same
          rw [textEq]
          omega⟩

theorem plan_first_total (lwE : PoolProofs.Lawful eR eM) (row : conn.Conn B E)
    (hsack : TcpLayerSackInv.SackBoardInv lwE row)
    (hmax_lt : row.incarnation.send.max.val < seq.LIMIT.val)
    (huna_le : row.incarnation.send.una.val ≤ row.incarnation.send.max.val) :
    ∃ p, output.Conn.plan_first iR iM eR eM row = ok p := by
  obtain ⟨p, run, _⟩ := plan_first_total_with_buffer_bound iR iM eR eM lwE row hsack hmax_lt huna_le
  exact ⟨p, run⟩

theorem plan_lost_total_with_buffer_bound (lwE : PoolProofs.Lawful eR eM) (row : conn.Conn B E)
    (hsack : TcpLayerSackInv.SackBoardInv lwE row)
    (hmss : row.incarnation.congestion.mss.val ≤ 65535)
    (hmax_lt : row.incarnation.send.max.val < seq.LIMIT.val)
    (hspan : row.incarnation.send.max.val - row.incarnation.send.una.val ≤ 1073741826) :
    ∃ o, output.Conn.plan_lost iR iM eR eM row = ok o ∧
      (∀ plan, o = some plan → plan.text.val ≤ row.send_buffer.len.val) := by
  obtain ⟨frm, hfrm, _⟩ := TcpEffect.max64_exists row.incarnation.send.una row.incarnation.send_cold.rxt
  obtain ⟨edge, hedge, hedgel⟩ := lost_edge_total eR eM lwE row hsack hmss hspan
  obtain ⟨hs, he, hhole, hhb⟩ := first_hole_total eR eM lwE row.sacked frm edge hsack.len_le
  by_cases hge : hs ≥ he
  · exact ⟨none, TcpEffect.plan_lost_of_run iR iM eR eM (.no_hole hfrm hedge hhole hge),
      fun _ impossible => by cases impossible⟩
  · have hlt : hs.val < he.val := by
      change ¬ he.val ≤ hs.val at hge; omega
    have ⟨_, hhe_le⟩ := hhb hlt
    obtain ⟨i1, hi1, _⟩ := sub0_exists hs row.incarnation.send.una
    obtain ⟨held, hheld, heldVal⟩ := sub0_exists (UScalar.cast .U64 row.send_buffer.len) i1
    obtain ⟨room, hroom, _⟩ := sub0_exists
      (core.num.U64.saturating_add row.incarnation.send.una row.incarnation.send.window) hs
    obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (UScalar.sub_spec (x := he) (y := hs) (by omega))
    have hi2v' : i2.val = he.val - hs.val := by simpa using hi2v.1
    obtain ⟨i3, hi3, hi3v⟩ := TcpEffect.min64_exists i2 held
    obtain ⟨dm, hdm, _⟩ := data_mss_total iR iM eR eM row
    obtain ⟨i6, hi6, hi6v⟩ := TcpEffect.min64_exists i3 dm
    obtain ⟨txt, htxt, htxtv⟩ := TcpEffect.min64_exists i6 room
    have hlim := seq.LIMIT_val
    have hm_u64 := uscalar_u64_max
    have hu64 := u64_max_val
    cases hblk : TcpEffect.planLostBlocked row hs txt with
    | true =>
      exact ⟨none, TcpEffect.plan_lost_of_run iR iM eR eM
        (.blocked hfrm hedge hhole hge hi1 hheld hroom hi2 hi3 hdm hi6 htxt hblk),
        fun _ impossible => by cases impossible⟩
    | false =>
      obtain ⟨p, hp, textEq⟩ := plan_again_total_with_text iR iM eR eM row hs txt (by omega)
      exact ⟨some p, TcpEffect.plan_lost_of_run iR iM eR eM
        (.planned hfrm hedge hhole hge hi1 hheld hroom hi2 hi3 hdm hi6 htxt hblk hp),
        fun plan same => by
          obtain rfl := Option.some.inj same
          have castVal := Library.cast_usize_u64_val row.send_buffer.len
          rw [textEq]
          omega⟩

theorem plan_lost_total (lwE : PoolProofs.Lawful eR eM) (row : conn.Conn B E)
    (hsack : TcpLayerSackInv.SackBoardInv lwE row)
    (hmss : row.incarnation.congestion.mss.val ≤ 65535)
    (hmax_lt : row.incarnation.send.max.val < seq.LIMIT.val)
    (hspan : row.incarnation.send.max.val - row.incarnation.send.una.val ≤ 1073741826) :
    ∃ o, output.Conn.plan_lost iR iM eR eM row = ok o := by
  obtain ⟨o, run, _⟩ := plan_lost_total_with_buffer_bound iR iM eR eM lwE row hsack hmss hmax_lt hspan
  exact ⟨o, run⟩

#print axioms plan_first_total_with_buffer_bound
#print axioms plan_lost_total_with_buffer_bound
end PlanTotal

section PullFacts

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

private theorem pull_report_loop_nothing_no_pending
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst) :
    ∀ (fuel : Nat) (t : Rw) (b : Bool) (count at_ : Usize) (t' : Rw) (b' : Bool),
      count.val - at_.val ≤ fuel →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t = ok count →
      (∀ (j : Usize) (row : conn.Conn Bf Rn), at_.val ≤ j.val → j.val < count.val →
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t j = ok (some row) →
        row.reports.pending = true → rowPendingReports row ≠ []) →
      Tcp.pull_report_loop mem t b count at_ = ok (.Nothing, t', b') →
      ∀ (j : Usize) (row : conn.Conn Bf Rn), at_.val ≤ j.val → j.val < count.val →
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t j = ok (some row) →
        row.reports.pending = false := by
  intro fuel
  induction fuel with
  | zero =>
    intro t b count at_ t' b' hfuel _ _ _ j row h1 h2 _
    omega
  | succ fuel ih =>
    intro t b count at_ t' b' hfuel hcnt hne hloop j row h1 h2 hrow
    rw [TcpEffect.Tcp.pull_report_loop_eq] at hloop
    have hlt : at_.val < count.val := by omega
    have hlt' : at_ < count := hlt
    simp only [hlt', ↓reduceIte] at hloop
    obtain ⟨o0, back0, hrow0, hmut0⟩ := hRows.1 t at_
    rw [hmut0, bind_ok] at hloop; simp only [uncurry_apply_pair] at hloop
    have hback_same : ∀ (t1 : Rw),
        (t1 = back0 o0) →
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t1 = ok count ∧
        ∀ k, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t1 k =
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t k := by
      intro t1 ht1
      subst ht1
      cases o0 with
      | none =>
        have hbn : back0 none = t := hRows.2.2.2 t at_ back0 hmut0
        rw [hbn]; exact ⟨hcnt, fun _ => rfl⟩
      | some r0 =>
        obtain ⟨hc1, hr1⟩ := hRows.2.1 t at_ r0 back0 hmut0 r0
        refine ⟨by rw [hc1]; exact hcnt, fun k => ?_⟩
        rw [hr1 k]; split
        · rename_i heq; subst heq; exact hrow0.symm
        · rfl
    cases o0 with
    | none =>
      obtain ⟨at1, hat1, hloop⟩ := bind_ok_inv hloop
      have hat1v : at1.val = at_.val + 1 := add_ok at_ 1#usize at1 hat1
      obtain ⟨hc1, hr1⟩ := hback_same (back0 none) rfl
      by_cases hj : j.val = at_.val
      · have hjeq : j = at_ := UScalar.eq_of_val_eq hj
        subst hjeq; rw [hrow0] at hrow; cases ok_inj hrow
      · exact ih (back0 none) b count at1 t' b' (by omega) hc1
          (fun k r hk1 hk2 hrk => hne k r (by omega) hk2 (by rw [← hr1 k]; exact hrk))
          hloop j row (by omega) h2 (by rw [hr1 j]; exact hrow)
    | some r0 =>
      cases hp0 : r0.reports.pending with
      | true =>
        simp only [hp0, ↓reduceIte] at hloop
        obtain ⟨⟨o1, c⟩, htake, hloop⟩ := bind_ok_inv hloop; simp only [uncurry_apply_pair] at hloop
        cases o1 with
        | none =>
          exact False.elim (take_report_some_of_pending _ _ _ _ r0 c hp0
            (hne at_ r0 (le_refl _) hlt hrow0 hp0) htake)
        | some rep =>
          obtain ⟨tr, _, hloop⟩ := bind_ok_inv hloop
          cases (Prod.mk.inj (ok_inj hloop)).1
      | false =>
        simp only [hp0, Bool.false_eq_true, ↓reduceIte] at hloop
        obtain ⟨at1, hat1, hloop⟩ := bind_ok_inv hloop
        have hat1v : at1.val = at_.val + 1 := add_ok at_ 1#usize at1 hat1
        obtain ⟨hc1, hr1⟩ := hback_same (back0 (some r0)) rfl
        by_cases hj : j.val = at_.val
        · have hjeq : j = at_ := UScalar.eq_of_val_eq hj
          subst hjeq; rw [hrow0] at hrow
          have := Option.some.inj (ok_inj hrow)
          subst this; exact hp0
        · exact ih (back0 (some r0)) b count at1 t' b' (by omega) hc1
            (fun k r hk1 hk2 hrk => hne k r (by omega) hk2 (by rw [← hr1 k]; exact hrk))
            hloop j row (by omega) h2 (by rw [hr1 j]; exact hrow)

/-- If `Takes.pull s now = ok (.Nothing, s')` under `HostQueueInv`, then every slot
in `s` has `row.reports.pending = false`. -/
theorem pull_nothing_no_pending {laws : TcpStorageLaws mem} {s s' : Tcp M Bf Rn Rw Ow}
    {l : List (CallsEv Msg)} {now : U64}
    (hQ : HostQueueInv mem laws s l)
    (hpull : (tcpTakes mem).pull s now = ok (.Nothing, s')) :
    ∀ i row, SlotSome mem s i row → row.reports.pending = false := by
  change Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32LeadingSendRefusalTuple.pull mem s now = ok (.Nothing, s') at hpull
  rw [TcpLayerTopClosePull.takes_pull_spec] at hpull
  cases hro : s.reports_owed with
  | false =>
    exact hQ.reports_owed_sound hro
  | true =>
    rw [ite_eq_left hro] at hpull
    change Tcp.pull_report mem (stepped s now) = _ at hpull
    rw [TcpEffect.Tcp.pull_report_eq] at hpull
    have hrs : (stepped s now).rows = s.rows := by unfold stepped; split <;> rfl
    rw [hrs] at hpull
    obtain ⟨count, hcnt, hpull⟩ := bind_ok_inv hpull
    obtain ⟨⟨p1, t', b'⟩, hloop, hpull⟩ := bind_ok_inv hpull
    simp only [uncurry_apply_pair] at hpull
    have hp1 : p1 = .Nothing := (Prod.mk.inj (ok_inj hpull)).1
    subst hp1
    obtain ⟨prs, _, _, hpend, _⟩ := hQ.pending_reports_match
    intro i row hslot
    obtain ⟨n, hn, hilt, hrow⟩ := hslot
    rw [hcnt] at hn; obtain rfl := ok_inj hn
    exact pull_report_loop_nothing_no_pending mem laws.rows count.val s.rows
      (stepped s now).reports_owed count 0#usize t' b' (by simp) hcnt
      (fun j r _ hjlt hrj hpendj => (hpend j r ⟨count, hcnt, hjlt, hrj⟩).mp hpendj)
      hloop i row (Nat.zero_le _) hilt hrow

end PullFacts
end TcpLayerTopTimersPlan
