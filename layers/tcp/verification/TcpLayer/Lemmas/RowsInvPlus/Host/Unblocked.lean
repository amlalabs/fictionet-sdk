import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import Endpoints
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Close.Log
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Row.Iw.Count
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.Frame.Frame
import TcpLayer.Lemmas.Row.Reads.Frame.OfStates
import TcpLayer.Lemmas.Row.Reads.Log
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.DeferredOriginRowInv
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Recovery.FastGate
import TcpLayer.Lemmas.Row.Recovery.R1.Log
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.RowsInvPlus.Host.Common
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Deferred.UnblockedStep
import TcpLayer.Lemmas.Timers.Deferred.WalkRowColdMaskSound
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer

/-! # TcpLayerTopRowsInvPlusHost: unblocked, release and refused -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowsInvPlusHost

/-! ## Section 2: `unblocked`, `release`, `refused` -/

section UnblockedReleaseRefused

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

theorem lastRecords_with_owes_cold_reports {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM} {row : conn.Conn Bf Rn} {L : List (Inc Msg)}
    (o : Bool) (c : U8) (rep : conn.Reports) (h : LastRecords lwE row L)
    (limited : (row.cold_mask.val &&& conn.COLD_LIMITED.val) ≠ 0 →
      (c.val &&& conn.COLD_LIMITED.val) ≠ 0)
    (iw : (c.val &&& conn.COLD_IW.val) = (row.cold_mask.val &&& conn.COLD_IW.val)) :
    LastRecords lwE { row with owes := o, incarnation.cold_mask := c, reports := rep } L :=
  ⟨fun inc hlast =>
    let ⟨h1, h2, h3, h4⟩ := h.last inc hlast
    ⟨{ h1 with
          deferred_origin := fun f => { h1.deferred_origin f with },
          flight_cover := TcpLayerTopRowRecovery.flightCover_of_same h1.flight_cover id rfl rfl rfl
            ⟨[], (List.append_nil _).symm⟩
          fast_gate := h1.fast_gate.of_same id Iff.rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
            (fun _ _ he => ⟨he, id⟩) limited
          dup_idle := h1.dup_idle
          go_back := h1.go_back
          go_back_pending := h1.go_back_pending
          resent_sync := h1.resent_sync.of_same id rfl rfl rfl rfl rfl (fun _ => rfl) (fun _ => rfl)
          iw_count := h1.iw_count.of_same id rfl rfl rfl rfl rfl iw rfl rfl rfl rfl
            (TcpLayerTopRowIwCount.IwLogKept.rfl inc)
          r1 := h1.r1.of_same },
      -- `owes`, the cold mask and the reports are read by no row read.
      TcpLayerTopRowReads.RowReads.frame h2 [] (by parts_same) [] (by xparts_same)
        TcpLayerTopRowReads.RObs.all (TcpLayerTopRowReads.RObs.kept_of_eq rfl _)
        TcpLayerTopRowReads.allStates (TcpLayerTopRowReads.mem_allStates _) (by reads_rest),
      { h3 with }, { h4 with }⟩,
   SavedEst.of_kept h.saved (ReopenKept.of_same rfl rfl)⟩

private theorem lastRecords_walkRow {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM} {b : Bool} {row : conn.Conn Bf Rn} {L : List (Inc Msg)}
    (h : LastRecords lwE row L) :
    LastRecords lwE (TcpLayerTopTimersDeferred.walkRow b row) L := by
  have hlim := TcpLayerTopTimersDeferred.walkRow_limited b row
  have hiw := TcpLayerTopTimersDeferred.walkRow_iw b row
  obtain ⟨o, c, heq⟩ := TcpLayerTopTimersDeferred.walkRow_eq b row
  rw [heq] at hlim hiw ⊢
  exact lastRecords_with_owes_cold_reports o c row.reports h (fun h0 => by rw [← hlim] at h0; exact h0)
    (by rw [← hiw])

private theorem clear_deferred_plus_at {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {cs : Nat → List (Inc Msg)}
    (rel : TcpTopRel mem laws config key s l h)
    (witness : RowsWitnessAt mem laws config key s l cs)
    (hcd : Tcp.clear_deferred mem s = ok s') :
    RowsWitnessAt mem laws config key s' l cs := by
  obtain ⟨hR, ⟨hRows, hRec⟩, hNB, hDue⟩ := witness
  obtain ⟨t', hcd_eq, hcnt', hiff⟩ :=
    TcpLayerTopTimersDeferred.clear_deferred_spec mem laws.rows s (fun _ =>
      let ⟨n, hn, _⟩ := hRows.count_ok; ⟨n, hn⟩)
  rw [hcd_eq] at hcd
  obtain rfl := ok_inj hcd
  let b : Bool := (s.deferred_mask &&& DEFERRED_ROWS) != 0#u8
  have hslot_back : ∀ i row', SlotSome mem (TcpLayerTopTimersDeferred.cleared s t') i row' →
      ∃ row, SlotSome mem s i row ∧ row' = TcpLayerTopTimersDeferred.walkRow b row :=
    fun i row' hs' => (hiff i row').1 hs'
  have hact_back : ∀ i row' inc,
      ActiveRowInc mem laws (TcpLayerTopTimersDeferred.cleared s t') cs l i row' inc →
      ∃ row, row' = TcpLayerTopTimersDeferred.walkRow b row ∧ ActiveRowInc mem laws s cs l i row inc := by
    intro i row' inc ⟨hs', hst', hlast', hm'⟩
    obtain ⟨row, hs, rfl⟩ := hslot_back i row' hs'
    rw [TcpLayerTopTimersDeferred.walkRow_id] at hlast' hm'
    refine ⟨row, rfl, hs, by rwa [TcpLayerTopTimersDeferred.walkRow_state] at hst', hlast',
      (TcpLayerTopTimersDeferred.rmi_walk (laws := laws) row inc).1 hm'⟩
  have howns_fwd : ∀ nm inc, ActiveRowOwns mem laws s l nm inc →
      ActiveRowOwns mem laws (TcpLayerTopTimersDeferred.cleared s t') l nm inc := by
    intro nm inc ⟨i, row, hs, hst, hid, hm⟩
    exact ⟨i, TcpLayerTopTimersDeferred.walkRow b row, (hiff i _).2 ⟨row, hs, rfl⟩,
      by rwa [TcpLayerTopTimersDeferred.walkRow_state],
      by rwa [TcpLayerTopTimersDeferred.walkRow_id],
      (TcpLayerTopTimersDeferred.rmi_walk (laws := laws) row inc).2 hm⟩
  have hRec' : RecordsInv laws (TcpLayerTopTimersDeferred.cleared s t') cs := by
    intro i row' hs'
    obtain ⟨row, hs, rfl⟩ := hslot_back i row' hs'
    rw [TcpLayerTopTimersDeferred.walkRow_id]
    exact lastRecords_walkRow (hRec i row hs)
  have hRows' : RowsInv mem laws config key (TcpLayerTopTimersDeferred.cleared s t') cs l :=
    { count_ok := by
        obtain ⟨n, hn, hle⟩ := hRows.count_ok
        exact ⟨n, hcnt'.trans hn, hle⟩
      gen_mono := fun i row' g hs' hnm => by
        obtain ⟨row, hs, rfl⟩ := hslot_back i row' hs'
        rw [TcpLayerTopTimersDeferred.walkRow_generation]
        exact hRows.gen_mono i row g hs hnm
      cold_mask_sound := fun i row' hs' => by
        obtain ⟨row, hs, rfl⟩ := hslot_back i row' hs'
        have hsound := hRows.cold_mask_sound i row hs
        unfold TcpLayerTopTimersDeferred.walkRow
        split
        · unfold TcpLayerTopTimersDeferred.clrRow
          split
          · refine ⟨fun h0 => ?_, fun h0 => ?_⟩
            · have htx : ((row.cold_mask &&& ~~~conn.COLD_DEFERRED) &&& conn.COLD_TX) =
                  (row.cold_mask &&& conn.COLD_TX) := by
                apply UScalar.eq_of_val_eq
                have hbv : ((row.cold_mask &&& ~~~conn.COLD_DEFERRED) &&& conn.COLD_TX).bv =
                    (row.cold_mask &&& conn.COLD_TX).bv := by
                  rw [UScalar.bv_and, UScalar.bv_and, UScalar.bv_and, UScalar.bv_not, BitVec.and_assoc]
                  have h1 : (~~~conn.COLD_DEFERRED.bv) &&& conn.COLD_TX.bv = conn.COLD_TX.bv := by
                    unfold conn.COLD_DEFERRED conn.COLD_TX; decide
                  rw [h1]
                exact congrArg BitVec.toNat hbv
              change ((row.cold_mask &&& ~~~conn.COLD_DEFERRED).val &&& conn.COLD_TX.val) ≠ 0
              rw [← UScalar.val_and, htx, UScalar.val_and]; exact hsound.1 h0
            · have hrx : ((row.cold_mask &&& ~~~conn.COLD_DEFERRED) &&& conn.COLD_RX) =
                  (row.cold_mask &&& conn.COLD_RX) := by
                apply UScalar.eq_of_val_eq
                have hbv : ((row.cold_mask &&& ~~~conn.COLD_DEFERRED) &&& conn.COLD_RX).bv =
                    (row.cold_mask &&& conn.COLD_RX).bv := by
                  rw [UScalar.bv_and, UScalar.bv_and, UScalar.bv_and, UScalar.bv_not, BitVec.and_assoc]
                  have h1 : (~~~conn.COLD_DEFERRED.bv) &&& conn.COLD_RX.bv = conn.COLD_RX.bv := by
                    unfold conn.COLD_DEFERRED conn.COLD_RX; decide
                  rw [h1]
                exact congrArg BitVec.toNat hbv
              change ((row.cold_mask &&& ~~~conn.COLD_DEFERRED).val &&& conn.COLD_RX.val) ≠ 0
              rw [← UScalar.val_and, hrx, UScalar.val_and]; exact hsound.2 h0
          · exact hsound
        · exact hsound
      live_no_reset := fun i row' hs' hst => by
        obtain ⟨row, hs, rfl⟩ := hslot_back i row' hs'
        rw [TcpLayerTopTimersDeferred.walkRow_state] at hst
        rw [TcpLayerTopTimersDeferred.walkRow_reset]
        exact hRows.live_no_reset i row hs hst
      live_no_close_report := fun i row' hs' hst => by
        obtain ⟨row, hs, rfl⟩ := hslot_back i row' hs'
        rw [TcpLayerTopTimersDeferred.walkRow_state] at hst
        rw [TcpLayerTopTimersDeferred.walkRow_reports]
        exact hRows.live_no_close_report i row hs hst
      est_fin_none := fun i row' hs' => by
        obtain ⟨row, hs, rfl⟩ := hslot_back i row' hs'
        obtain ⟨_, _, heq⟩ := TcpLayerTopTimersDeferred.walkRow_eq b row
        rw [heq]; exact hRows.est_fin_none i row hs
      est_recv_fin := fun i row' hs' => by
        obtain ⟨row, hs, rfl⟩ := hslot_back i row' hs'
        obtain ⟨_, _, heq⟩ := TcpLayerTopTimersDeferred.walkRow_eq b row
        rw [heq]; exact hRows.est_recv_fin i row hs
      rx_shift_eq := fun i row' hs' => by
        obtain ⟨row, hs, rfl⟩ := hslot_back i row' hs'
        obtain ⟨_, _, heq⟩ := TcpLayerTopTimersDeferred.walkRow_eq b row
        rw [heq]; exact hRows.rx_shift_eq i row hs
      retrans_limits_wf := fun i row' hs' => by
        obtain ⟨row, hs, rfl⟩ := hslot_back i row' hs'
        obtain ⟨_, _, heq⟩ := TcpLayerTopTimersDeferred.walkRow_eq b row
        rw [heq]; exact hRows.retrans_limits_wf i row hs
      syn_una_iss_sync := fun i row' hs' => by
        obtain ⟨row, hs, rfl⟩ := hslot_back i row' hs'
        obtain ⟨_, _, heq⟩ := TcpLayerTopTimersDeferred.walkRow_eq b row
        rw [heq]; exact hRows.syn_una_iss_sync i row hs
      ts_offset_sync := fun i row' hs' => by
        obtain ⟨row, hs, rfl⟩ := hslot_back i row' hs'
        obtain ⟨_, _, heq⟩ := TcpLayerTopTimersDeferred.walkRow_eq b row
        rw [heq]; exact hRows.ts_offset_sync i row hs
      receive_shift_sync := fun i row' hs' => by
        obtain ⟨row, hs, rfl⟩ := hslot_back i row' hs'
        obtain ⟨_, _, heq⟩ := TcpLayerTopTimersDeferred.walkRow_eq b row
        rw [heq]; exact hRows.receive_shift_sync i row hs
      pre_sync_clean := fun i row' hs' => by
        obtain ⟨row, hs, rfl⟩ := hslot_back i row' hs'
        obtain ⟨_, _, heq⟩ := TcpLayerTopTimersDeferred.walkRow_eq b row
        rw [heq]; exact hRows.pre_sync_clean i row hs
      send_max_le_buf := fun i row' hs' => by
        obtain ⟨row, hs, rfl⟩ := hslot_back i row' hs'
        obtain ⟨_, _, heq⟩ := TcpLayerTopTimersDeferred.walkRow_eq b row
        rw [heq]; exact hRows.send_max_le_buf i row hs
      reopen_no_syn_data := hRows.reopen_no_syn_data
      listen_start_clean := hRows.listen_start_clean
      all_syns_ws := hRows.all_syns_ws
      slot_wf := fun i row' hs' => by
        obtain ⟨row, hs, rfl⟩ := hslot_back i row' hs'
        have hwf := hRows.slot_wf i row hs
        obtain ⟨o, c, heq⟩ := TcpLayerTopTimersDeferred.walkRow_eq b row
        rw [heq]
        refine { hwf with
            closed := fun hcl => ?_
            listener := fun hl => ?_
            connected := fun hf => ?_ }
        · obtain ⟨hc1, hc2, hcd0⟩ := hwf.closed hcl
          have hsame_cl : TcpLayerTopTimersDeferred.walkRow b row = row :=
            TcpLayerTopTimersDeferred.walkRow_of_clear b row hcd0
          rw [← heq, hsame_cl]
          exact ⟨hc1, hc2, hcd0⟩
        · obtain ⟨w, inc, hlast, hm, hg⟩ := hwf.listener hl
          exact ⟨w, inc, hlast,
            (TcpLayerTopTimersDeferred.rmi_with (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row o c inc).2 hm, hg⟩
        · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
            a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, inc, hlast, hm, hg⟩ :=
            hwf.connected hf
          exact { (hwf.connected hf) with
              matched := ⟨inc, hlast, (TcpLayerTopTimersDeferred.rmi_with (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row o c inc).2 hm, hg⟩ }
      closed_inc_ended := fun nm hnm inc hinc hno =>
        hRows.closed_inc_ended nm hnm inc hinc (fun hown => hno (howns_fwd nm inc hown))
      unique_tcb := fun i j r1 r2 hij hs1 hs2 => by
        obtain ⟨o1, h1, rfl⟩ := hslot_back i r1 hs1
        obtain ⟨o2, h2, rfl⟩ := hslot_back j r2 hs2
        obtain ⟨_, _, e1⟩ := TcpLayerTopTimersDeferred.walkRow_eq b o1
        obtain ⟨_, _, e2⟩ := TcpLayerTopTimersDeferred.walkRow_eq b o2
        rw [e1, e2]; exact hRows.unique_tcb i j o1 o2 hij h1 h2
      unique_listen := fun i j r1 r2 hij hs1 hs2 => by
        obtain ⟨o1, h1, rfl⟩ := hslot_back i r1 hs1
        obtain ⟨o2, h2, rfl⟩ := hslot_back j r2 hs2
        obtain ⟨_, _, e1⟩ := TcpLayerTopTimersDeferred.walkRow_eq b o1
        obtain ⟨_, _, e2⟩ := TcpLayerTopTimersDeferred.walkRow_eq b o2
        rw [e1, e2]; exact hRows.unique_listen i j o1 o2 hij h1 h2
      reopen_saved_sync := fun i row' inc ha => by
        obtain ⟨row, rfl, ha0⟩ := hact_back i row' inc ha
        obtain ⟨_, _, heq⟩ := TcpLayerTopTimersDeferred.walkRow_eq b row
        rw [heq]; exact hRows.reopen_saved_sync i row inc ha0 }
  have hNB' : NotBeforeInv mem laws (TcpLayerTopTimersDeferred.cleared s t') cs l :=
    { rto_floor := fun i row' inc ha => by
        obtain ⟨row, rfl, ha0⟩ := hact_back i row' inc ha
        obtain ⟨_, _, heq⟩ := TcpLayerTopTimersDeferred.walkRow_eq b row
        rw [heq]; exact hNB.rto_floor i row inc ha0
      persist_floor := fun i row' inc ha => by
        obtain ⟨row, rfl, ha0⟩ := hact_back i row' inc ha
        obtain ⟨_, _, heq⟩ := TcpLayerTopTimersDeferred.walkRow_eq b row
        rw [heq]; exact hNB.persist_floor i row inc ha0
      persist_at_una := fun i row' inc ha => by
        obtain ⟨row, rfl, ha0⟩ := hact_back i row' inc ha
        obtain ⟨_, _, heq⟩ := TcpLayerTopTimersDeferred.walkRow_eq b row
        rw [heq]; exact hNB.persist_at_una i row inc ha0
      time_wait_exact := fun i row' inc ha => by
        obtain ⟨row, rfl, ha0⟩ := hact_back i row' inc ha
        obtain ⟨_, _, heq⟩ := TcpLayerTopTimersDeferred.walkRow_eq b row
        rw [heq]; exact hNB.time_wait_exact i row inc ha0
      time_wait_only := fun i row' hs' => by
        obtain ⟨row, hs, rfl⟩ := hslot_back i row' hs'
        obtain ⟨_, _, heq⟩ := TcpLayerTopTimersDeferred.walkRow_eq b row
        rw [heq]; exact hNB.time_wait_only i row hs
      user_timeout_valid := fun i row' hs' => by
        obtain ⟨row, hs, rfl⟩ := hslot_back i row' hs'
        obtain ⟨_, _, heq⟩ := TcpLayerTopTimersDeferred.walkRow_eq b row
        rw [heq]; exact hNB.user_timeout_valid i row hs
      idle_positive_and_eligible := fun i row' hs' => by
        obtain ⟨row, hs, rfl⟩ := hslot_back i row' hs'
        obtain ⟨_, _, heq⟩ := TcpLayerTopTimersDeferred.walkRow_eq b row
        rw [heq]; exact hNB.idle_positive_and_eligible i row hs
      idle_deadlines_exact := fun i row' hs' => by
        obtain ⟨row, hs, rfl⟩ := hslot_back i row' hs'
        obtain ⟨_, _, heq⟩ := TcpLayerTopTimersDeferred.walkRow_eq b row
        rw [heq]; exact hNB.idle_deadlines_exact i row hs
      rtt_min_floor := fun i row' hs' => by
        obtain ⟨row, hs, rfl⟩ := hslot_back i row' hs'
        obtain ⟨_, _, heq⟩ := TcpLayerTopTimersDeferred.walkRow_eq b row
        rw [heq]; exact hNB.rtt_min_floor i row hs
      timers_wake_eq := fun i row' hs' => by
        obtain ⟨row, hs, rfl⟩ := hslot_back i row' hs'
        obtain ⟨_, _, heq⟩ := TcpLayerTopTimersDeferred.walkRow_eq b row
        rw [heq]; exact hNB.timers_wake_eq i row hs }
  have hready : ∀ i row, SlotSome mem s i row → row.state ≠ .Closed → RowReadyOrDeferred row →
      RowReadyOrDeferred (TcpLayerTopTimersDeferred.walkRow b row) := by
    intro i row hs hst hr
    rcases hr with ho | hd
    · exact Or.inl (TcpLayerTopTimersDeferred.walkRow_owes b row ho)
    · have hb : b = true := by
        have hdm := rel.host_queue.deferred_rows_sync ⟨i, row, hs, hst, hd⟩
        exact (TcpLayerTopTimersDeferred.u8_bne_zero_iff _).mpr (fun h0 => hdm (UScalar.eq_of_val_eq h0))
      exact Or.inl (TcpLayerTopTimersDeferred.walkRow_owes_of_deferred b row hb hd)
  have hDue' : DueInv mem laws (TcpLayerTopTimersDeferred.cleared s t') cs l :=
    { owed_conn_replies := fun i row' inc ha hne => by
        obtain ⟨row, rfl, ha0⟩ := hact_back i row' inc ha
        exact hready i row ha0.1 ha0.2.1 (hDue.owed_conn_replies i row inc ha0 hne)
      active_open_syn_due := fun i row' inc ha hst hnx => by
        obtain ⟨row, rfl, ha0⟩ := hact_back i row' inc ha
        obtain ⟨_, _, heq⟩ := TcpLayerTopTimersDeferred.walkRow_eq b row
        have hst0 : row.state = .SynSent := by rw [TcpLayerTopTimersDeferred.walkRow_state] at hst; exact hst
        have hnx0 : row.send.next = row.send.iss := by rw [heq] at hnx; exact hnx
        rcases hDue.active_open_syn_due i row inc ha0 hst0 hnx0 with d1 | d2
        · exact Or.inl (hready i row ha0.1 ha0.2.1 d1)
        · exact Or.inr (by rw [heq]; exact d2)
      ack_deadline_armed := fun i row' inc idx rx ha hrx hna hno => by
        obtain ⟨row, rfl, ha0⟩ := hact_back i row' inc ha
        obtain ⟨c1, c2, c3, c4⟩ := hDue.ack_deadline_armed i row inc idx rx ha0 hrx hna hno
        obtain ⟨_, _, heq⟩ := TcpLayerTopTimersDeferred.walkRow_eq b row
        refine ⟨by rw [TcpLayerTopTimersDeferred.walkRow_state]; exact c1,
          by rw [TcpLayerTopTimersDeferred.walkRow_state]; exact c2,
          by rw [TcpLayerTopTimersDeferred.walkRow_state]; exact c3, ?_⟩
        rcases c4 with ⟨ha1, ho⟩ | ⟨ha1, hdef, _⟩ | ht
        · exact Or.inl ⟨by rw [heq]; exact ha1, TcpLayerTopTimersDeferred.walkRow_owes b row ho⟩
        · have hb : b = true := by
            have hdm := rel.host_queue.deferred_rows_sync ⟨i, row, ha0.1, ha0.2.1, hdef⟩
            exact (TcpLayerTopTimersDeferred.u8_bne_zero_iff _).mpr (fun h0 => hdm (UScalar.eq_of_val_eq h0))
          exact Or.inl ⟨by rw [heq]; exact ha1, TcpLayerTopTimersDeferred.walkRow_owes_of_deferred b row hb hdef⟩
        · exact Or.inr (Or.inr (by rw [heq]; exact ht))
      unacked_rto_armed := fun i row' inc t0 ha ht0 => by
        obtain ⟨row, rfl, ha0⟩ := hact_back i row' inc ha
        obtain ⟨h1, h2⟩ := hDue.unacked_rto_armed i row inc t0 ha0 ht0
        obtain ⟨_, _, heq⟩ := TcpLayerTopTimersDeferred.walkRow_eq b row
        refine ⟨by rw [heq]; exact h1, ?_⟩
        rcases h2 with d1 | d2 | d3
        · exact Or.inl (hready i row ha0.1 ha0.2.1 d1)
        · exact Or.inr (Or.inl (by rw [heq]; exact d2))
        · exact Or.inr (Or.inr (by rw [heq]; exact d3))
      unacked_retransmit_armed := fun i row' inc ha hlt => by
        obtain ⟨row, rfl, ha0⟩ := hact_back i row' inc ha
        obtain ⟨_, _, heq⟩ := TcpLayerTopTimersDeferred.walkRow_eq b row
        have hlt0 : row.send.una.val < row.send.max.val := by rw [heq] at hlt; exact hlt
        rcases hDue.unacked_retransmit_armed i row inc ha0 hlt0 with d1 | d2 | d4
        · exact Or.inl (by rw [heq]; exact d1)
        · exact Or.inr (Or.inl (by rw [heq]; exact d2))
        · exact Or.inr (Or.inr (by rw [heq]; exact d4))
      zwp_armed := fun i row' inc b0 ha hpw hbuf => by
        obtain ⟨row, rfl, ha0⟩ := hact_back i row' inc ha
        obtain ⟨_, _, heq⟩ := TcpLayerTopTimersDeferred.walkRow_eq b row
        have hbuf0 : 0 < row.send_buffer.len.val := by rw [heq] at hbuf; exact hbuf
        obtain ⟨h1, h2⟩ := hDue.zwp_armed i row inc b0 ha0 hpw hbuf0
        refine ⟨fun he => ?_, fun he => ?_⟩
        · have he0 : row.send.una = row.send.next := by rw [heq] at he; exact he
          rcases h1 he0 with d1 | d2 | d3
          · exact Or.inl (hready i row ha0.1 ha0.2.1 d1)
          · exact Or.inr (Or.inl (by rw [heq]; exact d2))
          · exact Or.inr (Or.inr (by rw [heq]; exact d3))
        · have he0 : row.send.una.val < row.send.next.val := by rw [heq] at he; exact he
          rcases h2 he0 with d1 | d2 | d3
          · exact Or.inl (hready i row ha0.1 ha0.2.1 d1)
          · exact Or.inr (Or.inl (by rw [heq]; exact d2))
          · exact Or.inr (Or.inr (by rw [heq]; exact d3))
      fin_queued_ready := fun i row' inc ha h1 h2 h3 hfree => by
        obtain ⟨row, rfl, ha0⟩ := hact_back i row' inc ha
        obtain ⟨_, _, heq⟩ := TcpLayerTopTimersDeferred.walkRow_eq b row
        rw [heq] at h1 h2 h3 hfree
        exact hready i row ha0.1 ha0.2.1 (hDue.fin_queued_ready i row inc ha0 h1 h2 h3 hfree)
      fin_queued_progress := fun i row' inc ha hf => by
        obtain ⟨row, rfl, ha0⟩ := hact_back i row' inc ha
        obtain ⟨_, _, heq⟩ := TcpLayerTopTimersDeferred.walkRow_eq b row
        rw [heq] at hf
        rcases hDue.fin_queued_progress i row inc ha0 hf with d1 | d2 | d3 | d4
        · exact Or.inl (hready i row ha0.1 ha0.2.1 d1)
        · exact Or.inr (Or.inl (by rw [heq]; exact d2))
        · exact Or.inr (Or.inr (Or.inl (by rw [heq]; exact d3)))
        · exact Or.inr (Or.inr (Or.inr (by rw [heq]; exact d4)))
      unsent_progress := fun i row' inc ha hft hne hbuf huna => by
        obtain ⟨row, rfl, ha0⟩ := hact_back i row' inc ha
        obtain ⟨_, _, heq⟩ := TcpLayerTopTimersDeferred.walkRow_eq b row
        rw [heq] at hft hne hbuf huna
        rcases hDue.unsent_progress i row inc ha0 hft hne hbuf huna with d1 | d2 | d3
        · exact Or.inl (hready i row ha0.1 ha0.2.1 d1)
        · exact Or.inr (Or.inl (by rw [heq]; exact d2))
        · exact Or.inr (Or.inr (by rw [heq]; exact d3))
      pending_reset_tracked := fun i row' hs' hne => by
        obtain ⟨row, hs, rfl⟩ := hslot_back i row' hs'
        rw [TcpLayerTopTimersDeferred.walkRow_reset] at hne
        exact TcpLayerTopTimersDeferred.walkRow_owes b row (hDue.pending_reset_tracked i row hs hne)
      pending_report_pullable := fun _ _ _ ha hno =>
        absurd ha.2.2.2.no_pending_obl hno }
  exact ⟨hR, ⟨hRows', hRec'⟩, hNB', hDue'⟩

/-- Clearing the lower deferral preserves the carried row facts. -/
theorem clear_deferred_plus {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (H : TcpTopInvPlus mem laws config key s l h)
    (hcd : Tcp.clear_deferred mem s = ok s')
    (hRel' : TcpTopRel mem laws config key s' l h) :
    TcpTopInvPlus mem laws config key s' l h := by
  obtain ⟨cs, witness⟩ := H.witness
  exact plus_of_rowsWitness (cs := cs) hRel' (clear_deferred_plus_at H.toRel witness hcd)

/-- **Field 1 (`unblocked`) — EXACT `RecordsPreserved.unblocked` signature.** -/
theorem records_unblocked {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (H : TcpTopInvPlus mem laws config key s l h)
    (hunb : (tcpTakes mem).LayerInst.unblocked s = ok s')
    (hRel' : TcpTopRel mem laws config key s' l h) :
    TcpTopInvPlus mem laws config key s' l h := by
  rw [TcpLayerTopTimersDeferred.unblocked_spec] at hunb
  split at hunb
  · exact clear_deferred_plus H hunb hRel'
  · obtain rfl := ok_inj hunb
    exact H

/-- Unblocking preserves the carried row facts at the selected host log reconstruction. -/
theorem unblocked_step_plus_at {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {cs : Nat → List (Inc Msg)}
    (rel : TcpTopRel mem laws config key s l h)
    (witness : RowsWitnessAt mem laws config key s l cs) :
    ∃ s', (tcpTakes mem).LayerInst.unblocked s = ok s' ∧
      TcpTopRel mem laws config key s' l h ∧ RowsWitnessAt mem laws config key s' l cs := by
  obtain ⟨s', hunb, hrel'⟩ := TcpLayerTopTimersDeferred.unblocked_step rel
  refine ⟨s', hunb, hrel', ?_⟩
  rw [TcpLayerTopTimersDeferred.unblocked_spec] at hunb
  split at hunb
  · exact clear_deferred_plus_at rel witness hunb
  · obtain rfl := ok_inj hunb
    exact witness

/-- Direct `TcpTopInvPlus` step for `Layer.unblocked`. -/
theorem unblocked_step_plus {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (H : TcpTopInvPlus mem laws config key s l h) :
    ∃ s', (tcpTakes mem).LayerInst.unblocked s = ok s' ∧
      TcpTopInvPlus mem laws config key s' l h := by
  obtain ⟨s', hunb, hRel'⟩ := TcpLayerTopTimersDeferred.unblocked_step H.toRel
  exact ⟨s', hunb, records_unblocked H hunb hRel'⟩

/-- **Field 2 (`release`)** over any host-log-neutral suffix `es'` (since
`Holds.release s' now k? = ok s'`). -/
theorem release_of_same_hostLog
    {s' s'' : Tcp M Bf Rn Rw Ow} {l' es' : List (CallsEv Msg)} {h' h'' : List LayerEv}
    {now : U64} {k?}
    (H : TcpTopInvPlus mem laws config key s' l' h')
    (hrel : (tcpTakes mem).HoldsInst.release s' now k? = ok s'')
    (hRel'' : TcpTopRel mem laws config key s'' (l' ++ es') h'')
    (hsame : toHostLog (l' ++ es') = toHostLog l')
    (hrecBack : (tcpHostForm config.receive_bytes key).Recoverable (l' ++ es')
        ((tcpHostForm config.receive_bytes key).latest (l' ++ es')) →
      (tcpHostForm config.receive_bytes key).Recoverable l'
        ((tcpHostForm config.receive_bytes key).latest l')) :
    TcpTopInvPlus mem laws config key s'' (l' ++ es') h'' := by
  have heq : s'' = s' := (ok_inj hrel).symm
  subst heq
  exact tcpTopInvPlus_of_same_rows_same_hostLog H hRel'' rfl (fun _ _ => Iff.rfl)
    hsame (Nat.le_refl _) (fun _ _ hx => List.mem_append_left _ hx) hrecBack

/-- **Field 3 (`refused`)** over any host-log-neutral suffix `es'` (since
`Takes.refused s' now why = ok s'`). -/
theorem refused_of_same_hostLog
    {s' s'' : Tcp M Bf Rn Rw Ow} {l' es' : List (CallsEv Msg)} {h' h'' : List LayerEv}
    {now : U64} {why}
    (H : TcpTopInvPlus mem laws config key s' l' h')
    (href : (tcpTakes mem).refused s' now why = ok s'')
    (hRel'' : TcpTopRel mem laws config key s'' (l' ++ es') h'')
    (hsame : toHostLog (l' ++ es') = toHostLog l')
    (hrecBack : (tcpHostForm config.receive_bytes key).Recoverable (l' ++ es')
        ((tcpHostForm config.receive_bytes key).latest (l' ++ es')) →
      (tcpHostForm config.receive_bytes key).Recoverable l'
        ((tcpHostForm config.receive_bytes key).latest l')) :
    TcpTopInvPlus mem laws config key s'' (l' ++ es') h'' := by
  have heq : s'' = s' := (ok_inj href).symm
  subst heq
  exact tcpTopInvPlus_of_same_rows_same_hostLog H hRel'' rfl (fun _ _ => Iff.rfl)
    hsame (Nat.le_refl _) (fun _ _ hx => List.mem_append_left _ hx) hrecBack

/-- Direct `TcpTopInvPlus` step for `Takes.refused` emitting `[.upperRefusal t]`. -/
theorem refused_upperRefusal_plus
    {s' : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)} {h' : List LayerEv}
    {why : Ur} {t' : Nat}
    (H : TcpTopInvPlus mem laws config key s' l' h')
    (hRel'' : TcpTopRel mem laws config key s' (l' ++ [.upperRefusal t']) (h' ++ [.above (.refusal why)])) :
    TcpTopInvPlus mem laws config key s' (l' ++ [.upperRefusal t']) (h' ++ [.above (.refusal why)]) := by
  have hneu : TcpLayerTopCloseLog.Neutral (.upperRefusal t') :=
    ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ _ h0 => nomatch h0⟩
  have hsame : toHostLog (l' ++ [.upperRefusal t']) = toHostLog l' := by
    rw [toHostLog_append]; simp [toHostLog]
  have hlatle : (tcpHostForm config.receive_bytes key).latest l' ≤
      (tcpHostForm config.receive_bytes key).latest (l' ++ [.upperRefusal t']) := by
    rw [TcpLayerTopCloseLog.latest_append]; exact Nat.le_max_left _ _
  exact tcpTopInvPlus_of_same_rows_same_hostLog H hRel'' rfl (fun _ _ => Iff.rfl)
    hsame (Nat.le_refl _) (fun _ _ hx => List.mem_append_left _ hx)
    (TcpLayerTopCloseLog.recoverable_drop_neutral config.receive_bytes key hneu
      (fun _ _ h0 => nomatch h0) hlatle)

end UnblockedReleaseRefused

#print axioms clear_deferred_plus

#print axioms unblocked_step_plus_at

#print axioms records_unblocked

#print axioms unblocked_step_plus

#print axioms release_of_same_hostLog

#print axioms refused_of_same_hostLog

#print axioms refused_upperRefusal_plus

end TcpLayerTopRowsInvPlusHost
