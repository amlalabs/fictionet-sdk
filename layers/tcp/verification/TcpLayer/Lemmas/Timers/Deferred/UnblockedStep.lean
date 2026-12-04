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
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.ClockFrame
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Deferred.WalkRowColdMaskSound

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok ok_of_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersDeferred

section Keep

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- `clear_deferred` keeps `TcpTopRel`, with the same log and history. -/
theorem clear_deferred_keeps {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} (hRel : TcpTopRel mem laws config key s l h) :
    ∃ s', Tcp.clear_deferred mem s = ok s' ∧ TcpTopRel mem laws config key s' l h := by
  obtain ⟨cs, hreads, hrows, hnb, hdue⟩ := hRel.witness
  have hcnt : ((s.deferred_mask &&& DEFERRED_ROWS) != 0#u8) = true →
      ∃ n, mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok n := by
    intro _
    obtain ⟨n, hn, -⟩ := hrows.count_ok
    exact ⟨n, hn⟩
  obtain ⟨t', hcd, hcnt', hiff⟩ := clear_deferred_spec mem laws.rows s hcnt
  refine ⟨cleared s t', hcd, ?_⟩
  set b := ((s.deferred_mask &&& DEFERRED_ROWS) != 0#u8) with hbdef
  have hcntEq : ∀ n, mem.fictionet_corelayerRowsSelf_RowsConnInst.count (cleared s t').rows = ok n →
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok n := by
    intro n hn
    have hn' : mem.fictionet_corelayerRowsSelf_RowsConnInst.count t' = ok n := hn
    rwa [hcnt'] at hn'
  have hci := hRel.clock_inv
  have hq := hRel.host_queue
  refine
    { kept := hRel.kept
      clock_inv := ?_
      host_queue := ?_
      witness := ⟨cs, hreads, ?_, ?_, ?_⟩
      no_wire_close := hRel.no_wire_close
      no_rtt_cleared := hRel.no_rtt_cleared
      open_first := hRel.open_first }
  · -- ClockInv
    refine hci.frame [.rows, .deferredMask, .deferredAt] ?_ ?_
    · clock_same
    · clock_rest
      case deferred_clock => exact fun hne => (hne rfl).elim
      case row_now_le =>
        intro i row' hs
        obtain ⟨row, hrow, rfl⟩ := slot_back (b := b) hiff hs
        rw [walkRow_now]
        exact hci.row_now_le i row hrow
      case row_ecn_hold_clock =>
        intro i row' hs
        obtain ⟨row, previous, rfl⟩ := slot_back (b := b) hiff hs
        obtain ⟨_, _, walk⟩ := walkRow_eq b row
        rw [walk]
        exact hci.row_ecn_hold_clock i row previous
      case row_fresh_isn =>
        intro i row' hs
        obtain ⟨row, previous, rfl⟩ := slot_back (b := b) hiff hs
        obtain ⟨_, _, walk⟩ := walkRow_eq b row
        rw [walk]
        exact hci.row_fresh_isn i row previous
  · -- HostQueueInv
    obtain ⟨ost, ho1, ho2, ho3, ho4, ho5, ho6⟩ := hq.owed_match
    obtain ⟨prs, hp1, hnd, hp2, hp3⟩ := hq.pending_reports_match
    exact
      { owed_match := ⟨ost, ho1, ho2, ho3, ho4,
          fun nm entry hmem => by
            obtain ⟨i, row, ends, seqNo, tos, hop, ts_p, ts_v, ts_e, hs, hid, hrs, hm⟩ := ho5 nm entry hmem
            refine ⟨i, walkRow b row, ends, seqNo, tos, hop, ts_p, ts_v, ts_e, slot_fwd hiff hs, ?_, ?_, hm⟩
            · rw [walkRow_id]; exact hid
            · rw [walkRow_reset]; exact hrs,
          fun i row' ends seqNo tos hop ts_p ts_v ts_e hs hrs => by
            obtain ⟨row, hrow, rfl⟩ := slot_back (b := b) hiff hs
            rw [walkRow_reset] at hrs
            rw [walkRow_id]
            exact ho6 i row ends seqNo tos hop ts_p ts_v ts_e hrow hrs⟩
        deferred_rows_sync := by
          rintro ⟨i, row', hs, hst, hbit⟩
          obtain ⟨row, hrow, rfl⟩ := slot_back (b := b) hiff hs
          rw [walkRow_state] at hst
          by_cases hb : b = true
          · have hz := clrRow_bit_zero row
            simp only [walkRow, hb, ↓reduceIte] at hbit
            exact absurd hz hbit
          · have hb' : b = false := by rwa [Bool.not_eq_true] at hb
            simp only [walkRow, hb', Bool.false_eq_true, ↓reduceIte] at hbit
            have hz : (s.deferred_mask &&& DEFERRED_ROWS) = 0#u8 := by
              have : ¬ (((s.deferred_mask &&& DEFERRED_ROWS) != 0#u8) = true) := by
                rw [← hbdef]; exact hb
              rw [bne_iff_ne] at this
              exact Classical.byContradiction this
            exact absurd hz (hq.deferred_rows_sync ⟨i, row, hrow, hst, hbit⟩)
        deferred_row_logged := fun i row' hs hst hbit => by
          obtain ⟨row, hrow, rfl⟩ := slot_back (b := b) hiff hs
          rw [walkRow_state] at hst
          by_cases hb : b = true
          · have hz := clrRow_bit_zero row
            simp only [walkRow, hb, ↓reduceIte] at hbit
            exact absurd hz hbit
          · have hb' : b = false := by rwa [Bool.not_eq_true] at hb
            simp only [walkRow, hb', Bool.false_eq_true, ↓reduceIte] at hbit
            have hz : (s.deferred_mask &&& DEFERRED_ROWS) = 0#u8 := by
              have : ¬ (((s.deferred_mask &&& DEFERRED_ROWS) != 0#u8) = true) := by
                rw [← hbdef]; exact hb
              rw [bne_iff_ne] at this
              exact Classical.byContradiction this
            exact absurd hz (hq.deferred_rows_sync ⟨i, row, hrow, hst, hbit⟩)
        deferred_tw_live := fun i row' hs hst hbit => by
          obtain ⟨row, hrow, rfl⟩ := slot_back (b := b) hiff hs
          rw [walkRow_state] at hst
          by_cases hb : b = true
          · have hz := clrRow_bit_zero row
            simp only [walkRow, hb, ↓reduceIte] at hbit
            exact absurd hz hbit
          · have hb' : b = false := by rwa [Bool.not_eq_true] at hb
            simp only [walkRow, hb', Bool.false_eq_true, ↓reduceIte] at hbit
            have hz : (s.deferred_mask &&& DEFERRED_ROWS) = 0#u8 := by
              have : ¬ (((s.deferred_mask &&& DEFERRED_ROWS) != 0#u8) = true) := by
                rw [← hbdef]; exact hb
              rw [bne_iff_ne] at this
              exact Classical.byContradiction this
            exact absurd hz (hq.deferred_rows_sync ⟨i, row, hrow, hst, hbit⟩)
        deferred_owed_imp := fun hne => absurd hne (zero_and_ne _)
        deferred_mask_bits := zero_and_u8 _
        deferred_at_far := fun _ => rfl
        reports_owed_sound := fun hr i row' hs => by
          obtain ⟨row, hrow, rfl⟩ := slot_back (b := b) hiff hs
          rw [walkRow_reports]
          exact hq.reports_owed_sound hr i row hrow
        advice_owed_sound := fun ha i row' hs => by
          obtain ⟨row, hrow, rfl⟩ := slot_back (b := b) hiff hs
          obtain ⟨o, c, heq⟩ := walkRow_eq b row
          rw [heq]
          exact hq.advice_owed_sound ha i row hrow
        pending_reports_match := ⟨prs, hp1, hnd,
          fun i row' hs => by
            obtain ⟨row, hrow, rfl⟩ := slot_back (b := b) hiff hs
            unfold rowPendingReports
            rw [walkRow_reports]
            exact hp2 i row hrow,
          fun nm r => by
            rw [hp3 nm r]
            constructor
            · rintro ⟨i, row, hs, hid, hr⟩
              refine ⟨i, walkRow b row, slot_fwd hiff hs, ?_, ?_⟩
              · rw [walkRow_id]; exact hid
              · unfold rowPendingReports at hr ⊢
                rw [walkRow_reports]; exact hr
            · rintro ⟨i, row', hs, hid, hr⟩
              obtain ⟨row, hrow, rfl⟩ := slot_back (b := b) hiff hs
              rw [walkRow_id] at hid
              unfold rowPendingReports at hr
              rw [walkRow_reports] at hr
              exact ⟨i, row, hrow, hid, hr⟩⟩ }
  · -- RowsInv
    obtain ⟨n0, hn0, hcfg⟩ := hrows.count_ok
    exact
      { count_ok := ⟨n0, by
            show mem.fictionet_corelayerRowsSelf_RowsConnInst.count t' = ok n0
            rw [hcnt', hn0], hcfg⟩
        gen_mono := fun i row' g hs hg => by
          obtain ⟨row, hrow, rfl⟩ := slot_back (b := b) hiff hs
          rw [walkRow_generation]
          exact hrows.gen_mono i row g hrow hg
        cold_mask_sound := fun i row' hs => by
          obtain ⟨row, hrow, rfl⟩ := slot_back (b := b) hiff hs
          exact walkRow_cold_mask_sound b row (hrows.cold_mask_sound i row hrow)
        live_no_reset := fun i row' hs hne => by
          obtain ⟨row, hrow, rfl⟩ := slot_back (b := b) hiff hs
          rw [walkRow_state] at hne
          rw [walkRow_reset]
          exact hrows.live_no_reset i row hrow hne
        live_no_close_report := fun i row' hs hne => by
          obtain ⟨row, hrow, rfl⟩ := slot_back (b := b) hiff hs
          obtain ⟨o, c, heq⟩ := walkRow_eq b row
          rw [heq] at hne ⊢
          exact hrows.live_no_close_report i row hrow hne
        est_fin_none := fun i row' hs => by
          obtain ⟨row, hrow, rfl⟩ := slot_back (b := b) hiff hs
          obtain ⟨o, c, heq⟩ := walkRow_eq b row
          rw [heq]
          exact hrows.est_fin_none i row hrow
        est_recv_fin := fun i row' hs => by
          obtain ⟨row, hrow, rfl⟩ := slot_back (b := b) hiff hs
          obtain ⟨o, c, heq⟩ := walkRow_eq b row
          rw [heq]
          exact hrows.est_recv_fin i row hrow
        rx_shift_eq := fun i row' hs => by
          obtain ⟨row, hrow, rfl⟩ := slot_back (b := b) hiff hs
          obtain ⟨o, c, heq⟩ := walkRow_eq b row
          rw [heq]
          exact hrows.rx_shift_eq i row hrow
        retrans_limits_wf := fun i row' hs => by
          obtain ⟨row, hrow, rfl⟩ := slot_back (b := b) hiff hs
          obtain ⟨o, c, heq⟩ := walkRow_eq b row
          rw [heq]
          exact hrows.retrans_limits_wf i row hrow
        syn_una_iss_sync := fun i row' hs hft => by
          obtain ⟨row, hrow, rfl⟩ := slot_back (b := b) hiff hs
          obtain ⟨o, c, heq⟩ := walkRow_eq b row
          rw [heq] at hft ⊢
          exact hrows.syn_una_iss_sync i row hrow hft
        ts_offset_sync := fun i row' hs hft => by
          obtain ⟨row, hrow, rfl⟩ := slot_back (b := b) hiff hs
          obtain ⟨o, c, heq⟩ := walkRow_eq b row
          rw [heq] at hft ⊢
          exact hrows.ts_offset_sync i row hrow hft
        receive_shift_sync := fun i row' hs hft => by
          obtain ⟨row, hrow, rfl⟩ := slot_back (b := b) hiff hs
          obtain ⟨o, c, heq⟩ := walkRow_eq b row
          rw [heq] at hft ⊢
          exact hrows.receive_shift_sync i row hrow hft
        pre_sync_clean := fun i row' hs => by
          obtain ⟨row, hrow, rfl⟩ := slot_back (b := b) hiff hs
          obtain ⟨o, c, heq⟩ := walkRow_eq b row
          rw [heq]
          exact hrows.pre_sync_clean i row hrow
        send_max_le_buf := fun i row' hs hft => by
          obtain ⟨row, hrow, rfl⟩ := slot_back (b := b) hiff hs
          obtain ⟨o, c, heq⟩ := walkRow_eq b row
          rw [heq] at hft ⊢
          exact hrows.send_max_le_buf i row hrow hft
        reopen_no_syn_data := hrows.reopen_no_syn_data
        listen_start_clean := hrows.listen_start_clean
        all_syns_ws := hrows.all_syns_ws
        slot_wf := fun i row' hs => by
          obtain ⟨row, hrow, rfl⟩ := slot_back (b := b) hiff hs
          have hw := hrows.slot_wf i row hrow
          by_cases hclr : (row.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0
          · rw [walkRow_of_clear b row hclr]
            exact hw
          · have hncl : row.state ≠ .Closed := fun hc => hclr (hw.closed hc).2.2
            obtain ⟨o, c, heq⟩ := walkRow_eq b row
            rw [heq]
            refine { hw with
                closed := fun hc => absurd hc hncl
                listener := fun hl => ?_
                connected := fun hf => ?_ }
            · obtain ⟨hw', inc, hl1, hm, hg⟩ := hw.listener hl
              exact ⟨hw', inc, hl1, (rmi_with _ _ _ _ row o c inc).2 hm, hg⟩
            · obtain ⟨inc, hl1, hm, hg⟩ := (hw.connected hf).matched
              exact { hw.connected hf with matched := ⟨inc, hl1, (rmi_with _ _ _ _ row o c inc).2 hm, hg⟩ }
        closed_inc_ended := fun nm hnm inc hinc hno =>
          hrows.closed_inc_ended nm hnm inc hinc (fun ho => hno (owns_fwd (b := b) hiff ho))
        unique_tcb := fun i j r1' r2' hij hs1 hs2 hf1 hf2 => by
          obtain ⟨r1, hr1, rfl⟩ := slot_back (b := b) hiff hs1
          obtain ⟨r2, hr2, rfl⟩ := slot_back (b := b) hiff hs2
          obtain ⟨o1, c1, he1⟩ := walkRow_eq b r1
          obtain ⟨o2, c2, he2⟩ := walkRow_eq b r2
          rw [he1] at hf1
          rw [he2] at hf2
          rw [he1, he2]
          exact hrows.unique_tcb i j r1 r2 hij hr1 hr2 hf1 hf2
        unique_listen := fun i j r1' r2' hij hs1 hs2 hl1 hl2 hp => by
          obtain ⟨r1, hr1, rfl⟩ := slot_back (b := b) hiff hs1
          obtain ⟨r2, hr2, rfl⟩ := slot_back (b := b) hiff hs2
          obtain ⟨o1, c1, he1⟩ := walkRow_eq b r1
          obtain ⟨o2, c2, he2⟩ := walkRow_eq b r2
          rw [he1] at hl1
          rw [he2] at hl2
          rw [he1, he2] at hp
          rw [he1, he2]
          exact hrows.unique_listen i j r1 r2 hij hr1 hr2 hl1 hl2 hp
        reopen_saved_sync := fun i row' inc ha hftw => by
          obtain ⟨row, hrow, rfl⟩ := active_back (b := b) hiff ha
          obtain ⟨o, c, heq⟩ := walkRow_eq b row
          rw [walkRow_id]
          rw [heq] at hftw ⊢
          exact hrows.reopen_saved_sync i row inc hrow hftw }
  · -- NotBeforeInv
    exact
      { rto_floor := fun i row' inc ha hne => by
          obtain ⟨row, hrow, rfl⟩ := active_back (b := b) hiff ha
          obtain ⟨o, c, heq⟩ := walkRow_eq b row
          rw [heq] at hne ⊢
          exact hnb.rto_floor i row inc hrow hne
        persist_floor := fun i row' inc ha hne => by
          obtain ⟨row, hrow, rfl⟩ := active_back (b := b) hiff ha
          obtain ⟨o, c, heq⟩ := walkRow_eq b row
          rw [heq] at hne ⊢
          exact hnb.persist_floor i row inc hrow hne
        persist_at_una := fun i row' inc ha hne => by
          obtain ⟨row, hrow, rfl⟩ := active_back (b := b) hiff ha
          obtain ⟨o, c, heq⟩ := walkRow_eq b row
          rw [heq] at hne ⊢
          exact hnb.persist_at_una i row inc hrow hne
        time_wait_exact := fun i row' inc ha htw => by
          obtain ⟨row, hrow, rfl⟩ := active_back (b := b) hiff ha
          obtain ⟨o, c, heq⟩ := walkRow_eq b row
          rw [heq] at htw ⊢
          exact hnb.time_wait_exact i row inc hrow htw
        time_wait_only := fun i row' hs hne => by
          obtain ⟨row, hrow, rfl⟩ := slot_back (b := b) hiff hs
          obtain ⟨o, c, heq⟩ := walkRow_eq b row
          rw [heq] at hne ⊢
          exact hnb.time_wait_only i row hrow hne
        user_timeout_valid := fun i row' hs hne => by
          obtain ⟨row, hrow, rfl⟩ := slot_back (b := b) hiff hs
          obtain ⟨o, c, heq⟩ := walkRow_eq b row
          rw [heq] at hne ⊢
          exact hnb.user_timeout_valid i row hrow hne
        idle_positive_and_eligible := fun i row' hs hne => by
          obtain ⟨row, hrow, rfl⟩ := slot_back (b := b) hiff hs
          obtain ⟨o, c, heq⟩ := walkRow_eq b row
          rw [heq] at hne ⊢
          exact hnb.idle_positive_and_eligible i row hrow hne
        idle_deadlines_exact := fun i row' hs => by
          obtain ⟨row, hrow, rfl⟩ := slot_back (b := b) hiff hs
          obtain ⟨o, c, heq⟩ := walkRow_eq b row
          rw [heq]
          exact hnb.idle_deadlines_exact i row hrow
        rtt_min_floor := fun i row' hs => by
          obtain ⟨row, hrow, rfl⟩ := slot_back (b := b) hiff hs
          obtain ⟨o, c, heq⟩ := walkRow_eq b row
          rw [heq]
          exact hnb.rtt_min_floor i row hrow
        timers_wake_eq := fun i row' hs => by
          obtain ⟨row, hrow, rfl⟩ := slot_back (b := b) hiff hs
          obtain ⟨o, c, heq⟩ := walkRow_eq b row
          rw [heq]
          exact hnb.timers_wake_eq i row hrow }
  · -- DueInv
    exact
      { owed_conn_replies := fun i row' inc ha hne => by
          obtain ⟨row, hrow, rfl⟩ := active_back (b := b) hiff ha
          exact walkRow_ready b row (hdue.owed_conn_replies i row inc hrow hne)
        active_open_syn_due := fun i row' inc ha hst hnx => by
          obtain ⟨row, hrow, rfl⟩ := active_back (b := b) hiff ha
          obtain ⟨o, c, heq⟩ := walkRow_eq b row
          have hready := walkRow_ready b row
          rw [heq] at hst hnx hready ⊢
          exact (hdue.active_open_syn_due i row inc hrow hst hnx).imp_left hready
        unsent_progress := fun i row' inc ha h4 hns hbuf hum => by
          obtain ⟨row, hrow, rfl⟩ := active_back (b := b) hiff ha
          obtain ⟨o, c, heq⟩ := walkRow_eq b row
          have hready := walkRow_ready b row
          rw [heq] at h4 hns hbuf hum hready ⊢
          rcases hdue.unsent_progress i row inc hrow h4 hns hbuf hum with hr | hp | hfar
          · exact Or.inl (hready hr)
          · exact Or.inr (Or.inl hp)
          · exact Or.inr (Or.inr hfar)
        ack_deadline_armed := fun i row' inc idx rx ha hrx hneed hnot => by
          obtain ⟨row, hrow, rfl⟩ := active_back (b := b) hiff ha
          obtain ⟨hs1, hs2, hs3, hr⟩ := hdue.ack_deadline_armed i row inc idx rx hrow hrx hneed hnot
          have howes := walkRow_owes b row
          have hdef := walkRow_owes_of_deferred b row
          rw [walkRow_id]
          by_cases hb : b = true
          · obtain ⟨o, c, heq⟩ := walkRow_eq b row
            rw [heq] at howes hdef ⊢
            refine ⟨hs1, hs2, hs3, ?_⟩
            rcases hr with ⟨ha1, ha2⟩ | ⟨ha1, ha2, -⟩ | ha3
            · exact Or.inl ⟨ha1, howes ha2⟩
            · exact Or.inl ⟨ha1, hdef hb ha2⟩
            · exact Or.inr (Or.inr ha3)
          · have hb' : b = false := by rwa [Bool.not_eq_true] at hb
            rw [hb', walkRow_false]
            exact ⟨hs1, hs2, hs3, hr⟩
        unacked_rto_armed := fun i row' inc t0 ha ht0 => by
          obtain ⟨row, hrow, rfl⟩ := active_back (b := b) hiff ha
          obtain ⟨hlt, hr⟩ := hdue.unacked_rto_armed i row inc t0 hrow ht0
          have hready := walkRow_ready b row
          obtain ⟨o, c, heq⟩ := walkRow_eq b row
          rw [heq] at hready ⊢
          rcases hr with hr | hr | hr
          · exact ⟨hlt, Or.inl (hready hr)⟩
          · exact ⟨hlt, Or.inr (Or.inl hr)⟩
          · exact ⟨hlt, Or.inr (Or.inr hr)⟩
        unacked_retransmit_armed := fun i row' inc ha hlt => by
          obtain ⟨row, hrow, rfl⟩ := active_back (b := b) hiff ha
          have hready := walkRow_ready b row
          obtain ⟨o, c, heq⟩ := walkRow_eq b row
          rw [heq] at hlt hready ⊢
          rcases hdue.unacked_retransmit_armed i row inc hrow hlt with hr | hr | hr
          · exact Or.inl hr
          · exact Or.inr (Or.inl hr)
          · exact Or.inr (Or.inr hr)
        zwp_armed := fun i row' inc bb ha hpw hlen => by
          obtain ⟨row, hrow, rfl⟩ := active_back (b := b) hiff ha
          have hready := walkRow_ready b row
          obtain ⟨o, c, heq⟩ := walkRow_eq b row
          rw [heq] at hlen hready ⊢
          obtain ⟨hz1, hz2⟩ := hdue.zwp_armed i row inc bb hrow hpw hlen
          exact ⟨fun he => (hz1 he).imp_left hready, fun hl => (hz2 hl).imp_left hready⟩
        fin_queued_progress := fun i row' inc ha hfin => by
          obtain ⟨row, hrow, rfl⟩ := active_back (b := b) hiff ha
          have hready := walkRow_ready b row
          obtain ⟨o, c, heq⟩ := walkRow_eq b row
          rw [heq] at hfin hready ⊢
          exact (hdue.fin_queued_progress i row inc hrow hfin).imp_left hready
        fin_queued_ready := fun i row' inc ha hfin hum hlen hfree => by
          obtain ⟨row, hrow, rfl⟩ := active_back (b := b) hiff ha
          have hready := walkRow_ready b row
          obtain ⟨o, c, heq⟩ := walkRow_eq b row
          rw [heq] at hfin hum hlen hfree hready ⊢
          exact hready (hdue.fin_queued_ready i row inc hrow hfin hum hlen hfree)
        pending_reset_tracked := fun i row' hs hne => by
          obtain ⟨row, hrow, rfl⟩ := slot_back (b := b) hiff hs
          rw [walkRow_reset] at hne
          exact walkRow_owes b row (hdue.pending_reset_tracked i row hrow hne)
        pending_report_pullable := fun i row' inc ha hnp => by
          obtain ⟨row, hrow, rfl⟩ := active_back (b := b) hiff ha
          rw [walkRow_reports]
          exact hdue.pending_report_pullable i row inc hrow hnp }

/-- The `unblocked_step` field of `TcpLayerTopAssembly.Phase4Timers`. -/
theorem unblocked_step {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (hRel : TcpTopRel mem laws config key s l h) :
    ∃ s', (tcpTakes mem).LayerInst.unblocked s = ok s' ∧
      TcpTopRel mem laws config key s' l h := by
  rw [unblocked_spec]
  split
  · exact clear_deferred_keeps hRel
  · exact ⟨s, rfl, hRel⟩

#print axioms unblocked_step

end Keep

end TcpLayerTopTimersDeferred

namespace TcpLayerTopTimersBurstHost

open TcpLayerTopTimersBurstRows

/-- Row invariants shared by the deferred walk and the timer offer proofs. -/
structure BurstRowWf {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    (lwE : PoolProofs.Lawful eR eM) (clk : U64) (row : conn.Conn Bf Rn) : Prop where
  ka_ms_ok : HasFourTuple row.state → row.state ≠ .TimeWait → row.keep_alive_ms = seq.FAR ∨ 1 ≤ row.keep_alive_ms.val
  ut_ms_ok : HasFourTuple row.state → row.state ≠ .TimeWait → row.user_timeout_ms = seq.FAR ∨ 1 ≤ row.user_timeout_ms.val
  idle_off_iff : row.idle = conn.Idle.Off ↔ (row.keep_alive_ms = seq.FAR ∧ row.user_timeout_ms = seq.FAR)
  idle_off_ka : row.idle = conn.Idle.Off → row.keep_alive_at = seq.FAR
  closed_wake : row.state = .Closed → row.timers.wake = seq.FAR
  listen_wake : row.state = .Listen → row.timers.wake = seq.FAR
  reopen_tw : ∀ {saved : conn.Incarnation},
    row.state = .SynReceived → row.reopen.from_tw = true → row.reopen.saved = some saved →
    SavedBurstRowWf saved
  idle_exact : row.timers.idle.val = min row.keep_alive_at.val row.user_timeout_at.val ∧
    (row.idle = conn.Idle.Off → row.keep_alive_at = seq.FAR ∧ row.user_timeout_at = seq.FAR) ∧
    (row.idle = conn.Idle.On →
      row.keep_alive_at.val = keepAliveDeadline row ∧
      row.user_timeout_at.val = userTimeoutDeadline row)
  ft : HasFourTuple row.state →
    ColdTxSound row ∧
    row.send.iss.val ≤ row.send.una.val ∧
    row.send.iss.val ≤ row.send.next.val ∧
    (row.state ≠ .SynSent ∧ row.state ≠ .SynReceived → row.send.una.val ≤ row.send.next.val) ∧
    row.send.next.val ≤ row.send.max.val ∧
    row.send.una.val ≤ row.send.max.val ∧
    row.send.max.val < seq.LIMIT.val ∧
    (RttProofs.config row.rtt_config).Valid ∧
    (RttProofs.tcp row.rtt).Bounded ∧
    1000 ≤ row.rtt.rto.val ∧
    1000 ≤ row.rtt_config.minimum.val ∧
    row.keep_alive_from.val ≤ clk.val ∧
    IdleDeadlineOk row ∧
    TxChecksumAndMtuOk row ∧
    (row.state ≠ .SynSent ∧ row.state ≠ .SynReceived ∧ row.state ≠ .TimeWait → row.resend = conn.Resend.Lost →
      ∃ lw : PoolProofs.Lawful eR eM,
        TcpProtoSpec.SackRecovery.Apart (TcpLayerSackInv.boardOf (lw.view row.sacked.rows) row.sacked.len) ∧
        ∀ r ∈ TcpLayerSackInv.boardOf (lw.view row.sacked.rows) row.sacked.len, r.2 ≤ row.send.max.val)
  now_le : row.now.val ≤ clk.val
  rto_cap : HasFourTuple row.state → ∀ cap,
    (RttProofs.config row.rtt_config).maximum = some cap → row.rtt.rto.val ≤ cap

variable {M Bf Rn Rw Ow : Type}

theorem burstRowWf_of_rel {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (hRel : TcpTopRel mem laws config key s l h)
    {i : Usize} {row : conn.Conn Bf Rn}
    (hslot : SlotSome mem s i row) :
    BurstRowWf (runsLaw laws) s.clock row := by
  obtain ⟨cs, _, hRows, hNb, _⟩ := hRel.witness
  have hwf := hRows.slot_wf i row hslot
  have hcm := hRows.cold_mask_sound i row hslot
  have hnow_le := hRel.clock_inv.row_now_le i row hslot
  have hmin := (hNb.rtt_min_floor i row hslot).1
  have hde := hNb.idle_deadlines_exact i row hslot
  have hidle_iff := hwf.idle_off_iff
  have hft_all := hwf.connected
  have hiss_una : HasFourTuple row.state → row.send.iss.val ≤ row.send.una.val := fun hft =>
    (hft_all hft).iss_le_una
  have hid : IdleDeadlineOk row := by
    refine ⟨hde.1, ?_, ?_, ?_⟩
    · apply Nat.le_of_eq
      apply Eq.trans _ (kaDeadline_eq_keepAliveDeadline row).symm
      cases hi : row.idle with
      | Off =>
        calc
          row.keep_alive_at.val = seq.FAR.val := congrArg UScalar.val (hde.2.2.1 hi).1
          _ = keepAliveDeadline row := by simp [keepAliveDeadline, (hidle_iff.1 hi).1]
      | On => exact (hde.2.2.2.1 hi).1
    · apply Nat.le_of_eq
      apply Eq.trans _ (utDeadline_eq_userTimeoutDeadline row hiss_una).symm
      cases hi : row.idle with
      | Off =>
        calc
          row.user_timeout_at.val = seq.FAR.val := congrArg UScalar.val (hde.2.2.1 hi).2.1
          _ = userTimeoutDeadline row := by simp [userTimeoutDeadline, (hidle_iff.1 hi).2]
      | On => exact (hde.2.2.2.1 hi).2
    · intro _ ho
      cases hi : row.idle with
      | On => exact hi
      | Off =>
        have impossible := (hde.2.2.1 hi).2.2.symm.trans ho
        cases impossible
  have hreopen_tw : ∀ {saved : conn.Incarnation},
      row.state = .SynReceived → row.reopen.from_tw = true → row.reopen.saved = some saved →
      SavedBurstRowWf saved := by
    intro saved hsr hftw hsaved
    have hft_sr : HasFourTuple row.state := by rw [hsr]; trivial
    obtain ⟨inc, hlast, hmatch, _⟩ := (hft_all hft_sr).matched
    have hact_inc : ActiveRowInc mem laws s cs l i row inc :=
      ⟨hslot, (by rw [hsr]; intro hc; cases hc), hlast, hmatch⟩
    obtain ⟨_, _, old, _, _, hold, _, hbody, -⟩ :=
      hRows.reopen_saved_sync i row inc hact_inc hftw
    have equal : saved = old := Option.some.inj (hsaved.symm.trans hold)
    subst old
    unfold TcpLayerTopTimersTickSlot.ReopenBody at hbody
    rcases hbody with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, hiss, hmax, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, hbnd, hrto, hceil, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      huna, hnext, _, _, _, _, _, _, _, native, _⟩
    exact ⟨Nat.le_of_lt hiss, by omega,
      hbnd, hrto, hceil, huna, hnext, ⟨_, native⟩⟩
  refine ⟨fun _ _ => ?_, fun _ _ => ?_, hidle_iff, fun hi => (hde.2.2.1 hi).1,
    fun hcl => (hwf.closed hcl).2.1,
    fun hli => (hwf.listener hli).1,
    hreopen_tw, ⟨hde.1, fun hi => ⟨(hde.2.2.1 hi).1, (hde.2.2.1 hi).2.1⟩, hde.2.2.2.1⟩, fun hft => ?_, hnow_le, ?_⟩
  · rcases hwf.keep_alive_ms_ok with h1 | ⟨h1, _⟩
    · exact Or.inl h1
    · exact Or.inr h1
  · rcases hwf.user_timeout_ms_ok with h1 | ⟨h1, _⟩
    · exact Or.inl h1
    · exact Or.inr h1
  · have w := hft_all hft
    have h_iu := w.iss_le_una
    have h_un := w.una_le_next
    have h_nm := w.next_le_max
    have h_ml := w.max_lt_limit
    have h_ka := w.keep_alive_from
    have hsb := TcpLayerSackInv.hlost_of_sack_inv (runsLaw laws) hwf.sack_board
    exact ⟨hcm.1, h_iu, le_trans h_iu h_un, fun _ => h_un, h_nm, le_trans h_un h_nm, h_ml,
      w.config_valid, w.estimate_bounded, w.rto_min, hmin, le_trans h_ka hnow_le, hid, w.tx_checksum_mtu,
      fun _ hl => hsb hl⟩
  · intro hft
    have cap := (hft_all hft).rto_max
    exact rto_le_standard_cap row.rtt_config row.rtt.rto.val
      (hNb.rtt_min_floor i row hslot).2 cap

theorem walkRow_preserves_wf {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    (clk : U64) (b : Bool) (r : conn.Conn Bf Rn) (hwf : BurstRowWf lwE clk r) :
    BurstRowWf lwE clk (TcpLayerTopTimersDeferred.walkRow b r) := by
  unfold TcpLayerTopTimersDeferred.walkRow
  split
  · unfold TcpLayerTopTimersDeferred.clrRow
    split
    · refine ⟨hwf.ka_ms_ok, hwf.ut_ms_ok, hwf.idle_off_iff, hwf.idle_off_ka, hwf.closed_wake, hwf.listen_wake,
        hwf.reopen_tw, hwf.idle_exact, fun hft => ?_, hwf.now_le, hwf.rto_cap⟩
      obtain ⟨a1, a2, a2', a3, a4, a4', a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := hwf.ft hft
      refine ⟨fun hct => ?_, a2, a2', a3, a4, a4', a5, a6, a7, a8, a9, a10, a11, a12, a13⟩
      change ((r.cold_mask &&& ~~~conn.COLD_DEFERRED).val &&& conn.COLD_TX.val) ≠ 0
      have hbit : ((r.cold_mask &&& ~~~conn.COLD_DEFERRED) &&& conn.COLD_TX).bv =
          (r.cold_mask &&& conn.COLD_TX).bv := by
        apply BitVec.eq_of_getElem_eq; intro k hk
        simp only [UScalar.bv_and, UScalar.bv_not, BitVec.getElem_and, BitVec.getElem_not]
        have htx : ∀ m : Fin 8, conn.COLD_TX.bv[m.val]'(m.isLt) = decide (m.val = 0) := by unfold conn.COLD_TX; decide
        have hdef : ∀ m : Fin 8, conn.COLD_DEFERRED.bv[m.val]'(m.isLt) = decide (m.val = 2) := by unfold conn.COLD_DEFERRED; decide
        rw [htx ⟨k, hk⟩, hdef ⟨k, hk⟩]
        by_cases hk0 : k = 0
        · subst hk0; simp
        · simp [hk0]
      have hv : ((r.cold_mask &&& ~~~conn.COLD_DEFERRED) &&& conn.COLD_TX).val =
          (r.cold_mask &&& conn.COLD_TX).val := congrArg BitVec.toNat hbit
      rw [UScalar.val_and] at hv
      rw [UScalar.val_and (r.cold_mask) conn.COLD_TX] at hv
      rw [hv]; exact a1 hct
    · exact hwf
  · exact hwf

end TcpLayerTopTimersBurstHost
