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
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.ClockFrame
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Start.ResetClosedInPlaceSpec
import TcpLayer.Inv.TopInv.RowsInvKeep

/-! # A place's row changes for a fresh one, or a clean CLOSED one goes

`swap_keeps`: `TcpTopInvPlus` holds after a step that changes only the host's
rows and its prepared choice, when every row the new table holds is the row
the old table held in the same place or a fresh CLOSED row
(`TcpLayerTopStart.InitialRowFacts`), and every row the old table held is
still there or was a CLOSED row that owes no reset and has no report pending
(`ClosedClean`). The log, what crossed, the names and the host's generation are
unchanged. No clause of the invariant reads `prepared`.

The RFC reading does not tell an empty place from a CLOSED row: every clause
about a connection's log reads only rows that are not CLOSED
(`ActiveRowInc`, `ActiveRowOwns`), so seating a fresh row and taking out a
clean CLOSED one change none of them.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus TcpLayerTopStart

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerSeat

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- A CLOSED row that owes no reset and has no report pending. -/
structure ClosedClean {Bf Rn : Type} (row : conn.Conn Bf Rn) : Prop where
  closed : row.state = .Closed
  reset : row.reset = .None
  pending : row.reports.pending = false

/-- A fresh row has no report to give. -/
theorem _root_.TcpLayerTopStart.InitialRowFacts.no_reports {row : conn.Conn Bf Rn}
    (f : InitialRowFacts laws config row) : rowPendingReports row = [] := by
  simp [rowPendingReports, f.reports, conn.Reports.EMPTY, conn.IcmpReport.NONE]

theorem swap_keeps {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (t : Rw) (p : Prepared)
    (H : TcpTopInvPlus mem laws config key s l h)
    (count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (added : ∀ j r, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t j = ok (some r) →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j = ok (some r) ∨
        InitialRowFacts laws config r)
    (removed : ∀ j r, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j = ok (some r) →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t j = ok (some r) ∨ ClosedClean r) :
    TcpTopInvPlus mem laws config key { s with rows := t, prepared := p } l h := by
  let s' : Tcp M Bf Rn Rw Ow := { s with rows := t, prepared := p }
  have back : ∀ j r, SlotSome mem s' j r → SlotSome mem s j r ∨ InitialRowFacts laws config r := by
    rintro j r ⟨n, hn, hlt, hr⟩
    rcases added j r hr with hr0 | hf
    · exact Or.inl ⟨n, by rw [← count]; exact hn, hlt, hr0⟩
    · exact Or.inr hf
  have fwd : ∀ j r, SlotSome mem s j r → SlotSome mem s' j r ∨ ClosedClean r := by
    rintro j r ⟨n, hn, hlt, hr⟩
    rcases removed j r hr with hr1 | hc
    · exact Or.inl ⟨n, by rw [show s'.rows = t from rfl, count]; exact hn, hlt, hr1⟩
    · exact Or.inr hc
  have active_back : ∀ cs j r c, ActiveRowInc mem laws s' cs l j r c → ActiveRowInc mem laws s cs l j r c := by
    rintro cs j r c ⟨hs, hne, hlast, hm⟩
    rcases back j r hs with hs0 | hf
    · exact ⟨hs0, hne, hlast, hm⟩
    · exact absurd hf.state hne
  have owns_back : ∀ nm c, ActiveRowOwns mem laws s l nm c → ActiveRowOwns mem laws s' l nm c := by
    rintro nm c ⟨j, r, hs, hne, hid, hm⟩
    rcases fwd j r hs with hs1 | hc
    · exact ⟨j, r, hs1, hne, hid, hm⟩
    · exact absurd hc.closed hne
  have hq := H.host_queue
  obtain ⟨cs, hR, ⟨hRows, hRec⟩, hNB, hDue⟩ := H.witness
  refine ⟨H.kept, ?_, ?_, ⟨cs, hR, ⟨?_, ?_⟩, ?_, ?_⟩, H.no_wire_close, H.no_rtt_cleared,
    H.open_first⟩
  · -- ClockInv: only the rows change.
    refine H.clock_inv.frame [.rows] ?_ ?_
    · clock_same
    · clock_rest
      case row_now_le =>
        intro i r hs
        rcases back i r hs with hs0 | hf
        · exact H.clock_inv.row_now_le i r hs0
        · simp [hf.now]
      case row_ecn_hold_clock =>
        intro i r hs
        rcases back i r hs with hs0 | hf
        · exact H.clock_inv.row_ecn_hold_clock i r hs0
        · intro four
          rw [hf.state] at four
          exact False.elim four
      case row_fresh_isn =>
        intro i r hs
        rcases back i r hs with hs0 | hf
        · exact H.clock_inv.row_fresh_isn i r hs0
        · exact FreshIsnClock.of_closed hf.state
  · -- HostQueueInv
    obtain ⟨ost, host, hlen, hring, hnd, haborts, hrows⟩ := hq.owed_match
    obtain ⟨prs, hprs, hprs_nd, hprs_iff, hprs_mem⟩ := hq.pending_reports_match
    exact
      { owed_match := ⟨ost, host, hlen, hring, hnd,
          (fun nm entry hin => by
            obtain ⟨i, r, ends, sq, tos, hop, tp, tv, te, hs, hid, hrst, hm⟩ := haborts nm entry hin
            rcases fwd i r hs with hs1 | hc
            · exact ⟨i, r, ends, sq, tos, hop, tp, tv, te, hs1, hid, hrst, hm⟩
            · rw [hc.reset] at hrst; cases hrst),
          fun i r ends sq tos hop tp tv te hs hrst => by
            rcases back i r hs with hs0 | hf
            · exact hrows i r ends sq tos hop tp tv te hs0 hrst
            · rw [hf.reset] at hrst; cases hrst⟩
        deferred_rows_sync := fun ⟨i, r, hs, hne, hbit⟩ => by
          rcases back i r hs with hs0 | hf
          · exact hq.deferred_rows_sync ⟨i, r, hs0, hne, hbit⟩
          · exact absurd hf.state hne
        deferred_row_logged := fun i r hs hne hbit => by
          rcases back i r hs with hs0 | hf
          · exact hq.deferred_row_logged i r hs0 hne hbit
          · exact absurd hf.state hne
        deferred_tw_live := fun i r hs hne hbit => by
          rcases back i r hs with hs0 | hf
          · exact hq.deferred_tw_live i r hs0 hne hbit
          · exact absurd hf.state hne
        deferred_owed_imp := hq.deferred_owed_imp
        deferred_mask_bits := hq.deferred_mask_bits
        deferred_at_far := hq.deferred_at_far
        reports_owed_sound := fun h0 i r hs => by
          rcases back i r hs with hs0 | hf
          · exact hq.reports_owed_sound h0 i r hs0
          · rw [hf.reports]; simp [conn.Reports.EMPTY]
        advice_owed_sound := fun h0 i r hs => by
          rcases back i r hs with hs0 | hf
          · exact hq.advice_owed_sound h0 i r hs0
          · rw [hf.retrans]; simp [conn.RetransLimits.DEFAULT]
        pending_reports_match := ⟨prs, hprs, hprs_nd,
          fun i r hs => by
            rcases back i r hs with hs0 | hf
            · exact hprs_iff i r hs0
            · rw [hf.no_reports, hf.reports]; simp [conn.Reports.EMPTY],
          fun nm rp => by
            rw [hprs_mem nm rp]
            constructor
            · rintro ⟨i, r, hs, hid, hr⟩
              rcases fwd i r hs with hs1 | hc
              · exact ⟨i, r, hs1, hid, hr⟩
              · have hnone : rowPendingReports r = [] := by
                  by_contra hne
                  have := (hprs_iff i r hs).mpr hne
                  rw [hc.pending] at this; cases this
                rw [hnone] at hr; cases hr
            · rintro ⟨i, r, hs, hid, hr⟩
              rcases back i r hs with hs0 | hf
              · exact ⟨i, r, hs0, hid, hr⟩
              · rw [hf.no_reports] at hr; cases hr⟩ }
  · -- RowsInv
    exact
      (hRows.keep (fun _ _ hg => hg)
      { count_ok := by obtain ⟨n, hn, hle⟩ := hRows.count_ok; exact ⟨n, by rw [← count] at hn; exact hn, hle⟩
        cold_mask_sound := fun i r hs => by
          rcases back i r hs with hs0 | hf
          · exact hRows.cold_mask_sound i r hs0
          · exact hf.cold_mask_sound
        live_no_reset := fun i r hs hne => by
          rcases back i r hs with hs0 | hf
          · exact hRows.live_no_reset i r hs0 hne
          · exact hf.reset
        live_no_close_report := fun i r hs hne => by
          rcases back i r hs with hs0 | hf
          · exact hRows.live_no_close_report i r hs0 hne
          · exact absurd hf.state hne
        est_fin_none := fun i r hs hest => by
          rcases back i r hs with hs0 | hf
          · exact hRows.est_fin_none i r hs0 hest
          · rw [hf.state] at hest; cases hest
        est_recv_fin := fun i r hs hest => by
          rcases back i r hs with hs0 | hf
          · exact hRows.est_recv_fin i r hs0 hest
          · rw [hf.state] at hest; cases hest
        rx_shift_eq := fun i r hs => by
          rcases back i r hs with hs0 | hf
          · exact hRows.rx_shift_eq i r hs0
          · exact hf.receive_shift
        retrans_limits_wf := fun i r hs => by
          rcases back i r hs with hs0 | hf
          · exact hRows.retrans_limits_wf i r hs0
          · rw [hf.retrans]
            unfold conn.RetransLimits.DEFAULT conn.MIN_R2_SYN_MS
            rfl
        syn_una_iss_sync := fun i r hs hft => by
          rcases back i r hs with hs0 | hf
          · exact hRows.syn_una_iss_sync i r hs0 hft
          · rw [hf.state] at hft; exact False.elim hft
        ts_offset_sync := fun i r hs hft => by
          rcases back i r hs with hs0 | hf
          · exact hRows.ts_offset_sync i r hs0 hft
          · rw [hf.state] at hft; exact False.elim hft
        receive_shift_sync := fun i r hs hft => by
          rcases back i r hs with hs0 | hf
          · exact hRows.receive_shift_sync i r hs0 hft
          · rw [hf.state] at hft; exact False.elim hft
        pre_sync_clean := fun i r hs => by
          rcases back i r hs with hs0 | hf
          · exact hRows.pre_sync_clean i r hs0
          · simp [hf.state, hf.receive_span]
        send_max_le_buf := fun i r hs hft => by
          rcases back i r hs with hs0 | hf
          · exact hRows.send_max_le_buf i r hs0 hft
          · rw [hf.state] at hft; exact False.elim hft
        reopen_no_syn_data := hRows.reopen_no_syn_data
        listen_start_clean := hRows.listen_start_clean
        all_syns_ws := hRows.all_syns_ws
        slot_wf := fun i r hs => by
          rcases back i r hs with hs0 | facts
          · exact hRows.slot_wf i r hs0
          · refine ⟨facts.recv_ring, facts.send_ring, facts.recv_capacity, facts.send_capacity,
              facts.early_capacity, facts.sack_capacity, facts.sack_board, facts.early_runs,
              ?_, ?_, Or.inl facts.keep_alive_ms, Or.inl facts.user_timeout_ms,
              by simp [facts.idle, facts.keep_alive_ms, facts.user_timeout_ms], ?_, ?_, ?_⟩
            · rw [facts.ack_delay]; decide
            · rw [facts.default_settings.1, facts.default_settings.2]
              unfold conn.ChallengeLimit.DEFAULT conn.Settings.DEFAULT conn.DEFAULT_CHALLENGE_LIMIT
              decide
            · intro _
              exact ⟨by rw [facts.owes, facts.reset],
                by rw [facts.timers]; simp [conn.Timers.NONE],
                by rw [facts.cold_mask]; simp [conn.COLD_DEFERRED]⟩
            · intro hlis; rw [facts.state] at hlis; cases hlis
            · intro hft; rw [facts.state] at hft; exact False.elim hft
        closed_inc_ended := fun nm hnm c hc hno =>
          hRows.closed_inc_ended nm hnm c hc (fun ho => hno (owns_back nm c ho))
        unique_tcb := fun i j r1 r2 hij hs1 hs2 hf1 hf2 => by
          rcases back i r1 hs1 with h1 | f1
          · rcases back j r2 hs2 with h2 | f2
            · exact hRows.unique_tcb i j r1 r2 hij h1 h2 hf1 hf2
            · rw [f2.state] at hf2; exact False.elim hf2
          · rw [f1.state] at hf1; exact False.elim hf1
        unique_listen := fun i j r1 r2 hij hs1 hs2 hl1 hl2 hport => by
          rcases back i r1 hs1 with h1 | f1
          · rcases back j r2 hs2 with h2 | f2
            · exact hRows.unique_listen i j r1 r2 hij h1 h2 hl1 hl2 hport
            · rw [f2.state] at hl2; cases hl2
          · rw [f1.state] at hl1; cases hl1
        reopen_saved_sync := fun i r c ha =>
          hRows.reopen_saved_sync i r c (active_back cs i r c ha) })
  · -- RecordsInv
    intro i r hs
    rcases back i r hs with hs0 | hf
    · exact hRec i r hs0
    · exact LastRecords.of_not_four (fun four => by rw [hf.state] at four; exact four)
  · -- NotBeforeInv
    exact
      { rto_floor := fun i r c ha => hNB.rto_floor i r c (active_back cs i r c ha)
        persist_floor := fun i r c ha => hNB.persist_floor i r c (active_back cs i r c ha)
        persist_at_una := fun i r c ha => hNB.persist_at_una i r c (active_back cs i r c ha)
        time_wait_exact := fun i r c ha => hNB.time_wait_exact i r c (active_back cs i r c ha)
        time_wait_only := fun i r hs hne => by
          rcases back i r hs with hs0 | hf
          · exact hNB.time_wait_only i r hs0 hne
          · exact ⟨by rw [hf.timers]; simp [conn.Timers.NONE], hf.tw_at_far⟩
        user_timeout_valid := fun i r hs hne => by
          rcases back i r hs with hs0 | hf
          · exact hNB.user_timeout_valid i r hs0 hne
          · exact absurd hf.user_timeout_at hne
        idle_positive_and_eligible := fun i r hs hne => by
          rcases back i r hs with hs0 | hf
          · exact hNB.idle_positive_and_eligible i r hs0 hne
          · rw [hf.timers] at hne; simp [conn.Timers.NONE] at hne
        idle_deadlines_exact := fun i r hs => by
          rcases back i r hs with hs0 | hf
          · exact hNB.idle_deadlines_exact i r hs0
          · exact ⟨by rw [hf.timers, hf.keep_alive_at, hf.user_timeout_at]; simp [conn.Timers.NONE],
              fun _ => hf.keep_alive_owed, fun _ => ⟨hf.keep_alive_at, hf.user_timeout_at, hf.keep_alive_owed⟩,
              fun hon => (by rw [hf.idle] at hon; cases hon), KaOwedDue.of_no hf.keep_alive_owed⟩
        rtt_min_floor := fun i r hs => by
          rcases back i r hs with hs0 | hf
          · exact hNB.rtt_min_floor i r hs0
          · exact ⟨by rw [hf.rtt_config]; decide, hf.rtt_config⟩
        timers_wake_eq := fun i r hs => by
          rcases back i r hs with hs0 | hf
          · exact hNB.timers_wake_eq i r hs0
          · rw [hf.timers]; simp [conn.Timers.NONE] }
  · -- DueInv
    exact
      { owed_conn_replies := fun i r c ha => hDue.owed_conn_replies i r c (active_back cs i r c ha)
        active_open_syn_due := fun i r c ha => hDue.active_open_syn_due i r c (active_back cs i r c ha)
        ack_deadline_armed := fun i r c idx rx ha =>
          hDue.ack_deadline_armed i r c idx rx (active_back cs i r c ha)
        unacked_rto_armed := fun i r c t0 ha => hDue.unacked_rto_armed i r c t0 (active_back cs i r c ha)
        unacked_retransmit_armed := fun i r c ha =>
          hDue.unacked_retransmit_armed i r c (active_back cs i r c ha)
        zwp_armed := fun i r c b ha => hDue.zwp_armed i r c b (active_back cs i r c ha)
        fin_queued_progress := fun i r c ha => hDue.fin_queued_progress i r c (active_back cs i r c ha)
        fin_queued_ready := fun i r c ha => hDue.fin_queued_ready i r c (active_back cs i r c ha)
        unsent_progress := fun i r c ha => hDue.unsent_progress i r c (active_back cs i r c ha)
        pending_reset_tracked := fun i r hs hne => by
          rcases back i r hs with hs0 | hf
          · exact hDue.pending_reset_tracked i r hs0 hne
          · exact absurd hf.reset hne
        pending_report_pullable := fun i r c ha =>
          hDue.pending_report_pullable i r c (active_back cs i r c ha) }

#print axioms swap_keeps

end TcpLayerSeat
