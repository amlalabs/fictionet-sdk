import TcpLayerTopRowsInvPlus
import TcpLayerTopRowsInvPlusKit
import TcpLayerTopRowsInvPlusSteps
import TcpLayerTopRowsInvPlusTimers
import TcpLayerTopRowsInvPlusReturns
import TcpLayerTopRowsInvPlusSynEmit
import TcpLayerTopRowsInvPlusSynRto
import TcpLayerTopRowPathNative
import TcpLayerTopTimersDeferred
import TcpLayerTopTimersChosen
import TcpLayerTopTimersReset
import TcpLayerTopTimersProgressWrap
import TcpLayerTopTimersColdReset
import TcpLayerTopTimersRowDeferred
import TcpLayerTopTimersOfferRow
import TcpLayerTopTimersOfferRowInputs
import TcpLayerTopTimersIdleRestart
import TcpLayerTopTimersTickRtoOk
import TcpLayerTopTimersTickRecordInputs
import TcpLayerTopTimersTickResidual
import TcpLayerTopTimersTickHeldFuture
import TcpLayerTopTimersRowEmit
import TcpLayerTopTimersRowEmitInputs
import TcpLayerTopTimersEmitSent
import TcpLayerTopTimersPrepareCompose
import TcpLayerTopTimersFinished
import TcpLayerTopPhases
import TcpLayerTopTimersRowEmitResidual

/-! # Phase 4: `RowsInvPlus` & `TcpTopInvPlus` Preservation (`TcpLayerTopRowsInvPlusPrepare`)

Proves `RecordsInv` / `RowsInvPlus` / `TcpTopInvPlus` preservation across the Phase 4
timer, selection, emission, deferral, and refusal lifecycle:

1. **Clock Step, Deferral Clearing, & `Layer.unblocked` (`Section 1`):**
   * `step_clock_records_step`, `step_clock_plus`: unconditional `RecordsStep` and
     `TcpTopInvPlus` preservation across `Tcp.step_clock`.
   * `walkRow_rowRecords`, `walkRow_lastRecords`, `recordsInv_clear_deferred`,
     `clear_deferred_records_step`, `clear_deferred_keeps_plus`: unconditional
     preservation across `Tcp.clear_deferred`.
   * `unblocked_step_plus` & `unblocked_records_preserved`: unconditional
     `TcpTopInvPlus` preservation across `Layer.unblocked` (discharging both
     `Phase4TimersPlus.unblocked_step` and `RecordsPreserved.unblocked`).

2. **Queued & Pending `.Reset` Lifecycle (`Section 2`):**
   * `deferred_reset_plus`, `emit_reset_plus`, `unsent_reset_plus`,
     `offer_reset_plus`, `offer_tail_reset_or_quiet_plus`: unconditional
     `TcpTopInvPlus` preservation across `Layer.deferred`, `Layer.emit`,
     `Layer.unsent`, `Tcp.offer_reset`, and quiet/reset `offerTail` on `.Reset`.
   * `prepare_selected_reset_plus`, `prepare_owed_reset_step_plus`,
     `timerResetColdFallback_plus`: unconditional `TcpTopInvPlus` continuations for
     immediate owed resets and cold-scan reset fallback.

3. **`Layer.deferred` on `Prepared.Row at_` (`Section 3`):**
   * `deferRow_unchanged_rowRecords` & `deferRow_first_rowRecords`: unconditional
     `RowRecords` / `LastRecords` preservation across both `canArmDeferredFirst = false`
     (`deferRow row`) and `canArmDeferredFirst = true` (`RowRecovery.lowerDeferred`).
   * `deferred_row_plus` & `timerRowDeferred_plus`: **100% unconditional**
     `TcpTopInvPlus` preservation across `Layer.deferred` on `Prepared.Row at_`
     (deriving `deferredRtoOrigin = none` directly from `RowRecovery.handoff_sync`
     and wiring `TcpLayerTopTimersReset.deferred_row_first_receipt`).

4. **Row Tick, `offerTail`, `Tcp.offer`, & `Layer.prepare` (`Section 4`):**
   * Unconditional `RowRecords` discharges for `TickCalm` (`tick_row_out_calm_plus`),
     `TickEcnRelease` (`tick_row_out_ecn_release_plus`), `TickRtoBackoff`
     (`tick_row_out_backoff_plus`), `seat_syn_iss`, `Nothing`, `Held`, `update_cc`,
     denied retrans (`check_retrans_r1_r2 = false`), and `restart_after_idle`!
   * `offer_tail_records_plus`, `offer_row_records_plus`,
     `offer_row_records_at_prior_plus`, `prepare_records_of_empty_queue_offers_at_prior_plus`,
     `prepare_records_of_deferred_owed_offers_at_prior_plus`,
     `prepare_records_of_offers_at_prior_plus`, `prepare_none_continuations_plus`.

5. **`Layer.emit` & `Layer.unsent` on `Prepared.Row at_` (`Section 5`):**
   * `sent_preserves_path_and_cmss`: unconditional `path_mss` and `congestion.mss`
     preservation across `output.Conn.sent`.
   * `RowEmitPlusStepResidual`, `RowEmitPlusResidual`, & `timer_row_emit_plus`: upgrades
     `timer_row_emit` to `TcpTopInvPlus` using the emitted row records.
   * `TimerRowUnsentPlus`: the `TcpTopInvPlus` unsent interface.

6. **Unified `PrepareStepPlus` & `Phase4TimersPlus` (`Section 6`):**
   * `PrepareStepPlus`, `PrepareStepPlus.toPrepareStep`, `Phase4TimersPlus`,
     `phase_four_timers_plus`, `prepareStepPlus_of_plus_inputs`, and
     `phaseFourTimersPlus_of_plus_inputs`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus
open TcpLayerTopRowRecovery (RowRecovery KarnBefore KarnAfter RtoEst LastSendLe)
open TcpLayerTopRowReads (RowReads SynSentFresh CrossingTaken CrossingAwaited
  OurSynIss PeerSynIrs UnsentWnd UnsentCrossing AwaitedSyns ReopenedSettled FinAckOwed
  AwaitedFresh SynRecvMaxLe)
open TcpLayerTopRowPath (RowPathCong)
open TcpLayerTopRowSack (RowSackCong)
open TcpLayerTopTimersChosen (effNow effNow_val stepped stepped_clock step_clock_eq
  deferRow canArmDeferredFirst firstDeferredEvent)
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec add_ok)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowsInvPlusPrepare

/-! ## Section 1: Witness-Preserving Helpers, `step_clock`, `clear_deferred`, & `Layer.unblocked` -/

section StepClockAndUnblocked

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Transfer `RowsInvPlus`, `NotBeforeInv`, and `DueInv` across two host states sharing
`rows`, `clock`, and `reports_owed`. -/
theorem tcpWitness_congr {a b : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)}
    (hrows_eq : b.rows = a.rows) (hclk_eq : b.clock = a.clock)
    (hrep_eq : b.reports_owed = a.reports_owed)
    (hRows : RowsInvPlus mem laws config key a cs l)
    (hnb : NotBeforeInv mem laws a cs l)
    (hdue : DueInv mem laws a cs l) :
    RowsInvPlus mem laws config key b cs l ∧
    NotBeforeInv mem laws b cs l ∧
    DueInv mem laws b cs l := by
  have hslot : ∀ i r, SlotSome mem b i r ↔ SlotSome mem a i r := fun i r => by
    unfold SlotSome; rw [hrows_eq]
  have hact : ∀ i r inc, ActiveRowInc mem laws b cs l i r inc ↔
      ActiveRowInc mem laws a cs l i r inc := fun i r inc => by
    unfold ActiveRowInc; rw [hslot]
  obtain ⟨rInv, recInv⟩ := hRows
  refine ⟨⟨?_, recordsInv_of_rows_eq recInv hrows_eq⟩, ?_, ?_⟩
  · exact
      { count_ok := by rw [hrows_eq]; exact rInv.count_ok
        gen_mono := fun i r g hs => rInv.gen_mono i r g ((hslot i r).1 hs)
        cold_mask_sound := fun i r hs => rInv.cold_mask_sound i r ((hslot i r).1 hs)
        live_no_reset := fun i r hs => rInv.live_no_reset i r ((hslot i r).1 hs)
        live_no_close_report := fun i r hs => rInv.live_no_close_report i r ((hslot i r).1 hs)
        est_fin_none := fun i r hs => rInv.est_fin_none i r ((hslot i r).1 hs)
        est_recv_fin := fun i r hs => rInv.est_recv_fin i r ((hslot i r).1 hs)
        rx_shift_eq := fun i r hs => rInv.rx_shift_eq i r ((hslot i r).1 hs)
        retrans_limits_wf := fun i r hs => rInv.retrans_limits_wf i r ((hslot i r).1 hs)
        syn_una_iss_sync := fun i r hs => rInv.syn_una_iss_sync i r ((hslot i r).1 hs)
        ts_offset_sync := fun i r hs => rInv.ts_offset_sync i r ((hslot i r).1 hs)
        receive_shift_sync := fun i r hs => rInv.receive_shift_sync i r ((hslot i r).1 hs)
        pre_sync_clean := fun i r hs => rInv.pre_sync_clean i r ((hslot i r).1 hs)
        send_max_le_buf := fun i r hs => rInv.send_max_le_buf i r ((hslot i r).1 hs)
        reopen_no_syn_data := rInv.reopen_no_syn_data
        listen_start_clean := rInv.listen_start_clean
        all_syns_ws := rInv.all_syns_ws
        slot_wf := fun i r hs => rInv.slot_wf i r ((hslot i r).1 hs)
        closed_inc_ended := fun nm hnm inc hinc hno =>
          rInv.closed_inc_ended nm hnm inc hinc (fun ⟨i, r, hs, rest⟩ =>
            hno ⟨i, r, (hslot i r).2 hs, rest⟩)
        unique_tcb := fun i j r1 r2 hij hs1 hs2 =>
          rInv.unique_tcb i j r1 r2 hij ((hslot i r1).1 hs1) ((hslot j r2).1 hs2)
        unique_listen := fun i j r1 r2 hij hs1 hs2 =>
          rInv.unique_listen i j r1 r2 hij ((hslot i r1).1 hs1) ((hslot j r2).1 hs2)
        reopen_saved_sync := fun i r inc ha =>
          rInv.reopen_saved_sync i r inc ((hact i r inc).1 ha) }
  · exact
      { rto_floor := fun i r inc ha => hnb.rto_floor i r inc ((hact i r inc).1 ha)
        persist_floor := fun i r inc ha => hnb.persist_floor i r inc ((hact i r inc).1 ha)
        persist_at_una := fun i r inc ha => by
          rw [hclk_eq]; exact hnb.persist_at_una i r inc ((hact i r inc).1 ha)
        time_wait_exact := fun i r inc ha => hnb.time_wait_exact i r inc ((hact i r inc).1 ha)
        time_wait_only := fun i r hs => hnb.time_wait_only i r ((hslot i r).1 hs)
        user_timeout_valid := fun i r hs => hnb.user_timeout_valid i r ((hslot i r).1 hs)
        idle_positive_and_eligible := fun i r hs =>
          hnb.idle_positive_and_eligible i r ((hslot i r).1 hs)
        idle_deadlines_exact := fun i r hs => hnb.idle_deadlines_exact i r ((hslot i r).1 hs)
        rtt_min_floor := fun i r hs => hnb.rtt_min_floor i r ((hslot i r).1 hs)
        timers_wake_eq := fun i r hs => hnb.timers_wake_eq i r ((hslot i r).1 hs) }
  · exact
      { owed_conn_replies := fun i r inc ha => hdue.owed_conn_replies i r inc ((hact i r inc).1 ha)
        active_open_syn_due := fun i r inc ha hst hnx => by
          rw [hclk_eq]
          exact hdue.active_open_syn_due i r inc ((hact i r inc).1 ha) hst hnx
        ack_deadline_armed := fun i r inc idx rx ha hrx hn hno => by
          rw [hclk_eq]
          exact hdue.ack_deadline_armed i r inc idx rx ((hact i r inc).1 ha) hrx hn hno
        unacked_rto_armed := fun i r inc t0 ha ht0 => by
          rw [hclk_eq]
          exact hdue.unacked_rto_armed i r inc t0 ((hact i r inc).1 ha) ht0
        unacked_retransmit_armed := fun i r inc ha hlt => by
          rw [hclk_eq]
          exact hdue.unacked_retransmit_armed i r inc ((hact i r inc).1 ha) hlt
        zwp_armed := fun i r inc bb ha hpw hlen => by
          rw [hclk_eq]
          exact hdue.zwp_armed i r inc bb ((hact i r inc).1 ha) hpw hlen
        fin_queued_progress := fun i r inc ha hfin => by
          rw [hclk_eq]
          exact hdue.fin_queued_progress i r inc ((hact i r inc).1 ha) hfin
        fin_queued_ready := fun i r inc ha => hdue.fin_queued_ready i r inc ((hact i r inc).1 ha)
        unsent_progress := fun i r inc ha hft hns hbuf huna => by
          rw [hclk_eq]
          exact hdue.unsent_progress i r inc ((hact i r inc).1 ha) hft hns hbuf huna
        pending_reset_tracked := fun i r hs => hdue.pending_reset_tracked i r ((hslot i r).1 hs)
        pending_report_pullable := fun i r inc ha hnp => by
          rw [hrep_eq]; exact hdue.pending_report_pullable i r inc ((hact i r inc).1 ha) hnp }

private theorem rmi_same_host_local {Bf' Rn' : Type}
    {bR : core.convert.AsRef Bf' (Slice U8)} {bM : core.convert.AsMut Bf' (Slice U8)}
    {eR : core.convert.AsRef Rn' (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn' (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf' Rn'} {inc : Inc Msg}
    (hsame : toHostLog l' = toHostLog l)
    (hm : RowMatchesInc lwB lwE l nm row inc) :
    RowMatchesInc lwB lwE l' nm row inc :=
  { hm with
    in_names := by rw [hsame]; exact hm.in_names
    listen_sync := fun hlis => by
      have ⟨h1, h2, h3⟩ := hm.listen_sync hlis
      exact ⟨h1, h2, by rw [hsame]; exact h3⟩
    syn_recv_listen_carried := fun h1 h2 h3 => by
      obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hm.syn_recv_listen_carried h1 h2 h3
      exact ⟨c1, c2, c3, c4, by rw [hsame]; exact c5, c6⟩ }

/-- Generic `RecordsStep` builder for any step that preserves `rows` and `toHostLog`
while advancing `clock` monotonically. -/
theorem recordsStep_same_host_same_rows
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l es : List (CallsEv Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l)
    (hdue : DueInv mem laws s cs l)
    (hrows_eq : s'.rows = s.rows)
    (hclk_le : s.clock.val ≤ s'.clock.val)
    (hrep_eq : s'.reports_owed = s.reports_owed)
    (hsame : toHostLog (l ++ es) = toHostLog l)
    (hrec_back : (tcpHostForm config.receive_bytes key).Recoverable (l ++ es)
      ((tcpHostForm config.receive_bytes key).latest (l ++ es)) →
      (tcpHostForm config.receive_bytes key).Recoverable l
        ((tcpHostForm config.receive_bytes key).latest l)) :
    RecordsStep mem laws config key s cs s' (l ++ es) := by
  have hslot_iff : ∀ i row, SlotSome mem s' i row ↔ SlotSome mem s i row := fun i row => by
    unfold SlotSome; rw [hrows_eq]
  have hact_back : ∀ i row inc, ActiveRowInc mem laws s' cs (l ++ es) i row inc →
      ActiveRowInc mem laws s cs l i row inc := fun i row inc ha =>
    ⟨(hslot_iff i row).1 ha.1, ha.2.1, ha.2.2.1, rmi_same_host_local _ _ hsame.symm ha.2.2.2⟩
  refine ⟨cs, by rw [hsame]; exact hR, ?_, ?_, ?_, fun hrec => recordsInv_of_rows_eq hrec hrows_eq⟩
  · exact
      { count_ok := by rw [hrows_eq]; exact hRows.count_ok
        gen_mono := fun i row g hs hg => by
          rw [hslot_iff] at hs; rw [hsame] at hg; exact hRows.gen_mono i row g hs hg
        cold_mask_sound := fun i row hs => hRows.cold_mask_sound i row ((hslot_iff i row).1 hs)
        live_no_reset := fun i row hs => hRows.live_no_reset i row ((hslot_iff i row).1 hs)
        live_no_close_report := fun i row hs =>
          hRows.live_no_close_report i row ((hslot_iff i row).1 hs)
        est_fin_none := fun i row hs => hRows.est_fin_none i row ((hslot_iff i row).1 hs)
        est_recv_fin := fun i row hs => hRows.est_recv_fin i row ((hslot_iff i row).1 hs)
        rx_shift_eq := fun i row hs => hRows.rx_shift_eq i row ((hslot_iff i row).1 hs)
        retrans_limits_wf := fun i row hs =>
          hRows.retrans_limits_wf i row ((hslot_iff i row).1 hs)
        syn_una_iss_sync := fun i row hs =>
          hRows.syn_una_iss_sync i row ((hslot_iff i row).1 hs)
        ts_offset_sync := fun i row hs => hRows.ts_offset_sync i row ((hslot_iff i row).1 hs)
        receive_shift_sync := fun i row hs =>
          hRows.receive_shift_sync i row ((hslot_iff i row).1 hs)
        pre_sync_clean := fun i row hs => hRows.pre_sync_clean i row ((hslot_iff i row).1 hs)
        send_max_le_buf := fun i row hs =>
          hRows.send_max_le_buf i row ((hslot_iff i row).1 hs)
        reopen_no_syn_data := fun nm hnm => by
          rw [hsame] at hnm; exact hRows.reopen_no_syn_data nm hnm
        listen_start_clean := fun nm hnm => by
          rw [hsame] at hnm; exact hRows.listen_start_clean nm hnm
        all_syns_ws := fun nm hnm => by rw [hsame] at hnm; exact hRows.all_syns_ws nm hnm
        slot_wf := fun i row hs => by
          obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hcl, hli, hft⟩ :=
            hRows.slot_wf i row ((hslot_iff i row).1 hs)
          refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hcl,
            fun hl => ?_, fun hf => ?_⟩
          · obtain ⟨a, inc, b, hm, c⟩ := hli hl
            exact ⟨a, inc, b, rmi_same_host_local _ _ hsame hm, c⟩
          · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
              a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, inc, b, hm, c⟩ := hft hf
            exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
              a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, inc, b,
              rmi_same_host_local _ _ hsame hm, c⟩
        closed_inc_ended := fun nm hnm inc hinc hno => by
          rw [hsame] at hnm
          obtain ⟨he1, he2, he3⟩ := hRows.closed_inc_ended nm hnm inc hinc
            (fun ⟨i, row, hs, hst, hid, hm⟩ =>
              hno ⟨i, row, (hslot_iff i row).2 hs, hst, hid, rmi_same_host_local _ _ hsame hm⟩)
          exact ⟨he1, he2, fun hrec' =>
            let ⟨ha, hf⟩ := he3 (hrec_back hrec')
            ⟨TcpLayerTopRecoverable.ackDeadlinesOkCalls_append_right ha,
             TcpLayerTopRecoverable.finishedAckOkCalls_append_right hf⟩⟩
        unique_tcb := fun i j r1 r2 hij hs1 hs2 =>
          hRows.unique_tcb i j r1 r2 hij ((hslot_iff i r1).1 hs1) ((hslot_iff j r2).1 hs2)
        unique_listen := fun i j r1 r2 hij hs1 hs2 =>
          hRows.unique_listen i j r1 r2 hij ((hslot_iff i r1).1 hs1) ((hslot_iff j r2).1 hs2)
        reopen_saved_sync := fun i row inc ha htw =>
          hRows.reopen_saved_sync i row inc (hact_back i row inc ha) htw }
  · exact
      { rto_floor := fun i row inc ha => hnb.rto_floor i row inc (hact_back i row inc ha)
        persist_floor := fun i row inc ha => hnb.persist_floor i row inc (hact_back i row inc ha)
        persist_at_una := fun i row inc ha =>
          (hnb.persist_at_una i row inc (hact_back i row inc ha)).clock_mono hclk_le
        time_wait_exact := fun i row inc ha =>
          hnb.time_wait_exact i row inc (hact_back i row inc ha)
        time_wait_only := fun i row hs => hnb.time_wait_only i row ((hslot_iff i row).1 hs)
        user_timeout_valid := fun i row hs =>
          hnb.user_timeout_valid i row ((hslot_iff i row).1 hs)
        idle_positive_and_eligible := fun i row hs =>
          hnb.idle_positive_and_eligible i row ((hslot_iff i row).1 hs)
        idle_deadlines_exact := fun i row hs =>
          hnb.idle_deadlines_exact i row ((hslot_iff i row).1 hs)
        rtt_min_floor := fun i row hs => hnb.rtt_min_floor i row ((hslot_iff i row).1 hs)
        timers_wake_eq := fun i row hs => hnb.timers_wake_eq i row ((hslot_iff i row).1 hs) }
  · exact
      { owed_conn_replies := fun i row inc ha =>
          hdue.owed_conn_replies i row inc (hact_back i row inc ha)
        active_open_syn_due := fun i row inc ha hst hnx =>
          (hdue.active_open_syn_due i row inc (hact_back i row inc ha) hst hnx).imp id
            (fun ⟨hu, hr⟩ => ⟨hu, hr.imp id (fun _ => by omega)⟩)
        ack_deadline_armed := fun i row inc idx rx ha hrx hneed hnot => by
          obtain ⟨h1, h2, h3, hr⟩ :=
            hdue.ack_deadline_armed i row inc idx rx (hact_back i row inc ha) hrx hneed hnot
          refine ⟨h1, h2, h3, ?_⟩
          rcases hr with ha1 | ⟨hb1, hb2, hdef | hclk⟩ | hc1
          · exact Or.inl ha1
          · exact Or.inr (Or.inl ⟨hb1, hb2,
              Or.inl (TcpLayerTopRecoverable.ackDeferredBelow_append_right hdef)⟩)
          · exact Or.inr (Or.inl ⟨hb1, hb2, Or.inr (by omega)⟩)
          · exact Or.inr (Or.inr hc1)
        unacked_rto_armed := fun i row inc t0 ha ht0 => by
          obtain ⟨hlt, hr⟩ := hdue.unacked_rto_armed i row inc t0 (hact_back i row inc ha) ht0
          exact ⟨hlt, hr.imp id (fun h => h.imp id (fun hfar => hfar.clock_mono (by omega)))⟩
        unacked_retransmit_armed := fun i row inc ha hlt =>
          (hdue.unacked_retransmit_armed i row inc (hact_back i row inc ha) hlt).imp id
            (fun h => h.imp (fun hfar => hfar.clock_mono (by omega)) id)
        zwp_armed := fun i row inc bb ha hpw hlen => by
          obtain ⟨hz1, hz2⟩ := hdue.zwp_armed i row inc bb (hact_back i row inc ha) hpw hlen
          exact ⟨fun he => (hz1 he).imp id (fun h => h.imp id (fun h2 => h2.imp id (fun hfar => hfar.clock_mono (by omega)))),
                 fun hl => (hz2 hl).imp id (fun h => h.imp id (fun hfar => hfar.clock_mono (by omega)))⟩
        fin_queued_progress := fun i row inc ha hfin =>
          (hdue.fin_queued_progress i row inc (hact_back i row inc ha) hfin).imp id
            (fun h => h.imp id (fun h2 => h2.imp id (fun _ => by omega)))
        fin_queued_ready := fun i row inc ha =>
          hdue.fin_queued_ready i row inc (hact_back i row inc ha)
        unsent_progress := fun i row inc ha hft hns hbuf huna =>
          (hdue.unsent_progress i row inc (hact_back i row inc ha) hft hns hbuf huna).imp id
            (fun h => h.imp id (fun _ => by omega))
        pending_reset_tracked := fun i row hs =>
          hdue.pending_reset_tracked i row ((hslot_iff i row).1 hs)
        pending_report_pullable := fun i row inc ha hnp => by
          rw [hrep_eq]; exact hdue.pending_report_pullable i row inc (hact_back i row inc ha) hnp }

/-- `Tcp.step_clock` preserves `RecordsStep` and `RowsInvPlus` at the same witness `cs`. -/
theorem step_clock_rel_with_reads_plus {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {cs : Nat → List (Inc Msg)}
    (now : U64) (hRel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInvPlus mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l) (hdue : DueInv mem laws s cs l) :
    let es : List (CallsEv Msg) := if now > s.clock then [.clockTick now.val] else []
    Tcp.step_clock mem s now = ok (effNow s now, stepped s now) ∧
    (stepped s now).rows = s.rows ∧
    (stepped s now).clock = effNow s now ∧
    (effNow s now).val = (tcpHostForm config.receive_bytes key).clock l now ∧
    TcpTopInvPlus mem laws config key (stepped s now) (l ++ es) h ∧
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ es)) cs ∧
    RowsInvPlus mem laws config key (stepped s now) cs (l ++ es) ∧
    NotBeforeInv mem laws (stepped s now) cs (l ++ es) ∧
    DueInv mem laws (stepped s now) cs (l ++ es) ∧
    (tcpHostForm config.receive_bytes key).At
      ((tcpHostForm config.receive_bytes key).clock l now) es ∧
    OnTime (tcpHostForm config.receive_bytes key) l es
      ((tcpHostForm config.receive_bytes key).clock l now)
      ((tcpHostForm config.receive_bytes key).clock l now) := by
  dsimp only
  obtain ⟨hstep, hrows_eq, hclk_eq, heff, hRel', hR', hRows', hnb', hdue', hAt, hOn⟩ :=
    TcpLayerTopTimersReset.step_clock_rel_with_reads now hRel hR hRows.1 hnb hdue
  have hRec' : RecordsInv laws (stepped s now) cs := recordsInv_of_rows_eq hRows.2 hrows_eq
  have hPlus : TcpTopInvPlus mem laws config key (stepped s now) _ h :=
    ⟨hRel'.kept, hRel'.clock_inv, hRel'.host_queue,
      ⟨cs, hR', ⟨hRows', hRec'⟩, hnb', hdue'⟩, hRel'.no_wire_close, hRel'.open_first⟩
  exact ⟨hstep, hrows_eq, hclk_eq, heff, hPlus, hR', ⟨hRows', hRec'⟩, hnb', hdue', hAt, hOn⟩

/-- Unconditional `TcpTopInvPlus` preservation across `Tcp.step_clock`. -/
theorem step_clock_plus {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (H : TcpTopInvPlus mem laws config key s l h) :
    let es : List (CallsEv Msg) := if now > s.clock then [.clockTick now.val] else []
    TcpTopInvPlus mem laws config key (stepped s now) (l ++ es) h ∧
    (tcpHostForm config.receive_bytes key).At
      ((tcpHostForm config.receive_bytes key).clock l now) es ∧
    OnTime (tcpHostForm config.receive_bytes key) l es
      ((tcpHostForm config.receive_bytes key).clock l now)
      ((tcpHostForm config.receive_bytes key).clock l now) := by
  dsimp only
  obtain ⟨cs, hR, hRows, hnb, hdue⟩ := H.witness
  obtain ⟨_, _, _, _, hPlus, _, _, _, _, hAt, hOn⟩ :=
    step_clock_rel_with_reads_plus now H.toRel hR hRows hnb hdue
  exact ⟨hPlus, hAt, hOn⟩

/-- `RowRecords` across a row that changes only `owes` and `incarnation.cold_mask`. -/
theorem rowRecords_of_owes_cold {Bf' Rn' : Type}
    {eR : core.convert.AsRef Rn' (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn' (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM} {row : conn.Conn Bf' Rn'} {inc : Inc Msg}
    (o : Bool) (c : U8) (h : RowRecords lwE row inc) :
    RowRecords lwE { row with owes := o, incarnation.cold_mask := c } inc :=
  TcpLayerTopRowsInvPlusSteps.rowRecords_of_append (es := []) h rfl rfl rfl rfl
    (TcpLayerTopRowsInvPlusSteps.SendColdKept.of_eq rfl) rfl rfl rfl rfl rfl (Nat.le_refl _) rfl
    (fun st => TcpLayerTopRowReads.synSent_of_same h.2.1.syn_sent rfl rfl rfl rfl rfl rfl rfl id
      rfl rfl (Nat.le_refl _) rfl rfl rfl id rfl rfl
      (fun os => TcpLayerTopRowReads.ourSynIss_of_send os rfl) rfl rfl id id id (fun _ => id) st)
    rfl rfl rfl id id id id id rfl rfl rfl (by simp) (by simp) (by simp) id
    rfl rfl rfl rfl rfl rfl id rfl rfl rfl rfl id rfl rfl rfl rfl rfl rfl

/-- `TcpLayerTopTimersDeferred.walkRow` preserves `RowRecords`. -/
theorem walkRow_rowRecords {Bf' Rn' : Type}
    {eR : core.convert.AsRef Rn' (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn' (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM} (b : Bool) (row : conn.Conn Bf' Rn') {inc : Inc Msg}
    (h : RowRecords lwE row inc) :
    RowRecords lwE (TcpLayerTopTimersDeferred.walkRow b row) inc := by
  obtain ⟨o, c, heq⟩ := TcpLayerTopTimersDeferred.walkRow_eq b row
  rw [heq]
  exact rowRecords_of_owes_cold o c h

/-- `TcpLayerTopTimersDeferred.walkRow` preserves `LastRecords`. -/
theorem walkRow_lastRecords {Bf' Rn' : Type}
    {eR : core.convert.AsRef Rn' (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn' (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM} (b : Bool) (row : conn.Conn Bf' Rn') {L : List (Inc Msg)}
    (h : LastRecords lwE row L) :
    LastRecords lwE (TcpLayerTopTimersDeferred.walkRow b row) L := by
  obtain ⟨o, c, heq⟩ := TcpLayerTopTimersDeferred.walkRow_eq b row
  rw [heq]
  exact h.of_kept (ReopenKept.of_same rfl rfl) (fun _ _ hr => rowRecords_of_owes_cold o c hr)

/-- `Tcp.clear_deferred` preserves `RecordsInv` unconditionally at the same witness `cs`. -/
theorem recordsInv_clear_deferred {s : Tcp M Bf Rn Rw Ow} {t' : Rw} {b : Bool}
    {cs : Nat → List (Inc Msg)}
    (hiff : ∀ i row', SlotSome mem (TcpLayerTopTimersDeferred.cleared s t') i row' ↔
      ∃ row, SlotSome mem s i row ∧ row' = TcpLayerTopTimersDeferred.walkRow b row)
    (hold : RecordsInv laws s cs) :
    RecordsInv laws (TcpLayerTopTimersDeferred.cleared s t') cs := by
  intro i row' hs
  obtain ⟨row, hrow, rfl⟩ := TcpLayerTopTimersDeferred.slot_back (b := b) hiff hs
  rw [TcpLayerTopTimersDeferred.walkRow_id]
  exact walkRow_lastRecords b row (hold i row hrow)

/-- `Tcp.clear_deferred` preserves `TcpTopRel`, `RowsInvPlus`, `NotBeforeInv`, and `DueInv`
at the same witness `cs`. -/
theorem clear_deferred_keeps_with_reads {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {cs : Nat → List (Inc Msg)}
    (hRel : TcpTopRel mem laws config key s l h)
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog l) cs)
    (hrows : RowsInvPlus mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l)
    (hdue : DueInv mem laws s cs l) :
    ∃ s', Tcp.clear_deferred mem s = ok s' ∧
      TcpTopInvPlus mem laws config key s' l h ∧
      RowsInvPlus mem laws config key s' cs l ∧
      NotBeforeInv mem laws s' cs l ∧
      DueInv mem laws s' cs l := by
  open TcpLayerTopTimersDeferred in
  have hcnt : ((s.deferred_mask &&& DEFERRED_ROWS) != 0#u8) = true →
      ∃ n, mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok n := by
    intro _
    obtain ⟨n, hn, -⟩ := hrows.1.count_ok
    exact ⟨n, hn⟩
  obtain ⟨t', hcd, hcnt', hiff⟩ := clear_deferred_spec mem laws.rows s hcnt
  obtain ⟨s0, hcd0, hRel0⟩ := clear_deferred_keeps (mem := mem) hRel
  obtain rfl := ok_inj (hcd0.symm.trans hcd)
  set b := ((s.deferred_mask &&& DEFERRED_ROWS) != 0#u8) with hbdef
  have hRec' : RecordsInv laws (cleared s t') cs := recordsInv_clear_deferred hiff hrows.2
  obtain ⟨n0, hn0, hcfg⟩ := hrows.1.count_ok
  have hRows' : RowsInv mem laws config key (cleared s t') cs l :=
    { count_ok := ⟨n0, by
          show mem.fictionet_corelayerRowsSelf_RowsConnInst.count t' = ok n0
          rw [hcnt', hn0], hcfg⟩
      gen_mono := fun i row' g hs hg => by
        obtain ⟨row, hrow, rfl⟩ := slot_back (b := b) hiff hs
        rw [walkRow_generation]
        exact hrows.1.gen_mono i row g hrow hg
      cold_mask_sound := fun i row' hs => by
        obtain ⟨row, hrow, rfl⟩ := slot_back (b := b) hiff hs
        have hcms := hrows.1.cold_mask_sound i row hrow
        unfold walkRow
        split
        · unfold clrRow
          split
          · have htx_eq : ((row.cold_mask &&& ~~~conn.COLD_DEFERRED) &&& conn.COLD_TX) =
                (row.cold_mask &&& conn.COLD_TX) := by
              apply UScalar.eq_of_val_eq
              have h1 : (~~~conn.COLD_DEFERRED.bv) &&& conn.COLD_TX.bv = conn.COLD_TX.bv := by
                unfold conn.COLD_DEFERRED conn.COLD_TX; decide
              have hbv : ((row.cold_mask &&& ~~~conn.COLD_DEFERRED) &&& conn.COLD_TX).bv =
                  (row.cold_mask &&& conn.COLD_TX).bv := by
                rw [UScalar.bv_and, UScalar.bv_and, UScalar.bv_and, UScalar.bv_not, BitVec.and_assoc, h1]
              exact congrArg BitVec.toNat hbv
            have hrx_eq : ((row.cold_mask &&& ~~~conn.COLD_DEFERRED) &&& conn.COLD_RX) =
                (row.cold_mask &&& conn.COLD_RX) := by
              apply UScalar.eq_of_val_eq
              have h1 : (~~~conn.COLD_DEFERRED.bv) &&& conn.COLD_RX.bv = conn.COLD_RX.bv := by
                unfold conn.COLD_DEFERRED conn.COLD_RX; decide
              have hbv : ((row.cold_mask &&& ~~~conn.COLD_DEFERRED) &&& conn.COLD_RX).bv =
                  (row.cold_mask &&& conn.COLD_RX).bv := by
                rw [UScalar.bv_and, UScalar.bv_and, UScalar.bv_and, UScalar.bv_not, BitVec.and_assoc, h1]
              exact congrArg BitVec.toNat hbv
            refine ⟨fun htx => ?_, fun hrx => ?_⟩
            · change ((row.cold_mask &&& ~~~conn.COLD_DEFERRED).val &&& conn.COLD_TX.val) ≠ 0
              rw [← UScalar.val_and, htx_eq, UScalar.val_and]; exact hcms.1 htx
            · change ((row.cold_mask &&& ~~~conn.COLD_DEFERRED).val &&& conn.COLD_RX.val) ≠ 0
              rw [← UScalar.val_and, hrx_eq, UScalar.val_and]; exact hcms.2 hrx
          · exact hcms
        · exact hcms
      live_no_reset := fun i row' hs hne => by
        obtain ⟨row, hrow, rfl⟩ := slot_back (b := b) hiff hs
        rw [walkRow_state] at hne
        rw [walkRow_reset]
        exact hrows.1.live_no_reset i row hrow hne
      live_no_close_report := fun i row' hs hne => by
        obtain ⟨row, hrow, rfl⟩ := slot_back (b := b) hiff hs
        obtain ⟨o, c, heq⟩ := walkRow_eq b row
        rw [heq] at hne ⊢
        exact hrows.1.live_no_close_report i row hrow hne
      est_fin_none := fun i row' hs => by
        obtain ⟨row, hrow, rfl⟩ := slot_back (b := b) hiff hs
        obtain ⟨o, c, heq⟩ := walkRow_eq b row
        rw [heq]
        exact hrows.1.est_fin_none i row hrow
      est_recv_fin := fun i row' hs => by
        obtain ⟨row, hrow, rfl⟩ := slot_back (b := b) hiff hs
        obtain ⟨o, c, heq⟩ := walkRow_eq b row
        rw [heq]
        exact hrows.1.est_recv_fin i row hrow
      rx_shift_eq := fun i row' hs => by
        obtain ⟨row, hrow, rfl⟩ := slot_back (b := b) hiff hs
        obtain ⟨o, c, heq⟩ := walkRow_eq b row
        rw [heq]
        exact hrows.1.rx_shift_eq i row hrow
      retrans_limits_wf := fun i row' hs => by
        obtain ⟨row, hrow, rfl⟩ := slot_back (b := b) hiff hs
        obtain ⟨o, c, heq⟩ := walkRow_eq b row
        rw [heq]
        exact hrows.1.retrans_limits_wf i row hrow
      syn_una_iss_sync := fun i row' hs hft => by
        obtain ⟨row, hrow, rfl⟩ := slot_back (b := b) hiff hs
        obtain ⟨o, c, heq⟩ := walkRow_eq b row
        rw [heq] at hft ⊢
        exact hrows.1.syn_una_iss_sync i row hrow hft
      ts_offset_sync := fun i row' hs hft => by
        obtain ⟨row, hrow, rfl⟩ := slot_back (b := b) hiff hs
        obtain ⟨o, c, heq⟩ := walkRow_eq b row
        rw [heq] at hft ⊢
        exact hrows.1.ts_offset_sync i row hrow hft
      receive_shift_sync := fun i row' hs hft => by
        obtain ⟨row, hrow, rfl⟩ := slot_back (b := b) hiff hs
        obtain ⟨o, c, heq⟩ := walkRow_eq b row
        rw [heq] at hft ⊢
        exact hrows.1.receive_shift_sync i row hrow hft
      pre_sync_clean := fun i row' hs => by
        obtain ⟨row, hrow, rfl⟩ := slot_back (b := b) hiff hs
        obtain ⟨o, c, heq⟩ := walkRow_eq b row
        rw [heq]
        exact hrows.1.pre_sync_clean i row hrow
      send_max_le_buf := fun i row' hs hft => by
        obtain ⟨row, hrow, rfl⟩ := slot_back (b := b) hiff hs
        obtain ⟨o, c, heq⟩ := walkRow_eq b row
        rw [heq] at hft ⊢
        exact hrows.1.send_max_le_buf i row hrow hft
      reopen_no_syn_data := hrows.1.reopen_no_syn_data
      listen_start_clean := hrows.1.listen_start_clean
      all_syns_ws := hrows.1.all_syns_ws
      slot_wf := fun i row' hs => by
        obtain ⟨row, hrow, rfl⟩ := slot_back (b := b) hiff hs
        have hw := hrows.1.slot_wf i row hrow
        by_cases hclr : (row.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0
        · rw [walkRow_of_clear b row hclr]
          exact hw
        · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hcl, hli, hft⟩ := hw
          have hncl : row.state ≠ .Closed := fun hc => hclr (hcl hc).2.2
          obtain ⟨o, c, heq⟩ := walkRow_eq b row
          rw [heq]
          refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
            fun hc => absurd hc hncl, fun hl => ?_, fun hf => ?_⟩
          · obtain ⟨hw', inc, hl1, hm, hg⟩ := hli hl
            exact ⟨hw', inc, hl1, (rmi_with _ _ _ _ row o c inc).2 hm, hg⟩
          · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
              a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, inc, hl1, hm, hg⟩ := hft hf
            exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
              a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29,
              inc, hl1, (rmi_with _ _ _ _ row o c inc).2 hm, hg⟩
      closed_inc_ended := fun nm hnm inc hinc hno =>
        hrows.1.closed_inc_ended nm hnm inc hinc (fun ho => hno (owns_fwd (b := b) hiff ho))
      unique_tcb := fun i j r1' r2' hij hs1 hs2 hf1 hf2 => by
        obtain ⟨r1, hr1, rfl⟩ := slot_back (b := b) hiff hs1
        obtain ⟨r2, hr2, rfl⟩ := slot_back (b := b) hiff hs2
        obtain ⟨o1, c1, he1⟩ := walkRow_eq b r1
        obtain ⟨o2, c2, he2⟩ := walkRow_eq b r2
        rw [he1] at hf1
        rw [he2] at hf2
        rw [he1, he2]
        exact hrows.1.unique_tcb i j r1 r2 hij hr1 hr2 hf1 hf2
      unique_listen := fun i j r1' r2' hij hs1 hs2 hl1 hl2 hp => by
        obtain ⟨r1, hr1, rfl⟩ := slot_back (b := b) hiff hs1
        obtain ⟨r2, hr2, rfl⟩ := slot_back (b := b) hiff hs2
        obtain ⟨o1, c1, he1⟩ := walkRow_eq b r1
        obtain ⟨o2, c2, he2⟩ := walkRow_eq b r2
        rw [he1] at hl1
        rw [he2] at hl2
        rw [he1, he2] at hp
        rw [he1, he2]
        exact hrows.1.unique_listen i j r1 r2 hij hr1 hr2 hl1 hl2 hp
      reopen_saved_sync := fun i row' inc ha hftw => by
        obtain ⟨row, hrow, rfl⟩ := active_back (b := b) hiff ha
        obtain ⟨o, c, heq⟩ := walkRow_eq b row
        rw [walkRow_id]
        rw [heq] at hftw ⊢
        exact hrows.1.reopen_saved_sync i row inc hrow hftw }
  have hnb' : NotBeforeInv mem laws (cleared s t') cs l :=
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
  have hdue' : DueInv mem laws (cleared s t') cs l :=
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
        rcases hdue.unacked_retransmit_armed i row inc hrow hlt with hr | hr | ⟨hf, hr⟩ | hr
        · exact Or.inl hr
        · exact Or.inr (Or.inl hr)
        · exact Or.inr (Or.inr (Or.inl ⟨hf, hready hr⟩))
        · exact Or.inr (Or.inr (Or.inr hr))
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
      fin_queued_ready := fun i row' inc ha hfin hum hlen => by
        obtain ⟨row, hrow, rfl⟩ := active_back (b := b) hiff ha
        have hready := walkRow_ready b row
        obtain ⟨o, c, heq⟩ := walkRow_eq b row
        rw [heq] at hfin hum hlen hready ⊢
        exact hready (hdue.fin_queued_ready i row inc hrow hfin hum hlen)
      pending_reset_tracked := fun i row' hs hne => by
        obtain ⟨row, hrow, rfl⟩ := slot_back (b := b) hiff hs
        rw [walkRow_reset] at hne
        exact walkRow_owes b row (hdue.pending_reset_tracked i row hrow hne)
      pending_report_pullable := fun i row' inc ha hnp => by
        obtain ⟨row, hrow, rfl⟩ := active_back (b := b) hiff ha
        rw [walkRow_reports]
        exact hdue.pending_report_pullable i row inc hrow hnp }
  have hPlus : TcpTopInvPlus mem laws config key (cleared s t') l h :=
    ⟨hRel0.kept, hRel0.clock_inv, hRel0.host_queue,
      ⟨cs, hreads, ⟨hRows', hRec'⟩, hnb', hdue'⟩, hRel0.no_wire_close, hRel0.open_first⟩
  exact ⟨cleared s t', hcd, hPlus, ⟨hRows', hRec'⟩, hnb', hdue'⟩

/-- Unconditional `TcpTopInvPlus` preservation across `Tcp.clear_deferred`. -/
theorem clear_deferred_keeps_plus {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} (H : TcpTopInvPlus mem laws config key s l h) :
    ∃ s', Tcp.clear_deferred mem s = ok s' ∧ TcpTopInvPlus mem laws config key s' l h := by
  obtain ⟨cs, hR, hRows, hnb, hdue⟩ := H.witness
  obtain ⟨s', hcd, hPlus, _, _, _⟩ :=
    clear_deferred_keeps_with_reads H.toRel hR hRows hnb hdue
  exact ⟨s', hcd, hPlus⟩

/-- **Unconditional `Layer.unblocked` step over `TcpTopInvPlus`.** -/
theorem unblocked_step_plus {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (H : TcpTopInvPlus mem laws config key s l h) :
    ∃ s', (tcpTakes mem).LayerInst.unblocked s = ok s' ∧
      TcpTopInvPlus mem laws config key s' l h := by
  rw [TcpLayerTopTimersDeferred.unblocked_spec]
  split
  · exact clear_deferred_keeps_plus H
  · exact ⟨s, rfl, H⟩

/-- **Unconditional discharge of `RecordsPreserved.unblocked`.** -/
theorem unblocked_records_preserved {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv}
    (H : TcpTopInvPlus mem laws config key s l h)
    (hunb : (tcpTakes mem).LayerInst.unblocked s = ok s')
    (_hRel' : TcpTopRel mem laws config key s' l h) :
    TcpTopInvPlus mem laws config key s' l h := by
  obtain ⟨s₁, hs₁, hPlus₁⟩ := unblocked_step_plus H
  obtain rfl := ok_inj (hs₁.symm.trans hunb)
  exact hPlus₁

end StepClockAndUnblocked

/-! ## Section 2: Queued & Pending `.Reset` Lifecycle (`offer_reset`, `prepare`, `emit`, `unsent`, `deferred`) -/

section ResetLifecycle

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Unconditional `Layer.deferred` on `Prepared.Reset` over `TcpTopInvPlus`. -/
theorem deferred_reset_plus {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64)
    (H : TcpTopInvPlus mem laws config key s l h)
    (hp : s.prepared = Prepared.Reset)
    (howed_pos : 0 < s.owed_len.val)
    (hdef_at : s.deferred_mask ≠ 0#u8 → s.deferred_at = effNow s now) :
    ∃ s'' es, (tcpTakes mem).LayerInst.deferred s now = ok s'' ∧
      TcpTopInvPlus mem laws config key s'' (l ++ es) h ∧
      (tcpHostForm config.receive_bytes key).At
        ((tcpHostForm config.receive_bytes key).clock l now) es ∧
      OnTime (tcpHostForm config.receive_bytes key) l es
        ((tcpHostForm config.receive_bytes key).clock l now)
        ((tcpHostForm config.receive_bytes key).clock l now) := by
  obtain ⟨cs, hR, hRows, hnb, hdue⟩ := H.witness
  obtain ⟨_, hs1_rows, hs1_clk, _, _, hR1, hRows1, hnb1, hdue1, hAt, hOn⟩ :=
    step_clock_rel_with_reads_plus now H.toRel hR hRows hnb hdue
  set es : List (CallsEv Msg) := if now > s.clock then [.clockTick now.val] else []
  let s1 := stepped s now
  let s'' : Tcp M Bf Rn Rw Ow :=
    { s1 with
      prepared := Prepared.Nothing,
      deferred_mask := s.deferred_mask ||| DEFERRED_OWED,
      deferred_at := effNow s now }
  have hdef_eq : (tcpTakes mem).LayerInst.deferred s now = ok s'' :=
    TcpLayerTopTimersChosen.deferred_chosen_reset mem s now hp
  obtain ⟨s''_0, es_0, hdef0, hRel0, _, _⟩ :=
    TcpLayerTopTimersReset.deferred_reset_rel now H.toRel hp howed_pos hdef_at
  obtain rfl := ok_inj (hdef0.symm.trans hdef_eq)
  -- `s''` shares `rows`, `clock`, and `reports_owed` with `s1 = stepped s now`, and `es` is `step_clock`'s log.
  obtain ⟨hRows'', hnb'', hdue''⟩ :=
    tcpWitness_congr (a := s1) (b := s'') rfl rfl rfl hRows1 hnb1 hdue1
  -- Build `ClockInv` and `HostQueueInv` on `s''` and `l ++ es`.
  have hPlus1 := (step_clock_plus now H).1
  have hci1 := hPlus1.clock_inv
  have hq1 := hPlus1.host_queue
  have hs1_dm : s1.deferred_mask = s.deferred_mask := by unfold s1 stepped; split <;> rfl
  have hs1_da : s1.deferred_at = s.deferred_at := by unfold s1 stepped; split <;> rfl
  have hs1_ol : s1.owed_len = s.owed_len := by unfold s1 stepped; split <;> rfl
  have hor_owed_ne : (s.deferred_mask ||| DEFERRED_OWED) ≠ 0#u8 := by
    intro h0
    have hv : (s.deferred_mask ||| DEFERRED_OWED).val = 0 := congrArg UScalar.val h0
    rw [UScalar.val_or, show DEFERRED_OWED.val = 2 by unfold DEFERRED_OWED; rfl] at hv
    have hb : (s.deferred_mask.val ||| 2).testBit 1 = (0 : Nat).testBit 1 := congrArg (·.testBit 1) hv
    rw [Nat.testBit_or, show (2 : Nat).testBit 1 = true from rfl, Bool.or_true] at hb
    cases hb
  have hor_owed_bits :
      ((s.deferred_mask ||| DEFERRED_OWED) &&& ~~~(DEFERRED_ROWS ||| DEFERRED_OWED)) = 0#u8 := by
    have hm : (s.deferred_mask &&& ~~~(DEFERRED_ROWS ||| DEFERRED_OWED)).bv = 0#8 := by
      rw [H.host_queue.deferred_mask_bits]; rfl
    apply UScalar.eq_of_val_eq
    have hbv : ((s.deferred_mask ||| DEFERRED_OWED) &&& ~~~(DEFERRED_ROWS ||| DEFERRED_OWED)).bv = 0#8 := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      have hmi := congrArg (fun x : BitVec 8 => x[i]) hm
      simp only [UScalar.bv_and, UScalar.bv_not, UScalar.bv_or,
        BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_or, BitVec.getElem_zero] at hmi ⊢
      cases hm1 : s.deferred_mask.bv[i] <;> cases hr1 : DEFERRED_ROWS.bv[i] <;>
        cases ho1 : DEFERRED_OWED.bv[i] <;> simp [hm1, hr1, ho1] at hmi ⊢
    exact congrArg BitVec.toNat hbv
  have hor_owed_rows :
      (s.deferred_mask &&& DEFERRED_ROWS) ≠ 0#u8 →
      ((s.deferred_mask ||| DEFERRED_OWED) &&& DEFERRED_ROWS) ≠ 0#u8 := by
    intro hne h0
    apply hne
    apply UScalar.eq_of_val_eq
    have hbv0 : ((s.deferred_mask ||| DEFERRED_OWED) &&& DEFERRED_ROWS).bv = 0#8 := by rw [h0]; rfl
    have hbv : (s.deferred_mask &&& DEFERRED_ROWS).bv = 0#8 := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      have hmi := congrArg (fun x : BitVec 8 => x[i]) hbv0
      simp only [UScalar.bv_and, UScalar.bv_or, BitVec.getElem_and, BitVec.getElem_or,
        BitVec.getElem_zero] at hmi ⊢
      cases hm1 : s.deferred_mask.bv[i] <;> cases hr1 : DEFERRED_ROWS.bv[i] <;>
        cases ho1 : DEFERRED_OWED.bv[i] <;> simp [hm1, hr1, ho1] at hmi ⊢
    exact congrArg BitVec.toNat hbv
  have hClk'' : ClockInv mem laws config.receive_bytes key s'' (l ++ es) :=
    { hci1 with
      deferred_clock := fun _ => by change (effNow s now).val ≤ s1.clock.val; rw [hs1_clk] }
  have hQ'' : HostQueueInv mem laws s'' (l ++ es) :=
    { owed_match := hq1.owed_match
      deferred_rows_sync := fun ⟨i, r, hs, hst, hbit⟩ => by
        have h1 := hq1.deferred_rows_sync ⟨i, r, hs, hst, hbit⟩
        rw [hs1_dm] at h1
        exact hor_owed_rows h1
      deferred_row_logged := fun i r hs hst hbit => by
        have h1 := hq1.deferred_rows_sync ⟨i, r, hs, hst, hbit⟩
        rw [hs1_dm] at h1
        have hdm_ne : s.deferred_mask ≠ 0#u8 := fun h0 => by
          apply h1; rw [h0]; apply UScalar.eq_of_val_eq; rw [UScalar.val_and]; simp
        have hlog := hq1.deferred_row_logged i r hs hst hbit
        rw [hs1_da, hdef_at hdm_ne] at hlog
        exact hlog
      deferred_owed_imp := fun _ => by change 0 < s1.owed_len.val; rw [hs1_ol]; exact howed_pos
      deferred_mask_bits := hor_owed_bits
      deferred_at_far := fun h0 => absurd h0 hor_owed_ne
      reports_owed_sound := hq1.reports_owed_sound
      advice_owed_sound := hq1.advice_owed_sound
      pending_reports_match := hq1.pending_reports_match }
  exact ⟨s'', es, hdef_eq,
    ⟨hPlus1.kept, hClk'', hQ'', ⟨cs, hR1, hRows'', hnb'', hdue''⟩,
      hPlus1.no_wire_close, hPlus1.open_first⟩,
    hAt, hOn⟩

private theorem take_owed_rows_and_ro (s : Tcp M Bf Rn Rw Ow) {o : Owed} {s2 : Tcp M Bf Rn Rw Ow}
    (ht : Tcp.take_owed mem s = ok (o, s2)) :
    s2.rows = s.rows ∧ s2.clock = s.clock ∧ s2.reports_owed = s.reports_owed := by
  unfold Tcp.take_owed at ht
  obtain ⟨_, _, ht⟩ := bind_ok_inv ht
  obtain ⟨_, _, ht⟩ := bind_ok_inv ht
  obtain ⟨_, _, ht⟩ := bind_ok_inv ht
  obtain ⟨_, _, ht⟩ := bind_ok_inv ht
  simp only [lift, bind_ok] at ht
  split at ht <;> (obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj ht); exact ⟨rfl, rfl, rfl⟩)

private theorem write_reset_rows_and_ro (s : Tcp M Bf Rn Rw Ow) (out : Slice U8)
    {s2 : Tcp M Bf Rn Rw Ow} {out' : Slice U8}
    (hw : Tcp.write_reset mem s out = ok (s2, out')) :
    s2.rows = s.rows ∧ s2.clock = s.clock ∧ s2.reports_owed = s.reports_owed := by
  unfold Tcp.write_reset at hw
  obtain ⟨⟨_, s_tk⟩, htk, hw⟩ := bind_ok_inv hw
  simp only [uncurry_apply_pair] at hw
  obtain ⟨hr, hc, hro⟩ := take_owed_rows_and_ro s htk
  obtain ⟨_, _, hw⟩ := bind_ok_inv hw
  split at hw
  · obtain ⟨_, _, hw⟩ := bind_ok_inv hw
    simp only [lift, bind_ok] at hw
    obtain ⟨_, _, hw⟩ := bind_ok_inv hw
    obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hw)
    exact ⟨hr, hc, hro⟩
  · simp only [lift, bind_ok] at hw
    obtain ⟨_, _, hw⟩ := bind_ok_inv hw
    obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hw)
    exact ⟨hr, hc, hro⟩

private theorem encode_eq_of_fields_local (net : TcpProtoSpec.Network)
    (r seg : TcpProtoSpec.Segment)
    (hsp : r.header.srcPort = seg.header.srcPort)
    (hdp : r.header.dstPort = seg.header.dstPort)
    (hsq : r.header.seq = seg.header.seq)
    (hak : r.header.ack = seg.header.ack)
    (hfl : r.header.flags = seg.header.flags)
    (hwn : r.header.window = seg.header.window)
    (hur : r.header.urgent = seg.header.urgent)
    (hop : r.options = seg.options)
    (hdt : r.data = seg.data) :
    TcpProtoSpec.WireRoundTrip.encode net r = TcpProtoSpec.WireRoundTrip.encode net seg := by
  have hfr : ∀ c, TcpProtoSpec.WireRoundTrip.frame r c = TcpProtoSpec.WireRoundTrip.frame seg c := by
    intro c
    cases hr : r.header; cases hs : seg.header
    simp only [hr, hs] at hsp hdp hsq hak hfl hwn hur
    subst hsp hdp hsq hak hfl hwn hur
    simp only [TcpProtoSpec.WireRoundTrip.frame, hr, hs, hop]
  unfold TcpProtoSpec.WireRoundTrip.encode TcpProtoSpec.WireRoundTrip.checksumOf
    TcpProtoSpec.WireRoundTrip.raw
  rw [hfr 0, hop, hdt, hfr]

private theorem write_reset_encodes_owed (s : Tcp M Bf Rn Rw Ow) (out : Slice U8)
    {s2 : Tcp M Bf Rn Rw Ow} {out' : Slice U8}
    (hstart : s.owed_start.val < ((owedLaw laws).view s.owed).length)
    (hout : out.length =
      if (((owedLaw laws).view s.owed).val[s.owed_start.val]'hstart).ts_present then 32 else 20)
    (hw : Tcp.write_reset mem s out = ok (s2, out')) :
    let o := ((owedLaw laws).view s.owed).val[s.owed_start.val]'hstart
    let net := match o.ends.network with
      | .V4 l r => TcpProtoSpec.Network.ipv4 l.bv r.bv
      | .V6 l r => TcpProtoSpec.Network.ipv6 l.bv r.bv
    ∃ r : TcpProtoSpec.Segment,
      tcpOcts out'.val = TcpProtoSpec.WireRoundTrip.encode net r ∧
      r.header.srcPort = UInt16.ofNat o.ends.local_port.val ∧
      r.header.dstPort = UInt16.ofNat o.ends.remote_port.val ∧
      r.header.seq = UInt32.ofNat o.seq.val ∧
      r.header.ack = UInt32.ofNat o.ack.val ∧
      r.header.flags = TcpProtoSpec.Flags.ofNat o.flags.val ∧
      r.header.window = 0 ∧
      r.header.urgent = 0 ∧
      r.options = (if o.ts_present then
        [TcpProtoSpec.TcpOption.timestamps (UInt32.ofNat o.ts_val.val) (UInt32.ofNat o.ts_ecr.val)]
      else []) ∧
      r.data = [] := by
  dsimp only
  have htk_ex : ∃ o s_tk, Tcp.take_owed mem s = ok (o, s_tk) := by
    unfold Tcp.write_reset at hw
    obtain ⟨⟨o, s_tk⟩, htk, _⟩ := bind_ok_inv hw
    exact ⟨o, s_tk, htk⟩
  obtain ⟨o, s_tk, htk⟩ := htk_ex
  have ho_eq : o = ((owedLaw laws).view s.owed).val[s.owed_start.val]'hstart := by
    have htk' := htk
    unfold Tcp.take_owed at htk'
    rw [(owedLaw laws).as_ref, bind_ok] at htk'
    obtain ⟨o_idx, hidx, htk'⟩ := bind_ok_inv htk'
    obtain ⟨o_sp, hsp, hidx_v⟩ := ok_of_spec
      (Slice.index_usize_spec ((owedLaw laws).view s.owed) s.owed_start hstart)
    rw [hsp] at hidx; obtain rfl := ok_inj hidx
    obtain ⟨_, _, htk'⟩ := bind_ok_inv htk'
    obtain ⟨_, _, htk'⟩ := bind_ok_inv htk'
    simp only [lift, bind_ok] at htk'
    split at htk' <;> (obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj htk'); exact hidx_v)
  rw [← ho_eq] at hout ⊢
  obtain ⟨ab, hab, hab_fields⟩ : ∃ ab, fictionet_proto_tcp.segment.Summary.absent = ok ab ∧
      ab.mss = none ∧ ab.window_scale = none ∧ ab.timestamps = none ∧
      ab.sack_permitted = .No ∧ ab.sack_len.val = 0 :=
    ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hemp : List.map (fun b : U8 => UInt8.ofNat b.val) ((Std.Array.empty U8).to_slice).val =
      TcpProtoSpec.WireRoundTrip.optionBytes [] := by
    simp [Std.Array.empty, TcpProtoSpec.WireRoundTrip.optionBytes]
  have hfix : (fictionet_proto_tcp.segment.FIXED_LEN : Usize).val = 20 := by
    simp [fictionet_proto_tcp.segment.FIXED_LEN]
  cases hts : o.ts_present with
  | false =>
    simp only [hts, Bool.false_eq_true, ↓reduceIte] at hout ⊢
    let outgoing : fictionet_proto_tcp.segment.Outgoing :=
      { source_port := o.ends.local_port, destination_port := o.ends.remote_port,
        sequence := o.seq, acknowledgment := o.ack, flags := o.flags,
        window := 0#u16, urgent := 0#u16, options := ab }
    obtain ⟨⟨b', out''⟩, hw_rfc, hm⟩ := TcpSegmentRfc.write_rfc o.ends.network outgoing
      (Std.Array.empty U8).to_slice fictionet_proto_tcp.segment.FIXED_LEN out [] hemp
      (fun _ hx => by simp at hx)
    have hdrop : out.val.drop 20 = [] := List.drop_eq_nil_iff.mpr (Nat.le_of_eq hout)
    cases b' with
    | false =>
      exfalso
      simp only [outgoing, hab_fields.1, hab_fields.2.1, hab_fields.2.2.1, hab_fields.2.2.2.1,
        hab_fields.2.2.2.2, hfix, hdrop, List.nil_append, List.map_nil, List.length_nil,
        Nat.lt_irrefl, ↓reduceIte] at hm
      apply hm.2
      refine ⟨by omega, by omega, ⟨fun _ hx => by simp at hx, by decide⟩, by decide, ?_⟩
      cases o.ends.network <;>
        simp [TcpProtoSpec.fixedHeaderLen, TcpProtoSpec.WireRoundTrip.optionAreaOf,
          TcpProtoSpec.WireRoundTrip.optionBytes, TcpProtoSpec.maxSegmentLen]
    | true =>
      simp only [outgoing, hab_fields.1, hab_fields.2.1, hab_fields.2.2.1, hab_fields.2.2.2.1,
        hab_fields.2.2.2.2, hfix, hdrop, List.nil_append, List.map_nil, Nat.lt_irrefl,
        ↓reduceIte] at hm
      have hwr_calc : Tcp.write_reset mem s out = ok (s_tk, out'') := by
        unfold Tcp.write_reset
        simp [htk, hab, hts, lift, hw_rfc, outgoing]
      obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj (hwr_calc.symm.trans hw))
      exact ⟨_, hm.2.1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | true =>
    simp only [hts, ↓reduceIte] at hout ⊢
    let ab_ts : fictionet_proto_tcp.segment.Summary :=
      { ab with timestamps := some { value := o.ts_val, echo := o.ts_ecr } }
    let outgoing : fictionet_proto_tcp.segment.Outgoing :=
      { source_port := o.ends.local_port, destination_port := o.ends.remote_port,
        sequence := o.seq, acknowledgment := o.ack, flags := o.flags,
        window := 0#u16, urgent := 0#u16, options := ab_ts }
    have hadd32 : fictionet_proto_tcp.segment.FIXED_LEN + 12#usize = ok 32#usize := by
      obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.add_spec (x := fictionet_proto_tcp.segment.FIXED_LEN)
        (y := 12#usize) (by rw [hfix]; scalar_tac))
      rw [hz]; apply congrArg ok; apply UScalar.eq_of_val_eq
      have h12 : (12#usize).val = 12 := rfl
      have h32 : (32#usize).val = 32 := rfl
      omega
    obtain ⟨⟨b', out''⟩, hw_rfc, hm⟩ := TcpSegmentRfc.write_rfc o.ends.network outgoing
      (Std.Array.empty U8).to_slice 32#usize out [] hemp
      (fun _ hx => by simp at hx)
    have hdrop : out.val.drop 32 = [] := List.drop_eq_nil_iff.mpr (Nat.le_of_eq hout)
    have h32v : (32#usize).val = 32 := rfl
    have hts_opt_len : (TcpProtoSpec.WireRoundTrip.optionAreaOf
        [TcpProtoSpec.TcpOption.timestamps (UInt32.ofNat o.ts_val.val) (UInt32.ofNat o.ts_ecr.val)]).length = 12 := by
      simp [TcpProtoSpec.WireRoundTrip.optionAreaOf, TcpProtoSpec.WireRoundTrip.optionBytes,
        TcpProtoSpec.WireRoundTrip.encodeOption, TcpProtoSpec.WireRoundTrip.be4]
    cases b' with
    | false =>
      exfalso
      simp only [outgoing, ab_ts, hab_fields.1, hab_fields.2.1, hab_fields.2.2.2.1,
        hab_fields.2.2.2.2, h32v, hdrop, List.nil_append, List.append_nil, List.map_nil,
        List.length_nil, Nat.lt_irrefl, ↓reduceIte] at hm
      apply hm.2
      refine ⟨by omega, by omega, ⟨fun x hx => by simp at hx; subst hx; trivial, ?_⟩, ?_, ?_⟩
      · rw [hts_opt_len]; decide
      · simp [TcpProtoSpec.fixedHeaderLen, hts_opt_len]
      · cases o.ends.network <;>
          simp [TcpProtoSpec.fixedHeaderLen, hts_opt_len, TcpProtoSpec.maxSegmentLen]
    | true =>
      simp only [outgoing, ab_ts, hab_fields.1, hab_fields.2.1, hab_fields.2.2.2.1,
        hab_fields.2.2.2.2, h32v, hdrop, List.nil_append, List.append_nil, List.map_nil,
        Nat.lt_irrefl, ↓reduceIte] at hm
      have hwr_calc : Tcp.write_reset mem s out = ok (s_tk, out'') := by
        unfold Tcp.write_reset
        simp [htk, hab, hts, hadd32, lift, hw_rfc, outgoing, ab_ts]
      obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj (hwr_calc.symm.trans hw))
      exact ⟨_, hm.2.1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem pop_owed_host_queue_and_clock
    {s s'' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (ev : CallsEv Msg) (ost : OwedState) (entry : QueuedReply) (rest : List QueuedReply)
    (hRel : TcpTopRel mem laws config key s l h)
    (hs''_rows : s''.rows = s.rows)
    (hs''_clk : s''.clock = effNow s now)
    (hs''_key : s''.key = s.key)
    (hs''_ow : s''.owed = s.owed)
    (hs''_ro : s''.reports_owed = s.reports_owed)
    (hs''_ao : s''.advice_owed = s.advice_owed)
    (hs''_turn : s''.turn = s.turn)
    (hs''_dm : s''.deferred_mask = s.deferred_mask &&& ~~~DEFERRED_OWED)
    (hs''_da : s''.deferred_at = if (s.deferred_mask &&& ~~~DEFERRED_OWED) != 0#u8
      then s.deferred_at else seq.FAR)
    (hav : s''.owed_start.val = (s.owed_start.val + 1) % ((owedLaw laws).view s.owed).length)
    (hdv : s''.owed_len.val = s.owed_len.val - 1)
    (halt : s''.owed_start.val < ((owedLaw laws).view s.owed).length)
    (host_eq : owedState l = some ost)
    (hrep_eq : ost.replies = entry :: rest)
    (host_step : owedStep ost ev = some { ost with replies := rest })
    (hev_time : ev.time = some (effNow s now).val)
    (hev_host : toHostLog [ev] = [])
    (hev_rep : ∀ prs, reportsStep prs ev = some prs) :
    ClockInv mem laws config.receive_bytes key s'' (l ++ [ev]) ∧
    HostQueueInv mem laws s'' (l ++ [ev]) := by
  have hci := hRel.clock_inv
  have hq := hRel.host_queue
  have hclk_le : s.clock.val ≤ (effNow s now).val := by
    rw [effNow_val]; exact Nat.le_max_right _ _
  have hsame : toHostLog (l ++ [ev]) = toHostLog l := by
    rw [toHostLog_append, hev_host, List.append_nil]
  have hnd : NonDecreasing (l ++ [ev]) :=
    TcpLayerTopTimersReset.nonDecreasing_append_singleton hci.non_decreasing
      (fun e he ta hta =>
        le_trans (TcpLayerTopTimersReset.calls_time_le_clock hci e he ta hta) hclk_le)
      hev_time
  obtain ⟨ost0, host0, host_len, host_rep, host_nd, host_ab1, host_ab2⟩ := hq.owed_match
  rw [host_eq] at host0; obtain rfl := Option.some.inj host0
  have host' : owedState (l ++ [ev]) = some { ost with replies := rest } := by
    unfold owedState at host_eq ⊢
    rw [owedFrom_append, host_eq]
    simp only [Option.bind_some, owedFrom, host_step]
  obtain ⟨prs, hprs, hprs_rest⟩ := hq.pending_reports_match
  have hprs' : pendingReports (l ++ [ev]) = some prs := by
    unfold pendingReports at hprs ⊢
    rw [pendingReportsFrom_append, hprs]
    simp only [Option.bind_some, pendingReportsFrom, hev_rep prs]
  have hclr_bits : ((s.deferred_mask &&& ~~~DEFERRED_OWED) &&& ~~~(DEFERRED_ROWS ||| DEFERRED_OWED)) = 0#u8 := by
    apply UScalar.eq_of_val_eq
    have hm : (s.deferred_mask &&& ~~~(DEFERRED_ROWS ||| DEFERRED_OWED)).bv = 0#8 := by
      rw [hq.deferred_mask_bits]; rfl
    have hbv : ((s.deferred_mask &&& ~~~DEFERRED_OWED) &&& ~~~(DEFERRED_ROWS ||| DEFERRED_OWED)).bv = 0#8 := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      have hmi := congrArg (fun x : BitVec 8 => x[i]) hm
      simp only [UScalar.bv_and, UScalar.bv_not, UScalar.bv_or,
        BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_or, BitVec.getElem_zero] at hmi ⊢
      cases hm1 : s.deferred_mask.bv[i] <;> cases hr1 : DEFERRED_ROWS.bv[i] <;>
        cases ho1 : DEFERRED_OWED.bv[i] <;> simp [hm1, hr1, ho1] at hmi ⊢
    exact congrArg BitVec.toNat hbv
  have hclr_owed : ((s.deferred_mask &&& ~~~DEFERRED_OWED) &&& DEFERRED_OWED) = 0#u8 := by
    apply UScalar.eq_of_val_eq
    have hbv : ((s.deferred_mask &&& ~~~DEFERRED_OWED) &&& DEFERRED_OWED).bv = 0#8 := by
      rw [UScalar.bv_and, UScalar.bv_and, UScalar.bv_not, BitVec.and_assoc, BitVec.not_and_self]
      simp
    exact congrArg BitVec.toNat hbv
  have hclr_rows : ((s.deferred_mask &&& ~~~DEFERRED_OWED) &&& DEFERRED_ROWS) =
      (s.deferred_mask &&& DEFERRED_ROWS) := by
    apply UScalar.eq_of_val_eq
    have h1 : (~~~DEFERRED_OWED.bv) &&& DEFERRED_ROWS.bv = DEFERRED_ROWS.bv := by
      unfold DEFERRED_OWED DEFERRED_ROWS; decide
    have hbv : ((s.deferred_mask &&& ~~~DEFERRED_OWED) &&& DEFERRED_ROWS).bv =
        (s.deferred_mask &&& DEFERRED_ROWS).bv := by
      rw [UScalar.bv_and, UScalar.bv_and, UScalar.bv_and, UScalar.bv_not, BitVec.and_assoc, h1]
    exact congrArg BitVec.toNat hbv
  have hmod_shift : ∀ (start k cap : Nat),
      ((start + 1) % cap + k) % cap = (start + (k + 1)) % cap := fun start k cap => by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
  refine ⟨?_, ?_⟩
  · exact
      { key_eq := by rw [hs''_key]; exact hci.key_eq
        non_decreasing := hnd
        clock_eq := by
          rw [hs''_clk, TcpLayerTopTimersReset.latest_append,
            TcpLayerTopTimersReset.latest_singleton _ _ (effNow s now).val hev_time, ← hci.clock_eq]
          omega
        host_time_le := fun e he ta hta => by
          rw [hsame] at he; rw [hs''_clk]
          exact le_trans (hci.host_time_le e he ta hta) hclk_le
        owed_cap_pos := by rw [hs''_ow]; exact hci.owed_cap_pos
        owed_cap_ok := by rw [hs''_ow]; exact hci.owed_cap_ok
        owed_len_le := by rw [hs''_ow, hdv]; have := hci.owed_len_le; omega
        owed_start_lt := by rw [hs''_ow]; exact halt
        turn_bound := fun n hn hpos' => by
          rw [hs''_rows] at hn; rw [hs''_turn]; exact hci.turn_bound n hn hpos'
        deferred_clock := fun hne => by
          rw [hs''_dm] at hne
          have hdm_ne : s.deferred_mask ≠ 0#u8 := fun h0 => by
            apply hne; rw [h0]; apply UScalar.eq_of_val_eq; rw [UScalar.val_and]; simp
          rw [hs''_da, hs''_clk]
          have hne_b : ((s.deferred_mask &&& ~~~DEFERRED_OWED) != 0#u8) = true := bne_iff_ne.mpr hne
          simp only [hne_b, ↓reduceIte]
          exact le_trans (hci.deferred_clock hdm_ne) hclk_le
        row_now_le := fun j r' hs' => by
          have hs0 : SlotSome mem s j r' := by unfold SlotSome at hs' ⊢; rwa [hs''_rows] at hs'
          rw [hs''_clk]
          exact le_trans (hci.row_now_le j r' hs0) hclk_le
        row_ecn_hold_clock := fun j r' hs' => by
          have hs0 : SlotSome mem s j r' := by unfold SlotSome at hs' ⊢; rwa [hs''_rows] at hs'
          rw [hs''_clk]
          exact (hci.row_ecn_hold_clock j r' hs0).clock_mono hclk_le }
  · exact
      { owed_match := by
          refine ⟨{ ost with replies := rest }, host', ?_, ?_, host_nd, ?_, ?_⟩
          · dsimp only
            rw [hdv]; rw [hrep_eq, List.length_cons] at host_len; omega
          · intro k hk
            dsimp only at hk ⊢
            rw [hdv] at hk
            rw [hs''_ow, hav, hmod_shift]
            obtain ⟨item, ent, hitem, hent, hm⟩ := host_rep (k + 1) (by omega)
            rw [hrep_eq] at hent
            exact ⟨item, ent, hitem, hent, hm⟩
          · intro nm' ent hmem
            obtain ⟨j, r0, e', sq', tos', hop', ts_p', ts_v', ts_e', hs0, hid, hrs0, hm⟩ :=
              host_ab1 nm' ent hmem
            exact ⟨j, r0, e', sq', tos', hop', ts_p', ts_v', ts_e',
              by unfold SlotSome at hs0 ⊢; rwa [hs''_rows], hid, hrs0, hm⟩
          · intro j r' e' sq' tos' hop' ts_p' ts_v' ts_e' hs' hrs'
            have hs0 : SlotSome mem s j r' := by unfold SlotSome at hs' ⊢; rwa [hs''_rows] at hs'
            exact host_ab2 j r' e' sq' tos' hop' ts_p' ts_v' ts_e' hs0 hrs'
        deferred_rows_sync := fun ⟨j, r', hs', hst, hbit⟩ => by
          have hs0 : SlotSome mem s j r' := by unfold SlotSome at hs' ⊢; rwa [hs''_rows] at hs'
          rw [hs''_dm, hclr_rows]
          exact hq.deferred_rows_sync ⟨j, r', hs0, hst, hbit⟩
        deferred_row_logged := fun j r' hs' hst hbit => by
          have hs0 : SlotSome mem s j r' := by unfold SlotSome at hs' ⊢; rwa [hs''_rows] at hs'
          have hrows_ne : ((s.deferred_mask &&& ~~~DEFERRED_OWED) &&& DEFERRED_ROWS) ≠ 0#u8 := by
            rw [hclr_rows]; exact hq.deferred_rows_sync ⟨j, r', hs0, hst, hbit⟩
          have hdm_ne : (s.deferred_mask &&& ~~~DEFERRED_OWED) ≠ 0#u8 := fun h0 => by
            apply hrows_ne; rw [h0]; apply UScalar.eq_of_val_eq; rw [UScalar.val_and]; simp
          have hdm_b : ((s.deferred_mask &&& ~~~DEFERRED_OWED) != 0#u8) = true := bne_iff_ne.mpr hdm_ne
          rw [hs''_da]; simp only [hdm_b, ↓reduceIte]
          exact List.mem_append_left _ (hq.deferred_row_logged j r' hs0 hst hbit)
        deferred_owed_imp := fun hne => by rw [hs''_dm] at hne; exact absurd hclr_owed hne
        deferred_mask_bits := by rw [hs''_dm]; exact hclr_bits
        deferred_at_far := fun h0 => by
          rw [hs''_dm] at h0; rw [hs''_da, h0]; simp
        reports_owed_sound := fun hr j r' hs' => by
          have hs0 : SlotSome mem s j r' := by unfold SlotSome at hs' ⊢; rwa [hs''_rows] at hs'
          rw [hs''_ro] at hr; exact hq.reports_owed_sound hr j r' hs0
        advice_owed_sound := fun ha j r' hs' => by
          have hs0 : SlotSome mem s j r' := by unfold SlotSome at hs' ⊢; rwa [hs''_rows] at hs'
          rw [hs''_ao] at ha; exact hq.advice_owed_sound ha j r' hs0
        pending_reports_match := by
          obtain ⟨hndp, hp2, hp3⟩ := hprs_rest
          refine ⟨prs, hprs', hndp, fun j r' hs' => ?_, fun nm' r => ?_⟩
          · have hs0 : SlotSome mem s j r' := by unfold SlotSome at hs' ⊢; rwa [hs''_rows] at hs'
            exact hp2 j r' hs0
          · rw [hp3 nm' r]
            constructor
            · rintro ⟨j, r0, hs0, hid, hr⟩
              exact ⟨j, r0, by unfold SlotSome at hs0 ⊢; rwa [hs''_rows], hid, hr⟩
            · rintro ⟨j, r', hs', hid, hr⟩
              have hs0 : SlotSome mem s j r' := by unfold SlotSome at hs' ⊢; rwa [hs''_rows] at hs'
              exact ⟨j, r', hs0, hid, hr⟩ }

private theorem take_owed_fields_readback (s : Tcp M Bf Rn Rw Ow) {o : Owed} {s2 : Tcp M Bf Rn Rw Ow}
    (hstart : s.owed_start.val < ((owedLaw laws).view s.owed).length)
    (_hlen : s.owed_len.val ≤ ((owedLaw laws).view s.owed).length)
    (hpos : 0 < s.owed_len.val)
    (ht : Tcp.take_owed mem s = ok (o, s2)) :
    s2.rows = s.rows ∧ s2.clock = s.clock ∧ s2.key = s.key ∧ s2.owed = s.owed ∧
    s2.reports_owed = s.reports_owed ∧ s2.advice_owed = s.advice_owed ∧ s2.turn = s.turn ∧
    s2.deferred_mask = s.deferred_mask &&& ~~~DEFERRED_OWED ∧
    s2.deferred_at = (if (s.deferred_mask &&& ~~~DEFERRED_OWED) != 0#u8 then s.deferred_at else seq.FAR) ∧
    s2.owed_start.val = (s.owed_start.val + 1) % ((owedLaw laws).view s.owed).length ∧
    s2.owed_len.val = s.owed_len.val - 1 ∧
    s2.owed_start.val < ((owedLaw laws).view s.owed).length := by
  set cap := ((owedLaw laws).view s.owed).length
  have hcap_pos : 0 < cap := by omega
  have hlen_places : (Slice.len ((owedLaw laws).view s.owed)).val = cap := Slice.len_val _
  have h1 : s.owed_start.val + (1#usize).val ≤ UScalar.max .Usize := by
    have hc := (Slice.len ((owedLaw laws).view s.owed)).hBounds
    have h1v : (1#usize : Usize).val = 1 := rfl
    simp only [UScalar.max]; omega
  obtain ⟨i, hi, hiv⟩ := ok_of_spec (UScalar.add_spec (x := s.owed_start) (y := 1#usize) h1)
  have hiv' : i.val = s.owed_start.val + 1 := by simpa using hiv
  obtain ⟨d0, hd0, hdv⟩ := ok_of_spec
    (UScalar.sub_spec (x := s.owed_len) (y := 1#usize) (by simp; omega))
  have hdv' : d0.val = s.owed_len.val - 1 := by simpa using hdv.1
  have ha_ex : ∃ a : Usize,
      after s.owed_start (Slice.len ((owedLaw laws).view s.owed)) = ok a ∧
      a.val = (s.owed_start.val + 1) % cap ∧ a.val < cap := by
    unfold after
    rw [hi, bind_ok]
    by_cases hlt : i < Slice.len ((owedLaw laws).view s.owed)
    · have hltv : i.val < cap := by rw [← hlen_places]; exact hlt
      refine ⟨i, by simp only [hlt, ↓reduceIte], ?_, hltv⟩
      rw [hiv', Nat.mod_eq_of_lt (by omega)]
    · have hgev : cap ≤ i.val := by
        have : ¬ i.val < (Slice.len ((owedLaw laws).view s.owed)).val := hlt; omega
      have heq : s.owed_start.val + 1 = cap := by omega
      exact ⟨0#usize, by simp only [hlt, Bool.false_eq_true, ↓reduceIte],
        by rw [heq, Nat.mod_self]; rfl, hcap_pos⟩
  obtain ⟨a, ha, hav, halt⟩ := ha_ex
  unfold Tcp.take_owed at ht
  rw [(owedLaw laws).as_ref, bind_ok] at ht
  obtain ⟨_, _, ht⟩ := bind_ok_inv ht
  dsimp only at ht
  rw [ha, bind_ok, hd0, bind_ok] at ht
  simp only [lift, bind_ok] at ht
  by_cases hm0 : (s.deferred_mask &&& ~~~DEFERRED_OWED) = 0#u8
  · have hdm_f : ((s.deferred_mask &&& ~~~DEFERRED_OWED) != 0#u8) = false :=
      bne_eq_false_iff_eq.mpr hm0
    simp only [hm0, hdm_f, Bool.false_eq_true, ↓reduceIte] at ht ⊢
    obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj ht)
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hav, hdv', halt⟩
  · have hdm_t : ((s.deferred_mask &&& ~~~DEFERRED_OWED) != 0#u8) = true :=
      bne_iff_ne.mpr hm0
    simp only [hm0, hdm_t, ↓reduceIte] at ht ⊢
    obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj ht)
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hav, hdv', halt⟩

/-- Unconditional `Layer.emit` on `Prepared.Reset` over `TcpTopInvPlus`. -/
theorem emit_reset_plus {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (rq : fictionet_interface_datagrams.IpSend U32 Unit) (out : Slice U8)
    (H : TcpTopInvPlus mem laws config key s l h)
    (hp : s.prepared = Prepared.Reset)
    (hpos : 0 < s.owed_len.val)
    (hrq : send_of_owed (((owedLaw laws).view s.owed).val[s.owed_start.val]'H.clock_inv.owed_start_lt)
      (if (((owedLaw laws).view s.owed).val[s.owed_start.val]'H.clock_inv.owed_start_lt).ts_present
       then 32#usize else fictionet_proto_tcp.segment.FIXED_LEN) = ok rq)
    (hout : out.length =
      if (((owedLaw laws).view s.owed).val[s.owed_start.val]'H.clock_inv.owed_start_lt).ts_present
      then 32 else 20) :
    ∃ s'' out' es, (tcpTakes mem).LayerInst.emit s now out = ok (s'', out') ∧
      out'.length = (if (((owedLaw laws).view s.owed).val[s.owed_start.val]'H.clock_inv.owed_start_lt).ts_present
        then 32 else 20) ∧
      TcpTopInvPlus mem laws config key s'' (l ++ es) (h ++ [.down (.unit rq out'.val)]) ∧
      (tcpHostForm config.receive_bytes key).At
        ((tcpHostForm config.receive_bytes key).clock l now) es ∧
      OnTime (tcpHostForm config.receive_bytes key) l es
        ((tcpHostForm config.receive_bytes key).clock l now)
        ((tcpHostForm config.receive_bytes key).clock l now) := by
  obtain ⟨s'', out', _, hemit, hlen', _, _, _⟩ :=
    TcpLayerTopTimersReset.emit_reset_rel now rq out H.toRel hp hpos hrq hout
  obtain ⟨cs, hR, ⟨hRows, hRec⟩, hnb, hdue⟩ := H.witness
  have hci := H.clock_inv
  have hq := H.host_queue
  -- Read back `write_chosen` on `s` (`prepared = .Reset`)
  have hwc : Tcp.write_chosen mem s now out = ok (s'', out') := hemit
  unfold Tcp.write_chosen at hwc
  rw [step_clock_eq, bind_ok] at hwc
  let s1 := stepped s now
  have hs1_prep : s1.prepared = Prepared.Reset := by unfold s1 stepped; split <;> exact hp
  have hs1_rows : s1.rows = s.rows := by unfold s1 stepped; split <;> rfl
  have hs1_clk : s1.clock = effNow s now := stepped_clock s now
  have hs1_key : s1.key = s.key := by unfold s1 stepped; split <;> rfl
  have hs1_ow : s1.owed = s.owed := by unfold s1 stepped; split <;> rfl
  have hs1_os : s1.owed_start = s.owed_start := by unfold s1 stepped; split <;> rfl
  have hs1_ol : s1.owed_len = s.owed_len := by unfold s1 stepped; split <;> rfl
  have hs1_ro : s1.reports_owed = s.reports_owed := by unfold s1 stepped; split <;> rfl
  have hs1_ao : s1.advice_owed = s.advice_owed := by unfold s1 stepped; split <;> rfl
  have hs1_turn : s1.turn = s.turn := by unfold s1 stepped; split <;> rfl
  have hs1_dm : s1.deferred_mask = s.deferred_mask := by unfold s1 stepped; split <;> rfl
  have hs1_da : s1.deferred_at = s.deferred_at := by unfold s1 stepped; split <;> rfl
  simp only [uncurry_apply_pair, show (stepped s now).prepared = .Reset from hs1_prep] at hwc
  obtain ⟨⟨s_wr, out_wr⟩, hwr, hwc⟩ := bind_ok_inv hwc
  simp only [uncurry_apply_pair] at hwc
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hwc)
  have hstart1 : s1.owed_start.val < ((owedLaw laws).view s1.owed).length := by
    rw [hs1_ow, hs1_os]; exact hci.owed_start_lt
  have hlen1 : s1.owed_len.val ≤ ((owedLaw laws).view s1.owed).length := by
    rw [hs1_ow, hs1_ol]; exact hci.owed_len_le
  have hpos1 : 0 < s1.owed_len.val := by rw [hs1_ol]; exact hpos
  have ho_eq : ((owedLaw laws).view s1.owed).val[s1.owed_start.val]'hstart1 =
      ((owedLaw laws).view s.owed).val[s.owed_start.val]'hci.owed_start_lt := by
    simp only [hs1_ow, hs1_os]
  obtain ⟨r, henc_eq, hsp, hdp, hsq, hak, hfl, hwn, hur, hop, hdt⟩ :=
    write_reset_encodes_owed (laws := laws) s1 out hstart1 (by rw [ho_eq]; exact hout) hwr
  rw [ho_eq] at henc_eq hsp hdp hsq hak hfl hop
  -- Extract `take_owed` inside `hwr` for `s_wr`'s fields
  have hs_wr_fields :
      s_wr.rows = s.rows ∧ s_wr.clock = effNow s now ∧ s_wr.key = s.key ∧ s_wr.owed = s.owed ∧
      s_wr.reports_owed = s.reports_owed ∧ s_wr.advice_owed = s.advice_owed ∧ s_wr.turn = s.turn ∧
      s_wr.deferred_mask = s.deferred_mask &&& ~~~DEFERRED_OWED ∧
      s_wr.deferred_at = (if (s.deferred_mask &&& ~~~DEFERRED_OWED) != 0#u8 then s.deferred_at else seq.FAR) ∧
      s_wr.owed_start.val = (s.owed_start.val + 1) % ((owedLaw laws).view s.owed).length ∧
      s_wr.owed_len.val = s.owed_len.val - 1 ∧
      s_wr.owed_start.val < ((owedLaw laws).view s.owed).length := by
    unfold Tcp.write_reset at hwr
    obtain ⟨⟨_, s_tk⟩, htk, hwr⟩ := bind_ok_inv hwr
    simp only [uncurry_apply_pair] at hwr
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12⟩ :=
      take_owed_fields_readback (laws := laws) s1 hstart1 hlen1 hpos1 htk
    rw [hs1_rows] at f1; rw [hs1_clk] at f2; rw [hs1_key] at f3; rw [hs1_ow] at f4 f10 f12
    rw [hs1_ro] at f5; rw [hs1_ao] at f6; rw [hs1_turn] at f7; rw [hs1_dm] at f8 f9
    rw [hs1_da] at f9; rw [hs1_os] at f10; rw [hs1_ol] at f11
    obtain ⟨_, _, hwr⟩ := bind_ok_inv hwr
    split at hwr
    · obtain ⟨_, _, hwr⟩ := bind_ok_inv hwr
      simp only [lift, bind_ok] at hwr
      obtain ⟨_, _, hwr⟩ := bind_ok_inv hwr
      obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hwr)
      exact ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12⟩
    · simp only [lift, bind_ok] at hwr
      obtain ⟨_, _, hwr⟩ := bind_ok_inv hwr
      obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hwr)
      exact ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12⟩
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12⟩ := hs_wr_fields
  set o := ((owedLaw laws).view s.owed).val[s.owed_start.val]'hci.owed_start_lt
  obtain ⟨ost, host_eq, host_len, host_rep, -⟩ := hq.owed_match
  have hrep_ne : ost.replies ≠ [] := by intro h0; rw [h0] at host_len; simp at host_len; omega
  rcases List.exists_cons_of_ne_nil hrep_ne with ⟨entry, rest, hrep_eq⟩
  obtain ⟨item0, ent0, hitem0, hent0, hmatch⟩ := host_rep 0 hpos
  have hidx0 : (s.owed_start.val + 0) % ((owedLaw laws).view s.owed).length = s.owed_start.val := by
    rw [Nat.add_zero, Nat.mod_eq_of_lt hci.owed_start_lt]
  rw [hidx0, List.getElem?_eq_getElem hci.owed_start_lt] at hitem0
  obtain rfl := Option.some.inj hitem0
  rw [hrep_eq] at hent0
  obtain rfl := Option.some.inj hent0
  have hlen_u_le : (if o.ts_present then 32#usize else fictionet_proto_tcp.segment.FIXED_LEN).val ≤ 4294967295 := by
    cases o.ts_present <;> simp [fictionet_proto_tcp.segment.FIXED_LEN]
  obtain ⟨hrq_src, hrq_dst, hrq_proto, hrq_tos, hrq_hop, hrq_df, hrq_pay⟩ :=
    TcpLayerTopTimersReset.send_of_owed_fields o _ hlen_u_le rq hrq
  have hrq_pay' : rq.payload.val = if o.ts_present then 32 else 20 := by
    rw [hrq_pay]; cases o.ts_present <;> simp [fictionet_proto_tcp.segment.FIXED_LEN]
  have hclk_le : s.clock.val ≤ (effNow s now).val := by rw [effNow_val]; exact Nat.le_max_right _ _
  obtain ⟨prs, hprs, -⟩ := hq.pending_reports_match
  cases entry with
  | reply arr seg bs =>
    obtain ⟨ha_dst, ha_src, _, _, hseg_sp, hseg_dp, hseg_sq, hseg_ak, hseg_fl,
      hseg_wn, hseg_ur, hseg_dt, hseg_op, hbs_eq, _⟩ := hmatch
    let ev : CallsEv Msg := .sendReply (effNow s now).val arr seg bs
    have hocts_eq : tcpOcts out_wr.val = bs := by
      rw [henc_eq, hbs_eq]
      exact encode_eq_of_fields_local _ r seg (hsp.trans hseg_sp.symm) (hdp.trans hseg_dp.symm)
        (hsq.trans hseg_sq.symm) (hak.trans hseg_ak.symm) (hfl.trans hseg_fl.symm)
        (hwn.trans hseg_wn.symm) (hur.trans hseg_ur.symm) (hop.trans hseg_op.symm) (hdt.trans hseg_dt.symm)
    have hstep : HostCalls.owedStep ost ev = some { ost with replies := rest } := by
      simp [HostCalls.owedStep, ev, hrep_eq]
    have hnd : NonDecreasing (l ++ [ev]) :=
      TcpLayerTopTimersReset.nonDecreasing_append_singleton hci.non_decreasing
        (fun e he ta hta => le_trans (TcpLayerTopTimersReset.calls_time_le_clock hci e he ta hta) hclk_le) rfl
    have hKept' : Kept (tcpHostForm config.receive_bytes key) tcpReading (l ++ [ev])
        (h ++ [.down (.unit rq out_wr.val)]) :=
      TcpLayerTopTimersReset.kept_append_down_unit H.kept (by simp [toHostLog, ev]) rfl rfl rfl rfl
        (by
          simp only [tcpReading]
          exact ⟨hrq_src.trans ha_dst.symm, hrq_dst.trans ha_src.symm, hrq_proto,
            by rw [hrq_pay', ← hlen'], hocts_eq⟩)
        ⟨{ ost with replies := rest }, by unfold owedState at host_eq ⊢; rw [owedFrom_append, host_eq]; simp [owedFrom, hstep]⟩
        ⟨prs, by unfold pendingReports at hprs ⊢; rw [pendingReportsFrom_append, hprs]; rfl⟩
        hnd
    obtain ⟨hClk', hQ'⟩ := pop_owed_host_queue_and_clock (s'' := { s_wr with prepared := .Nothing })
      now ev ost (.reply arr seg bs) rest
      H.toRel f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 host_eq hrep_eq hstep rfl
      (by simp [toHostLog, ev]) (fun _ => rfl)
    have hsame : toHostLog (l ++ [ev]) = toHostLog l := by simp [toHostLog_append, toHostLog, ev]
    have hStep := recordsStep_same_host_same_rows (s' := { s_wr with prepared := .Nothing })
      hR hRows hnb hdue f1 (by change s.clock.val ≤ s_wr.clock.val; rw [f2]; exact hclk_le)
      f5 hsame
      (TcpLayerTopTimersReset.recoverable_back_of_own ⟨rfl, rfl⟩ rfl
        (by rw [← hci.clock_eq]; exact hclk_le))
    have ⟨cs', hR', hRows', hnb', hdue', _⟩ := hStep
    have hRel' : TcpTopRel mem laws config key { s_wr with prepared := .Nothing } (l ++ [ev])
        (h ++ [.down (.unit rq out_wr.val)]) :=
      ⟨hKept', hClk', hQ', ⟨cs', hR', hRows', hnb', hdue'⟩,
        hsame.symm ▸ H.no_wire_close, hsame.symm ▸ H.open_first⟩
    have hAt : (tcpHostForm config.receive_bytes key).At
        ((tcpHostForm config.receive_bytes key).clock l now) [ev] := by
      intro e he t' ht'
      simp only [List.mem_singleton] at he; subst he
      rw [← TcpLayerTopTimersReset.effNow_eq_clock now hci]; exact (Option.some.inj ht').symm
    have hRows_cs : RowsInv mem laws config key { s_wr with prepared := .Nothing } cs (l ++ [ev]) := by
      have hslot_iff : ∀ i row, SlotSome mem { s_wr with prepared := .Nothing } i row ↔ SlotSome mem s i row :=
        fun i row => by unfold SlotSome; exact f1 ▸ Iff.rfl
      exact
        { count_ok := by dsimp only; rw [f1]; exact hRows.count_ok
          gen_mono := fun i row g hs hg => by
            rw [hslot_iff] at hs; rw [hsame] at hg; exact hRows.gen_mono i row g hs hg
          cold_mask_sound := fun i row hs => hRows.cold_mask_sound i row ((hslot_iff i row).1 hs)
          live_no_reset := fun i row hs => hRows.live_no_reset i row ((hslot_iff i row).1 hs)
          live_no_close_report := fun i row hs => hRows.live_no_close_report i row ((hslot_iff i row).1 hs)
          est_fin_none := fun i row hs => hRows.est_fin_none i row ((hslot_iff i row).1 hs)
          est_recv_fin := fun i row hs => hRows.est_recv_fin i row ((hslot_iff i row).1 hs)
          rx_shift_eq := fun i row hs => hRows.rx_shift_eq i row ((hslot_iff i row).1 hs)
          retrans_limits_wf := fun i row hs => hRows.retrans_limits_wf i row ((hslot_iff i row).1 hs)
          syn_una_iss_sync := fun i row hs => hRows.syn_una_iss_sync i row ((hslot_iff i row).1 hs)
          ts_offset_sync := fun i row hs => hRows.ts_offset_sync i row ((hslot_iff i row).1 hs)
          receive_shift_sync := fun i row hs => hRows.receive_shift_sync i row ((hslot_iff i row).1 hs)
          pre_sync_clean := fun i row hs => hRows.pre_sync_clean i row ((hslot_iff i row).1 hs)
          send_max_le_buf := fun i row hs => hRows.send_max_le_buf i row ((hslot_iff i row).1 hs)
          reopen_no_syn_data := fun nm hnm => by rw [hsame] at hnm; exact hRows.reopen_no_syn_data nm hnm
          listen_start_clean := fun nm hnm => by rw [hsame] at hnm; exact hRows.listen_start_clean nm hnm
          all_syns_ws := fun nm hnm => by rw [hsame] at hnm; exact hRows.all_syns_ws nm hnm
          slot_wf := fun i row hs => by
            obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hcl, hli, hft⟩ :=
              hRows.slot_wf i row ((hslot_iff i row).1 hs)
            refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hcl, fun hl => ?_, fun hf => ?_⟩
            · obtain ⟨a, inc, b, hm, c⟩ := hli hl; exact ⟨a, inc, b, rmi_same_host_local _ _ hsame hm, c⟩
            · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
                a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, inc, b, hm, c⟩ := hft hf
              exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
                a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, inc, b, rmi_same_host_local _ _ hsame hm, c⟩
          closed_inc_ended := fun nm hnm inc hinc hno => by
            rw [hsame] at hnm
            obtain ⟨he1, he2, he3⟩ := hRows.closed_inc_ended nm hnm inc hinc (fun ⟨i, row, hs, hst, hid, hm⟩ =>
              hno ⟨i, row, (hslot_iff i row).2 hs, hst, hid, rmi_same_host_local _ _ hsame hm⟩)
            exact ⟨he1, he2, fun hrec' =>
              let ⟨ha, hf⟩ := he3 (TcpLayerTopTimersReset.recoverable_back_of_own ⟨rfl, rfl⟩ rfl
                (by rw [← hci.clock_eq]; exact hclk_le) hrec')
              ⟨TcpLayerTopRecoverable.ackDeadlinesOkCalls_append_right ha,
               TcpLayerTopRecoverable.finishedAckOkCalls_append_right hf⟩⟩
          unique_tcb := fun i j r1 r2 hij hs1 hs2 =>
            hRows.unique_tcb i j r1 r2 hij ((hslot_iff i r1).1 hs1) ((hslot_iff j r2).1 hs2)
          unique_listen := fun i j r1 r2 hij hs1 hs2 =>
            hRows.unique_listen i j r1 r2 hij ((hslot_iff i r1).1 hs1) ((hslot_iff j r2).1 hs2)
          reopen_saved_sync := fun i row inc ha htw =>
            hRows.reopen_saved_sync i row inc
              ⟨(hslot_iff i row).1 ha.1, ha.2.1, ha.2.2.1, rmi_same_host_local _ _ hsame.symm ha.2.2.2⟩ htw }
    have hOn : OnTime (tcpHostForm config.receive_bytes key) l [ev]
        ((tcpHostForm config.receive_bytes key).clock l now)
        ((tcpHostForm config.receive_bytes key).clock l now) := by
      rw [← TcpLayerTopTimersReset.effNow_eq_clock now hci]
      exact TcpLayerTopRecoverable.onTime_of_rel_same_host hci hClk' hQ' hR hRows hRows_cs hsame
        hclk_le (by change s_wr.clock.val ≤ (effNow s now).val; rw [f2]) hKept'.allowed.2.2.2.2.1
    exact ⟨{ s_wr with prepared := .Nothing }, out_wr, [ev], hemit, hlen',
      TcpTopInvPlus.of_step hRel' hStep hRec, hAt, hOn⟩
  | conn src' dst' tx more =>
    obtain ⟨hsrc', hdst', hds, htl, hseg_sp, hseg_dp, hseg_sq, hseg_ak, hseg_fl,
      hseg_wn, hseg_ur, hseg_dt, hseg_op, hbs_eq, hdf, hect, _⟩ := hmatch
    let ev : CallsEv Msg := .sendConnReply (effNow s now).val src' dst' tx more
    have hocts_eq : tcpOcts out_wr.val = tx.bytes := by
      rw [henc_eq, hbs_eq]
      exact encode_eq_of_fields_local _ r tx.seg (hsp.trans hseg_sp.symm) (hdp.trans hseg_dp.symm)
        (hsq.trans hseg_sq.symm) (hak.trans hseg_ak.symm) (hfl.trans hseg_fl.symm)
        (hwn.trans hseg_wn.symm) (hur.trans hseg_ur.symm) (hop.trans hseg_op.symm) (hdt.trans hseg_dt.symm)
    have hstep : HostCalls.owedStep ost ev = some { ost with replies := rest } := by
      simp [HostCalls.owedStep, ev, hrep_eq]
    have hnd : NonDecreasing (l ++ [ev]) :=
      TcpLayerTopTimersReset.nonDecreasing_append_singleton hci.non_decreasing
        (fun e he ta hta => le_trans (TcpLayerTopTimersReset.calls_time_le_clock hci e he ta hta) hclk_le) rfl
    have hKept' : Kept (tcpHostForm config.receive_bytes key) tcpReading (l ++ [ev])
        (h ++ [.down (.unit rq out_wr.val)]) :=
      TcpLayerTopTimersReset.kept_append_down_unit H.kept (by simp [toHostLog, ev]) rfl rfl rfl rfl
        (by
          simp only [tcpReading]
          exact ⟨hrq_src.trans hsrc'.symm, hrq_dst.trans hdst'.symm, hrq_proto,
            hrq_df.trans hdf.symm, by rw [hrq_tos]; exact hds,
            fun v hv => htl v (by rw [← hrq_hop]; exact hv),
            by rw [hrq_tos]; exact hect.symm, by rw [hrq_pay', ← hlen'], hocts_eq⟩)
        ⟨{ ost with replies := rest }, by unfold owedState at host_eq ⊢; rw [owedFrom_append, host_eq]; simp [owedFrom, hstep]⟩
        ⟨prs, by unfold pendingReports at hprs ⊢; rw [pendingReportsFrom_append, hprs]; rfl⟩
        hnd
    obtain ⟨hClk', hQ'⟩ := pop_owed_host_queue_and_clock (s'' := { s_wr with prepared := .Nothing })
      now ev ost (.conn src' dst' tx more) rest
      H.toRel f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 host_eq hrep_eq hstep rfl
      (by simp [toHostLog, ev]) (fun _ => rfl)
    have hsame : toHostLog (l ++ [ev]) = toHostLog l := by simp [toHostLog_append, toHostLog, ev]
    have hrec_bk := TcpLayerTopTimersReset.recoverable_back_of_own (l := l) (ev := ev)
      ⟨rfl, rfl⟩ rfl (by rw [← hci.clock_eq]; exact hclk_le)
    have hStep := recordsStep_same_host_same_rows (s' := { s_wr with prepared := .Nothing })
      hR hRows hnb hdue f1 (by change s.clock.val ≤ s_wr.clock.val; rw [f2]; exact hclk_le)
      f5 hsame hrec_bk
    have ⟨cs', hR', hRows', hnb', hdue', _⟩ := hStep
    have hRel' : TcpTopRel mem laws config key { s_wr with prepared := .Nothing } (l ++ [ev])
        (h ++ [.down (.unit rq out_wr.val)]) :=
      ⟨hKept', hClk', hQ', ⟨cs', hR', hRows', hnb', hdue'⟩,
        hsame.symm ▸ H.no_wire_close, hsame.symm ▸ H.open_first⟩
    have hAt : (tcpHostForm config.receive_bytes key).At
        ((tcpHostForm config.receive_bytes key).clock l now) [ev] := by
      intro e he t' ht'
      simp only [List.mem_singleton] at he; subst he
      rw [← TcpLayerTopTimersReset.effNow_eq_clock now hci]; exact (Option.some.inj ht').symm
    have hRows_cs : RowsInv mem laws config key { s_wr with prepared := .Nothing } cs (l ++ [ev]) := by
      have hslot_iff : ∀ i row, SlotSome mem { s_wr with prepared := .Nothing } i row ↔ SlotSome mem s i row :=
        fun i row => by unfold SlotSome; exact f1 ▸ Iff.rfl
      exact
        { count_ok := by dsimp only; rw [f1]; exact hRows.count_ok
          gen_mono := fun i row g hs hg => by
            rw [hslot_iff] at hs; rw [hsame] at hg; exact hRows.gen_mono i row g hs hg
          cold_mask_sound := fun i row hs => hRows.cold_mask_sound i row ((hslot_iff i row).1 hs)
          live_no_reset := fun i row hs => hRows.live_no_reset i row ((hslot_iff i row).1 hs)
          live_no_close_report := fun i row hs => hRows.live_no_close_report i row ((hslot_iff i row).1 hs)
          est_fin_none := fun i row hs => hRows.est_fin_none i row ((hslot_iff i row).1 hs)
          est_recv_fin := fun i row hs => hRows.est_recv_fin i row ((hslot_iff i row).1 hs)
          rx_shift_eq := fun i row hs => hRows.rx_shift_eq i row ((hslot_iff i row).1 hs)
          retrans_limits_wf := fun i row hs => hRows.retrans_limits_wf i row ((hslot_iff i row).1 hs)
          syn_una_iss_sync := fun i row hs => hRows.syn_una_iss_sync i row ((hslot_iff i row).1 hs)
          ts_offset_sync := fun i row hs => hRows.ts_offset_sync i row ((hslot_iff i row).1 hs)
          receive_shift_sync := fun i row hs => hRows.receive_shift_sync i row ((hslot_iff i row).1 hs)
          pre_sync_clean := fun i row hs => hRows.pre_sync_clean i row ((hslot_iff i row).1 hs)
          send_max_le_buf := fun i row hs => hRows.send_max_le_buf i row ((hslot_iff i row).1 hs)
          reopen_no_syn_data := fun nm hnm => by rw [hsame] at hnm; exact hRows.reopen_no_syn_data nm hnm
          listen_start_clean := fun nm hnm => by rw [hsame] at hnm; exact hRows.listen_start_clean nm hnm
          all_syns_ws := fun nm hnm => by rw [hsame] at hnm; exact hRows.all_syns_ws nm hnm
          slot_wf := fun i row hs => by
            obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hcl, hli, hft⟩ :=
              hRows.slot_wf i row ((hslot_iff i row).1 hs)
            refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hcl, fun hl => ?_, fun hf => ?_⟩
            · obtain ⟨a, inc, b, hm, c⟩ := hli hl; exact ⟨a, inc, b, rmi_same_host_local _ _ hsame hm, c⟩
            · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
                a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, inc, b, hm, c⟩ := hft hf
              exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
                a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, inc, b, rmi_same_host_local _ _ hsame hm, c⟩
          closed_inc_ended := fun nm hnm inc hinc hno => by
            rw [hsame] at hnm
            obtain ⟨he1, he2, he3⟩ := hRows.closed_inc_ended nm hnm inc hinc (fun ⟨i, row, hs, hst, hid, hm⟩ =>
              hno ⟨i, row, (hslot_iff i row).2 hs, hst, hid, rmi_same_host_local _ _ hsame hm⟩)
            exact ⟨he1, he2, fun hrec' =>
              let ⟨ha, hf⟩ := he3 (hrec_bk hrec')
              ⟨TcpLayerTopRecoverable.ackDeadlinesOkCalls_append_right ha,
               TcpLayerTopRecoverable.finishedAckOkCalls_append_right hf⟩⟩
          unique_tcb := fun i j r1 r2 hij hs1 hs2 =>
            hRows.unique_tcb i j r1 r2 hij ((hslot_iff i r1).1 hs1) ((hslot_iff j r2).1 hs2)
          unique_listen := fun i j r1 r2 hij hs1 hs2 =>
            hRows.unique_listen i j r1 r2 hij ((hslot_iff i r1).1 hs1) ((hslot_iff j r2).1 hs2)
          reopen_saved_sync := fun i row inc ha htw =>
            hRows.reopen_saved_sync i row inc
              ⟨(hslot_iff i row).1 ha.1, ha.2.1, ha.2.2.1, rmi_same_host_local _ _ hsame.symm ha.2.2.2⟩ htw }
    have hOn : OnTime (tcpHostForm config.receive_bytes key) l [ev]
        ((tcpHostForm config.receive_bytes key).clock l now)
        ((tcpHostForm config.receive_bytes key).clock l now) := by
      rw [← TcpLayerTopTimersReset.effNow_eq_clock now hci]
      exact TcpLayerTopRecoverable.onTime_of_rel_same_host hci hClk' hQ' hR hRows hRows_cs hsame
        hclk_le (by change s_wr.clock.val ≤ (effNow s now).val; rw [f2]) hKept'.allowed.2.2.2.2.1
    exact ⟨{ s_wr with prepared := .Nothing }, out_wr, [ev], hemit, hlen',
      TcpTopInvPlus.of_step hRel' hStep hRec, hAt, hOn⟩

/-- Unconditional `Layer.unsent` on `Prepared.Reset` over `TcpTopInvPlus`. -/
theorem unsent_reset_plus {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (rq : fictionet_interface_datagrams.IpSend U32 Unit) (f : Nr)
    (H : TcpTopInvPlus mem laws config key s l h)
    (hp : s.prepared = Prepared.Reset)
    (hpos : 0 < s.owed_len.val)
    (hrq : send_of_owed (((owedLaw laws).view s.owed).val[s.owed_start.val]'H.clock_inv.owed_start_lt)
      (if (((owedLaw laws).view s.owed).val[s.owed_start.val]'H.clock_inv.owed_start_lt).ts_present
       then 32#usize else fictionet_proto_tcp.segment.FIXED_LEN) = ok rq) :
    ∃ s'' es, (tcpTakes mem).LayerInst.unsent s now f = ok s'' ∧
      TcpTopInvPlus mem laws config key s'' (l ++ es) (h ++ [.down (.request rq), .unsent f]) ∧
      (tcpHostForm config.receive_bytes key).At
        ((tcpHostForm config.receive_bytes key).clock l now) es ∧
      OnTime (tcpHostForm config.receive_bytes key) l es
        ((tcpHostForm config.receive_bytes key).clock l now)
        ((tcpHostForm config.receive_bytes key).clock l now) := by
  obtain ⟨s'', _, hunsent, _, _, _⟩ :=
    TcpLayerTopTimersReset.unsent_reset_rel now rq f H.toRel hp hpos hrq
  obtain ⟨cs, hR, ⟨hRows, hRec⟩, hnb, hdue⟩ := H.witness
  have hci := H.clock_inv
  have hq := H.host_queue
  have hrc : Tcp.refused_chosen mem s now = ok s'' := hunsent
  unfold Tcp.refused_chosen at hrc
  rw [hp] at hrc
  unfold Tcp.unsent_chosen at hrc
  rw [step_clock_eq, bind_ok] at hrc
  let s1 := stepped s now
  have hs1_prep : s1.prepared = Prepared.Reset := by unfold s1 stepped; split <;> exact hp
  have hs1_rows : s1.rows = s.rows := by unfold s1 stepped; split <;> rfl
  have hs1_clk : s1.clock = effNow s now := stepped_clock s now
  have hs1_key : s1.key = s.key := by unfold s1 stepped; split <;> rfl
  have hs1_ow : s1.owed = s.owed := by unfold s1 stepped; split <;> rfl
  have hs1_os : s1.owed_start = s.owed_start := by unfold s1 stepped; split <;> rfl
  have hs1_ol : s1.owed_len = s.owed_len := by unfold s1 stepped; split <;> rfl
  have hs1_ro : s1.reports_owed = s.reports_owed := by unfold s1 stepped; split <;> rfl
  have hs1_ao : s1.advice_owed = s.advice_owed := by unfold s1 stepped; split <;> rfl
  have hs1_turn : s1.turn = s.turn := by unfold s1 stepped; split <;> rfl
  have hs1_dm : s1.deferred_mask = s.deferred_mask := by unfold s1 stepped; split <;> rfl
  have hs1_da : s1.deferred_at = s.deferred_at := by unfold s1 stepped; split <;> rfl
  simp only [uncurry_apply_pair, show (stepped s now).prepared = .Reset from hs1_prep] at hrc
  obtain ⟨⟨_, s_tk⟩, htk, hrc⟩ := bind_ok_inv hrc
  simp only [uncurry_apply_pair] at hrc
  obtain rfl := ok_inj hrc
  have hstart1 : s1.owed_start.val < ((owedLaw laws).view s1.owed).length := by
    rw [hs1_ow, hs1_os]; exact hci.owed_start_lt
  have hlen1 : s1.owed_len.val ≤ ((owedLaw laws).view s1.owed).length := by
    rw [hs1_ow, hs1_ol]; exact hci.owed_len_le
  have hpos1 : 0 < s1.owed_len.val := by rw [hs1_ol]; exact hpos
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12⟩ :=
    take_owed_fields_readback (laws := laws) s1 hstart1 hlen1 hpos1 htk
  rw [hs1_rows] at f1; rw [hs1_clk] at f2; rw [hs1_key] at f3; rw [hs1_ow] at f4 f10 f12
  rw [hs1_ro] at f5; rw [hs1_ao] at f6; rw [hs1_turn] at f7; rw [hs1_dm] at f8 f9
  rw [hs1_da] at f9; rw [hs1_os] at f10; rw [hs1_ol] at f11
  set o := ((owedLaw laws).view s.owed).val[s.owed_start.val]'hci.owed_start_lt
  obtain ⟨ost, host_eq, host_len, host_rep, -⟩ := hq.owed_match
  have hrep_ne : ost.replies ≠ [] := by intro h0; rw [h0] at host_len; simp at host_len; omega
  rcases List.exists_cons_of_ne_nil hrep_ne with ⟨entry, rest, hrep_eq⟩
  obtain ⟨item0, ent0, hitem0, hent0, hmatch⟩ := host_rep 0 hpos
  have hidx0 : (s.owed_start.val + 0) % ((owedLaw laws).view s.owed).length = s.owed_start.val := by
    rw [Nat.add_zero, Nat.mod_eq_of_lt hci.owed_start_lt]
  rw [hidx0, List.getElem?_eq_getElem hci.owed_start_lt] at hitem0
  obtain rfl := Option.some.inj hitem0
  rw [hrep_eq] at hent0
  obtain rfl := Option.some.inj hent0
  have hlen_u_le : (if o.ts_present then 32#usize else fictionet_proto_tcp.segment.FIXED_LEN).val ≤ 4294967295 := by
    cases o.ts_present <;> simp [fictionet_proto_tcp.segment.FIXED_LEN]
  obtain ⟨hrq_src, hrq_dst, hrq_proto, hrq_tos, hrq_hop, hrq_df, hrq_pay⟩ :=
    TcpLayerTopTimersReset.send_of_owed_fields o _ hlen_u_le rq hrq
  have hrq_pay' : rq.payload.val = if o.ts_present then 32 else 20 := by
    rw [hrq_pay]; cases o.ts_present <;> simp [fictionet_proto_tcp.segment.FIXED_LEN]
  have hclk_le : s.clock.val ≤ (effNow s now).val := by rw [effNow_val]; exact Nat.le_max_right _ _
  obtain ⟨prs, hprs, -⟩ := hq.pending_reports_match
  cases entry with
  | reply arr seg bs =>
    obtain ⟨ha_dst, ha_src, _, _, _, _, _, _, _, _, _, hseg_dt, hseg_op, hbs_eq, _⟩ := hmatch
    have hbs_len : bs.length = if o.ts_present then 32 else 20 := by
      rw [hbs_eq]
      change seg.options = if o.ts_present then
        [TcpProtoSpec.TcpOption.timestamps (UInt32.ofNat o.ts_val.val) (UInt32.ofNat o.ts_ecr.val)]
        else [] at hseg_op
      cases hts : o.ts_present <;>
        simp [TcpProtoSpec.WireRoundTrip.encode, TcpProtoSpec.WireRoundTrip.frame,
          TcpProtoSpec.WireRoundTrip.headerBytes, TcpProtoSpec.WireRoundTrip.optionAreaOf,
          TcpProtoSpec.WireRoundTrip.optionBytes, TcpProtoSpec.WireRoundTrip.encodeOption,
          TcpProtoSpec.WireRoundTrip.be4, hseg_op, hseg_dt, hts]
    let ev : CallsEv Msg := .unsentReply (effNow s now).val arr seg bs (tcpIpRefusalOf f)
    have hstep : HostCalls.owedStep ost ev = some { ost with replies := rest } := by
      simp [HostCalls.owedStep, ev, hrep_eq]
    have hnd : NonDecreasing (l ++ [ev]) :=
      TcpLayerTopTimersReset.nonDecreasing_append_singleton hci.non_decreasing
        (fun e he ta hta => le_trans (TcpLayerTopTimersReset.calls_time_le_clock hci e he ta hta) hclk_le) rfl
    have hKept' : Kept (tcpHostForm config.receive_bytes key) tcpReading (l ++ [ev])
        (h ++ [.down (.request rq), .unsent f]) :=
      TcpLayerTopTimersReset.kept_append_down_unsent H.kept (by simp [toHostLog, ev]) rfl rfl rfl rfl
        (by
          simp only [tcpReading]
          exact ⟨hrq_src.trans ha_dst.symm, hrq_dst.trans ha_src.symm, hrq_proto,
            hrq_pay'.trans hbs_len.symm⟩)
        ⟨{ ost with replies := rest }, by unfold owedState at host_eq ⊢; rw [owedFrom_append, host_eq]; simp [owedFrom, hstep]⟩
        ⟨prs, by unfold pendingReports at hprs ⊢; rw [pendingReportsFrom_append, hprs]; rfl⟩
        hnd
    obtain ⟨hClk', hQ'⟩ := pop_owed_host_queue_and_clock (s'' := { s_tk with prepared := .Nothing })
      now ev ost (.reply arr seg bs) rest
      H.toRel f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 host_eq hrep_eq hstep rfl
      (by simp [toHostLog, ev]) (fun _ => rfl)
    have hsame : toHostLog (l ++ [ev]) = toHostLog l := by simp [toHostLog_append, toHostLog, ev]
    have hrec_bk := TcpLayerTopTimersReset.recoverable_back_of_equiv_own
      (l := l) (ev := ev) (ev' := .sendReply (effNow s now).val arr seg bs)
      ⟨rfl, rfl⟩ rfl rfl (by rw [← hci.clock_eq]; exact hclk_le) rfl
      (fun st => by cases st.replies with | nil => rfl | cons x _ => cases x <;> rfl)
      (fun _ => rfl) (fun _ _ => ⟨(by intro h0; dsimp [ev] at h0; cases h0), (by intro h0; cases h0)⟩)
    have hStep := recordsStep_same_host_same_rows (s' := { s_tk with prepared := .Nothing })
      hR hRows hnb hdue f1 (by change s.clock.val ≤ s_tk.clock.val; rw [f2]; exact hclk_le)
      f5 hsame hrec_bk
    have ⟨cs', hR', hRows', hnb', hdue', _⟩ := hStep
    have hRel' : TcpTopRel mem laws config key { s_tk with prepared := .Nothing } (l ++ [ev])
        (h ++ [.down (.request rq), .unsent f]) :=
      ⟨hKept', hClk', hQ', ⟨cs', hR', hRows', hnb', hdue'⟩,
        hsame.symm ▸ H.no_wire_close, hsame.symm ▸ H.open_first⟩
    have hAt : (tcpHostForm config.receive_bytes key).At
        ((tcpHostForm config.receive_bytes key).clock l now) [ev] := by
      intro e he t' ht'
      simp only [List.mem_singleton] at he; subst he
      rw [← TcpLayerTopTimersReset.effNow_eq_clock now hci]; exact (Option.some.inj ht').symm
    have hRows_cs : RowsInv mem laws config key { s_tk with prepared := .Nothing } cs (l ++ [ev]) := by
      have hslot_iff : ∀ i row, SlotSome mem { s_tk with prepared := .Nothing } i row ↔ SlotSome mem s i row :=
        fun i row => by unfold SlotSome; exact f1 ▸ Iff.rfl
      exact
        { count_ok := by dsimp only; rw [f1]; exact hRows.count_ok
          gen_mono := fun i row g hs hg => by
            rw [hslot_iff] at hs; rw [hsame] at hg; exact hRows.gen_mono i row g hs hg
          cold_mask_sound := fun i row hs => hRows.cold_mask_sound i row ((hslot_iff i row).1 hs)
          live_no_reset := fun i row hs => hRows.live_no_reset i row ((hslot_iff i row).1 hs)
          live_no_close_report := fun i row hs => hRows.live_no_close_report i row ((hslot_iff i row).1 hs)
          est_fin_none := fun i row hs => hRows.est_fin_none i row ((hslot_iff i row).1 hs)
          est_recv_fin := fun i row hs => hRows.est_recv_fin i row ((hslot_iff i row).1 hs)
          rx_shift_eq := fun i row hs => hRows.rx_shift_eq i row ((hslot_iff i row).1 hs)
          retrans_limits_wf := fun i row hs => hRows.retrans_limits_wf i row ((hslot_iff i row).1 hs)
          syn_una_iss_sync := fun i row hs => hRows.syn_una_iss_sync i row ((hslot_iff i row).1 hs)
          ts_offset_sync := fun i row hs => hRows.ts_offset_sync i row ((hslot_iff i row).1 hs)
          receive_shift_sync := fun i row hs => hRows.receive_shift_sync i row ((hslot_iff i row).1 hs)
          pre_sync_clean := fun i row hs => hRows.pre_sync_clean i row ((hslot_iff i row).1 hs)
          send_max_le_buf := fun i row hs => hRows.send_max_le_buf i row ((hslot_iff i row).1 hs)
          reopen_no_syn_data := fun nm hnm => by rw [hsame] at hnm; exact hRows.reopen_no_syn_data nm hnm
          listen_start_clean := fun nm hnm => by rw [hsame] at hnm; exact hRows.listen_start_clean nm hnm
          all_syns_ws := fun nm hnm => by rw [hsame] at hnm; exact hRows.all_syns_ws nm hnm
          slot_wf := fun i row hs => by
            obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hcl, hli, hft⟩ :=
              hRows.slot_wf i row ((hslot_iff i row).1 hs)
            refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hcl, fun hl => ?_, fun hf => ?_⟩
            · obtain ⟨a, inc, b, hm, c⟩ := hli hl; exact ⟨a, inc, b, rmi_same_host_local _ _ hsame hm, c⟩
            · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
                a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, inc, b, hm, c⟩ := hft hf
              exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
                a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, inc, b, rmi_same_host_local _ _ hsame hm, c⟩
          closed_inc_ended := fun nm hnm inc hinc hno => by
            rw [hsame] at hnm
            obtain ⟨he1, he2, he3⟩ := hRows.closed_inc_ended nm hnm inc hinc (fun ⟨i, row, hs, hst, hid, hm⟩ =>
              hno ⟨i, row, (hslot_iff i row).2 hs, hst, hid, rmi_same_host_local _ _ hsame hm⟩)
            exact ⟨he1, he2, fun hrec' =>
              let ⟨ha, hf⟩ := he3 (hrec_bk hrec')
              ⟨TcpLayerTopRecoverable.ackDeadlinesOkCalls_append_right ha,
               TcpLayerTopRecoverable.finishedAckOkCalls_append_right hf⟩⟩
          unique_tcb := fun i j r1 r2 hij hs1 hs2 =>
            hRows.unique_tcb i j r1 r2 hij ((hslot_iff i r1).1 hs1) ((hslot_iff j r2).1 hs2)
          unique_listen := fun i j r1 r2 hij hs1 hs2 =>
            hRows.unique_listen i j r1 r2 hij ((hslot_iff i r1).1 hs1) ((hslot_iff j r2).1 hs2)
          reopen_saved_sync := fun i row inc ha htw =>
            hRows.reopen_saved_sync i row inc
              ⟨(hslot_iff i row).1 ha.1, ha.2.1, ha.2.2.1, rmi_same_host_local _ _ hsame.symm ha.2.2.2⟩ htw }
    have hOn : OnTime (tcpHostForm config.receive_bytes key) l [ev]
        ((tcpHostForm config.receive_bytes key).clock l now)
        ((tcpHostForm config.receive_bytes key).clock l now) := by
      rw [← TcpLayerTopTimersReset.effNow_eq_clock now hci]
      exact TcpLayerTopRecoverable.onTime_of_rel_same_host hci hClk' hQ' hR hRows hRows_cs hsame
        hclk_le (by change s_tk.clock.val ≤ (effNow s now).val; rw [f2]) hKept'.allowed.2.2.2.2.1
    exact ⟨{ s_tk with prepared := .Nothing }, [ev], hunsent,
      TcpTopInvPlus.of_step hRel' hStep hRec, hAt, hOn⟩
  | conn src' dst' tx more =>
    obtain ⟨hsrc', hdst', hds, htl, _, _, _, _, _, _, _, hseg_dt, hseg_op, hbs_eq, hdf, hect, _⟩ := hmatch
    have hbs_len : tx.bytes.length = if o.ts_present then 32 else 20 := by
      rw [hbs_eq]
      change tx.seg.options = if o.ts_present then
        [TcpProtoSpec.TcpOption.timestamps (UInt32.ofNat o.ts_val.val) (UInt32.ofNat o.ts_ecr.val)]
        else [] at hseg_op
      cases hts : o.ts_present <;>
        simp [TcpProtoSpec.WireRoundTrip.encode, TcpProtoSpec.WireRoundTrip.frame,
          TcpProtoSpec.WireRoundTrip.headerBytes, TcpProtoSpec.WireRoundTrip.optionAreaOf,
          TcpProtoSpec.WireRoundTrip.optionBytes, TcpProtoSpec.WireRoundTrip.encodeOption,
          TcpProtoSpec.WireRoundTrip.be4, hseg_op, hseg_dt, hts]
    let ev : CallsEv Msg := .unsentConnReply (effNow s now).val src' dst' tx more (tcpIpRefusalOf f)
    have hstep : HostCalls.owedStep ost ev = some { ost with replies := rest } := by
      simp [HostCalls.owedStep, ev, hrep_eq]
    have hnd : NonDecreasing (l ++ [ev]) :=
      TcpLayerTopTimersReset.nonDecreasing_append_singleton hci.non_decreasing
        (fun e he ta hta => le_trans (TcpLayerTopTimersReset.calls_time_le_clock hci e he ta hta) hclk_le) rfl
    have hKept' : Kept (tcpHostForm config.receive_bytes key) tcpReading (l ++ [ev])
        (h ++ [.down (.request rq), .unsent f]) :=
      TcpLayerTopTimersReset.kept_append_down_unsent H.kept (by simp [toHostLog, ev]) rfl rfl rfl rfl
        (by
          simp only [tcpReading]
          exact ⟨hrq_src.trans hsrc'.symm, hrq_dst.trans hdst'.symm, hrq_proto,
            hrq_df.trans hdf.symm, by rw [hrq_tos]; exact hds,
            fun v hv => htl v (by rw [← hrq_hop]; exact hv),
            by rw [hrq_tos]; exact hect.symm, hrq_pay'.trans hbs_len.symm⟩)
        ⟨{ ost with replies := rest }, by unfold owedState at host_eq ⊢; rw [owedFrom_append, host_eq]; simp [owedFrom, hstep]⟩
        ⟨prs, by unfold pendingReports at hprs ⊢; rw [pendingReportsFrom_append, hprs]; rfl⟩
        hnd
    obtain ⟨hClk', hQ'⟩ := pop_owed_host_queue_and_clock (s'' := { s_tk with prepared := .Nothing })
      now ev ost (.conn src' dst' tx more) rest
      H.toRel f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 host_eq hrep_eq hstep rfl
      (by simp [toHostLog, ev]) (fun _ => rfl)
    have hsame : toHostLog (l ++ [ev]) = toHostLog l := by simp [toHostLog_append, toHostLog, ev]
    have hrec_bk := TcpLayerTopTimersReset.recoverable_back_of_equiv_own
      (l := l) (ev := ev) (ev' := .sendConnReply (effNow s now).val src' dst' tx more)
      ⟨rfl, rfl⟩ rfl rfl (by rw [← hci.clock_eq]; exact hclk_le) rfl
      (fun st => by cases st.replies with | nil => rfl | cons x _ => cases x <;> rfl)
      (fun _ => rfl) (fun _ _ => ⟨(by intro h0; dsimp [ev] at h0; cases h0), (by intro h0; cases h0)⟩)
    have hStep := recordsStep_same_host_same_rows (s' := { s_tk with prepared := .Nothing })
      hR hRows hnb hdue f1 (by change s.clock.val ≤ s_tk.clock.val; rw [f2]; exact hclk_le)
      f5 hsame hrec_bk
    have ⟨cs', hR', hRows', hnb', hdue', _⟩ := hStep
    have hRel' : TcpTopRel mem laws config key { s_tk with prepared := .Nothing } (l ++ [ev])
        (h ++ [.down (.request rq), .unsent f]) :=
      ⟨hKept', hClk', hQ', ⟨cs', hR', hRows', hnb', hdue'⟩,
        hsame.symm ▸ H.no_wire_close, hsame.symm ▸ H.open_first⟩
    have hAt : (tcpHostForm config.receive_bytes key).At
        ((tcpHostForm config.receive_bytes key).clock l now) [ev] := by
      intro e he t' ht'
      simp only [List.mem_singleton] at he; subst he
      rw [← TcpLayerTopTimersReset.effNow_eq_clock now hci]; exact (Option.some.inj ht').symm
    have hRows_cs : RowsInv mem laws config key { s_tk with prepared := .Nothing } cs (l ++ [ev]) := by
      have hslot_iff : ∀ i row, SlotSome mem { s_tk with prepared := .Nothing } i row ↔ SlotSome mem s i row :=
        fun i row => by unfold SlotSome; exact f1 ▸ Iff.rfl
      exact
        { count_ok := by dsimp only; rw [f1]; exact hRows.count_ok
          gen_mono := fun i row g hs hg => by
            rw [hslot_iff] at hs; rw [hsame] at hg; exact hRows.gen_mono i row g hs hg
          cold_mask_sound := fun i row hs => hRows.cold_mask_sound i row ((hslot_iff i row).1 hs)
          live_no_reset := fun i row hs => hRows.live_no_reset i row ((hslot_iff i row).1 hs)
          live_no_close_report := fun i row hs => hRows.live_no_close_report i row ((hslot_iff i row).1 hs)
          est_fin_none := fun i row hs => hRows.est_fin_none i row ((hslot_iff i row).1 hs)
          est_recv_fin := fun i row hs => hRows.est_recv_fin i row ((hslot_iff i row).1 hs)
          rx_shift_eq := fun i row hs => hRows.rx_shift_eq i row ((hslot_iff i row).1 hs)
          retrans_limits_wf := fun i row hs => hRows.retrans_limits_wf i row ((hslot_iff i row).1 hs)
          syn_una_iss_sync := fun i row hs => hRows.syn_una_iss_sync i row ((hslot_iff i row).1 hs)
          ts_offset_sync := fun i row hs => hRows.ts_offset_sync i row ((hslot_iff i row).1 hs)
          receive_shift_sync := fun i row hs => hRows.receive_shift_sync i row ((hslot_iff i row).1 hs)
          pre_sync_clean := fun i row hs => hRows.pre_sync_clean i row ((hslot_iff i row).1 hs)
          send_max_le_buf := fun i row hs => hRows.send_max_le_buf i row ((hslot_iff i row).1 hs)
          reopen_no_syn_data := fun nm hnm => by rw [hsame] at hnm; exact hRows.reopen_no_syn_data nm hnm
          listen_start_clean := fun nm hnm => by rw [hsame] at hnm; exact hRows.listen_start_clean nm hnm
          all_syns_ws := fun nm hnm => by rw [hsame] at hnm; exact hRows.all_syns_ws nm hnm
          slot_wf := fun i row hs => by
            obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hcl, hli, hft⟩ :=
              hRows.slot_wf i row ((hslot_iff i row).1 hs)
            refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hcl, fun hl => ?_, fun hf => ?_⟩
            · obtain ⟨a, inc, b, hm, c⟩ := hli hl; exact ⟨a, inc, b, rmi_same_host_local _ _ hsame hm, c⟩
            · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
                a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, inc, b, hm, c⟩ := hft hf
              exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
                a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, inc, b, rmi_same_host_local _ _ hsame hm, c⟩
          closed_inc_ended := fun nm hnm inc hinc hno => by
            rw [hsame] at hnm
            obtain ⟨he1, he2, he3⟩ := hRows.closed_inc_ended nm hnm inc hinc (fun ⟨i, row, hs, hst, hid, hm⟩ =>
              hno ⟨i, row, (hslot_iff i row).2 hs, hst, hid, rmi_same_host_local _ _ hsame hm⟩)
            exact ⟨he1, he2, fun hrec' =>
              let ⟨ha, hf⟩ := he3 (hrec_bk hrec')
              ⟨TcpLayerTopRecoverable.ackDeadlinesOkCalls_append_right ha,
               TcpLayerTopRecoverable.finishedAckOkCalls_append_right hf⟩⟩
          unique_tcb := fun i j r1 r2 hij hs1 hs2 =>
            hRows.unique_tcb i j r1 r2 hij ((hslot_iff i r1).1 hs1) ((hslot_iff j r2).1 hs2)
          unique_listen := fun i j r1 r2 hij hs1 hs2 =>
            hRows.unique_listen i j r1 r2 hij ((hslot_iff i r1).1 hs1) ((hslot_iff j r2).1 hs2)
          reopen_saved_sync := fun i row inc ha htw =>
            hRows.reopen_saved_sync i row inc
              ⟨(hslot_iff i row).1 ha.1, ha.2.1, ha.2.2.1, rmi_same_host_local _ _ hsame.symm ha.2.2.2⟩ htw }
    have hOn : OnTime (tcpHostForm config.receive_bytes key) l [ev]
        ((tcpHostForm config.receive_bytes key).clock l now)
        ((tcpHostForm config.receive_bytes key).clock l now) := by
      rw [← TcpLayerTopTimersReset.effNow_eq_clock now hci]
      exact TcpLayerTopRecoverable.onTime_of_rel_same_host hci hClk' hQ' hR hRows hRows_cs hsame
        hclk_le (by change s_tk.clock.val ≤ (effNow s now).val; rw [f2]) hKept'.allowed.2.2.2.2.1
    exact ⟨{ s_tk with prepared := .Nothing }, [ev], hunsent,
      TcpTopInvPlus.of_step hRel' hStep hRec, hAt, hOn⟩

/-- All three `Prepared.Reset` continuations (`emit`, `unsent`, `deferred`) over `TcpTopInvPlus`. -/
theorem prepare_selected_reset_plus
    {s after : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (len : Usize)
    (selected : Tcp.choose_len mem s now = ok (some len, after))
    (afterPlus : TcpTopInvPlus mem laws config key after l h)
    (prepared : after.prepared = .Reset) (positive : 0 < after.owed_len.val)
    (deferral : after.deferred_mask ≠ 0#u8 → after.deferred_at = effNow after now)
    (head : Owed)
    (headAt : Slice.index_usize ((owedLaw laws).view after.owed) after.owed_start = ok head)
    (lenEq : len = TcpLayerTopTimersReset.owedHdrLen head) :
    let m := tcpTakes mem
    let r := tcpHostForm config.receive_bytes key
    let Rel := TcpTopInvPlus mem laws config key
    ∃ hd, m.LayerInst.prepare s now = ok (some hd, after) ∧
      hd.len.val ≤ TcpProtoSpec.maxIpPayload ∧
      (∀ out : Slice U8, out.length = hd.len.val →
        ∃ after' out' es', m.LayerInst.emit after now out = ok (after', out') ∧
          out'.length = hd.len.val ∧
          Rel after' (l ++ es') (h ++ [.down (.unit hd.requested out'.val)]) ∧
          r.At (r.clock l now) es' ∧
          OnTime r l es' (r.clock l now) (r.clock l now)) ∧
      (∀ f : Nr, ∃ after' es', m.LayerInst.unsent after now f = ok after' ∧
        Rel after' (l ++ es') (h ++ [.down (.request hd.requested), .unsent f]) ∧
        r.At (r.clock l now) es' ∧
        OnTime r l es' (r.clock l now) (r.clock l now)) ∧
      (∃ after' es', m.LayerInst.deferred after now = ok after' ∧
        Rel after' (l ++ es') h ∧
        r.At (r.clock l now) es' ∧
        OnTime r l es' (r.clock l now) (r.clock l now)) := by
  intro m r Rel
  obtain ⟨request, send⟩ := TcpLayerHost.send_of_owed_ok head len
  have run : m.LayerInst.prepare s now =
      ok (some { len := len, requested := request, least := 0#usize }, after) := by
    show Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem s now = _
    unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
    rw [selected, bind_ok]
    simp only [uncurry_apply_pair, prepared, (owedLaw laws).as_ref, bind_ok, headAt, send]
  obtain ⟨readHead, actualRead, indexed⟩ := ok_of_spec
    (Slice.index_usize_spec ((owedLaw laws).view after.owed) after.owed_start
      afterPlus.clock_inv.owed_start_lt)
  rw [headAt] at actualRead
  have headEq :
      ((owedLaw laws).view after.owed).val[after.owed_start.val]'afterPlus.clock_inv.owed_start_lt =
        head :=
    indexed.symm.trans (ok_inj actualRead).symm
  have hlim : len.val ≤ TcpProtoSpec.maxIpPayload := by
    rw [lenEq]; unfold TcpLayerTopTimersReset.owedHdrLen
    cases head.ts_present <;> simp [fictionet_proto_tcp.segment.FIXED_LEN, TcpProtoSpec.maxIpPayload]
  have hlen_val : len.val = (if head.ts_present then 32 else 20) := by
    rw [lenEq]; unfold TcpLayerTopTimersReset.owedHdrLen
    cases head.ts_present <;> simp [fictionet_proto_tcp.segment.FIXED_LEN]
  have send_matched :
      send_of_owed
        (((owedLaw laws).view after.owed).val[after.owed_start.val]'afterPlus.clock_inv.owed_start_lt)
        (if (((owedLaw laws).view after.owed).val[after.owed_start.val]'afterPlus.clock_inv.owed_start_lt).ts_present
         then 32#usize else fictionet_proto_tcp.segment.FIXED_LEN) = ok request := by
    rw [headEq]
    have hlen_u : len = (if head.ts_present then 32#usize else fictionet_proto_tcp.segment.FIXED_LEN) := by
      rw [lenEq]; rfl
    rwa [← hlen_u]
  refine ⟨{ len := len, requested := request, least := 0#usize }, run, hlim, ?_, ?_, ?_⟩
  · intro out hout
    dsimp only at hout ⊢
    obtain ⟨after', out', es', hemit, hout', hPlus', hAt, hOn⟩ :=
      emit_reset_plus now request out afterPlus prepared positive send_matched
        (by rw [headEq, ← hlen_val]; exact hout)
    rw [headEq, ← hlen_val] at hout'
    exact ⟨after', out', es', hemit, hout', hPlus', hAt, hOn⟩
  · intro f
    exact unsent_reset_plus now request f afterPlus prepared positive send_matched
  · exact deferred_reset_plus now afterPlus prepared positive deferral

/-- Unconditional immediate owed-reset `prepare` step over `TcpTopInvPlus`
(`TcpLayerTopTimersProgressWrap.prepare_owed_reset_step`). -/
theorem prepare_owed_reset_step_plus
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (H : TcpTopInvPlus mem laws config key s l h)
    (hpos : 0 < s.owed_len.val)
    (himm : (s.deferred_mask &&& DEFERRED_OWED) = 0#u8 ∨ s.deferred_at ≠ effNow s now) :
    let m := tcpTakes mem
    let r := tcpHostForm config.receive_bytes key
    let Rel := TcpTopInvPlus mem laws config key
    ∃ o s' es, m.LayerInst.prepare s now = ok (o, s') ∧
      o.isSome = true ∧
      Rel s' (l ++ es) h ∧ r.At (r.clock l now) es ∧
      (∀ hd, o = some hd → hd.len.val ≤ TcpProtoSpec.maxIpPayload ∧ True ∧
        OnTime r l es (r.clock l now) (r.clock l now) ∧
        (∀ out : Slice U8, out.length = hd.len.val →
          ∃ s'' out' es', m.LayerInst.emit s' now out = ok (s'', out') ∧ out'.length = hd.len.val ∧
            Rel s'' (l ++ es ++ es') (h ++ [.down (.unit hd.requested out'.val)]) ∧
            r.At (r.clock (l ++ es) now) es' ∧
            OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∧
        (∀ f : Nr, ∃ s'' es', m.LayerInst.unsent s' now f = ok s'' ∧
          Rel s'' (l ++ es ++ es') (h ++ [.down (.request hd.requested), .unsent f]) ∧
          r.At (r.clock (l ++ es) now) es' ∧
          OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∧
        (∃ s'' es', m.LayerInst.deferred s' now = ok s'' ∧
          Rel s'' (l ++ es ++ es') h ∧
          r.At (r.clock (l ++ es) now) es' ∧
          OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now))) ∧
      (o = none → OnTime r l es (r.clock l now + 1) (r.clock l now) ∧
        ((∃ s'', m.pull s' now = ok (.Nothing, s'')) →
          (∀ w : U64, m.LayerInst.wake s' = ok w → r.clock l now < w.val →
            ¬ r.Due (l ++ es) (r.clock l now)) ∧
          ∀ w : U64, m.LayerInst.wake s' = ok w → w.val = U64.max →
            r.Recoverable (l ++ es) (r.latest (l ++ es)) → r.Finished (l ++ es))) := by
  intro m r Rel
  obtain ⟨s2, o, req, hs2_or, hs2_ow, hs2_os, hs2_ol, hs2_clk, hs2_def, ho_eq, hsend, hprep⟩ :=
    TcpLayerTopTimersProgressWrap.prepare_owed_reset_spec mem now H.toRel hpos himm
  obtain ⟨cs, hR, hRows, hnb, hdue⟩ := H.witness
  obtain ⟨_, _, _, _, hPlus1, _, _, _, _, hAt, hOn⟩ :=
    step_clock_rel_with_reads_plus now H.toRel hR hRows hnb hdue
  set es : List (CallsEv Msg) := if now > s.clock then [.clockTick now.val] else []
  have hs2_plus : TcpTopInvPlus mem laws config key s2 (l ++ es) h := by
    rcases hs2_or with rfl | hcd
    · exact hPlus1
    · obtain ⟨_, hcd0, hPlus_cd⟩ := clear_deferred_keeps_plus hPlus1
      obtain rfl := ok_inj (hcd0.symm.trans hcd)
      exact hPlus_cd
  let s' : Tcp M Bf Rn Rw Ow := { s2 with prepared := .Reset }
  have hs'_plus : TcpTopInvPlus mem laws config key s' (l ++ es) h := by
    obtain ⟨cs2, hR2, hRows2, hnb2, hdue2⟩ := hs2_plus.witness
    obtain ⟨hRows2', hnb2', hdue2'⟩ := tcpWitness_congr (a := s2) (b := s') rfl rfl rfl hRows2 hnb2 hdue2
    exact ⟨hs2_plus.kept, { hs2_plus.clock_inv with }, { hs2_plus.host_queue with },
      ⟨cs2, hR2, hRows2', hnb2', hdue2'⟩, hs2_plus.no_wire_close, hs2_plus.open_first⟩
  let len : Usize := if o.ts_present then 32#usize else fictionet_proto_tcp.segment.FIXED_LEN
  let hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit) :=
    { len := len, requested := req, least := 0#usize }
  have hlim : hd.len.val ≤ TcpProtoSpec.maxIpPayload := by
    dsimp only [hd, len]
    cases o.ts_present <;> simp [fictionet_proto_tcp.segment.FIXED_LEN, TcpProtoSpec.maxIpPayload]
  have hs'_pos : 0 < s'.owed_len.val := by
    change 0 < s2.owed_len.val; rw [hs2_ol]; exact hpos
  have heff_s' : effNow s' now = effNow s now := by
    unfold effNow
    change (if now > s2.clock then now else s2.clock) = _
    rw [hs2_clk]
    have hge : now.val ≤ (effNow s now).val := by rw [effNow_val]; exact Nat.le_max_left _ _
    exact ite_eq_right (Nat.not_lt_of_ge hge)
  have hs'_def : s'.deferred_mask ≠ 0#u8 → s'.deferred_at = effNow s' now := by
    intro hne; rw [heff_s']; exact hs2_def hne
  have ho_s' : (((owedLaw laws).view s'.owed).val[s'.owed_start.val]'hs'_plus.clock_inv.owed_start_lt) = o := by
    rw [ho_eq]
    have hvw : ((owedLaw laws).view s'.owed).val = ((owedLaw laws).view s.owed).val := by
      change ((owedLaw laws).view s2.owed).val = _; rw [hs2_ow]
    have hos : s'.owed_start.val = s.owed_start.val := congrArg UScalar.val hs2_os
    have hget : ((owedLaw laws).view s'.owed).val[s'.owed_start.val]? =
        ((owedLaw laws).view s.owed).val[s.owed_start.val]? := by
      rw [hvw, hos]
    rw [List.getElem?_eq_getElem hs'_plus.clock_inv.owed_start_lt,
        List.getElem?_eq_getElem H.clock_inv.owed_start_lt] at hget
    exact Option.some.inj hget
  have hsend_s' : send_of_owed
      (((owedLaw laws).view s'.owed).val[s'.owed_start.val]'hs'_plus.clock_inv.owed_start_lt)
      (if (((owedLaw laws).view s'.owed).val[s'.owed_start.val]'hs'_plus.clock_inv.owed_start_lt).ts_present
       then 32#usize else fictionet_proto_tcp.segment.FIXED_LEN) = ok req := by
    rw [ho_s']; exact hsend
  have hlen_val : hd.len.val =
      (if (((owedLaw laws).view s'.owed).val[s'.owed_start.val]'hs'_plus.clock_inv.owed_start_lt).ts_present
       then 32 else 20) := by
    rw [ho_s']; dsimp only [hd, len]
    cases o.ts_present <;> simp [fictionet_proto_tcp.segment.FIXED_LEN]
  refine ⟨some hd, s', es, hprep, rfl, hs'_plus, hAt, ?_, fun hnone => nomatch hnone⟩
  intro hd0 hhd0
  obtain rfl := Option.some.inj hhd0
  refine ⟨hlim, trivial, hOn, ?_, ?_, ?_⟩
  · intro out hout
    obtain ⟨s'', out', es', he, hl, hP'', ha, ho'⟩ :=
      emit_reset_plus now req out hs'_plus rfl hs'_pos hsend_s' (hlen_val ▸ hout)
    exact ⟨s'', out', es', he, hlen_val.symm ▸ hl, hP'', ha, ho'⟩
  · intro f
    exact unsent_reset_plus now req f hs'_plus rfl hs'_pos hsend_s'
  · exact deferred_reset_plus now hs'_plus rfl hs'_pos hs'_def

/-- Unconditional `.Reset` fallback continuations over `TcpTopInvPlus`
(`TcpLayerTopTimersColdReset.timerResetColdFallback_live`). -/
theorem timerResetColdFallback_plus
    {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64)
    (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (H : TcpTopInvPlus mem laws config key s l h)
    (_hrem : s.owed_len = 0#usize ∨
      ((s.deferred_mask &&& DEFERRED_OWED) ≠ 0#u8 ∧ s.deferred_at = effNow s now))
    (run : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s'))
    (hreset : s'.prepared = .Reset)
    (kept : TcpTopInvPlus mem laws config key s' (l ++ es) h) :
    let m := tcpTakes mem
    let r := tcpHostForm config.receive_bytes key
    let Rel := TcpTopInvPlus mem laws config key
    hd.len.val ≤ TcpProtoSpec.maxIpPayload ∧
    (∀ out : Slice U8, out.length = hd.len.val →
      ∃ s'' out' es', m.LayerInst.emit s' now out = ok (s'', out') ∧ out'.length = hd.len.val ∧
        Rel s'' (l ++ es ++ es') (h ++ [.down (.unit hd.requested out'.val)]) ∧
        r.At (r.clock (l ++ es) now) es' ∧
        OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∧
    (∀ f : Nr, ∃ s'' es', m.LayerInst.unsent s' now f = ok s'' ∧
      Rel s'' (l ++ es ++ es') (h ++ [.down (.request hd.requested), .unsent f]) ∧
      r.At (r.clock (l ++ es) now) es' ∧
      OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∧
    (∃ s'' es', m.LayerInst.deferred s' now = ok s'' ∧
      Rel s'' (l ++ es ++ es') h ∧
      r.At (r.clock (l ++ es) now) es' ∧
      OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) := by
  intro m r Rel
  obtain ⟨_, _, rows, _, _⟩ := H.toRel.witness
  obtain ⟨count, counted, _⟩ := rows.count_ok
  have hprep :
      Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem s now =
        ok (some hd, s') := run
  unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare at hprep
  obtain ⟨⟨o, s1⟩, hcl, hprep⟩ := bind_ok_inv hprep
  simp only [uncurry_apply_pair] at hprep
  cases o with
  | none => cases (Prod.mk.inj (ok_inj hprep)).1
  | some len =>
    cases hp : s1.prepared with
    | Nothing => simp only [hp] at hprep; cases (Prod.mk.inj (ok_inj hprep)).1
    | Row at_ =>
      simp only [hp] at hprep
      obtain ⟨o_row, _, hprep⟩ := bind_ok_inv hprep
      cases o_row with
      | none => cases (Prod.mk.inj (ok_inj hprep)).1
      | some _ =>
        simp only [lift, bind_ok] at hprep
        obtain ⟨⟨_, _⟩, _, hprep⟩ := bind_ok_inv hprep
        simp only [uncurry_apply_pair] at hprep
        obtain ⟨_, _, hprep⟩ := bind_ok_inv hprep
        obtain ⟨_, hs'⟩ := Prod.mk.inj (ok_inj hprep)
        rw [← hs'] at hreset; cases hreset
    | Reset =>
      simp only [hp] at hprep
      obtain ⟨_, _, hprep⟩ := bind_ok_inv hprep
      obtain ⟨_, _, hprep⟩ := bind_ok_inv hprep
      obtain ⟨_, _, hprep⟩ := bind_ok_inv hprep
      obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hprep)
      obtain ⟨hpos, hdef, head, headAt, lenEq⟩ :=
        TcpLayerTopTimersColdReset.choose_len_reset_facts mem laws s s1 now len count counted
          hcl hreset
      obtain ⟨hd', run', limit, emit, unsent, deferred⟩ :=
        prepare_selected_reset_plus now len hcl kept hreset hpos hdef head headAt lenEq
      obtain ⟨hhd, _⟩ := Prod.mk.inj (ok_inj (run.symm.trans run'))
      obtain rfl := Option.some.inj hhd
      exact ⟨limit, emit, unsent, deferred⟩

/-- Transfer `TcpTopInvPlus` across `TcpObsEq`. -/
theorem tcpTopInvPlus_of_obsEq {a b : Tcp M Bf Rn Rw Ow}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    (hobs : TcpLayerTopDataGeneralDefs.TcpObsEq mem a b)
    (H : TcpTopInvPlus mem laws config key b l h) :
    TcpTopInvPlus mem laws config key a l h := by
  obtain ⟨cs, hR, hRows, hNB, hDue⟩ := H.witness
  obtain ⟨relA, rowsA, nbA, dueA⟩ :=
    TcpLayerTopRowsInvPlusSteps.tcpTopRel_of_obsEq_with_records_plus hobs H.toRel hR hRows hNB hDue
  exact ⟨relA.kept, relA.clock_inv, relA.host_queue, ⟨cs, hR, rowsA, nbA, dueA⟩,
    relA.no_wire_close, relA.open_first⟩

private theorem mem_of_mem_eraseFirstAbort_local (nm : Nat) :
    ∀ (l : List (Nat × QueuedReply)) (p : Nat × QueuedReply),
      p ∈ eraseFirstAbort nm l → p ∈ l
  | [], _, hp => by cases hp
  | q :: qs, p, hp => by
    unfold eraseFirstAbort at hp
    by_cases hq : (q.1 == nm) = true
    · simp only [hq, ↓reduceIte] at hp; exact List.mem_cons_of_mem q hp
    · simp only [hq, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem q (mem_of_mem_eraseFirstAbort_local nm qs p hp)

private theorem eraseFirstAbort_nodup_local (nm : Nat) :
    ∀ l : List (Nat × QueuedReply), (l.map Prod.fst).Nodup →
      ((eraseFirstAbort nm l).map Prod.fst).Nodup
  | [], _ => List.nodup_nil
  | (n, e) :: rest, hnd => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    unfold eraseFirstAbort
    by_cases h : (n == nm) = true
    · simp only [h, ↓reduceIte]; exact hnd.2
    · simp only [h, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.nodup_cons]
      refine ⟨fun hmem => hnd.1 ?_, eraseFirstAbort_nodup_local nm rest hnd.2⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hmem
      exact List.mem_map.2 ⟨p, mem_of_mem_eraseFirstAbort_local nm rest p hp, rfl⟩

private theorem mem_eraseFirstAbort_iff_local (nm : Nat) :
    ∀ l : List (Nat × QueuedReply), (l.map Prod.fst).Nodup →
      ∀ nm' e, (nm', e) ∈ eraseFirstAbort nm l ↔ (nm', e) ∈ l ∧ nm' ≠ nm
  | [], _, _, _ => by simp [eraseFirstAbort]
  | (n, e0) :: rest, hnd, nm', e => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    unfold eraseFirstAbort
    by_cases h : (n == nm) = true
    · have hneq : n = nm := by simpa using h
      subst hneq
      simp only [h, ↓reduceIte, List.mem_cons]
      constructor
      · intro hmem
        refine ⟨Or.inr hmem, fun heq => hnd.1 ?_⟩
        subst heq; exact List.mem_map.2 ⟨(nm', e), hmem, rfl⟩
      · rintro ⟨hmem | hmem, hne⟩
        · cases hmem; exact absurd rfl hne
        · exact hmem
    · have hne_n : n ≠ nm := by simpa using h
      simp only [h, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
      rw [mem_eraseFirstAbort_iff_local nm rest hnd.2 nm' e]
      constructor
      · rintro (heq | ⟨hmem, hne⟩)
        · cases heq; exact ⟨Or.inl rfl, hne_n⟩
        · exact ⟨Or.inr hmem, hne⟩
      · rintro ⟨heq | hmem, hne⟩
        · exact Or.inl heq
        · exact Or.inr ⟨hmem, hne⟩

private theorem find_aborts_of_mem_nodup_local (nm : Nat) (e : QueuedReply) :
    ∀ l : List (Nat × QueuedReply), (l.map Prod.fst).Nodup → (nm, e) ∈ l →
      l.find? (fun p => p.1 == nm) = some (nm, e)
  | [], _, hmem => by cases hmem
  | (n, e0) :: rest, hnd, hmem => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.find?]
    rcases List.mem_cons.1 hmem with heq | hrest
    · cases heq; simp
    · have hne : n ≠ nm := fun heq => by
        subst heq; exact hnd.1 (List.mem_map.2 ⟨(n, e), hrest, rfl⟩)
      have hb : (n == nm) = false := by simp [hne]
      simp only [hb]
      exact find_aborts_of_mem_nodup_local nm e rest hnd.2 hrest

private theorem owe_with_reset_exact_local
    (s : Tcp M Bf Rn Rw Ow) (ends : conn.Ends) (sq : U32) (tos : U8) (hop : Option U8)
    (ts_present : Bool) (ts_val ts_ecr : U32)
    (hcap_ok : ((owedLaw laws).view s.owed).length ≤ Usize.max / 2)
    (hstart : s.owed_start.val < ((owedLaw laws).view s.owed).length)
    (hroom : s.owed_len.val < ((owedLaw laws).view s.owed).length) :
    let cap := ((owedLaw laws).view s.owed).length
    let idx := (s.owed_start.val + s.owed_len.val) % cap
    ∃ s2, Tcp.owe_with_ts mem s ends (.Reset sq) tos hop ts_present ts_val ts_ecr = ok s2 ∧
      s2.rows = s.rows ∧ s2.clock = s.clock ∧ s2.turn = s.turn ∧
      s2.key = s.key ∧ s2.reports_owed = s.reports_owed ∧ s2.advice_owed = s.advice_owed ∧
      s2.deferred_mask = s.deferred_mask ∧ s2.deferred_at = s.deferred_at ∧
      s2.owed_start = s.owed_start ∧
      s2.owed_len.val = s.owed_len.val + 1 ∧
      ((owedLaw laws).view s2.owed).length = cap ∧
      ∀ j, j < cap →
        ((owedLaw laws).view s2.owed).val[j]? =
          if j = idx then some (abortResetOwed ends sq tos hop ts_present ts_val ts_ecr)
          else ((owedLaw laws).view s.owed).val[j]? := by
  set cap := ((owedLaw laws).view s.owed).length
  set idx := (s.owed_start.val + s.owed_len.val) % cap
  obtain ⟨back, hmut, hback⟩ := (owedLaw laws).as_mut s.owed
  have hlen_places : (Slice.len ((owedLaw laws).view s.owed)).val = cap := Slice.len_val _
  have hnge : ¬ (s.owed_len ≥ Slice.len ((owedLaw laws).view s.owed)) := by
    intro hge; have : (Slice.len ((owedLaw laws).view s.owed)).val ≤ s.owed_len.val := hge; omega
  obtain ⟨at_, hat, hatv⟩ :=
    ok_of_spec (UScalar.add_spec (x := s.owed_start) (y := s.owed_len) (by scalar_tac))
  have hat1_ex : ∃ at1 : Usize,
      (if at_ ≥ Slice.len ((owedLaw laws).view s.owed)
        then at_ - Slice.len ((owedLaw laws).view s.owed) else ok at_) = ok at1 ∧
      at1.val = idx := by
    by_cases hge : at_ ≥ Slice.len ((owedLaw laws).view s.owed)
    · have hgev : cap ≤ at_.val := by rw [← hlen_places]; exact hge
      obtain ⟨d, hd, _⟩ :=
        ok_of_spec (UScalar.sub_spec (x := at_) (y := Slice.len ((owedLaw laws).view s.owed)) (by omega))
      have hdv : d.val = at_.val - (Slice.len ((owedLaw laws).view s.owed)).val :=
        (TcpLayerScoreboard.sub_ok _ _ d hd).2
      refine ⟨d, by simp only [hge, ↓reduceIte, hd], ?_⟩
      rw [hdv, hlen_places, hatv]
      have hlt2 : s.owed_start.val + s.owed_len.val < 2 * cap := by omega
      have hmod : (s.owed_start.val + s.owed_len.val) % cap =
          s.owed_start.val + s.owed_len.val - cap := by
        have h1 : (s.owed_start.val + s.owed_len.val - cap) % cap =
            s.owed_start.val + s.owed_len.val - cap := Nat.mod_eq_of_lt (by omega)
        have h2 : s.owed_start.val + s.owed_len.val =
            (s.owed_start.val + s.owed_len.val - cap) + cap := by omega
        conv_lhs => rw [h2, Nat.add_mod_right, h1]
      exact hmod.symm
    · have hltv : at_.val < cap := by
        have : ¬ (Slice.len ((owedLaw laws).view s.owed)).val ≤ at_.val := hge; omega
      refine ⟨at_, by simp only [hge, ↓reduceIte], ?_⟩
      rw [hatv]; exact (Nat.mod_eq_of_lt (by omega)).symm
  obtain ⟨at1, hat1, hat1v⟩ := hat1_ex
  have hat1_lt : at1.val < ((owedLaw laws).view s.owed).length := by
    rw [hat1v]; exact Nat.mod_lt _ (by omega)
  let item : Owed := abortResetOwed ends sq tos hop ts_present ts_val ts_ecr
  obtain ⟨places1, hupd, hupd_eq⟩ :=
    ok_of_spec (Slice.update_spec ((owedLaw laws).view s.owed) at1 item hat1_lt)
  have hlen1 : places1.length = cap := by rw [hupd_eq]; simp [Slice.length, cap]
  obtain ⟨i, hi, hiv⟩ :=
    ok_of_spec (UScalar.add_spec (x := s.owed_len) (y := 1#usize) (by scalar_tac))
  have hiv' : i.val = s.owed_len.val + 1 := by simpa using hiv
  let s2 : Tcp M Bf Rn Rw Ow := { s with owed := back places1, owed_len := i }
  have howe : Tcp.owe_with_ts mem s ends (.Reset sq) tos hop ts_present ts_val ts_ecr = ok s2 := by
    unfold Tcp.owe_with_ts
    rw [hmut, bind_ok]
    dsimp only [item, abortResetOwed] at hupd
    simp only [uncurry_apply_pair, hnge, ↓reduceIte, hat, bind_ok, hat1, hupd, hi, s2]
  refine ⟨s2, howe, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hiv', ?_, ?_⟩
  · change ((owedLaw laws).view (back places1)).length = cap
    rw [hback places1 hlen1]; exact hlen1
  · intro j hj
    change ((owedLaw laws).view (back places1)).val[j]? = _
    rw [hback places1 hlen1, hupd_eq, Slice.set_val_eq]
    by_cases hjeq : j = (s.owed_start.val + s.owed_len.val) % cap
    · simp only [hjeq, ↓reduceIte]
      have hat1v' : at1.val = (s.owed_start.val + s.owed_len.val) % cap := hat1v
      rw [← hat1v']
      exact List.getElem?_set_self (by simpa [Slice.length] using hat1_lt)
    · simp only [hjeq, ↓reduceIte]
      have hat1v' : at1.val = (s.owed_start.val + s.owed_len.val) % cap := hat1v
      exact List.getElem?_set_ne (by rw [hat1v']; exact Ne.symm hjeq)

/-- Unconditional `Tcp.offer_reset` over `TcpTopInvPlus`: slot `at_` is already `Closed`
and is rewritten to `{ row with incarnation.state := .Closed, owes := false, reset := .None }`,
so `recordsInv_gone` preserves `RecordsInv` at `H`'s witness `cs`. -/
theorem offer_reset_plus {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (at_ : Usize) (row : conn.Conn Bf Rn)
    (ends : conn.Ends) (sq : U32) (tos : U8) (hop : Option U8)
    (ts_p : Bool) (ts_v ts_e : U32)
    (H : TcpTopInvPlus mem laws config key s l h)
    (hslot : SlotSome mem s at_ row)
    (hrst : row.reset = conn.Reset.Owed ends sq tos hop ts_p ts_v ts_e)
    (hroom : s.owed_len.val < ((owedLaw laws).view s.owed).length) :
    let o_head : Owed :=
      if s.owed_len = 0#usize then abortResetOwed ends sq tos hop ts_p ts_v ts_e
      else ((owedLaw laws).view s.owed).val[s.owed_start.val]'H.clock_inv.owed_start_lt
    ∃ s' es, Tcp.offer_reset mem s at_ now = ok (some (TcpLayerTopTimersReset.owedHdrLen o_head), s') ∧
      s'.prepared = Prepared.Reset ∧
      0 < s'.owed_len.val ∧
      s'.clock = effNow s now ∧
      s'.deferred_mask = s.deferred_mask ∧
      s'.deferred_at = s.deferred_at ∧
      TcpTopInvPlus mem laws config key s' (l ++ es) h ∧
      (tcpHostForm config.receive_bytes key).At
        ((tcpHostForm config.receive_bytes key).clock l now) es ∧
      OnTime (tcpHostForm config.receive_bytes key) l es
        ((tcpHostForm config.receive_bytes key).clock l now)
        ((tcpHostForm config.receive_bytes key).clock l now) ∧
      Slice.index_usize ((owedLaw laws).view s'.owed) s'.owed_start = ok o_head := by
  dsimp only
  obtain ⟨cs, hR, ⟨hRows, hRec⟩, hnb, hdue⟩ := H.witness
  have hci := H.clock_inv
  have hq := H.host_queue
  obtain ⟨n, hn, hcfg⟩ := hRows.count_ok
  obtain ⟨n_at, hcnt_at, hlt_at, hrow_at⟩ := hslot
  rw [hn] at hcnt_at; obtain rfl := ok_inj hcnt_at
  have hat_lt : at_.val < n.val := hlt_at
  have hslot' : SlotSome mem s at_ row := ⟨n, hn, hat_lt, hrow_at⟩
  have hclosed : row.state = conn.State.Closed := by
    by_contra hne
    exact absurd (hRows.live_no_reset at_ row hslot' hne) (by rw [hrst]; intro h0; cases h0)
  let s1 := stepped s now
  have hs1_rows : s1.rows = s.rows := by unfold s1 stepped; split <;> rfl
  have hs1_clk : s1.clock = effNow s now := stepped_clock s now
  have hs1_ow : s1.owed = s.owed := by unfold s1 stepped; split <;> rfl
  have hs1_os : s1.owed_start = s.owed_start := by unfold s1 stepped; split <;> rfl
  have hs1_ol : s1.owed_len = s.owed_len := by unfold s1 stepped; split <;> rfl
  have hs1_dm : s1.deferred_mask = s.deferred_mask := by unfold s1 stepped; split <;> rfl
  have hs1_da : s1.deferred_at = s.deferred_at := by unfold s1 stepped; split <;> rfl
  have hs1_ro : s1.reports_owed = s.reports_owed := by unfold s1 stepped; split <;> rfl
  have hs1_ao : s1.advice_owed = s.advice_owed := by unfold s1 stepped; split <;> rfl
  have hs1_key : s1.key = s.key := by unfold s1 stepped; split <;> rfl
  have hs1_turn : s1.turn = s.turn := by unfold s1 stepped; split <;> rfl
  obtain ⟨o0, back0, hrow0, hmut0⟩ := laws.rows.1 s.rows at_
  rw [hrow_at] at hrow0; obtain rfl := (ok_inj hrow0).symm
  let r2 : conn.Conn Bf Rn :=
    { row with incarnation.state := conn.State.Closed, owes := false, reset := conn.Reset.None }
  obtain ⟨hc1, hread1⟩ := laws.rows.2.1 s.rows at_ row back0 hmut0 r2
  rw [hn] at hc1
  let s1r : Tcp M Bf Rn Rw Ow := { s1 with rows := back0 (some r2) }
  obtain ⟨s2, howe2, h2_rows, h2_clk, h2_turn, h2_key, h2_ro, h2_ao, h2_dm, h2_da,
    h2_os, h2_ol, h2_cap, h2_get⟩ :=
    owe_with_reset_exact_local (mem := mem) (laws := laws) s1r ends sq tos hop ts_p ts_v ts_e
      (by change ((owedLaw laws).view s1.owed).length ≤ _; rw [hs1_ow]; exact hci.owed_cap_ok)
      (by change s1.owed_start.val < ((owedLaw laws).view s1.owed).length; rw [hs1_ow, hs1_os]; exact hci.owed_start_lt)
      (by change s1.owed_len.val < ((owedLaw laws).view s1.owed).length; rw [hs1_ow, hs1_ol]; exact hroom)
  dsimp only [s1r] at h2_rows h2_clk h2_turn h2_key h2_ro h2_ao h2_dm h2_da h2_os h2_ol h2_cap h2_get
  rw [hs1_ol] at h2_ol
  rw [hs1_ow] at h2_cap
  rw [hs1_ow, hs1_os, hs1_ol] at h2_get
  let s' : Tcp M Bf Rn Rw Ow := { s2 with prepared := Prepared.Reset }
  have hstart2 : s2.owed_start.val < ((owedLaw laws).view s2.owed).length := by
    rw [h2_os, hs1_os, h2_cap]; exact hci.owed_start_lt
  obtain ⟨o1, ho1, ho1v⟩ :=
    ok_of_spec (Slice.index_usize_spec ((owedLaw laws).view s2.owed) s2.owed_start hstart2)
  have ho1_eq : o1 = (if s.owed_len = 0#usize
      then abortResetOwed ends sq tos hop ts_p ts_v ts_e
      else ((owedLaw laws).view s.owed).val[s.owed_start.val]'hci.owed_start_lt) := by
    have hget1 := h2_get s.owed_start.val hci.owed_start_lt
    have hidx1 : ((owedLaw laws).view s2.owed).val[s.owed_start.val]? = some o1 := by
      have h1 : s2.owed_start.val = s.owed_start.val := by rw [h2_os, hs1_os]
      rw [← h1, List.getElem?_eq_getElem hstart2, ho1v]
    rw [hidx1] at hget1
    by_cases hlen0 : s.owed_len = 0#usize
    · have hmod : s.owed_start.val =
          (s.owed_start.val + s.owed_len.val) % ((owedLaw laws).view s.owed).length := by
        rw [hlen0]; change s.owed_start.val = (s.owed_start.val + 0) % _
        rw [Nat.add_zero, Nat.mod_eq_of_lt hci.owed_start_lt]
      rw [← hmod] at hget1
      simp only [hlen0, ↓reduceIte] at hget1 ⊢
      exact Option.some.inj hget1
    · have hlen_pos : 0 < s.owed_len.val := by
        have hnv : s.owed_len.val ≠ 0 := fun h0 => hlen0 (UScalar.eq_of_val_eq h0)
        omega
      have hne_mod : s.owed_start.val ≠
          (s.owed_start.val + s.owed_len.val) % ((owedLaw laws).view s.owed).length := by
        set cap := ((owedLaw laws).view s.owed).length
        have hstart_lt : s.owed_start.val < cap := hci.owed_start_lt
        have hroom_lt : s.owed_len.val < cap := hroom
        by_cases hlt : s.owed_start.val + s.owed_len.val < cap
        · rw [Nat.mod_eq_of_lt hlt]; omega
        · have hsub : s.owed_start.val + s.owed_len.val =
              (s.owed_start.val + s.owed_len.val - cap) + cap := by omega
          have hmod : (s.owed_start.val + s.owed_len.val) % cap =
              s.owed_start.val + s.owed_len.val - cap := by
            conv_lhs => rw [hsub, Nat.add_mod_right]
            exact Nat.mod_eq_of_lt (by omega)
          rw [hmod]; omega
      simp only [hlen0, hne_mod, ↓reduceIte, List.getElem?_eq_getElem hci.owed_start_lt] at hget1 ⊢
      exact Option.some.inj hget1
  have hadd12 : fictionet_proto_tcp.segment.FIXED_LEN + 12#usize = ok 32#usize := by
    have hspec := UScalar.add_spec (x := fictionet_proto_tcp.segment.FIXED_LEN) (y := 12#usize)
      (by unfold fictionet_proto_tcp.segment.FIXED_LEN; scalar_tac)
    obtain ⟨v, hv, hvv⟩ := ok_of_spec hspec
    rw [hv]; congr 1; apply UScalar.eq_of_val_eq
    have hfv : fictionet_proto_tcp.segment.FIXED_LEN.val = 20 := by
      simp [fictionet_proto_tcp.segment.FIXED_LEN]
    have h12 : (12#usize : Usize).val = 12 := rfl
    have h32 : (32#usize : Usize).val = 32 := rfl
    omega
  have hoffer : Tcp.offer_reset mem s at_ now = ok (some (TcpLayerTopTimersReset.owedHdrLen
      (if s.owed_len = 0#usize then abortResetOwed ends sq tos hop ts_p ts_v ts_e
       else ((owedLaw laws).view s.owed).val[s.owed_start.val]'hci.owed_start_lt)), s') := by
    unfold Tcp.offer_reset
    rw [(owedLaw laws).as_ref, bind_ok]
    have hnot_ge : ¬ (s.owed_len >= Slice.len ((owedLaw laws).view s.owed)) := by
      intro hge
      have hgev : (Slice.len ((owedLaw laws).view s.owed)).val ≤ s.owed_len.val := hge
      rw [Slice.len_val] at hgev; omega
    simp only [hnot_ge, ↓reduceIte]
    rw [step_clock_eq, bind_ok]
    have hsr : (stepped s now).rows = s.rows := hs1_rows
    simp only [uncurry_apply_pair, hsr, hmut0, bind_ok, hrst, hclosed, ↓reduceIte]
    change (do let self2 ← Tcp.owe_with_ts mem s1r ends (arrive.Reply.Reset sq) tos hop ts_p ts_v ts_e
               let s2_sl ← mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref self2.owed
               let o1_v ← Slice.index_usize s2_sl self2.owed_start
               if o1_v.ts_present = true then do
                 let i1 ← fictionet_proto_tcp.segment.FIXED_LEN + 12#usize
                 ok (some i1, { self2 with prepared := Prepared.Reset })
               else
                 ok (some fictionet_proto_tcp.segment.FIXED_LEN, { self2 with prepared := Prepared.Reset })) = _
    cases hts : (if s.owed_len = 0#usize then abortResetOwed ends sq tos hop ts_p ts_v ts_e
        else ((owedLaw laws).view s.owed).val[s.owed_start.val]'hci.owed_start_lt).ts_present <;>
      simp [howe2, (owedLaw laws).as_ref, ho1, ho1_eq, TcpLayerTopTimersReset.owedHdrLen, hts, hadd12, s']
  let nm := slotRecordId at_ row
  let ev : CallsEv Msg := .flushAbort (effNow s now).val nm
  have hclk_le : s.clock.val ≤ (effNow s now).val := by rw [effNow_val]; exact Nat.le_max_right _ _
  have hsame : toHostLog (l ++ [ev]) = toHostLog l := by rw [toHostLog_append]; simp [toHostLog, ev]
  have hnd : NonDecreasing (l ++ [ev]) :=
    TcpLayerTopTimersReset.nonDecreasing_append_singleton hci.non_decreasing
      (fun e he ta hta => le_trans (TcpLayerTopTimersReset.calls_time_le_clock hci e he ta hta) hclk_le) rfl
  obtain ⟨ost, host, host_len, host_rep, host_nd, host_ab1, host_ab2⟩ := hq.owed_match
  obtain ⟨entry, hentry_mem, hentry_m⟩ := host_ab2 at_ row ends sq tos hop ts_p ts_v ts_e hslot' hrst
  have hfind := find_aborts_of_mem_nodup_local nm entry ost.aborts host_nd hentry_mem
  let ost' : OwedState :=
    { replies := ost.replies ++ [entry], aborts := eraseFirstAbort nm ost.aborts }
  have host' : owedState (l ++ [ev]) = some ost' := by
    unfold owedState at host ⊢
    rw [owedFrom_append, host]
    simp only [Option.bind_some, owedFrom, HostCalls.owedStep, ev, hfind, ost']
  obtain ⟨prs, hprs, hprs_rest⟩ := hq.pending_reports_match
  have hprs' : pendingReports (l ++ [ev]) = some prs := by
    unfold pendingReports at hprs ⊢; rw [pendingReportsFrom_append, hprs]; rfl
  have hKept' : Kept (tcpHostForm config.receive_bytes key) tcpReading (l ++ [ev]) h :=
    TcpLayerTopTimersReset.kept_append_same_host_silent H.kept (by simp [toHostLog, ev]) rfl rfl rfl rfl
      ⟨ost', host'⟩ ⟨prs, hprs'⟩ hnd
  have hslot_iff : ∀ j r', SlotSome mem s' j r' ↔
      (j = at_ ∧ r' = r2) ∨ (j ≠ at_ ∧ SlotSome mem s j r') := by
    intro j r'
    unfold SlotSome
    change (∃ n', mem.fictionet_corelayerRowsSelf_RowsConnInst.count s2.rows = ok n' ∧ j.val < n'.val ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s2.rows j = ok (some r')) ↔ _
    rw [h2_rows]
    constructor
    · rintro ⟨n', hn', hjlt, hr'⟩
      rw [hc1] at hn'; obtain rfl := ok_inj hn'
      rw [hread1 j] at hr'
      by_cases hj : j = at_
      · subst hj; simp only [↓reduceIte] at hr'
        exact Or.inl ⟨rfl, (Option.some.inj (ok_inj hr')).symm⟩
      · simp only [hj, ↓reduceIte] at hr'
        exact Or.inr ⟨hj, n, hn, hjlt, hr'⟩
    · rintro (⟨rfl, rfl⟩ | ⟨hne, n', hn', hjlt, hr'⟩)
      · refine ⟨n, hc1, hat_lt, ?_⟩
        rw [hread1 j]; simp
      · rw [hn] at hn'; obtain rfl := ok_inj hn'
        refine ⟨n, hc1, hjlt, ?_⟩
        rw [hread1 j]; simp [hne, hr']
  have hslot_back : ∀ j r', SlotSome mem s' j r' →
      ∃ r0, SlotSome mem s j r0 ∧ (r0 = r' ∨ (j = at_ ∧ r0 = row ∧ r' = r2)) := by
    intro j r' hs'
    rcases (hslot_iff j r').1 hs' with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
    · exact ⟨row, hslot', Or.inr ⟨rfl, rfl, rfl⟩⟩
    · exact ⟨r', hs0, Or.inl rfl⟩
  have hslot_fwd : ∀ j r0, SlotSome mem s j r0 →
      SlotSome mem s' j (if j = at_ then r2 else r0) := by
    intro j r0 hs0
    by_cases hj : j = at_
    · subst hj; simp only [↓reduceIte]; exact (hslot_iff j r2).2 (Or.inl ⟨rfl, rfl⟩)
    · simp only [hj, ↓reduceIte]; exact (hslot_iff j r0).2 (Or.inr ⟨hj, hs0⟩)
  have hClk' : ClockInv mem laws config.receive_bytes key s' (l ++ [ev]) :=
    { key_eq := by change s2.key = key; rw [h2_key, hs1_key]; exact hci.key_eq
      non_decreasing := hnd
      clock_eq := by
        change s2.clock.val = (tcpHostForm config.receive_bytes key).latest (l ++ [ev])
        rw [h2_clk, hs1_clk, TcpLayerTopTimersReset.latest_append,
          TcpLayerTopTimersReset.latest_singleton _ _ (effNow s now).val rfl, ← hci.clock_eq]
        omega
      host_time_le := fun e he ta hta => by
        rw [hsame] at he
        change ta ≤ s2.clock.val; rw [h2_clk, hs1_clk]
        exact le_trans (hci.host_time_le e he ta hta) hclk_le
      owed_cap_pos := by change 0 < ((owedLaw laws).view s2.owed).length; rw [h2_cap]; exact hci.owed_cap_pos
      owed_cap_ok := by change ((owedLaw laws).view s2.owed).length ≤ _; rw [h2_cap]; exact hci.owed_cap_ok
      owed_len_le := by change s2.owed_len.val ≤ ((owedLaw laws).view s2.owed).length; rw [h2_ol, h2_cap]; omega
      owed_start_lt := by change s2.owed_start.val < ((owedLaw laws).view s2.owed).length; rw [h2_os, hs1_os, h2_cap]; exact hci.owed_start_lt
      turn_bound := fun n' hn' hpos => by
        change mem.fictionet_corelayerRowsSelf_RowsConnInst.count s2.rows = ok n' at hn'
        rw [h2_rows, hc1] at hn'; obtain rfl := ok_inj hn'
        change s2.turn.val < n.val; rw [h2_turn, hs1_turn]
        exact hci.turn_bound n hn hpos
      deferred_clock := fun hne => by
        change s2.deferred_mask ≠ 0#u8 at hne; rw [h2_dm, hs1_dm] at hne
        change s2.deferred_at.val ≤ s2.clock.val; rw [h2_da, hs1_da, h2_clk, hs1_clk]
        exact le_trans (hci.deferred_clock hne) hclk_le
      row_now_le := fun j r' hs' => by
        obtain ⟨r0, hs0, hr0⟩ := hslot_back j r' hs'
        change r'.now.val ≤ s2.clock.val; rw [h2_clk, hs1_clk]
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩ <;> exact le_trans (hci.row_now_le j r0 hs0) hclk_le
      row_ecn_hold_clock := fun j r' hs' => by
        obtain ⟨r0, hs0, hr0⟩ := hslot_back j r' hs'
        change EcnHoldClock r' s2.clock
        rw [h2_clk, hs1_clk]
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩
        · exact (hci.row_ecn_hold_clock j r0 hs0).clock_mono hclk_le
        · exact EcnHoldClock.of_closed rfl }
  have hQ' : HostQueueInv mem laws s' (l ++ [ev]) :=
    { owed_match := by
        refine ⟨ost', host', ?_, ?_, eraseFirstAbort_nodup_local nm ost.aborts host_nd, ?_, ?_⟩
        · change (ost.replies ++ [entry]).length = s2.owed_len.val
          rw [List.length_append, List.length_singleton, host_len, h2_ol]
        · intro k hk
          change k < s2.owed_len.val at hk; rw [h2_ol] at hk
          change ∃ item ent,
            ((owedLaw laws).view s2.owed).val[(s2.owed_start.val + k) % ((owedLaw laws).view s2.owed).length]? = some item ∧
            (ost.replies ++ [entry])[k]? = some ent ∧ OwedItemMatches item ent
          rw [h2_os, hs1_os, h2_cap]
          set cap := ((owedLaw laws).view s.owed).length
          have hidx_lt : (s.owed_start.val + k) % cap < cap := Nat.mod_lt _ hci.owed_cap_pos
          rw [h2_get _ hidx_lt]
          by_cases hk_last : k = s.owed_len.val
          · subst hk_last
            simp only [↓reduceIte]
            refine ⟨abortResetOwed ends sq tos hop ts_p ts_v ts_e, entry, rfl, ?_, hentry_m⟩
            rw [List.getElem?_append_right (by omega), host_len, Nat.sub_self]; rfl
          · have hk_lt : k < s.owed_len.val := by omega
            have hstart_lt : s.owed_start.val < cap := hci.owed_start_lt
            have hroom_lt : s.owed_len.val < cap := hroom
            have hne_mod : (s.owed_start.val + k) % cap ≠ (s.owed_start.val + s.owed_len.val) % cap := by
              intro heq
              have h1 : (s.owed_start.val + k) % cap =
                  if s.owed_start.val + k < cap then s.owed_start.val + k
                  else s.owed_start.val + k - cap := by
                split
                · exact Nat.mod_eq_of_lt (by omega)
                · have hlt2 : s.owed_start.val + k < 2 * cap := by omega
                  have hsub : s.owed_start.val + k = (s.owed_start.val + k - cap) + cap := by omega
                  conv_lhs => rw [hsub, Nat.add_mod_right]
                  exact Nat.mod_eq_of_lt (by omega)
              have h2 : (s.owed_start.val + s.owed_len.val) % cap =
                  if s.owed_start.val + s.owed_len.val < cap then s.owed_start.val + s.owed_len.val
                  else s.owed_start.val + s.owed_len.val - cap := by
                split
                · exact Nat.mod_eq_of_lt (by omega)
                · have hlt2 : s.owed_start.val + s.owed_len.val < 2 * cap := by omega
                  have hsub : s.owed_start.val + s.owed_len.val = (s.owed_start.val + s.owed_len.val - cap) + cap := by omega
                  conv_lhs => rw [hsub, Nat.add_mod_right]
                  exact Nat.mod_eq_of_lt (by omega)
              rw [h1, h2] at heq
              split at heq <;> split at heq <;> omega
            simp only [hne_mod, ↓reduceIte]
            obtain ⟨item, ent, hitem, hent, hm⟩ := host_rep k hk_lt
            refine ⟨item, ent, hitem, ?_, hm⟩
            rw [List.getElem?_append_left (by omega)]
            exact hent
        · intro nm' ent hmem
          obtain ⟨hmem_old, hne_nm⟩ := (mem_eraseFirstAbort_iff_local nm ost.aborts host_nd nm' ent).1 hmem
          obtain ⟨j, r0, e', sq', tos', hop', ts_p', ts_v', ts_e', hs0, hid, hrs0, hm⟩ := host_ab1 nm' ent hmem_old
          have hj_ne : j ≠ at_ := by
            intro heq; subst heq
            obtain ⟨_, _, _, hr0⟩ := hs0
            have hreq : r0 = row := Option.some.inj (ok_inj (hr0.symm.trans hrow_at))
            subst hreq; exact hne_nm hid.symm
          exact ⟨j, r0, e', sq', tos', hop', ts_p', ts_v', ts_e', (hslot_iff j r0).2 (Or.inr ⟨hj_ne, hs0⟩), hid, hrs0, hm⟩
        · intro j r' e' sq' tos' hop' ts_p' ts_v' ts_e' hs' hrs'
          rcases (hslot_iff j r').1 hs' with ⟨rfl, rfl⟩ | ⟨hj_ne, hs0⟩
          · cases hrs'
          · obtain ⟨ent, hent_mem, hm⟩ := host_ab2 j r' e' sq' tos' hop' ts_p' ts_v' ts_e' hs0 hrs'
            have hne_nm : slotRecordId j r' ≠ nm := fun heq =>
              hj_ne (congrArg fictionet_interface_streams.tcp.TcpName.row (tcpNameId_inj heq))
            exact ⟨ent, (mem_eraseFirstAbort_iff_local nm ost.aborts host_nd _ ent).2 ⟨hent_mem, hne_nm⟩, hm⟩
      deferred_rows_sync := by
        rintro ⟨j, r', hs', hst, hbit⟩
        change (s2.deferred_mask &&& DEFERRED_ROWS) ≠ 0#u8; rw [h2_dm, hs1_dm]
        rcases (hslot_iff j r').1 hs' with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
        · exact absurd rfl hst
        · exact hq.deferred_rows_sync ⟨j, r', hs0, hst, hbit⟩
      deferred_row_logged := fun j r' hs' hst hbit => by
        change CallsEv.deferred s2.deferred_at.val (slotRecordId j r') ∈ l ++ [ev]
        rw [h2_da, hs1_da]
        rcases (hslot_iff j r').1 hs' with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
        · exact absurd rfl hst
        · exact List.mem_append_left _ (hq.deferred_row_logged j r' hs0 hst hbit)
      deferred_owed_imp := fun _ => by change 0 < s2.owed_len.val; rw [h2_ol]; omega
      deferred_mask_bits := by
        change (s2.deferred_mask &&& ~~~(DEFERRED_ROWS ||| DEFERRED_OWED)) = 0#u8
        rw [h2_dm, hs1_dm]; exact hq.deferred_mask_bits
      deferred_at_far := fun h0 => by
        change s2.deferred_mask = 0#u8 at h0; rw [h2_dm, hs1_dm] at h0
        change s2.deferred_at = seq.FAR; rw [h2_da, hs1_da]; exact hq.deferred_at_far h0
      reports_owed_sound := fun hr j r' hs' => by
        change s2.reports_owed = false at hr; rw [h2_ro, hs1_ro] at hr
        obtain ⟨r0, hs0, hr0⟩ := hslot_back j r' hs'
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩ <;> exact hq.reports_owed_sound hr j r0 hs0
      advice_owed_sound := fun ha j r' hs' => by
        change s2.advice_owed = false at ha; rw [h2_ao, hs1_ao] at ha
        obtain ⟨r0, hs0, hr0⟩ := hslot_back j r' hs'
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩ <;> exact hq.advice_owed_sound ha j r0 hs0
      pending_reports_match := by
        obtain ⟨hndp, hp2, hp3⟩ := hprs_rest
        refine ⟨prs, hprs', hndp, fun j r' hs' => by
            obtain ⟨r0, hs0, hr0⟩ := hslot_back j r' hs'
            rcases hr0 with rfl | ⟨_, rfl, rfl⟩ <;> exact hp2 j r0 hs0,
          fun nm' r => by
            rw [hp3 nm' r]
            constructor
            · rintro ⟨j, r0, hs0, hid, hr⟩
              refine ⟨j, if j = at_ then r2 else r0, hslot_fwd j r0 hs0, ?_, ?_⟩
              · split
                · rename_i hj; subst hj
                  obtain ⟨_, _, _, hr0⟩ := hs0
                  have hreq : r0 = row := Option.some.inj (ok_inj (hr0.symm.trans hrow_at))
                  subst hreq; exact hid
                · exact hid
              · split
                · rename_i hj; subst hj
                  obtain ⟨_, _, _, hr0⟩ := hs0
                  have hreq : r0 = row := Option.some.inj (ok_inj (hr0.symm.trans hrow_at))
                  subst hreq; exact hr
                · exact hr
            · rintro ⟨j, r', hs', hid, hr⟩
              obtain ⟨r0, hs0, hr0⟩ := hslot_back j r' hs'
              rcases hr0 with rfl | ⟨_, rfl, rfl⟩ <;> exact ⟨j, r0, hs0, hid, hr⟩⟩ }
  have hR' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ [ev])) cs := by rw [hsame]; exact hR
  have hact_back : ∀ j r' inc, ActiveRowInc mem laws s' cs (l ++ [ev]) j r' inc →
      ActiveRowInc mem laws s cs l j r' inc := by
    intro j r' inc ⟨hs', hst, hlast, hm⟩
    rcases (hslot_iff j r').1 hs' with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
    · exact absurd rfl hst
    · exact ⟨hs0, hst, hlast, rmi_same_host_local _ _ hsame.symm hm⟩
  have hRows' : RowsInv mem laws config key s' cs (l ++ [ev]) :=
    { count_ok := ⟨n, by change mem.fictionet_corelayerRowsSelf_RowsConnInst.count s2.rows = ok n; rw [h2_rows]; exact hc1, hcfg⟩
      gen_mono := fun j r' g hs' hg => by
        rw [hsame] at hg
        obtain ⟨r0, hs0, hr0⟩ := hslot_back j r' hs'
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩ <;> exact hRows.gen_mono j r0 g hs0 hg
      cold_mask_sound := fun j r' hs' => by
        obtain ⟨r0, hs0, hr0⟩ := hslot_back j r' hs'
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩
        · exact hRows.cold_mask_sound j r0 hs0
        · simpa [r2, ColdMaskSound, coldTx, coldRx, hclosed] using hRows.cold_mask_sound j r0 hs0
      live_no_reset := fun j r' hs' hne => by
        rcases (hslot_iff j r').1 hs' with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
        · exact absurd rfl hne
        · exact hRows.live_no_reset j r' hs0 hne
      live_no_close_report := fun j r' hs' hne => by
        rcases (hslot_iff j r').1 hs' with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
        · exact absurd rfl hne
        · exact hRows.live_no_close_report j r' hs0 hne
      est_fin_none := fun j r' hs' => by
        rcases (hslot_iff j r').1 hs' with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
        · intro established; cases established
        · exact hRows.est_fin_none j r' hs0
      est_recv_fin := fun j r' hs' => by
        rcases (hslot_iff j r').1 hs' with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
        · intro established; cases established
        · exact hRows.est_recv_fin j r' hs0
      rx_shift_eq := fun j r' hs' => by
        obtain ⟨r0, hs0, hr0⟩ := hslot_back j r' hs'
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩ <;> exact hRows.rx_shift_eq j r0 hs0
      retrans_limits_wf := fun j r' hs' => by
        obtain ⟨r0, hs0, hr0⟩ := hslot_back j r' hs'
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩ <;> exact hRows.retrans_limits_wf j r0 hs0
      syn_una_iss_sync := fun j r' hs' hft => by
        rcases (hslot_iff j r').1 hs' with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
        · exact False.elim hft
        · exact hRows.syn_una_iss_sync j r' hs0 hft
      ts_offset_sync := fun j r' hs' hft => by
        rcases (hslot_iff j r').1 hs' with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
        · exact False.elim hft
        · exact hRows.ts_offset_sync j r' hs0 hft
      receive_shift_sync := fun j r' hs' hft => by
        rcases (hslot_iff j r').1 hs' with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
        · exact False.elim hft
        · exact hRows.receive_shift_sync j r' hs0 hft
      pre_sync_clean := fun j r' hs' => by
        obtain ⟨r0, hs0, hr0⟩ := hslot_back j r' hs'
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩
        · exact hRows.pre_sync_clean j r0 hs0
        · simpa [r2, hclosed] using hRows.pre_sync_clean j r0 hs0
      send_max_le_buf := fun j r' hs' hft => by
        rcases (hslot_iff j r').1 hs' with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
        · exact False.elim hft
        · exact hRows.send_max_le_buf j r' hs0 hft
      reopen_no_syn_data := fun nm' hnm' => by rw [hsame] at hnm'; exact hRows.reopen_no_syn_data nm' hnm'
      listen_start_clean := fun nm' hnm' => by rw [hsame] at hnm'; exact hRows.listen_start_clean nm' hnm'
      all_syns_ws := fun nm' hnm' => by rw [hsame] at hnm'; exact hRows.all_syns_ws nm' hnm'
      slot_wf := fun j r' hs' => by
        rcases (hslot_iff j r').1 hs' with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
        · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hcl, _, _⟩ := hRows.slot_wf j row hslot'
          obtain ⟨_, htim, hcm⟩ := hcl hclosed
          refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
            (fun _ => ⟨by simp [r2], htim, hcm⟩), (fun hl => by cases hl), (fun hf => False.elim hf)⟩
        · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hcl, hli, hft⟩ := hRows.slot_wf j r' hs0
          refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hcl, fun hl => ?_, fun hf => ?_⟩
          · obtain ⟨a, inc, b, hm, c⟩ := hli hl; exact ⟨a, inc, b, rmi_same_host_local _ _ hsame hm, c⟩
          · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
              a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, inc, b, hm, c⟩ := hft hf
            exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
              a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, inc, b,
              rmi_same_host_local _ _ hsame hm, c⟩
      closed_inc_ended := fun nm' hnm' inc hinc hno => by
        rw [hsame] at hnm'
        obtain ⟨he1, he2, he3⟩ := hRows.closed_inc_ended nm' hnm' inc hinc (fun ⟨j, r0, hs0, hst, hid, hm⟩ => by
          have hj_ne : j ≠ at_ := fun heq => by
            subst heq
            obtain ⟨_, _, _, hr0⟩ := hs0
            have hreq : r0 = row := Option.some.inj (ok_inj (hr0.symm.trans hrow_at))
            subst hreq; exact hst hclosed
          exact hno ⟨j, r0, (hslot_iff j r0).2 (Or.inr ⟨hj_ne, hs0⟩), hst, hid,
            rmi_same_host_local _ _ hsame hm⟩)
        exact ⟨he1, he2, fun hrec' =>
          let ⟨ha, hf⟩ := he3 (TcpLayerTopTimersReset.recoverable_back_of_own ⟨rfl, rfl⟩ rfl
            (by rw [← hci.clock_eq]; exact hclk_le) hrec')
          ⟨TcpLayerTopRecoverable.ackDeadlinesOkCalls_append_right ha,
           TcpLayerTopRecoverable.finishedAckOkCalls_append_right hf⟩⟩
      unique_tcb := fun i j r1 r2' hij hs1 hs2 hf1 hf2 => by
        rcases (hslot_iff i r1).1 hs1 with ⟨rfl, rfl⟩ | ⟨_, hs10⟩
        · exact False.elim hf1
        · rcases (hslot_iff j r2').1 hs2 with ⟨rfl, rfl⟩ | ⟨_, hs20⟩
          · exact False.elim hf2
          · exact hRows.unique_tcb i j r1 r2' hij hs10 hs20 hf1 hf2
      unique_listen := fun i j r1 r2' hij hs1 hs2 hl1 hl2 hp' => by
        rcases (hslot_iff i r1).1 hs1 with ⟨rfl, rfl⟩ | ⟨_, hs10⟩
        · cases hl1
        · rcases (hslot_iff j r2').1 hs2 with ⟨rfl, rfl⟩ | ⟨_, hs20⟩
          · cases hl2
          · exact hRows.unique_listen i j r1 r2' hij hs10 hs20 hl1 hl2 hp'
      reopen_saved_sync := fun j r' inc ha htw =>
        hRows.reopen_saved_sync j r' inc (hact_back j r' inc ha) htw }
  have hnb' : NotBeforeInv mem laws s' cs (l ++ [ev]) :=
    { rto_floor := fun j r' inc ha => hnb.rto_floor j r' inc (hact_back j r' inc ha)
      persist_floor := fun j r' inc ha => hnb.persist_floor j r' inc (hact_back j r' inc ha)
      persist_at_una := fun j r' inc ha =>
        (hnb.persist_at_una j r' inc (hact_back j r' inc ha)).clock_mono
          (by change s.clock.val ≤ s2.clock.val; rw [h2_clk, hs1_clk]; exact hclk_le)
      time_wait_exact := fun j r' inc ha => hnb.time_wait_exact j r' inc (hact_back j r' inc ha)
      time_wait_only := fun j r' hs' hne => by
        obtain ⟨r0, hs0, hr0⟩ := hslot_back j r' hs'
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩
        · exact hnb.time_wait_only j r0 hs0 hne
        · exact hnb.time_wait_only j r0 hs0 (by rw [hclosed]; intro h0; cases h0)
      user_timeout_valid := fun j r' hs' hne => by
        obtain ⟨r0, hs0, hr0⟩ := hslot_back j r' hs'
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩
        · exact hnb.user_timeout_valid j r0 hs0 hne
        · simpa [r2, hclosed, HasFourTuple] using hnb.user_timeout_valid j r0 hs0 hne
      idle_positive_and_eligible := fun j r' hs' hne => by
        obtain ⟨r0, hs0, hr0⟩ := hslot_back j r' hs'
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩
        · exact hnb.idle_positive_and_eligible j r0 hs0 hne
        · simpa [r2, hclosed, IdleEligibleOrUserTimeoutActive] using hnb.idle_positive_and_eligible j r0 hs0 hne
      idle_deadlines_exact := fun j r' hs' => by
        obtain ⟨r0, hs0, hr0⟩ := hslot_back j r' hs'
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩
        · exact hnb.idle_deadlines_exact j r0 hs0
        · simpa [r2, hclosed, TcpLayerTopInv.keepAliveDeadline, TcpLayerTopInv.userTimeoutDeadline] using
            hnb.idle_deadlines_exact j r0 hs0
      rtt_min_floor := fun j r' hs' => by
        obtain ⟨r0, hs0, hr0⟩ := hslot_back j r' hs'
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩ <;> exact hnb.rtt_min_floor j r0 hs0
      timers_wake_eq := fun j r' hs' => by
        obtain ⟨r0, hs0, hr0⟩ := hslot_back j r' hs'
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩ <;> exact hnb.timers_wake_eq j r0 hs0 }
  have hdue' : DueInv mem laws s' cs (l ++ [ev]) :=
    { owed_conn_replies := fun j r' inc ha => hdue.owed_conn_replies j r' inc (hact_back j r' inc ha)
      active_open_syn_due := fun j r' inc ha hst hnx =>
        (hdue.active_open_syn_due j r' inc (hact_back j r' inc ha) hst hnx).imp id
          (fun ⟨hu, hr⟩ => ⟨hu, hr.imp id (fun hf => by
            change seq.FAR.val ≤ s2.clock.val + max 1000 r'.rtt.rto.val; rw [h2_clk, hs1_clk]; omega)⟩)
      ack_deadline_armed := fun j r' inc idx rx ha hrx hneed hnot => by
        obtain ⟨h1, h2, h3, hr⟩ := hdue.ack_deadline_armed j r' inc idx rx (hact_back j r' inc ha) hrx hneed hnot
        refine ⟨h1, h2, h3, ?_⟩
        rcases hr with ha1 | ⟨hb1, hb2, hdef | hclk⟩ | hc1
        · exact Or.inl ha1
        · exact Or.inr (Or.inl ⟨hb1, hb2, Or.inl (TcpLayerTopRecoverable.ackDeferredBelow_append_right hdef)⟩)
        · exact Or.inr (Or.inl ⟨hb1, hb2, Or.inr (by change rx.t + TcpProtoSpec.ackDelayMs ≤ s2.clock.val; rw [h2_clk, hs1_clk]; omega)⟩)
        · exact Or.inr (Or.inr hc1)
      unacked_rto_armed := fun j r' inc t0 ha ht0 => by
        obtain ⟨hlt, hr⟩ := hdue.unacked_rto_armed j r' inc t0 (hact_back j r' inc ha) ht0
        change r'.send.una.val < r'.send.max.val ∧
          (RowReadyOrDeferred r' ∨ r'.timers.retransmit ≠ seq.FAR ∨
            RtoProgressClock r' s2.clock)
        rw [h2_clk, hs1_clk]
        exact ⟨hlt, hr.imp id (fun h => h.imp id (fun hf => hf.clock_mono hclk_le))⟩
      unacked_retransmit_armed := fun j r' inc ha hlt => by
        have hr := hdue.unacked_retransmit_armed j r' inc (hact_back j r' inc ha) hlt
        change r'.timers.retransmit ≠ seq.FAR ∨ RtoProgressClock r' s2.clock ∨
          (r'.send.fin = conn.Fin.Queued ∧ RowReadyOrDeferred r') ∨ r'.state = .Listen
        rw [h2_clk, hs1_clk]
        exact hr.imp id (fun h => h.imp (fun hf => hf.clock_mono hclk_le) id)
      zwp_armed := fun j r' inc bb ha hpw hlen => by
        obtain ⟨hz1, hz2⟩ := hdue.zwp_armed j r' inc bb (hact_back j r' inc ha) hpw hlen
        change (r'.send.una = r'.send.next →
            RowReadyOrDeferred r' ∨ r'.timers.persist ≠ seq.FAR ∨
              (r'.send.una.val < r'.send.max.val ∧ r'.timers.retransmit ≠ seq.FAR) ∨
              RtoProgressClock r' s2.clock) ∧
          (r'.send.una.val < r'.send.next.val →
            RowReadyOrDeferred r' ∨ r'.timers.retransmit ≠ seq.FAR ∨
              RtoProgressClock r' s2.clock)
        rw [h2_clk, hs1_clk]
        exact ⟨fun he => (hz1 he).imp id (fun h => h.imp id (fun h2 => h2.imp id (fun hf => hf.clock_mono hclk_le))),
               fun hl => (hz2 hl).imp id (fun h => h.imp id (fun hf => hf.clock_mono hclk_le))⟩
      fin_queued_progress := fun j r' inc ha hfin =>
        (hdue.fin_queued_progress j r' inc (hact_back j r' inc ha) hfin).imp id
          (fun h => h.imp id (fun h2 => h2.imp id (fun hf => by
            change seq.FAR.val ≤ s2.clock.val + max 1000 r'.rtt.rto.val; rw [h2_clk, hs1_clk]; omega)))
      fin_queued_ready := fun j r' inc ha => hdue.fin_queued_ready j r' inc (hact_back j r' inc ha)
      unsent_progress := fun j r' inc ha hft hns hbuf huna =>
        (hdue.unsent_progress j r' inc (hact_back j r' inc ha) hft hns hbuf huna).imp id
          (fun h => h.imp id (fun hf => by
            change seq.FAR.val ≤ s2.clock.val + max 1000 r'.rtt.rto.val; rw [h2_clk, hs1_clk]; omega))
      pending_reset_tracked := fun j r' hs' hne => by
        rcases (hslot_iff j r').1 hs' with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
        · exact absurd rfl hne
        · exact hdue.pending_reset_tracked j r' hs0 hne
      pending_report_pullable := fun j r' inc ha hnp => by
        change r'.reports.pending = true ∧ s2.reports_owed = true
        rw [h2_ro, hs1_ro]
        exact hdue.pending_report_pullable j r' inc (hact_back j r' inc ha) hnp }
  have hRec' : RecordsInv laws s' cs :=
    recordsInv_gone (row' := r2) hRec
      (by change mem.fictionet_corelayerRowsSelf_RowsConnInst.count s2.rows = _; rw [h2_rows, hc1, hn])
      (fun j hj => by
        change mem.fictionet_corelayerRowsSelf_RowsConnInst.row s2.rows j = _
        rw [h2_rows, hread1 j]; simp [hj])
      hslot'
      (by change mem.fictionet_corelayerRowsSelf_RowsConnInst.row s2.rows at_ = _; rw [h2_rows, hread1 at_]; simp)
      (by simp [r2, hclosed, HasFourTuple])
      (fun _ _ => rfl)
  have hAt : (tcpHostForm config.receive_bytes key).At
      ((tcpHostForm config.receive_bytes key).clock l now) [ev] := by
    intro e he t' ht'
    simp only [List.mem_singleton] at he; subst he
    rw [← TcpLayerTopTimersReset.effNow_eq_clock now hci]; exact (Option.some.inj ht').symm
  have hOnTime : OnTime (tcpHostForm config.receive_bytes key) l [ev]
      ((tcpHostForm config.receive_bytes key).clock l now)
      ((tcpHostForm config.receive_bytes key).clock l now) := by
    rw [← TcpLayerTopTimersReset.effNow_eq_clock now hci]
    exact TcpLayerTopRecoverable.onTime_of_rel_same_host hci hClk' hQ' hR hRows hRows' hsame hclk_le
      (by change s2.clock.val ≤ (effNow s now).val; rw [h2_clk, hs1_clk]) hKept'.allowed.2.2.2.2.1
  refine ⟨s', [ev], hoffer, rfl,
    by change 0 < s2.owed_len.val; rw [h2_ol]; omega,
    h2_clk.trans hs1_clk, h2_dm.trans hs1_dm, h2_da.trans hs1_da,
    ⟨hKept', hClk', hQ', ⟨cs, hR', ⟨hRows', hRec'⟩, hnb', hdue'⟩,
      hsame.symm ▸ H.no_wire_close, hsame.symm ▸ H.open_first⟩,
    hAt, hOnTime, ?_⟩
  change Slice.index_usize ((owedLaw laws).view s2.owed) s2.owed_start = _
  rw [ho1, ho1_eq]

/-- `TcpTopInvPlus` lift of `TcpLayerTopTimersProgressWrap.offer_tail_reset_or_quiet_records`. -/
theorem offer_tail_reset_or_quiet_plus
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    (now : U64) (H : TcpTopInvPlus mem laws config key s l h) (slot : SlotSome mem s i row)
    (writer : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows i = ok (some row, back))
    (quiet : row.owes = false ∨ row.reset ≠ .None) :
    let r := tcpHostForm config.receive_bytes key
    ∃ length after es, TcpLayerTopTimersProgress.offerTail mem s i now row back = ok (length, after) ∧
      TcpTopInvPlus mem laws config key after (l ++ es) h ∧ r.At (r.clock l now) es ∧
      OnTime r l es (r.clock l now) (r.clock l now) := by
  intro r
  obtain ⟨count, counted, inside, read⟩ := slot
  let written : Tcp M Bf Rn Rw Ow := { s with rows := back (some row) }
  have observed : TcpLayerTopDataGeneralDefs.TcpObsEq mem written s := by
    obtain ⟨sameCount, writeReads⟩ := laws.rows.2.1 s.rows i row back writer row
    refine ⟨rfl, sameCount, fun j => ?_⟩
    change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some row)) j = _
    rw [writeReads j]
    split
    · rename_i same; simpa only [same] using read.symm
    · rfl
  have kept := tcpTopInvPlus_of_obsEq observed H
  have emptySuffix
      (run : TcpLayerTopTimersProgress.offerTail mem s i now row back = ok (none, written)) :
      ∃ length after es, TcpLayerTopTimersProgress.offerTail mem s i now row back = ok (length, after) ∧
        TcpTopInvPlus mem laws config key after (l ++ es) h ∧ r.At (r.clock l now) es ∧
        OnTime r l es (r.clock l now) (r.clock l now) := by
    refine ⟨none, written, [], run, by simpa only [List.append_nil] using kept, ?_, ?_⟩
    · intro e member; exact (List.not_mem_nil member).elim
    · intro recoverable; simpa only [List.append_nil] using recoverable
  cases owes : row.owes with
  | false =>
    apply emptySuffix
    simp only [TcpLayerTopTimersProgress.offerTail, owes, Bool.false_eq_true, ↓reduceIte]
    rfl
  | true =>
    have reset := quiet.resolve_left (by simp [owes])
    cases shape : row.reset with
    | None => exact (reset shape).elim
    | Owed ends sequence tos hop present value echo =>
      have native : TcpLayerTopTimersProgress.offerTail mem s i now row back =
          Tcp.offer_reset mem written i now := by
        unfold TcpLayerTopTimersProgress.offerTail
        simp only [owes, shape, ↓reduceIte, bind_ok, uncurry_apply_pair, Bool.false_eq_true]
        have restored : ({ row with owes := true, reset := .Owed ends sequence tos hop present value echo } :
            conn.Conn Bf Rn) = row := by rw [← shape, ← owes]
        rw [restored]
      by_cases room : s.owed_len.val < ((owedLaw laws).view s.owed).length
      · have presentSlot : SlotSome mem written i row :=
          ⟨count, observed.2.1.trans counted, inside, (observed.2.2 i).trans read⟩
        obtain ⟨after, events, run, _, _, _, _, _, related, atNow, timely, _⟩ :=
          offer_reset_plus now i row ends sequence tos hop present value echo
            kept presentSlot shape room
        exact ⟨some _, after, events, native.trans run, related, atNow, timely⟩
      · have capacity := H.clock_inv.owed_len_le
        have full : written.owed_len = Slice.len ((owedLaw laws).view written.owed) := by
          apply UScalar.eq_of_val_eq
          rw [Slice.len_val]
          change s.owed_len.val = ((owedLaw laws).view s.owed).length
          omega
        have hfull_run : Tcp.offer_reset mem written i now = ok (none, written) := by
          unfold Tcp.offer_reset
          rw [(owedLaw laws).as_ref, bind_ok]
          have enough : written.owed_len ≥ Slice.len ((owedLaw laws).view written.owed) := by rw [full]
          simp only [enough, ↓reduceIte]
        exact emptySuffix (native.trans hfull_run)

end ResetLifecycle

/-! ## Section 3: Unconditional `Layer.deferred` on `Prepared.Row at_` -/

section RowDeferredPlus

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Transfer `RowRecords` across two rows sharing all read fields and monotone `now`. -/
theorem rowRecords_of_same_fields {r0 r1 : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : RowRecords (runsLaw laws) r0 inc)
    (hstate : r1.state = r0.state)
    (hnow : r0.now.val ≤ r1.now.val)
    (hsend : r1.send = r0.send)
    (hcong : r1.congestion = r0.congestion)
    (hscold : r1.send_cold = r0.send_cold)
    (hret : r1.retrans = r0.retrans)
    (hkarn : r1.karn = r0.karn)
    (hrtt : r1.rtt = r0.rtt)
    (hls : r1.incarnation.last_send = r0.incarnation.last_send)
    (hag : r1.agreed = r0.agreed)
    (hends : r1.ends = r0.ends)
    (hkams : r1.keep_alive_ms = r0.keep_alive_ms)
    (hpu : r1.probes_unanswered = r0.probes_unanswered)
    (_hecn_en : r1.ecn.enabled = r0.ecn.enabled)
    (hecn_ece : r1.ecn.ece_owed = r0.ecn.ece_owed)
    (hchal : r1.challenge = r0.challenge)
    (hpa : r1.probe_answered = r0.probe_answered)
    (hrecv : r1.recv = r0.recv)
    (hrcold : r1.recv_cold = r0.recv_cold)
    (hsacked : r1.sacked = r0.sacked)
    (hack_ss : r1.state = .SynSent → r1.timers.ack = seq.FAR)
    (hhold_ss : r1.state = .SynSent → r1.ecn.timer_hold = false)
    (hopen : r1.opened = r0.opened)
    (hftw : r1.reopen.from_tw = r0.reopen.from_tw)
    (hfao : FinAckOwed r0 → FinAckOwed r1)
    (hlastAck : r1.last_ack_sent = r0.last_ack_sent)
    (hoffer : TcpLayerUser.connSynTimestampOffer r1 = TcpLayerUser.connSynTimestampOffer r0)
    (hbuf : r1.send_buffer = r0.send_buffer)
    (horigin : TcpLayerTopRowRecovery.DeferredOriginRowInv r0 inc →
      TcpLayerTopRowRecovery.DeferredOriginRowInv r1 inc)
    (hsince : TcpLayerTopRowRecovery.UnaSinceFar r0 → TcpLayerTopRowRecovery.UnaSinceFar r1)
    (hackm : r0.ack_owed = true → r1.ack_owed = true)
    (hred : r1.ecn.reduced_until = r0.ecn.reduced_until)
    (hisn : r1.isn = r0.isn)
    (hrto : TcpLayerTopRowReads.RtoArmed r0 → TcpLayerTopRowReads.RtoArmed r1)
    (hhold : r0.ecn.timer_hold = false → r1.ecn.timer_hold = false := by exact id) :
    RowRecords (runsLaw laws) r1 inc := by
  obtain ⟨hrec0, hrd0, hpath0, hsack0⟩ := h
  have hft : HasFourTuple r1.state ↔ HasFourTuple r0.state := by rw [hstate]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine
      { newreno_sync := fun hf hs => by
          rw [hsend, hcong]; rw [hsend] at hs; exact hrec0.newreno_sync (hft.mp hf) hs
        limited_sync := fun hf he hl hd => by
          rw [hscold]; exact hrec0.limited_sync (hft.mp hf) he hl hd
        retrans_origin_sync := fun hf hfl => by
          rw [hsend, hret]; rw [hsend] at hfl; exact hrec0.retrans_origin_sync (hft.mp hf) hfl
        rto_sync := fun hf hs => by
          rw [hsend, hcong]; rw [hsend] at hs; exact hrec0.rto_sync (hft.mp hf) hs
        handoff_sync := fun hf heq => by
          rw [hsend, hret]; rw [hsend] at heq; exact hrec0.handoff_sync (hft.mp hf) heq
        syn_resent_timeout := fun hss => by
          rw [hcong]; rw [hstate] at hss; exact hrec0.syn_resent_timeout hss
        karn_before := by
          unfold KarnBefore at *
          intro hf hstamps ha
          rw [hag] at hstamps
          rw [hkarn] at ha
          rw [hkarn, hsend]
          exact hrec0.karn_before (hft.mp hf) hstamps ha
        rto_est_sync := by
          unfold RtoEst at *
          intro hf; rw [hrtt]; exact hrec0.rto_est_sync (hft.mp hf)
        last_send_sync := by
          unfold LastSendLe at *
          intro hf; rw [hls]; exact hrec0.last_send_sync (hft.mp hf)
        karn_after := by
          unfold KarnAfter
          rw [hstate, hag, hkarn, hsend]
          exact hrec0.karn_after
        deferred_origin := fun hf => horigin (hrec0.deferred_origin (hft.mp hf))
        una_since_far := hsince hrec0.una_since_far
        flight_cover := TcpLayerTopRowRecovery.flightCover_of_same hrec0.flight_cover hft.mp hsend
          (by rw [hscold]) rfl ⟨[], (List.append_nil _).symm⟩
        resent_sync := hrec0.resent_sync.of_same hft.mp (by rw [hsend]) (by rw [hsend]) (by rw [hsend])
          (by rw [hscold]) (by rw [hcong]) (fun _ => rfl) (fun _ => rfl) }
  · refine
      { ka_off_probes := fun hf hk => by
          rw [hpu]; rw [hkams] at hk; exact hrd0.ka_off_probes (hft.mp hf) hk
        tw_probes_zero := fun htw => by
          rw [hpu]; rw [hstate] at htw; exact hrd0.tw_probes_zero htw
        ecn_off_quiet := fun hf he => by
          rw [hecn_ece]; rw [hag] at he; exact hrd0.ecn_off_quiet (hft.mp hf) he
        ecn_may_mark := fun hf hnss ready he => by
          rw [hstate] at hnss
          rw [hag] at he
          exact hrd0.ecn_may_mark (hft.mp hf) hnss
            (TcpLayerTopRowReads.ecnMayMarkReady_of_same hstate (congrArg (·.iss) hsend) (congrArg (·.max) hsend) ready) he
        tw_no_handoff := fun htw => by
          rw [hret]; rw [hstate] at htw; exact hrd0.tw_no_handoff htw
        challenge_sync := fun hf => by
          obtain ⟨hw, hc⟩ := hrd0.challenge_sync (hft.mp hf)
          rw [hchal]; exact ⟨le_trans hw hnow, hc⟩
        syn_sent := fun hss => by
          have hss0 : r0.state = .SynSent := hstate ▸ hss
          have sf0 := hrd0.syn_sent hss0
          exact
            { ack_far := hack_ss hss
              unacked_zero := by rw [hrecv]; exact sf0.unacked_zero
              urgent_clear := by rw [hrcold]; exact sf0.urgent_clear
              no_kept_fin := by rw [hrecv, hrcold]; exact sf0.no_kept_fin
              no_owed := sf0.no_owed
              ts_bytes_small := by rw [hscold]; exact sf0.ts_bytes_small
              ts_bytes_at_le := by rw [hscold]; exact le_trans sf0.ts_bytes_at_le hnow
              prev_loss_zero := by rw [hscold]; exact sf0.prev_loss_zero
              ece_clear := by rw [hecn_ece]; exact sf0.ece_clear
              hold_clear := hhold_ss hss
              early_far := by rw [hrcold]; exact sf0.early_far
              bytes_zero := sf0.bytes_zero
              stamps_off := by rw [hag]; exact sf0.stamps_off
              probe_far := by rw [hret]; exact sf0.probe_far
              our_syn := TcpLayerTopRowReads.ourSynIss_of_send sf0.our_syn hsend
              ecn_off := by rw [hag]; exact sf0.ecn_off
              active := by rw [hopen]; exact sf0.active
              recover_iss := by rw [hcong, hsend]; exact sf0.recover_iss
              handoff_sent := by rw [hsend, hret]; exact sf0.handoff_sent
              not_fast := by rw [hcong]; exact sf0.not_fast
              unsent_ts_offer := by rw [hsend, hscold]; exact sf0.unsent_ts_offer }
        probe_sync := fun hf => by
          rw [hret, hpa]; exact hrd0.probe_sync (hft.mp hf)
        crossing_taken := by
          unfold CrossingTaken; intro hsr hp hc
          rw [hstate] at hsr
          change r1.send_cold.crossing ≠ conn.Crossing.Awaited at hc
          rw [hscold] at hc
          exact hrd0.crossing_taken hsr hp hc
        crossing_awaited := by
          unfold CrossingAwaited; intro hsr hp hc
          rw [hstate] at hsr
          change r1.send_cold.crossing = conn.Crossing.Awaited at hc
          rw [hscold] at hc
          exact hrd0.crossing_awaited hsr hp hc
        unsent_wnd :=
          TcpLayerTopRowReads.unsentWnd_of_same hrd0.unsent_wnd hstate hsend
            (congrArg (·.next) hrecv) (congrArg (·.edge) hrecv)
        unsent_crossing :=
          TcpLayerTopRowReads.unsentCrossing_of_same hrd0.unsent_crossing hstate hsend
            (congrArg (·.crossing) hscold)
        awaited_syns :=
          TcpLayerTopRowReads.awaitedSyns_of_same hrd0.awaited_syns hstate
            (congrArg (·.crossing) hscold) rfl
            (fun s => ⟨TcpLayerTopRowReads.peerSynIrs_of_same s.1 (congrArg (·.irs) hrecv) rfl,
              TcpLayerTopRowReads.ourSynIss_of_send s.2 hsend⟩)
        reopened_settled :=
          TcpLayerTopRowReads.reopenedSettled_of_same hrd0.reopened_settled hstate hftw
            (congrArg (·.crossing) hscold)
        fin_ack_owed := hfao hrd0.fin_ack_owed
        awaited_fresh :=
          TcpLayerTopRowReads.awaitedFresh_of_same hrd0.awaited_fresh hstate
            (congrArg (·.crossing) hscold) (congrArg (·.stamps) hag) hoffer hlastAck
            (congrArg (·.next) hrecv) (congrArg (·.irs) hrecv)
            (congrArg (·.ts_bytes) hscold) (congrArg (·.ts_bytes_at) hscold)
            hnow rfl (fun _ => rfl) rfl rfl
        synrecv_max :=
          TcpLayerTopRowReads.synRecvMaxLe_of_same hrd0.synrecv_max hstate
            (congrArg (·.iss) hsend) (congrArg (·.max) hsend)
        awaited_open := TcpLayerTopRowReads.awaitedOpen_of_same hrd0.awaited_open hstate
          (congrArg (·.crossing) hscold) (congrArg (·.scaling) hag)
          (congrArg (·.send_shift) hag) id
        awaited_quiet := TcpLayerTopRowReads.awaitedQuiet_of_same hrd0.awaited_quiet hstate
          (congrArg (·.crossing) hscold) rfl hecn_ece rfl
        syn_unseen := TcpLayerTopRowReads.synUnseen_of_same hrd0.syn_unseen hstate
          (congrArg (·.iss) hsend) (congrArg (·.una) hsend) (congrArg (·.probe_seen) hret)
        synack_head := TcpLayerTopRowReads.synackHead_of_log hrd0.synack_head hstate rfl rfl
        shift_off := TcpLayerTopRowReads.shiftOff_of_agreed hrd0.shift_off hstate hag
        recv_fin_state :=
          TcpLayerTopRowReads.recvFinState_of_same hrd0.recv_fin_state hstate (congrArg (·.fin) hrecv)
        fin_past_iss := TcpLayerTopRowReads.finPastIss_of_send hrd0.fin_past_iss hft.mp hsend
        closing_no_text :=
          TcpLayerTopRowReads.closingNoText_of_same hrd0.closing_no_text hstate
            (congrArg (·.una) hsend) (congrArg (·.iss) hsend) (congrArg (·.len) hbuf)
        synack_ack := TcpLayerTopRowReads.synAckAck_of_step hrd0.synack_ack hstate id
          (congrArg (·.max) hsend) (congrArg (·.iss) hsend) hackm (congrArg (·.una) hsend)
        seat_reads := TcpLayerTopRowReads.seatReads_of_same hrd0.seat_reads hstate
          (congrArg (·.max) hsend) (congrArg (·.iss) hsend) hred hisn
          (congrArg (·.first_handoff) hret) (fun _ _ _ h l => ⟨hhold h, l⟩)
        syn_recv_fresh :=
          TcpLayerTopRowReads.synRecvFresh_of_kept hrd0.syn_recv_fresh hstate hcong hag
            (congrArg (·.prev_loss_end) hscold) (congrArg (·.early_fin) hrcold)
        rto_armed := hrto hrd0.rto_armed
        syn_recv_lost := TcpLayerTopRowReads.synRecvLost_of_same hrd0.syn_recv_lost hstate
          (by rw [hcong]) (by rw [hcong]) (congrArg (·.next) hsend) (congrArg (·.iss) hsend)
          (congrArg (·.max) hsend) rfl rfl
        fw1_syn_cong := TcpLayerTopRowReads.fw1SynCong_of_kept hrd0.fw1_syn_cong hstate hcong
          (congrArg (·.send_mss) hag) (congrArg (·.prev_loss_end) hscold)
          (congrArg (·.una) hsend) (congrArg (·.iss) hsend) (congrArg (·.next) hsend) rfl rfl
        fast_una_le := TcpLayerTopRowReads.fastUnaLe_of_same hrd0.fast_una_le hstate hcong
          (congrArg (·.una) hsend) }
  · have hv : TcpLayerTopRowPath.rowIpVersion r1 = TcpLayerTopRowPath.rowIpVersion r0 := by
      unfold TcpLayerTopRowPath.rowIpVersion; rw [hends]
    have ho : TcpLayerTopRowPath.rowOptions r1 = TcpLayerTopRowPath.rowOptions r0 := by
      unfold TcpLayerTopRowPath.rowOptions; rw [hag]
    exact
      { path_sync := fun hf hntw rb k => by
          rw [hscold, hv]; rw [hstate] at hntw; exact hpath0.path_sync (hft.mp hf) hntw rb k
        mss_path := fun hf hntw hfar => by
          rw [hcong, ho, hscold]; rw [hstate] at hntw; rw [hscold] at hfar
          exact hpath0.mss_path (hft.mp hf) hntw hfar
        path_floor := fun hf hntw => by
          rw [hscold]; rw [hstate] at hntw; exact hpath0.path_floor (hft.mp hf) hntw }
  · exact hsack0.of_same_hist hft.mp (by rw [hsacked]) (fun _ => rfl) (congrArg (·.una) hsend)
      (Nat.le_of_eq (by rw [hsend])) (by rw [hsacked])

private theorem deferRow_cold_bit_local (m : U8) :
    ((m ||| conn.COLD_DEFERRED).val &&& conn.COLD_DEFERRED.val) ≠ 0 := by
  have hdef : conn.COLD_DEFERRED.val = 4 := by unfold conn.COLD_DEFERRED; decide
  rw [UScalar.val_or, hdef]
  intro h0
  have hb : ((m.val ||| 4) &&& 4).testBit 2 = (0 : Nat).testBit 2 := congrArg (·.testBit 2) h0
  rw [Nat.testBit_and, Nat.testBit_or, show (4 : Nat).testBit 2 = true from rfl,
    Bool.or_true, Bool.true_and] at hb
  cases hb

private theorem deferRow_cold_mask_sound_local {c : conn.Conn Bf Rn}
    (h : ColdMaskSound c) : ColdMaskSound (deferRow c) := by
  have hor_tx : ((c.cold_mask ||| conn.COLD_DEFERRED) &&& conn.COLD_TX) =
      (c.cold_mask &&& conn.COLD_TX) := by
    apply UScalar.eq_of_val_eq
    have h1 : (conn.COLD_DEFERRED.bv &&& conn.COLD_TX.bv) = 0#8 := by
      unfold conn.COLD_DEFERRED conn.COLD_TX; decide
    have hbv : ((c.cold_mask ||| conn.COLD_DEFERRED) &&& conn.COLD_TX).bv =
        (c.cold_mask &&& conn.COLD_TX).bv := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      have hi1 := congrArg (fun x : BitVec 8 => x[i]) h1
      simp only [UScalar.bv_and, UScalar.bv_or, BitVec.getElem_and, BitVec.getElem_or,
        BitVec.getElem_zero] at hi1 ⊢
      cases hm : c.cold_mask.bv[i] <;> cases hd : conn.COLD_DEFERRED.bv[i] <;>
        cases ht : conn.COLD_TX.bv[i] <;> simp [hm, hd, ht] at hi1 ⊢
    exact congrArg BitVec.toNat hbv
  have hor_rx : ((c.cold_mask ||| conn.COLD_DEFERRED) &&& conn.COLD_RX) =
      (c.cold_mask &&& conn.COLD_RX) := by
    apply UScalar.eq_of_val_eq
    have h1 : (conn.COLD_DEFERRED.bv &&& conn.COLD_RX.bv) = 0#8 := by
      unfold conn.COLD_DEFERRED conn.COLD_RX; decide
    have hbv : ((c.cold_mask ||| conn.COLD_DEFERRED) &&& conn.COLD_RX).bv =
        (c.cold_mask &&& conn.COLD_RX).bv := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      have hi1 := congrArg (fun x : BitVec 8 => x[i]) h1
      simp only [UScalar.bv_and, UScalar.bv_or, BitVec.getElem_and, BitVec.getElem_or,
        BitVec.getElem_zero] at hi1 ⊢
      cases hm : c.cold_mask.bv[i] <;> cases hd : conn.COLD_DEFERRED.bv[i] <;>
        cases hr : conn.COLD_RX.bv[i] <;> simp [hm, hd, hr] at hi1 ⊢
    exact congrArg BitVec.toNat hbv
  refine ⟨fun htx => ?_, fun hrx => ?_⟩
  · change ((c.cold_mask ||| conn.COLD_DEFERRED).val &&& conn.COLD_TX.val) ≠ 0
    rw [← UScalar.val_and, hor_tx, UScalar.val_and]; exact h.1 htx
  · change ((c.cold_mask ||| conn.COLD_DEFERRED).val &&& conn.COLD_RX.val) ≠ 0
    rw [← UScalar.val_and, hor_rx, UScalar.val_and]; exact h.2 hrx

private theorem or_deferred_rows_ne_zero_local (m : U8) : (m ||| DEFERRED_ROWS) ≠ 0#u8 := by
  intro h0
  have hbv0 : (m ||| DEFERRED_ROWS).bv = 0#8 := by rw [h0]; rfl
  have hi := congrArg (fun x : BitVec 8 => x[0]) hbv0
  have hd : DEFERRED_ROWS.bv[0] = true := by unfold DEFERRED_ROWS; decide
  simp [UScalar.bv_or, hd] at hi

private theorem or_deferred_rows_and_rows_ne_zero_local (m : U8) :
    ((m ||| DEFERRED_ROWS) &&& DEFERRED_ROWS) ≠ 0#u8 := by
  intro h0
  have hv : ((m ||| DEFERRED_ROWS) &&& DEFERRED_ROWS).val = 0 := congrArg UScalar.val h0
  rw [UScalar.val_and, UScalar.val_or] at hv
  have hr : DEFERRED_ROWS.val = 1 := by unfold DEFERRED_ROWS; decide
  rw [hr] at hv
  have hb : ((m.val ||| 1) &&& 1).testBit 0 = (0 : Nat).testBit 0 := congrArg (·.testBit 0) hv
  simp [Nat.testBit_and, Nat.testBit_or] at hb

private theorem or_deferred_rows_and_owed_eq_local (m : U8) :
    ((m ||| DEFERRED_ROWS) &&& DEFERRED_OWED) = (m &&& DEFERRED_OWED) := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.val_and, UScalar.val_or, UScalar.val_and]
  have hr : DEFERRED_ROWS.val = 1 := by unfold DEFERRED_ROWS; decide
  have ho : DEFERRED_OWED.val = 2 := by unfold DEFERRED_OWED; decide
  rw [hr, ho]
  apply Nat.eq_of_testBit_eq; intro k
  simp only [Nat.testBit_and, Nat.testBit_or]
  cases k with
  | zero => simp
  | succ k' =>
    have : (1 : Nat).testBit (k' + 1) = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [this]

private theorem deferred_mask_bits_or_rows_local (m : U8)
    (h : (m &&& ~~~(DEFERRED_ROWS ||| DEFERRED_OWED)) = 0#u8) :
    ((m ||| DEFERRED_ROWS) &&& ~~~(DEFERRED_ROWS ||| DEFERRED_OWED)) = 0#u8 := by
  apply UScalar.eq_of_val_eq
  have hm : (m &&& ~~~(DEFERRED_ROWS ||| DEFERRED_OWED)).bv = 0#8 := by rw [h]; rfl
  have hbv : ((m ||| DEFERRED_ROWS) &&& ~~~(DEFERRED_ROWS ||| DEFERRED_OWED)).bv = 0#8 := by
    apply BitVec.eq_of_getElem_eq
    intro i hi
    have hmi := congrArg (fun x : BitVec 8 => x[i]) hm
    simp only [UScalar.bv_and, UScalar.bv_not, UScalar.bv_or,
      BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_or, BitVec.getElem_zero] at hmi ⊢
    cases hm1 : m.bv[i] <;> cases hr1 : DEFERRED_ROWS.bv[i] <;>
      cases ho1 : DEFERRED_OWED.bv[i] <;> simp [hm1, hr1, ho1] at hmi ⊢
  exact congrArg BitVec.toNat hbv

private theorem rowMatches_first_arm_local
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (old : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm row inc)
    (empty : row.send.una = row.send.max)
    (notTw : row.state ≠ .TimeWait) (now probe deadline wake : U64)
    (kept : row.ecn.timer_hold = true → deadline.val = seq.FAR.val) :
    RowMatchesInc (bufLaw laws) (runsLaw laws) l nm { row with incarnation := { row.incarnation with
      retrans := { row.incarnation.retrans with
        una_since := now
        probe_since := probe
        r1_advised := false
        retransmissions := 0#u8
        first_handoff := .Deferred }
      timers := { row.incarnation.timers with retransmit := deadline, wake := wake } } } inc := by
  have noFlight : ¬ row.send.una.val < row.send.max.val := by rw [empty]; exact Nat.lt_irrefl _
  refine { old with
    ecn_sync := ?_
    retrans_sync := fun _ flight => (noFlight flight).elim
    retrans_timer_ge_lastSend := fun _ _ flight => (noFlight flight).elim
    tw_retransmit_clear := fun tw => (notTw tw).elim }
  intro tuple
  obtain ⟨ever, mark, req, echo, cwr, cwrBack, reduced, delayed, redOff, redLe⟩ := old.ecn_sync tuple
  refine ⟨ever, mark, req, echo, cwr, cwrBack, reduced, ?_, redOff, redLe⟩
  intro live
  dsimp only
  intro i x m read process ece eligible window c current below noTimer
  have held := (delayed live i x m read process ece eligible window c current below noTimer).1
  refine ⟨held, ?_⟩
  rw [kept held]
  exact min_le_right _ _

private theorem rmi_deferRow_local
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn Bf Rn} {inc : Inc Msg}
    (old : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm c inc) :
    RowMatchesInc (bufLaw laws) (runsLaw laws) l nm (deferRow c) inc :=
  TcpLayerTopFrame.rowMatchesInc_row_frame
    (fun f p _ => by cases p <;> simp [TcpLayerTopFrame.Part.Same, deferRow, TcpLayerUser.connSynTimestampOffer])
    old

/-- Witness-explicit `deferred_row_rel` preserving the caller's exact `cs` witness on
`l ++ [.deferred (effNow s now).val (slotRecordId at_ row)]`. -/
theorem deferred_row_with_reads {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (at_ : Usize) (row : conn.Conn Bf Rn)
    (hRel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l)
    (hdue : DueInv mem laws s cs l)
    (hp : s.prepared = Prepared.Row at_)
    (hslot : SlotSome mem s at_ row)
    (hlive : row.state ≠ .Closed)
    (preparedClock : (effNow s now).val ≤ row.now.val)
    (hdef_at : s.deferred_mask ≠ 0#u8 → s.deferred_at = effNow s now) :
    let ev : CallsEv Msg := .deferred (effNow s now).val (slotRecordId at_ row)
    ∃ s'' armed,
      (tcpTakes mem).LayerInst.deferred s now = ok s'' ∧
      output.Conn.arm_deferred_first mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row s.built.plan (effNow s now) = ok armed ∧
      SlotSome mem s'' at_ (deferRow armed) ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s''.rows =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows ∧
      (∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s''.rows j =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j) ∧
      s''.clock = effNow s now ∧
      TcpTopRel mem laws config key s'' (l ++ [ev]) h ∧
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog (l ++ [ev])) cs ∧
      RowsInv mem laws config key s'' cs (l ++ [ev]) ∧
      NotBeforeInv mem laws s'' cs (l ++ [ev]) ∧
      DueInv mem laws s'' cs (l ++ [ev]) ∧
      (tcpHostForm config.receive_bytes key).At ((tcpHostForm config.receive_bytes key).clock l now) [ev] ∧
      OnTime (tcpHostForm config.receive_bytes key) l [ev]
        ((tcpHostForm config.receive_bytes key).clock l now)
        ((tcpHostForm config.receive_bytes key).clock l now) := by
  dsimp only
  have hci := hRel.clock_inv
  have hq := hRel.host_queue
  obtain ⟨n, hn, _⟩ := hRows.count_ok
  obtain ⟨n_at, hcnt_at, hlt_at, hrow_at⟩ := hslot
  rw [hn] at hcnt_at
  obtain rfl := ok_inj hcnt_at
  have hat_lt : at_.val < n.val := hlt_at
  obtain ⟨armed, arm, armFields⟩ := TcpLayerTopTimersChosen.arm_deferred_first_fields
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row s.built.plan (effNow s now)
  obtain ⟨t', turn', hdef_eq, hcnt', hturn_lt, hread'⟩ :=
    TcpLayerTopTimersChosen.deferred_chosen_row mem laws.rows s now at_ row armed n hp hn hat_lt hrow_at arm
  have armListen (listen : row.state = .Listen) : armed = row := by
    have returned := arm
    rw [TcpLayerTopTimersChosen.arm_deferred_first_spec] at returned
    simp only [TcpLayerTopTimersChosen.canArmDeferredFirst, listen, Bool.and_false, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte] at returned
    exact (ok_inj returned).symm
  have armTw (tw : row.state = .TimeWait) : armed = row := by
    have returned := arm
    rw [TcpLayerTopTimersChosen.arm_deferred_first_spec] at returned
    simp only [TcpLayerTopTimersChosen.canArmDeferredFirst, tw, Bool.and_false, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte] at returned
    exact (ok_inj returned).symm
  let marked := deferRow armed
  have frame : marked = { (deferRow row) with
      incarnation.retrans := armed.incarnation.retrans, incarnation.timers := armed.incarnation.timers } := by
    rcases armFields with rfl | ⟨_, _, _, _, rfl, _, _⟩ <;> rfl
  have advice : armed.incarnation.retrans.negative_advice_owed = row.incarnation.retrans.negative_advice_owed := by
    rcases armFields with rfl | ⟨_, _, _, _, rfl, _, _⟩ <;> rfl
  have synR2 : armed.incarnation.retrans.r2_syn_ms = row.incarnation.retrans.r2_syn_ms := by
    rcases armFields with rfl | ⟨_, _, _, _, rfl, _, _⟩ <;> rfl
  have persist : armed.incarnation.timers.persist = row.incarnation.timers.persist := by
    rcases armFields with rfl | ⟨_, _, _, _, rfl, _, _⟩ <;> rfl
  have timeWait : armed.incarnation.timers.time_wait = row.incarnation.timers.time_wait := by
    rcases armFields with rfl | ⟨_, _, _, _, rfl, _, _⟩ <;> rfl
  have idle : armed.incarnation.timers.idle = row.incarnation.timers.idle := by
    rcases armFields with rfl | ⟨_, _, _, _, rfl, _, _⟩ <;> rfl
  have ack : armed.incarnation.timers.ack = row.incarnation.timers.ack := by
    rcases armFields with rfl | ⟨_, _, _, _, rfl, _, _⟩ <;> rfl
  have markedMatch {inc : Inc Msg} (log : List (CallsEv Msg)) (nm : Nat)
      (old : RowMatchesInc (bufLaw laws) (runsLaw laws) log nm row inc) :
      RowMatchesInc (bufLaw laws) (runsLaw laws) log nm marked inc := by
    have matched : RowMatchesInc (bufLaw laws) (runsLaw laws) log nm armed inc := by
      rcases armFields with rfl | ⟨empty, stopped, deadline, wake, rfl, clock, _⟩
      · exact old
      · by_cases tw : row.state = .TimeWait
        · rw [armTw tw]; exact old
        · apply rowMatches_first_arm_local old empty tw _ _ deadline wake
          intro held
          simpa only [held, ↓reduceIte, stopped] using clock
    exact rmi_deferRow_local matched
  let s1 := stepped s now
  let s'' : Tcp M Bf Rn Rw Ow :=
    { s1 with
      rows := t', turn := turn', prepared := Prepared.Nothing,
      deferred_mask := s.deferred_mask ||| DEFERRED_ROWS,
      deferred_at := effNow s now }
  let nm := slotRecordId at_ row
  let ev : CallsEv Msg := .deferred (effNow s now).val nm
  have hs1_clk : s1.clock = effNow s now := stepped_clock s now
  have hclk_le : s.clock.val ≤ (effNow s now).val := by rw [effNow_val]; exact Nat.le_max_right _ _
  have hsame : toHostLog (l ++ [ev]) = toHostLog l := by rw [toHostLog_append]; simp [toHostLog, ev]
  have hnd : NonDecreasing (l ++ [ev]) :=
    TcpLayerTopTimersReset.nonDecreasing_append_singleton hci.non_decreasing
      (fun e he ta hta => le_trans (TcpLayerTopTimersReset.calls_time_le_clock hci e he ta hta) hclk_le) rfl
  obtain ⟨ost, host, host_rest⟩ := hq.owed_match
  have host' : owedState (l ++ [ev]) = some ost := by
    unfold owedState at host ⊢; rw [owedFrom_append, host]; rfl
  obtain ⟨prs, hprs, hprs_rest⟩ := hq.pending_reports_match
  have hprs' : pendingReports (l ++ [ev]) = some prs := by
    unfold pendingReports at hprs ⊢; rw [pendingReportsFrom_append, hprs]; rfl
  have hKept' : Kept (tcpHostForm config.receive_bytes key) tcpReading (l ++ [ev]) h :=
    TcpLayerTopTimersReset.kept_append_same_host_silent hRel.kept (by simp [toHostLog, ev]) rfl rfl rfl rfl
      ⟨ost, host'⟩ ⟨prs, hprs'⟩ hnd
  have hslot_iff : ∀ j r', SlotSome mem s'' j r' ↔
      (j = at_ ∧ r' = marked) ∨ (j ≠ at_ ∧ SlotSome mem s j r') := by
    intro j r'
    unfold SlotSome
    constructor
    · rintro ⟨n', hn', hjlt, hr'⟩
      change mem.fictionet_corelayerRowsSelf_RowsConnInst.count t' = ok n' at hn'
      rw [hcnt'] at hn'; obtain rfl := ok_inj hn'
      change mem.fictionet_corelayerRowsSelf_RowsConnInst.row t' j = ok (some r') at hr'
      rw [hread' j] at hr'
      by_cases hj : j = at_
      · subst hj; simp only [↓reduceIte] at hr'
        exact Or.inl ⟨rfl, (Option.some.inj (ok_inj hr')).symm⟩
      · simp only [hj, ↓reduceIte] at hr'
        exact Or.inr ⟨hj, n, hn, hjlt, hr'⟩
    · rintro (⟨rfl, rfl⟩ | ⟨hne, n', hn', hjlt, hr'⟩)
      · refine ⟨n, hcnt', hat_lt, ?_⟩
        change mem.fictionet_corelayerRowsSelf_RowsConnInst.row t' j = ok (some marked)
        rw [hread' j]; simp [marked]
      · rw [hn] at hn'; obtain rfl := ok_inj hn'
        refine ⟨n, hcnt', hjlt, ?_⟩
        change mem.fictionet_corelayerRowsSelf_RowsConnInst.row t' j = ok (some r')
        rw [hread' j]; simp [hne, hr']
  have hslot_back : ∀ j r', SlotSome mem s'' j r' →
      ∃ r0, SlotSome mem s j r0 ∧ (r0 = r' ∨ (j = at_ ∧ r0 = row ∧ r' = marked)) := by
    intro j r' hs
    rcases (hslot_iff j r').1 hs with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
    · exact ⟨row, ⟨n, hn, hat_lt, hrow_at⟩, Or.inr ⟨rfl, rfl, rfl⟩⟩
    · exact ⟨r', hs0, Or.inl rfl⟩
  have lookupFields {j : Usize} {original current : conn.Conn Bf Rn}
      (relation : original = current ∨ (j = at_ ∧ original = row ∧ current = marked)) :
      current.state = original.state ∧ current.ends = original.ends ∧ current.bound = original.bound := by
    rcases relation with same | ⟨_, source, target⟩
    · subst current; exact ⟨rfl, rfl, rfl⟩
    · subst original current; rw [frame]; exact ⟨rfl, rfl, rfl⟩
  have selectedAt (j : Usize) (r0 : conn.Conn Bf Rn)
      (slot : SlotSome mem s j r0) (selected : j = at_) : r0 = row := by
    subst j; obtain ⟨_, _, _, read⟩ := slot
    exact Option.some.inj (ok_inj (read.symm.trans hrow_at))
  have hslot_fwd : ∀ j r0, SlotSome mem s j r0 →
      SlotSome mem s'' j (if j = at_ then marked else r0) := by
    intro j r0 hs0
    by_cases hj : j = at_
    · subst hj; obtain ⟨_, _, _, hr0⟩ := hs0
      have hreq : r0 = row := Option.some.inj (ok_inj (hr0.symm.trans hrow_at))
      subst hreq; simp only [↓reduceIte]; exact (hslot_iff j marked).2 (Or.inl ⟨rfl, rfl⟩)
    · simp only [hj, ↓reduceIte]; exact (hslot_iff j r0).2 (Or.inr ⟨hj, hs0⟩)
  have hClk' : ClockInv mem laws config.receive_bytes key s'' (l ++ [ev]) :=
    { key_eq := by change s1.key = key; unfold s1 stepped; split <;> exact hci.key_eq
      non_decreasing := hnd
      clock_eq := by
        change s1.clock.val = (tcpHostForm config.receive_bytes key).latest (l ++ [ev])
        rw [hs1_clk, TcpLayerTopTimersReset.latest_append,
          TcpLayerTopTimersReset.latest_singleton _ _ (effNow s now).val rfl, ← hci.clock_eq]
        omega
      host_time_le := fun e he ta hta => by
        rw [hsame] at he; change ta ≤ s1.clock.val; rw [hs1_clk]
        exact le_trans (hci.host_time_le e he ta hta) hclk_le
      owed_cap_pos := by change 0 < ((owedLaw laws).view s1.owed).length; unfold s1 stepped; split <;> exact hci.owed_cap_pos
      owed_cap_ok := by change ((owedLaw laws).view s1.owed).length ≤ _; unfold s1 stepped; split <;> exact hci.owed_cap_ok
      owed_len_le := by change s1.owed_len.val ≤ ((owedLaw laws).view s1.owed).length; unfold s1 stepped; split <;> exact hci.owed_len_le
      owed_start_lt := by change s1.owed_start.val < ((owedLaw laws).view s1.owed).length; unfold s1 stepped; split <;> exact hci.owed_start_lt
      turn_bound := fun n' hn' _ => by
        change mem.fictionet_corelayerRowsSelf_RowsConnInst.count t' = ok n' at hn'
        rw [hcnt'] at hn'; obtain rfl := ok_inj hn'; exact hturn_lt
      deferred_clock := fun _ => by change (effNow s now).val ≤ s1.clock.val; rw [hs1_clk]
      row_now_le := fun j r' hs => by
        obtain ⟨r0, hs0, hrel0⟩ := hslot_back j r' hs
        change r'.now.val ≤ s1.clock.val; rw [hs1_clk]
        rcases hrel0 with rfl | ⟨_, rfl, rfl⟩ <;>
          simpa only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers] using le_trans (hci.row_now_le j r0 hs0) hclk_le
      row_ecn_hold_clock := fun j r' hs => by
        obtain ⟨r0, hs0, hrel0⟩ := hslot_back j r' hs
        change EcnHoldClock r' s1.clock
        rw [hs1_clk]
        rcases hrel0 with rfl | ⟨_, rfl, rfl⟩
        · exact (hci.row_ecn_hold_clock j r0 hs0).clock_mono hclk_le
        · have prior := hci.row_ecn_hold_clock j r0 hs0
          rcases armFields with same | ⟨_, _, deadline, _, shape, deadlineValue, _⟩
          · unfold marked
            rw [same]
            exact prior.of_frame rfl id rfl hclk_le
          · unfold marked
            rw [shape]
            intro four live held far
            change r0.ecn.timer_hold = true at held
            change deadline = seq.FAR at far
            have sameTimer : deadline = r0.timers.retransmit := by
              apply UScalar.eq_of_val_eq
              simpa only [held, ↓reduceIte] using deadlineValue
            exact (prior four live held (sameTimer.symm.trans far)).trans hclk_le }
  have hs1_ol : s1.owed_len = s.owed_len := by unfold s1 stepped; split <;> rfl
  have hs1_os : s1.owed_start = s.owed_start := by unfold s1 stepped; split <;> rfl
  have hs1_ow : s1.owed = s.owed := by unfold s1 stepped; split <;> rfl
  have hs1_ro : s1.reports_owed = s.reports_owed := by unfold s1 stepped; split <;> rfl
  have hs1_ao : s1.advice_owed = s.advice_owed := by unfold s1 stepped; split <;> rfl
  have hQ' : HostQueueInv mem laws s'' (l ++ [ev]) :=
    { owed_match := by
        obtain ⟨h1, h2, h3, h4, h5⟩ := host_rest
        refine ⟨ost, host', by change ost.replies.length = s1.owed_len.val; rw [hs1_ol]; exact h1,
          fun k hk => by
            change k < s1.owed_len.val at hk; rw [hs1_ol] at hk
            change ∃ item entry, ((owedLaw laws).view s1.owed).val[(s1.owed_start.val + k) % ((owedLaw laws).view s1.owed).length]? = _ ∧ _
            rw [hs1_ow, hs1_os]; exact h2 k hk,
          h3,
          fun nm' entry hmem => by
            obtain ⟨j, r0, ends, sq, tos, hop, ts_p, ts_v, ts_e, hs0, hid, hrs, hm⟩ := h4 nm' entry hmem
            refine ⟨j, if j = at_ then marked else r0, ends, sq, tos, hop, ts_p, ts_v, ts_e,
              hslot_fwd j r0 hs0, ?_, ?_, hm⟩
            · split
              · rename_i hit; cases selectedAt j r0 hs0 hit
                simpa only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId] using hid
              · exact hid
            · split
              · rename_i hit; cases selectedAt j r0 hs0 hit
                simpa only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers] using hrs
              · exact hrs,
          fun j r' ends sq tos hop ts_p ts_v ts_e hs' hrs => by
            obtain ⟨r0, hs0, hrel0⟩ := hslot_back j r' hs'
            rcases hrel0 with rfl | ⟨_, rfl, rfl⟩
            · exact h5 j r0 ends sq tos hop ts_p ts_v ts_e hs0 hrs
            · simpa only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId] using
                h5 j r0 ends sq tos hop ts_p ts_v ts_e hs0 (by simpa only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers] using hrs)⟩
      deferred_rows_sync := fun _ => or_deferred_rows_and_rows_ne_zero_local s.deferred_mask
      deferred_row_logged := fun j r' hs' hst hbit => by
        rcases (hslot_iff j r').1 hs' with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
        · simpa only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId, s'', ev, nm] using
            List.mem_append_right l (List.mem_singleton_self ev)
        · have h1 := hq.deferred_rows_sync ⟨j, r', hs0, hst, hbit⟩
          have hdm_ne : s.deferred_mask ≠ 0#u8 := fun h0 => by
            apply h1; rw [h0]; apply UScalar.eq_of_val_eq; rw [UScalar.val_and]; simp
          have hlog := hq.deferred_row_logged j r' hs0 hst hbit
          rw [hdef_at hdm_ne] at hlog
          exact List.mem_append_left _ hlog
      deferred_owed_imp := fun hne => by
        change ((s.deferred_mask ||| DEFERRED_ROWS) &&& DEFERRED_OWED) ≠ 0#u8 at hne
        rw [or_deferred_rows_and_owed_eq_local] at hne
        change 0 < s1.owed_len.val; rw [hs1_ol]
        exact hq.deferred_owed_imp hne
      deferred_mask_bits := deferred_mask_bits_or_rows_local s.deferred_mask hq.deferred_mask_bits
      deferred_at_far := fun h0 => absurd h0 (or_deferred_rows_ne_zero_local s.deferred_mask)
      reports_owed_sound := fun hr j r' hs' => by
        change s1.reports_owed = false at hr; rw [hs1_ro] at hr
        obtain ⟨r0, hs0, hrel0⟩ := hslot_back j r' hs'
        rcases hrel0 with rfl | ⟨_, rfl, rfl⟩ <;>
          simpa only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId, advice, synR2, persist, timeWait, idle, ack] using hq.reports_owed_sound hr j r0 hs0
      advice_owed_sound := fun ha j r' hs' => by
        change s1.advice_owed = false at ha; rw [hs1_ao] at ha
        obtain ⟨r0, hs0, hrel0⟩ := hslot_back j r' hs'
        rcases hrel0 with rfl | ⟨_, rfl, rfl⟩ <;>
          simpa only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId, advice, synR2, persist, timeWait, idle, ack] using hq.advice_owed_sound ha j r0 hs0
      pending_reports_match := by
        obtain ⟨hndp, hp2, hp3⟩ := hprs_rest
        refine ⟨prs, hprs', hndp, fun j r' hs' => by
            obtain ⟨r0, hs0, hrel0⟩ := hslot_back j r' hs'
            rcases hrel0 with rfl | ⟨_, rfl, rfl⟩ <;>
              simpa only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId, advice, synR2, persist, timeWait, idle, ack, rowPendingReports] using hp2 j r0 hs0,
          fun nm' r => by
            rw [hp3 nm' r]
            constructor
            · rintro ⟨j, r0, hs0, hid, hr⟩
              refine ⟨j, if j = at_ then marked else r0, hslot_fwd j r0 hs0, ?_, ?_⟩
              · split
                · rename_i hit; cases selectedAt j r0 hs0 hit
                  simpa only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId] using hid
                · exact hid
              · split
                · rename_i hit; cases selectedAt j r0 hs0 hit
                  simpa only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, rowPendingReports] using hr
                · exact hr
            · rintro ⟨j, r', hs', hid, hr⟩
              obtain ⟨r0, hs0, hrel0⟩ := hslot_back j r' hs'
              rcases hrel0 with rfl | ⟨_, rfl, rfl⟩
              · exact ⟨j, r0, hs0, hid, hr⟩
              · exact ⟨j, r0, hs0, by simpa only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId] using hid,
                  by simpa only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, rowPendingReports] using hr⟩⟩ }
  have hR' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ [ev])) cs := by rw [hsame]; exact hR
  have hact_back : ∀ j r' inc, ActiveRowInc mem laws s'' cs (l ++ [ev]) j r' inc →
      ∃ r0, ActiveRowInc mem laws s cs l j r0 inc ∧
        (r0 = r' ∨ (j = at_ ∧ r0 = row ∧ r' = marked)) := by
    intro j r' inc ⟨hs', hst, hlast, hm⟩
    obtain ⟨r0, hs0, hrel0⟩ := hslot_back j r' hs'
    rcases hrel0 with rfl | ⟨rfl, rfl, rfl⟩
    · exact ⟨r0, ⟨hs0, hst, hlast, rmi_same_host_local _ _ hsame.symm hm⟩, Or.inl rfl⟩
    · have live : r0.state ≠ .Closed := by simpa only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers] using hst
      have last : (cs (slotRecordId j r0)).getLast? = some inc := by
        simpa only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId] using hlast
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, listening, tuple⟩ := hRows.slot_wf j r0 hs0
      have oldMatch : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId j r0) r0 inc := by
        by_cases isListen : r0.state = .Listen
        · obtain ⟨_, oldInc, oldLast, read, _⟩ := listening isListen
          rw [last] at oldLast; obtain rfl := Option.some.inj oldLast; exact read
        · have isTuple : HasFourTuple r0.state := by
            cases state : r0.state <;> simp [HasFourTuple, state] at live isListen ⊢
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
            oldInc, oldLast, read, _⟩ := tuple isTuple
          rw [last] at oldLast; obtain rfl := Option.some.inj oldLast; exact read
      exact ⟨r0, ⟨hs0, live, last, oldMatch⟩, Or.inr ⟨rfl, rfl, rfl⟩⟩
  have hRows' : RowsInv mem laws config key s'' cs (l ++ [ev]) :=
    { count_ok := by obtain ⟨n0, hn0, hcfg⟩ := hRows.count_ok; rw [hn] at hn0; obtain rfl := ok_inj hn0; exact ⟨n, hcnt', hcfg⟩
      gen_mono := fun j r' g hs' hg => by
        rw [hsame] at hg
        obtain ⟨r0, hs0, hrel0⟩ := hslot_back j r' hs'
        rcases hrel0 with rfl | ⟨_, rfl, rfl⟩ <;>
          simpa only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId, advice, synR2, persist, timeWait, idle, ack] using hRows.gen_mono j r0 g hs0 hg
      cold_mask_sound := fun j r' hs' => by
        obtain ⟨r0, hs0, hrel0⟩ := hslot_back j r' hs'
        rcases hrel0 with rfl | ⟨_, rfl, rfl⟩
        · exact hRows.cold_mask_sound j r0 hs0
        · apply deferRow_cold_mask_sound_local
          have old := hRows.cold_mask_sound j r0 hs0
          rcases armFields with rfl | ⟨_, _, _, _, rfl, _, _⟩
          · exact old
          · refine ⟨old.1, fun active => old.2 ?_⟩
            simp only [coldRx, Bool.or_eq_true, Bool.false_eq_true] at active ⊢
            clear * - active; tauto
      live_no_reset := fun j r' hs' hne => by
        obtain ⟨r0, hs0, hrel0⟩ := hslot_back j r' hs'
        rcases hrel0 with rfl | ⟨_, rfl, rfl⟩
        · exact hRows.live_no_reset j r0 hs0 hne
        · simp only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId, advice, synR2, persist, timeWait, idle, ack] at hne ⊢
          exact hRows.live_no_reset j r0 hs0 hne
      live_no_close_report := fun j r' hs' hne => by
        obtain ⟨r0, hs0, hrel0⟩ := hslot_back j r' hs'
        rcases hrel0 with rfl | ⟨_, rfl, rfl⟩
        · exact hRows.live_no_close_report j r0 hs0 hne
        · simp only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId, advice, synR2, persist, timeWait, idle, ack] at hne ⊢
          exact hRows.live_no_close_report j r0 hs0 hne
      est_fin_none := fun j r' hs' => by
        obtain ⟨r0, hs0, hrel0⟩ := hslot_back j r' hs'
        rcases hrel0 with rfl | ⟨_, rfl, rfl⟩ <;>
          simpa only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId, advice, synR2, persist, timeWait, idle, ack] using hRows.est_fin_none j r0 hs0
      est_recv_fin := fun j r' hs' => by
        obtain ⟨r0, hs0, hrel0⟩ := hslot_back j r' hs'
        rcases hrel0 with rfl | ⟨_, rfl, rfl⟩ <;>
          simpa only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId, advice, synR2, persist, timeWait, idle, ack] using hRows.est_recv_fin j r0 hs0
      rx_shift_eq := fun j r' hs' => by
        obtain ⟨r0, hs0, hrel0⟩ := hslot_back j r' hs'
        rcases hrel0 with rfl | ⟨_, rfl, rfl⟩ <;>
          simpa only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId, advice, synR2, persist, timeWait, idle, ack] using hRows.rx_shift_eq j r0 hs0
      retrans_limits_wf := fun j r' hs' => by
        obtain ⟨r0, hs0, hrel0⟩ := hslot_back j r' hs'
        rcases hrel0 with rfl | ⟨_, rfl, rfl⟩ <;>
          simpa only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId, advice, synR2, persist, timeWait, idle, ack] using hRows.retrans_limits_wf j r0 hs0
      syn_una_iss_sync := fun j r' hs' hft => by
        obtain ⟨r0, hs0, hrel0⟩ := hslot_back j r' hs'
        rcases hrel0 with rfl | ⟨_, rfl, rfl⟩
        · exact hRows.syn_una_iss_sync j r0 hs0 hft
        · simp only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId, advice, synR2, persist, timeWait, idle, ack] at hft ⊢
          exact hRows.syn_una_iss_sync j r0 hs0 hft
      ts_offset_sync := fun j r' hs' hft => by
        obtain ⟨r0, hs0, hrel0⟩ := hslot_back j r' hs'
        rcases hrel0 with rfl | ⟨_, rfl, rfl⟩
        · exact hRows.ts_offset_sync j r0 hs0 hft
        · simp only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId, advice, synR2, persist, timeWait, idle, ack] at hft ⊢
          exact hRows.ts_offset_sync j r0 hs0 hft
      receive_shift_sync := fun j r' hs' hft => by
        obtain ⟨r0, hs0, hrel0⟩ := hslot_back j r' hs'
        rcases hrel0 with rfl | ⟨_, rfl, rfl⟩
        · exact hRows.receive_shift_sync j r0 hs0 hft
        · simp only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId, advice, synR2, persist, timeWait, idle, ack] at hft ⊢
          exact hRows.receive_shift_sync j r0 hs0 hft
      pre_sync_clean := fun j r' hs' => by
        obtain ⟨r0, hs0, hrel0⟩ := hslot_back j r' hs'
        rcases hrel0 with rfl | ⟨_, rfl, rfl⟩ <;>
          simpa only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId, advice, synR2, persist, timeWait, idle, ack] using hRows.pre_sync_clean j r0 hs0
      send_max_le_buf := fun j r' hs' hft => by
        obtain ⟨r0, hs0, hrel0⟩ := hslot_back j r' hs'
        rcases hrel0 with rfl | ⟨_, rfl, rfl⟩
        · exact hRows.send_max_le_buf j r0 hs0 hft
        · simp only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId, advice, synR2, persist, timeWait, idle, ack] at hft ⊢
          exact hRows.send_max_le_buf j r0 hs0 hft
      reopen_no_syn_data := fun nm' hnm' => by rw [hsame] at hnm'; exact hRows.reopen_no_syn_data nm' hnm'
      listen_start_clean := fun nm' hnm' => by rw [hsame] at hnm'; exact hRows.listen_start_clean nm' hnm'
      all_syns_ws := fun nm' hnm' => by rw [hsame] at hnm'; exact hRows.all_syns_ws nm' hnm'
      slot_wf := fun j r' hs' => by
        obtain ⟨r0, hs0, hrel0⟩ := hslot_back j r' hs'
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hcl, hli, hft⟩ := hRows.slot_wf j r0 hs0
        rcases hrel0 with rfl | ⟨_, rfl, rfl⟩
        · refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hcl, fun hl => ?_, fun hf => ?_⟩
          · obtain ⟨a, inc, b, hm, c⟩ := hli hl; exact ⟨a, inc, b, rmi_same_host_local _ _ hsame hm, c⟩
          · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
              a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, inc, b, hm, c⟩ := hft hf
            exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
              a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, inc, b,
              rmi_same_host_local _ _ hsame hm, c⟩
        · simp only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId]
          refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
            fun hc => absurd hc hlive, fun hl => ?_, fun hf => ?_⟩
          · obtain ⟨a, inc, b, hm, c⟩ := hli hl
            refine ⟨by rw [armListen hl]; exact a, inc, b, ?_, c⟩
            simpa only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId] using
              markedMatch _ _ (rmi_same_host_local _ _ hsame hm)
          · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
              a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, inc, b, hm, c⟩ := hft hf
            have unaClock : armed.retrans.una_since.val ≤ r0.now.val := by
              rcases armFields with rfl | ⟨_, _, _, _, rfl, _, _⟩
              · exact a22
              · exact preparedClock
            have probeClock : armed.retrans.probe_since = seq.FAR ∨
                armed.retrans.probe_since.val ≤ r0.now.val := by
              rcases armFields with rfl | ⟨_, _, _, _, rfl, _, _⟩
              · exact a29
              · dsimp only; split
                · split
                  · exact Or.inr preparedClock
                  · exact a29
                · exact a29
            exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
              a19, a20, a21, unaClock, a23, a24, a25, a26, a27, a28, probeClock, inc, b, by
                simpa only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId] using
                  markedMatch _ _ (rmi_same_host_local _ _ hsame hm), c⟩
      closed_inc_ended := fun nm' hnm' inc hinc hno => by
        rw [hsame] at hnm'
        obtain ⟨he1, he2, he3⟩ := hRows.closed_inc_ended nm' hnm' inc hinc (fun ⟨j, r0, hs0, hst, hid, hm⟩ => by
          apply hno
          refine ⟨j, if j = at_ then marked else r0, hslot_fwd j r0 hs0, ?_, ?_, ?_⟩
          · split
            · rename_i hit; cases selectedAt j r0 hs0 hit
              simpa only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers] using hst
            · exact hst
          · split
            · rename_i hit; cases selectedAt j r0 hs0 hit
              simpa only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId] using hid
            · exact hid
          · split
            · rename_i hit; cases selectedAt j r0 hs0 hit
              exact markedMatch _ _ (rmi_same_host_local _ _ hsame hm)
            · exact rmi_same_host_local _ _ hsame hm)
        exact ⟨he1, he2, fun hrec' =>
          let ⟨ha, hf⟩ := he3 (TcpLayerTopTimersReset.recoverable_back_of_own ⟨rfl, rfl⟩ rfl
            (by rw [← hci.clock_eq]; exact hclk_le) hrec')
          ⟨TcpLayerTopRecoverable.ackDeadlinesOkCalls_append_right ha,
           TcpLayerTopRecoverable.finishedAckOkCalls_append_right hf⟩⟩
      unique_tcb := fun i j r1 r2 hij hs1 hs2 hf1 hf2 => by
        obtain ⟨r10, hs10, hr1⟩ := hslot_back i r1 hs1
        obtain ⟨r20, hs20, hr2⟩ := hslot_back j r2 hs2
        obtain ⟨state1, ends1, _⟩ := lookupFields hr1
        obtain ⟨state2, ends2, _⟩ := lookupFields hr2
        rw [state1] at hf1; rw [state2] at hf2; rw [ends1, ends2]
        exact hRows.unique_tcb i j r10 r20 hij hs10 hs20 hf1 hf2
      unique_listen := fun i j r1 r2 hij hs1 hs2 hl1 hl2 hp' => by
        obtain ⟨r10, hs10, hr1⟩ := hslot_back i r1 hs1
        obtain ⟨r20, hs20, hr2⟩ := hslot_back j r2 hs2
        obtain ⟨state1, ends1, bound1⟩ := lookupFields hr1
        obtain ⟨state2, ends2, bound2⟩ := lookupFields hr2
        rw [state1] at hl1; rw [state2] at hl2; rw [ends1, ends2] at hp'; rw [bound1, bound2]
        exact hRows.unique_listen i j r10 r20 hij hs10 hs20 hl1 hl2 hp'
      reopen_saved_sync := fun j r' inc ha htw => by
        obtain ⟨r0, ha0, hr0⟩ := hact_back j r' inc ha
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩
        · exact hRows.reopen_saved_sync j r0 inc ha0 htw
        · simp only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId, advice, synR2, persist, timeWait, idle, ack] at htw ⊢
          exact hRows.reopen_saved_sync j r0 inc ha0 htw }
  have hnb' : NotBeforeInv mem laws s'' cs (l ++ [ev]) :=
    { rto_floor := fun j r' inc ha hne => by
        obtain ⟨r0, ha0, hr0⟩ := hact_back j r' inc ha
        rcases hr0 with rfl | ⟨rfl, rfl, rfl⟩
        · exact hnb.rto_floor j r0 inc ha0 hne
        · rcases armFields with same | ⟨_, oldTimer, deadline, _, shape, when, _⟩
          · simpa only [marked, same, deferRow] using
              hnb.rto_floor j r0 inc ha0 (by simpa only [marked, same, deferRow] using hne)
          · rw [frame]
            refine ⟨(effNow s now).val, preparedClock, ?_⟩
            have notListen : r0.state ≠ .Listen := fun listen =>
              hne (by simpa only [marked, armListen listen, deferRow] using oldTimer)
            have isTuple : HasFourTuple r0.state := by
              cases state : r0.state <;> simp [HasFourTuple, state] at hlive notListen ⊢
            obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, tuple⟩ := hRows.slot_wf j r0 ha0.1
            obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, minimum, _⟩ := tuple isTuple
            have bound : min ((effNow s now).val + r0.rtt.rto.val) seq.FAR.val ≤ deadline.val := by
              rw [when]
              split
              · rw [oldTimer]
                exact min_le_right _ _
              · exact le_rfl
            simpa only [shape, deferRow, max_eq_right minimum] using bound
      persist_floor := fun j r' inc ha hne => by
        obtain ⟨r0, ha0, hr0⟩ := hact_back j r' inc ha
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩
        · exact hnb.persist_floor j r0 inc ha0 hne
        · simp only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId, advice, synR2, persist, timeWait, idle, ack] at hne ⊢
          exact hnb.persist_floor j r0 inc ha0 hne
      persist_at_una := fun j r' inc ha => by
        obtain ⟨r0, ha0, hr0⟩ := hact_back j r' inc ha
        have wake := (hnb.persist_at_una j r0 inc ha0).clock_mono (after := s1.clock)
          (by rw [hs1_clk]; exact hclk_le)
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩ <;>
          simpa only [PersistWake, frame, deferRow, conn.Conn.retrans, conn.Conn.timers, persist] using wake
      time_wait_exact := fun j r' inc ha htw => by
        obtain ⟨r0, ha0, hr0⟩ := hact_back j r' inc ha
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩
        · exact hnb.time_wait_exact j r0 inc ha0 htw
        · simp only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId, advice, synR2, persist, timeWait, idle, ack] at htw ⊢
          exact hnb.time_wait_exact j r0 inc ha0 htw
      time_wait_only := fun j r' hs' hne => by
        obtain ⟨r0, hs0, hr0⟩ := hslot_back j r' hs'
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩
        · exact hnb.time_wait_only j r0 hs0 hne
        · simp only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId, advice, synR2, persist, timeWait, idle, ack] at hne ⊢
          exact hnb.time_wait_only j r0 hs0 hne
      user_timeout_valid := fun j r' hs' hcl => by
        obtain ⟨r0, hs0, hr0⟩ := hslot_back j r' hs'
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩
        · exact hnb.user_timeout_valid j r0 hs0 hcl
        · simp only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId, advice, synR2, persist, timeWait, idle, ack] at hcl ⊢
          exact hnb.user_timeout_valid j r0 hs0 hcl
      idle_positive_and_eligible := fun j r' hs' hne => by
        obtain ⟨r0, hs0, hr0⟩ := hslot_back j r' hs'
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩
        · exact hnb.idle_positive_and_eligible j r0 hs0 hne
        · simp only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId, advice, synR2, persist, timeWait, idle, ack] at hne ⊢
          exact hnb.idle_positive_and_eligible j r0 hs0 hne
      idle_deadlines_exact := fun j r' hs' => by
        obtain ⟨r0, hs0, hr0⟩ := hslot_back j r' hs'
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩ <;>
          simpa only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, idle, keepAliveDeadline, userTimeoutDeadline] using hnb.idle_deadlines_exact j r0 hs0
      rtt_min_floor := fun j r' hs' => by
        obtain ⟨r0, hs0, hr0⟩ := hslot_back j r' hs'
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩ <;>
          simpa only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId, advice, synR2, persist, timeWait, idle, ack] using hnb.rtt_min_floor j r0 hs0
      timers_wake_eq := fun j r' hs' => by
        obtain ⟨r0, hs0, hr0⟩ := hslot_back j r' hs'
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩
        · exact hnb.timers_wake_eq j r0 hs0
        · rcases armFields with same | ⟨_, _, _, _, shape, _, settled⟩
          · simpa only [marked, same, deferRow] using hnb.timers_wake_eq j r0 hs0
          · simpa only [frame, shape, deferRow] using settled }
  have hready_defer : ∀ r0 : conn.Conn Bf Rn, RowReadyOrDeferred (deferRow r0) := fun r0 =>
    Or.inr (deferRow_cold_bit_local r0.cold_mask)
  have hdue' : DueInv mem laws s'' cs (l ++ [ev]) :=
    { owed_conn_replies := fun j r' inc ha hne => by
        obtain ⟨r0, ha0, hr0⟩ := hact_back j r' inc ha
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩
        · exact hdue.owed_conn_replies j r0 inc ha0 hne
        · exact hready_defer armed
      active_open_syn_due := fun j r' inc ha hst hnx => by
        obtain ⟨r0, ha0, hr0⟩ := hact_back j r' inc ha
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩
        · exact (hdue.active_open_syn_due j r0 inc ha0 hst hnx).imp id
            (fun ⟨hu, hr⟩ => ⟨hu, hr.imp id (fun hf => by
              change seq.FAR.val ≤ s1.clock.val + max 1000 r0.rtt.rto.val; rw [hs1_clk]; omega)⟩)
        · exact Or.inl (hready_defer armed)
      ack_deadline_armed := fun j r' inc idx rx ha hrx hneed hnot => by
        obtain ⟨r0, ha0, hr0⟩ := hact_back j r' inc ha
        obtain ⟨h1, h2, h3, hr⟩ := hdue.ack_deadline_armed j r0 inc idx rx ha0 hrx hneed hnot
        rcases hr0 with rfl | ⟨rfl, rfl, rfl⟩
        · refine ⟨h1, h2, h3, ?_⟩
          rcases hr with ha1 | ⟨hb1, hb2, hdef | hclk⟩ | hc1
          · exact Or.inl ha1
          · exact Or.inr (Or.inl ⟨hb1, hb2, Or.inl (TcpLayerTopRecoverable.ackDeferredBelow_append_right hdef)⟩)
          · exact Or.inr (Or.inl ⟨hb1, hb2, Or.inr (by change rx.t + TcpProtoSpec.ackDelayMs ≤ s1.clock.val; rw [hs1_clk]; omega)⟩)
          · exact Or.inr (Or.inr hc1)
        · simp only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId, ack]
          refine ⟨h1, h2, h3, ?_⟩
          rcases hr with ⟨hao, _⟩ | ⟨hb1, _, hdef | hclk⟩ | hc1
          · refine Or.inr (Or.inl ⟨hao, deferRow_cold_bit_local r0.cold_mask, ?_⟩)
            by_cases hlt : (effNow s now).val < rx.t + TcpProtoSpec.ackDelayMs
            · refine Or.inl ⟨(effNow s now).val, ?_, ?_, hlt⟩
              · simpa only [ev, nm, slotRecordId] using List.mem_append_right l (List.mem_singleton_self ev)
              · have hrx_le : rx.t ≤ s.clock.val := by
                  have hmem_proto : TcpProtoSpec.Event.received rx ∈ inc.proto := List.mem_of_getElem? hrx
                  obtain ⟨ent, hent_mem, hent_eq⟩ := List.mem_filterMap.1 hmem_proto
                  have hent_t : ent.time = rx.t := by
                    cases ent with
                    | received x _ => cases hent_eq; rfl
                    | wire ev0 => cases ev0 <;> cases hent_eq; rfl
                    | user _ c => cases c <;> cases hent_eq
                    | _ => cases hent_eq
                  have hle_ent := TcpLayerTopRecoverable.entries_time_le_of_hostReads hR hci.host_time_le
                    ha0.2.2.2.in_names inc (List.mem_of_getLast? ha0.2.2.1) ent hent_mem
                  omega
                exact le_trans hrx_le hclk_le
            · exact Or.inr (by change rx.t + TcpProtoSpec.ackDelayMs ≤ s1.clock.val; rw [hs1_clk]; omega)
          · exact Or.inr (Or.inl ⟨hb1, deferRow_cold_bit_local r0.cold_mask,
              Or.inl (TcpLayerTopRecoverable.ackDeferredBelow_append_right hdef)⟩)
          · exact Or.inr (Or.inl ⟨hb1, deferRow_cold_bit_local r0.cold_mask,
              Or.inr (by change rx.t + TcpProtoSpec.ackDelayMs ≤ s1.clock.val; rw [hs1_clk]; omega)⟩)
          · exact Or.inr (Or.inr hc1)
      unacked_rto_armed := fun j r' inc t0 ha ht0 => by
        obtain ⟨r0, ha0, hr0⟩ := hact_back j r' inc ha
        obtain ⟨hlt, hr⟩ := hdue.unacked_rto_armed j r0 inc t0 ha0 ht0
        change r'.send.una.val < r'.send.max.val ∧
          (RowReadyOrDeferred r' ∨ r'.timers.retransmit ≠ seq.FAR ∨
            RtoProgressClock r' s1.clock)
        rw [hs1_clk]
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩
        · exact ⟨hlt, hr.imp id (fun h => h.imp id (fun hf => hf.clock_mono hclk_le))⟩
        · exact ⟨by simpa only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers] using hlt, Or.inl (hready_defer armed)⟩
      unacked_retransmit_armed := fun j r' inc ha hlt => by
        obtain ⟨r0, ha0, hr0⟩ := hact_back j r' inc ha
        change r'.timers.retransmit ≠ seq.FAR ∨ RtoProgressClock r' s1.clock ∨
          (r'.send.fin = conn.Fin.Queued ∧ RowReadyOrDeferred r') ∨ r'.state = .Listen
        rw [hs1_clk]
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩
        · exact (hdue.unacked_retransmit_armed j r0 inc ha0 hlt).imp id
            (fun h => h.imp (fun bound => bound.clock_mono hclk_le) id)
        · rcases armFields with same | ⟨noFlight, _, _, _, shape, _, _⟩
          · have hlt0 : r0.send.una.val < r0.send.max.val := by
              simpa only [marked, same, deferRow] using hlt
            rcases hdue.unacked_retransmit_armed j r0 inc ha0 hlt0 with h1 | h2 | ⟨h3, _⟩ | h4
            · exact Or.inl (by simpa only [marked, same, deferRow] using h1)
            · exact Or.inr (Or.inl (by
                simpa only [marked, same, deferRow, RtoProgressClock] using h2.clock_mono hclk_le))
            · exact Or.inr (Or.inr (Or.inl ⟨by simpa only [marked, same, deferRow] using h3,
                hready_defer armed⟩))
            · exact Or.inr (Or.inr (Or.inr (by simpa only [marked, same, deferRow] using h4)))
          · exact absurd hlt (by
              simp only [marked, shape, deferRow, conn.Conn.send, noFlight, lt_irrefl,
                not_false_eq_true])
      zwp_armed := fun j r' inc bb ha hpw hlen => by
        obtain ⟨r0, ha0, hr0⟩ := hact_back j r' inc ha
        change (r'.send.una = r'.send.next →
            RowReadyOrDeferred r' ∨ r'.timers.persist ≠ seq.FAR ∨
              (r'.send.una.val < r'.send.max.val ∧ r'.timers.retransmit ≠ seq.FAR) ∨
              RtoProgressClock r' s1.clock) ∧
          (r'.send.una.val < r'.send.next.val →
            RowReadyOrDeferred r' ∨ r'.timers.retransmit ≠ seq.FAR ∨
              RtoProgressClock r' s1.clock)
        rw [hs1_clk]
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩
        · obtain ⟨hz1, hz2⟩ := hdue.zwp_armed j r0 inc bb ha0 hpw hlen
          exact ⟨fun he => (hz1 he).imp id (fun h => h.imp id (fun h2 => h2.imp id (fun hf => hf.clock_mono hclk_le))),
                 fun hl => (hz2 hl).imp id (fun h => h.imp id (fun hf => hf.clock_mono hclk_le))⟩
        · exact ⟨fun _ => Or.inl (hready_defer armed), fun _ => Or.inl (hready_defer armed)⟩
      fin_queued_progress := fun j r' inc ha hfin => by
        obtain ⟨r0, ha0, hr0⟩ := hact_back j r' inc ha
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩
        · exact (hdue.fin_queued_progress j r0 inc ha0 hfin).imp id
            (fun h => h.imp id (fun h2 => h2.imp id (fun hf => by
              change seq.FAR.val ≤ s1.clock.val + max 1000 r0.rtt.rto.val; rw [hs1_clk]; omega)))
        · exact Or.inl (hready_defer armed)
      fin_queued_ready := fun j r' inc ha hfin huna hbuf => by
        obtain ⟨r0, ha0, hr0⟩ := hact_back j r' inc ha
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩
        · exact hdue.fin_queued_ready j r0 inc ha0 hfin huna hbuf
        · exact hready_defer armed
      unsent_progress := fun j r' inc ha hft hns hbuf huna => by
        obtain ⟨r0, ha0, hr0⟩ := hact_back j r' inc ha
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩
        · exact (hdue.unsent_progress j r0 inc ha0 hft hns hbuf huna).imp id
            (fun h => h.imp id (fun hf => by
              change seq.FAR.val ≤ s1.clock.val + max 1000 r0.rtt.rto.val; rw [hs1_clk]; omega))
        · exact Or.inl (hready_defer armed)
      pending_reset_tracked := fun j r' hs' hne => by
        obtain ⟨r0, hs0, hr0⟩ := hslot_back j r' hs'
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩
        · exact hdue.pending_reset_tracked j r0 hs0 hne
        · exact absurd (hRows.live_no_reset j r0 hs0 hlive)
            (by simpa only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers] using hne)
      pending_report_pullable := fun j r' inc ha hnp => by
        obtain ⟨r0, ha0, hr0⟩ := hact_back j r' inc ha
        change r'.reports.pending = true ∧ s1.reports_owed = true
        rw [hs1_ro]
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩
        · exact hdue.pending_report_pullable j r0 inc ha0 hnp
        · simpa only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers] using hdue.pending_report_pullable j r0 inc ha0
            (by simpa only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers] using hnp) }
  have hAt : (tcpHostForm config.receive_bytes key).At
      ((tcpHostForm config.receive_bytes key).clock l now) [ev] := by
    intro e he t' ht'
    simp only [List.mem_singleton] at he; subst he
    rw [← TcpLayerTopTimersReset.effNow_eq_clock now hci]; exact (Option.some.inj ht').symm
  have hOnTime : OnTime (tcpHostForm config.receive_bytes key) l [ev]
      ((tcpHostForm config.receive_bytes key).clock l now)
      ((tcpHostForm config.receive_bytes key).clock l now) := by
    rw [← TcpLayerTopTimersReset.effNow_eq_clock now hci]
    exact TcpLayerTopRecoverable.onTime_of_rel_same_host hci hClk' hQ' hR hRows hRows' hsame hclk_le
      (by change s1.clock.val ≤ (effNow s now).val; rw [hs1_clk]) hKept'.allowed.2.2.2.2.1
  exact ⟨s'', armed, hdef_eq, arm, (hslot_iff at_ marked).mpr (Or.inl ⟨rfl, rfl⟩),
    hcnt'.trans hn.symm,
    fun j hj => by change mem.fictionet_corelayerRowsSelf_RowsConnInst.row t' j = _; rw [hread' j]; simp [hj],
    hs1_clk,
    ⟨hKept', hClk', hQ', ⟨cs, hR', hRows', hnb', hdue'⟩,
      hsame.symm ▸ hRel.no_wire_close, hsame.symm ▸ hRel.open_first⟩,
    hR', hRows', hnb', hdue', hAt, hOnTime⟩

private theorem prefixes_snoc_ld {α : Type} (xs : List α) (x : α) :
    prefixes (xs ++ [x]) = prefixes xs ++ [(xs, x)] :=
  TcpLayerUser.prefixes_snoc xs x

private theorem takeWhile_snoc_nonReaction (xs : List (Entry Msg)) (e : Entry Msg)
    (hne : Entry.isReaction e = false) :
    (xs ++ [e]).takeWhile Entry.isReaction = xs.takeWhile Entry.isReaction := by
  induction xs with
  | nil => simp [List.takeWhile, hne]
  | cons a xs ih =>
    simp only [List.cons_append, List.takeWhile_cons]
    split
    · rw [ih]
    · rfl

private theorem reactionEnd_snoc_nonReaction_ld (tr : List (Entry Msg)) (e : Entry Msg)
    (hnr : e.isReaction = false) {j : Nat} (hj : j < tr.length) :
    reactionEnd (tr ++ [e]) j = reactionEnd tr j := by
  unfold reactionEnd
  dsimp only
  rw [List.drop_append_of_le_length (by omega), takeWhile_snoc_nonReaction _ e hnr]

private theorem rtoAtReaction_snoc_nonReaction_ld (rto : RtoProfile) (a : Agreed)
    (tr : List (Entry Msg)) (e : Entry Msg) (hnr : e.isReaction = false) {j : Nat} (hj : j < tr.length) :
    rtoAtReaction rto a (tr ++ [e]) j = rtoAtReaction rto a tr j := by
  unfold rtoAtReaction
  rw [reactionEnd_snoc_nonReaction_ld tr e hnr hj,
    List.take_append_of_le_length (TcpLayerTopDataRfc.reactionEnd_le_length tr j hj)]

open TcpLayerTopFrame in
private theorem cong_sync_snoc_lowerDeferred
    {mid : List (CallsEv Msg)} {nm : Nat} {marked : conn.Conn Bf Rn} {inc : Inc Msg}
    {t : Nat} {y : UInt32} {syn : Bool}
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) mid nm marked inc)
    (unaMax : marked.send.una = marked.send.max)
    (l' : List (CallsEv Msg)) :
    let entry : Entry Msg := .lowerDeferred t y syn
    Fld.cong_sync.holds (bufLaw laws) (runsLaw laws) l' nm marked
      (Inc.appendOwn inc [.entry entry]) := by
  intro entry
  dsimp only [TcpLayerTopFrame.Fld.holds]
  have hag2 : (Inc.appendOwn inc [.entry entry]).agreed = inc.agreed := rfl
  have htr' : entries (Inc.appendOwn inc [.entry entry]).log = entries inc.log ++ [entry] := by
    rw [TcpLayerTopFrame.appendOwn_entries]; rfl
  have hproto' : (Inc.appendOwn inc [.entry entry]).proto = inc.proto := by
    change proj (entries (Inc.appendOwn inc [.entry entry]).log) = proj (entries inc.log)
    rw [htr']; exact proj_snoc_lowerDeferred _ _ _ _
  intro hft hest
  rw [hag2, hproto'] at hest
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, hp_loss, _, hrep_hist⟩ :=
    hm.cong_sync hft hest
  have hcong_now : congestionNow (entries (Inc.appendOwn inc [.entry entry]).log) =
      congestionNow (entries inc.log) := by
    unfold congestionNow; rw [htr', List.reverse_append]; rfl
  have hdup : dupAcks (Inc.appendOwn inc [.entry entry]).agreed
      (entries (Inc.appendOwn inc [.entry entry]).log) =
      dupAcks inc.agreed (entries inc.log) := by
    unfold dupAcks; rw [hag2, htr', prefixes_snoc_ld, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hinrec : inRecovery (Inc.appendOwn inc [.entry entry]).agreed
      (entries (Inc.appendOwn inc [.entry entry]).log) =
      inRecovery inc.agreed (entries inc.log) := by
    unfold inRecovery; rw [hag2, htr', prefixes_snoc_ld, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hloss : lossEpisode (Inc.appendOwn inc [.entry entry]).agreed
      (entries (Inc.appendOwn inc [.entry entry]).log) =
      lossEpisode inc.agreed (entries inc.log) := by
    unfold lossEpisode; rw [hag2, htr', prefixes_snoc_ld, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hrtorec : rtoRecoveryPoint (Inc.appendOwn inc [.entry entry]).agreed
      (entries (Inc.appendOwn inc [.entry entry]).log) =
      rtoRecoveryPoint inc.agreed (entries inc.log) := by
    unfold rtoRecoveryPoint; rw [hag2, htr', prefixes_snoc_ld, List.foldl_append, List.foldl_cons, List.foldl_nil]
  refine ⟨by rw [hcong_now]; exact c1, c2, by rw [hag2]; exact c3,
    by rw [hdup]; exact c4, by rw [hdup]; exact c5,
    by rw [hinrec, hloss]; exact c6, by rw [hinrec, hloss]; exact c7,
    fun ep hep => by
      rw [hloss] at hep
      obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := c8 ep hep
      have ⟨p6', p7'⟩ := round_part_append (a := inc.agreed) (tr := entries inc.log) (es := [entry])
        (fun e he _ _ => by simp only [List.mem_singleton] at he; subst he; exact nofun)
        p6 p7 (Nat.le_refl _) rfl rfl (Nat.le_refl _)
      rw [hag2, htr']
      exact ⟨p1, p2, p3, p4, p5, p6', p7'⟩,
    by rw [hrtorec]; exact c9,
    by rw [hproto']; exact c10,
    by rw [hproto']; exact c11,
    by unfold rowPreviousLoss at hp_loss ⊢; rw [hloss]; exact hp_loss,
    by
      unfold rowAvoidanceHistory
      dsimp only
      intro _ _ _ _ _ _ _ hy1 hy2
      rw [unaMax] at hy1; omega, ?_⟩
  unfold rowRepairHistory at hrep_hist ⊢
  dsimp only at hrep_hist ⊢
  intro i x0 m0 _hi hget hrep hno_end
  have hilt : i < (entries inc.log).length := by
    by_contra hge
    rw [htr', List.getElem?_append_right (Nat.le_of_not_lt hge)] at hget
    have hmem := List.mem_of_getElem? hget
    rw [List.mem_singleton] at hmem
    dsimp only [entry] at hmem; cases hmem
  rw [htr', List.getElem?_append_left hilt] at hget
  rw [hag2, htr', List.take_append_of_le_length (Nat.le_of_lt hilt)] at hrep
  have hre_eq : reactionEnd (entries (Inc.appendOwn inc [.entry entry]).log) i =
      reactionEnd (entries inc.log) i := by
    rw [htr']; exact reactionEnd_snoc_nonReaction_ld (entries inc.log) entry rfl hilt
  obtain ⟨hr_ss, _⟩ := hrep_hist i x0 m0 hilt hget hrep (fun k hk1 hk2 e' hgk => by
    have h0 := hno_end k hk1 (by rw [htr', List.length_append]; omega) e'
      (by rw [htr', List.getElem?_append_left hk2]; exact hgk)
    cases e' with
    | lossDetected _ _ => exact h0
    | timerExpired _ => exact h0
    | congestion _ _ =>
      intro hre pc' hcn
      rw [← hre_eq] at hre
      exact h0 hre pc' (by rw [htr', List.take_append_of_le_length (Nat.le_of_lt hk2)]; exact hcn)
    | _ => trivial)
  exact ⟨hr_ss, fun _ _ _ _ _ _ _ _ hy1 hy2 => by rw [unaMax] at hy1; omega⟩

open TcpLayerTopFrame in
private theorem ecn_sync_snoc_lowerDeferred
    {mid : List (CallsEv Msg)} {nm : Nat} {marked : conn.Conn Bf Rn} {inc : Inc Msg}
    {t : Nat} {y : UInt32} {syn : Bool}
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) mid nm marked inc)
    (l' : List (CallsEv Msg)) :
    let entry : Entry Msg := .lowerDeferred t y syn
    Fld.ecn_sync.holds (bufLaw laws) (runsLaw laws) l' nm marked
      (Inc.appendOwn inc [.entry entry]) := by
  intro entry
  dsimp only [TcpLayerTopFrame.Fld.holds]
  have hag2 : (Inc.appendOwn inc [.entry entry]).agreed = inc.agreed := rfl
  have htr' : entries (Inc.appendOwn inc [.entry entry]).log = entries inc.log ++ [entry] := by
    rw [TcpLayerTopFrame.appendOwn_entries]; rfl
  have hproj' : proj (entries (Inc.appendOwn inc [.entry entry]).log) = proj (entries inc.log) := by
    rw [htr']; exact proj_snoc_lowerDeferred _ _ _ _
  have hproto' : (Inc.appendOwn inc [.entry entry]).proto = inc.proto := hproj'
  intro hft
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e9, e10, e11, e12⟩ := hm.ecn_sync hft
  have hlro : lastReductionOffset inc.agreed (entries (Inc.appendOwn inc [.entry entry]).log) =
      lastReductionOffset inc.agreed (entries inc.log) := by
    unfold lastReductionOffset
    rw [htr', prefixes_snoc_ld, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hsn : sentNew inc.agreed (entries (Inc.appendOwn inc [.entry entry]).log) =
      sentNew inc.agreed (entries inc.log) := by
    unfold sentNew; rw [htr', prefixes_snoc_ld, List.map_append, List.sum_append]; simp [entry]
  have hred : reducedThisWindow (Inc.appendOwn inc [.entry entry]).agreed
      (entries (Inc.appendOwn inc [.entry entry]).log) =
      reducedThisWindow inc.agreed (entries inc.log) := by
    unfold reducedThisWindow
    rw [hag2, hlro, hproj', hsn]
  refine ⟨by rw [hproto']; exact e1, by rw [hproto']; exact e2,
    by rw [hproto']; exact e3, by rw [hproto']; exact e4,
    by rw [hag2, hproto']; exact e5, by rw [hag2, hproto']; exact e6,
    by rw [hred]; exact e7, fun ntw => ?_,
    fun hdisj => by rw [hag2, hlro, hsn, hproto']; exact e10 hdisj, e11,
    fun g off hoff => Nat.le_trans (e12 g off (hlro.symm.trans hoff)) (Nat.le_of_eq hsn.symm)⟩
  have e9' := e9 ntw
  dsimp only at e9' ⊢
  intro i x m hget hact hece hmay hredf c hcur hbel hno_te
  have hilt : i < (entries inc.log).length := by
    by_contra hge
    rw [htr', List.getElem?_append_right (Nat.le_of_not_lt hge)] at hget
    have hmem := List.mem_of_getElem? hget
    rw [List.mem_singleton] at hmem
    dsimp only [entry] at hmem; cases hmem
  rw [htr', List.getElem?_append_left hilt] at hget
  rw [htr', List.take_append_of_le_length (Nat.le_of_lt hilt)] at hmay hcur
  rw [hag2, htr', List.take_append_of_le_length (Nat.le_of_lt hilt)] at hredf
  obtain ⟨hh, hrto_le⟩ := e9' i x m hget hact hece hmay hredf c hcur hbel (fun k hk1 hk2 ev0 hgk =>
    hno_te k hk1 (by rw [htr', List.length_append]; omega) ev0
      (by rw [htr', List.getElem?_append_left hk2]; exact hgk))
  refine ⟨hh, ?_⟩
  rw [hag2, htr', rtoAtReaction_snoc_nonReaction_ld tcpEndpointConfig.rto inc.agreed
    (entries inc.log) entry rfl hilt]
  exact hrto_le

private theorem cubic_sync_snoc_lowerDeferred {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : rowCubicSync row inc) (t : Nat) (y : UInt32) (syn : Bool) :
    rowCubicSync row (TcpLayerTopFrame.Inc.appendOwn inc [.entry (.lowerDeferred t y syn)]) := by
  let next := TcpLayerTopFrame.Inc.appendOwn inc [.entry (.lowerDeferred t y syn)]
  have agreed : next.agreed = inc.agreed := rfl
  have entriesNext : entries next.log = entries inc.log ++ [.lowerDeferred t y syn] := by
    unfold next
    rw [TcpLayerTopFrame.appendOwn_entries]
    rfl
  have protocol : next.proto = inc.proto := by
    change proj (entries next.log) = proj (entries inc.log)
    rw [entriesNext]
    exact proj_snoc_lowerDeferred _ _ _ _
  have bounds : cubicCaBounds next.agreed (entries next.log) =
      cubicCaBounds inc.agreed (entries inc.log) := by
    rw [agreed, entriesNext]
    exact cubicCaBounds_snoc_quiet _ _ (.lowerDeferred t y syn)
      (fun _ _ => nofun) (fun _ _ => nofun) (fun _ => nofun)
  change rowCubicSync row next
  intro four live active
  rw [protocol, bounds, agreed]
  exact h four live active

open TcpLayerTopFrame in
/-- `RowMatchesInc` preservation across appending `.lowerDeferred t y syn` on an unchanged
four-tuple idle row (`marked.send.una = marked.send.max`), proved via `rowMatchesInc_frame` + `frame_rest`. -/
private theorem rmi_snoc_lowerDeferred
    {mid : List (CallsEv Msg)} {nm : Nat} {marked : conn.Conn Bf Rn} {inc : Inc Msg}
    (t : Nat) (y : UInt32) (syn : Bool)
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) mid nm marked inc)
    (four : HasFourTuple marked.state)
    (issUna : marked.send.iss.val ≤ marked.send.una.val)
    (unaMax : marked.send.una = marked.send.max)
    (pending : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log ++ [.lowerDeferred t y syn]) inc.start.isReopened) :
    let entry : Entry Msg := .lowerDeferred t y syn
    let ev : CallsEv Msg := .host (.conn nm ⟨some inc.pair, none, .entry entry⟩)
    let inc2 := TcpLayerTopFrame.Inc.appendOwn inc [.entry entry]
    RowMatchesInc (bufLaw laws) (runsLaw laws) (mid ++ [ev]) nm marked inc2 := by
  intro entry ev
  dsimp only
  have hag2 : (Inc.appendOwn inc [.entry entry]).agreed = inc.agreed := rfl
  have hst2 : (Inc.appendOwn inc [.entry entry]).start = inc.start := rfl
  have htr' : entries (Inc.appendOwn inc [.entry entry]).log = entries inc.log ++ [entry] := by
    rw [TcpLayerTopFrame.appendOwn_entries]; rfl
  have hproj' : proj (entries (Inc.appendOwn inc [.entry entry]).log) = proj (entries inc.log) := by
    rw [htr']; exact proj_snoc_lowerDeferred _ _ _ _
  have hproto' : (Inc.appendOwn inc [.entry entry]).proto = inc.proto := hproj'
  have hlc_call : ∀ {α : Type} (f : UserCall → Option α),
      lastCall (entries (Inc.appendOwn inc [.entry entry]).log) f = lastCall (entries inc.log) f := fun f => by
    unfold lastCall; rw [htr', List.reverse_append]; rfl
  have hsendS : sendStream (entries (Inc.appendOwn inc [.entry entry]).log) = sendStream (entries inc.log) := by
    unfold sendStream; rw [htr', List.filterMap_append]; simp [entry]
  have hrecvS : receivedStream (entries (Inc.appendOwn inc [.entry entry]).log) = receivedStream (entries inc.log) := by
    unfold receivedStream; rw [htr', List.filterMap_append]; simp [entry]
  have hsn : sentNew inc.agreed (entries (Inc.appendOwn inc [.entry entry]).log) = sentNew inc.agreed (entries inc.log) := by
    unfold sentNew; rw [htr', prefixes_snoc_ld, List.map_append, List.sum_append]; simp [entry]
  have hurg : urgentEndOffset (entries (Inc.appendOwn inc [.entry entry]).log) = urgentEndOffset (entries inc.log) := by
    unfold urgentEndOffset
    rw [htr', prefixes_snoc_ld, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hrto : rtoAfter tcpEndpointConfig.rto inc.agreed (entries (Inc.appendOwn inc [.entry entry]).log) =
      rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log) := by
    rw [htr']
    exact TcpLayerTopHandshakeTickTrace.rtoAfter_snoc_neutral tcpEndpointConfig.rto inc.agreed
      (entries inc.log) entry rfl (fun _ _ => nofun) (fun _ => nofun) (fun _ => nofun)
  have hlSend : ∀ z, lastSend tcpEndpointConfig.rto inc.agreed (entries (Inc.appendOwn inc [.entry entry]).log) z =
      lastSend tcpEndpointConfig.rto inc.agreed (entries inc.log) z := fun z => by
    unfold lastSend
    rw [htr', prefixes_snoc_ld, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have haw : awaitsAt nm (toHostLog (mid ++ [ev])) = awaitsAt nm (toHostLog mid) := by
    rw [toHostLog_append]
    exact TcpLayerTopRecoverable.awaitsAt_snoc nm nm ⟨some inc.pair, none, .entry entry⟩ (toHostLog mid) rfl
  refine rowMatchesInc_frame hm
    (fun _ => ⟨issUna, by rw [unaMax], by rw [unaMax]; simp⟩)
    [] (fun p _ => p.same_refl marked)
    [.names, .awaits, .live, .owed, .obl, .bytesSent, .phase, .calls, .syns, .stateFlags,
     .snd, .streams, .rcv, .sentAcks, .ts, .rxProc, .alive, .rto, .pfx, .karnF, .pathRoom,
     .ackAllowance, .settingsRead]
    ?_ ?_
  · intro o ho
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · intro n hn; rw [toHostLog_append]; exact TcpLayerTopTimersTickLogParts.names_subset_append _ _ hn
    · exact haw
    · dsimp only [Obs.Kept, keptOf]
      rw [hproto']
      refine ⟨id, id, id,
        fun ha => by rw [htr', List.any_append]; simpa [Entry.abortCall, entry] using ha,
        fun hc => ?_⟩
      have hopen : (entries (Inc.appendOwn inc [.entry entry]).log).any Entry.openCall =
          (entries inc.log).any Entry.openCall := by
        rw [htr', List.any_append]; simp [Entry.openCall, entry]
      unfold connectionLive at hc ⊢
      rwa [hopen, hproj']
    · dsimp only [Obs.Kept, keptOf]; rw [hproto']
    · dsimp only [Obs.Kept, keptOf]; intro _; rw [htr']; exact pending
    · dsimp only [Obs.Kept, keptOf]; intro _; rw [hproto']
    · dsimp only [Obs.Kept, keptOf]; rw [hproto']
    · dsimp only [Obs.Kept, keptOf]
      refine ⟨by unfold listening; rw [hlc_call, hproj'],
        by unfold listens lastCall; rw [htr', List.reverse_append]; rfl,
        by rw [htr', List.any_append]; simp [Entry.closeCall, entry],
        by simp [nagleOn, hlc_call],
        by simp [cubicOn, hlc_call],
        by simp [r2Now, hlc_call],
        by simp [userTimeoutNow, hlc_call],
        by simp [keepAliveNow, hlc_call],
        by simp [reportsOn, hlc_call],
        by simp [diffservNow, hlc_call],
        by simp [ttlNow, hlc_call],
        by simp [openedPassively, hlc_call]⟩
    · dsimp only [Obs.Kept, keptOf]; rw [hproto']; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · dsimp only [Obs.Kept, keptOf]; rw [hproto']; exact ⟨rfl, rfl, rfl, rfl⟩
    · dsimp only [Obs.Kept, keptOf]; rw [hproto']; exact ⟨rfl, rfl, fun _ => rfl, rfl⟩
    · dsimp only [Obs.Kept, keptOf]
      exact ⟨hsendS, by unfold written; rw [hsendS], hsn, hrecvS, hurg⟩
    · dsimp only [Obs.Kept, keptOf]; rw [hproto']; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · dsimp only [Obs.Kept, keptOf]; rw [hproto']; exact ⟨rfl, fun _ _ _ hs => hs⟩
    · dsimp only [Obs.Kept, keptOf]; rw [hproto']; exact ⟨id, fun tc' htc => ⟨tc', htc, rfl, rfl, rfl, rfl⟩⟩
    · dsimp only [Obs.Kept, keptOf]; rw [hproto']; exact ⟨rfl, rfl⟩
    · dsimp only [Obs.Kept, keptOf]; rw [hproto']; exact ⟨rfl, rfl, rfl⟩
    · dsimp only [Obs.Kept, keptOf]; exact ⟨hrto, hlSend⟩
    · exact ⟨[entry], htr'⟩
    · exact karn_kept_snoc (fun _ _ h => by dsimp only [entry] at h; cases h)
    · dsimp only [Obs.Kept, keptOf]; rw [hproto']; exact id
    · dsimp only [Obs.Kept, keptOf]; rw [hproto']
    · dsimp only [Obs.Kept, keptOf]
      obtain ⟨e1, e2, e3⟩ := settingsReads_append_noSettings
        inc.agreed inc.agreed inc.start.isReopened inc.start.isReopened (entries inc.log) [entry]
        (by simp [Entry.setting, entry])
      exact ⟨by rw [htr', e1], by rw [htr', e2], by rw [htr', e3]⟩
  · frame_rest
    · dsimp only [TcpLayerTopFrame.Fld.holds]
      intro hlis; rw [hlis] at four; exact False.elim four
    · dsimp only [TcpLayerTopFrame.Fld.holds]
      intro hsr hp hrp
      have hph : phase inc.agreed (proj (entries inc.log)) ≠ .start := by
        intro hst
        rw [show proj (entries inc.log) = inc.proto from rfl, hm.phase_eq] at hst
        simp [rowPhase, hsr] at hst
      have hlc : listenCarried (Inc.appendOwn inc [.entry entry]).agreed
          (Inc.appendOwn inc [.entry entry]).log = listenCarried inc.agreed inc.log := by
        rw [hag2, appendOwn_log]
        exact TcpLayerTopTimersTickShared.listenCarried_snoc_nonUser_nonStart inc.agreed inc.log entry hph
          (fun _ _ h => by dsimp only [entry] at h; cases h)
          (fun _ h => by simp [Entry.event?, entry] at h)
      rw [hst2, hlc, haw]
      exact hm.syn_recv_listen_carried hsr hp hrp
    · exact cong_sync_snoc_lowerDeferred hm unaMax (mid ++ [ev])
    · exact cubic_sync_snoc_lowerDeferred hm.cubic_sync t y syn
    · exact ecn_sync_snoc_lowerDeferred hm (mid ++ [ev])
    · dsimp only [TcpLayerTopFrame.Fld.holds]
      intro _ hlt; rw [unaMax] at hlt; exact (Nat.lt_irrefl _ hlt).elim

/-- **100% Unconditional** `Layer.deferred` on `Prepared.Row at_` over `TcpTopInvPlus`. -/
theorem deferred_row_plus {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (at_ : Usize) (row : conn.Conn Bf Rn)
    (H : TcpTopInvPlus mem laws config key s l h)
    (selected : s.prepared = Prepared.Row at_)
    (hslot : SlotSome mem s at_ row)
    (hlive : row.state ≠ .Closed)
    (preparedClock : (effNow s now).val ≤ row.now.val)
    (hdef_at : s.deferred_mask ≠ 0#u8 → s.deferred_at = effNow s now)
    (hseated : row.isn = .Due → (row.state = .SynSent ∨ row.state = .SynReceived) →
      row.send.max ≠ row.send.iss)
    (planFlags : TcpLayerTopTimersRowEmitResidual.PlanFlagFacts row s.built.plan)
    (planSpan : TcpLayerSegmentFin.PlanTextSpan row s.built.plan) :
    let r := tcpHostForm config.receive_bytes key
    ∃ s'' es, (tcpTakes mem).LayerInst.deferred s now = ok s'' ∧
      TcpTopInvPlus mem laws config key s'' (l ++ es) h ∧
      r.At (r.clock l now) es ∧
      OnTime r l es (r.clock l now) (r.clock l now) := by
  intro r
  obtain ⟨cs, hR, ⟨hRows, hRec⟩, hnb, hdue⟩ := H.witness
  obtain ⟨s'', armed, hdef_eq, arm, written, hcnt'', hother'', hs''_clk,
    hRel_mid, hR_mid, hRows_mid, hnb_mid, hdue_mid, hAt_cb, hOn_cb⟩ :=
    deferred_row_with_reads now at_ row H.toRel hR hRows hnb hdue selected hslot hlive preparedClock hdef_at
  let tick := effNow s now
  let nm := slotRecordId at_ row
  let callback : CallsEv Msg := .deferred tick.val nm
  have hEffClk : tick.val = r.clock l now :=
    TcpLayerTopTimersReset.effNow_eq_clock now H.clock_inv
  by_cases canArm : canArmDeferredFirst row s.built.plan = true
  · -- Case 1: `canArmDeferredFirst = true` -> derive `deferredRtoOrigin = none` from `RowRecovery.handoff_sync`!
    have guards := canArm
    simp only [canArmDeferredFirst, Bool.and_eq_true, decide_eq_true_eq] at guards
    have four : HasFourTuple row.state := by
      cases hs : row.state <;> simp [HasFourTuple, hs] at guards ⊢
    have notTw : row.state ≠ .TimeWait := by intro htw; simp [htw] at guards
    have unaMax : row.send.una = row.send.max := by symm; tauto
    have freshHo : row.retrans.first_handoff = .None := by
      cases hh : row.retrans.first_handoff <;> simp [hh] at guards ⊢
    have seqEq : s.built.plan.seq = row.send.una := by tauto
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hft0⟩ := hRows.slot_wf at_ row hslot
    obtain ⟨_, issUna, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      inc, lastInc, hm0, _⟩ := hft0 four
    obtain ⟨pre, hcs_nm⟩ := List.getLast?_eq_some_iff.mp lastInc
    -- Our FIN acknowledged (FIN-WAIT-2): the prepared plan carries no text, SYN or FIN at
    -- SND.UNA, so no hand-off was armed.
    have finUnacked : row.state ≠ .FinWait2 := by
      intro hfw2
      obtain ⟨_, hlen0, at', hsent, hlt⟩ :=
        TcpLayerTopDataGeneralGoTakesText.finWait2_una_eq_max hR hRows hslot hcs_nm hm0 hfw2
      have hne := TcpLayerTopDataGeneralGoTakesText.takesText_una_ne_iss hRows hslot
        (Or.inr (Or.inr hfw2)) (by rw [hfw2]; intro h; cases h)
      have unaNext : row.send.una.val ≤ row.send.next.val := (hft0 four).2.2.1
      have noArm := TcpLayerTopTimersRowEmitResidual.finAcked_cannot_arm planFlags planSpan
        hsent hlt hlen0 unaNext hne
      rw [noArm] at canArm
      cases canArm
    have hRec0 := (hRec at_ row hslot).last inc lastInc
    have fresh : deferredRtoOrigin inc.agreed (entries inc.log) = none :=
      (hRec0.1.handoff_sync four unaMax).2 freshHo
    obtain ⟨_, _, _, _, _, hKept_after, hR_after, pending, _, _, _⟩ :=
      TcpLayerTopTimersReset.deferred_row_first_receipt now H.toRel hR
        ⟨hslot, hlive, lastInc, hm0⟩ hcs_nm selected four issUna preparedClock hdef_at canArm fresh
    let y := UInt32.ofNat s.built.plan.seq.val
    let syn := decide (row.send.una = row.send.iss)
    let entry : Entry Msg := .lowerDeferred tick.val y syn
    let event := firstDeferredEvent at_ row s.built.plan tick
    let mid := l ++ [callback]
    let inc2 := TcpLayerTopFrame.Inc.appendOwn inc [.entry entry]
    let cs' := TcpLayerTopTimersTickReads.csAppend cs nm pre inc [.entry entry]
    have hinc2_ext : TcpLayerTopTimersTickReads.extendMany inc [.entry entry] = inc2 := rfl
    have sameEvent : event = .host (.conn nm ⟨some inc.pair, none, .entry entry⟩) := by
      unfold event firstDeferredEvent
      rw [← hm0.pair_eq four]
    obtain ⟨_, _, hSince, hCnt0, _, hFh_armed⟩ :=
      TcpLayerTopTimersChosen.arm_deferred_first_count_readback
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row armed s.built.plan tick canArm arm
    obtain ⟨armedF, armF, armCases⟩ :=
      TcpLayerTopTimersChosen.arm_deferred_first_fields
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row s.built.plan tick
    have eqArm : armedF = armed := ok_inj (armF.symm.trans arm)
    rw [eqArm] at armCases
    have harm_unch : armed = row ∨
        ∃ dl wk rt, armed = { row with
          incarnation.retrans := rt,
          incarnation.timers := { row.incarnation.timers with retransmit := dl, wake := wk } } ∧
          rt.probe_seen = row.retrans.probe_seen := by
      rcases armCases with hsame | ⟨_, _, dl, wk, hshape, _, _⟩
      · exact Or.inl hsame
      · exact Or.inr ⟨dl, wk, _, hshape, rfl⟩
    let marked := deferRow armed
    have hmarked_state : marked.state = row.state := by
      rcases harm_unch with rfl | ⟨_, _, _, ha, _⟩ <;> [rfl; (dsimp only [marked, deferRow]; rw [ha])]
    have hmarked_send : marked.send = row.send := by
      rcases harm_unch with rfl | ⟨_, _, _, ha, _⟩ <;> [rfl; (dsimp only [marked, deferRow]; rw [ha])]
    have hmarked_gen : marked.generation = row.generation := by
      rcases harm_unch with rfl | ⟨_, _, _, ha, _⟩ <;> [rfl; (dsimp only [marked, deferRow]; rw [ha])]
    have hmarked_ends : marked.ends = row.ends := by
      rcases harm_unch with rfl | ⟨_, _, _, ha, _⟩ <;> [rfl; (dsimp only [marked, deferRow]; rw [ha])]
    have hmarked_reopen : marked.reopen = row.reopen := by
      rcases harm_unch with rfl | ⟨_, _, _, ha, _⟩ <;> [rfl; (dsimp only [marked, deferRow]; rw [ha])]
    have hmarked_four : HasFourTuple marked.state := hmarked_state ▸ four
    have hnm_marked : slotRecordId at_ marked = nm := by unfold nm slotRecordId; rw [hmarked_gen]
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hft_mid⟩ := hRows_mid.slot_wf at_ marked written
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      inc_m, last_m, hm_mid, _⟩ := hft_mid hmarked_four
    rw [hnm_marked, lastInc] at last_m
    obtain rfl := Option.some.inj last_m
    rw [hnm_marked] at hm_mid
    have hm_after : RowMatchesInc (bufLaw laws) (runsLaw laws) (mid ++ [event]) nm marked inc2 := by
      rw [sameEvent]
      exact rmi_snoc_lowerDeferred tick.val y syn hm_mid hmarked_four
        (hmarked_send ▸ issUna) (hmarked_send ▸ unaMax) pending
    have ⟨_, _, _, hat_marked⟩ := written
    have hStep : TcpLayerTopFrameHost.SlotStep mem laws s'' s'' cs cs' mid [event] tick.val
        at_ marked marked pre inc inc2 :=
      { slot := written
        at_row := hat_marked
        count := rfl
        other := fun _ _ => rfl
        generation_eq := rfl
        cs_nm := by rw [hnm_marked]; exact hcs_nm
        cs'_nm := by
          rw [hnm_marked]
          change TcpLayerTopTimersTickReads.csAppend cs nm pre inc [.entry entry] nm = pre ++ [inc2]
          simp [TcpLayerTopTimersTickReads.csAppend, hinc2_ext]
        cs'_other := fun n hn => by
          rw [hnm_marked] at hn
          dsimp only [cs']
          unfold TcpLayerTopTimersTickReads.csAppend
          exact ite_eq_right hn
        start_eq := rfl
        pair_eq := rfl
        carried_eq := rfl
        agreed_eq := rfl
        match0 := by rwa [hnm_marked]
        quiet := by
          intro h0 hh0
          rw [sameEvent] at hh0
          simp only [toHostLog, List.mem_singleton] at hh0
          subst hh0
          rw [hnm_marked]
          exact ⟨_, rfl, rfl, rfl⟩
        clk_le := Nat.le_refl _
        reports_owed := id }
    have hAfterLog_eq : mid ++ [event] = l ++ [callback, event] := by simp [mid]
    have hR_mid_ev : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog (mid ++ [event])) cs' := by rwa [hAfterLog_eq]
    have hKept_mid_ev : Kept (tcpHostForm config.receive_bytes key) tcpReading (mid ++ [event]) h := by
      rwa [hAfterLog_eq]
    have hnd_after : NonDecreasing (mid ++ [event]) :=
      TcpLayerTopTimersReset.nonDecreasing_append_singleton (t := tick.val) hRel_mid.clock_inv.non_decreasing
        (fun e he ta hta => by
          dsimp only [tick]
          rw [← hs''_clk]
          exact TcpLayerTopTimersReset.calls_time_le_clock hRel_mid.clock_inv e he ta hta)
        (by rw [sameEvent]; rfl)
    have hClk_after : ClockInv mem laws config.receive_bytes key s'' (mid ++ [event]) :=
      { hRel_mid.clock_inv with
        non_decreasing := hnd_after
        clock_eq := by
          rw [hs''_clk, TcpLayerTopTimersReset.latest_append,
            TcpLayerTopTimersReset.latest_singleton _ _ tick.val (by rw [sameEvent]; rfl),
            ← hRel_mid.clock_inv.clock_eq, hs''_clk]
          dsimp only [tick]
          omega
        host_time_le := fun e he ta hta => by
          rw [toHostLog_append, List.mem_append] at he
          rcases he with he1 | he2
          · exact hRel_mid.clock_inv.host_time_le e he1 ta hta
          · rw [sameEvent] at he2
            simp only [toHostLog, List.mem_singleton] at he2
            subst he2; cases hta; rw [hs''_clk]; exact Nat.le_refl _ }
    have hQ_after : HostQueueInv mem laws s'' (mid ++ [event]) :=
      { owed_match := by
          obtain ⟨ost, host0, r1, r2, r3, r4, r5⟩ := hRel_mid.host_queue.owed_match
          refine ⟨ost, ?_, r1, r2, r3, r4, r5⟩
          unfold owedState at host0 ⊢
          rw [owedFrom_append, host0, sameEvent]; rfl
        deferred_rows_sync := hRel_mid.host_queue.deferred_rows_sync
        deferred_row_logged := fun j r' hs' hst hbit =>
          List.mem_append_left _ (hRel_mid.host_queue.deferred_row_logged j r' hs' hst hbit)
        deferred_owed_imp := hRel_mid.host_queue.deferred_owed_imp
        deferred_mask_bits := hRel_mid.host_queue.deferred_mask_bits
        deferred_at_far := hRel_mid.host_queue.deferred_at_far
        reports_owed_sound := hRel_mid.host_queue.reports_owed_sound
        advice_owed_sound := hRel_mid.host_queue.advice_owed_sound
        pending_reports_match := by
          obtain ⟨prs, hprs0, p1, p2, p3⟩ := hRel_mid.host_queue.pending_reports_match
          refine ⟨prs, ?_, p1, p2, p3⟩
          unfold pendingReports at hprs0 ⊢
          rw [pendingReportsFrom_append, hprs0, sameEvent]; rfl }
    have hproto' : inc2.proto = inc.proto := by
      change proj (entries inc2.log) = proj (entries inc.log)
      rw [TcpLayerTopFrame.appendOwn_entries]
      exact proj_snoc_lowerDeferred _ _ _ _
    have hmarked_id : ({ marked with now := marked.now, owes := marked.owes } : conn.Conn Bf Rn) = marked := rfl
    have hCR : TcpLayerTopFrameHostRows.ChangedRows mem laws config key s'' cs' (mid ++ [event])
        at_ marked inc2 := by
      simpa only [hmarked_id] using
        TcpLayerTopFrameHostRows.changedRows_now_owes (n' := marked.now) (ow := marked.owes)
          hStep hRows_mid (hmarked_state ▸ hlive) (Nat.le_refl _)
          (by simpa only [hmarked_id, hnm_marked] using hm_after)
          (by rw [hproto']; exact hRows_mid.all_syns_ws _ hm_mid.in_names inc (List.mem_of_getLast? lastInc))
    have hCP : TcpLayerTopFrameHost.ChangedPairs mem s'' at_ marked :=
      TcpLayerTopFrameHost.changedPairs_of_same hStep hRows_mid rfl rfl rfl
    have hRows_after : RowsInv mem laws config key s'' cs' (mid ++ [event]) :=
      TcpLayerTopFrameHostRows.rowsInv_after hStep hR_mid hRows_mid hR_mid_ev hClk_after hCR hCP
    have hCNB : TcpLayerTopFrameHostDue.ChangedNotBefore mem laws s'' cs' (mid ++ [event])
        at_ marked inc2 := by
      simpa only [hmarked_id] using
        TcpLayerTopFrameHostDue.changedNotBefore_now (n' := marked.now) (ow := marked.owes)
          hStep hnb_mid (Nat.le_refl _) (fun _ => by rw [hproto']; rfl)
    have hnb_after : NotBeforeInv mem laws s'' cs' (mid ++ [event]) :=
      TcpLayerTopFrameHostDue.notBefore_after hStep hRows_mid hnb_mid hCNB
    have hCDue : TcpLayerTopFrameHostDue.ChangedDue mem laws s'' cs' (mid ++ [event])
        at_ marked inc2 := by
      simpa only [hmarked_id] using
        TcpLayerTopFrameHostDue.changedDue_now_owes (n' := marked.now) (ow := marked.owes)
          hStep hdue_mid id (by rw [hproto']; rfl) (by rw [hproto']; rfl)
          (fun _ _ h1 h2 h3 => by rw [hproto'] at h1 h2 h3; exact ⟨h1, h2, h3⟩)
    have hdue_after : DueInv mem laws s'' cs' (mid ++ [event]) :=
      TcpLayerTopFrameHostDue.due_after hStep hRows_mid hdue_mid hCDue
    have hNoWire_after : NoWireClose (toHostLog (mid ++ [event])) := by
      rw [toHostLog_append]
      exact NoWireClose.append hRel_mid.no_wire_close
        (by rw [sameEvent]; exact NoWireClose.conn (fun _ heq => by dsimp only [entry] at heq; cases heq))
    have hOpen_after : OpenFirstLog (toHostLog (mid ++ [event])) := by
      rw [toHostLog_append]
      exact OpenFirstLog.append hRel_mid.open_first
        (by rw [sameEvent]; exact NoActiveOpen.conn (fun _ _ _ _ heq => by dsimp only [entry] at heq; cases heq))
    have heo_none : earliestOutstanding inc.agreed inc.proto = none := by
      have h0 := TcpLayerTopTimersTickRow.earliestOutstanding_of_row hm0 four issUna
        (by rw [unaMax]) (by rw [unaMax]; simp)
      rwa [unaMax, ite_eq_right (Nat.lt_irrefl _)] at h0
    have htr' : entries inc2.log =
        entries inc.log ++ [.lowerDeferred tick.val (UInt32.ofNat row.send.una.val) syn] := by
      show entries (TcpLayerTopFrame.Inc.appendOwn inc [.entry entry]).log = _
      rw [TcpLayerTopFrame.appendOwn_entries]
      dsimp only [entry, y]
      rw [seqEq]
      rfl
    have htr_entry : entries inc2.log = entries inc.log ++ [entry] := by
      rw [TcpLayerTopFrame.appendOwn_entries]; rfl
    have m_ag : marked.agreed = row.agreed := by
      rcases harm_unch with rfl | ⟨_, _, _, ha, _⟩ <;> [rfl; (dsimp only [marked, deferRow]; rw [ha])]
    have m_karn : marked.karn = row.karn := by
      rcases harm_unch with rfl | ⟨_, _, _, ha, _⟩ <;> [rfl; (dsimp only [marked, deferRow]; rw [ha])]
    have m_rtt : marked.rtt = row.rtt := by
      rcases harm_unch with rfl | ⟨_, _, _, ha, _⟩ <;> [rfl; (dsimp only [marked, deferRow]; rw [ha])]
    have m_cong : marked.congestion = row.congestion := by
      rcases harm_unch with rfl | ⟨_, _, _, ha, _⟩ <;> [rfl; (dsimp only [marked, deferRow]; rw [ha])]
    have m_sc : marked.send_cold = row.send_cold := by
      rcases harm_unch with rfl | ⟨_, _, _, ha, _⟩ <;> [rfl; (dsimp only [marked, deferRow]; rw [ha])]
    have m_rc : marked.recv_cold = row.recv_cold := by
      rcases harm_unch with rfl | ⟨_, _, _, ha, _⟩ <;> [rfl; (dsimp only [marked, deferRow]; rw [ha])]
    have m_recv : marked.recv = row.recv := by
      rcases harm_unch with rfl | ⟨_, _, _, ha, _⟩ <;> [rfl; (dsimp only [marked, deferRow]; rw [ha])]
    have m_ecn : marked.ecn = row.ecn := by
      rcases harm_unch with rfl | ⟨_, _, _, ha, _⟩ <;> [rfl; (dsimp only [marked, deferRow]; rw [ha])]
    have m_ka : marked.keep_alive_ms = row.keep_alive_ms := by
      rcases harm_unch with rfl | ⟨_, _, _, ha, _⟩ <;> [rfl; (dsimp only [marked, deferRow]; rw [ha])]
    have m_pu : marked.probes_unanswered = row.probes_unanswered := by
      rcases harm_unch with rfl | ⟨_, _, _, ha, _⟩ <;> [rfl; (dsimp only [marked, deferRow]; rw [ha])]
    have m_chal : marked.challenge = row.challenge := by
      rcases harm_unch with rfl | ⟨_, _, _, ha, _⟩ <;> [rfl; (dsimp only [marked, deferRow]; rw [ha])]
    have m_now : marked.now = row.now := by
      rcases harm_unch with rfl | ⟨_, _, _, ha, _⟩ <;> [rfl; (dsimp only [marked, deferRow]; rw [ha])]
    have m_pa : marked.probe_answered = row.probe_answered := by
      rcases harm_unch with rfl | ⟨_, _, _, ha, _⟩ <;> [rfl; (dsimp only [marked, deferRow]; rw [ha])]
    have m_tack : marked.timers.ack = row.timers.ack := by
      rcases harm_unch with rfl | ⟨_, _, _, ha, _⟩ <;> [rfl; (dsimp only [marked, deferRow]; rw [ha])]
    have m_ps : marked.retrans.probe_seen = row.retrans.probe_seen := by
      rcases harm_unch with rfl | ⟨_, _, _, ha, hps⟩
      · rfl
      · dsimp only [marked, deferRow]; rw [ha]; exact hps
    have m_fh : marked.retrans.first_handoff = .Deferred := hFh_armed
    have m_isn : marked.isn = row.isn := by
      rcases harm_unch with rfl | ⟨_, _, _, ha, _⟩ <;> [rfl; (dsimp only [marked, deferRow]; rw [ha])]
    have m_ls : marked.incarnation.last_send = row.incarnation.last_send := by
      rcases harm_unch with rfl | ⟨_, _, _, ha, _⟩ <;> [rfl; (dsimp only [marked, deferRow]; rw [ha])]
    have m_sack : marked.sacked = row.sacked := by
      rcases harm_unch with rfl | ⟨_, _, _, ha, _⟩ <;> [rfl; (dsimp only [marked, deferRow]; rw [ha])]
    have m_open : marked.opened = row.opened := by
      rcases harm_unch with rfl | ⟨_, _, _, ha, _⟩ <;> [rfl; (dsimp only [marked, deferRow]; rw [ha])]
    have m_ack_owed : marked.ack_owed = row.ack_owed := by
      rcases harm_unch with rfl | ⟨_, _, _, ha, _⟩ <;> [rfl; (dsimp only [marked, deferRow]; rw [ha])]
    have m_la : marked.last_ack_sent = row.last_ack_sent := by
      rcases harm_unch with rfl | ⟨_, _, _, ha, _⟩ <;> [rfl; (dsimp only [marked, deferRow]; rw [ha])]
    have m_buf : marked.send_buffer = row.send_buffer := by
      rcases harm_unch with rfl | ⟨_, _, _, ha, _⟩ <;> [rfl; (dsimp only [marked, deferRow]; rw [ha])]
    have m_ot : marked.offer_timestamps = row.offer_timestamps := by
      rcases harm_unch with rfl | ⟨_, _, _, ha, _⟩ <;> [rfl; (dsimp only [marked, deferRow]; rw [ha])]
    have m_psince_ss : marked.state = .SynSent → marked.retrans.probe_since = row.retrans.probe_since := by
      intro hss
      have huna_iss : row.send.una = row.send.iss :=
        (hRows.syn_una_iss_sync at_ row hslot four).1 (Or.inl (hmarked_state ▸ hss))
      rcases armCases with hsame | ⟨_, _, _, _, hshape, _, _⟩
      · dsimp only [marked, deferRow]; rw [hsame]
      · dsimp only [marked, deferRow]
        rw [hshape]
        change (if row.incarnation.send.una != row.incarnation.send.iss then _ else _) = row.retrans.probe_since
        have hne_f : (row.incarnation.send.una != row.incarnation.send.iss) = false := by
          change (row.send.una != row.send.iss) = false
          simp [huna_iss]
        rw [hne_f, ite_eq_right (by decide)]
    let armRto := if row.ecn.timer_hold then seq.FAR.val else row.rtt.rto.val
    have armDeadline (deadline : U64) (disarmed : row.timers.retransmit = seq.FAR)
        (native : deadline.val = if row.ecn.timer_hold then row.timers.retransmit.val
          else min (tick.val + row.rtt.rto.val) seq.FAR.val) :
        deadline.val = min (tick.val + armRto) seq.FAR.val := by
      unfold armRto
      rw [native]
      split
      · rw [disarmed, Nat.min_eq_right (Nat.le_add_left _ _)]
      · rfl
    have hRecov_after : RowRecovery marked inc2 := by
      refine TcpLayerTopRowRecovery.RowRecovery.lowerDeferred hRec0.1
        (fun hf => hmarked_state ▸ hf) heo_none
        (congrArg (·.iss) hmarked_send)
        (congrArg (·.una) hmarked_send)
        (congrArg (·.max) hmarked_send)
        unaMax
        (congrArg (·.recover) m_cong)
        (congrArg (·.limited_sent) m_sc)
        (by change armed.incarnation.retrans.una_since.val = tick.val; rw [hSince])
        (by change armed.incarnation.retrans.retransmissions.val = 0; rw [hCnt0]; rfl)
        m_fh
        freshHo rfl htr'
        (fun hss => hmarked_state ▸ hss)
        (congrArg (·.recovery) m_cong)
        (fun hkb => TcpLayerTopRowRecovery.karnBefore_snoc hkb
          (fun hf => hmarked_state ▸ hf) (congrArg (·.stamps) m_ag) m_karn
          (congrArg (·.una) hmarked_send) (congrArg (·.max) hmarked_send)
          rfl htr_entry (fun _ _ h => by dsimp only [entry] at h; cases h))
        (fun hrto0 => TcpLayerTopRowRecovery.rtoEst_of_same hrto0
          (fun hf => hmarked_state ▸ hf) m_rtt
          (by
            rw [show inc2.agreed = inc.agreed from rfl, htr_entry,
              TcpLayerTopHandshakeTickTrace.rtoAfter_snoc_neutral tcpEndpointConfig.rto inc.agreed
                (entries inc.log) entry rfl (fun _ _ => nofun) (fun _ => nofun) (fun _ => nofun)]))
        (fun hls0 hf t0 ht0 => by
          have hlt_eq : TcpLayerTopRowRecovery.lastTextSendAt (entries inc2.log) =
              TcpLayerTopRowRecovery.lastTextSendAt (entries inc.log) := by
            unfold TcpLayerTopRowRecovery.lastTextSendAt
            change ((txs inc2.proto).filter _).getLast?.map _ = ((txs inc.proto).filter _).getLast?.map _
            rw [hproto']
          rw [hlt_eq] at ht0
          rw [m_ls]
          exact hls0 (hmarked_state ▸ hf) t0 ht0)
        (fun old => TcpLayerTopRowRecovery.karnAfter_snoc old
          (fun hf => hmarked_state ▸ hf) (congrArg (·.stamps) m_ag) m_karn
          (congrArg (·.una) hmarked_send) (congrArg (·.max) hmarked_send)
          rfl htr_entry (fun _ _ h => by dsimp only [entry] at h; cases h))
        (fun old => by
          have hinc_mem : inc ∈ cs nm := by rw [hcs_nm]; simp
          obtain ⟨_, _, _, htrace⟩ := (hR.1 nm hm0.in_names).2.2.2.2.2.2.2.2 inc hinc_mem
          rcases armCases with hsame | ⟨_, disarmed, dl, _, hshape, hdl, _⟩
          · exfalso
            have hfh0 : marked.retrans.first_handoff = row.retrans.first_handoff := by
              dsimp only [marked, deferRow]; rw [hsame]
            rw [m_fh, freshHo] at hfh0
            cases hfh0
          · refine TcpLayerTopRowRecovery.DeferredOriginRowInv.lowerDeferred (row := row)
              (rto := armRto) old.syn_prefix_sync
              ⟨hlive, fun hli => by rw [hli] at four; exact four, notTw⟩ finUnacked
              hmarked_state hmarked_send unaMax m_fh
              (by dsimp only [marked, deferRow]; rw [hshape])
              (by dsimp only [marked, deferRow]; rw [hshape]; exact armDeadline dl disarmed hdl)
              heo_none fresh rfl htr'
              (TcpLayerTopTimersTickDeferredReceipt.synAcked_false_iff_una_eq_iss hm0 four issUna
                unaMax htrace)
              (fun hsyn => TcpLayerTopTimersTickDeferredReceipt.zeroWindowRegime_iff_window_zero
                hm0 four notTw issUna unaMax hsyn))
        (fun _ => by
          intro _ _ hs
          have hsv : marked.retrans.una_since.val = tick.val := by
            change armed.incarnation.retrans.una_since.val = tick.val; rw [hSince]
          rcases armCases with hsame | ⟨_, disarmed, dl, _, hshape, hdl, _⟩
          · exfalso
            have hfh0 : marked.retrans.first_handoff = row.retrans.first_handoff := by
              dsimp only [marked, deferRow]; rw [hsame]
            rw [m_fh, freshHo] at hfh0
            cases hfh0
          · have hdv : marked.timers.retransmit.val =
                min (tick.val + armRto) seq.FAR.val := by
              dsimp only [marked, deferRow]; rw [hshape]; exact armDeadline dl disarmed hdl
            apply UScalar.eq_of_val_eq
            have htick : tick.val = seq.FAR.val := by rw [← hsv, hs]
            rw [hdv, htick]
            omega)
        (congrArg (·.timer_resent_end) m_sc)
    have hRd_pre : RowReads { marked with incarnation.retrans := row.retrans } inc2 :=
      RowReads.of_same hRec0.2.1 hmarked_state m_ka m_pu (congrArg (·.ecn) m_ag)
        (congrArg (·.ece_owed) m_ecn) rfl
        (by rw [m_now]) m_chal rfl [entry] htr_entry
        (TcpLayerTopRowReads.ecnMayMarkReady_of_same hmarked_state (congrArg (·.iss) hmarked_send) (congrArg (·.max) hmarked_send))
        (by rw [hproto']; exact id)
        (fun _ hss => by
          have sf0 := hRec0.2.1.syn_sent (hmarked_state ▸ hss)
          exact
            { ack_far := by rw [m_tack]; exact sf0.ack_far
              unacked_zero := by rw [m_recv]; exact sf0.unacked_zero
              urgent_clear := by rw [m_rc]; exact sf0.urgent_clear
              no_kept_fin := by rw [m_recv, m_rc]; exact sf0.no_kept_fin
              no_owed := by rw [show inc2.agreed = inc.agreed from rfl, hproto']; exact sf0.no_owed
              ts_bytes_small := by rw [m_sc]; exact sf0.ts_bytes_small
              ts_bytes_at_le := by rw [m_sc, m_now]; exact sf0.ts_bytes_at_le
              prev_loss_zero := by rw [m_sc]; exact sf0.prev_loss_zero
              ece_clear := by rw [m_ecn]; exact sf0.ece_clear
              hold_clear := by rw [m_ecn]; exact sf0.hold_clear
              early_far := by rw [m_rc]; exact sf0.early_far
              bytes_zero := fun t => by rw [hproto']; exact sf0.bytes_zero t
              stamps_off := by rw [m_ag]; exact sf0.stamps_off
              probe_far := sf0.probe_far
              our_syn := TcpLayerTopRowReads.ourSynIss_of_same sf0.our_syn
                (congrArg (·.iss) hmarked_send) (congrArg (·.max) hmarked_send) (by rw [hproto'])
              ecn_off := by rw [m_ag]; exact sf0.ecn_off
              active := by rw [m_open]; exact sf0.active
              recover_iss := by rw [m_cong, hmarked_send]; exact sf0.recover_iss
              handoff_sent := by rw [hmarked_send]; exact sf0.handoff_sent
              not_fast := by rw [m_cong]; exact sf0.not_fast
              unsent_ts_offer := by rw [hmarked_send, m_sc]; exact sf0.unsent_ts_offer })
        (fun hold_pr => TcpLayerTopRowReads.probeSync_of_same hold_pr hmarked_state rfl m_pa
          (by simp [TcpLayerTopRowReads.effProbeAny, show inc2.agreed = inc.agreed from rfl, hproto']))
        (fun hold_ct => TcpLayerTopRowReads.crossingTaken_of_same hold_ct hmarked_state
          (congrArg (·.crossing) m_sc) (by rw [hproto']) (by rw [hproto']; exact id))
        (fun hold_ca => TcpLayerTopRowReads.crossingAwaited_of_same hold_ca hmarked_state
          (congrArg (·.crossing) m_sc) (by rw [hproto']) (by rw [hproto']; exact id))
        (fun hold_uw => TcpLayerTopRowReads.unsentWnd_of_same hold_uw hmarked_state hmarked_send
          (congrArg (·.next) m_recv) (congrArg (·.edge) m_recv))
        (fun hold_uc => TcpLayerTopRowReads.unsentCrossing_of_same hold_uc hmarked_state hmarked_send
          (congrArg (·.crossing) m_sc))
        (fun hold_as => TcpLayerTopRowReads.awaitedSyns_of_same hold_as hmarked_state
          (congrArg (·.crossing) m_sc) (by rw [hproto'])
          (fun s => ⟨TcpLayerTopRowReads.peerSynIrs_of_same s.1 (congrArg (·.irs) m_recv) (by rw [hproto']),
            TcpLayerTopRowReads.ourSynIss_of_same s.2 (congrArg (·.iss) hmarked_send)
              (congrArg (·.max) hmarked_send) (by rw [hproto'])⟩))
        (fun hold_rs => TcpLayerTopRowReads.reopenedSettled_of_same hold_rs hmarked_state
          (congrArg (·.from_tw) hmarked_reopen) (congrArg (·.crossing) m_sc))
        (fun hold_fa => TcpLayerTopRowReads.finAckOwed_of_same hold_fa hmarked_state
          (congrArg (·.fin) m_recv) m_tack (fun ho => m_ack_owed.trans ho))
        (fun hold_af => TcpLayerTopRowReads.awaitedFresh_of_same hold_af hmarked_state
          (congrArg (·.crossing) m_sc) (congrArg (·.stamps) m_ag)
          (by unfold TcpLayerUser.connSynTimestampOffer; dsimp only; rw [m_sc, m_ot])
          m_la (congrArg (·.next) m_recv) (congrArg (·.irs) m_recv)
          (congrArg (·.ts_bytes) m_sc) (congrArg (·.ts_bytes_at) m_sc)
          (by rw [m_now]) (by rw [hproto']) (fun t => by rw [hproto'])
          (by rw [show inc2.agreed = inc.agreed from rfl, hproto'])
          (by rw [hproto']))
        (fun hold_sm => TcpLayerTopRowReads.synRecvMaxLe_of_same hold_sm hmarked_state
          (congrArg (·.iss) hmarked_send) (congrArg (·.max) hmarked_send))
        (fun hold => TcpLayerTopRowReads.awaitedOpen_of_same hold hmarked_state
          (congrArg (·.crossing) m_sc) (congrArg (·.scaling) m_ag)
          (congrArg (·.send_shift) m_ag) (by rw [hproto']; exact id))
        (fun hold => TcpLayerTopRowReads.awaitedQuiet_of_same hold hmarked_state
          (congrArg (·.crossing) m_sc) (by rw [hproto'])
          (congrArg (·.ece_owed) m_ecn) (by rw [hproto']))
        (fun u => TcpLayerTopRowSynUnacked.unseen_of_same u hmarked_state
          (congrArg (·.iss) hmarked_send) (congrArg (·.una) hmarked_send) rfl)
        (fun hd => TcpLayerTopRowSynUnacked.owedHead_of_log hd rfl hproto')
        (fun hold => TcpLayerTopRowReads.shiftOff_of_agreed hold hmarked_state m_ag)
        (fun hold_cn => TcpLayerTopRowReads.closingNoText_of_same hold_cn hmarked_state
          (congrArg (·.una) hmarked_send) (congrArg (·.iss) hmarked_send) (congrArg (·.len) m_buf))
        (fun hold => TcpLayerTopRowReads.synAckAck_of_same hold hmarked_state rfl hproto'
          (congrArg (·.max) hmarked_send) (congrArg (·.iss) hmarked_send) m_ack_owed
          (congrArg (·.una) hmarked_send))
        (fun _ => TcpLayerTopRowReads.seatReads_of_armed hmarked_state
          (congrArg (·.max) hmarked_send) (congrArg (·.iss) hmarked_send)
          m_isn hseated)
        (fun hold => TcpLayerTopRowReads.synRecvFresh_of_kept hold hmarked_state m_cong m_ag
          (congrArg (·.prev_loss_end) m_sc) (congrArg (·.early_fin) m_rc))
        (fun _ => TcpLayerTopRowReads.rtoArmed_of_una_eq_max
          (by show marked.send.una = marked.send.max; rw [hmarked_send]; exact unaMax))
        (fun hold => TcpLayerTopRowReads.synRecvLost_of_same hold hmarked_state (by rw [m_cong])
          (by rw [m_cong]) (congrArg (·.next) hmarked_send) (congrArg (·.iss) hmarked_send)
          (congrArg (·.max) hmarked_send) (by rw [hproto']) (by rw [hproto']))
        (fun hold => TcpLayerTopRowReads.fw1SynCong_of_same hold hmarked_state
          (congrArg (·.una) hmarked_send) (congrArg (·.iss) hmarked_send) (by rw [m_cong])
          (by rw [m_ag]) (by rw [m_cong]) (congrArg (·.prev_loss_end) m_sc) (by rw [m_cong])
          (congrArg (·.next) hmarked_send) (by rw [hproto']) (by rw [hproto']))
        (congrArg (·.fin) m_recv)
        (fun o => TcpLayerTopRowReads.finPastIss_of_send o (fun f => hmarked_state ▸ f) hmarked_send)
        (fun o => TcpLayerTopRowReads.fastUnaLe_of_kept o hmarked_state (by rw [m_cong]) (by rw [m_cong]) (congrArg (·.una) hmarked_send))
    have hRd_after : RowReads marked inc2 :=
      { ka_off_probes := hRd_pre.ka_off_probes
        tw_probes_zero := hRd_pre.tw_probes_zero
        ecn_off_quiet := hRd_pre.ecn_off_quiet
        ecn_may_mark := hRd_pre.ecn_may_mark
        tw_no_handoff := fun htw => (notTw (hmarked_state ▸ htw)).elim
        challenge_sync := hRd_pre.challenge_sync
        syn_sent := fun hss => by
          have sf1 := hRd_pre.syn_sent hss
          exact
            { ack_far := sf1.ack_far
              unacked_zero := sf1.unacked_zero
              urgent_clear := sf1.urgent_clear
              no_kept_fin := sf1.no_kept_fin
              no_owed := sf1.no_owed
              ts_bytes_small := sf1.ts_bytes_small
              ts_bytes_at_le := sf1.ts_bytes_at_le
              prev_loss_zero := sf1.prev_loss_zero
              ece_clear := sf1.ece_clear
              hold_clear := sf1.hold_clear
              early_far := sf1.early_far
              bytes_zero := sf1.bytes_zero
              stamps_off := sf1.stamps_off
              probe_far := (m_psince_ss hss).trans sf1.probe_far
              our_syn := sf1.our_syn
              ecn_off := sf1.ecn_off
              active := sf1.active
              recover_iss := sf1.recover_iss
              handoff_sent := fun flight => by
                rw [hmarked_send] at flight
                have hUnaIss := (hRows.syn_una_iss_sync at_ row hslot four).1
                  (Or.inl (hmarked_state ▸ hss))
                rw [← hUnaIss, unaMax] at flight
                exact (Nat.lt_irrefl _ flight).elim
              not_fast := sf1.not_fast
              unsent_ts_offer := sf1.unsent_ts_offer }
        probe_sync := fun hf => by
          obtain ⟨hp1, hp2⟩ := hRd_pre.probe_sync hf
          exact ⟨by rw [m_ps]; exact hp1, fun ha => by rw [m_ps]; exact hp2 ha⟩
        crossing_taken := hRd_pre.crossing_taken
        crossing_awaited := hRd_pre.crossing_awaited
        unsent_wnd := hRd_pre.unsent_wnd
        unsent_crossing := hRd_pre.unsent_crossing
        awaited_syns := hRd_pre.awaited_syns
        reopened_settled := hRd_pre.reopened_settled
        fin_ack_owed := hRd_pre.fin_ack_owed
        awaited_fresh := hRd_pre.awaited_fresh
        synrecv_max := hRd_pre.synrecv_max
        awaited_open := hRd_pre.awaited_open
        awaited_quiet := hRd_pre.awaited_quiet
        syn_unseen := fun ntw =>
          TcpLayerTopRowSynUnacked.unseen_of_same (hRd_pre.syn_unseen ntw) rfl rfl rfl m_ps
        synack_head := hRd_pre.synack_head
        shift_off := hRd_pre.shift_off
        recv_fin_state := hRd_pre.recv_fin_state
        fin_past_iss := hRd_pre.fin_past_iss
        closing_no_text := hRd_pre.closing_no_text
        synack_ack := hRd_pre.synack_ack
        seat_reads := TcpLayerTopRowReads.seatReads_of_armed hmarked_state
          (congrArg (·.max) hmarked_send) (congrArg (·.iss) hmarked_send)
          m_isn hseated
        syn_recv_fresh := by
          intro hsr
          have h0 := hRd_pre.syn_recv_fresh hsr
          exact ⟨h0.mss_eq, h0.not_fast, h0.prev_loss_zero, h0.iw_cap, h0.early_far⟩
        rto_armed := hRd_pre.rto_armed
        syn_recv_lost := hRd_pre.syn_recv_lost
        fw1_syn_cong := TcpLayerTopRowReads.fw1SynCong_of_same hRd_pre.fw1_syn_cong
          rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        fast_una_le := TcpLayerTopRowReads.fastUnaLe_of_same hRd_pre.fast_una_le rfl rfl rfl }
    have hPath_after : RowPathCong marked inc2 := by
      have hp0 := hRec0.2.2.1
      have hv : TcpLayerTopRowPath.rowIpVersion marked = TcpLayerTopRowPath.rowIpVersion row := by
        unfold TcpLayerTopRowPath.rowIpVersion; rw [hmarked_ends]
      have ho : TcpLayerTopRowPath.rowOptions marked = TcpLayerTopRowPath.rowOptions row := by
        unfold TcpLayerTopRowPath.rowOptions; rw [m_ag]
      exact
        { path_sync := fun hf hntw rb k => by
            rw [hproto', hv, m_sc]
            exact hp0.path_sync (hmarked_state ▸ hf) (fun htw => hntw (hmarked_state.trans htw)) rb k
          mss_path := fun hf hntw hfar => by
            rw [ho, m_cong, m_sc]
            rw [m_sc] at hfar
            exact hp0.mss_path (hmarked_state ▸ hf) (fun htw => hntw (hmarked_state.trans htw)) hfar
          path_floor := fun hf hntw => by
            rw [m_sc]
            exact hp0.path_floor (hmarked_state ▸ hf) (fun htw => hntw (hmarked_state.trans htw)) }
    have m_send : marked.send = row.send := by
      rcases harm_unch with rfl | ⟨_, _, _, ha, _⟩ <;> [rfl; (dsimp only [marked, deferRow]; rw [ha])]
    have hSack_after : RowSackCong (runsLaw laws) marked inc2 :=
      TcpLayerTopRowSack.RowSackCong.of_append hRec0.2.2.2
        (fun hf => hmarked_state ▸ hf) (by rw [m_sack]) rfl htr_entry
        (fun e he _ => by simp only [List.mem_singleton] at he; subst he; dsimp only [entry]; exact nofun)
        (fun e he _ _ => by simp only [List.mem_singleton] at he; subst he; dsimp only [entry]; exact nofun)
        (congrArg (·.una) m_send) (Nat.le_of_eq (by rw [m_send])) (by rw [m_sack])
    have ⟨_, _, _, hat_s''⟩ := written
    have hRec_after : RecordsInv laws s'' cs' := by
      refine recordsInv_step hRec hcnt'' hother''
        (fun n hn => by dsimp only [cs']; unfold TcpLayerTopTimersTickReads.csAppend; exact ite_eq_right hn)
        hslot hat_s'' ?_
      intro hold_lr
      rw [hnm_marked]
      have hcs'_nm : cs' nm = pre ++ [inc2] := by
        change TcpLayerTopTimersTickReads.csAppend cs nm pre inc [.entry entry] nm = pre ++ [inc2]
        simp [TcpLayerTopTimersTickReads.csAppend, hinc2_ext]
      rw [hcs_nm] at hold_lr
      rw [hcs'_nm]
      exact hold_lr.of_snoc (ReopenKept.of_same hmarked_state hmarked_reopen (by
        change row.now.val ≤ marked.now.val
        rw [m_now]))
        (fun _ => ⟨hRecov_after, hRd_after, hPath_after, hSack_after⟩)
    have hAt_ev : r.At (r.clock l now) [callback, event] := by
      intro e he t' ht'
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl
      · exact hAt_cb callback (List.mem_singleton_self _) t' ht'
      · rw [sameEvent] at ht'
        cases ht'
        exact hEffClk
    have hOn_ev : OnTime r mid [event] (r.clock l now) (r.clock l now) := by
      rw [← hEffClk]
      apply TcpLayerTopCloseHelpers.onTime_of_close_abort_step
        hRel_mid.clock_inv hR_mid hRows_mid hClk_after hQ_after hR_mid_ev hRows_after
        (by rw [hs''_clk]) (by rw [hs''_clk])
        (TcpLayerTopFrameHost.active_before hStep (hmarked_state ▸ hlive))
        hStep.cs_nm hStep.cs'_nm hStep.cs'_other
        (fun n named => (TcpLayerTopFrameHost.names_after hStep n).mp named)
        hStep.agreed_eq ?_
        (Or.inl ⟨⟨[], by simp [hproto'], (fun _ h0 => by cases h0), (fun _ h0 => by cases h0)⟩,
          ⟨at_, marked, written, hmarked_state ▸ hlive, rfl, by rwa [hnm_marked]⟩⟩)
        (fun e he _ _ hf => by
          rw [List.mem_singleton] at he; subst he; rw [sameEvent] at hf; cases hf)
      intro j r' c hact
      rcases TcpLayerTopFrameHost.active_after hStep hRows_mid j r' c hact with
        ⟨hj, hr', hc⟩ | ⟨hne_j, hprev⟩
      · subst hj; subst hr'; subst hc
        exact Or.inl ⟨rfl, rfl, ⟨[], by simp [hproto'], fun _ h0 => by cases h0⟩, rfl⟩
      · exact Or.inr ⟨hne_j, TcpLayerTopFrameHost.other_id_ne j r' hne_j, hprev⟩
    have hPlus_after : TcpTopInvPlus mem laws config key s'' (l ++ [callback, event]) h := by
      rw [← hAfterLog_eq]
      exact ⟨hKept_mid_ev, hClk_after, hQ_after,
        ⟨cs', hR_mid_ev, ⟨hRows_after, hRec_after⟩, hnb_after, hdue_after⟩,
        hNoWire_after, hOpen_after⟩
    refine ⟨s'', [callback, event], hdef_eq, hPlus_after, hAt_ev, fun hrec => ?_⟩
    simpa only [mid, List.append_assoc, List.cons_append, List.nil_append] using hOn_ev (hOn_cb hrec)
  · -- Case 2: `canArmDeferredFirst = false` -> `armed = row`, `marked = deferRow row`, `cs` unchanged!
    have canArmF : canArmDeferredFirst row s.built.plan = false := Bool.eq_false_iff.mpr canArm
    have harm_spec := arm
    rw [TcpLayerTopTimersChosen.arm_deferred_first_spec, canArmF] at harm_spec
    simp only [Bool.false_eq_true, ↓reduceIte] at harm_spec
    obtain rfl := (ok_inj harm_spec).symm
    obtain ⟨_, _, _, hat_s''⟩ := written
    have hRec'' : RecordsInv laws s'' cs := by
      refine recordsInv_step hRec hcnt'' hother'' (fun _ _ => rfl) hslot hat_s'' ?_
      intro hold_lr
      exact hold_lr.of_kept (ReopenKept.of_same rfl rfl) (fun _ _ hr0 =>
        rowRecords_of_same_fields hr0 rfl (Nat.le_refl _) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          rfl rfl rfl rfl rfl rfl rfl
          (fun hss => (hr0.2.1.syn_sent hss).ack_far)
          (fun hss => (hr0.2.1.syn_sent hss).hold_clear)
          rfl rfl (fun old => TcpLayerTopRowReads.finAckOwed_of_same old rfl rfl rfl id)
          rfl rfl rfl (fun o => o.append_quiet (es := []) rfl rfl rfl rfl rfl rfl rfl (by simp) (by simp)) (fun u => u.of_same id rfl rfl rfl rfl rfl) id rfl rfl
          (fun o => TcpLayerTopRowReads.rtoArmed_of_same o rfl rfl rfl rfl rfl rfl (Nat.le_refl _)))
    exact ⟨s'', [callback], hdef_eq,
      ⟨hRel_mid.kept, hRel_mid.clock_inv, hRel_mid.host_queue,
        ⟨cs, hR_mid, ⟨hRows_mid, hRec''⟩, hnb_mid, hdue_mid⟩,
        hRel_mid.no_wire_close, hRel_mid.open_first⟩,
      hAt_cb, hOn_cb⟩

/-- **100% Unconditional** `timerRowDeferred_plus`: upgrades `timerRowDeferred_live` to `TcpTopInvPlus`
with zero residual hypotheses. -/
theorem timerRowDeferred_plus
    {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (at_ : Usize)
    (H : TcpTopInvPlus mem laws config key s l h)
    (prep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s'))
    (selected : s'.prepared = .Row at_)
    (H' : TcpTopInvPlus mem laws config key s' (l ++ es) h) :
    let m := tcpTakes mem
    let r := tcpHostForm config.receive_bytes key
    ∃ s'' es', m.LayerInst.deferred s' now = ok s'' ∧
      TcpTopInvPlus mem laws config key s'' (l ++ es ++ es') h ∧
      r.At (r.clock (l ++ es) now) es' ∧
      OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now) := by
  intro m r
  obtain ⟨hdef_at, row, hslot, hlive, hclk_le, hseat⟩ :=
    TcpLayerTopTimersRowDeferred.prepare_row_deferred_facts H.toRel prep selected
  -- The stored plan is the planner's for this row, as at emit (`prepare_row_origin_spec`).
  have planFlags := TcpLayerTopTimersRowEmitResidual.prepare_row_flag_facts laws now hd at_ row
    prep selected hslot
  obtain ⟨row1, hslot1, -, -, hspan1, -⟩ :=
    TcpLayerTopTimersRowEmit.prepare_row_origin_spec now hd at_ H.toRel prep selected H'.toRel
  have hrow : row1 = row := by
    obtain ⟨_, _, _, h1⟩ := hslot1
    obtain ⟨_, _, _, h2⟩ := hslot
    exact Option.some.inj (ok_inj (h1.symm.trans h2))
  rw [hrow] at hspan1
  exact deferred_row_plus now at_ row H' selected hslot hlive hclk_le hdef_at hseat planFlags hspan1

end RowDeferredPlus

/-! ## Section 4: Row Tick, `offerTail`, `Tcp.offer`, & `Layer.prepare` over `TcpTopInvPlus` -/

section RowTickOfferAndPreparePlus

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Unconditional `RowRecords` preservation across a calm `output.Conn.tick`
(`TickCalm` — neither user-timeout, TimeWait expiry, nor retransmit timer due). -/
theorem rowRecords_tick_calm
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {ro ao : Bool} {at_ : Usize} {row row1 : conn.Conn Bf Rn} {now : U64}
    (hsi : TcpLayerTopTimersTickSlot.SlotInv laws config key cs l now ro ao at_ row)
    (hft : HasFourTuple row.state)
    (hcalm : TcpLayerTopTimersTickCalm.TickCalm
      { row with now := if now > row.now then now else row.now } now)
    (hrun0 : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := if now > row.now then now else row.now } now = ok row1) :
    row1.state = row.state ∧ row1.reopen = row.reopen ∧ row.now.val ≤ row1.now.val ∧
    ∀ inc, RowRecords (runsLaw laws) row inc → RowRecords (runsLaw laws) row1 inc := by
  have hle : row.now.val ≤ now.val := hsi.row_now_le
  have hnow_bump : (if now > row.now then now else row.now) = now := by
    split
    · rfl
    · rename_i hng; have : ¬ row.now.val < now.val := hng
      exact UScalar.eq_of_val_eq (by omega)
  have hrun : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := now } now = ok row1 := by
    simpa only [hnow_bump] using hrun0
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hfr⟩ := hsi.slot_wf
  obtain ⟨_, a2, a3, a4, _, a6, _, _, _, _, _, _, _, _, _, _, a17, a18, a19, a20, _, _, _, _,
    _, a26, _⟩ := hfr hft
  have hidle : row.timers.idle.val = min row.keep_alive_at.val row.user_timeout_at.val ∧
      (row.idle = conn.Idle.Off →
        row.keep_alive_at = seq.FAR ∧ row.user_timeout_at = seq.FAR) ∧
      (row.idle = conn.Idle.On →
        row.keep_alive_at.val = keepAliveDeadline row ∧
        row.user_timeout_at.val = userTimeoutDeadline row) := by
    obtain ⟨e1, _, e3, e4⟩ := hsi.idle_deadlines_exact
    exact ⟨e1, fun hoff => ⟨(e3 hoff).1, (e3 hoff).2.1⟩, e4⟩
  have hspec := TcpLayerTopTimersTickRto.output_tick_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    { row with now := now } now (fun _ => a2)
    (by change row.send.una.val ≤ row.send.max.val; exact a3.trans a4)
    a6 a26.1 hsi.rtt_min_floor.2
    a17 a18 a19 a20 (by simpa [keepAliveDeadline, userTimeoutDeadline] using hidle)
  dsimp only at hspec
  rw [ite_eq_right (Nat.lt_irrefl _)] at hspec
  obtain ⟨row', htick, hearly, _, hwake⟩ := hspec
  obtain rfl := ok_inj (hrun.symm.trans htick)
  have hcalm' : TcpLayerTopTimersTickCalm.TickCalm { row with now := now } now := by
    simpa only [hnow_bump] using hcalm
  by_cases hw : row.timers.wake.val ≤ now.val ∧ row.timers.wake.val < seq.FAR.val
  · obtain ⟨hut, hfar, hret⟩ := hcalm'.2 hw
    obtain ⟨closed, rowI, hidl, _, hcf⟩ := hwake ⟨hw, hcalm'.1⟩
    obtain ⟨rI', hI'⟩ := TcpLayerTopTimersTickCalmIdle.idle_due_kept_of
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      ({ row with now := now, owes := true } : conn.Conn Bf Rn) now
      (fun _ => a2) (by simpa [keepAliveDeadline, userTimeoutDeadline] using hidle) ⟨hut, hfar⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj (hidl.symm.trans hI'))
    obtain ⟨hk, _⟩ := TcpLayerTopTimersTickCalmIdle.idle_due_kept
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      ({ row with now := now, owes := true } : conn.Conn Bf Rn) rowI now
      (fun _ => a2) (by simpa [keepAliveDeadline, userTimeoutDeadline] using hidle) hI'
    obtain ⟨row2, hstep, a', at', pt', wt', hack_s, _, _, hrow1⟩ := hcf rfl
    subst hrow1
    have hI_fields :
        rowI.state = row.state ∧ rowI.reopen = row.reopen ∧ rowI.now = now ∧
        rowI.send = row.send ∧ rowI.congestion = row.congestion ∧
        rowI.send_cold = row.send_cold ∧ rowI.retrans = row.retrans ∧
        rowI.karn = row.karn ∧ rowI.rtt = row.rtt ∧
        rowI.incarnation.last_send = row.incarnation.last_send ∧
        rowI.agreed = row.agreed ∧ rowI.ends = row.ends ∧
        rowI.keep_alive_ms = row.keep_alive_ms ∧
        rowI.probes_unanswered = row.probes_unanswered ∧
        rowI.ecn = row.ecn ∧ rowI.challenge = row.challenge ∧
        rowI.probe_answered = row.probe_answered ∧ rowI.recv = row.recv ∧
        rowI.recv_cold = row.recv_cold ∧ rowI.sacked = row.sacked ∧
        rowI.timers.retransmit = row.timers.retransmit ∧ rowI.timers.ack = row.timers.ack ∧
        rowI.opened = row.opened ∧ rowI.ack_owed = row.ack_owed ∧
        rowI.last_ack_sent = row.last_ack_sent ∧
        rowI.offer_timestamps = row.offer_timestamps := by
      rcases hk with rfl | ⟨_, r1, ka, ut, it, wt, hr1, rfl, _⟩
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;>
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨i_st, i_reop, i_now, i_send, i_cong, i_sc, i_ret, i_karn, i_rtt, i_ls,
      i_ag, i_ends, i_ka, i_pu, i_ecn, i_chal, i_pa, i_recv, i_rc, i_sack, i_tret, i_tack,
      i_open, i_ack, i_la, i_ot⟩ := hI_fields
    have i_buf : rowI.send_buffer = row.send_buffer := by
      rcases hk with rfl | ⟨_, r1, ka, ut, it, wt, hr1, rfl, _⟩
      · rfl
      · rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> rfl
    have i_isn : rowI.isn = row.isn := by
      rcases hk with rfl | ⟨_, r1, ka, ut, it, wt, hr1, rfl, _⟩
      · rfl
      · rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> rfl
    have noRto : ¬ (rowI.timers.retransmit.val ≤ now.val ∧
        rowI.timers.retransmit.val < seq.FAR.val) := by
      rw [i_tret]; exact hret
    rw [ite_eq_right noRto] at hstep
    subst row2
    refine ⟨i_st, i_reop, by rw [i_now]; exact hle, fun inc hr0 => ?_⟩
    refine rowRecords_of_same_fields (hhold := fun h => by rw [i_ecn]; exact h) hr0 i_st (by rw [i_now]; exact hle)
      i_send i_cong i_sc i_ret i_karn i_rtt i_ls i_ag i_ends i_ka i_pu
      (congrArg (·.enabled) i_ecn) (congrArg (·.ece_owed) i_ecn) i_chal i_pa i_recv i_rc i_sack
      (fun hss => ?_) (fun hss => ?_) i_open (congrArg (·.from_tw) i_reop)
      (fun old => by
        by_cases hd : rowI.timers.ack.val ≤ now.val ∧ rowI.timers.ack.val < seq.FAR.val
        · rw [ite_eq_left hd] at hack_s
          exact TcpLayerTopRowReads.finAckOwed_of_owed hack_s.1
        · rw [ite_eq_right hd] at hack_s
          exact TcpLayerTopRowReads.finAckOwed_of_same old i_st (congrArg (·.fin) i_recv)
            (hack_s.2.trans i_tack) (fun ho => hack_s.1.trans (i_ack.trans ho)))
      i_la
      (by unfold TcpLayerUser.connSynTimestampOffer; rw [i_sc, i_ot]) i_buf
      (fun o => o.append_quiet (es := []) i_st i_send i_tret
        (congrArg (·.timer_hold) i_ecn) (congrArg (·.first_handoff) i_ret)
        (congrArg (·.probe_since) i_ret) rfl (by simp) (by simp))
      (fun u => u.of_same (fun f => i_st ▸ f) (by rw [i_send]) (by rw [i_send])
        (congrArg (·.first_handoff) i_ret) (congrArg (·.una_since) i_ret) i_tret)
      (TcpLayerTopRowReads.tickAck_mono i_ack hack_s rfl)
      (congrArg (·.reduced_until) i_ecn) i_isn
      (fun o => TcpLayerTopRowReads.rtoArmed_of_same o i_st (congrArg (·.timer_hold) i_ecn)
        (congrArg (·.una) i_send) (congrArg (·.max) i_send) i_tret (congrArg (·.rto) i_rtt)
        (by rw [i_now]; exact hle))
    · have hss0 : row.state = .SynSent := i_st ▸ hss
      have hfar0 : rowI.timers.ack = seq.FAR := i_tack.trans (hr0.2.1.syn_sent hss0).ack_far
      have hnd : ¬ (rowI.timers.ack.val ≤ now.val ∧ rowI.timers.ack.val < seq.FAR.val) := by
        rw [hfar0]; exact fun h => Nat.lt_irrefl _ h.2
      rw [ite_eq_right hnd] at hack_s
      exact hack_s.2.trans hfar0
    · have hss0 : row.state = .SynSent := i_st ▸ hss
      exact (congrArg (·.timer_hold) i_ecn).trans (hr0.2.1.syn_sent hss0).hold_clear
  · have heq := hearly ⟨hw, hcalm'.1⟩
    subst heq
    refine ⟨rfl, rfl, hle, fun inc hr0 => ?_⟩
    exact rowRecords_of_same_fields hr0 rfl hle rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl
      (fun hss => (hr0.2.1.syn_sent hss).ack_far)
      (fun hss => (hr0.2.1.syn_sent hss).hold_clear)
      rfl rfl (fun old => TcpLayerTopRowReads.finAckOwed_of_same old rfl rfl rfl id)
      rfl rfl rfl (fun o => o.append_quiet (es := []) rfl rfl rfl rfl rfl rfl rfl (by simp) (by simp)) (fun u => u.of_same id rfl rfl rfl rfl rfl) id rfl rfl
      (fun o => TcpLayerTopRowReads.rtoArmed_of_same o rfl rfl rfl rfl rfl rfl hle)

/-- **100% Unconditional** `RowsInvPlus` upgrade of `tick_row_out_calm_with_records`. -/
theorem tick_row_out_calm_plus {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {at_ : Usize} {row : conn.Conn Bf Rn} {now : U64} {closed : Bool}
    {cs : Nat → List (Inc Msg)}
    (hRel : TcpTopRel mem laws config key s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rows : RowsInvPlus mem laws config key s cs l)
    (notBefore : NotBeforeInv mem laws s cs l) (due : DueInv mem laws s cs l)
    (hnow : s.clock = now)
    (hslot : SlotSome mem s at_ row)
    (hdue : TcpLayerTopTimersTickEarly.TickDue row now)
    (hcalm : TcpLayerTopTimersTickCalm.TickCalm
      { row with now := if now > row.now then now else row.now } now)
    (htick : Tcp.tick_row_for_take mem s at_ now = ok (closed, s')) :
    TcpLayerTopTimersTickRelOut.TickRowOut mem laws config key s l h at_ row now closed s' ∧
      TcpTopRel mem laws config key s' l h ∧ RowsInvPlus mem laws config key s' cs l ∧
      NotBeforeInv mem laws s' cs l ∧ DueInv mem laws s' cs l := by
  have H := TcpLayerTopTimersTickRelCalm.tick_row_out_calm_with_records hRel reads rows.1
    notBefore due hnow hslot hdue hcalm htick
  obtain ⟨_, back, hrd, hmut⟩ := laws.rows.1 s.rows at_
  have hmut' : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ =
      ok (some row, back) := by
    obtain ⟨_, _, _, hr⟩ := hslot
    rw [hrd] at hr; rw [hmut, ok_inj hr]
  have hsi := TcpLayerTopTimersTickSlot.slotInv_of_invs hRel.clock_inv hRel.host_queue
    rows.1 notBefore due hslot
  have hsi_now : TcpLayerTopTimersTickSlot.SlotInv laws config key cs l now
      s.reports_owed s.advice_owed at_ row := hnow ▸ hsi
  have hft := TcpLayerTopTimersTickRelCalm.hasFourTuple_of_due hsi_now hdue
  obtain ⟨row1, hrun⟩ := TcpLayerTopTimersTickRelCalm.output_tick_exists
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    now hsi_now hft
  have hrun0 := (TcpLayerTopTimersTickHost.output_tick_bumped
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row now).trans hrun
  have hwake : row.timers.wake.val ≤ now.val ∧ row.timers.wake.val < seq.FAR.val := by
    rcases hdue with hw | htw
    · exact hw
    · exact absurd htw hcalm.1
  have hrunT : TcpLayerTopTimersTickTake.TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row now row1 := by
    unfold TcpLayerTopTimersTickTake.TickRun
    simp only [hwake, true_or, ↓reduceIte]
    exact hrun0
  obtain ⟨hst, hreop, hrowNow, hrec_tr⟩ := rowRecords_tick_calm hsi_now hft hcalm hrun0
  have direct : TcpLayerTopTimersTickTake.backToListen row.state row1.state = false := by
    rw [hst, TcpLayerTopTimersTickRelOut.backToListen_same]
  have htick' := htick
  rw [TcpLayerTopTimersTickTake.tick_row_for_take_spec mem s at_ now row row1 back hmut' hrunT,
    direct] at htick'
  simp only [Bool.false_eq_true, ↓reduceIte] at htick'
  obtain ⟨_, hs'_eq⟩ := Prod.mk.inj (ok_inj htick')
  have hup := TcpLayerTopTimersTickHost.slotUpdate_raise (laws := laws) (row1 := row1) hmut'
  refine TcpLayerTopRowsInvPlusSteps.tick_row_out_calm_with_records_plus H rows.2 hslot ?_
  intro row' hslot' hold
  obtain ⟨_, _, _, hr'⟩ := hslot'
  rw [← hs'_eq] at hr'
  have hat1 : mem.fictionet_corelayerRowsSelf_RowsConnInst.row
      (TcpLayerTopTimersTickTake.raiseFlags row1 { s with rows := back (some row1) }).rows at_ =
      ok (some row1) := hup.at_row
  obtain rfl := Option.some.inj (ok_inj (hat1.symm.trans hr'))
  obtain ⟨_, _, hgen, _⟩ := TcpLayerTopTimersTickCalm.slotInv_tick_calm
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    hsi_now hft rfl hcalm hrun
  rw [TcpLayerTopRowsInvPlusSteps.recordId_of_generation hgen]
  exact hold.of_kept (ReopenKept.of_same hst hreop hrowNow) (fun inc _ => hrec_tr inc)

private theorem deferredRtoOrigin_snoc_timer_none (a : Agreed) (tr : List (Entry Msg)) (t : Nat)
    (hdef : deferredRtoOrigin a tr = none) :
    deferredRtoOrigin a (tr ++ [.timerExpired t]) = none := by
  unfold deferredRtoOrigin at hdef ⊢
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  dsimp only
  rw [hdef]

private theorem rtoAfter_snoc_timer_idle (a : Agreed) (tr : List (Entry Msg)) (t : Nat)
    (heo : earliestOutstanding a (proj tr) = none)
    (hdef : deferredRtoOrigin a tr = none) :
    rtoAfter tcpEndpointConfig.rto a (tr ++ [.timerExpired t]) =
      rtoAfter tcpEndpointConfig.rto a tr := by
  have hp : proj (tr ++ [.timerExpired t]) = proj tr := by
    unfold proj; rw [List.filterMap_append]; simp [Entry.event?]
  have hdef' := deferredRtoOrigin_snoc_timer_none a tr t hdef
  unfold rtoAfter
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  dsimp only [rtoStep, earliestRtoPosition]
  simp [hp, heo, hdef, hdef']

/-- **100% Unconditional** `RowsInvPlus` upgrade of `tick_row_out_ecn_release_with_last`
when `row.retrans.first_handoff = .None` (deriving `noRetry` directly from
`TcpLayerTopTimersTickRecordInputs.ecnRelease_no_rto_of_rowsInvPlus`). -/
theorem tick_row_out_ecn_release_plus {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {at_ : Usize} {row row1 : conn.Conn Bf Rn} {now : U64} {closed : Bool}
    {back : Option (conn.Conn Bf Rn) → Rw} {cs : Nat → List (Inc Msg)}
    (rel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInvPlus mem laws config key s cs l)
    (oldNotBefore : NotBeforeInv mem laws s cs l) (oldDue : DueInv mem laws s cs l)
    (clock : s.clock = now) (slot : SlotSome mem s at_ row)
    (read : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (some row, back))
    (release : TcpLayerTopTimersTickEcnShape.TickEcnRelease row now)
    (noHandoff : row.retrans.first_handoff = .None)
    (run : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := if now > row.now then now else row.now } now = ok row1)
    (tick : Tcp.tick_row_for_take mem s at_ now = ok (closed, s')) :
    TcpLayerTopTimersTickRelOut.TickRowOut mem laws config key s l h at_ row now closed s' ∧
    ∃ es, TcpTopRel mem laws config key s' (l ++ es) h ∧
      (tcpHostForm config.receive_bytes key).At now.val es ∧
      (∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e) ∧
      OnTime (tcpHostForm config.receive_bytes key) l es now.val now.val ∧
      TcpLayerTopTimersTickRelOut.TickFrame mem s s' at_ ∧
      ∃ cs',
        HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
          (toHostLog (l ++ es)) cs' ∧
        RowsInvPlus mem laws config key s' cs' (l ++ es) ∧
        NotBeforeInv mem laws s' cs' (l ++ es) ∧ DueInv mem laws s' cs' (l ++ es) ∧
        (∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) ∧
        row1.generation = row.generation ∧ SlotSome mem s' at_ row1 ∧
        (∃ pre inc, cs (slotRecordId at_ row) = pre ++ [inc] ∧
          ((row.state = .TimeWait ∧ cs' (slotRecordId at_ row) = pre ++ [inc]) ∨
          (row.state ≠ .TimeWait ∧ cs' (slotRecordId at_ row) =
            pre ++ [TcpLayerTopRecoverable.extendLast inc (.entry (.timerExpired now.val))]))) := by
  have noRetry := TcpLayerTopTimersTickRecordInputs.ecnRelease_no_rto_of_rowsInvPlus
    hRows slot (clock.symm ▸ release) noHandoff
  obtain ⟨out, es, keptRel, atNow, own, timed, frame, cs', reads', rows', notBefore', due',
    off, gen, slot1, lastLog⟩ :=
    TcpLayerTopTimersTickEcnRel.tick_row_out_ecn_release_with_last rel hR hRows.1 oldNotBefore
      oldDue clock slot read release noHandoff
      (fun inc hlast => by simpa only [clock] using noRetry inc hlast) run tick
  -- Extract field equalities of `row1` from `tick_ecn_shape`.
  have hold0 := TcpLayerTopTimersTickSlot.slotInv_of_invs rel.clock_inv rel.host_queue
    hRows.1 oldNotBefore oldDue slot
  have hle : row.now.val ≤ ({ row with now := if now > row.now then now else row.now } : conn.Conn Bf Rn).now.val := by
    change row.now.val ≤ (if now > row.now then now else row.now).val
    split
    · rename_i hg; have : row.now.val < now.val := hg; omega
    · exact le_refl _
  have hclk : ({ row with now := if now > row.now then now else row.now } : conn.Conn Bf Rn).now.val ≤ s.clock.val := by
    change (if now > row.now then now else row.now).val ≤ s.clock.val
    have := rel.clock_inv.row_now_le at_ row slot
    split
    · rw [clock]
    · exact this
  have hnow_le : row.now.val ≤ now.val := clock ▸ rel.clock_inv.row_now_le at_ row slot
  obtain ⟨hft, rowI, r2, a', at', pt', wt', hk, hr2, hack_s, _, _, hrow1⟩ :=
    TcpLayerTopTimersTickEcnShape.tick_ecn_shape
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      (TcpLayerTopTimersTickNow.slotInv_now_bump hold0 hle hclk) clock.symm release noHandoff run
  obtain ⟨mask, hm, _⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    { rowI with
      incarnation.timers := { rowI.timers with retransmit := seq.FAR },
      incarnation.ecn := { rowI.ecn with timer_hold := false } }
  have hr2eq : r2 = { rowI with
      incarnation.cold_mask := mask,
      incarnation.timers := { rowI.timers with retransmit := seq.FAR },
      incarnation.ecn := { rowI.ecn with timer_hold := false } } := ok_inj (hr2.symm.trans hm)
  have hI_fields :
      rowI.state = row.state ∧ rowI.reopen = row.reopen ∧ rowI.now = now ∧
      rowI.send = row.send ∧ rowI.congestion = row.congestion ∧
      rowI.send_cold = row.send_cold ∧ rowI.retrans = row.retrans ∧
      rowI.karn = row.karn ∧ rowI.rtt = row.rtt ∧
      rowI.incarnation.last_send = row.incarnation.last_send ∧
      rowI.agreed = row.agreed ∧ rowI.ends = row.ends ∧
      rowI.keep_alive_ms = row.keep_alive_ms ∧
      rowI.probes_unanswered = row.probes_unanswered ∧
      rowI.ecn = row.ecn ∧ rowI.challenge = row.challenge ∧
      rowI.probe_answered = row.probe_answered ∧ rowI.recv = row.recv ∧
      rowI.recv_cold = row.recv_cold ∧ rowI.sacked = row.sacked ∧
      rowI.timers.ack = row.timers.ack ∧ rowI.opened = row.opened ∧ rowI.ack_owed = row.ack_owed ∧
      rowI.last_ack_sent = row.last_ack_sent ∧
      rowI.offer_timestamps = row.offer_timestamps := by
    rcases hk with rfl | ⟨_, r_mid, ka, ut, it, wt, hr_mid, rfl, _⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rcases hr_mid with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;>
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨i_st, i_reop, i_now, i_send, i_cong, i_sc, i_ret, i_karn, i_rtt, i_ls,
    i_ag, i_ends, i_ka, i_pu, i_ecn, i_chal, i_pa, i_recv, i_rc, i_sack, i_tack,
    i_open, i_ack, i_la, i_ot⟩ := hI_fields
  have i_buf : rowI.send_buffer = row.send_buffer := by
    rcases hk with rfl | ⟨_, r_mid, ka, ut, it, wt, hr_mid, rfl, _⟩
    · rfl
    · rcases hr_mid with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> rfl
  have i_isn : rowI.isn = row.isn := by
    rcases hk with rfl | ⟨_, r_mid, ka, ut, it, wt, hr_mid, rfl, _⟩
    · rfl
    · rcases hr_mid with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> rfl
  have g_isn : row1.isn = row.isn := by rw [hrow1, hr2eq]; exact i_isn
  have g_st : row1.state = row.state := by rw [hrow1, hr2eq]; exact i_st
  have g_reop : row1.reopen = row.reopen := by rw [hrow1, hr2eq]; exact i_reop
  have g_now : row1.now = now := by rw [hrow1, hr2eq]; exact i_now
  have g_send : row1.send = row.send := by rw [hrow1, hr2eq]; exact i_send
  have g_cong : row1.congestion = row.congestion := by rw [hrow1, hr2eq]; exact i_cong
  have g_sc : row1.send_cold = row.send_cold := by rw [hrow1, hr2eq]; exact i_sc
  have g_ret : row1.retrans = row.retrans := by rw [hrow1, hr2eq]; exact i_ret
  have g_karn : row1.karn = row.karn := by rw [hrow1, hr2eq]; exact i_karn
  have g_rtt : row1.rtt = row.rtt := by rw [hrow1, hr2eq]; exact i_rtt
  have g_ls : row1.incarnation.last_send = row.incarnation.last_send := by rw [hrow1, hr2eq]; exact i_ls
  have g_ag : row1.agreed = row.agreed := by rw [hrow1, hr2eq]; exact i_ag
  have g_ends : row1.ends = row.ends := by rw [hrow1, hr2eq]; exact i_ends
  have g_ka : row1.keep_alive_ms = row.keep_alive_ms := by rw [hrow1, hr2eq]; exact i_ka
  have g_pu : row1.probes_unanswered = row.probes_unanswered := by rw [hrow1, hr2eq]; exact i_pu
  have g_ecn_en : row1.ecn.enabled = row.ecn.enabled := by rw [hrow1, hr2eq]; exact congrArg (·.enabled) i_ecn
  have g_ecn_ece : row1.ecn.ece_owed = row.ecn.ece_owed := by rw [hrow1, hr2eq]; exact congrArg (·.ece_owed) i_ecn
  have g_ecn_hold : row1.ecn.timer_hold = false := by rw [hrow1, hr2eq]
  have g_tret : row1.timers.retransmit = seq.FAR := by rw [hrow1, hr2eq]
  have g_chal : row1.challenge = row.challenge := by rw [hrow1, hr2eq]; exact i_chal
  have g_pa : row1.probe_answered = row.probe_answered := by rw [hrow1, hr2eq]; exact i_pa
  have g_recv : row1.recv = row.recv := by rw [hrow1, hr2eq]; exact i_recv
  have g_rc : row1.recv_cold = row.recv_cold := by rw [hrow1, hr2eq]; exact i_rc
  have g_sack : row1.sacked = row.sacked := by rw [hrow1, hr2eq]; exact i_sack
  have g_open : row1.opened = row.opened := by rw [hrow1, hr2eq]; exact i_open
  have g_la : row1.last_ack_sent = row.last_ack_sent := by rw [hrow1, hr2eq]; exact i_la
  have g_buf : row1.send_buffer = row.send_buffer := by rw [hrow1, hr2eq]; exact i_buf
  have g_red : row1.ecn.reduced_until = row.ecn.reduced_until := by
    rw [hrow1, hr2eq]; exact congrArg (·.reduced_until) i_ecn
  have g_ackm : row.ack_owed = true → row1.ack_owed = true :=
    TcpLayerTopRowReads.tickAck_mono (by rw [hr2eq]; exact i_ack) hack_s (by rw [hrow1])
  have g_offer : TcpLayerUser.connSynTimestampOffer row1 = TcpLayerUser.connSynTimestampOffer row := by
    unfold TcpLayerUser.connSynTimestampOffer; rw [g_sc]; rw [hrow1, hr2eq]; dsimp only; rw [i_ot]
  have g_fao : FinAckOwed row → FinAckOwed row1 := fun old => by
    by_cases hd : r2.timers.ack.val ≤ now.val ∧ r2.timers.ack.val < seq.FAR.val
    · rw [ite_eq_left hd] at hack_s
      apply TcpLayerTopRowReads.finAckOwed_of_owed
      rw [hrow1]; exact hack_s.1
    · rw [ite_eq_right hd] at hack_s
      have hr2_tack : r2.timers.ack = row.timers.ack := by rw [hr2eq]; exact i_tack
      have hr2_ack : r2.ack_owed = row.ack_owed := by rw [hr2eq]; exact i_ack
      refine TcpLayerTopRowReads.finAckOwed_of_same old g_st (congrArg (·.fin) g_recv) ?_ ?_
      · rw [hrow1]; exact hack_s.2.trans hr2_tack
      · intro ho; rw [hrow1]; exact hack_s.1.trans (hr2_ack.trans ho)
  have g_ack_ss : ∀ inc, RowRecords (runsLaw laws) row inc →
      row1.state = .SynSent → row1.timers.ack = seq.FAR := by
    intro inc hr0 hss
    have hss0 : row.state = .SynSent := g_st ▸ hss
    have hr2_ack : r2.timers.ack = seq.FAR := by
      rw [hr2eq]; exact i_tack.trans (hr0.2.1.syn_sent hss0).ack_far
    have hnd : ¬ (r2.timers.ack.val ≤ now.val ∧ r2.timers.ack.val < seq.FAR.val) := by
      rw [hr2_ack]; exact fun h0 => Nat.lt_irrefl _ h0.2
    rw [ite_eq_right hnd] at hack_s
    rw [hrow1]
    exact hack_s.2.trans hr2_ack
  have hRecords' : RecordsInv laws s' cs' := by
    refine TcpLayerTopRowsInvPlusSteps.recordsInv_of_tickFrame hRows.2 frame slot slot1 off ?_
    intro old
    rw [TcpLayerTopRowsInvPlusSteps.recordId_of_generation gen]
    obtain ⟨pre, inc, lastOld, cases⟩ := lastLog
    have hlast_some : (cs (slotRecordId at_ row)).getLast? = some inc := by rw [lastOld]; simp
    have hr0 : RowRecords (runsLaw laws) row inc := old.last inc hlast_some
    rw [lastOld] at old
    rcases cases with ⟨_, lastNew⟩ | ⟨_, lastNew⟩
    · rw [lastNew]
      exact old.of_snoc (ReopenKept.of_same g_st g_reop (by rw [g_now]; exact hnow_le)) (fun _ =>
        rowRecords_of_same_fields (hhold := fun _ => g_ecn_hold) hr0 g_st (by rw [g_now]; exact hnow_le)
          g_send g_cong g_sc g_ret g_karn g_rtt g_ls g_ag g_ends g_ka g_pu
          g_ecn_en g_ecn_ece g_chal g_pa g_recv g_rc g_sack
          (g_ack_ss inc hr0) (fun _ => g_ecn_hold)
          g_open (congrArg (·.from_tw) g_reop) g_fao g_la g_offer g_buf
          (fun o => TcpLayerTopRowRecovery.DeferredOriginRowInv.of_none
            (by rw [g_ret]; exact noHandoff) g_tret o.syn_prefix_sync)
          (fun _ => TcpLayerTopRowRecovery.UnaSinceFar.of_disarmed g_tret)
          g_ackm g_red g_isn
          (fun _ => TcpLayerTopRowReads.rtoArmed_of_idle
            (by rw [g_send]; exact Nat.le_of_not_lt release.2.2.2.2.1)))
    · rw [lastNew]
      refine old.of_snoc (ReopenKept.of_same g_st g_reop (by rw [g_now]; exact hnow_le)) (fun _ => ?_)
      set inc' := TcpLayerTopRecoverable.extendLast inc (.entry (.timerExpired now.val))
      have hinc'_ag : inc'.agreed = inc.agreed := rfl
      have hinc'_ent : entries inc'.log = entries inc.log ++ [.timerExpired now.val] := by
        show entries (TcpLayerTopFrame.Inc.appendOwn inc [.entry (.timerExpired now.val)]).log = _
        rw [TcpLayerTopFrame.appendOwn_entries]; rfl
      have hinc'_proto : inc'.proto = inc.proto := by
        change proj (entries inc'.log) = proj (entries inc.log)
        rw [hinc'_ent]; unfold proj; rw [List.filterMap_append]; simp [Entry.event?]
      obtain ⟨_, _, _, _, _, _, hsack_wf, _, _, _, _, _, _, _, _, hft_wf⟩ :=
        hRows.1.slot_wf at_ row slot
      obtain ⟨_, issUna, unaNext, nextMax, _, flightLe, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, inc0, last0, rmi0, _⟩ := hft_wf hft
      rw [hlast_some] at last0
      obtain rfl := Option.some.inj last0
      have huna_max_le : row.send.una.val ≤ row.send.max.val := unaNext.trans nextMax
      have hnot_lt : ¬ row.send.una.val < row.send.max.val := release.2.2.2.2.1
      have huna_max : row.send.una = row.send.max := UScalar.eq_of_val_eq (by omega)
      have heo : earliestOutstanding inc.agreed inc.proto = none := by
        rw [TcpLayerTopTimersTickRow.earliestOutstanding_of_row rmi0 hft issUna huna_max_le flightLe,
          ite_eq_right hnot_lt]
      have heo' : earliestOutstanding inc.agreed (proj (entries inc.log)) = none := heo
      have hdef0 : deferredRtoOrigin inc.agreed (entries inc.log) = none :=
        (hr0.1.handoff_sync hft huna_max).2 noHandoff
      have ⟨hrec0, hrd0, hpath0, _⟩ := hr0
      refine ⟨?_, ?_, ?_, ?_⟩
      · -- `RowRecovery row1 inc'`
        refine
          { newreno_sync := fun _ hsyn => by
              rw [g_send, g_cong]
              rw [g_send] at hsyn
              rw [hinc'_ag, hinc'_ent, TcpLayerTopRowRecovery.newRenoRecoveryEnd_snoc_timer]
              simp only [heo', Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
              exact hrec0.newreno_sync hft hsyn
            limited_sync := fun _ _ _ _ => by
              rw [hinc'_ag, hinc'_ent, TcpLayerTopRowRecovery.limitedSent_snoc_timer]
              exact Nat.zero_le _
            retrans_origin_sync := fun _ hfl => by
              rw [g_send] at hfl; exact (hnot_lt hfl).elim
            rto_sync := fun _ hsyn rp hrp => by
              rw [g_send, g_cong]
              rw [g_send] at hsyn
              rw [hinc'_ag, hinc'_ent, TcpLayerTopRowRecovery.rtoRecoveryPoint_snoc_timer] at hrp
              simp only [heo', Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hrp
              exact hrec0.rto_sync hft hsyn rp hrp
            handoff_sync := fun _ _ => by
              rw [g_ret, noHandoff]
              refine ⟨(fun hd => nomatch hd), fun _ => ?_⟩
              rw [hinc'_ag, hinc'_ent]
              exact deferredRtoOrigin_snoc_timer_none inc.agreed (entries inc.log) now.val hdef0
            syn_resent_timeout := fun hss hsyns => by
              rw [hinc'_proto] at hsyns
              rw [g_cong]
              exact hrec0.syn_resent_timeout (g_st ▸ hss) hsyns
            karn_before :=
              TcpLayerTopRowRecovery.karnBefore_snoc hrec0.karn_before
                (fun hf => g_st ▸ hf) (congrArg (·.stamps) g_ag) g_karn
                (congrArg (·.una) g_send) (congrArg (·.max) g_send)
                hinc'_ag hinc'_ent (fun _ _ h => by cases h)
            rto_est_sync := fun _ => by
              rw [g_rtt, hinc'_ag, hinc'_ent, rtoAfter_snoc_timer_idle inc.agreed (entries inc.log) now.val heo hdef0]
              exact hrec0.rto_est_sync hft
            last_send_sync := fun _ t0 ht0 => by
              unfold TcpLayerTopRowRecovery.lastTextSendAt at ht0
              change ((txs inc'.proto).filter _).getLast?.map _ = some t0 at ht0
              rw [hinc'_proto] at ht0
              rw [g_ls]
              exact hrec0.last_send_sync hft t0 ht0
            karn_after := TcpLayerTopRowRecovery.karnAfter_snoc hrec0.karn_after
              (fun hf => g_st ▸ hf) (congrArg (·.stamps) g_ag) g_karn
              (congrArg (·.una) g_send) (congrArg (·.max) g_send)
              hinc'_ag hinc'_ent (fun _ _ h => by cases h)
            deferred_origin := fun _ => TcpLayerTopRowRecovery.DeferredOriginRowInv.of_none
              (by rw [g_ret]; exact noHandoff) g_tret
              (by
                rw [hinc'_ag, hinc'_ent]
                exact TcpLayerTopRowRecovery.syn_prefix_sync_snoc_timer _ _ _
                  (hrec0.deferred_origin hft).syn_prefix_sync)
            una_since_far := TcpLayerTopRowRecovery.UnaSinceFar.of_disarmed g_tret
            flight_cover := TcpLayerTopRowRecovery.flightCover_of_same hrec0.flight_cover
              (fun hf => g_st ▸ hf) g_send (by rw [g_sc]) hinc'_ag ⟨_, hinc'_ent⟩
            resent_sync := hrec0.resent_sync.timer_idle (fun hf => g_st ▸ hf)
              (congrArg (·.iss) g_send) (congrArg (·.una) g_send) (congrArg (·.max) g_send) (by rw [g_sc]) (by rw [g_cong])
              (Nat.le_of_eq (by rw [huna_max])) heo' hinc'_ag hinc'_ent (fun _ h => by cases h) }
      · -- `RowReads row1 inc'`
        exact RowReads.of_same hrd0 g_st g_ka g_pu (congrArg (·.ecn) g_ag) g_ecn_ece
          (congrArg (·.first_handoff) g_ret) (by rw [g_now]; exact hnow_le) g_chal
          hinc'_ag [.timerExpired now.val] hinc'_ent
          (TcpLayerTopRowReads.ecnMayMarkReady_of_same g_st (congrArg (·.iss) g_send) (congrArg (·.max) g_send))
          (by rw [hinc'_proto]; exact id)
          (fun _ hss => by
            have hss0 : row.state = .SynSent := g_st ▸ hss
            have sf0 := hrd0.syn_sent hss0
            exact
              { ack_far := g_ack_ss inc hr0 hss
                unacked_zero := by rw [g_recv]; exact sf0.unacked_zero
                urgent_clear := by rw [g_rc]; exact sf0.urgent_clear
                no_kept_fin := by rw [g_recv, g_rc]; exact sf0.no_kept_fin
                no_owed := by rw [hinc'_ag, hinc'_proto]; exact sf0.no_owed
                ts_bytes_small := by rw [g_sc]; exact sf0.ts_bytes_small
                ts_bytes_at_le := by rw [g_sc, g_now]; exact le_trans sf0.ts_bytes_at_le hnow_le
                prev_loss_zero := by rw [g_sc]; exact sf0.prev_loss_zero
                ece_clear := by rw [g_ecn_ece]; exact sf0.ece_clear
                hold_clear := g_ecn_hold
                early_far := by rw [g_rc]; exact sf0.early_far
                bytes_zero := fun t => by rw [hinc'_proto]; exact sf0.bytes_zero t
                stamps_off := by rw [g_ag]; exact sf0.stamps_off
                probe_far := by rw [g_ret]; exact sf0.probe_far
                our_syn := TcpLayerTopRowReads.ourSynIss_of_same sf0.our_syn
                  (congrArg (·.iss) g_send) (congrArg (·.max) g_send) (by rw [hinc'_proto])
                ecn_off := by rw [g_ag]; exact sf0.ecn_off
                active := by rw [g_open]; exact sf0.active
                recover_iss := by rw [g_cong, g_send]; exact sf0.recover_iss
                handoff_sent := by rw [g_send, g_ret]; exact sf0.handoff_sent
                not_fast := by rw [g_cong]; exact sf0.not_fast
                unsent_ts_offer := by rw [g_send, g_sc]; exact sf0.unsent_ts_offer })
          (fun hold_pr => TcpLayerTopRowReads.probeSync_of_same hold_pr g_st
            (congrArg (·.probe_seen) g_ret) g_pa
            (by simp [TcpLayerTopRowReads.effProbeAny, hinc'_ag, hinc'_proto]))
          (fun hold_ct => TcpLayerTopRowReads.crossingTaken_of_same hold_ct g_st
            (congrArg (·.crossing) g_sc) (by rw [hinc'_proto]) (by rw [hinc'_proto]; exact id))
          (fun hold_ca => TcpLayerTopRowReads.crossingAwaited_of_same hold_ca g_st
            (congrArg (·.crossing) g_sc) (by rw [hinc'_proto]) (by rw [hinc'_proto]; exact id))
          (fun hold_uw => TcpLayerTopRowReads.unsentWnd_of_same hold_uw g_st g_send
            (congrArg (·.next) g_recv) (congrArg (·.edge) g_recv))
          (fun hold_uc => TcpLayerTopRowReads.unsentCrossing_of_same hold_uc g_st g_send
            (congrArg (·.crossing) g_sc))
          (fun hold_as => TcpLayerTopRowReads.awaitedSyns_of_same hold_as g_st
            (congrArg (·.crossing) g_sc) (by rw [hinc'_proto])
            (fun s => ⟨TcpLayerTopRowReads.peerSynIrs_of_same s.1 (congrArg (·.irs) g_recv) (by rw [hinc'_proto]),
              TcpLayerTopRowReads.ourSynIss_of_same s.2 (congrArg (·.iss) g_send)
                (congrArg (·.max) g_send) (by rw [hinc'_proto])⟩))
          (fun hold_rs => TcpLayerTopRowReads.reopenedSettled_of_same hold_rs g_st
            (congrArg (·.from_tw) g_reop) (congrArg (·.crossing) g_sc))
          g_fao
          (fun hold_af => TcpLayerTopRowReads.awaitedFresh_of_same hold_af g_st
            (congrArg (·.crossing) g_sc) (congrArg (·.stamps) g_ag) g_offer g_la
            (congrArg (·.next) g_recv) (congrArg (·.irs) g_recv)
            (congrArg (·.ts_bytes) g_sc) (congrArg (·.ts_bytes_at) g_sc)
            (by rw [g_now]; exact hnow_le) (by rw [hinc'_proto])
            (fun t => by rw [hinc'_proto]) (by rw [hinc'_ag, hinc'_proto])
            (by rw [hinc'_proto]))
          (fun hold_sm => TcpLayerTopRowReads.synRecvMaxLe_of_same hold_sm g_st
            (congrArg (·.iss) g_send) (congrArg (·.max) g_send))
          (fun hold => TcpLayerTopRowReads.awaitedOpen_of_same hold g_st
            (congrArg (·.crossing) g_sc) (congrArg (·.scaling) g_ag)
            (congrArg (·.send_shift) g_ag) (by rw [hinc'_proto]; exact id))
          (fun hold => TcpLayerTopRowReads.awaitedQuiet_of_same hold g_st
            (congrArg (·.crossing) g_sc) (by rw [hinc'_proto]) g_ecn_ece (by rw [hinc'_proto]))
          (fun u => TcpLayerTopRowSynUnacked.unseen_of_same u g_st (congrArg (·.iss) g_send)
            (congrArg (·.una) g_send) (congrArg (·.probe_seen) g_ret))
          (fun hd => TcpLayerTopRowSynUnacked.owedHead_of_log hd hinc'_ag hinc'_proto)
          (fun hold => TcpLayerTopRowReads.shiftOff_of_agreed hold g_st g_ag)
          (fun hold_cn => TcpLayerTopRowReads.closingNoText_of_same hold_cn g_st
            (congrArg (·.una) g_send) (congrArg (·.iss) g_send) (congrArg (·.len) g_buf))
          (fun hold => TcpLayerTopRowReads.synAckAck_of_step hold g_st
            (fun h => by rw [hinc'_ag, hinc'_proto] at h; exact h)
            (congrArg (·.max) g_send) (congrArg (·.iss) g_send) g_ackm (congrArg (·.una) g_send))
          (fun hold => TcpLayerTopRowReads.seatReads_of_same hold g_st
            (congrArg (·.max) g_send) (congrArg (·.iss) g_send) g_red g_isn
            (congrArg (·.first_handoff) g_ret)
            (fun _ _ _ h _ => by rw [release.2.2.2.2.2] at h; cases h))
          (fun hold => TcpLayerTopRowReads.synRecvFresh_of_kept hold g_st g_cong g_ag
            (congrArg (·.prev_loss_end) g_sc) (congrArg (·.early_fin) g_rc))
          (fun _ => TcpLayerTopRowReads.rtoArmed_of_idle
            (by rw [g_send]; exact Nat.le_of_not_lt release.2.2.2.2.1))
          (fun hold => TcpLayerTopRowReads.synRecvLost_of_same hold g_st (by rw [g_cong])
            (by rw [g_cong]) (congrArg (·.next) g_send) (congrArg (·.iss) g_send)
            (congrArg (·.max) g_send) (by rw [hinc'_proto]) (by rw [hinc'_proto]))
          (fun hold => TcpLayerTopRowReads.fw1SynCong_of_same hold g_st
            (congrArg (·.una) g_send) (congrArg (·.iss) g_send) (by rw [g_cong])
            (by rw [g_ag]) (by rw [g_cong]) (congrArg (·.prev_loss_end) g_sc) (by rw [g_cong])
            (congrArg (·.next) g_send) (by rw [hinc'_proto]) (by rw [hinc'_proto]))
          (congrArg (·.fin) g_recv)
          (fun o => TcpLayerTopRowReads.finPastIss_of_send o (fun f => g_st ▸ f) g_send)
          (fun o => TcpLayerTopRowReads.fastUnaLe_of_kept o g_st (by rw [g_cong]) (by rw [g_cong]) (congrArg (·.una) g_send))
      · -- `RowPathCong row1 inc'`
        have hv : TcpLayerTopRowPath.rowIpVersion row1 = TcpLayerTopRowPath.rowIpVersion row := by
          unfold TcpLayerTopRowPath.rowIpVersion; rw [g_ends]
        have ho : TcpLayerTopRowPath.rowOptions row1 = TcpLayerTopRowPath.rowOptions row := by
          unfold TcpLayerTopRowPath.rowOptions; rw [g_ag]
        exact
          { path_sync := fun _ hntw rb k => by
              rw [g_sc, hv, hinc'_proto]; rw [g_st] at hntw
              exact hpath0.path_sync hft hntw rb k
            mss_path := fun _ hntw hfar => by
              rw [g_cong, ho, g_sc]; rw [g_st] at hntw; rw [g_sc] at hfar
              exact hpath0.mss_path hft hntw hfar
            path_floor := fun _ hntw => by
              rw [g_sc]; rw [g_st] at hntw
              exact hpath0.path_floor hft hntw }
      · -- `RowSackCong (runsLaw laws) row1 inc'`
        refine { sack_board := fun _ rn hrn p hp1 hp2 => ?_
                 sack_right := fun _ blk hb => ?_
                 sack_above := fun _ rn hrn _ p hp1 hp2 => ?_
                 sack_hist := fun _ blk hb => ?_ }
        · rw [g_sack] at hrn
          obtain ⟨hlo, hhi⟩ := hsack_wf.within rn hrn
          exact absurd (lt_of_le_of_lt (le_trans hlo hp1) (lt_of_lt_of_le hp2 hhi)) hnot_lt
        · rw [hinc'_ag, hinc'_ent, TcpLayerTopRowSack.sackedBlocks_timeout] at hb
          cases hb
        · rw [g_sack] at hrn
          obtain ⟨hlo, hhi⟩ := hsack_wf.within rn hrn
          exact absurd (lt_of_le_of_lt (le_trans hlo hp1) (lt_of_lt_of_le hp2 hhi)) hnot_lt
        · rw [hinc'_ag, hinc'_ent, TcpLayerTopRowSack.sackedBlocks_timeout] at hb
          cases hb
  exact ⟨out, es, keptRel, atNow, own, timed, frame, cs', reads', ⟨rows', hRecords'⟩,
    notBefore', due', off, gen, slot1, lastLog⟩

private theorem saved_flight_from_log_local {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {l : List (CallsEv Msg)} {nm : Nat} {r : conn.Conn Bf Rn} {inc : Inc Msg}
    (hrm : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm r inc)
    (valid : inc.Ok cfgOf secret 0 tcpEndpointConfig)
    (four : HasFourTuple r.state) (opened : established inc.agreed inc.proto = true)
    (fast : r.congestion.recovery = .Fast) : r.send_cold.loss_flight.val ≤ 1073741821 := by
  obtain ⟨_, _, _, _, _, fastEq, recovery, episodeSync, _⟩ := hrm.cong_sync four opened
  have active : (lossEpisode inc.agreed (entries inc.log)).1.isSome = true := by
    rcases fastEq.mp fast with recovering | episode
    · exact recovery recovering
    · exact episode
  obtain ⟨ep, recorded⟩ := Option.isSome_iff_exists.mp active
  have saved := (episodeSync ep recorded).2.1
  obtain ⟨before, _, _, occurrence, readFlight⟩ :=
    TcpLayerTopTimersTickRtoRmiLog.lossEpisode_flight_source inc.agreed (entries inc.log) recorded
  obtain ⟨_, log⟩ := TcpProtoSpec.SendStream.prefixes_split occurrence
  obtain ⟨net, _, _, endpoint⟩ := valid
  have wire := endpoint.2.2.2.2.1
  have beforeEvents : ∀ pe ∈ withPrefix (proj before), EventOk net (cfgOf secret) inc.agreed pe := by
    intro pe member
    apply wire.2.2.2.2.2.2.2.2.2.2
    rw [log, TcpProtoSpec.SendStream.proj_append]
    exact TcpProtoSpec.SendStream.withPrefix_append_mem member
  rw [← saved, readFlight]
  unfold flightSize
  dsimp only
  split
  · rename_i selected
    have width := TcpLayerTopDataUserHelpers.sndFlight_le_window_max_of_eventOk beforeEvents selected
    have control : (if (ourFinSeq (proj before)).isSome then (1 : Nat) else 0) ≤ 1 := by
      split <;> decide
    exact width.trans (by omega)
  · omega

private theorem owedReplies_cw_nil (cr : Bool) (t : Nat) (a : Agreed) (p : List Event)
    (h : owedReplies a p = []) :
    owedReplies a (TcpLayerTopTimersTickRtoRmiQuiet.cwOpt cr t p) = [] := by
  cases cr with
  | false => exact h
  | true =>
    show owedReplies a (p ++ [Event.cwndReduced t]) = []
    unfold owedReplies at h ⊢
    rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append, List.foldl_cons,
      List.foldl_nil, h]
    rfl

private theorem synAck_mem_cw {cr : Bool} {t : Nat} {a : Agreed} {p : List Event}
    (h : Reply.synAck ∈ owedReplies a (TcpLayerTopTimersTickRtoRmiQuiet.cwOpt cr t p)) : Reply.synAck ∈ owedReplies a p := by
  cases cr with
  | false => exact h
  | true => exact TcpLayerTopRowSynUnacked.mem_snoc_noRx (e := Event.cwndReduced t) rfl h

private theorem synAckHeadLog_cw (cr : Bool) (t : Nat) (a : Agreed) (p : List Event)
    (old : TcpLayerTopRowSynUnacked.SynAckHeadLog a p) :
    TcpLayerTopRowSynUnacked.SynAckHeadLog a (TcpLayerTopTimersTickRtoRmiQuiet.cwOpt cr t p) := by
  cases cr with
  | false => exact old
  | true =>
    show TcpLayerTopRowSynUnacked.SynAckHeadLog a (p ++ [Event.cwndReduced t])
    exact TcpLayerTopRowSynUnacked.head_snoc_quiet rfl rfl (fun _ _ => nofun) old

private theorem effProbeAny_cw (cr : Bool) (t : Nat) (a : Agreed) (p : List Event) :
    TcpLayerTopRowReads.effProbeAny a (TcpLayerTopTimersTickRtoRmiQuiet.cwOpt cr t p) =
      TcpLayerTopRowReads.effProbeAny a p := by
  cases cr with
  | false => rfl
  | true =>
    unfold TcpLayerTopRowReads.effProbeAny
    show (withPrefix (p ++ [Event.cwndReduced t])).any _ = _
    rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.any_append]
    simp

private theorem lt32_ofNat_local {a b : Nat} (h : a < b) (hd : b - a < 2147483648) :
    lt32 (UInt32.ofNat a) (UInt32.ofNat b) = true := by
  rw [TcpLayerArrive.lt32_nat]
  simp only [UInt32.toNat_ofNat', decide_eq_true_eq]
  have h32 : (2 : Nat) ^ 32 = 4294967296 := by decide
  rw [h32]
  omega

private theorem tick_rto_extra_preserved
    {r rowI r2 row : conn.Conn Bf Rn} {now at' pt' wt' : U64} {a' : Bool}
    (hk : TcpLayerTopTimersTickCalmIdle.IdleKept
      ({ ({ r with now := now } : conn.Conn Bf Rn) with owes := true } : conn.Conn Bf Rn)
      rowI now)
    (hrto_run : output.Conn.retransmit_timeout mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst rowI now = ok r2)
    (hrow_eq : row = { r2 with
      incarnation.ack_owed := a',
      incarnation.timers := { r2.timers with ack := at', persist := pt', wake := wt' } })
    (hlt : r.send.una.val < r.send.max.val)
    (hdiff : r.send.max.val - r.send.una.val ≤ 1073741826)
    (hmss : r.congestion.mss.val ≤ 65535)
    (hcfg : r.rtt_config = { granularity := 1#u64, initial_rto := 1000#u64,
                             minimum := 1000#u64, maximum := some 60000#u64 })
    (hvalid : (RttProofs.config r.rtt_config).Valid)
    (hbounded : (RttProofs.tcp r.rtt).Bounded)
    (hrto_lo : 1000 ≤ r.rtt.rto.val)
    (hrto_hi : r.rtt.rto.val ≤ 60000)
    (noR2 : ¬ TcpLayerTopTimersTickRtoShape.RtoR2Hit r now) :
    row.incarnation.last_send = r.incarnation.last_send ∧
    row.send_cold.path_mss = r.send_cold.path_mss ∧
    row.send_cold.crossing = r.send_cold.crossing ∧
    row.retrans.probe_seen = r.retrans.probe_seen ∧
    row.retrans.first_handoff = r.retrans.first_handoff ∧
    row.send_cold.largest_flight_segment = r.send_cold.largest_flight_segment := by
  have hI_extra : rowI.send = r.send ∧ rowI.congestion = r.congestion ∧
      rowI.rtt_config = r.rtt_config ∧ rowI.rtt = r.rtt ∧
      rowI.incarnation.last_send = r.incarnation.last_send ∧
      rowI.send_cold = r.send_cold ∧ rowI.retrans = r.retrans := by
    rcases hk with rfl | ⟨_, r_mid, _, _, _, _, hr_mid, rfl, _⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rcases hr_mid with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;>
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have noR2AfterIdle : ¬ TcpLayerTopTimersTickRtoShape.RtoR2Hit rowI now := fun reached =>
    noR2 ((TcpLayerTopTimersTickRtoShape.rtoR2Hit_idleKept hk).mp reached)
  obtain ⟨rtoOut, hrtoSpec, _, hboBranch⟩ := TcpLayerTopTimersTickRto.retransmit_timeout_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    rowI now
    (by rw [hI_extra.1]; exact Nat.le_of_lt hlt)
    (by rw [hI_extra.1]; exact hdiff)
    (by rw [hI_extra.2.1]; exact hmss)
    (by rw [hI_extra.2.2.1]; exact hcfg)
    (by rw [hI_extra.2.2.1]; exact hvalid)
    (by rw [hI_extra.2.2.2.1]; exact hbounded)
    (by rw [hI_extra.2.2.2.1]; exact hrto_lo)
    (by rw [hI_extra.2.2.2.1]; exact hrto_hi)
  have hr2_rto : r2 = rtoOut := ok_inj (hrto_run.symm.trans hrtoSpec)
  have hmax_ne_una : rowI.send.max ≠ rowI.send.una := by
    rw [hI_extra.1]
    exact fun heq => (Nat.ne_of_lt hlt) (congrArg UScalar.val heq.symm)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hrto_shape, _⟩ :=
    ((hboBranch noR2AfterIdle).resolve_left (fun w => hmax_ne_una w.1)).2
  let r1Cond : Prop :=
    (if (!decide (rowI.send.una = rowI.send.iss) && (rowI.send.window == 0#u64)) then
        rowI.retrans.probe_since else rowI.retrans.una_since).val < seq.FAR.val ∧
      conn.R1_RETRANSMISSIONS.val ≤ (TcpLayerTopTimersTickRto.rtoExpiryCount rowI).val ∧
      ¬ (rowI.send.una ≠ rowI.send.iss ∧ rowI.send.window = 0#u64 ∧
          rowI.incarnation.probe_answered = conn.Answered.Yes)
  have hrto_fields :
      rtoOut.incarnation.last_send = rowI.incarnation.last_send ∧
      rtoOut.send_cold.path_mss = rowI.send_cold.path_mss ∧
      rtoOut.send_cold.crossing = rowI.send_cold.crossing ∧
      rtoOut.retrans.probe_seen = rowI.retrans.probe_seen ∧
      rtoOut.retrans.first_handoff = rowI.retrans.first_handoff ∧
      rtoOut.send_cold.largest_flight_segment = rowI.send_cold.largest_flight_segment := by
    rw [hrto_shape]
    by_cases hr1 : r1Cond
    · have ht : r1Cond = True := eq_true hr1
      dsimp only [r1Cond] at ht
      simp only [ht, ↓reduceIte]
      exact ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
    · have hf : r1Cond = False := eq_false hr1
      dsimp only [r1Cond] at hf
      simp only [hf, ↓reduceIte]
      exact ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
  exact ⟨by rw [hrow_eq, hr2_rto]; exact hrto_fields.1.trans hI_extra.2.2.2.2.1,
    by rw [hrow_eq, hr2_rto]; exact hrto_fields.2.1.trans (congrArg (·.path_mss) hI_extra.2.2.2.2.2.1),
    by rw [hrow_eq, hr2_rto]; exact hrto_fields.2.2.1.trans (congrArg (·.crossing) hI_extra.2.2.2.2.2.1),
    by rw [hrow_eq, hr2_rto]; exact hrto_fields.2.2.2.1.trans (congrArg (·.probe_seen) hI_extra.2.2.2.2.2.2),
    by rw [hrow_eq, hr2_rto]; exact hrto_fields.2.2.2.2.1.trans (congrArg (·.first_handoff) hI_extra.2.2.2.2.2.2),
    (by rw [hrow_eq, hr2_rto]; exact hrto_fields.2.2.2.2.2.trans (congrArg (·.largest_flight_segment) hI_extra.2.2.2.2.2.1))⟩

/-- `RowsInvPlus` upgrade of `TickBackoffOut`. -/
def TickBackoffOutPlus (laws : TcpStorageLaws mem) (config : memory.Config)
    (key : Std.Array U8 32#usize) (s s' : Tcp M Bf Rn Rw Ow)
    (cs : Nat → List (Inc Msg)) (l : List (CallsEv Msg)) (h : List LayerEv)
    (i : Usize) (r row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
  let es := TcpLayerTopTimersTickRtoCond.rtoEntries inc r row.congestion s.clock
  let suffix := es.map (TcpLayerTopTimersTickCloseLog.closeEv (slotRecordId i r) inc.pair)
  let after := TcpLayerTopFrame.Inc.appendOwn inc (es.map Ev.entry)
  TcpLayerTopTimersTickRtoOk.TimerResentRange row after ∧
  TcpLayerTopTimersTickRtoOk.TimerResendCursor row ∧
  (RttSpec.Precision.ContainsEstimate (RttProofs.tcp r.rtt).estimate
    (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).estimate →
    RttSpec.Precision.ContainsEstimate (RttProofs.tcp row.rtt).estimate
      (rtoAfter tcpEndpointConfig.rto after.agreed (entries after.log)).estimate) ∧
  SlotSome mem s' i row ∧
  TcpTopRel mem laws config key s' (l ++ suffix) h ∧
  (tcpHostForm config.receive_bytes key).At s.clock.val suffix ∧
  (∀ e ∈ suffix, (tcpHostForm config.receive_bytes key).Own e) ∧
  TcpLayerTopTimersTickRelOut.TickFrame mem s s' i ∧
  Machines.Calls.OnTime (tcpHostForm config.receive_bytes key) l suffix s.clock.val s.clock.val ∧
    ∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog (l ++ suffix)) cs' ∧
      RowsInvPlus mem laws config key s' cs' (l ++ suffix) ∧
      NotBeforeInv mem laws s' cs' (l ++ suffix) ∧
      DueInv mem laws s' cs' (l ++ suffix) ∧
      ∀ n, n ≠ slotRecordId i r → cs' n = cs n

/-- `RowsInvPlus` upgrade of `TcpLayerTopTimersTickRtoOk.tick_row_out_backoff`:
preserves `RowRecords` and `RowsInvPlus` across an ordinary RTO backoff (`TickRtoBackoff`). -/
theorem tick_row_out_backoff_plus {s s' : Tcp M Bf Rn Rw Ow}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {h : List LayerEv}
    {init : List (Inc Msg)} {i : Usize} {r row : conn.Conn Bf Rn} {inc : Inc Msg}
    {back : Option (conn.Conn Bf Rn) → Rw} {closed : Bool}
    (rel : TcpTopRel mem laws config key s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rows : RowsInvPlus mem laws config key s cs l)
    (notBefore : NotBeforeInv mem laws s cs l) (dueBefore : DueInv mem laws s cs l)
    (present : SlotSome mem s i r)
    (read : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows i = ok (some r, back))
    (last : cs (slotRecordId i r) = init ++ [inc])
    (branch : TcpLayerTopTimersTickRtoShape.TickRtoBackoff r s.clock)
    (run : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst r s.clock = ok row)
    (tick : Tcp.tick_row_for_take mem s i s.clock = ok (closed, s'))
    (range : TcpLayerTopTimersTickRtoOk.TimerResentRange r inc)
    (retry : TcpLayerTopTimersTickRtoOk.BackoffRetry (tcpLocalConfigOf config.receive_bytes key) inc r s.clock) :
    TcpLayerTopTimersTickRelOut.TickRowOut mem laws config key s l h i r s.clock closed s' ∧
    TickBackoffOutPlus laws config key s s' cs l h i r row inc := by
  let nm := slotRecordId i r
  let es := TcpLayerTopTimersTickRtoCond.rtoEntries inc r row.congestion s.clock
  let evs := es.map (TcpLayerTopTimersTickCloseLog.closeEv nm inc.pair)
  let tags := es.map (TcpLayerTopTimersTickReads.tickTag inc.pair)
  let after := TcpLayerTopFrame.Inc.appendOwn inc (es.map Ev.entry)
  let records := TcpLayerTopTimersTickReads.csAppend cs nm init inc (es.map Ev.entry)
  let installed : Tcp M Bf Rn Rw Ow :=
    TcpLayerTopTimersTickTake.raiseFlags row { s with rows := back (some row) }
  have slot := TcpLayerTopTimersTickSlot.slotInv_of_invs rel.clock_inv rel.host_queue
    rows.1 notBefore dueBefore present
  obtain ⟨four, rowI, r2, a', at', pt', wt', ⟨hk, _⟩, hrto_run, _, _, _, hrow_eq,
    karn, hdeadline, _, _, unaSince, _, _, _, keptAck, _, _, _, ecn, congestion, loss,
    fields, owes, handled, kept⟩ :=
    TcpLayerTopTimersTickRtoShape.tick_rto_shape
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      slot rfl branch run
  have state : row.state = r.state := kept .state (by decide)
  have live := TcpLayerTopTimersTickCalmIdle.ne_closed_of_ft four
  have latest : (cs nm).getLast? = some inc := by rw [last]; simp
  have matched := TcpLayerTopTimersTickNow.rmi_last_of_slot (inc := inc) slot live latest
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, wf⟩ := slot.slot_wf
  obtain ⟨_, issUna, unaNext, nextMax, _, flight, _, _, _, _, _, _, _, _, _, _, cfgValid,
    rttBounded, rtoLo, rtoHi, _, _, _, _, _, cwWf, _⟩ := wf four
  have resent := TcpLayerTopTimersTickRtoOk.resent_by_timer_of_range matched four issUna
    branch.2.2.2.2.1 flight range
  have afterRange : TcpLayerTopTimersTickRtoOk.TimerResentRange row after :=
    TcpLayerTopTimersTickRtoOk.timer_resent_range_backoff range
      (kept .sendUna (by decide)) (kept .sendMax (by decide)) loss.1 s.clock.val
      (TcpLayerTopTimersTickRtoCond.rtoCong inc r row.congestion)
      (!TcpLayerTopTimersTickRtoCond.rtoZwp r && ectEver inc.proto)
      (TcpLayerTopTimersTickRtoCond.rtoR1Hit r s.clock)
      (TcpLayerTopTimersTickRtoCond.rtoR1Report r s.clock)
  have named : nm ∈ names (toHostLog l) := matched.in_names
  have member : inc ∈ cs nm := by rw [last]; simp
  have valid : inc.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig :=
    (reads.1 nm named).2.2.2.2.2.2.2.2 inc member
  have samples : RttSamplesOk inc.agreed (entries inc.log) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, sampleRule, _⟩ := valid
    exact sampleRule
  have oldTimes := rel.clock_inv.host_time_le
  have timed := TcpLayerTopTimersTickShared.ev_time_le_of_recReads (reads.1 nm named)
    (fun ev found ta eq => oldTimes _ (TcpLayerTopRecoverable.mem_subLog found) ta eq)
    inc member
  have episodeSpan : established inc.agreed inc.proto = true → r.congestion.recovery = .Fast →
      r.send.max.val + max r.send_cold.loss_flight.val 1 - (r.congestion.recover.val + 1) < 2147483648 := by
    intro opened fast
    exact TcpLayerTopDataCong.episode_span_of_saved_flight matched four opened flight
      (saved_flight_from_log_local matched valid four opened fast) fast
  have historyAfter : established inc.agreed inc.proto = true →
      rowAvoidanceHistory row after := by
    intro opened
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, prior⟩ := matched.cong_sync four opened
    exact TcpLayerTopTimersTickRtoRmiLog.rowAvoidanceHistory_backoff r row inc s.clock.val
      (TcpLayerTopTimersTickRtoCond.rtoCong inc r row.congestion)
      (!TcpLayerTopTimersTickRtoCond.rtoZwp r && ectEver inc.proto)
      (TcpLayerTopTimersTickRtoCond.rtoR1Hit r s.clock)
      (TcpLayerTopTimersTickRtoCond.rtoR1Report r s.clock)
      prior.2.1 (kept .sendUna (by decide)) (kept .sendMax (by decide)) congestion.2.2.2.2.1
  obtain ⟨validAfter, _, matchAfter, containsAfter⟩ :=
    TcpLayerTopTimersTickRtoOk.row_matches_backoff slot matched branch run samples valid timed
      resent retry episodeSpan historyAfter
  have hostRead : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ evs)) records :=
    TcpLayerTopTimersTickRtoOk.host_reads_backoff reads named last oldTimes matched.not_ended validAfter
  have due : (r.timers.wake.val ≤ s.clock.val ∧ r.timers.wake.val < seq.FAR.val) ∨
      (s.clock = seq.FAR ∧ r.incarnation.tw_at_far = true) := Or.inl branch.2.1
  have actual : TcpLayerTopTimersTickTake.TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst r s.clock row := by
    simp only [TcpLayerTopTimersTickTake.TickRun, due, ↓reduceIte]
    rw [TcpLayerTopTimersTickHost.output_tick_bumped]
    exact run
  have liveResult : TcpLayerTopTimersTickTake.stateClosed r.state = false := by
    cases answer : TcpLayerTopTimersTickTake.stateClosed r.state
    · rfl
    · exact (live ((TcpLayerTopTimersTickRelOut.stateClosed_iff _).mp answer)).elim
  have selectedTick : Tcp.tick_row_for_take mem s i s.clock = ok (false, installed) := by
    rw [TcpLayerTopTimersTickTake.tick_row_for_take_spec mem s i s.clock r row back read actual,
      state, TcpLayerTopTimersTickRelOut.backToListen_same]
    simp only [Bool.false_eq_true, ↓reduceIte, liveResult, installed]
  obtain ⟨_, _, _, reportFlags, adviceFlags, step⟩ :=
    TcpLayerTopTimersTickRtoOk.slot_step_backoff slot present read last branch run selectedTick
  have update := TcpLayerTopTimersTickHost.slotUpdate_raise (laws := laws) (row1 := row) read
  have goodSlot := TcpLayerTopTimersTickRtoOk.slot_inv_backoff slot branch run reportFlags
    adviceFlags step matchAfter
  have logEq : after.proto = TcpLayerTopTimersTickRtoRmiQuiet.cwOpt
      (!TcpLayerTopTimersTickRtoCond.rtoZwp r && ectEver inc.proto) s.clock.val inc.proto := by
    change proj (entries (TcpLayerTopFrame.Inc.appendOwn inc
      ((TcpLayerTopTimersTickRtoCond.rtoEntries inc r row.congestion s.clock).map Ev.entry)).log) = _
    rw [TcpLayerTopFrame.appendOwn_entries,
      TcpLayerTopTimersTickRtoRmiLog.entries_map_entry,
      TcpLayerTopTimersTickRtoCond.rtoEntries,
      TcpLayerTopTimersTickRtoRmiQuiet.proj_backoff]
    rfl
  obtain ⟨_, _, _, pending, _⟩ := rel.host_queue.pending_reports_match
  obtain ⟨pendingAfter, reportsAfter⟩ := TcpLayerTopTimersTickRtoOk.backoff_reports fields
    (pending i r present)
  have facts : ∀ e ∈ es,
      let x := TcpLayerTopTimersTickCloseLog.closeEv nm inc.pair e
      let tag := TcpLayerTopTimersTickReads.tickTag inc.pair e
      x.below = [] ∧ x.above = [] ∧ x.up = [] ∧ x.down = [] ∧ x.time = some s.clock.val ∧
      tag.ev.isOpen = false ∧ tag.ev.time = some s.clock.val ∧ ∀ owed, owedStep owed x = some owed := by
    intro e found
    change e ∈ TcpLayerTopTimersTickRtoCond.rtoEntries inc r row.congestion s.clock at found
    rcases TcpLayerTopTimersTickRtoRmiLog.mem_backoff found with rfl | ⟨_, rfl⟩ | rfl | rfl | rfl <;>
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  have quiet : ∀ x ∈ evs,
      x.below = [] ∧ x.above = [] ∧ x.up = [] ∧ x.down = [] ∧ x.time = some s.clock.val ∧
      ∀ owed, owedStep owed x = some owed := by
    intro x found
    obtain ⟨entry, member, rfl⟩ := (List.mem_map (f := TcpLayerTopTimersTickCloseLog.closeEv nm inc.pair)).1 found
    obtain ⟨a, b, c, d, time, _, _, owed⟩ := facts entry member
    exact ⟨a, b, c, d, time, owed⟩
  have tagQuiet : ∀ x ∈ tags, x.ev.isOpen = false ∧ x.ev.time = some s.clock.val := by
    intro x found
    obtain ⟨entry, member, rfl⟩ :=
      (List.mem_map (f := TcpLayerTopTimersTickReads.tickTag inc.pair)).1 found
    obtain ⟨_, _, _, _, _, openCall, time, _⟩ := facts entry member
    exact ⟨openCall, time⟩
  have framed : TcpTopRel mem laws config key installed (l ++ evs) h ∧
      ∃ cs',
        HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
          (toHostLog (l ++ evs)) cs' ∧
        RowsInv mem laws config key installed cs' (l ++ evs) ∧
        NotBeforeInv mem laws installed cs' (l ++ evs) ∧
        DueInv mem laws installed cs' (l ++ evs) ∧
        (∀ n, n ≠ slotRecordId i r → cs' n = cs n) ∧ cs' = records := by
    refine TcpLayerTopTimersTickFrameLog.rel_of_slot_update_log (xs := tags)
      (recordsFit := fun cs' => cs' = records) rel present update
      TcpLayerTopTimersTickHost.raiseFlags_ro TcpLayerTopTimersTickHost.raiseFlags_ao
      fields.generation_eq (kept .ends (by decide)) (kept .bound (by decide)) fields.reset_eq
      live (Or.inl state) (fun _ bit => ⟨live, fields.deferred_eq ▸ bit⟩)
      (TcpLayerTopTimersTickCloseLog.toHostLog_closeEvs nm inc.pair es)
      (TcpLayerTopTimersTickCloseLog.closeEvs_no_wire_close (by
        intro e found _
        rcases TcpLayerTopTimersTickRtoRmiLog.mem_backoff found with rfl | ⟨_, rfl⟩ | rfl | rfl | rfl <;>
          intro equal <;> cases equal))
      (fun x found => (tagQuiet x found).1) (fun x found => (tagQuiet x found).2)
      (fun x found => by obtain ⟨a, b, c, d, _⟩ := quiet x found; exact ⟨a, b, c, d⟩)
      (fun x found => (quiet x found).2.2.2.2.1)
      (fun owed x found => (quiet x found).2.2.2.2.2 owed)
      reportsAfter pendingAfter reads rows.1 notBefore dueBefore ?_
    · intro _
      refine ⟨records, after, hostRead, step.cs'_other, ?_, ?_, ?_, ?_, goodSlot,
        (fun impossible => (live (state.symm.trans impossible)).elim), (fun _ => matchAfter), rfl⟩
      · intro c found
        have installedLast : records (slotRecordId i r) = init ++ [after] := step.cs'_nm
        rw [installedLast] at found
        rw [last, List.dropLast_concat]
        rcases List.mem_append.1 found with p0 | final
        · exact Or.inl p0
        · exact Or.inr (List.mem_singleton.1 final)
      · exact rows.1.reopen_no_syn_data nm named inc member
      · intro listening
        have ended := TcpLayerTopTimersTickEcnShape.ended_of_nextStart_listen after.toConn listening
        change TcpProtoSpec.ended after.proto = true at ended
        rw [logEq, TcpLayerTopTimersTickRtoRmiQuiet.ended_cw, matched.not_ended] at ended
        cases ended
      · rw [logEq, TcpLayerTopTimersTickRtoRmiQuiet.crossingSyns_cw,
          TcpLayerTopTimersTickRtoRmiQuiet.ourSyns_cw,
          TcpLayerTopTimersTickRtoRmiQuiet.peerSyns_cw]
        exact rows.1.all_syns_ws nm named inc member
  have installedEq : s' = installed :=
    congrArg Prod.snd (ok_inj (tick.symm.trans selectedTick))
  have atClock : (tcpHostForm config.receive_bytes key).At s.clock.val evs :=
    TcpLayerTopTimersTickShared.at_of_time_list _ (fun x found => (quiet x found).2.2.2.2.1)
  have own : ∀ e ∈ evs, (tcpHostForm config.receive_bytes key).Own e :=
    fun x found => ⟨(quiet x found).1, (quiet x found).2.1⟩
  have rowOut := TcpLayerTopTimersTickRelOut.tick_row_out_of_due present read due actual
    (Or.inl state) ⟨evs, framed.1, atClock, own⟩ tick
  obtain ⟨chosen, postReads, postRows, postNotBefore, postDue, otherRecords, same⟩ := framed.2
  subst chosen
  have timedOut : Machines.Calls.OnTime (tcpHostForm config.receive_bytes key) l evs s.clock.val s.clock.val :=
    (TcpLayerTopTimersTickRtoRmiLog.onTime_backoff_of_step rel reads rows.1 framed.1
      postReads postRows step update.clock live state logEq atClock own
      (fun _ found _ _ sameEv => by
        obtain ⟨x, _, rfl⟩ := List.mem_map.1 found
        cases x <;> simp [TcpLayerTopTimersTickCloseLog.closeEv] at sameEv)).2.2
  obtain ⟨hrow_ls, hrow_pmss, hrow_cross, hrow_pseen, hrow_fh, hrow_lfs⟩ :=
    tick_rto_extra_preserved hk hrto_run hrow_eq branch.2.2.2.2.1 flight cwWf.1
      slot.rtt_min_floor.2 cfgValid rttBounded rtoLo rtoHi branch.2.2.2.2.2
  -- Prove `RowRecords (runsLaw laws) row after` and `RecordsInv laws installed records`.
  have hRecInstalled : RecordsInv laws installed records := by
    refine TcpLayerTopRowsInvPlus.recordsInv_after step rows.2 ?_
      (ReopenKept.of_same state fields.reopen_eq (kept .now (by decide)))
    obtain ⟨hrec0, hrd0, hpath0, _⟩ := (rows.2 i r present).last inc latest
    have hisIss : r.send.iss = row.send.iss := (kept .sendIss (by decide)).symm
    have hisUna : row.send.una = r.send.una := kept .sendUna (by decide)
    have hisMax : row.send.max = r.send.max := kept .sendMax (by decide)
    have hout_eo : earliestOutstanding inc.agreed inc.proto = some (UInt32.ofNat r.send.una.val) := by
      rw [TcpLayerTopTimersTickRow.earliestOutstanding_of_row matched four issUna
        (unaNext.trans nextMax) flight, ite_eq_left branch.2.2.2.2.1]
    have hnxt_eq : (sndState inc.agreed inc.proto).nxt = UInt32.ofNat r.send.max.val :=
      (matched.snd_sync four (Nat.lt_of_le_of_lt issUna branch.2.2.2.2.1)).2.2.1
    have hpos_max : 0 < r.send.max.val := Nat.lt_of_le_of_lt (Nat.zero_le _) branch.2.2.2.2.1
    have hrecov_p1 : row.congestion.recover.val + 1 = r.send.max.val := by
      have hr1 := congestion.2.2.1
      omega
    -- Decompose `es = .timerExpired s.clock.val :: tail` where `∀ e ∈ tail, RowRecovery.Quiet e`.
    let tail : List (Entry Msg) :=
      (match TcpLayerTopTimersTickRtoCond.rtoCong inc r row.congestion with
       | some c => [Entry.congestion s.clock.val c] | none => []) ++
      (if !TcpLayerTopTimersTickRtoCond.rtoZwp r && ectEver inc.proto then
         [Entry.wire (.cwndReduced s.clock.val)] else []) ++
      (if TcpLayerTopTimersTickRtoCond.rtoR1Hit r s.clock then
         [Entry.negativeAdvice s.clock.val] else []) ++
      (if TcpLayerTopTimersTickRtoCond.rtoR1Report r s.clock then
         [Entry.report s.clock.val .excessiveRetransmission] else [])
    have hes_eq : es = Entry.timerExpired s.clock.val :: tail := by
      dsimp only [es, TcpLayerTopTimersTickRtoCond.rtoEntries, tail]
      cases TcpLayerTopTimersTickRtoCond.rtoCong inc r row.congestion <;>
        cases (!TcpLayerTopTimersTickRtoCond.rtoZwp r && ectEver inc.proto) <;>
        cases TcpLayerTopTimersTickRtoCond.rtoR1Hit r s.clock <;>
        cases TcpLayerTopTimersTickRtoCond.rtoR1Report r s.clock <;> rfl
    have htail_quiet : ∀ e ∈ tail, TcpLayerTopRowRecovery.Quiet e := by
      intro e he
      simp only [tail, List.mem_append] at he
      rcases he with ((h1 | h2) | h3) | h4
      · cases hrc : TcpLayerTopTimersTickRtoCond.rtoCong inc r row.congestion <;> simp [hrc] at h1
        subst h1; exact ⟨Or.inl rfl, fun _ => nofun, fun _ _ _ => nofun, fun _ _ => nofun⟩
      · split at h2 <;> simp at h2
        subst h2; exact ⟨Or.inr ⟨s.clock.val, rfl⟩, fun _ => nofun, fun _ _ _ => nofun, fun _ _ => nofun⟩
      · split at h3 <;> simp at h3
        subst h3; exact ⟨Or.inl rfl, fun _ => nofun, fun _ _ _ => nofun, fun _ _ => nofun⟩
      · split at h4 <;> simp at h4
        subst h4; exact ⟨Or.inl rfl, fun _ => nofun, fun _ _ _ => nofun, fun _ _ => nofun⟩
    have hafter_ag : after.agreed = inc.agreed := rfl
    have hafter_ent : entries after.log = entries inc.log ++ Entry.timerExpired s.clock.val :: tail := by
      change entries (TcpLayerTopFrame.Inc.appendOwn inc (es.map Ev.entry)).log = _
      rw [TcpLayerTopFrame.appendOwn_entries,
        TcpLayerTopTimersTickRtoRmiLog.entries_map_entry, hes_eq]
    have hafter_ent_assoc : entries after.log =
        (entries inc.log ++ [Entry.timerExpired s.clock.val]) ++ tail := by
      rw [hafter_ent]; simp
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- 1. `RowRecovery row after`
      refine
        { newreno_sync := fun _ _ => by
            have hend : newRenoRecoveryEnd after.agreed (entries after.log) =
                some (UInt32.ofNat r.send.max.val) := by
              rw [hafter_ag, hafter_ent_assoc,
                TcpLayerTopRowRecovery.append_quiet_of_snoc _
                  (TcpLayerTopRowRecovery.newRenoRecoveryEnd_snoc_quiet inc.agreed) _ _ htail_quiet,
                TcpLayerTopRowRecovery.newRenoRecoveryEnd_snoc_timer]
              change (if (earliestOutstanding inc.agreed inc.proto).isSome then
                some (sndState inc.agreed inc.proto).nxt else _) = _
              rw [hout_eo, hnxt_eq]; simp
            rw [hend, hisUna, hisMax, hrecov_p1]
            exact ⟨fun e he => by cases he; exact ⟨rfl, Nat.le_of_lt branch.2.2.2.2.1, Nat.le_refl _⟩,
              fun he => by cases he⟩
          limited_sync := fun _ _ _ _ => by
            rw [hafter_ag, hafter_ent_assoc,
              TcpLayerTopRowRecovery.append_quiet_of_snoc _
                (TcpLayerTopRowRecovery.limitedSent_snoc_quiet inc.agreed) _ _ htail_quiet,
              TcpLayerTopRowRecovery.limitedSent_snoc_timer]
            exact Nat.zero_le _
          retrans_origin_sync := fun _ _ => by
            obtain ⟨hpos, hsince, _⟩ := hrec0.retrans_origin_sync four branch.2.2.2.2.1
            have hpos1 : earliestRtoPosition inc.agreed (entries inc.log ++ [.timerExpired s.clock.val]) =
                some (UInt32.ofNat r.send.una.val) := by
              unfold earliestRtoPosition
              have hp : proj (entries inc.log ++ [Entry.timerExpired s.clock.val]) = inc.proto := by
                change proj (entries inc.log ++ [Entry.timerExpired s.clock.val]) = proj (entries inc.log)
                unfold proj; simp [Entry.event?]
              rw [hp, hout_eo, Option.some_or]
            obtain ⟨p1, p2, p3⟩ := TcpLayerTopRowRecovery.rto_append_quiet
              inc.agreed _ tail htail_quiet _ hpos1
            rw [hafter_ag, hafter_ent_assoc, hisUna, unaSince, p1, p2, p3,
              TcpLayerTopRowRecovery.ordinaryRtoStallSince_snoc_timer inc.agreed _ s.clock.val _ hpos,
              fields.counted_expiry]
            exact ⟨rfl, hsince, retry.1⟩
          rto_sync := fun _ hsyn rp hrp => by
            rw [← hisIss, hisMax] at hsyn
            have hold := hrec0.rto_sync four hsyn
            have hpt : rtoRecoveryPoint after.agreed (entries after.log) =
                some (UInt32.ofNat r.send.max.val) := by
              rw [hafter_ag, hafter_ent_assoc,
                TcpLayerTopRowRecovery.append_quiet_of_snoc _
                  (TcpLayerTopRowRecovery.rtoRecoveryPoint_snoc_quiet inc.agreed) _ _ htail_quiet,
                TcpLayerTopRowRecovery.rtoRecoveryPoint_snoc_timer]
              have hout' : earliestOutstanding inc.agreed (proj (entries inc.log)) =
                  some (UInt32.ofNat r.send.una.val) := hout_eo
              have hnxt' : (sndState inc.agreed (proj (entries inc.log))).nxt =
                  UInt32.ofNat r.send.max.val := hnxt_eq
              rw [hout', hnxt', ite_eq_left_of_eq_true _ _ (eq_true Option.isSome_some)]
              cases hr0 : rtoRecoveryPoint inc.agreed (entries inc.log) with
              | none => rfl
              | some r0 =>
                dsimp only
                obtain ⟨hr0e, _, h2⟩ := hold r0 hr0
                by_cases hlt : lt32 r0 (UInt32.ofNat r.send.max.val) = true
                · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
                · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt)]
                  by_cases heq : r.congestion.recover.val + 1 = r.send.max.val
                  · rw [hr0e, heq]
                  · exact absurd (by rw [hr0e]; exact lt32_ofNat_local (by omega) (by omega)) hlt
            rw [hpt] at hrp; cases hrp
            rw [hisUna, hisMax, hrecov_p1]
            exact ⟨rfl, by have := branch.2.2.2.2.1; omega, Nat.le_refl _⟩
          handoff_sync := fun _ hidle => by
            rw [hisUna, hisMax] at hidle
            exact absurd (congrArg UScalar.val hidle) (Nat.ne_of_lt branch.2.2.2.2.1)
          syn_resent_timeout := fun hss _ => by
            have hss0 : r.state = .SynSent := state ▸ hss
            have hmax_le := ((rows.1.pre_sync_clean i r present).2.2 hss0).2.2.1
            have huna_iss : r.send.una = r.send.iss :=
              UScalar.eq_of_val_eq (by have := branch.2.2.2.2.1; omega)
            have hzwp_f : (!(decide (r.send.una = r.send.iss)) && (r.send.window == 0#u64)) = false := by
              simp [huna_iss]
            simpa only [hzwp_f, Bool.false_eq_true, ↓reduceIte] using congestion.2.2.2.1
          karn_before := by
            unfold KarnBefore
            intro _ _ ha
            rw [karn] at ha; cases ha
          rto_est_sync := fun _ => containsAfter (hrec0.rto_est_sync four)
          last_send_sync := fun _ t0 ht0 => by
            unfold TcpLayerTopRowRecovery.lastTextSendAt at ht0
            change ((txs after.proto).filter _).getLast?.map _ = some t0 at ht0
            rw [logEq, TcpLayerTopTimersTickRtoRmiQuiet.txs_cw] at ht0
            rw [hrow_ls]
            exact hrec0.last_send_sync four t0 ht0
          karn_after := TcpLayerTopRowRecovery.karnAfter_of_inactive (by rw [karn])
          deferred_origin := fun _ =>
            have hfh : row.retrans.first_handoff = .None :=
              hrow_fh.trans ((hrec0.deferred_origin four).flight_no_handoff branch.2.2.2.2.1)
            { unheld_deferred := fun _ _ _ hidle _ _ => by
                rw [hisUna, hisMax] at hidle
                exact absurd (congrArg UScalar.val hidle) (Nat.ne_of_lt branch.2.2.2.2.1)
              flight_no_handoff := fun _ => hfh
              non_live_no_handoff := fun _ => hfh
              fin_acked_no_handoff := fun _ => hfh
              syn_prefix_sync := by
                rw [hafter_ag, hafter_ent_assoc]
                exact TcpLayerTopRowRecovery.syn_prefix_sync_append_quiet _ _ tail htail_quiet
                  (TcpLayerTopRowRecovery.syn_prefix_sync_snoc_timer _ _ _
                    (hrec0.deferred_origin four).syn_prefix_sync)
              idle_probe_sync := fun _ _ held => by rw [hfh] at held; cases held }
          una_since_far := hrec0.una_since_far.of_armed four (Or.inl branch.2.2.2.2.1)
            (fun h0 => by have hlt := branch.2.2.2.1.2; rw [h0] at hlt; exact Nat.lt_irrefl _ hlt)
            unaSince
          flight_cover := TcpLayerTopRowRecovery.flightCover_of hrec0.flight_cover (fun _ => four)
            hisIss.symm (Nat.le_of_eq (by rw [hisUna])) (Nat.le_of_eq (by rw [hisMax]))
            (fun p hp => by rw [show row.send.fin = r.send.fin from kept .sendFin (by decide)]; exact hp)
            (Nat.le_of_eq (by rw [hrow_lfs])) hafter_ag ⟨_, hafter_ent⟩
          resent_sync := TcpLayerTopTimersTickRecordInputs.resentSync_backoff matched
            hrec0.resent_sync (fun _ => four) four issUna branch.2.2.2.2.1 hout_eo hisIss.symm hisUna hisMax
            loss.1 congestion.2.2.2.1 hafter_ag hafter_ent htail_quiet }
    · -- 2. `RowReads row after`
      have hnow_le : r.now.val ≤ row.now.val := by
        rw [fields.clock_eq]; exact slot.row_now_le
      have hmax_ne_iss_row : row.send.max ≠ row.send.iss := by
        rw [hisMax, ← hisIss]
        exact fun heq => (Nat.ne_of_lt (Nat.lt_of_le_of_lt issUna branch.2.2.2.2.1))
          (congrArg UScalar.val heq.symm)
      have hrxs_after : rxs after.proto = rxs inc.proto := by
        rw [logEq]
        cases (!TcpLayerTopTimersTickRtoCond.rtoZwp r && ectEver inc.proto) with
        | false => rfl
        | true =>
          show rxs (inc.proto ++ [Event.cwndReduced s.clock.val]) = rxs inc.proto
          simp [rxs, List.filterMap_append, Event.rx?]
      exact RowReads.of_same hrd0 state (kept .keepAliveMs (by decide))
        (kept .probesUnanswered (by decide))
        (congrArg (·.ecn) (kept .agreed (by decide))) ecn.1 hrow_fh hnow_le fields.challenge_eq
        hafter_ag (Entry.timerExpired s.clock.val :: tail) hafter_ent
        (TcpLayerTopRowReads.ecnMayMarkReady_of_same state hisIss.symm hisMax)
        (by rw [logEq, TcpLayerTopTimersTickRtoRmiQuiet.ecnMayMark_cw]; exact id)
        (fun hold_ss hss =>
          TcpLayerTopRowsInvPlusSynRto.synSentFresh_after_rto
            mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
            slot branch run hold_ss hss)
        (fun hold_pr => TcpLayerTopRowReads.probeSync_of_same hold_pr state hrow_pseen
          (kept .probeAnswered (by decide))
          (by rw [hafter_ag, logEq]; exact effProbeAny_cw _ _ _ _))
        (fun hold_ct => TcpLayerTopRowReads.crossingTaken_of_same hold_ct state hrow_cross
          (by rw [logEq, TcpLayerTopTimersTickRtoRmiQuiet.ourSyns_cw])
          (by rw [logEq, TcpLayerTopTimersTickRtoRmiQuiet.peerSyns_cw]; exact id))
        (fun hold_ca => TcpLayerTopRowReads.crossingAwaited_of_same hold_ca state hrow_cross
          (by rw [logEq, TcpLayerTopTimersTickRtoRmiQuiet.passiveOpen_cw])
          (by
            rw [logEq, TcpLayerTopTimersTickRtoRmiQuiet.peerSyns_cw]
            intro ⟨h1, h2⟩
            refine ⟨h1, ?_⟩
            cases cr : (!TcpLayerTopTimersTickRtoCond.rtoZwp r && ectEver inc.proto) with
            | false => exact h2
            | true =>
              show crossingAckSeen (inc.proto ++ [Event.cwndReduced s.clock.val]) = false
              rw [TcpProtoSpec.Progress.crossingAckSeen_quiet
                (TcpLayerTopTimersTickRtoRmiQuiet.quiet_cwndReduced s.clock.val)]
              exact h2))
        (fun _ => (TcpLayerTopRowReads.unsent_of_not (Or.inr hmax_ne_iss_row)).1)
        (fun _ => (TcpLayerTopRowReads.unsent_of_not (Or.inr hmax_ne_iss_row)).2)
        (fun hold_as => TcpLayerTopRowReads.awaitedSyns_of_same hold_as state hrow_cross
          (by rw [logEq, TcpLayerTopTimersTickRtoRmiQuiet.passiveOpen_cw])
          (fun s => ⟨TcpLayerTopRowReads.peerSynIrs_of_same s.1 (kept .recvIrs (by decide)) hrxs_after,
            TcpLayerTopRowReads.ourSynIss_of_same s.2 (kept .sendIss (by decide))
              (kept .sendMax (by decide)) (by rw [logEq, TcpLayerTopTimersTickRtoRmiQuiet.txs_cw])⟩))
        (fun hold_rs => TcpLayerTopRowReads.reopenedSettled_of_same hold_rs state
          (congrArg (·.from_tw) fields.reopen_eq) hrow_cross)
        (fun hold_fa => handled.elim
          (fun hsameT => TcpLayerTopRowReads.finAckOwed_of_same hold_fa state
            (kept .recvFin (by decide)) hsameT keptAck)
          TcpLayerTopRowReads.finAckOwed_of_owed)
        (fun hold_af => TcpLayerTopRowReads.awaitedFresh_of_same hold_af state hrow_cross
          (congrArg (·.stamps) (kept .agreed (by decide)))
          (kept .offerTs (by decide)) (kept .lastAckSent (by decide))
          (kept .recvNext (by decide)) (kept .recvIrs (by decide))
          (kept .sendColdTs (by decide)).1 (kept .sendColdTs (by decide)).2
          hnow_le (by rw [logEq, TcpLayerTopTimersTickRtoRmiQuiet.passiveOpen_cw])
          (fun t => by unfold bytesSent; rw [logEq, TcpLayerTopTimersTickRtoRmiQuiet.txs_cw])
          (by
            rw [hafter_ag, logEq]
            cases (!TcpLayerTopTimersTickRtoCond.rtoZwp r && ectEver inc.proto) with
            | false => rfl
            | true =>
              show tsState inc.agreed (inc.proto ++ [Event.cwndReduced s.clock.val]) =
                tsState inc.agreed inc.proto
              unfold tsState
              rw [TcpProtoSpec.Progress.withPrefix_append, List.foldl_append]
              rfl)
          (by rw [logEq, TcpLayerTopTimersTickRtoRmiQuiet.ourSyns_cw]))
        (fun hold_sm => TcpLayerTopRowReads.synRecvMaxLe_of_same hold_sm state
          (kept .sendIss (by decide)) (kept .sendMax (by decide)))
        (fun hold => TcpLayerTopRowReads.awaitedOpen_of_same hold state hrow_cross
          (congrArg (·.scaling) (kept .agreed (by decide)))
          (congrArg (·.send_shift) (kept .agreed (by decide)))
          (TcpLayerTopRowReads.awaitedLogOk_of_eq hrxs_after
            (by rw [logEq, TcpLayerTopTimersTickRtoRmiQuiet.txs_cw])))
        (fun hold => TcpLayerTopRowReads.awaitedQuiet_of_same hold state hrow_cross
          (by rw [logEq, TcpLayerTopTimersTickRtoRmiQuiet.passiveOpen_cw]) ecn.1
          (by unfold ectEver; rw [logEq, TcpLayerTopTimersTickRtoRmiQuiet.txs_cw]))
        (fun u => TcpLayerTopRowSynUnacked.unseen_of_same u state (kept .sendIss (by decide))
          (kept .sendUna (by decide)) hrow_pseen)
        (fun hd => by
          unfold TcpLayerTopRowSynUnacked.SynAckOwedHead at hd ⊢
          rw [hafter_ag, logEq]
          exact synAckHeadLog_cw _ _ _ _ hd)
        (fun hold => TcpLayerTopRowReads.shiftOff_of_agreed hold state (kept .agreed (by decide)))
        (fun hold_cn => TcpLayerTopRowReads.closingNoText_of_same hold_cn state
          (kept .sendUna (by decide)) (kept .sendIss (by decide))
          (congrArg (·.len) (kept .sendBuffer (by decide))))
        (fun hold => TcpLayerTopRowReads.synAckAck_of_step hold state
          (fun h => by rw [hafter_ag, logEq] at h; exact synAck_mem_cw h)
          (kept .sendMax (by decide)) (kept .sendIss (by decide)) keptAck (kept .sendUna (by decide)))
        (fun _ => TcpLayerTopRowReads.seatReads_of_sent hmax_ne_iss_row)
        (fun hold => by
          -- RFC 6298 section 5.5: the backoff keeps SMSS, leaves timeout recovery or none,
          -- and keeps the previous loss end outside fast recovery
          intro hsr
          have h0 := hold (state.symm.trans hsr)
          exact ⟨by rw [congestion.1, kept .agreed (by decide)]; exact h0.mss_eq,
            TcpLayerTopTimersTickRtoShape.CongestionBackoff.not_fast congestion,
            by rw [(loss.2.2 h0.not_fast).2]; exact h0.prev_loss_zero,
            Nat.le_trans (TcpLayerTopTimersTickRtoShape.CongestionBackoff.cwnd_le_mss congestion
              ((rows.1.syn_una_iss_sync i r present four).1 (Or.inr (state.symm.trans hsr))))
              (TcpLayerTopRowReads.le_initialWindow _),
            by rw [kept .recvColdFin (by decide)]; exact h0.early_far⟩)
        (fun _ => TcpLayerTopRowReads.rtoArmed_of_deadline_val
          (by rw [fields.clock_eq]; exact hdeadline))
        (fun hold => TcpLayerTopRowReads.synRecvLost_of_le hold state (kept .sendIss (by decide))
          (kept .sendMax (by decide)) (by rw [logEq, TcpLayerTopTimersTickRtoRmiQuiet.ourSyns_cw])
          (fun hsr =>
          TcpLayerTopTimersTickRtoShape.CongestionBackoff.cwnd_le_mss congestion
            ((rows.1.syn_una_iss_sync i r present four).1 (Or.inr (state.symm.trans hsr)))))
        (fun hold => by
          -- RFC 5681 section 3.1 / RFC 6298 section 5.5: the RTO of our SYN,ACK at
          -- SND.UNA = ISS sets one SMSS, outside fast recovery
          intro hfw hu
          have e1 : row.send.una = r.send.una := kept .sendUna (by decide)
          have e2 : row.send.iss = r.send.iss := kept .sendIss (by decide)
          have hu0 : r.send.una = r.send.iss := by rw [← e1, ← e2]; exact hu
          obtain ⟨h0, -⟩ := hold (by rw [← state]; exact hfw) hu0
          have hle := TcpLayerTopTimersTickRtoShape.CongestionBackoff.cwnd_le_mss congestion hu0
          exact ⟨⟨by rw [congestion.1, kept .agreed (by decide)]; exact h0.mss_eq,
            TcpLayerTopTimersTickRtoShape.CongestionBackoff.not_fast congestion,
            by rw [(loss.2.2 h0.not_fast).2]; exact h0.prev_loss_zero,
            Nat.le_trans hle (TcpLayerTopRowReads.le_initialWindow _)⟩, fun _ => hle⟩)
        (kept .recvFin (by decide))
        (fun o => TcpLayerTopRowReads.finPastIss_of_same o (fun f => state ▸ f)
          (kept .sendFin (by decide)) (kept .sendIss (by decide)))
        (fun _ => TcpLayerTopRowReads.fastUnaLe_of_not_fast (TcpLayerTopTimersTickRtoShape.CongestionBackoff.not_fast congestion))
    · -- 3. `RowPathCong row after`
      have hv : TcpLayerTopRowPath.rowIpVersion row = TcpLayerTopRowPath.rowIpVersion r := by
        unfold TcpLayerTopRowPath.rowIpVersion; rw [kept .ends (by decide)]
      have ho : TcpLayerTopRowPath.rowOptions row = TcpLayerTopRowPath.rowOptions r := by
        unfold TcpLayerTopRowPath.rowOptions; rw [kept .agreed (by decide)]
      have hpath_eq : ∀ rb k, TcpLayerTopRowPath.cfgPath rb k (TcpLayerTopRowPath.rowIpVersion r) after.proto =
          TcpLayerTopRowPath.cfgPath rb k (TcpLayerTopRowPath.rowIpVersion r) inc.proto := by
        intro rb k
        unfold TcpLayerTopRowPath.cfgPath
        rw [logEq]
        cases (!TcpLayerTopTimersTickRtoCond.rtoZwp r && ectEver inc.proto) with
        | false => rfl
        | true =>
          exact TcpLayerTopRowPath.pathLimit_append_quiet _ inc.proto [.cwndReduced s.clock.val]
            (fun e he _ _ => by simp at he; subst he; exact ⟨nofun, nofun⟩)
      exact
        { path_sync := fun _ hntw rb k => by
            rw [hrow_pmss, hv, hpath_eq rb k]; rw [state] at hntw
            exact hpath0.path_sync four hntw rb k
          mss_path := fun _ hntw hfar => by
            rw [congestion.1, ho, hrow_pmss]; rw [state] at hntw; rw [hrow_pmss] at hfar
            exact hpath0.mss_path four hntw hfar
          path_floor := fun _ hntw => by
            rw [hrow_pmss]; rw [state] at hntw
            exact hpath0.path_floor four hntw }
    · -- 4. `RowSackCong (runsLaw laws) row after`
      exact TcpLayerTopRowSack.RowSackCong.of_empty (by rw [fields.sacked_eq]; rfl)
        (fun _ => by
          rw [show after.agreed = inc.agreed from rfl, hafter_ent_assoc,
            TcpLayerTopRowSack.sackedBlocks_append _ _ tail
              (fun e he t => (htail_quiet e he).2.1 t)
              (fun e he x m heq => by
                have hq := (htail_quiet e he).1
                subst heq
                simp [Entry.event?] at hq),
            TcpLayerTopRowSack.sackedBlocks_timeout])
  refine ⟨rowOut, afterRange, TcpLayerTopTimersTickRtoOk.timer_resend_cursor_backoff slot branch run,
    containsAfter, ?_, ?_, atClock, own, ?_, timedOut, ?_⟩
  · rw [installedEq]; exact TcpLayerTopFrameHost.slot_at step
  · simpa only [installedEq] using framed.1
  · rw [installedEq]; exact TcpLayerTopTimersTickRelOut.tickFrame_of_slotUpdate update rfl rfl
  · rw [installedEq]
    exact ⟨records, postReads, ⟨postRows, hRecInstalled⟩, postNotBefore, postDue, otherRecords⟩

/-- `RowsInvPlus` upgrade of `TickRowRecordsAfter`. -/
def TickRowRecordsAfterPlus (laws : TcpStorageLaws mem) (config : memory.Config)
    (key : Std.Array U8 32#usize) (s' : Tcp M Bf Rn Rw Ow)
    (cs : Nat → List (Inc Msg)) (l : List (CallsEv Msg)) (h : List LayerEv)
    (changed : Nat) (clock : U64) (es : List (CallsEv Msg)) : Prop :=
  TcpTopRel mem laws config key s' (l ++ es) h ∧
    (tcpHostForm config.receive_bytes key).At clock.val es ∧
    (∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e) ∧
    ∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog (l ++ es)) cs' ∧
      RowsInvPlus mem laws config key s' cs' (l ++ es) ∧
      NotBeforeInv mem laws s' cs' (l ++ es) ∧ DueInv mem laws s' cs' (l ++ es) ∧
      (∀ n, n ≠ changed → cs' n = cs n) ∧
      Machines.Calls.OnTime (tcpHostForm config.receive_bytes key) l es clock.val clock.val

/-- `RowsInvPlus` upgrade of `TickRowRecords`. -/
def TickRowRecordsPlus (laws : TcpStorageLaws mem) (config : memory.Config)
    (key : Std.Array U8 32#usize) (s' : Tcp M Bf Rn Rw Ow)
    (cs : Nat → List (Inc Msg)) (l : List (CallsEv Msg)) (h : List LayerEv)
    (changed : Nat) (clock : U64) : Prop :=
  ∃ es, TickRowRecordsAfterPlus laws config key s' cs l h changed clock es

/-- `RowsInvPlus` upgrade of `SelectedTickReceipt`. -/
def SelectedTickReceiptPlus (laws : TcpStorageLaws mem) (config : memory.Config)
    (key : Std.Array U8 32#usize) (guard : conn.Conn Bf Rn → U64 → Prop)
    (events : Option (List (CallsEv Msg) → Prop) := none) : Prop :=
  ∀ (s s' : Tcp M Bf Rn Rw Ow) (cs : Nat → List (Inc Msg)) (l : List (CallsEv Msg))
    (h : List LayerEv) (i : Usize) (r : conn.Conn Bf Rn) (closed : Bool),
    TcpTopRel mem laws config key s l h →
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
    RowsInvPlus mem laws config key s cs l →
    NotBeforeInv mem laws s cs l → DueInv mem laws s cs l →
    SlotSome mem s i r → guard r s.clock →
    Tcp.tick_row_for_take mem s i s.clock = ok (closed, s') →
    TcpLayerTopTimersTickRelOut.TickRowOut mem laws config key s l h i r s.clock closed s' ∧
      match events with
      | none => TickRowRecordsPlus laws config key s' cs l h (slotRecordId i r) s.clock
      | some allowed => ∃ es, allowed es ∧ TickRowRecordsAfterPlus laws config key s' cs l h
          (slotRecordId i r) s.clock es

/-- A deferred expiry keeps the selected records and exposes its native close outcome. -/
def SelectedDeferredTickReceiptPlus (laws : TcpStorageLaws mem) (config : memory.Config)
    (key : Std.Array U8 32#usize) (guard : conn.Conn Bf Rn → U64 → Prop) : Prop :=
  ∀ (s after : Tcp M Bf Rn Rw Ow) (cs : Nat → List (Inc Msg)) (l : List (CallsEv Msg))
    (h : List LayerEv) (slot : Usize) (row : conn.Conn Bf Rn) (closed : Bool),
    TcpTopRel mem laws config key s l h →
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
    RowsInvPlus mem laws config key s cs l →
    NotBeforeInv mem laws s cs l → DueInv mem laws s cs l →
    SlotSome mem s slot row → guard row s.clock →
    Tcp.tick_row_for_take mem s slot s.clock = ok (closed, after) →
    TcpLayerTopTimersTickRelOut.TickRowOut mem laws config key s l h slot row s.clock closed after ∧
    TickRowRecordsPlus laws config key after cs l h (slotRecordId slot row) s.clock ∧
    (TcpLayerTopTimersTickRtoShape.RtoR2Hit row s.clock →
      TcpLayerTopTimersTickDeferredReceipt.DeferredR2Installed mem after slot row s.clock closed) ∧
    row.retrans.first_handoff = .Deferred

theorem SelectedDeferredTickReceiptPlus.toSelectedTickReceiptPlus
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {guard : conn.Conn Bf Rn → U64 → Prop}
    (receipt : SelectedDeferredTickReceiptPlus laws config key guard) :
    SelectedTickReceiptPlus laws config key guard := by
  intro s after cs l h slot row closed rel reads rows nb due selected branch tick
  obtain ⟨out, records, _, _⟩ := receipt s after cs l h slot row closed rel reads rows nb due
    selected branch tick
  exact ⟨out, records⟩

/-- Restore the selected records and keep the timer's exact event suffix. -/
theorem tickRowRecordsPlus_of_deferredKeep {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize} {s after : Tcp M Bf Rn Rw Ow}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {h : List LayerEv}
    {slot : Usize} {row : conn.Conn Bf Rn} {clock : U64}
    (kept : TcpLayerTopTimersTickDeferredReceipt.TickRowRecordsKeep laws config key s after cs l h slot row clock)
    (old : RecordsInv laws s cs) :
    TickRowRecordsPlus laws config key after cs l h (slotRecordId slot row) clock := by
  obtain ⟨events, rel, atNow, own, next, reads, rows, nb, due, other, onTime, preserve⟩ := kept
  exact ⟨events, rel, atNow, own, next, reads, ⟨rows, preserve old⟩, nb, due, other, onTime⟩

/-- Both deferred expiry receipts use the same selected host records and TIME-WAIT restoration. -/
theorem selectedDeferredTickReceiptsPlus_of_native
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    (origins : ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {h : List LayerEv},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInvPlus mem laws config key s cs l →
      NotBeforeInv mem laws s cs l → DueInv mem laws s cs l →
      TcpLayerTopTimersTickDeferredReceipt.DeferredHostInputs mem s cs) :
    SelectedDeferredTickReceiptPlus laws config key TcpLayerTopTimersTickRtoOk.TickDeferredDue ∧
    SelectedDeferredTickReceiptPlus laws config key
      (fun row now => TcpLayerTopTimersTickRtoOk.TickHeldDeferred row now ∧
        TcpLayerTopTimersTickRtoOk.DeferredDeadlineDue row now) := by
  constructor
  · intro s after cs l h slot row closed rel reads rows nb due selected branch tick
    obtain ⟨out, kept, installed, marker⟩ :=
      TcpLayerTopTimersTickDeferredReceipt.tick_deferred_unheld_receipt_with_r2
        rel reads rows.1 nb due selected branch (origins rel reads rows nb due) tick
    exact ⟨out, tickRowRecordsPlus_of_deferredKeep kept rows.2, installed, marker⟩
  · intro s after cs l h slot row closed rel reads rows nb due selected branch tick
    obtain ⟨out, kept, installed⟩ :=
      TcpLayerTopTimersTickDeferredReceipt.tick_deferred_heldExpiry_receipt_with_r2
        rel reads rows.1 nb due selected branch (origins rel reads rows nb due) tick
    exact ⟨out, tickRowRecordsPlus_of_deferredKeep kept rows.2, installed, branch.1.2⟩

/-- `RowsInvPlus` upgrade of `TickDeferredReceipt`. -/
structure TickDeferredReceiptPlus (laws : TcpStorageLaws mem) (config : memory.Config)
    (key : Std.Array U8 32#usize) : Prop where
  unheld : SelectedTickReceiptPlus laws config key TcpLayerTopTimersTickRtoOk.TickDeferredDue
  heldFuture : SelectedTickReceiptPlus laws config key
    (fun row now => TcpLayerTopTimersTickRtoOk.TickHeldDeferred row now ∧
      ¬ TcpLayerTopTimersTickRtoOk.DeferredDeadlineDue row now)
    (some fun es => ∀ nm pair t,
      TcpLayerTopTimersTickCloseLog.closeEv nm pair (.timerExpired t) ∉ es)
  heldExpiry : SelectedTickReceiptPlus laws config key
    (fun row now => TcpLayerTopTimersTickRtoOk.TickHeldDeferred row now ∧
      TcpLayerTopTimersTickRtoOk.DeferredDeadlineDue row now)

private theorem tick_outstanding_retransmit_shape
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {now : U64} {ro ao : Bool} {i : Usize} {r row : conn.Conn Bf Rn}
    (inv : TcpLayerTopTimersTickSlot.SlotInv laws config key cs l now ro ao i r)
    (four : HasFourTuple r.state)
    (tw : ¬ TcpLayerTopTimersTickReturnRun.TwDue r now)
    (wake : r.timers.wake.val ≤ now.val ∧ r.timers.wake.val < seq.FAR.val)
    (noIdle : TcpLayerTopTimersTickCalmIdle.IdleNoClose r now)
    (retransmit : r.timers.retransmit.val ≤ now.val ∧ r.timers.retransmit.val < seq.FAR.val)
    (outstanding : r.send.una.val < r.send.max.val)
    (run : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst r now = ok row) :
    ∃ rowI r2,
      TcpLayerTopTimersTickCalmIdle.IdleKept
        ({ ({ r with now := now } : conn.Conn Bf Rn) with owes := true } : conn.Conn Bf Rn)
        rowI now ∧
      output.Conn.retransmit_timeout mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst rowI now = ok r2 ∧
      row.state = r2.state := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ :=
    TcpLayerTopTimersTickCloseRow.tick_premises inv four
  have hnow' : (if r.now.val < now.val then now else r.now) = now := by
    have := inv.row_now_le
    split <;> [rfl; exact UScalar.eq_of_val_eq (by omega)]
  have hspec := TcpLayerTopTimersTickRto.output_tick_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    r now p1 p2 p3 p4 p5 p6 p7 p8 p9 p10
  dsimp only at hspec
  rw [hnow'] at hspec
  obtain ⟨row', htick, _, _, hwake⟩ := hspec
  obtain rfl := ok_inj (run.symm.trans htick)
  obtain ⟨closed, rowI, hidl, _, hcf⟩ := hwake ⟨wake, tw⟩
  obtain ⟨rI', hI'⟩ := TcpLayerTopTimersTickCalmIdle.idle_due_kept_of
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    ({ ({ r with now := now } : conn.Conn Bf Rn) with owes := true } : conn.Conn Bf Rn) now
    p1 (by simpa [keepAliveDeadline, userTimeoutDeadline] using p10) noIdle
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj (hidl.symm.trans hI'))
  obtain ⟨hk, _⟩ := TcpLayerTopTimersTickCalmIdle.idle_due_kept
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    ({ ({ r with now := now } : conn.Conn Bf Rn) with owes := true } : conn.Conn Bf Rn) rowI now
    p1 (by simpa [keepAliveDeadline, userTimeoutDeadline] using p10) hI'
  obtain ⟨_, _, _, _, _, _, _, _, _, f10, _, _, _, _, f15, _, _, _, _, _, _⟩ :=
    TcpLayerTopTimersTickCalmIdle.idleKept_fields hk
  obtain ⟨r2, hstep, _, _, _, _, _, _, _, hrow_eq⟩ := hcf rfl
  have hrtI : rowI.timers.retransmit.val ≤ now.val ∧ rowI.timers.retransmit.val < seq.FAR.val := by
    rw [f15]; exact retransmit
  have hmaxI : rowI.send.una.val < rowI.send.max.val := by rw [f10]; exact outstanding
  have active : ¬ ((decide (rowI.send.max = rowI.send.una) && rowI.ecn.timer_hold) = true) := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    rintro ⟨same, _⟩
    rw [same] at hmaxI
    exact Nat.lt_irrefl _ hmaxI
  simp only [hrtI, active, ↓reduceIte] at hstep
  exact ⟨rowI, r2, hk, hstep, by rw [hrow_eq]⟩

private theorem tick_r2_post_state
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {now : U64} {ro ao : Bool} {i : Usize} {r row : conn.Conn Bf Rn}
    (inv : TcpLayerTopTimersTickSlot.SlotInv laws config key cs l now ro ao i r)
    (four : HasFourTuple r.state)
    (tw : ¬ TcpLayerTopTimersTickReturnRun.TwDue r now)
    (wake : r.timers.wake.val ≤ now.val ∧ r.timers.wake.val < seq.FAR.val)
    (noIdle : TcpLayerTopTimersTickCalmIdle.IdleNoClose r now)
    (retransmit : r.timers.retransmit.val ≤ now.val ∧ r.timers.retransmit.val < seq.FAR.val)
    (outstanding : r.send.una.val < r.send.max.val)
    (hit : TcpLayerTopTimersTickRtoShape.RtoR2Hit r now)
    (run : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst r now = ok row) :
    (r.state = .SynReceived → ¬ (r.reopen.from_tw = true ∧ r.reopen.saved.isSome = true) →
      r.opened = conn.Opened.Passive → row.state = .Listen) ∧
    (¬ (r.state = .SynReceived ∧
        ((r.reopen.from_tw = true ∧ r.reopen.saved.isSome = true) ∨
          r.opened = conn.Opened.Passive)) →
      row.state = .Closed) := by
  obtain ⟨_, p2, p3, p4, p5, p6, p7, p8, p9, _⟩ :=
    TcpLayerTopTimersTickCloseRow.tick_premises inv four
  obtain ⟨rowI, r2, hk, hrto_r, hrow_st_eq⟩ :=
    tick_outstanding_retransmit_shape inv four tw wake noIdle retransmit outstanding run
  have hitI : TcpLayerTopTimersTickRtoShape.RtoR2Hit rowI now :=
    (TcpLayerTopTimersTickRtoShape.rtoR2Hit_idleKept hk).mpr hit
  obtain ⟨f1, _, _, _, _, _, _, _, _, f10, _, _, _, _, _, _, _, _, f19, f20, f21⟩ :=
    TcpLayerTopTimersTickCalmIdle.idleKept_fields hk
  have imore := TcpLayerTopTimersTickRtoShape.idleKept_more hk
  obtain ⟨r2', hrto_sp, hr2_hit, _⟩ := TcpLayerTopTimersTickRto.retransmit_timeout_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    rowI now (by rw [f10]; exact p2) (by rw [f10]; exact p3) (by rw [f19]; exact p4)
    (by rw [f21]; exact p5) (by rw [f21]; exact p6) (by rw [f20]; exact p7)
    (by rw [f20]; exact p8) (by rw [f20]; exact p9)
  have hr2_eq' : r2 = r2' := ok_inj (hrto_r.symm.trans hrto_sp)
  have hopI : rowI.incarnation.opened = r.opened := imore.2.2.2.2.2.2.2.1
  have hreopI : rowI.reopen = r.reopen := imore.2.2.2.2.2.2.2.2.1
  refine ⟨fun hsr hns hp => ?_, fun hnot => ?_⟩
  · have hlisten := (hr2_hit hitI).2.1 ⟨f1.trans hsr, by rw [hreopI]; exact hns,
      by rw [hopI]; exact hp⟩
    obtain ⟨_, rowL, _, hla', hrowL, _⟩ :=
      TcpLayerTopTimersTickRto.listen_again_spec
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst _
    have hr2'_eq : r2' = rowL := ok_inj (hlisten.symm.trans hla')
    rw [hrow_st_eq, hr2_eq', hr2'_eq, hrowL]
  · obtain ⟨_, _, hr2_cl⟩ := (hr2_hit hitI).2.2 (by
      rintro ⟨hsrI, hsp⟩
      apply hnot
      refine ⟨f1.symm.trans hsrI, ?_⟩
      rcases hsp with hs | hp
      · rw [hreopI] at hs; exact Or.inl hs
      · rw [hopI] at hp; exact Or.inr hp)
    rw [hrow_st_eq, hr2_eq', hr2_cl]

/-- Full 8-way due-tick `RowsInvPlus` dispatch mirroring `tick_row_due_records`:
covers `TwDue`, `IdleUt`, `ReturnTw`, `ReturnListen`, `CloseR2`, `TickRtoBackoff`,
`TickEcnRelease` (`.None` and `.Deferred`), and `TickCalm`. -/
theorem tick_row_due_records_plus {s s' : Tcp M Bf Rn Rw Ow}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {r : conn.Conn Bf Rn} {closed : Bool}
    (rel : TcpTopRel mem laws config key s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rows : RowsInvPlus mem laws config key s cs l)
    (notBefore : NotBeforeInv mem laws s cs l) (dueBefore : DueInv mem laws s cs l)
    (present : SlotSome mem s i r)
    (tick : Tcp.tick_row_for_take mem s i s.clock = ok (closed, s'))
    (due : TcpLayerTopTimersTickEarly.TickDue r s.clock)
    (deferred : TickDeferredReceiptPlus (mem := mem) laws config key) :
    TcpLayerTopTimersTickRelOut.TickRowOut mem laws config key s l h i r s.clock closed s' ∧
    TickRowRecordsPlus laws config key s' cs l h (slotRecordId i r) s.clock := by
  have inputs := TcpLayerTopTimersTickRecordInputs.tickRecordInputsCs_of_rowsInvPlus
    (clk := s.clock) rel reads rows present
  have calmOut (calm : TcpLayerTopTimersTickCalm.TickCalm
      { r with now := if s.clock > r.now then s.clock else r.now } s.clock) :
      TcpLayerTopTimersTickRelOut.TickRowOut mem laws config key s l h i r s.clock closed s' ∧
      TickRowRecordsPlus laws config key s' cs l h (slotRecordId i r) s.clock := by
    obtain ⟨out, kept, newRows, newNotBefore, newDue⟩ :=
      tick_row_out_calm_plus rel reads rows notBefore dueBefore rfl present due calm tick
    refine ⟨out, [], ?_, ?_, ?_, cs, ?_, ?_, ?_, ?_, (fun _ _ => rfl), ?_⟩
    · simpa only [List.append_nil] using kept
    · intro _ found; cases found
    · intro _ found; cases found
    · simpa only [List.append_nil] using reads
    · simpa only [List.append_nil] using newRows
    · simpa only [List.append_nil] using newNotBefore
    · simpa only [List.append_nil] using newDue
    · intro hrec; simpa only [List.append_nil] using hrec
  have inv := TcpLayerTopTimersTickSlot.slotInv_of_invs rel.clock_inv rel.host_queue
    rows.1 notBefore dueBefore present
  have four := TcpLayerTopTimersTickRelCalm.hasFourTuple_of_due inv due
  obtain ⟨_, back, read, readMut⟩ := laws.rows.1 s.rows i
  have mutable : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows i =
      ok (some r, back) := by
    obtain ⟨_, _, _, slotRead⟩ := present
    rw [read] at slotRead
    rw [readMut, ok_inj slotRead]
  obtain ⟨row, run⟩ := TcpLayerTopTimersTickRelCalm.output_tick_exists
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    s.clock inv four
  by_cases tw : TcpLayerTopTimersTickReturnRun.TwDue r s.clock
  · have hH := TcpLayerTopTimersTickCloseIdle.tick_row_out_close_with_timing
      reads rows.1 notBefore dueBefore rel rfl present (Or.inl tw) tick
    have hgone : ∀ r', SlotSome mem s' i r' → ¬ HasFourTuple r'.state := by
      obtain ⟨_, _, _, _, _, _, r0, slot0, _, stateCases⟩ := hH.1
      intro r' hslot'
      obtain ⟨_, _, _, hr0⟩ := slot0
      obtain ⟨_, _, _, hr'⟩ := hslot'
      obtain rfl := Option.some.inj (ok_inj (hr0.symm.trans hr'))
      rcases stateCases with _ | hcl | ⟨hsr, _⟩
      · obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ :=
          TcpLayerTopTimersTickCloseRow.tick_premises inv four
        have hspec := TcpLayerTopTimersTickRto.output_tick_spec
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          r s.clock p1 p2 p3 p4 p5 p6 p7 p8 p9 p10
        obtain ⟨row', htick_sp, _, htw_cl, _⟩ := hspec
        obtain rfl := ok_inj (run.symm.trans htick_sp)
        have hdue_raw : (r.timers.wake.val ≤ s.clock.val ∧ r.timers.wake.val < seq.FAR.val) ∨
            (s.clock = seq.FAR ∧ r.incarnation.tw_at_far = true) := by
          rcases due with hw | ⟨_, reached | far⟩
          · exact Or.inl hw
          · have leWait : r.timers.wake.val ≤ r.timers.time_wait.val := by
              rw [inv.timers_wake_eq]
              exact (Nat.min_le_right ..).trans ((Nat.min_le_right ..).trans (Nat.min_le_left ..))
            exact Or.inl ⟨leWait.trans reached.1, Nat.lt_of_le_of_lt leWait reached.2⟩
          · exact Or.inr far
        have hrunT : TcpLayerTopTimersTickTake.TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst r s.clock row := by
          unfold TcpLayerTopTimersTickTake.TickRun
          simp only [hdue_raw, ↓reduceIte]
          exact (TcpLayerTopTimersTickHost.output_tick_bumped _ _ _ _ r s.clock).trans run
        have hcl_st : ¬ HasFourTuple row.state :=
          TcpLayerTopRowsInvPlusTimers.closed_of_close_row (htw_cl tw)
        have hnb : TcpLayerTopTimersTickTake.backToListen r.state row.state = false := by
          rw [tw.1]; rfl
        have ht_eq := tick
        rw [TcpLayerTopTimersTickTake.tick_row_for_take_spec mem s i s.clock r row back mutable hrunT,
          hnb] at ht_eq
        simp only [Bool.false_eq_true, ↓reduceIte] at ht_eq
        obtain ⟨_, hs'_eq⟩ := Prod.mk.inj (ok_inj ht_eq)
        have hup := TcpLayerTopTimersTickHost.slotUpdate_raise (laws := laws) (row1 := row) mutable
        rw [← hs'_eq] at hr0
        obtain rfl := Option.some.inj (ok_inj (hup.at_row.symm.trans hr0))
        exact hcl_st
      · rw [hcl]; exact id
      · rw [tw.1] at hsr; cases hsr
    exact TcpLayerTopRowsInvPlusTimers.tick_row_out_close_with_timing_plus present hH rows.2 hgone
  · have wake : r.timers.wake.val ≤ s.clock.val ∧ r.timers.wake.val < seq.FAR.val :=
      due.resolve_right tw
    by_cases idle : (r.user_timeout_at.val ≤ s.clock.val ∧ r.user_timeout_at.val < seq.FAR.val) ∨
        TcpLayerTopTimersTickRow.idleUtAtFar r s.clock
    · have hH := TcpLayerTopTimersTickCloseIdle.tick_row_out_close_with_timing
        reads rows.1 notBefore dueBefore rel rfl present (Or.inr ⟨wake, tw, idle⟩) tick
      have hgone : ∀ r', SlotSome mem s' i r' → ¬ HasFourTuple r'.state := by
        intro r' hslot'
        obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ :=
          TcpLayerTopTimersTickCloseRow.tick_premises inv four
        have hspec := TcpLayerTopTimersTickRto.output_tick_spec
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          r s.clock p1 p2 p3 p4 p5 p6 p7 p8 p9 p10
        obtain ⟨row', htick_sp, _, _, hwake_sp⟩ := hspec
        obtain rfl := ok_inj (run.symm.trans htick_sp)
        obtain ⟨closedI, rowI, hidl, hcl_true, _⟩ := hwake_sp ⟨wake, tw⟩
        have hnow_eq : (if r.now.val < s.clock.val then s.clock else r.now) = s.clock := by
          have := inv.row_now_le; split <;> [rfl; exact UScalar.eq_of_val_eq (by omega)]
        obtain ⟨cl2, rI2, hidl_sp, htrue_sp, hfalse_sp⟩ := TcpLayerTopTimersTickRow.idle_due_spec
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          ({ r with now := if r.now.val < s.clock.val then s.clock else r.now, owes := true } : conn.Conn Bf Rn)
          s.clock p1
          (by simpa [hnow_eq, keepAliveDeadline, userTimeoutDeadline] using p10)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj (hidl.symm.trans hidl_sp))
        cases closedI with
        | false =>
          obtain ⟨⟨hut, hfar⟩, _⟩ := hfalse_sp rfl
          rcases idle with h1 | h2
          · exact (hut h1).elim
          · exact (hfar (by simpa [TcpLayerTopTimersTickRow.idleUtAtFar, hnow_eq] using h2)).elim
        | true =>
          obtain rfl := hcl_true rfl
          obtain ⟨_, _, hrow_eq⟩ := (htrue_sp rfl).2
          have hrow_closed : row.state = .Closed := by rw [hrow_eq]
          have hrunT : TcpLayerTopTimersTickTake.TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
              mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
              mem.coreconvertAsMutSelf_RunsSliceRunInst r s.clock row := by
            unfold TcpLayerTopTimersTickTake.TickRun
            simp only [Or.inl wake, ↓reduceIte]
            exact (TcpLayerTopTimersTickHost.output_tick_bumped _ _ _ _ r s.clock).trans run
          have hnb : TcpLayerTopTimersTickTake.backToListen r.state row.state = false := by
            rw [hrow_closed]; cases r.state <;> rfl
          have ht_eq := tick
          rw [TcpLayerTopTimersTickTake.tick_row_for_take_spec mem s i s.clock r row back mutable hrunT,
            hnb] at ht_eq
          simp only [Bool.false_eq_true, ↓reduceIte] at ht_eq
          obtain ⟨_, hs'_eq⟩ := Prod.mk.inj (ok_inj ht_eq)
          have hup := TcpLayerTopTimersTickHost.slotUpdate_raise (laws := laws) (row1 := row) mutable
          obtain ⟨_, _, _, hr'⟩ := hslot'
          rw [← hs'_eq] at hr'
          obtain rfl := Option.some.inj (ok_inj (hup.at_row.symm.trans hr'))
          rw [hrow_closed]; exact id
      exact TcpLayerTopRowsInvPlusTimers.tick_row_out_close_with_timing_plus present hH rows.2 hgone
    · have noIdle : TcpLayerTopTimersTickCalmIdle.IdleNoClose r s.clock :=
        ⟨fun x => idle (Or.inl x), fun x => idle (Or.inr x)⟩
      by_cases retransmit : r.timers.retransmit.val ≤ s.clock.val ∧
          r.timers.retransmit.val < seq.FAR.val
      · by_cases outstanding : r.send.una.val < r.send.max.val
        · by_cases hit : TcpLayerTopTimersTickRtoShape.RtoR2Hit r s.clock
          · obtain ⟨hr2_listen_st, hr2_close_st⟩ :=
              tick_r2_post_state inv four tw wake noIdle retransmit outstanding hit run
            by_cases synReceived : r.state = .SynReceived
            · have returnDue : TcpLayerTopTimersTickReturnRun.ReturnDue r s.clock :=
                ⟨synReceived, wake, noIdle, retransmit, outstanding, hit⟩
              by_cases saved : r.reopen.from_tw = true ∧ r.reopen.saved.isSome = true
              · have hH := TcpLayerTopTimersTickReturnOut.tick_row_out_return_tw_with_timing_records
                  rel reads rows.1 notBefore dueBefore rfl present ⟨returnDue, saved⟩
                  (inputs.2.1 four outstanding hit).1 tick
                obtain ⟨out, es, kept, atNow, own, _, cs', postReads, postReadsRows, postNb, postDue,
                  off, _, timed⟩ :=
                  TcpLayerTopRowsInvPlusReturns.tick_row_out_return_tw_with_timing_plus
                    present hH rows.2 (fun r' _ _ _ hr' tw' hL _ savedEst => by
                      have hrunT : TcpLayerTopTimersTickTake.TickRun
                          mem.coreconvertAsRefSelf_BufferSliceU8Inst
                          mem.coreconvertAsMutSelf_BufferSliceU8Inst
                          mem.coreconvertAsRefSelf_RunsSliceRunInst
                          mem.coreconvertAsMutSelf_RunsSliceRunInst r s.clock row := by
                        unfold TcpLayerTopTimersTickTake.TickRun
                        simp only [Or.inl wake, ↓reduceIte]
                        exact (TcpLayerTopTimersTickHost.output_tick_bumped _ _ _ _ r s.clock).trans run
                      have hpre := TcpLayerTopRowsInvPlusReturns.runPre_of_slotInv inv four
                      have hnb : TcpLayerTopTimersTickTake.backToListen r.state row.state = false := by
                        unfold TcpLayerTopTimersTickTake.backToListen
                        rcases TcpLayerTopRowsInvPlusReturns.return_tw_run_state inv.row_now_le hpre
                            ⟨returnDue, saved⟩ run with hst | hst <;>
                          rw [hst] <;> simp
                      have ht_eq := tick
                      rw [TcpLayerTopTimersTickTake.tick_row_for_take_spec mem s i s.clock r row back
                        mutable hrunT, hnb] at ht_eq
                      simp only [Bool.false_eq_true, ↓reduceIte] at ht_eq
                      obtain ⟨_, hs'_eq⟩ := Prod.mk.inj (ok_inj ht_eq)
                      have hup := TcpLayerTopTimersTickHost.slotUpdate_raise (laws := laws) (row1 := row)
                        mutable
                      obtain ⟨_, _, _, hr0⟩ := hr'
                      rw [← hs'_eq] at hr0
                      obtain rfl := Option.some.inj (ok_inj (hup.at_row.symm.trans hr0))
                      exact TcpLayerTopRowsInvPlusReturns.rowRecords_return_tw_of_run rows.1 inv present
                        inv.row_now_le ⟨returnDue, saved⟩ run tw' hL savedEst)
                exact ⟨out, es, kept, atNow, own, cs', postReads, postReadsRows, postNb, postDue, off, timed⟩
              · by_cases passive : r.opened = conn.Opened.Passive
                · have hH := TcpLayerTopTimersTickReturnOut.tick_row_out_return_listen_with_timing
                    rel reads rows.1 notBefore dueBefore rfl present ⟨returnDue, saved, passive⟩
                    (inputs.2.1 four outstanding hit).1 tick
                  have hgone : ∀ r', SlotSome mem s' i r' → ¬ HasFourTuple r'.state := by
                    intro r' hslot'
                    have hrow_st : row.state = .Listen := hr2_listen_st synReceived saved passive
                    have hrunT : TcpLayerTopTimersTickTake.TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
                        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
                        mem.coreconvertAsMutSelf_RunsSliceRunInst r s.clock row := by
                      unfold TcpLayerTopTimersTickTake.TickRun
                      simp only [Or.inl wake, ↓reduceIte]
                      exact (TcpLayerTopTimersTickHost.output_tick_bumped _ _ _ _ r s.clock).trans run
                    have hbtl : TcpLayerTopTimersTickTake.backToListen r.state row.state = true := by
                      rw [synReceived, hrow_st]; rfl
                    have ht_eq := tick
                    rw [TcpLayerTopTimersTickTake.tick_row_for_take_spec mem s i s.clock r row back mutable hrunT,
                      hbtl] at ht_eq
                    simp only [↓reduceIte] at ht_eq
                    obtain ⟨⟨clS, sSet⟩, hset, ht_eq⟩ := bind_ok_inv ht_eq
                    simp only [uncurry_apply_pair] at ht_eq
                    obtain ⟨_, hs'_eq⟩ := Prod.mk.inj (ok_inj ht_eq)
                    obtain ⟨cnt0, hcnt0, hlt0, _⟩ := present
                    obtain ⟨sameCntB, readBackB⟩ := laws.rows.2.1 s.rows i r back mutable row
                    have hslotB : SlotSome mem { s with rows := back (some row) } i row :=
                      ⟨cnt0, sameCntB.trans hcnt0, hlt0, by
                        change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some row)) i = _
                        rw [readBackB]; simp⟩
                    by_cases hconf : TcpLayerTopHandshakeSynRecvSettle.ListenConflict mem
                        { s with rows := back (some row) } i row.ends.local_port row.bound
                    · obtain ⟨_, rowCl, _, hclRow, _⟩ := TcpLayerTopTimersTickRow.close_row_spec
                        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
                        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row
                      obtain ⟨backCl, mutCl, hsetCl⟩ :=
                        TcpLayerTopHandshakeSynRecvSettle.settle_listen_close_spec laws
                          { s with rows := back (some row) } i row rowCl hslotB hconf hclRow
                      obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj (hsetCl.symm.trans hset))
                      obtain ⟨_, readCl⟩ := laws.rows.2.1 (back (some row)) i row backCl mutCl rowCl
                      obtain ⟨_, _, _, hr'⟩ := hslot'
                      rw [← hs'_eq] at hr'
                      change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (backCl (some rowCl)) i = _ at hr'
                      rw [readCl] at hr'; simp at hr'
                      subst hr'
                      exact TcpLayerTopRowsInvPlusTimers.closed_of_close_row hclRow
                    · have hsetKp := TcpLayerTopHandshakeSynRecvSettle.settle_listen_keep_spec laws
                        { s with rows := back (some row) } i row hslotB hconf
                      obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj (hsetKp.symm.trans hset))
                      obtain ⟨_, _, _, hr'⟩ := hslot'
                      rw [← hs'_eq] at hr'
                      change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some row)) i = _ at hr'
                      rw [readBackB] at hr'; simp at hr'
                      subst hr'
                      rw [hrow_st]; exact id
                  obtain ⟨out, es, kept, atNow, own, _, rest⟩ :=
                    TcpLayerTopRowsInvPlusTimers.tick_row_out_return_listen_with_timing_plus
                      present hH rows.2 hgone
                  exact ⟨out, es, kept, atNow, own, rest⟩
                · have hH := TcpLayerTopTimersTickCloseR2.tick_row_out_r2_with_timing_cs
                    reads rows.1 notBefore dueBefore rel rfl present wake noIdle retransmit outstanding hit
                    (inputs.2.1 four outstanding hit).2
                    (by rintro ⟨_, savedOrPassive⟩; exact savedOrPassive.elim saved passive) tick
                  have hgone : ∀ r', SlotSome mem s' i r' → ¬ HasFourTuple r'.state := by
                    intro r' hslot'
                    have hrow_st : row.state = .Closed := hr2_close_st
                      (by rintro ⟨_, savedOrPassive⟩; exact savedOrPassive.elim saved passive)
                    have hrunT : TcpLayerTopTimersTickTake.TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
                        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
                        mem.coreconvertAsMutSelf_RunsSliceRunInst r s.clock row := by
                      unfold TcpLayerTopTimersTickTake.TickRun
                      simp only [Or.inl wake, ↓reduceIte]
                      exact (TcpLayerTopTimersTickHost.output_tick_bumped _ _ _ _ r s.clock).trans run
                    have hnb : TcpLayerTopTimersTickTake.backToListen r.state row.state = false := by
                      rw [hrow_st]; cases r.state <;> rfl
                    have ht_eq := tick
                    rw [TcpLayerTopTimersTickTake.tick_row_for_take_spec mem s i s.clock r row back mutable hrunT,
                      hnb] at ht_eq
                    simp only [Bool.false_eq_true, ↓reduceIte] at ht_eq
                    obtain ⟨_, hs'_eq⟩ := Prod.mk.inj (ok_inj ht_eq)
                    have hup := TcpLayerTopTimersTickHost.slotUpdate_raise (laws := laws) (row1 := row) mutable
                    obtain ⟨_, _, _, hr'⟩ := hslot'
                    rw [← hs'_eq] at hr'
                    obtain rfl := Option.some.inj (ok_inj (hup.at_row.symm.trans hr'))
                    rw [hrow_st]; exact id
                  exact TcpLayerTopRowsInvPlusTimers.tick_row_out_r2_with_timing_plus
                    present hH rows.2 hgone
            · have hH := TcpLayerTopTimersTickCloseR2.tick_row_out_r2_with_timing_cs
                reads rows.1 notBefore dueBefore rel rfl present wake noIdle retransmit outstanding hit
                (inputs.2.1 four outstanding hit).2
                (by rintro ⟨same, _⟩; exact synReceived same) tick
              have hgone : ∀ r', SlotSome mem s' i r' → ¬ HasFourTuple r'.state := by
                intro r' hslot'
                have hrow_st : row.state = .Closed := hr2_close_st
                  (by rintro ⟨same, _⟩; exact synReceived same)
                have hrunT : TcpLayerTopTimersTickTake.TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
                    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
                    mem.coreconvertAsMutSelf_RunsSliceRunInst r s.clock row := by
                  unfold TcpLayerTopTimersTickTake.TickRun
                  simp only [Or.inl wake, ↓reduceIte]
                  exact (TcpLayerTopTimersTickHost.output_tick_bumped _ _ _ _ r s.clock).trans run
                have hnb : TcpLayerTopTimersTickTake.backToListen r.state row.state = false := by
                  rw [hrow_st]; cases r.state <;> rfl
                have ht_eq := tick
                rw [TcpLayerTopTimersTickTake.tick_row_for_take_spec mem s i s.clock r row back mutable hrunT,
                  hnb] at ht_eq
                simp only [Bool.false_eq_true, ↓reduceIte] at ht_eq
                obtain ⟨_, hs'_eq⟩ := Prod.mk.inj (ok_inj ht_eq)
                have hup := TcpLayerTopTimersTickHost.slotUpdate_raise (laws := laws) (row1 := row) mutable
                obtain ⟨_, _, _, hr'⟩ := hslot'
                rw [← hs'_eq] at hr'
                obtain rfl := Option.some.inj (ok_inj (hup.at_row.symm.trans hr'))
                rw [hrow_st]; exact id
              exact TcpLayerTopRowsInvPlusTimers.tick_row_out_r2_with_timing_plus
                present hH rows.2 hgone
          · have branch : TcpLayerTopTimersTickRtoShape.TickRtoBackoff r s.clock :=
              ⟨tw, wake, noIdle, retransmit, outstanding, hit⟩
            obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, wf⟩ := inv.slot_wf
            obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
              inc, latest, _, _⟩ := wf four
            obtain ⟨init, last⟩ := List.getLast?_eq_some_iff.mp latest
            obtain ⟨out, _, _, _, _, kept, atNow, own, _, timed, cs', postReads,
              postRows, postNotBefore, postDue, otherRecords⟩ :=
                tick_row_out_backoff_plus rel reads rows notBefore dueBefore present mutable last
                  branch run tick (inputs.1 branch init inc last).1 (inputs.1 branch init inc last).2
            exact ⟨out, _, kept, atNow, own, cs', postReads, postRows,
              postNotBefore, postDue, otherRecords, timed⟩
        · by_cases held : r.ecn.timer_hold = true
          · have release : TcpLayerTopTimersTickEcnShape.TickEcnRelease r s.clock :=
              ⟨tw, wake, noIdle.1, retransmit, outstanding, held⟩
            cases marker : r.retrans.first_handoff with
            | None =>
              have bumped := (TcpLayerTopTimersTickHost.output_tick_bumped
                mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
                mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
                r s.clock).trans run
              obtain ⟨out, es, kept, atNow, own, timed, _, cs', postReads,
                postRows, postNotBefore, postDue, otherRecords, _, _, _⟩ :=
                  tick_row_out_ecn_release_plus rel reads rows notBefore dueBefore rfl present
                    mutable release marker bumped tick
              exact ⟨out, es, kept, atNow, own, cs', postReads, postRows,
                postNotBefore, postDue, otherRecords, timed⟩
            | Deferred =>
              by_cases dueDef : TcpLayerTopTimersTickRtoOk.DeferredDeadlineDue r s.clock
              · exact deferred.heldExpiry s s' cs l h i r closed rel reads rows notBefore dueBefore
                  present ⟨⟨release, marker⟩, dueDef⟩ tick
              · obtain ⟨out, es, _, records⟩ := deferred.heldFuture s s' cs l h i r closed rel reads
                  rows notBefore dueBefore present ⟨⟨release, marker⟩, dueDef⟩ tick
                exact ⟨out, es, records⟩
          · have noHold : r.ecn.timer_hold = false := Bool.eq_false_iff.mpr held
            exact deferred.unheld s s' cs l h i r closed rel reads rows notBefore dueBefore present
              ⟨tw, wake, noIdle, retransmit, outstanding, noHold⟩ tick
      · apply calmOut
        change TcpLayerTopTimersTickCalm.TickCalm r s.clock
        exact ⟨tw, fun _ => ⟨noIdle.1, noIdle.2, retransmit⟩⟩

/-- `RowsInvPlus` upgrade of `offer_after_tick_records`. -/
theorem offer_after_tick_records_plus {s : Tcp M Bf Rn Rw Ow} {now : U64}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {r : conn.Conn Bf Rn}
    (rel : TcpTopRel mem laws config key s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rows : RowsInvPlus mem laws config key s cs l)
    (notBefore : NotBeforeInv mem laws s cs l) (dueBefore : DueInv mem laws s cs l)
    (present : SlotSome mem s i r)
    (wake : r.timers.wake.val ≤ s.clock.val ∧ TcpLayerTier1.offerWakeActive r = true)
    (ready : (r.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0)
    (deferred : TickDeferredReceiptPlus (mem := mem) laws config key) :
    ∃ ticked planned back,
      Tcp.offer_after_tick mem s i now s.clock =
        TcpLayerTopTimersProgress.offerTail mem ticked i now planned back ∧
      SlotSome mem ticked i planned ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut ticked.rows i = ok (some planned, back) ∧
      TcpLayerTopTimersTickRelOut.TickFrame mem s ticked i ∧
      TickRowRecordsPlus laws config key ticked cs l h (slotRecordId i r) s.clock := by
  have inv := TcpLayerTopTimersTickSlot.slotInv_of_invs rel.clock_inv rel.host_queue
    rows.1 notBefore dueBefore present
  have wakeCases := TcpLayerTopTimersProgress.offerWakeDue_cases wake.1 wake.2
  have due : TcpLayerTopTimersTickEarly.TickDue r s.clock :=
    wakeCases.imp id (fun h => ⟨h.1, Or.inr h.2⟩)
  obtain ⟨_, _, _, ticked, native, read, tick, _⟩ :=
    TcpLayerTopTimersTickRelCalm.tick_row_for_take_due_exists s s.clock inv present due
  obtain ⟨out, records⟩ :=
    tick_row_due_records_plus rel reads rows notBefore dueBefore present tick due deferred
  obtain ⟨_, _, _, _, tickFrame, _, planned, plannedSlot, _, _⟩ := out
  have ⟨_, _, _, observed⟩ := plannedSlot
  obtain ⟨_, back, again, mutable⟩ := laws.rows.1 ticked.rows i
  rw [observed] at again
  cases ok_inj again
  exact ⟨ticked, planned, back,
    TcpLayerTopTimersProgress.offer_after_tick_of_row_tick mem laws.rows read
      (wakeCases.imp id And.right) ready native
      tick mutable, plannedSlot, mutable, tickFrame, records⟩

/-- `RowsInvPlus` upgrade of `offer_due_records`. -/
theorem offer_due_records_plus {s : Tcp M Bf Rn Rw Ow}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    (now : U64) (rel : TcpTopRel mem laws config key s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rows : RowsInvPlus mem laws config key s cs l)
    (notBefore : NotBeforeInv mem laws s cs l) (dueBefore : DueInv mem laws s cs l)
    (present : SlotSome mem s i row)
    (mutable : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows i = ok (some row, back))
    (wake : row.timers.wake.val ≤ (effNow s now).val ∧ TcpLayerTier1.offerWakeActive row = true)
    (ready : (row.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0)
    (deferred : TickDeferredReceiptPlus (mem := mem) laws config key) :
    let eff := effNow s now
    let t := (tcpHostForm config.receive_bytes key).clock l now
    let clockEvents : List (CallsEv Msg) := if now > s.clock then [.clockTick now.val] else []
    ∃ ticked planned planBack,
      Tcp.offer mem s i now = TcpLayerTopTimersProgress.offerTail mem ticked i now planned planBack ∧
      SlotSome mem ticked i planned ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut ticked.rows i = ok (some planned, planBack) ∧
      TcpLayerTopTimersTickRelOut.TickFrame mem { s with clock := eff } ticked i ∧
      TickRowRecordsPlus laws config key ticked cs (l ++ clockEvents) h (slotRecordId i row) eff ∧
      (tcpHostForm config.receive_bytes key).At t clockEvents ∧
      Machines.Calls.OnTime (tcpHostForm config.receive_bytes key) l clockEvents t t := by
  dsimp only
  let written : Tcp M Bf Rn Rw Ow := { s with rows := back (some row) }
  obtain ⟨sameCount, writeReads⟩ := laws.rows.2.1 s.rows i row back mutable row
  obtain ⟨count, counted, inside, selected⟩ := present
  have sameRead (j : Usize) : mem.fictionet_corelayerRowsSelf_RowsConnInst.row written.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j := by
    change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some row)) j = _
    rw [writeReads j]
    split
    · rename_i same; simpa only [same] using selected.symm
    · rfl
  have observed : TcpLayerTopDataGeneralDefs.TcpObsEq mem written s := ⟨rfl, sameCount, sameRead⟩
  obtain ⟨writtenRel, writtenRows, writtenNotBefore, writtenDue⟩ :=
    TcpLayerTopRowsInvPlusSteps.tcpTopRel_of_obsEq_with_records_plus
      observed rel reads rows notBefore dueBefore
  let clocked := stepped written now
  obtain ⟨_, rowsSame, clockSame, _, clockedRel, clockedReads, clockedRows0, clockedNotBefore,
    clockedDue, atClock, timely⟩ := TcpLayerTopTimersReset.step_clock_rel_with_reads now
      writtenRel reads writtenRows.1 writtenNotBefore writtenDue
  have clockedRows : RowsInvPlus mem laws config key clocked cs
      (l ++ (if now > written.clock then [.clockTick now.val] else [])) :=
    ⟨clockedRows0, recordsInv_of_rows writtenRows.2
      (by rw [rowsSame]) (fun j => by rw [rowsSame])⟩
  have clockedEq : clocked = { written with clock := effNow s now } := by
    unfold clocked stepped effNow
    change (if now > s.clock then { written with clock := now } else written) =
      { written with clock := if now > s.clock then now else s.clock }
    split <;> rfl
  have clockedSlot : SlotSome mem clocked i row := by
    unfold SlotSome
    rw [show clocked.rows = written.rows from rowsSame, sameCount, sameRead i]
    exact ⟨count, counted, inside, selected⟩
  obtain ⟨ticked, planned, planBack, tail, slot, writer, frame, records⟩ :=
    offer_after_tick_records_plus (now := now) clockedRel clockedReads clockedRows clockedNotBefore
      clockedDue clockedSlot (by rw [clockSame]; exact wake) ready deferred
  obtain ⟨_, writtenBack, rowRead, rowWrite⟩ := laws.rows.1 written.rows i
  rw [sameRead i, selected] at rowRead
  cases ok_inj rowRead
  have callAtClock : Tcp.offer_after_tick mem clocked i now clocked.clock =
      Tcp.offer_after_tick mem written i now (effNow s now) := by
    rw [clockedEq]
    exact TcpLayerTopTimersProgress.offer_after_tick_clock_update mem now _ rowWrite
  have call := (TcpLayerTopTimersProgress.offer_of_active_wake mem now mutable wake.1 wake.2).trans
    (callAtClock.symm.trans tail)
  change TcpLayerTopTimersTickRelOut.TickFrame mem clocked ticked i at frame
  rw [clockedEq] at frame
  have originalFrame : TcpLayerTopTimersTickRelOut.TickFrame mem
      { s with clock := effNow s now } ticked i :=
    { clock := frame.clock, key_eq := frame.key_eq, turn := frame.turn, owed := frame.owed,
      owed_start := frame.owed_start, owed_len := frame.owed_len, deferred_mask := frame.deferred_mask,
      deferred_at := frame.deferred_at, prepared := frame.prepared, built := frame.built,
      count := frame.count.trans sameCount, other := fun j different => (frame.other j different).trans (sameRead j) }
  rw [clockSame] at records
  exact ⟨ticked, planned, planBack, call, slot, writer, originalFrame, records, atClock, timely⟩

/-- `RowsInvPlus` upgrade of `TcpLayerTopTimersOfferRow.DueOfferReceipt`. -/
def DueOfferReceiptPlus (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Std.Array U8 32#usize) : Prop :=
  ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw} (now : U64),
    TcpTopRel mem laws config key s l h →
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
    RowsInvPlus mem laws config key s cs l →
    NotBeforeInv mem laws s cs l → DueInv mem laws s cs l →
    SlotSome mem s i row →
    mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows i = ok (some row, back) →
    (row.timers.wake.val ≤ (effNow s now).val ∧ TcpLayerTier1.offerWakeActive row = true) →
    (row.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 →
    let eff := effNow s now
    let r := tcpHostForm config.receive_bytes key
    let clockEvents : List (CallsEv Msg) := if now > s.clock then [.clockTick now.val] else []
    ∃ ticked planned planBack esTick cs',
      Tcp.offer mem s i now = TcpLayerTopTimersProgress.offerTail mem ticked i now planned planBack ∧
      SlotSome mem ticked i planned ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut ticked.rows i = ok (some planned, planBack) ∧
      ticked.clock = eff ∧
      TcpTopRel mem laws config key ticked ((l ++ clockEvents) ++ esTick) h ∧
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog ((l ++ clockEvents) ++ esTick)) cs' ∧
      RowsInvPlus mem laws config key ticked cs' ((l ++ clockEvents) ++ esTick) ∧
      NotBeforeInv mem laws ticked cs' ((l ++ clockEvents) ++ esTick) ∧
      DueInv mem laws ticked cs' ((l ++ clockEvents) ++ esTick) ∧
      r.At eff.val esTick ∧
      OnTime r (l ++ clockEvents) esTick eff.val eff.val ∧
      r.At (r.clock l now) clockEvents ∧
      OnTime r l clockEvents (r.clock l now) (r.clock l now)

/-- Close `DueOfferReceiptPlus` from `TickDeferredReceiptPlus`. -/
theorem dueOfferPlus_of_plus_inputs
    (tickDeferred : TickDeferredReceiptPlus (mem := mem) laws config key) :
    DueOfferReceiptPlus mem laws config key := by
  intro s cs l h i row back now rel reads rows notBefore due slot mutable hDue hDef
  obtain ⟨ticked, planned, planBack, hCall, hSlot, hMut, hFrame, hRecords, hAtClk, hOnClk⟩ :=
    offer_due_records_plus now rel reads rows notBefore due slot mutable hDue hDef
      tickDeferred
  obtain ⟨esTick, hRel, hAtTick, _, cs', hReads', hRows', hNb', hDue', _, hOnTick⟩ := hRecords
  have hClock : ticked.clock = effNow s now := by
    simpa only using hFrame.clock
  exact ⟨ticked, planned, planBack, esTick, cs', hCall, hSlot, hMut, hClock,
    hRel, hReads', hRows', hNb', hDue', hAtTick, hOnTick, hAtClk, hOnClk⟩

/-! ### `offerTail`, `Tcp.offer`, & `Layer.prepare` over `TcpTopInvPlus` -/

private theorem foldl_max_ge_of_mem_local {α : Type} (f : α → Nat) :
    ∀ (xs : List α) (init : Nat) (x : α), x ∈ xs → f x ≤ xs.foldl (fun n t => max n (f t)) init
  | [], _, _, hx => (List.not_mem_nil hx).elim
  | y :: ys, init, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hmem
    · refine Nat.le_trans (Nat.le_max_right init (f x)) ?_
      clear hx
      have hmono : ∀ (zs : List α) (a : Nat), a ≤ zs.foldl (fun n t => max n (f t)) a := by
        intro zs
        induction zs with
        | nil => intro a; exact Nat.le_refl a
        | cons z zs ih => intro a; exact Nat.le_trans (Nat.le_max_left a (f z)) (ih _)
      exact hmono ys (max init (f x))
    · exact foldl_max_ge_of_mem_local f ys (max init (f y)) x hmem

/-- A log whose phase is `start` has no SYN of the peer. -/
theorem peerSyn_none_of_phase_start {a : Agreed} {p : List Event}
    (h : phase a p = .start) : (peerSyn p).isSome = false := by
  unfold phase at h
  by_cases hc : (established a p || ((peerSyn p).isSome && (ourFinSeq p).isSome)) = true
  · rw [ite_eq_left hc] at h; cases h
  · rw [ite_eq_right hc] at h
    by_cases hp : (peerSyn p).isSome = true
    · rw [ite_eq_left hp] at h; cases h
    · cases hx : (peerSyn p).isSome with
      | false => rfl
      | true => exact absurd hx hp

/-- A log whose phase is SYN-RECEIVED has no FIN of ours: with the peer's SYN, our FIN
would make it synchronized (`phase`). -/
theorem ourFinSeq_none_of_phase_synReceived {a : Agreed} {p : List Event}
    (h : phase a p = .synReceived) : ourFinSeq p = none := by
  unfold phase at h
  by_cases hc : (established a p || ((peerSyn p).isSome && (ourFinSeq p).isSome)) = true
  · rw [ite_eq_left hc] at h; cases h
  · rw [ite_eq_right hc] at h
    by_cases hp : (peerSyn p).isSome = true
    · simp only [hp, Bool.true_and, Bool.or_eq_true, not_or] at hc
      cases hf : ourFinSeq p with
      | none => rfl
      | some n => rw [hf] at hc; exact absurd rfl hc.2
    · rw [ite_eq_right hp] at h
      split at h <;> cases h

/-- A SYN-SENT or SYN-RECEIVED row with nothing sent (SND.MAX = ISS, `seat_syn_iss`'s guard)
carries no sent FIN: SYN-RECEIVED's log is in phase SYN-RECEIVED, which has no FIN of ours
(`ourFinSeq_none_of_phase_synReceived`); SYN-SENT with SND.MAX = ISS reads phase `start`
(`rowPhase`), whose log has no peer SYN and so no FIN of ours (`ourFinSeq_none_of_peerSyn_none`). -/
theorem fin_unsent_of_seat {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {net : Network} {cfg : LocalConfig}
    (matched : RowMatchesInc lwB lwE l nm row inc)
    (hState : row.state = .SynSent ∨ row.state = .SynReceived)
    (hMaxIss : row.send.max = row.send.iss)
    (events : ∀ pe ∈ withPrefix inc.proto, EventOk net cfg inc.agreed pe) :
    ∀ at' : U64, row.send.fin ≠ conn.Fin.Sent at' := by
  have four : HasFourTuple row.state := by rcases hState with h | h <;> rw [h] <;> trivial
  intro at' sent
  have recorded := (matched.fin_sent_iff four).1 at' sent
  have hph := matched.phase_eq
  rcases hState with h | h
  · have hnlt : ¬ row.send.iss.val < row.send.max.val := by
      rw [hMaxIss]; exact Nat.lt_irrefl _
    have hstart : rowPhase row = .start := by
      simp [rowPhase, h, hnlt]
    rw [hstart] at hph
    have fin := TcpProtoSpec.SendStream.ourFinSeq_none_of_peerSyn_none events
      (peerSyn_none_of_phase_start hph)
    rw [fin] at recorded
    cases recorded
  · have hsr : rowPhase row = .synReceived := by
      simp [rowPhase, h]
    rw [hsr] at hph
    rw [ourFinSeq_none_of_phase_synReceived hph] at recorded
    cases recorded

/-- `RowRecords` preservation across `seat_syn_iss` (`isn = .Due ∧ (SynSent ∨ SynReceived) ∧ max = iss`). -/
theorem seat_syn_iss_rowRecords {row seatedNow : conn.Conn Bf Rn} {inc : Inc Msg}
    {eff start : U64}
    (hr0 : RowRecords (runsLaw laws) row inc)
    (hState : row.state = .SynSent ∨ row.state = .SynReceived)
    (hMaxIss : row.send.max = row.send.iss)
    (hUnaIss : row.send.una = row.send.iss)
    (hNoHandoff : row.retrans.first_handoff = .None)
    (hNowLe : row.now.val ≤ eff.val)
    (hSeatNowEq : seatedNow = { row with
      now := eff,
      incarnation.send := { row.incarnation.send with
        iss := start, una := start, next := start, max := start, wl2 := start },
      incarnation.congestion := { row.incarnation.congestion with recover := start },
      incarnation.isn := conn.Isn.Seated,
      incarnation.send_cold :=
        if row.incarnation.send_cold.urgent_active then
          { row.incarnation.send_cold with
            urgent := core.num.U64.saturating_add
              (core.num.U64.saturating_add start 1#u64)
              (core.num.U64.saturating_sub row.incarnation.send_cold.urgent
                (core.num.U64.saturating_add row.incarnation.send.iss 1#u64)) }
        else row.incarnation.send_cold })
    (hFin : ∀ at' : U64, row.send.fin ≠ conn.Fin.Sent at') :
    RowRecords (runsLaw laws) seatedNow inc := by
  obtain ⟨hrec0, hrd0, hpath0, hsack0⟩ := hr0
  have four0 : HasFourTuple row.state := by
    rcases hState with hs | hs <;> rw [hs] <;> trivial
  have huna_max0 : row.send.una = row.send.max := hUnaIss.trans hMaxIss.symm
  have hsc_lim : seatedNow.send_cold.limited_sent = row.send_cold.limited_sent := by
    rw [hSeatNowEq]; dsimp only; split <;> rfl
  have hsc_pm : seatedNow.send_cold.path_mss = row.send_cold.path_mss := by
    rw [hSeatNowEq]; dsimp only; split <;> rfl
  have hsc_cr : seatedNow.send_cold.crossing = row.send_cold.crossing := by
    rw [hSeatNowEq]; dsimp only; split <;> rfl
  have hsc_tb : seatedNow.send_cold.ts_bytes = row.send_cold.ts_bytes := by
    rw [hSeatNowEq]; dsimp only; split <;> rfl
  have hsc_ta : seatedNow.send_cold.ts_bytes_at = row.send_cold.ts_bytes_at := by
    rw [hSeatNowEq]; dsimp only; split <;> rfl
  have hsc_pl : seatedNow.send_cold.prev_loss_end = row.send_cold.prev_loss_end := by
    rw [hSeatNowEq]; dsimp only; split <;> rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine
      { newreno_sync := fun _ hlt => by
          rw [hSeatNowEq] at hlt; exact (Nat.lt_irrefl _ hlt).elim
        limited_sync := fun _ he hl hd => by
          rw [hsc_lim]; exact hrec0.limited_sync four0 he hl hd
        retrans_origin_sync := fun _ hlt => by
          rw [hSeatNowEq] at hlt; exact (Nat.lt_irrefl _ hlt).elim
        rto_sync := fun _ hlt => by
          rw [hSeatNowEq] at hlt; exact (Nat.lt_irrefl _ hlt).elim
        handoff_sync := fun _ _ => by
          rw [hSeatNowEq]; dsimp only
          rw [hNoHandoff]
          exact ⟨(fun hd => nomatch hd), fun _ => (hrec0.handoff_sync four0 huna_max0).2 hNoHandoff⟩
        syn_resent_timeout := fun hss => by
          rw [hSeatNowEq] at hss ⊢; exact hrec0.syn_resent_timeout hss
        karn_before := by
          unfold KarnBefore
          rw [hSeatNowEq]; dsimp only
          intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ y hy1 hy2
          omega
        rto_est_sync := fun _ => by
          rw [hSeatNowEq]; exact hrec0.rto_est_sync four0
        last_send_sync := fun _ => by
          rw [hSeatNowEq]; exact hrec0.last_send_sync four0
        karn_after := by
          unfold KarnAfter
          rw [hSeatNowEq]; dsimp only
          intro _ _ _ j sk nk hj ht time once marker i seg more hji hs stream onceSend y hy₁ hy₂
          omega
        deferred_origin := fun _ => by
          have old := hrec0.deferred_origin four0
          subst hSeatNowEq
          exact
            { unheld_deferred := fun h1 h2 h3 _ h5 h6 =>
                old.unheld_deferred h1 h2 h3 huna_max0 h5 h6
              flight_no_handoff := fun _ => hNoHandoff
              non_live_no_handoff := fun _ => hNoHandoff
              fin_acked_no_handoff := fun _ => hNoHandoff
              syn_prefix_sync := old.syn_prefix_sync
              idle_probe_sync := fun _ _ held => nomatch held.symm.trans hNoHandoff }
        una_since_far := fun _ hcase _ => by
          rcases hcase with hlt | hd
          · rw [hSeatNowEq] at hlt; exact (Nat.lt_irrefl _ hlt).elim
          · rw [hSeatNowEq] at hd; dsimp only at hd; rw [hNoHandoff] at hd; cases hd
        flight_cover := TcpLayerTopRowRecovery.flightCover_of_idle
          (Nat.le_of_eq (by rw [hSeatNowEq]))
        resent_sync := hrec0.resent_sync.seat four0 hMaxIss huna_max0 (by rw [hSeatNowEq])
          (by rw [hSeatNowEq]; dsimp only; split <;> rfl) (by rw [hSeatNowEq]) }
  · refine
      { ka_off_probes := fun _ hk => by
          rw [hSeatNowEq] at hk ⊢; exact hrd0.ka_off_probes four0 hk
        tw_probes_zero := fun htw => by
          rw [hSeatNowEq] at htw ⊢; exact hrd0.tw_probes_zero htw
        ecn_off_quiet := fun _ he => by
          rw [hSeatNowEq] at he ⊢; exact hrd0.ecn_off_quiet four0 he
        ecn_may_mark := fun _ notSynSent ready _ => by
          have state : seatedNow.state = .SynSent ∨ seatedNow.state = .SynReceived := by
            rw [hSeatNowEq]
            exact hState
          rcases state with synSent | synRecv
          · exact (notSynSent synSent).elim
          · have sent := ready synRecv
            rw [hSeatNowEq] at sent
            exact (Nat.lt_irrefl _ sent).elim
        tw_no_handoff := fun htw => by
          rw [hSeatNowEq] at htw ⊢; exact hrd0.tw_no_handoff htw
        challenge_sync := fun _ => by
          obtain ⟨hw, hc⟩ := hrd0.challenge_sync four0
          rw [hSeatNowEq]; exact ⟨le_trans hw hNowLe, hc⟩
        syn_sent := fun hss => by
          have hss0 : row.state = .SynSent := by rw [hSeatNowEq] at hss; exact hss
          have sf0 := hrd0.syn_sent hss0
          exact
            { ack_far := by rw [hSeatNowEq]; exact sf0.ack_far
              unacked_zero := by rw [hSeatNowEq]; exact sf0.unacked_zero
              urgent_clear := by rw [hSeatNowEq]; exact sf0.urgent_clear
              no_kept_fin := by rw [hSeatNowEq]; exact sf0.no_kept_fin
              no_owed := sf0.no_owed
              ts_bytes_small := by rw [hsc_tb]; exact sf0.ts_bytes_small
              ts_bytes_at_le := by rw [hsc_ta, hSeatNowEq]; exact le_trans sf0.ts_bytes_at_le hNowLe
              prev_loss_zero := by rw [hsc_pl]; exact sf0.prev_loss_zero
              ece_clear := by rw [hSeatNowEq]; exact sf0.ece_clear
              hold_clear := by rw [hSeatNowEq]; exact sf0.hold_clear
              early_far := by rw [hSeatNowEq]; exact sf0.early_far
              bytes_zero := sf0.bytes_zero
              stamps_off := by rw [hSeatNowEq]; exact sf0.stamps_off
              probe_far := by rw [hSeatNowEq]; exact sf0.probe_far
              our_syn := fun ours hfind => by
                exfalso
                have hfold := (sf0.our_syn ours hfind).2
                rw [hMaxIss, Nat.sub_self] at hfold
                have hmem : ours ∈ txs inc.proto := List.mem_of_find?_eq_some hfind
                have hisInit : ours.seg.isInitialSyn = true :=
                  List.find?_some (p := fun x : Tx => x.seg.isInitialSyn) hfind
                have hsyn : ours.seg.isSyn = true := by
                  unfold Segment.isInitialSyn at hisInit
                  unfold Segment.isSyn
                  simp only [Bool.and_eq_true] at hisInit
                  exact hisInit.1
                have hfmem : ours ∈ (txs inc.proto).filter
                    (fun t => t.seg.isSyn && t.seg.header.seq == ours.seg.header.seq) :=
                  List.mem_filter.mpr ⟨hmem, by simp [hsyn]⟩
                have hge := foldl_max_ge_of_mem_local (fun t : Tx => t.seg.segLen) _ 0 ours hfmem
                have hpos : 1 ≤ ours.seg.segLen := by
                  have hs : ours.seg.header.flags.syn = true := by
                    unfold Segment.isSyn at hsyn; simpa using hsyn
                  unfold Segment.segLen
                  simp only [hs, ↓reduceIte]
                  omega
                omega
              ecn_off := by rw [hSeatNowEq]; exact sf0.ecn_off
              active := by rw [hSeatNowEq]; exact sf0.active
              recover_iss := by rw [hSeatNowEq]
              handoff_sent := fun flight => by
                rw [hSeatNowEq] at flight
                exact (Nat.lt_irrefl _ flight).elim
              not_fast := by rw [hSeatNowEq]; exact sf0.not_fast
              unsent_ts_offer := fun _ => by
                have hsc_offer : seatedNow.send_cold.active_ts_offer = row.send_cold.active_ts_offer := by
                  rw [hSeatNowEq]; dsimp only; split <;> rfl
                exact hsc_offer.trans (sf0.unsent_ts_offer hMaxIss) }
        probe_sync := fun _ => by
          rw [hSeatNowEq]; exact hrd0.probe_sync four0
        crossing_taken := fun hsr hp hc => by
          rw [hSeatNowEq] at hsr; rw [hsc_cr] at hc
          exact hrd0.crossing_taken hsr hp hc
        crossing_awaited := fun hsr hp hc => by
          rw [hSeatNowEq] at hsr; rw [hsc_cr] at hc
          exact hrd0.crossing_awaited hsr hp hc
        unsent_wnd := fun hsr _ => by
          rw [hSeatNowEq] at hsr ⊢; exact hrd0.unsent_wnd hsr hMaxIss
        unsent_crossing := fun hsr _ => by
          rw [hSeatNowEq] at hsr; change seatedNow.send_cold.crossing ≠ .Awaited
          rw [hsc_cr]; exact hrd0.unsent_crossing hsr hMaxIss
        awaited_syns := fun hsr _ hc => by
          rw [hSeatNowEq] at hsr
          change seatedNow.send_cold.crossing = .Awaited at hc
          rw [hsc_cr] at hc
          exact absurd hc (hrd0.unsent_crossing hsr hMaxIss)
        reopened_settled := fun hsr hftw => by
          rw [hSeatNowEq] at hsr hftw
          change seatedNow.send_cold.crossing ≠ .Awaited
          rw [hsc_cr]; exact hrd0.reopened_settled hsr hftw
        fin_ack_owed :=
          TcpLayerTopRowReads.finAckOwed_of_same hrd0.fin_ack_owed
            (by rw [hSeatNowEq]) (by rw [hSeatNowEq]) (by rw [hSeatNowEq])
            (by rw [hSeatNowEq]; exact id)
        awaited_fresh := fun hsr _ hc => by
          rw [hSeatNowEq] at hsr
          change seatedNow.send_cold.crossing = .Awaited at hc
          rw [hsc_cr] at hc
          exact absurd hc (hrd0.unsent_crossing hsr hMaxIss)
        synrecv_max := TcpLayerTopRowReads.synRecvMaxLe_of_le
          (by rw [hSeatNowEq]; dsimp only; omega)
        awaited_open := fun hsr hc => by
          rw [hSeatNowEq] at hsr
          change seatedNow.send_cold.crossing = .Awaited at hc
          rw [hsc_cr] at hc
          exact absurd hc (hrd0.unsent_crossing hsr hMaxIss)
        awaited_quiet := fun hsr _ hc => by
          rw [hSeatNowEq] at hsr
          change seatedNow.send_cold.crossing = .Awaited at hc
          rw [hsc_cr] at hc
          exact absurd hc (hrd0.unsent_crossing hsr hMaxIss)
        syn_unseen := fun notTw four _ => by
          rw [hSeatNowEq] at notTw four ⊢
          exact hrd0.syn_unseen notTw four hUnaIss
        synack_head := TcpLayerTopRowReads.synackHead_of_log hrd0.synack_head
          (by rw [hSeatNowEq]) rfl rfl
        shift_off := fun f ns off => by
          rw [hSeatNowEq] at f ns off ⊢
          exact hrd0.shift_off f ns off
        recv_fin_state := TcpLayerTopRowReads.recvFinState_of_state
          (fun hcw => by
            rw [hSeatNowEq] at hcw
            change row.state = .CloseWait at hcw
            rcases hState with h | h <;> rw [h] at hcw <;> cases hcw)
          (fun hfw => by
            rw [hSeatNowEq] at hfw
            change row.state = .FinWait1 at hfw
            rcases hState with h | h <;> rw [h] at hfw <;> cases hfw)
        fin_past_iss := TcpLayerTopRowReads.finPastIss_of_not_sent (fun at' h => hFin at' (by rw [hSeatNowEq] at h; exact h))
        closing_no_text := fun hcl => by
          rw [hSeatNowEq] at hcl
          change row.state = .Closing at hcl
          rcases hState with h | h <;> rw [h] at hcl <;> cases hcl
        synack_ack := TcpLayerTopRowReads.synAckAck_of_max (by rw [hSeatNowEq])
        seat_reads := fun _ _ due => by rw [hSeatNowEq] at due; cases due
        syn_recv_fresh := TcpLayerTopRowReads.synRecvFresh_of_same hrd0.syn_recv_fresh
          (by rw [hSeatNowEq]) (by rw [hSeatNowEq]) (by rw [hSeatNowEq]) (by rw [hSeatNowEq])
          hsc_pl (by rw [hSeatNowEq]) (by rw [hSeatNowEq])
        rto_armed := TcpLayerTopRowReads.rtoArmed_of_una_eq_max (by rw [hSeatNowEq])
        -- a row whose SYN has not gone (SND.MAX = ISS) has sent no SYN,ACK
        syn_recv_lost := fun hsr => by
          have hsr0 : row.state = .SynReceived := by rw [hSeatNowEq] at hsr; exact hsr
          have h0 := hrd0.syn_recv_lost hsr0
          have noSynAck : (ourSyns inc.proto).any (·.isSynAck) = false := by
            cases ha : (ourSyns inc.proto).any (·.isSynAck)
            · rfl
            · have hlt := h0.1 ha
              rw [hMaxIss] at hlt
              exact absurd hlt (Nat.lt_irrefl _)
          refine ⟨fun ha => (by rw [noSynAck] at ha; cases ha), fun hl => ?_⟩
          rw [noSynAck] at hl
          have hl' : synLost inc.proto = true := by
            rcases hl with h | ⟨_, h⟩
            · exact h
            · cases h
          rw [hSeatNowEq]
          exact h0.2 (Or.inl hl')
        fw1_syn_cong := fun hfw => by
          rw [hSeatNowEq] at hfw
          change row.state = .FinWait1 ∨ row.state = .Closing at hfw
          rcases hState with h | h <;> rw [h] at hfw <;> rcases hfw with hfw | hfw <;> cases hfw
        fast_una_le := by
          rw [hSeatNowEq]
          exact TcpLayerTopRowReads.fastUnaLe_of_le (Nat.le_of_eq rfl) }
  · have hv : TcpLayerTopRowPath.rowIpVersion seatedNow = TcpLayerTopRowPath.rowIpVersion row := by
      unfold TcpLayerTopRowPath.rowIpVersion; rw [hSeatNowEq]
    have ho : TcpLayerTopRowPath.rowOptions seatedNow = TcpLayerTopRowPath.rowOptions row := by
      unfold TcpLayerTopRowPath.rowOptions; rw [hSeatNowEq]
    exact
      { path_sync := fun _ hntw rb k => by
          rw [hsc_pm, hv]; rw [hSeatNowEq] at hntw
          exact hpath0.path_sync four0 hntw rb k
        mss_path := fun _ hntw hfar => by
          rw [hsc_pm, ho]; rw [hSeatNowEq] at hntw ⊢; rw [hsc_pm] at hfar
          exact hpath0.mss_path four0 hntw hfar
        path_floor := fun _ hntw => by
          rw [hsc_pm]; rw [hSeatNowEq] at hntw
          exact hpath0.path_floor four0 hntw }
  · exact
      hsack0.of_hist_nil (fun _ => four0) (by subst hSeatNowEq; rfl)
        (fun four => hsack0.hist_nil_of_una_eq_max four (by rw [huna_max0]))
        (fun _ => hsack0.hist_nil_of_una_eq_max four0 (by rw [huna_max0]))

/-- `OfferRowInputs` extended with `seatNoHandoff` (`row.isn = .Due → first_handoff = .None`). -/
structure OfferRowPlusInputs (row : conn.Conn Bf Rn) (clk : U64) : Prop
    extends TcpLayerTopTimersOfferRow.OfferRowInputs row clk where
  seatNoHandoff : row.isn = .Due → (row.state = .SynSent ∨ row.state = .SynReceived) →
    row.send.max = row.send.iss → row.retrans.first_handoff = .None

/-- Assemble `OfferRowPlusInputs` from `TcpTopInvPlus` and `SlotSome`: `rto` from
`DueInv.unacked_rto_armed` when the row owes nothing and from `RowReads.rto_armed`
otherwise (the row's clock is at most the host clock); `seatClean` and
`seatNoHandoff` from `RowReads.seat_reads`, and the send buffer bound from its
`RingWf`. -/
theorem offerRowPlusInputs_of_residual
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) {i : Usize} {row : conn.Conn Bf Rn}
    (H : TcpTopInvPlus mem laws config key s l h)
    (slot : SlotSome mem s i row) :
    OfferRowPlusInputs row (effNow s now) := by
  obtain ⟨cs, _, rowsP, notBefore, due⟩ := H.witness
  have hBuf : row.send_buffer.len.val ≤ U64.max - seq.LIMIT.val :=
    TcpLayerTopTimersOfferRowInputs.send_buf_len_le_u64_sub_limit (rowsP.1.slot_wf i row slot).2.1
  refine
    { rto := fun four hold unaLtMax => by
        cases ho : row.owes
        · exact TcpLayerTopTimersOfferRowInputs.offerRow_rto_of_not_owes mem now H.toRel rowsP.1
            notBefore due slot four ho hold unaLtMax
        · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, bounds⟩ := rowsP.1.slot_wf i row slot
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
            _, _, _, inc, last, _⟩ := bounds four
          have hnow : row.now.val ≤ (effNow s now).val :=
            Nat.le_trans (H.toRel.clock_inv.row_now_le i row slot)
              (by rw [effNow_val]; exact Nat.le_max_right _ _)
          rcases (rowsP.reads slot last).rto_armed four hold unaLtMax with f | sat
          · exact Or.inr (Or.inl f)
          · exact Or.inr (Or.inr (Nat.le_trans sat (Nat.add_le_add_right hnow _)))
      seatClean := fun hDue hSt hMax => by
        have four : HasFourTuple row.state := by rcases hSt with st | st <;> rw [st] <;> trivial
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, bounds⟩ := rowsP.1.slot_wf i row slot
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          _, _, _, inc, last, _⟩ := bounds four
        exact ⟨((rowsP.reads slot last).seat_reads hSt hMax hDue).1, fun _ => hBuf⟩
      seatNoHandoff := fun hDue hSt hMax => by
        have four : HasFourTuple row.state := by rcases hSt with st | st <;> rw [st] <;> trivial
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, bounds⟩ := rowsP.1.slot_wf i row slot
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          _, _, _, inc, last, _⟩ := bounds four
        exact ((rowsP.reads slot last).seat_reads hSt hMax hDue).2.1 }

/-- **100% Unconditional** `RowRecords` preservation across `output.Conn.restart_after_idle`
(including when quiet `.congestion` entries are appended to `inc.log`): `restart_after_idle`
only modifies `congestion.cwnd` and `cc`, keeping `mss`, `recover`, `recovery`, and every
other field read by `RowRecords` intact. -/
theorem restart_after_idle_rowRecords {row restarted : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {now : U64} {es : List (Entry Msg)}
    (hmss : row.incarnation.congestion.mss.val ≤ 65535)
    (hRest : output.Conn.restart_after_idle mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row now = ok (true, restarted))
    (hr0 : RowRecords (runsLaw laws) row inc)
    (hag : inc'.agreed = inc.agreed)
    (hent : entries inc'.log = entries inc.log ++ es)
    (hquiet : ∀ e ∈ es, TcpLayerTopRowRecovery.Quiet e ∧
      (∀ t n, e ≠ .wire (.pathMtuReduced t n) ∧ e ≠ .wire (.pathMtuConfirmed t n)) ∧
      e.event? = none ∧ (∀ t r, e ≠ .rtt t r) ∧ (∀ t, e ≠ .rttCleared t))
    (hnored : (row.state = .SynSent ∨ row.state = .SynReceived) → row.send.max = row.send.iss →
      row.isn = .Due → ∀ e ∈ es, TcpLayerTopRowReads.NoRedEntry e) :
    RowRecords (runsLaw laws) restarted inc' := by
  -- Extract exact field equalities from `restart_after_idle` (`idle_restart_spec` / `cubic_idle_restart_spec`).
  have hshape : ∃ c2 cc2,
      restarted = { row with incarnation.congestion := c2, incarnation.cc := cc2 } ∧
      c2.mss = row.incarnation.congestion.mss ∧
      c2.recovery = row.incarnation.congestion.recovery ∧
      c2.recover = row.incarnation.congestion.recover ∧
      c2.cwnd.val ≤ row.incarnation.congestion.cwnd.val := by
    unfold output.Conn.restart_after_idle at hRest
    obtain ⟨idle, hidle, _⟩ := TcpLayerTopTimersPlan.sub0_exists now row.incarnation.last_send
    obtain ⟨rto, hrto, _⟩ := TcpLayerTopTimersTickRow.conn_rto_ms_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row
    rw [hidle, bind_ok, hrto, bind_ok] at hRest
    cases halg : row.settings.algorithm with
    | Reno =>
      rw [halg] at hRest; dsimp only at hRest
      obtain ⟨c2, hc2, hcw, _, hmss', hrec, hrv, _, _, _⟩ :=
        TcpLayerTopTimersEmitSent.idle_restart_spec row.incarnation.congestion idle rto hmss
      simp only [hc2, bind_ok, uncurry_apply_pair] at hRest
      obtain ⟨_, hre⟩ := Prod.mk.inj (ok_inj hRest)
      refine ⟨c2, row.incarnation.cc, hre.symm, hmss', hrec, hrv, ?_⟩
      rw [hcw]
      split
      · exact Nat.min_le_right _ _
      · exact Nat.le_refl _
    | Cubic =>
      rw [halg] at hRest; dsimp only at hRest
      obtain ⟨c2, cb2, hc2, hcw, _, hmss', hrec, hrv, _, _, _⟩ :=
        TcpLayerTopTimersEmitSent.cubic_idle_restart_spec
          row.incarnation.congestion row.incarnation.cc.cubic idle rto hmss
      simp only [hc2, bind_ok, uncurry_apply_pair] at hRest
      obtain ⟨_, hre⟩ := Prod.mk.inj (ok_inj hRest)
      refine ⟨c2, { cubic := cb2 }, hre.symm, hmss', hrec, hrv, ?_⟩
      rw [hcw]
      split
      · exact Nat.min_le_right _ _
      · exact Nat.le_refl _
  obtain ⟨c2, cc2, hrest_eq, hmss_eq, hrec_eq, hrv_eq, hcw_le⟩ := hshape
  have hproto_eq : inc'.proto = inc.proto := by
    change proj (entries inc'.log) = proj (entries inc.log)
    rw [hent]; unfold proj; rw [List.filterMap_append]
    have hnil : es.filterMap Entry.event? = [] := by
      rw [List.filterMap_eq_nil_iff]
      exact fun e he => (hquiet e he).2.2.1
    rw [hnil, List.append_nil]
  have hno_sent : ∀ e ∈ es, ∀ x m, e ≠ .sent x m := by
    intro e he x m heq
    have hev := (hquiet e he).2.2.1
    rw [heq] at hev; cases hev
  have hso_sub : ∀ idx, idx < (entries inc.log).length → ∀ s_tx,
      sentOnce inc'.agreed (entries inc'.log) idx s_tx →
      sentOnce inc.agreed (entries inc.log) idx s_tx := by
    intro idx hidx s_tx hso0 k hk hne z m hgk hss y0 ho1 hout
    exact hso0 k (by rw [hent, List.length_append]; omega) hne z m
      (by rw [hent, List.getElem?_append_left hk]; exact hgk)
      (by rw [hent, List.take_append_of_le_length (Nat.le_of_lt hk), hag]; exact hss)
      y0 ho1 (fun l hl1 hl2 => by
        have hl_le : l ≤ (entries inc.log).length := by omega
        rw [hent, List.take_append_of_le_length hl_le, hag]
        exact hout l hl1 hl2)
  obtain ⟨hrec0, hrd0, hpath0, hsack0⟩ := hr0
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine TcpLayerTopRowRecovery.RowRecovery.append_quiet hrec0
      (by rw [hrest_eq]; exact id) (by rw [hrest_eq]) (by rw [hrest_eq]) (by rw [hrest_eq])
      (by rw [hrest_eq]; exact hrv_eq) (by rw [hrest_eq]) (by rw [hrest_eq])
      (by rw [hrest_eq]) (by rw [hrest_eq]) hag hent (fun e he => (hquiet e he).1)
      (by rw [hrest_eq]; exact id) (by rw [hrest_eq]; exact hrec_eq)
      (fun hk hf hs ha j sk nk hj hget hst hso hocc i0 s0 n0 hij hgi hstr hsoi y hy1 hy2 hoc2 => by
        rw [hrest_eq] at hf hs ha hy1 hy2
        have hj_lt : j < (entries inc.log).length := by
          by_contra hge
          rw [hent, List.getElem?_append_right (Nat.le_of_not_lt hge)] at hget
          exact hno_sent _ (List.mem_of_getElem? hget) _ _ rfl
        have hi_lt : i0 < (entries inc.log).length := Nat.lt_trans hij hj_lt
        rw [hent, List.getElem?_append_left hj_lt] at hget
        rw [hent, List.getElem?_append_left hi_lt] at hgi
        rw [hent, List.take_append_of_le_length (Nat.le_of_lt hi_lt), hag] at hstr
        have hso_old : sentOnce inc.agreed (entries inc.log) j sk := hso_sub j hj_lt sk hso
        have hsoi_old : sentOnce inc.agreed (entries inc.log) i0 s0 := hso_sub i0 hi_lt s0 hsoi
        rcases hk hf hs ha j sk nk hj_lt hget (by rw [hrest_eq] at hst; exact hst) hso_old
            (by rw [hrest_eq] at hocc; exact hocc) i0 s0 n0 hij hgi hstr hsoi_old y hy1 hy2 hoc2 with
          ⟨k, t0, r0, hik, hkl, hgk⟩ | ⟨k, e0, hik, hkl, hgk, hkind⟩
        · exact Or.inl ⟨k, t0, r0, hik, by rw [hent, List.length_append]; omega,
            by rw [hent, List.getElem?_append_left hkl]; exact hgk⟩
        · refine Or.inr ⟨k, e0, hik, by rw [hent, List.length_append]; omega,
            by rw [hent, List.getElem?_append_left hkl]; exact hgk, ?_⟩
          cases e0 with
          | sent z m =>
            obtain ⟨y', hy'⟩ := hkind
            exact ⟨y', by rw [hent, List.take_append_of_le_length (Nat.le_of_lt hkl), hag]; exact hy'⟩
          | _ => exact hkind)
      (fun hr hf => by
        rw [hrest_eq] at hf
        have hrto_es : ∀ (tr0 es0 : List (Entry Msg)),
            (∀ e ∈ es0, TcpLayerTopRowRecovery.Quiet e ∧ e.event? = none ∧
              (∀ t r, e ≠ .rtt t r) ∧ (∀ t, e ≠ .rttCleared t)) →
            rtoAfter tcpEndpointConfig.rto inc.agreed (tr0 ++ es0) =
              rtoAfter tcpEndpointConfig.rto inc.agreed tr0 := by
          intro tr0 es0 hq0
          induction es0 generalizing tr0 with
          | nil => simp
          | cons e0 rest ih =>
            obtain ⟨hq_e, hev_e, hn1, hn2⟩ := hq0 e0 List.mem_cons_self
            rw [show tr0 ++ e0 :: rest = (tr0 ++ [e0]) ++ rest by simp,
              ih (tr0 ++ [e0]) (fun x hx => hq0 x (List.mem_cons_of_mem e0 hx)),
              TcpLayerTopHandshakeTickTrace.rtoAfter_snoc_neutral
                tcpEndpointConfig.rto inc.agreed tr0 e0 hev_e hn1 hn2 hq_e.2.1]
        rw [hrest_eq, hag, hent, hrto_es (entries inc.log) es
          (fun e he => ⟨(hquiet e he).1, (hquiet e he).2.2.1, (hquiet e he).2.2.2.1, (hquiet e he).2.2.2.2⟩)]
        exact hr hf)
      (fun hls hf t0 ht0 => by
        rw [hrest_eq] at hf
        unfold TcpLayerTopRowRecovery.lastTextSendAt at ht0
        change ((txs inc'.proto).filter _).getLast?.map _ = some t0 at ht0
        rw [hproto_eq] at ht0
        rw [hrest_eq]
        exact hls hf t0 ht0)
      (fun old => by
        intro four off active j sk nk _ ht time once marker i seg more hji hs stream onceSend
          y hy₁ hy₂ occupied
        rw [hrest_eq] at four off active time marker hy₁ hy₂ ⊢
        have hi : i < (entries inc.log).length := by
          by_contra hi
          rw [hent, List.getElem?_append_right (Nat.le_of_not_lt hi)] at hs
          exact hno_sent _ (List.mem_of_getElem? hs) _ _ rfl
        have hj : j < (entries inc.log).length := Nat.lt_trans hji hi
        rw [hent, List.getElem?_append_left hj] at ht
        rw [hent, List.getElem?_append_left hi] at hs
        rw [hent, List.take_append_of_le_length (Nat.le_of_lt hi), hag] at stream
        exact old four off active j sk nk hj ht time (hso_sub j hj sk once) marker
          i seg more hji hs stream (hso_sub i hi seg onceSend) y hy₁ hy₂ occupied)
      (fun old => old.append_quiet (by rw [hrest_eq]) (by rw [hrest_eq]) (by rw [hrest_eq])
        (by rw [hrest_eq]) (by rw [hrest_eq]) (by rw [hrest_eq]) hag hent
        (fun e he => (hquiet e he).1))
      (fun old => old.of_same (by rw [hrest_eq]; exact id) (by rw [hrest_eq]) (by rw [hrest_eq])
        (by rw [hrest_eq]) (by rw [hrest_eq]) (by rw [hrest_eq]))
      (fun fc => TcpLayerTopRowRecovery.flightCover_of_same fc (by rw [hrest_eq]; exact id)
        (by rw [hrest_eq]) (by rw [hrest_eq]) hag ⟨es, hent⟩)
      (by rw [hrest_eq])
  · exact RowReads.of_same hrd0 (by rw [hrest_eq]) (by rw [hrest_eq]) (by rw [hrest_eq])
      (by rw [hrest_eq]) (by rw [hrest_eq]) (by rw [hrest_eq])
      (by rw [hrest_eq]) (by rw [hrest_eq]) hag es hent
      (by rw [hrest_eq]; exact id)
      (by rw [hproto_eq]; exact id)
      (fun hold_ss hss => by
        rw [hrest_eq] at hss
        have sf0 := hold_ss hss
        exact
          { ack_far := by rw [hrest_eq]; exact sf0.ack_far
            unacked_zero := by rw [hrest_eq]; exact sf0.unacked_zero
            urgent_clear := by rw [hrest_eq]; exact sf0.urgent_clear
            no_kept_fin := by rw [hrest_eq]; exact sf0.no_kept_fin
            no_owed := by rw [hag, hproto_eq]; exact sf0.no_owed
            ts_bytes_small := by rw [hrest_eq]; exact sf0.ts_bytes_small
            ts_bytes_at_le := by rw [hrest_eq]; exact sf0.ts_bytes_at_le
            prev_loss_zero := by rw [hrest_eq]; exact sf0.prev_loss_zero
            ece_clear := by rw [hrest_eq]; exact sf0.ece_clear
            hold_clear := by rw [hrest_eq]; exact sf0.hold_clear
            early_far := by rw [hrest_eq]; exact sf0.early_far
            bytes_zero := fun t => by rw [hproto_eq]; exact sf0.bytes_zero t
            stamps_off := by rw [hrest_eq]; exact sf0.stamps_off
            probe_far := by rw [hrest_eq]; exact sf0.probe_far
            our_syn := TcpLayerTopRowReads.ourSynIss_of_same sf0.our_syn
              (by rw [hrest_eq]) (by rw [hrest_eq]) (by rw [hproto_eq])
            ecn_off := by rw [hrest_eq]; exact sf0.ecn_off
            active := by rw [hrest_eq]; exact sf0.active
            recover_iss := by rw [hrest_eq]; exact hrv_eq.trans sf0.recover_iss
            handoff_sent := by rw [hrest_eq]; exact sf0.handoff_sent
            not_fast := by
              rw [hrest_eq]
              exact (show c2.recovery ≠ .Fast by rw [hrec_eq]; exact sf0.not_fast)
            unsent_ts_offer := by rw [hrest_eq]; exact sf0.unsent_ts_offer })
      (fun hold_pr => TcpLayerTopRowReads.probeSync_of_same hold_pr (by rw [hrest_eq])
        (by rw [hrest_eq]) (by rw [hrest_eq])
        (by simp [TcpLayerTopRowReads.effProbeAny, hag, hproto_eq]))
      (fun hold_ct => TcpLayerTopRowReads.crossingTaken_of_same hold_ct (by rw [hrest_eq])
        (by rw [hrest_eq]) (by rw [hproto_eq]) (by rw [hproto_eq]; exact id))
      (fun hold_ca => TcpLayerTopRowReads.crossingAwaited_of_same hold_ca (by rw [hrest_eq])
        (by rw [hrest_eq]) (by rw [hproto_eq]) (by rw [hproto_eq]; exact id))
      (fun hold_uw => TcpLayerTopRowReads.unsentWnd_of_same hold_uw (by rw [hrest_eq])
        (by rw [hrest_eq]) (by rw [hrest_eq]) (by rw [hrest_eq]))
      (fun hold_uc => TcpLayerTopRowReads.unsentCrossing_of_same hold_uc (by rw [hrest_eq])
        (by rw [hrest_eq]) (by rw [hrest_eq]))
      (fun hold_as => TcpLayerTopRowReads.awaitedSyns_of_same hold_as (by rw [hrest_eq])
        (by rw [hrest_eq]) (by rw [hproto_eq])
        (fun s => ⟨TcpLayerTopRowReads.peerSynIrs_of_same s.1 (by rw [hrest_eq]) (by rw [hproto_eq]),
          TcpLayerTopRowReads.ourSynIss_of_same s.2 (by rw [hrest_eq]) (by rw [hrest_eq])
            (by rw [hproto_eq])⟩))
      (fun hold_rs => TcpLayerTopRowReads.reopenedSettled_of_same hold_rs (by rw [hrest_eq])
        (by rw [hrest_eq]) (by rw [hrest_eq]))
      (fun hold_fa => TcpLayerTopRowReads.finAckOwed_of_same hold_fa (by rw [hrest_eq])
        (by rw [hrest_eq]) (by rw [hrest_eq]) (by rw [hrest_eq]; exact id))
      (fun hold_af => TcpLayerTopRowReads.awaitedFresh_of_same hold_af (by rw [hrest_eq])
        (by rw [hrest_eq]) (by rw [hrest_eq])
        (by unfold TcpLayerUser.connSynTimestampOffer; rw [hrest_eq])
        (by rw [hrest_eq]) (by rw [hrest_eq]) (by rw [hrest_eq])
        (by rw [hrest_eq]) (by rw [hrest_eq]) (by rw [hrest_eq])
        (by rw [hproto_eq]) (fun t => by rw [hproto_eq])
        (by rw [hag, hproto_eq]) (by rw [hproto_eq]))
      (fun hold_sm => TcpLayerTopRowReads.synRecvMaxLe_of_same hold_sm (by rw [hrest_eq])
        (by rw [hrest_eq]) (by rw [hrest_eq]))
      (fun hold => TcpLayerTopRowReads.awaitedOpen_of_same hold (by rw [hrest_eq])
        (by rw [hrest_eq]) (by rw [hrest_eq]) (by rw [hrest_eq]) (by rw [hproto_eq]; exact id))
      (fun hold => TcpLayerTopRowReads.awaitedQuiet_of_same hold (by rw [hrest_eq])
        (by rw [hrest_eq]) (by rw [hproto_eq]) (by rw [hrest_eq]) (by rw [hproto_eq]))
      (fun u => TcpLayerTopRowSynUnacked.unseen_of_same u (by rw [hrest_eq]) (by rw [hrest_eq])
        (by rw [hrest_eq]) (by rw [hrest_eq]))
      (fun hd => TcpLayerTopRowSynUnacked.owedHead_of_log hd hag hproto_eq)
      (fun hold => TcpLayerTopRowReads.shiftOff_of_same hold (by rw [hrest_eq])
        (by rw [hrest_eq]) (by rw [hrest_eq]))
      (fun hold_cn => TcpLayerTopRowReads.closingNoText_of_same hold_cn (by rw [hrest_eq])
        (by rw [hrest_eq]) (by rw [hrest_eq]) (by rw [hrest_eq]))
      (fun hold => TcpLayerTopRowReads.synAckAck_of_same hold (by rw [hrest_eq]) hag hproto_eq
        (by rw [hrest_eq]) (by rw [hrest_eq]) (by rw [hrest_eq]) (by rw [hrest_eq]))
      (fun hold => TcpLayerTopRowReads.seatReads_of_append hold (by rw [hrest_eq])
        (by rw [hrest_eq]) (by rw [hrest_eq]) (by rw [hrest_eq]) (by rw [hrest_eq])
        (by rw [hrest_eq]) (by rw [hrest_eq]) hag es hent hnored)
      (fun hold st => by
        -- RFC 5681 section 4.1: the restart window is at most the window before it
        have st0 : row.state = .SynReceived := by rw [hrest_eq] at st; exact st
        have h0 := hold st0
        have hm : restarted.congestion.mss = row.congestion.mss := by rw [hrest_eq]; exact hmss_eq
        have hc : restarted.congestion.cwnd.val ≤ row.congestion.cwnd.val := by
          rw [hrest_eq]; exact hcw_le
        have hagr : restarted.agreed = row.agreed := by rw [hrest_eq]
        have hrc : restarted.congestion.recovery = row.congestion.recovery := by
          rw [hrest_eq]; exact hrec_eq
        have hsc : restarted.send_cold = row.send_cold := by rw [hrest_eq]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [hm, hagr]; exact h0.mss_eq
        · rw [hrc]; exact h0.not_fast
        · rw [hsc]; exact h0.prev_loss_zero
        · rw [hm]; exact Nat.le_trans hc h0.iw_cap
        · rw [hrest_eq]; exact h0.early_far)
      (fun hold => TcpLayerTopRowReads.rtoArmed_of_same hold (by rw [hrest_eq])
        (by rw [hrest_eq]) (by rw [hrest_eq]) (by rw [hrest_eq]) (by rw [hrest_eq])
        (by rw [hrest_eq]) (Nat.le_of_eq (by rw [hrest_eq])))
      (fun hold st => by
        have st0 : row.state = .SynReceived := by rw [hrest_eq] at st; exact st
        have h0 := hold st0
        have hm : restarted.congestion.mss = row.congestion.mss := by rw [hrest_eq]; exact hmss_eq
        have hc : restarted.congestion.cwnd.val ≤ row.congestion.cwnd.val := by
          rw [hrest_eq]; exact hcw_le
        have hss : restarted.send = row.send := by rw [hrest_eq]
        rw [hproto_eq]
        refine ⟨fun ha => by rw [hss]; exact h0.1 ha, fun hl => ?_⟩
        rw [hss] at hl
        rw [hm]
        exact Nat.le_trans hc (h0.2 hl))
      (fun hold st hu => by
        -- RFC 5681 section 4.1: the restart window is at most the window before it
        have st0 : row.state = .FinWait1 ∨ row.state = .Closing := by rw [hrest_eq] at st; exact st
        have hss : restarted.send = row.send := by rw [hrest_eq]
        have hu0 : row.send.una = row.send.iss := by rw [← hss]; exact hu
        obtain ⟨h0, hl0⟩ := hold st0 hu0
        have hm : restarted.congestion.mss = row.congestion.mss := by rw [hrest_eq]; exact hmss_eq
        have hc : restarted.congestion.cwnd.val ≤ row.congestion.cwnd.val := by
          rw [hrest_eq]; exact hcw_le
        have hagr : restarted.agreed = row.agreed := by rw [hrest_eq]
        have hrc : restarted.congestion.recovery = row.congestion.recovery := by
          rw [hrest_eq]; exact hrec_eq
        have hsc : restarted.send_cold = row.send_cold := by rw [hrest_eq]
        rw [hproto_eq]
        refine ⟨⟨by rw [hm, hagr]; exact h0.mss_eq, by rw [hrc]; exact h0.not_fast,
          by rw [hsc]; exact h0.prev_loss_zero, by rw [hm]; exact Nat.le_trans hc h0.iw_cap⟩,
          fun hl => ?_⟩
        rw [hss] at hl
        rw [hm]
        exact Nat.le_trans hc (hl0 hl))
      (by rw [hrest_eq])
      (fun o => by rw [hrest_eq]; exact o)
      (fun o => by rw [hrest_eq]; exact TcpLayerTopRowReads.fastUnaLe_of_kept o rfl hrec_eq hrv_eq rfl)
  · have hv : TcpLayerTopRowPath.rowIpVersion restarted = TcpLayerTopRowPath.rowIpVersion row := by
      unfold TcpLayerTopRowPath.rowIpVersion; rw [hrest_eq]
    have ho : TcpLayerTopRowPath.rowOptions restarted = TcpLayerTopRowPath.rowOptions row := by
      unfold TcpLayerTopRowPath.rowOptions; rw [hrest_eq]
    exact
      { path_sync := fun hf hntw rb k => by
          rw [hrest_eq] at hf hntw
          rw [hv, hproto_eq, show restarted.send_cold.path_mss = row.send_cold.path_mss by rw [hrest_eq]]
          exact hpath0.path_sync hf hntw rb k
        mss_path := fun hf hntw hfar => by
          rw [hrest_eq] at hf hntw hfar
          rw [ho, show restarted.congestion.mss = row.congestion.mss by rw [hrest_eq]; exact hmss_eq,
            show restarted.send_cold.path_mss = row.send_cold.path_mss by rw [hrest_eq]]
          exact hpath0.mss_path hf hntw hfar
        path_floor := fun hf hntw => by
          rw [hrest_eq] at hf hntw ⊢
          exact hpath0.path_floor hf hntw }
  · exact TcpLayerTopRowSack.RowSackCong.of_append hsack0
      (by rw [hrest_eq]; exact id)
      (by rw [hrest_eq])
      hag hent
      (fun e he t => (hquiet e he).1.2.1 t)
      (fun e he x m heq => by
        have hnone := (hquiet e he).2.2.1
        subst heq
        simp [Entry.event?] at hnone)
      (by rw [hrest_eq]) (Nat.le_of_eq (by rw [hrest_eq])) (by rw [hrest_eq])

/-- `RowsInvPlus` upgrade of `TcpLayerTopTimersOfferRow.IdleRestartReceipt`. -/
def IdleRestartReceiptPlus (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Std.Array U8 32#usize) : Prop :=
  ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row restarted : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    {plan : output.Plan} (now : U64),
    TcpTopRel mem laws config key s l h →
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
    RowsInvPlus mem laws config key s cs l →
    NotBeforeInv mem laws s cs l → DueInv mem laws s cs l →
    SlotSome mem s i row →
    mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows i = ok (some row, back) →
    s.clock = effNow s now →
    row.owes = true → row.reset = .None →
    user.Conn.syn_unsent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok false →
    output.Conn.plan mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok (.Segment plan) →
    plan.text > 0#u64 →
    output.Conn.restart_after_idle mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row (effNow s now) = ok (true, restarted) →
    let s' : Tcp M Bf Rn Rw Ow := { s with rows := back (some restarted) }
    let r := tcpHostForm config.receive_bytes key
    ∃ esIdle cs',
      TcpTopRel mem laws config key s' (l ++ esIdle) h ∧
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ esIdle)) cs' ∧
      RowsInvPlus mem laws config key s' cs' (l ++ esIdle) ∧
      NotBeforeInv mem laws s' cs' (l ++ esIdle) ∧
      DueInv mem laws s' cs' (l ++ esIdle) ∧
      r.At (effNow s now).val esIdle ∧
      OnTime r l esIdle (effNow s now).val (effNow s now).val

private def offerReplanLocalPlus (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow)
    (eff : U64) (row : conn.Conn Bf Rn) (built : output.Built) (flags : U8) :
    Result (output.Built × conn.Conn Bf Rn × U8) :=
  if flags = PLAN_AGAIN then do
    let (nextFlags, next, nextBuilt) ←
      plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row s.key built eff
    ok (nextBuilt, next, nextFlags)
  else ok (built, row, flags)

private theorem offer_tail_plan_row_none_local
    {s : Tcp M Bf Rn Rw Ow} {i : Usize} {row next : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw} (now : U64)
    (owes : row.owes = true) (noReset : row.reset = .None)
    (planRun : plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s.key s.built (effNow s now) =
        ok (0#u8, next, s.built)) :
    TcpLayerTopTimersProgress.offerTail mem s i now row back =
      ok (none, { s with rows := back (some next), clock := effNow s now }) := by
  have restore : ({ row with owes := true, reset := .None } : conn.Conn Bf Rn) = row := by
    rw [← owes, ← noReset]
  have hneAgain : ¬ (0#u8 = PLAN_AGAIN) := by unfold PLAN_AGAIN; decide
  have hneOne : (0#u8 != 1#u8) = true := by decide
  have hStep : ∀ (c : U64),
      ((do
        let (built, selected, flags) ← offerReplanLocalPlus mem s c next s.built 0#u8
        if flags != 1#u8 then
          let t := back (some selected)
          ok (none, { s with rows := t, built := built, clock := c })
        else do
          let i1 ← output.Built.length built
          let t := back (some selected)
          ok (some i1, { s with rows := t, prepared := .Row i, built := built, clock := c })) :
        Result (Option Usize × Tcp M Bf Rn Rw Ow)) =
      ok (none, { s with rows := back (some next), clock := c }) := by
    intro c
    simp only [offerReplanLocalPlus, hneAgain, hneOne, ↓reduceIte, bind_ok, uncurry_apply_pair]
  unfold TcpLayerTopTimersProgress.offerTail
  simp only [owes, noReset, ↓reduceIte, bind_ok, uncurry_apply_pair, restore]
  unfold effNow at planRun ⊢
  by_cases advance : now > s.clock
  all_goals
    simp only [advance, ↓reduceIte, bind_ok, uncurry_apply_pair] at planRun ⊢
    rw [planRun]
    simp only [bind_ok, uncurry_apply_pair]
    exact hStep _

private theorem offer_tail_plan_row_some_local
    {s : Tcp M Bf Rn Rw Ow} {i : Usize} {row next : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw} {built' : output.Built} {len : Usize} (now : U64)
    (owes : row.owes = true) (noReset : row.reset = .None)
    (planRun : plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s.key s.built (effNow s now) =
        ok (1#u8, next, built'))
    (builtLen : output.Built.length built' = ok len) :
    TcpLayerTopTimersProgress.offerTail mem s i now row back =
      ok (some len, { s with rows := back (some next), prepared := .Row i, built := built', clock := effNow s now }) := by
  have restore : ({ row with owes := true, reset := .None } : conn.Conn Bf Rn) = row := by
    rw [← owes, ← noReset]
  have hneAgain : ¬ (1#u8 = PLAN_AGAIN) := by unfold PLAN_AGAIN; decide
  have hStep : ∀ (c : U64),
      ((do
        let (built, selected, flags) ← offerReplanLocalPlus mem s c next built' 1#u8
        if flags != 1#u8 then
          let t := back (some selected)
          ok (none, { s with rows := t, built := built, clock := c })
        else do
          let i1 ← output.Built.length built
          let t := back (some selected)
          ok (some i1, { s with rows := t, prepared := .Row i, built := built, clock := c })) :
        Result (Option Usize × Tcp M Bf Rn Rw Ow)) =
      ok (some len, { s with rows := back (some next), prepared := .Row i, built := built', clock := c }) := by
    intro c
    simp only [offerReplanLocalPlus, hneAgain, bne_self_eq_false, Bool.false_eq_true, builtLen,
      ↓reduceIte, bind_ok, uncurry_apply_pair]
  unfold TcpLayerTopTimersProgress.offerTail
  simp only [owes, noReset, ↓reduceIte, bind_ok, uncurry_apply_pair, restore]
  unfold effNow at planRun ⊢
  by_cases advance : now > s.clock
  all_goals
    simp only [advance, ↓reduceIte, bind_ok, uncurry_apply_pair] at planRun ⊢
    rw [planRun]
    simp only [bind_ok, uncurry_apply_pair]
    exact hStep _

private theorem offer_tail_plan_row_replan_none_local
    {s : Tcp M Bf Rn Rw Ow} {i : Usize} {row restarted selected : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw} (now : U64)
    (owes : row.owes = true) (noReset : row.reset = .None)
    (planRun1 : plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s.key s.built (effNow s now) =
        ok (PLAN_AGAIN, restarted, s.built))
    (planRun2 : plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst restarted s.key s.built (effNow s now) =
        ok (0#u8, selected, s.built)) :
    TcpLayerTopTimersProgress.offerTail mem s i now row back =
      ok (none, { s with rows := back (some selected), clock := effNow s now }) := by
  have restore : ({ row with owes := true, reset := .None } : conn.Conn Bf Rn) = row := by
    rw [← owes, ← noReset]
  have hneOne : (0#u8 != 1#u8) = true := by decide
  have hStep : ∀ (c : U64),
      plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst restarted s.key s.built c =
          ok (0#u8, selected, s.built) →
      ((do
        let (built, sel, flags) ← offerReplanLocalPlus mem s c restarted s.built PLAN_AGAIN
        if flags != 1#u8 then
          let t := back (some sel)
          ok (none, { s with rows := t, built := built, clock := c })
        else do
          let i1 ← output.Built.length built
          let t := back (some sel)
          ok (some i1, { s with rows := t, prepared := .Row i, built := built, clock := c })) :
        Result (Option Usize × Tcp M Bf Rn Rw Ow)) =
      ok (none, { s with rows := back (some selected), clock := c }) := by
    intro c h2
    simp only [offerReplanLocalPlus, ↓reduceIte, h2, bind_ok, uncurry_apply_pair, hneOne]
  unfold TcpLayerTopTimersProgress.offerTail
  simp only [owes, noReset, ↓reduceIte, bind_ok, uncurry_apply_pair, restore]
  unfold effNow at planRun1 planRun2 ⊢
  by_cases advance : now > s.clock
  all_goals
    simp only [advance, ↓reduceIte, bind_ok, uncurry_apply_pair] at planRun1 planRun2 ⊢
    rw [planRun1]
    simp only [bind_ok, uncurry_apply_pair]
    exact hStep _ planRun2

private theorem offer_tail_plan_row_replan_some_local
    {s : Tcp M Bf Rn Rw Ow} {i : Usize} {row restarted selected : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw} {built' : output.Built} {len : Usize} (now : U64)
    (owes : row.owes = true) (noReset : row.reset = .None)
    (planRun1 : plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s.key s.built (effNow s now) =
        ok (PLAN_AGAIN, restarted, s.built))
    (planRun2 : plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst restarted s.key s.built (effNow s now) =
        ok (1#u8, selected, built'))
    (builtLen : output.Built.length built' = ok len) :
    TcpLayerTopTimersProgress.offerTail mem s i now row back =
      ok (some len, { s with rows := back (some selected), prepared := .Row i, built := built', clock := effNow s now }) := by
  have restore : ({ row with owes := true, reset := .None } : conn.Conn Bf Rn) = row := by
    rw [← owes, ← noReset]
  have hStep : ∀ (c : U64),
      plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst restarted s.key s.built c =
          ok (1#u8, selected, built') →
      ((do
        let (built, sel, flags) ← offerReplanLocalPlus mem s c restarted s.built PLAN_AGAIN
        if flags != 1#u8 then
          let t := back (some sel)
          ok (none, { s with rows := t, built := built, clock := c })
        else do
          let i1 ← output.Built.length built
          let t := back (some sel)
          ok (some i1, { s with rows := t, prepared := .Row i, built := built, clock := c })) :
        Result (Option Usize × Tcp M Bf Rn Rw Ow)) =
      ok (some len, { s with rows := back (some selected), prepared := .Row i, built := built', clock := c }) := by
    intro c h2
    simp only [offerReplanLocalPlus, ↓reduceIte, h2, bind_ok, uncurry_apply_pair,
      bne_self_eq_false, Bool.false_eq_true, builtLen]
  unfold TcpLayerTopTimersProgress.offerTail
  simp only [owes, noReset, ↓reduceIte, bind_ok, uncurry_apply_pair, restore]
  unfold effNow at planRun1 planRun2 ⊢
  by_cases advance : now > s.clock
  all_goals
    simp only [advance, ↓reduceIte, bind_ok, uncurry_apply_pair] at planRun1 planRun2 ⊢
    rw [planRun1]
    simp only [bind_ok, uncurry_apply_pair]
    exact hStep _ planRun2

private theorem restart_after_idle_total_local
    (row : conn.Conn Bf Rn) (now : U64)
    (hmss : row.incarnation.congestion.mss.val ≤ 65535) :
    ∃ (reduced : Bool) (row2 : conn.Conn Bf Rn),
      output.Conn.restart_after_idle mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row now = ok (reduced, row2) ∧
      (reduced = false → ∃ cc, row2 = { row with incarnation.cc := cc } ∧
        (cc.cubic.epoch_active = true → cc.cubic = row.cc.cubic)) ∧
      (reduced = true →
        row2.incarnation.congestion.cwnd.val = initialWindow row2.incarnation.congestion.mss.val ∧
        row2.incarnation.congestion.mss = row.incarnation.congestion.mss ∧
        row2.owes = row.owes ∧ row2.reset = row.reset) ∧
      (row.incarnation.congestion.cwnd.val ≤ initialWindow row.incarnation.congestion.mss.val →
        reduced = false) := by
  unfold output.Conn.restart_after_idle
  obtain ⟨idle, hidle, _⟩ := TcpLayerTopTimersPlan.sub0_exists now row.incarnation.last_send
  obtain ⟨rto, hrto, _⟩ := TcpLayerTopTimersTickRow.conn_rto_ms_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row
  rw [hidle, bind_ok, hrto, bind_ok]
  cases halg : row.settings.algorithm with
  | Reno =>
    obtain ⟨c2, hc2, hcwnd, hss, hmss', hrec, hrv, hda, hrp, hre⟩ :=
      TcpLayerTopTimersEmitSent.idle_restart_spec row.incarnation.congestion idle rto hmss
    dsimp only
    rw [hc2]
    simp only [bind_ok, uncurry_apply_pair]
    refine ⟨decide (c2.cwnd < row.incarnation.congestion.cwnd),
      { row with incarnation.congestion := c2, incarnation.cc := row.incarnation.cc }, rfl, ?_, ?_, ?_⟩
    · intro hfalse
      have hnotlt : ¬ c2.cwnd.val < row.incarnation.congestion.cwnd.val := by
        simpa [decide_eq_false_iff_not] using hfalse
      have hle : c2.cwnd.val ≤ row.incarnation.congestion.cwnd.val := by
        rw [hcwnd]; split <;> [exact Nat.min_le_right _ _; exact Nat.le_refl _]
      have hcwndEq : c2.cwnd = row.incarnation.congestion.cwnd := UScalar.eq_of_val_eq (by omega)
      have hcEq : c2 = row.incarnation.congestion := by
        cases c2; cases hc0 : row.incarnation.congestion
        simp only [hc0] at hcwndEq hss hmss' hrec hrv hda hrp hre
        subst hcwndEq hss hmss' hrec hrv hda hrp hre; rfl
      exact ⟨row.incarnation.cc, by rw [hcEq], fun _ => rfl⟩
    · intro htrue
      have hlt : c2.cwnd.val < row.incarnation.congestion.cwnd.val := by
        simpa [decide_eq_true_eq] using htrue
      have hiw : c2.cwnd.val = initialWindow row.incarnation.congestion.mss.val := by
        rw [hcwnd] at hlt ⊢
        split at hlt
        · rename_i hgt; rw [ite_eq_left hgt]; omega
        · omega
      exact ⟨by simpa [hmss'] using hiw, hmss', rfl, rfl⟩
    · intro hleIw
      have hge : row.incarnation.congestion.cwnd.val ≤ c2.cwnd.val := by
        rw [hcwnd]; split <;> [exact Nat.le_min.mpr ⟨hleIw, Nat.le_refl _⟩; exact Nat.le_refl _]
      exact decide_eq_false (by change ¬ (c2.cwnd.val < row.incarnation.congestion.cwnd.val); omega)
  | Cubic =>
    obtain ⟨c2, cb2, hc2, hcwnd, hss, hmss', hrec, hrv, hda, hrp, hre⟩ :=
      TcpLayerTopTimersEmitSent.cubic_idle_restart_spec
        row.incarnation.congestion row.incarnation.cc.cubic idle rto hmss
    dsimp only
    rw [hc2]
    simp only [bind_ok, uncurry_apply_pair]
    refine ⟨decide (c2.cwnd < row.incarnation.congestion.cwnd),
      { row with incarnation.congestion := c2, incarnation.cc := { cubic := cb2 } }, rfl, ?_, ?_, ?_⟩
    · intro hfalse
      have hnotlt : ¬ c2.cwnd.val < row.incarnation.congestion.cwnd.val := by
        simpa [decide_eq_false_iff_not] using hfalse
      have hle : c2.cwnd.val ≤ row.incarnation.congestion.cwnd.val := by
        rw [hcwnd]; split <;> [exact Nat.min_le_right _ _; exact Nat.le_refl _]
      have hcwndEq : c2.cwnd = row.incarnation.congestion.cwnd := UScalar.eq_of_val_eq (by omega)
      have hcEq : c2 = row.incarnation.congestion := by
        cases c2; cases hc0 : row.incarnation.congestion
        simp only [hc0] at hcwndEq hss hmss' hrec hrv hda hrp hre
        subst hcwndEq hss hmss' hrec hrv hda hrp hre; rfl
      refine ⟨{ cubic := cb2 }, by rw [hcEq], ?_⟩
      intro active
      change cb2.epoch_active = true at active
      obtain ⟨_, stopped, kept⟩ := TcpLayerCubic.cubic_idle_restart_rfc _ _ _ _ _ _ hc2
      by_cases gap : idle.val > rto.val
      · rw [(stopped gap).1] at active
        cases active
      · exact (kept (Nat.le_of_not_gt gap)).2
    · intro htrue
      have hlt : c2.cwnd.val < row.incarnation.congestion.cwnd.val := by
        simpa [decide_eq_true_eq] using htrue
      have hiw : c2.cwnd.val = initialWindow row.incarnation.congestion.mss.val := by
        rw [hcwnd] at hlt ⊢
        split at hlt
        · rename_i hgt; rw [ite_eq_left hgt]; omega
        · omega
      exact ⟨by simpa [hmss'] using hiw, hmss', rfl, rfl⟩
    · intro hleIw
      have hge : row.incarnation.congestion.cwnd.val ≤ c2.cwnd.val := by
        rw [hcwnd]; split <;> [exact Nat.le_min.mpr ⟨hleIw, Nat.le_refl _⟩; exact Nat.le_refl _]
      exact decide_eq_false (by change ¬ (c2.cwnd.val < row.incarnation.congestion.cwnd.val); omega)

private theorem rmi_update_cc_local
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm row inc) (cc : conn.Cc)
    (epoch : cc.cubic.epoch_active = true → cc.cubic = row.cc.cubic) :
    RowMatchesInc (bufLaw laws) (runsLaw laws) l nm { row with incarnation.cc := cc } inc := by
  refine TcpLayerTopFrame.rowMatchesInc_row_step hm [.cubic]
    (fun p hp => by
      cases p <;> first
        | exact (hp (by decide)).elim
        | simp [TcpLayerTopFrame.Part.Same, TcpLayerUser.connSynTimestampOffer]) ?_
  intro f hf
  cases f <;> try exact absurd hf (by decide)
  case cubic_sync =>
    dsimp only [TcpLayerTopFrame.Fld.holds, rowCubicSync]
    intro four live active
    change cc.cubic.epoch_active = true at active
    have kept := epoch active
    rw [kept] at active
    rw [kept]
    exact hm.cubic_sync four live active

private theorem slotInv_update_cc_local
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {row : conn.Conn Bf Rn}
    (h : TcpLayerTopTimersTickSlot.SlotInv laws config key cs l clk ro ao i row) (cc : conn.Cc)
    (epoch : cc.cubic.epoch_active = true → cc.cubic = row.cc.cubic) :
    TcpLayerTopTimersTickSlot.SlotInv laws config key cs l clk ro ao i
      { row with incarnation.cc := cc } := by
  have hback : ∀ inc, TcpLayerTopTimersTickSlot.ActiveAt laws cs l i
      { row with incarnation.cc := cc } inc → TcpLayerTopTimersTickSlot.ActiveAt laws cs l i row inc :=
    fun inc ha => TcpLayerTopTimersTickCalmIdle.activeAt_back' h ha rfl rfl
  refine
    { row_now_le := h.row_now_le
      row_ecn_hold_clock := h.row_ecn_hold_clock
      reports_owed_sound := h.reports_owed_sound
      advice_owed_sound := h.advice_owed_sound
      cold_mask_sound := h.cold_mask_sound
      live_no_reset := h.live_no_reset
      live_no_close_report := h.live_no_close_report
      est_fin_none := h.est_fin_none
      est_recv_fin := h.est_recv_fin
      rx_shift_eq := h.rx_shift_eq
      retrans_limits_wf := h.retrans_limits_wf
      syn_una_iss_sync := h.syn_una_iss_sync
      ts_offset_sync := h.ts_offset_sync
      receive_shift_sync := h.receive_shift_sync
      pre_sync_clean := h.pre_sync_clean
      send_max_le_buf := h.send_max_le_buf
      slot_wf := ?_
      reopen_saved_sync := fun inc ha => h.reopen_saved_sync inc (hback inc ha)
      rto_floor := fun inc ha => h.rto_floor inc (hback inc ha)
      persist_floor := fun inc ha => h.persist_floor inc (hback inc ha)
      persist_at_una := fun inc ha => h.persist_at_una inc (hback inc ha)
      time_wait_exact := fun inc ha => h.time_wait_exact inc (hback inc ha)
      time_wait_only := h.time_wait_only
      user_timeout_valid := h.user_timeout_valid
      idle_positive_and_eligible := h.idle_positive_and_eligible
      idle_deadlines_exact := h.idle_deadlines_exact
      rtt_min_floor := h.rtt_min_floor
      timers_wake_eq := h.timers_wake_eq
      owed_conn_replies := fun inc ha => h.owed_conn_replies inc (hback inc ha)
      active_open_syn_due := fun inc ha => h.active_open_syn_due inc (hback inc ha)
      ack_deadline_armed := fun inc idx rx ha => h.ack_deadline_armed inc idx rx (hback inc ha)
      unacked_rto_armed := fun inc t0 ha => h.unacked_rto_armed inc t0 (hback inc ha)
      unacked_retransmit_armed := fun inc ha => h.unacked_retransmit_armed inc (hback inc ha)
      zwp_armed := fun inc b ha => h.zwp_armed inc b (hback inc ha)
      fin_queued_progress := fun inc ha => h.fin_queued_progress inc (hback inc ha)
      fin_queued_ready := fun inc ha => h.fin_queued_ready inc (hback inc ha)
      unsent_progress := fun inc ha => h.unsent_progress inc (hback inc ha)
      pending_reset_tracked := h.pending_reset_tracked
      pending_report_pullable := fun inc ha => h.pending_report_pullable inc (hback inc ha) }
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, bounds⟩ := h.slot_wf
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
    fun hl => by
      obtain ⟨w1, inc, last, matched, g⟩ := h15 hl
      exact ⟨w1, inc, last, rmi_update_cc_local matched cc epoch, g⟩,
    fun ft => by
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16,
        a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29,
        inc, last, matched, g⟩ := bounds ft
      exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16,
        a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29,
        inc, last, rmi_update_cc_local matched cc epoch, g⟩⟩

private theorem rmi_denied_shape_update_local
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm row inc)
    (persist wake : U64) (eff : U64) (hNow : row.now.val ≤ eff.val) :
    let current : conn.Conn Bf Rn :=
      { row with
        incarnation.resend := .No,
        incarnation.timers := { row.timers with persist := persist, wake := wake } }
    RowMatchesInc (bufLaw laws) (runsLaw laws) l nm { current with owes := false } inc ∧
    RowMatchesInc (bufLaw laws) (runsLaw laws) l nm { current with now := eff } inc := by
  intro current
  refine ⟨?_, ?_⟩
  · refine TcpLayerTopFrame.rowMatchesInc_row_step hm []
      (fun p _ => by cases p <;> simp [current, TcpLayerTopFrame.Part.Same, TcpLayerUser.connSynTimestampOffer]) ?_
    intro f hf; cases f <;> exact absurd hf (by decide)
  · have hcur : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm current inc :=
      TcpLayerTopFrame.rowMatchesInc_row_step hm []
        (fun p _ => by cases p <;> simp [current, TcpLayerTopFrame.Part.Same, TcpLayerUser.connSynTimestampOffer])
        (fun f hf => by cases f <;> exact absurd hf (by decide))
    exact TcpLayerTopTimersTickRfc.rmi_now_bump hcur hNow

private theorem build_inputs_of_slotInv_local
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {row : conn.Conn Bf Rn}
    (inv : TcpLayerTopTimersTickSlot.SlotInv laws config key cs l clk ro ao i row)
    (four : HasFourTuple row.state) :
    RingWf (bufLaw laws) row.recv_buffer ∧
    row.early.len.val ≤ ((runsLaw laws).view row.early.rows).length ∧
    row.agreed.receive_shift.val ≤ 14 ∧
    row.recv.edge.val - row.recv.next.val ≤ 1073741824 ∧
    (row.state ≠ .SynSent → row.agreed.send_mss.val ≤ 1460) ∧
    TcpLayerTopTimersBurstHost.ColdTxSound row ∧
    TxChecksumAndMtuOk row := by
  obtain ⟨hRing, _, _, _, _, _, _, hRuns, _, _, _, _, _, _, _, bounds⟩ := inv.slot_wf
  obtain ⟨_, _, _, _, _, _, _, _, _, hShift, _, _, _, hWnd, _, _, _, _, _, _, _, _, _, _, hTx, _, _, _, _,
    _, _, matched, _⟩ := bounds four
  refine ⟨hRing, hRuns.1, hShift, hWnd, fun hns => ?_, inv.cold_mask_sound.1, hTx⟩
  have ha := (matched.agreed_sync four hns).1
  cases hnet : row.ends.network <;> cases hst : row.agreed.stamps <;>
    simp only [hnet, hst] at ha <;> omega

private theorem plan_held_four_tuple_local (row : conn.Conn Bf Rn)
    (hp : TcpLayerTopTimersWake.planOf mem row = ok .Held) :
    HasFourTuple row.state := by
  unfold TcpLayerTopTimersWake.planOf output.Conn.plan at hp
  cases hst : row.incarnation.state <;> simp only [hst] at hp
  · obtain ⟨o, _, hp⟩ := bind_ok_inv hp
    cases o <;> simp [output.segment_or_nothing] at hp
  · obtain ⟨o, _, hp⟩ := bind_ok_inv hp
    cases o <;> simp [output.segment_or_nothing] at hp
  all_goals (unfold HasFourTuple conn.Conn.state; rw [hst]; trivial)

private theorem rel_of_slot_update_in_cs_plus
    {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {at_ : Usize} {row row' : conn.Conn Bf Rn} {cs : Nat → List (Inc Msg)}
    (hRel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInvPlus mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l) (hdue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hup : TcpLayerTopTimersTickFrame.SlotUpdate mem s s' at_ row')
    (hro : s'.reports_owed = s.reports_owed)
    (hao : s'.advice_owed = s.advice_owed)
    (hgen : row'.generation = row.generation)
    (hends : row'.ends = row.ends)
    (hbound : row'.bound = row.bound)
    (hstate : row'.state = row.state)
    (hreset : row'.reset = row.reset)
    (hpend : row'.reports.pending = row.reports.pending)
    (hpendR : rowPendingReports row' = rowPendingReports row)
    (hdef : (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (row.cold_mask.val &&& conn.COLD_DEFERRED.val))
    (hrmi : ∀ inc, inc ∈ cs (slotRecordId at_ row) →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row' inc)
    (hnew : TcpLayerTopTimersTickSlot.SlotInv laws config key cs l s.clock s.reports_owed s.advice_owed at_ row →
      TcpLayerTopTimersTickSlot.SlotInv laws config key cs l s'.clock s'.reports_owed s'.advice_owed at_ row')
    (hrec_new : ∀ inc, RowRecords (runsLaw laws) row inc → RowRecords (runsLaw laws) row' inc)
    (kept : ReopenKept row row') :
    TcpTopInvPlus mem laws config key s' l h := by
  have hall : ∀ j r, SlotSome mem s' j r →
      TcpLayerTopTimersTickSlot.SlotInv laws config key cs l s'.clock s'.reports_owed s'.advice_owed j r := by
    intro j r hs
    by_cases hji : j = at_
    · subst hji
      obtain ⟨_, _, _, hread⟩ := hs
      rw [hup.at_row] at hread; obtain rfl := Option.some.inj (ok_inj hread)
      exact hnew (TcpLayerTopTimersTickSlot.slotInv_of_invs hRel.clock_inv hRel.host_queue hRows.1 hnb hdue hslot)
    · obtain ⟨cnt, hcnt, hlt, hread⟩ := hs
      rw [hup.other j hji] at hread
      have hs0 : SlotSome mem s j r := ⟨cnt, hup.count.symm.trans hcnt, hlt, hread⟩
      exact TcpLayerTopTimersTickFrame.slotInv_host
        (TcpLayerTopTimersTickSlot.slotInv_of_invs hRel.clock_inv hRel.host_queue hRows.1 hnb hdue hs0)
        hup.clock (fun h0 => by rw [hro]; exact h0) (fun h0 => by rw [hao]; exact h0)
  have hback : ∀ j r, SlotSome mem s' j r →
      ∃ r0, SlotSome mem s j r0 ∧ r.generation = r0.generation ∧ r.state = r0.state ∧
        r.ends = r0.ends ∧ r.bound = r0.bound ∧ r.reset = r0.reset ∧
        r.reports.pending = r0.reports.pending ∧ rowPendingReports r = rowPendingReports r0 ∧
        (r.cold_mask.val &&& conn.COLD_DEFERRED.val) = (r0.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
    intro j r hs
    by_cases hji : j = at_
    · subst hji
      obtain ⟨_, _, _, hread⟩ := hs
      rw [hup.at_row] at hread; obtain rfl := Option.some.inj (ok_inj hread)
      exact ⟨row, hslot, hgen, hstate, hends, hbound, hreset, hpend, hpendR, hdef⟩
    · obtain ⟨cnt, hcnt, hlt, hread⟩ := hs
      rw [hup.other j hji] at hread
      exact ⟨r, ⟨cnt, hup.count.symm.trans hcnt, hlt, hread⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hfwd : ∀ j r0, SlotSome mem s j r0 →
      ∃ r, SlotSome mem s' j r ∧ slotRecordId j r = slotRecordId j r0 ∧ r.state = r0.state ∧
        r.reset = r0.reset ∧ r.reports.pending = r0.reports.pending ∧
        rowPendingReports r = rowPendingReports r0 ∧
        (r.cold_mask.val &&& conn.COLD_DEFERRED.val) = (r0.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
        (∀ inc, inc ∈ cs (slotRecordId j r0) →
          RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId j r0) r0 inc →
          RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId j r0) r inc) := by
    intro j r0 hs0
    by_cases hji : j = at_
    · subst hji
      obtain ⟨cnt, hcnt, hlt, hread⟩ := hs0
      obtain ⟨_, _, _, hread0⟩ := hslot
      rw [hread0] at hread; obtain rfl := Option.some.inj (ok_inj hread)
      exact ⟨row', ⟨cnt, hup.count.trans hcnt, hlt, hup.at_row⟩,
        by simp [slotRecordId, hgen], hstate, hreset, hpend, hpendR, hdef, hrmi⟩
    · obtain ⟨cnt, hcnt, hlt, hread⟩ := hs0
      exact ⟨r0, ⟨cnt, hup.count.trans hcnt, hlt, (hup.other j hji).trans hread⟩,
        rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ hm => hm⟩
  have hci := hRel.clock_inv
  have hq := hRel.host_queue
  have hClk' : ClockInv mem laws config.receive_bytes key s' l :=
    { key_eq := by rw [hup.key_eq]; exact hci.key_eq
      non_decreasing := hci.non_decreasing
      clock_eq := by rw [hup.clock]; exact hci.clock_eq
      host_time_le := by rw [hup.clock]; exact hci.host_time_le
      owed_cap_pos := by rw [hup.owed]; exact hci.owed_cap_pos
      owed_cap_ok := by rw [hup.owed]; exact hci.owed_cap_ok
      owed_len_le := by rw [hup.owed, hup.owed_len]; exact hci.owed_len_le
      owed_start_lt := by rw [hup.owed, hup.owed_start]; exact hci.owed_start_lt
      turn_bound := fun n hn hpos => by
        rw [hup.count] at hn; rw [hup.turn]; exact hci.turn_bound n hn hpos
      deferred_clock := fun hm => by
        rw [hup.deferred_mask] at hm; rw [hup.deferred_at, hup.clock]; exact hci.deferred_clock hm
      row_now_le := fun j r hs => (hall j r hs).row_now_le
      row_ecn_hold_clock := fun j r hs => (hall j r hs).row_ecn_hold_clock }
  have hQ' : HostQueueInv mem laws s' l :=
    { owed_match := by
        obtain ⟨ost, host, h1, h2, h3, h4, h5⟩ := hq.owed_match
        refine ⟨ost, host, by rw [hup.owed_len]; exact h1,
          fun k hk => by rw [hup.owed_len] at hk; rw [hup.owed, hup.owed_start]; exact h2 k hk,
          h3, ?_, ?_⟩
        · intro nm entry hmem
          obtain ⟨j, r0, ends, sq, tos, hop, tp, tv, te, hs0, hidr, hrs, hm⟩ := h4 nm entry hmem
          obtain ⟨r, hs, hid', _, hreset', _⟩ := hfwd j r0 hs0
          exact ⟨j, r, ends, sq, tos, hop, tp, tv, te, hs, by rw [hid']; exact hidr,
            by rw [hreset']; exact hrs, hm⟩
        · intro j r ends sq tos hop tp tv te hs hrs
          obtain ⟨r0, hs0, hgen', _, _, _, hreset', _⟩ := hback j r hs
          rw [hreset'] at hrs
          have hid' : slotRecordId j r = slotRecordId j r0 := by simp [slotRecordId, hgen']
          rw [hid']
          exact h5 j r0 ends sq tos hop tp tv te hs0 hrs
      deferred_rows_sync := fun ⟨j, r, hs, hst, hbit⟩ => by
        obtain ⟨r0, hs0, _, hst', _, _, _, _, _, hdef'⟩ := hback j r hs
        rw [hup.deferred_mask]
        exact hq.deferred_rows_sync ⟨j, r0, hs0, by rw [← hst']; exact hst, by rw [← hdef']; exact hbit⟩
      deferred_row_logged := fun j r hs hst hbit => by
        obtain ⟨r0, hs0, hgen', hst', _, _, _, _, _, hdef'⟩ := hback j r hs
        have hid' : slotRecordId j r = slotRecordId j r0 := by simp [slotRecordId, hgen']
        rw [hup.deferred_at, hid']
        exact hq.deferred_row_logged j r0 hs0 (by rw [← hst']; exact hst) (by rw [← hdef']; exact hbit)
      deferred_owed_imp := fun hm => by
        rw [hup.deferred_mask] at hm; rw [hup.owed_len]; exact hq.deferred_owed_imp hm
      deferred_mask_bits := by rw [hup.deferred_mask]; exact hq.deferred_mask_bits
      deferred_at_far := fun hm => by
        rw [hup.deferred_mask] at hm; rw [hup.deferred_at]; exact hq.deferred_at_far hm
      reports_owed_sound := fun h0 j r hs => (hall j r hs).reports_owed_sound h0
      advice_owed_sound := fun h0 j r hs => (hall j r hs).advice_owed_sound h0
      pending_reports_match := by
        obtain ⟨prs, hprs, hnd, hp2, hp3⟩ := hq.pending_reports_match
        refine ⟨prs, hprs, hnd, fun j r hs => ?_, fun nm rp => ?_⟩
        · obtain ⟨r0, hs0, _, _, _, _, _, hp', hpr', _⟩ := hback j r hs
          rw [hp', hpr']; exact hp2 j r0 hs0
        · rw [hp3 nm rp]
          constructor
          · rintro ⟨j, r0, hs0, hidr, hr⟩
            obtain ⟨r, hs, hid', _, _, _, hpr', _⟩ := hfwd j r0 hs0
            exact ⟨j, r, hs, by rw [hid']; exact hidr, by rw [hpr']; exact hr⟩
          · rintro ⟨j, r, hs, hidr, hr⟩
            obtain ⟨r0, hs0, hgen', _, _, _, _, _, hpr', _⟩ := hback j r hs
            have hid' : slotRecordId j r = slotRecordId j r0 := by simp [slotRecordId, hgen']
            exact ⟨j, r0, hs0, by rw [← hid']; exact hidr, by rw [← hpr']; exact hr⟩ }
  have hRows' : RowsInv mem laws config key s' cs l :=
    { count_ok := by rw [hup.count]; exact hRows.1.count_ok
      gen_mono := fun j r g hs hg => by
        obtain ⟨r0, hs0, hgen', _⟩ := hback j r hs
        rw [hgen']; exact hRows.1.gen_mono j r0 g hs0 hg
      cold_mask_sound := fun j r hs => (hall j r hs).cold_mask_sound
      live_no_reset := fun j r hs => (hall j r hs).live_no_reset
      live_no_close_report := fun j r hs => (hall j r hs).live_no_close_report
      est_fin_none := fun j r hs => (hall j r hs).est_fin_none
      est_recv_fin := fun j r hs => (hall j r hs).est_recv_fin
      rx_shift_eq := fun j r hs => (hall j r hs).rx_shift_eq
      retrans_limits_wf := fun j r hs => (hall j r hs).retrans_limits_wf
      syn_una_iss_sync := fun j r hs => (hall j r hs).syn_una_iss_sync
      ts_offset_sync := fun j r hs => (hall j r hs).ts_offset_sync
      receive_shift_sync := fun j r hs => (hall j r hs).receive_shift_sync
      pre_sync_clean := fun j r hs => (hall j r hs).pre_sync_clean
      send_max_le_buf := fun j r hs => (hall j r hs).send_max_le_buf
      reopen_no_syn_data := hRows.1.reopen_no_syn_data
      listen_start_clean := hRows.1.listen_start_clean
      all_syns_ws := hRows.1.all_syns_ws
      slot_wf := fun j r hs => (hall j r hs).slot_wf
      closed_inc_ended := fun nm hnm inc hinc hno => by
        apply hRows.1.closed_inc_ended nm hnm inc hinc
        rintro ⟨j, r0, hs0, hst0, hidr, hm⟩
        obtain ⟨r, hs, hid', hst', _, _, _, _, hrm⟩ := hfwd j r0 hs0
        subst hidr
        exact hno ⟨j, r, hs, by rw [hst']; exact hst0, hid', hrm inc hinc hm⟩
      unique_tcb := fun i j r1 r2 hij hs1 hs2 hf1 hf2 => by
        obtain ⟨r10, hs10, _, hst1, he1, _⟩ := hback i r1 hs1
        obtain ⟨r20, hs20, _, hst2, he2, _⟩ := hback j r2 hs2
        rw [he1, he2]
        exact hRows.1.unique_tcb i j r10 r20 hij hs10 hs20 (by rw [← hst1]; exact hf1)
          (by rw [← hst2]; exact hf2)
      unique_listen := fun i j r1 r2 hij hs1 hs2 hl1 hl2 hp => by
        obtain ⟨r10, hs10, _, hst1, he1, hb1, _⟩ := hback i r1 hs1
        obtain ⟨r20, hs20, _, hst2, he2, hb2, _⟩ := hback j r2 hs2
        rw [hb1, hb2]; rw [he1, he2] at hp
        exact hRows.1.unique_listen i j r10 r20 hij hs10 hs20 (by rw [← hst1]; exact hl1)
          (by rw [← hst2]; exact hl2) hp
      reopen_saved_sync := fun j r inc ha => (hall j r ha.1).reopen_saved_sync inc ha.2 }
  have hnb' : NotBeforeInv mem laws s' cs l :=
    { rto_floor := fun j r inc ha => (hall j r ha.1).rto_floor inc ha.2
      persist_floor := fun j r inc ha => (hall j r ha.1).persist_floor inc ha.2
      persist_at_una := fun j r inc ha => (hall j r ha.1).persist_at_una inc ha.2
      time_wait_exact := fun j r inc ha => (hall j r ha.1).time_wait_exact inc ha.2
      time_wait_only := fun j r hs => (hall j r hs).time_wait_only
      user_timeout_valid := fun j r hs => (hall j r hs).user_timeout_valid
      idle_positive_and_eligible := fun j r hs => (hall j r hs).idle_positive_and_eligible
      idle_deadlines_exact := fun j r hs => (hall j r hs).idle_deadlines_exact
      rtt_min_floor := fun j r hs => (hall j r hs).rtt_min_floor
      timers_wake_eq := fun j r hs => (hall j r hs).timers_wake_eq }
  have hdue' : DueInv mem laws s' cs l :=
    { owed_conn_replies := fun j r inc ha => (hall j r ha.1).owed_conn_replies inc ha.2
      active_open_syn_due := fun j r inc ha => (hall j r ha.1).active_open_syn_due inc ha.2
      ack_deadline_armed := fun j r inc idx rx ha => (hall j r ha.1).ack_deadline_armed inc idx rx ha.2
      unacked_rto_armed := fun j r inc t0 ha => (hall j r ha.1).unacked_rto_armed inc t0 ha.2
      unacked_retransmit_armed := fun j r inc ha => (hall j r ha.1).unacked_retransmit_armed inc ha.2
      zwp_armed := fun j r inc b ha => (hall j r ha.1).zwp_armed inc b ha.2
      fin_queued_progress := fun j r inc ha => (hall j r ha.1).fin_queued_progress inc ha.2
      fin_queued_ready := fun j r inc ha => (hall j r ha.1).fin_queued_ready inc ha.2
      unsent_progress := fun j r inc ha => (hall j r ha.1).unsent_progress inc ha.2
      pending_reset_tracked := fun j r hs => (hall j r hs).pending_reset_tracked
      pending_report_pullable := fun j r inc ha => (hall j r ha.1).pending_report_pullable inc ha.2 }
  have hRec' : RecordsInv laws s' cs := by
    refine TcpLayerTopRowsInvPlusSteps.recordsInv_of_slotUpdate hRows.2 hup hslot (fun _ _ => rfl) ?_
    intro old
    rw [TcpLayerTopRowsInvPlusSteps.recordId_of_generation hgen]
    exact old.of_kept kept (fun inc _ => hrec_new inc)
  exact ⟨hRel.kept, hClk', hQ', ⟨cs, hR, ⟨hRows', hRec'⟩, hnb', hdue'⟩,
    hRel.no_wire_close, hRel.open_first⟩

private theorem rel_row_now_bump_plus
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    {at_ : Usize} {row : conn.Conn Bf Rn} {eff : U64}
    (hRel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInvPlus mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l) (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hup : TcpLayerTopTimersTickFrame.SlotUpdate mem s s' at_ { row with now := eff })
    (hro : s.reports_owed = true → s'.reports_owed = true)
    (hao : s.advice_owed = true → s'.advice_owed = true)
    (hNowLe : row.now.val ≤ eff.val) (hEffEq : eff = s.clock) :
    TcpTopInvPlus mem laws config key s' l h := by
  obtain ⟨rel', rows', nb', due'⟩ :=
    TcpLayerTopTimersTickFrame.rel_of_slot_update_with_records hRel hR hRows.1 hNB hDue hslot hup
      hro hao rfl rfl rfl rfl rfl rfl rfl rfl
      (fun _ matched => TcpLayerTopTimersTickRfc.rmi_now_bump matched hNowLe)
      (fun inv => TcpLayerTopTimersTickFrame.slotInv_host
        (TcpLayerTopTimersTickNow.slotInv_now_bump inv hNowLe (by rw [hEffEq])) hup.clock hro hao)
  have hRec' : RecordsInv laws s' cs := by
    refine TcpLayerTopRowsInvPlusSteps.recordsInv_of_slotUpdate hRows.2 hup hslot (fun _ _ => rfl) ?_
    intro old
    exact old.of_kept (ReopenKept.of_same rfl rfl hNowLe) (fun _ _ hr0 =>
      rowRecords_of_same_fields hr0 rfl hNowLe rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        rfl rfl rfl rfl rfl rfl rfl
        (fun hss => (hr0.2.1.syn_sent hss).ack_far)
        (fun hss => (hr0.2.1.syn_sent hss).hold_clear)
        rfl rfl (fun old => TcpLayerTopRowReads.finAckOwed_of_same old rfl rfl rfl id)
        rfl rfl rfl (fun o => o.append_quiet (es := []) rfl rfl rfl rfl rfl rfl rfl (by simp) (by simp)) (fun u => u.of_same id rfl rfl rfl rfl rfl) id rfl rfl
        (fun o => TcpLayerTopRowReads.rtoArmed_of_same o rfl rfl rfl rfl rfl rfl hNowLe))
  exact ⟨rel'.kept, rel'.clock_inv, rel'.host_queue, ⟨cs, hR, ⟨rows', hRec'⟩, nb', due'⟩,
    rel'.no_wire_close, rel'.open_first⟩

/-- Single-pass `plan_row` + `offerTail` classification over `RowsInvPlus` / `TcpTopInvPlus`. -/
private theorem offer_tail_single_pass_plus
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    (now : U64) (rel : TcpTopRel mem laws config key s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rows : RowsInvPlus mem laws config key s cs l)
    (notBefore : NotBeforeInv mem laws s cs l) (due : DueInv mem laws s cs l)
    (slot : SlotSome mem s i row)
    (mutable : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows i = ok (some row, back))
    (owes : row.owes = true) (noReset : row.reset = .None)
    (inputs : OfferRowPlusInputs row (effNow s now)) :
    let r := tcpHostForm config.receive_bytes key
    (∃ flags selected nextBuilt length after events,
      plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row s.key s.built (effNow s now) =
          ok (flags, selected, nextBuilt) ∧
      (flags = 0#u8 ∨ flags = 1#u8) ∧
      (flags = 0#u8 → nextBuilt = s.built ∧ length = none ∧
        after = { s with rows := back (some selected), clock := effNow s now }) ∧
      (flags = 1#u8 → ∃ len, output.Built.length nextBuilt = ok len ∧ length = some len ∧
        after = { s with rows := back (some selected), prepared := .Row i, built := nextBuilt, clock := effNow s now }) ∧
      TcpLayerTopTimersProgress.offerTail mem s i now row back = ok (length, after) ∧
      TcpTopInvPlus mem laws config key after (l ++ events) h ∧
      r.At (r.clock l now) events ∧
      OnTime r l events (r.clock l now) (r.clock l now)) ∨
    (∃ plan restarted,
      user.Conn.syn_unsent mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok false ∧
      output.Conn.plan mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok (.Segment plan) ∧
      plan.text > 0#u64 ∧
      output.Conn.restart_after_idle mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row (effNow s now) = ok (true, restarted) ∧
      plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row s.key s.built (effNow s now) =
          ok (PLAN_AGAIN, restarted, s.built) ∧
      restarted.incarnation.congestion.cwnd.val = initialWindow restarted.incarnation.congestion.mss.val ∧
      restarted.incarnation.congestion.mss = row.incarnation.congestion.mss ∧
      restarted.owes = true ∧ restarted.reset = .None) := by
  intro r
  obtain ⟨_, sameRows, nextClock, _, nextRel, nextReads, nextRows0, nextNotBefore, nextDue,
    atClock, timely⟩ :=
    TcpLayerTopTimersReset.step_clock_rel_with_reads now rel reads rows.1 notBefore due
  let es : List (CallsEv Msg) := if now > s.clock then [.clockTick now.val] else []
  have nextRows : RowsInvPlus mem laws config key (stepped s now) cs (l ++ es) :=
    ⟨nextRows0, recordsInv_of_rows rows.2 (by rw [sameRows]) (fun _ => by rw [sameRows])⟩
  have nextSlot : SlotSome mem (stepped s now) i row := by
    unfold SlotSome; rw [sameRows]; exact slot
  have nextMut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut (stepped s now).rows i =
      ok (some row, back) := by rwa [sameRows]
  have clockSettled : effNow (stepped s now) now = (stepped s now).clock := by
    have clockGe : now.val ≤ (stepped s now).clock.val := by
      rw [nextClock, effNow_val]; exact Nat.le_max_left _ _
    unfold effNow; exact ite_eq_right (Nat.not_lt_of_ge clockGe)
  have rowNowLe : row.now.val ≤ (effNow s now).val := by
    have prior := rel.clock_inv.row_now_le i row slot
    rw [effNow_val]; exact prior.trans (Nat.le_max_right _ _)
  have clockUpd : (if effNow s now > row.now then ok (effNow s now) else ok row.now) =
      ok (effNow s now) := by
    split
    · rfl
    · rename_i hng; have : ¬ row.now.val < (effNow s now).val := hng
      rw [show row.now = effNow s now from UScalar.eq_of_val_eq (by omega)]
  have inv := TcpLayerTopTimersTickSlot.slotInv_of_invs nextRel.clock_inv nextRel.host_queue
    nextRows.1 nextNotBefore nextDue nextSlot
  have synSpec := TcpLayerTopTimersEmitRow.syn_unsent_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row
  by_cases hSeats : row.isn = .Due ∧ (row.state = .SynSent ∨ row.state = .SynReceived) ∧
      row.send.max = row.send.iss
  · -- Branch 1: `syn_unsent = true` -> `seat_syn_iss`.
    left
    have hSynTrue : user.Conn.syn_unsent mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok true := by
      simpa [hSeats] using synSpec
    obtain ⟨_, start, seated, hSeatRun, _, hStartLo, hStartHi, _, hSeatLt, hSeatEq⟩ :=
      TcpLayerTopTimersEmitRow.seat_syn_iss_spec
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row s.key (effNow s now)
    let seatedNow : conn.Conn Bf Rn := { seated with now := effNow s now }
    have hSeatNowEq : seatedNow = { row with
        now := effNow s now,
        incarnation.send := { row.incarnation.send with
          iss := start, una := start, next := start, max := start, wl2 := start },
        incarnation.congestion := { row.incarnation.congestion with recover := start },
        incarnation.isn := conn.Isn.Seated,
        incarnation.send_cold :=
          if row.incarnation.send_cold.urgent_active then
            { row.incarnation.send_cold with
              urgent := core.num.U64.saturating_add
                (core.num.U64.saturating_add start 1#u64)
                (core.num.U64.saturating_sub row.incarnation.send_cold.urgent
                  (core.num.U64.saturating_add row.incarnation.send.iss 1#u64)) }
          else row.incarnation.send_cold } := by
      dsimp only [seatedNow]; rw [hSeatEq]
    obtain ⟨hRed, hUrgBase⟩ := inputs.seatClean hSeats.1 hSeats.2.1 hSeats.2.2
    have hNoHandoff := inputs.seatNoHandoff hSeats.1 hSeats.2.1 hSeats.2.2
    have four0 : HasFourTuple row.state := by
      rcases hSeats.2.1 with hs | hs <;> rw [hs] <;> trivial
    have hUnaIss : row.send.una = row.send.iss :=
      (inv.syn_una_iss_sync four0).1 hSeats.2.1
    have hFinUnsent : ∀ at' : U64, row.send.fin ≠ conn.Fin.Sent at' := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        inc0, hlast0, hm0, _⟩ := (nextRows.1.slot_wf i row nextSlot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 four0
      obtain ⟨_, _, _, trace0⟩ :=
        (nextReads.1 _ hm0.in_names).2.2.2.2.2.2.2.2 inc0 (List.mem_of_getLast? hlast0)
      exact fin_unsent_of_seat hm0 hSeats.2.1 hSeats.2.2 trace0.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2
    have invSeated : TcpLayerTopTimersTickSlot.SlotInv laws config key cs (l ++ es) (effNow s now)
        (stepped s now).reports_owed (stepped s now).advice_owed i seatedNow :=
      TcpLayerTopTimersOfferRow.slotInv_seat_syn_iss nextReads inv owes hSeats.2.1 hSeats.2.2
        hStartLo hStartHi (by rw [nextClock]) hRed
        (fun inc hl => ((nextRows.reads nextSlot hl).seat_reads hSeats.2.1 hSeats.2.2 hSeats.1).2.2.2)
        hUrgBase hSeatLt hSeatNowEq
    have four : HasFourTuple seatedNow.state := by
      rw [hSeatNowEq]; exact four0
    obtain ⟨hRing, hEarly, hShift, hWnd, _, hCold, hTx⟩ := build_inputs_of_slotInv_local invSeated four
    let synFlags : U8 := match row.incarnation.state with
      | .SynSent => arrive.SYN
      | _ => arrive.SYN ||| arrive.ACK
    let synPlan : output.Plan := { seq := start, text := 0#u64, flags := synFlags }
    have hPlanSeated : output.Conn.plan mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst seated = ok (.Segment synPlan) := by
      unfold output.Conn.plan
      rcases hSeats.2.1 with hs | hs
      · have hs' : row.incarnation.state = .SynSent := hs
        rw [hSeatEq]; dsimp only; rw [hs']
        unfold output.Conn.plan_syn output.segment_or_nothing
        simp [synPlan, synFlags, hs']
      · have hs' : row.incarnation.state = .SynReceived := hs
        rw [hSeatEq]; dsimp only; rw [hs']
        unfold output.Conn.plan_syn_received output.Conn.plan_syn output.segment_or_nothing
        simp [synPlan, synFlags, hs', lift, bind_ok]
    have hSynBit : (synPlan.flags &&& arrive.SYN) ≠ 0#u8 := by
      dsimp only [synPlan, synFlags]
      cases row.incarnation.state <;> simp only [arrive.SYN, arrive.ACK] <;> decide
    have hNoText : ¬ (synPlan.text > 0#u64) := by dsimp only [synPlan]; decide
    obtain ⟨ob, hob⟩ := TcpLayerTopTimersOfferRow.build_total
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) (runsLaw laws) seatedNow synPlan hRing hEarly hShift hWnd
      (fun hz => (hSynBit hz).elim)
    have hNotLt : ¬ (synPlan.seq < seated.incarnation.send.max) := by
      rw [hSeatEq]; exact Nat.lt_irrefl _
    have hSeatedNowEq : (if effNow s now > seated.now then ok (effNow s now) else ok seated.now) =
        ok (effNow s now) := by rw [hSeatEq]; exact clockUpd
    obtain ⟨sameCount, readBack⟩ := laws.rows.2.1 (stepped s now).rows i row back nextMut seatedNow
    cases ob with
    | none =>
      have hPlanRun : plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row s.key s.built (effNow s now) =
            ok (0#u8, seatedNow, s.built) := by
        unfold plan_row
        simp only [hSynTrue, bind_ok, ↓reduceIte, hSeatRun, hPlanSeated, hNoText, hNotLt,
          hSeatedNowEq, hob, seatedNow]
      let after : Tcp M Bf Rn Rw Ow := { s with rows := back (some seatedNow), clock := effNow s now }
      have update : TcpLayerTopTimersTickFrame.SlotUpdate mem (stepped s now) after i seatedNow := by
        refine { clock := nextClock.symm, owed := ?_, owed_start := ?_, owed_len := ?_,
                 key_eq := ?_, turn := ?_, deferred_mask := ?_, deferred_at := ?_,
                 count := sameCount, other := ?_, at_row := ?_ }
        all_goals first
          | intro j dj
            change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some seatedNow)) j = _
            rw [readBack]; simp only [dj, ↓reduceIte]
          | change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some seatedNow)) i = _
            rw [readBack]; simp
          | unfold after stepped; split <;> rfl
      have hro : after.reports_owed = (stepped s now).reports_owed := by
        unfold after stepped; split <;> rfl
      have hao : after.advice_owed = (stepped s now).advice_owed := by
        unfold after stepped; split <;> rfl
      have plus' := rel_of_slot_update_in_cs_plus nextRel nextReads nextRows
        nextNotBefore nextDue nextSlot update hro hao
        (by rw [hSeatNowEq]) (by rw [hSeatNowEq]) (by rw [hSeatNowEq]) (by rw [hSeatNowEq])
        (by rw [hSeatNowEq]) (by rw [hSeatNowEq])
        (by simp [rowPendingReports, hSeatNowEq]) (by rw [hSeatNowEq])
        (fun inc hmem matched => by
          obtain ⟨_, _, _, trace⟩ := (nextReads.1 _ matched.in_names).2.2.2.2.2.2.2.2 inc hmem
          exact TcpLayerTopTimersOfferRow.rmi_seat_syn_iss matched trace.1
            trace.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2 hSeats.2.1 hUnaIss hSeats.2.2
            hStartLo hStartHi rowNowLe hRed
            ((nextRows.reads nextSlot (TcpLayerTopTimersOfferRow.last_of_matched nextReads matched
              hmem)).seat_reads hSeats.2.1 hSeats.2.2 hSeats.1).2.2.2
            (hUrgBase inc) hSeatNowEq)
        (fun _ => TcpLayerTopTimersTickFrame.slotInv_host invSeated rfl
          (by rw [hro]; exact id) (by rw [hao]; exact id))
        (fun _ hr0 => seat_syn_iss_rowRecords hr0 hSeats.2.1 hSeats.2.2 hUnaIss hNoHandoff rowNowLe hSeatNowEq
          hFinUnsent)
        (ReopenKept.of_same (by rw [hSeatNowEq]) (by rw [hSeatNowEq]) (by rw [hSeatNowEq]; exact rowNowLe))
      exact ⟨0#u8, seatedNow, s.built, none, after, es, hPlanRun, Or.inl rfl,
        fun _ => ⟨rfl, rfl, rfl⟩, fun h1 => ((by decide : (0#u8 : U8) ≠ 1#u8) h1).elim,
        offer_tail_plan_row_none_local now owes noReset hPlanRun, plus', atClock, timely⟩
    | some built =>
      obtain ⟨len, hlen⟩ := TcpLayerTopTimersOfferRow.built_length_total
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        seatedNow synPlan built hCold hTx hob
      have hPlanRun : plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row s.key s.built (effNow s now) =
            ok (1#u8, seatedNow, built) := by
        unfold plan_row
        simp only [hSynTrue, bind_ok, ↓reduceIte, hSeatRun, hPlanSeated, hNoText, hNotLt,
          hSeatedNowEq, hob, seatedNow]
      let after : Tcp M Bf Rn Rw Ow :=
        { s with rows := back (some seatedNow), prepared := .Row i, built := built, clock := effNow s now }
      have update : TcpLayerTopTimersTickFrame.SlotUpdate mem (stepped s now) after i seatedNow := by
        refine { clock := nextClock.symm, owed := ?_, owed_start := ?_, owed_len := ?_,
                 key_eq := ?_, turn := ?_, deferred_mask := ?_, deferred_at := ?_,
                 count := sameCount, other := ?_, at_row := ?_ }
        all_goals first
          | intro j dj
            change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some seatedNow)) j = _
            rw [readBack]; simp only [dj, ↓reduceIte]
          | change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some seatedNow)) i = _
            rw [readBack]; simp
          | unfold after stepped; split <;> rfl
      have hro : after.reports_owed = (stepped s now).reports_owed := by
        unfold after stepped; split <;> rfl
      have hao : after.advice_owed = (stepped s now).advice_owed := by
        unfold after stepped; split <;> rfl
      have plus' := rel_of_slot_update_in_cs_plus nextRel nextReads nextRows
        nextNotBefore nextDue nextSlot update hro hao
        (by rw [hSeatNowEq]) (by rw [hSeatNowEq]) (by rw [hSeatNowEq]) (by rw [hSeatNowEq])
        (by rw [hSeatNowEq]) (by rw [hSeatNowEq])
        (by simp [rowPendingReports, hSeatNowEq]) (by rw [hSeatNowEq])
        (fun inc hmem matched => by
          obtain ⟨_, _, _, trace⟩ := (nextReads.1 _ matched.in_names).2.2.2.2.2.2.2.2 inc hmem
          exact TcpLayerTopTimersOfferRow.rmi_seat_syn_iss matched trace.1
            trace.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2 hSeats.2.1 hUnaIss hSeats.2.2
            hStartLo hStartHi rowNowLe hRed
            ((nextRows.reads nextSlot (TcpLayerTopTimersOfferRow.last_of_matched nextReads matched
              hmem)).seat_reads hSeats.2.1 hSeats.2.2 hSeats.1).2.2.2
            (hUrgBase inc) hSeatNowEq)
        (fun _ => TcpLayerTopTimersTickFrame.slotInv_host invSeated rfl
          (by rw [hro]; exact id) (by rw [hao]; exact id))
        (fun _ hr0 => seat_syn_iss_rowRecords hr0 hSeats.2.1 hSeats.2.2 hUnaIss hNoHandoff rowNowLe hSeatNowEq
          hFinUnsent)
        (ReopenKept.of_same (by rw [hSeatNowEq]) (by rw [hSeatNowEq]) (by rw [hSeatNowEq]; exact rowNowLe))
      exact ⟨1#u8, seatedNow, built, some len, after, es, hPlanRun, Or.inr rfl,
        fun h0 => ((by decide : (1#u8 : U8) ≠ 0#u8) h0).elim,
        fun _ => ⟨len, hlen, rfl, rfl⟩,
        offer_tail_plan_row_some_local now owes noReset hPlanRun hlen, plus', atClock, timely⟩
  · -- Branch 2: `syn_unsent = false`.
    have hSynFalse : user.Conn.syn_unsent mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok false := by
      simpa [hSeats] using synSpec
    obtain ⟨p, hp⟩ := TcpLayerTopTimersPlan.planOf_total mem laws config key nextRows.1 nextSlot
    cases p with
    | Nothing =>
      left
      have nextRto : HasFourTuple row.state → row.ecn.timer_hold = false → row.send.una.val < row.send.max.val →
          (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 ∨
          row.timers.retransmit ≠ seq.FAR ∨
          seq.FAR.val ≤ (stepped s now).clock.val + max 1000 row.rtt.rto.val := by
        rw [nextClock]; exact inputs.rto
      obtain ⟨_, rel', rows', nb', due', _, _⟩ :=
        TcpLayerTopTimersProgress.offer_tail_planned_nothing_records mem now nextRel nextReads
          nextRows.1 nextNotBefore nextDue nextSlot nextMut clockSettled owes noReset hSynFalse hp nextRto
      have updateN : TcpLayerTopTimersTickFrame.SlotUpdate mem (stepped s now)
          { stepped s now with rows := back (some { row with owes := false }) }
          i { row with owes := false } := by
        obtain ⟨sameCountN, readBackN⟩ :=
          laws.rows.2.1 (stepped s now).rows i row back nextMut { row with owes := false }
        refine { clock := rfl, owed := rfl, owed_start := rfl, owed_len := rfl,
                 key_eq := rfl, turn := rfl, deferred_mask := rfl, deferred_at := rfl,
                 count := sameCountN, other := ?_, at_row := ?_ }
        · intro j dj
          change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some { row with owes := false })) j = _
          rw [readBackN]; simp only [dj, ↓reduceIte]
        · change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some { row with owes := false })) i = _
          rw [readBackN]; simp
      obtain ⟨relP, rowsP, nbP, dueP⟩ := TcpLayerTopRowsInvPlusSteps.lift_update_same
        ⟨rel', rows', nb', due'⟩ nextRows.2 nextSlot updateN rfl
        (fun _ hr0 => rowRecords_of_same_fields hr0 rfl (Nat.le_refl _)
          rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          (fun hss => (hr0.2.1.syn_sent hss).ack_far)
          (fun hss => (hr0.2.1.syn_sent hss).hold_clear)
          rfl rfl (fun old => TcpLayerTopRowReads.finAckOwed_of_same old rfl rfl rfl id)
          rfl rfl rfl (fun o => o.append_quiet (es := []) rfl rfl rfl rfl rfl rfl rfl (by simp) (by simp)) (fun u => u.of_same id rfl rfl rfl rfl rfl) id rfl rfl
          (fun o => TcpLayerTopRowReads.rtoArmed_of_same o rfl rfl rfl rfl rfl rfl (Nat.le_refl _)))
        (ReopenKept.of_same rfl rfl)
      have hPlanRun : plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row s.key s.built (effNow s now) =
            ok (0#u8, { row with owes := false }, s.built) :=
        TcpLayerTopTimersProgress.plan_row_nothing_spec mem row s.key s.built (effNow s now) hSynFalse hp
      have afterEq : ({ stepped s now with rows := back (some { row with owes := false }) } : Tcp M Bf Rn Rw Ow) =
          { s with rows := back (some { row with owes := false }), clock := effNow s now } := by
        unfold stepped effNow; split <;> rfl
      have plus' : TcpTopInvPlus mem laws config key
          { s with rows := back (some { row with owes := false }), clock := effNow s now } (l ++ es) h := by
        rw [← afterEq]
        exact ⟨relP.kept, relP.clock_inv, relP.host_queue, ⟨cs, nextReads, rowsP, nbP, dueP⟩, relP.no_wire_close, relP.open_first⟩
      exact ⟨0#u8, { row with owes := false }, s.built, none,
        { s with rows := back (some { row with owes := false }), clock := effNow s now }, es,
        hPlanRun, Or.inl rfl, fun _ => ⟨rfl, rfl, rfl⟩,
        fun h1 => ((by decide : (0#u8 : U8) ≠ 1#u8) h1).elim,
        offer_tail_plan_row_none_local now owes noReset hPlanRun, plus', atClock, timely⟩
    | Held =>
      left
      have four := plan_held_four_tuple_local row hp
      have hPrevFloor : row.timers.persist ≠ seq.FAR →
          ∃ armedAt, armedAt ≤ (effNow (stepped s now) now).val ∧
            min (armedAt + 1) seq.FAR.val ≤ row.timers.persist.val := by
        intro hfin
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, bounds⟩ := inv.slot_wf
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          inc, last, matched, _⟩ := bounds four
        obtain ⟨at_, before, fl⟩ := inv.persist_floor inc
          ⟨TcpLayerTopTimersTickCalmIdle.ne_closed_of_ft four, last, matched⟩ hfin
        exact ⟨at_, before.trans (by rw [clockSettled, nextClock]; exact rowNowLe), fl⟩
      have hRtoPos : 1 ≤ row.rtt.rto.val := by
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, bounds⟩ := inv.slot_wf
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hlo, _⟩ := bounds four
        omega
      obtain ⟨persist, wake, hHold, hSettled, hFloor, hArmed, _, _, hWake, hRmi⟩ :=
        TcpLayerTopTimersProgress.offer_tail_held_timers_spec mem (stepped s now) i now row row back false
          owes noReset hSynFalse rfl hp hPrevFloor hRtoPos
      rw [clockSettled] at hHold hFloor hArmed hWake
      let nextRow : conn.Conn Bf Rn :=
        { row with owes := false, incarnation.timers := { row.timers with persist := persist, wake := wake } }
      let after : Tcp M Bf Rn Rw Ow :=
        { s with rows := back (some nextRow), clock := effNow s now }
      have hPlanRun : plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row s.key s.built (effNow s now) =
            ok (0#u8, nextRow, s.built) := by
        unfold plan_row
        rw [hSynFalse, bind_ok, ite_eq_right (by decide), bind_ok,
          show output.Conn.plan _ _ _ _ row = ok .Held from hp, bind_ok]
        rw [nextClock] at hHold
        exact hHold.symm ▸ by simp [nextRow, bind_ok]
      have hTail : TcpLayerTopTimersProgress.offerTail mem s i now row back = ok (none, after) :=
        offer_tail_plan_row_none_local now owes noReset hPlanRun
      obtain ⟨sameCount, readBack⟩ := laws.rows.2.1 (stepped s now).rows i row back nextMut nextRow
      have update : TcpLayerTopTimersTickFrame.SlotUpdate mem (stepped s now) after i nextRow := by
        refine { clock := nextClock.symm, owed := ?_, owed_start := ?_, owed_len := ?_,
                 key_eq := ?_, turn := ?_, deferred_mask := ?_, deferred_at := ?_,
                 count := sameCount, other := ?_, at_row := ?_ }
        all_goals first
          | intro j dj
            change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some nextRow)) j = _
            rw [readBack]; simp only [dj, ↓reduceIte]
          | change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some nextRow)) i = _
            rw [readBack]; simp
          | unfold after stepped; split <;> rfl
      have hro : (stepped s now).reports_owed = true → after.reports_owed = true := by
        unfold after stepped; split <;> exact id
      have hao : (stepped s now).advice_owed = true → after.advice_owed = true := by
        unfold after stepped; split <;> exact id
      have H_held :=
        TcpLayerTopTimersTickFrame.rel_of_slot_update_with_records nextRel nextReads nextRows.1
          nextNotBefore nextDue nextSlot update hro hao rfl rfl rfl rfl rfl rfl rfl rfl
          (fun _ matched => hRmi (bufLaw laws) (runsLaw laws) matched)
          (fun invariant =>
            TcpLayerTopTimersTickFrame.slotInv_host
              (TcpLayerTopTimersOfferRow.slotInv_held mem nextRows.1 invariant nextSlot noReset hp
                hSettled hFloor hArmed hWake
                (fun _ matched => hRmi (bufLaw laws) (runsLaw laws) matched)
                (by rw [nextClock]; exact inputs.rto))
              update.clock hro hao)
      obtain ⟨relP, rowsP, nbP, dueP⟩ := TcpLayerTopRowsInvPlusSteps.lift_update_same
        H_held nextRows.2 nextSlot update rfl
        (fun _ hr0 => rowRecords_of_same_fields hr0 rfl (Nat.le_refl _)
          rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          (fun hss => (hr0.2.1.syn_sent hss).ack_far)
          (fun hss => (hr0.2.1.syn_sent hss).hold_clear)
          rfl rfl (fun old => TcpLayerTopRowReads.finAckOwed_of_same old rfl rfl rfl id)
          rfl rfl rfl (fun o => o.append_quiet (es := []) rfl rfl rfl rfl rfl rfl rfl (by simp) (by simp)) (fun u => u.of_same id rfl rfl rfl rfl rfl) id rfl rfl
          (fun o => TcpLayerTopRowReads.rtoArmed_of_same o rfl rfl rfl rfl rfl rfl (Nat.le_refl _)))
        (ReopenKept.of_same rfl rfl)
      have plus' : TcpTopInvPlus mem laws config key after (l ++ es) h :=
        ⟨relP.kept, relP.clock_inv, relP.host_queue, ⟨cs, nextReads, rowsP, nbP, dueP⟩, relP.no_wire_close, relP.open_first⟩
      exact ⟨0#u8, nextRow, s.built, none, after, es, hPlanRun, Or.inl rfl,
        fun _ => ⟨rfl, rfl, rfl⟩, fun h1 => ((by decide : (0#u8 : U8) ≠ 1#u8) h1).elim,
        hTail, plus', atClock, timely⟩
    | Segment plan =>
      have four := TcpLayerTopTimersOfferRow.plan_segment_four_tuple
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row plan hp
      obtain ⟨hRing, hEarly, hShift, hWnd, hMss, hCold, hTx⟩ := build_inputs_of_slotInv_local inv four
      have hCongMss : row.incarnation.congestion.mss.val ≤ 65535 := by
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, bounds⟩ := inv.slot_wf
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcw, _⟩ := bounds four
        exact hcw.1
      have hGuard :
          (∃ cc : conn.Cc,
            let row2 : conn.Conn Bf Rn := { row with incarnation.cc := cc }
            (cc.cubic.epoch_active = true → cc.cubic = row.cc.cubic) ∧
            ((¬ plan.text > 0#u64 ∧ row = row2) ∨
              (plan.text > 0#u64 ∧ ∃ idle rto : U64,
                seq.sub0 (effNow s now) row.incarnation.last_send = ok idle ∧
                conn.Conn.rto_ms mem.coreconvertAsRefSelf_BufferSliceU8Inst
                  mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
                  mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok rto ∧
                ((¬ idle > rto ∧ row = row2) ∨
                  (idle > rto ∧ output.Conn.restart_after_idle mem.coreconvertAsRefSelf_BufferSliceU8Inst
                    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
                    mem.coreconvertAsMutSelf_RunsSliceRunInst row (effNow s now) = ok (false, row2)))))) ∨
          (∃ restarted : conn.Conn Bf Rn,
            plan.text > 0#u64 ∧
            output.Conn.restart_after_idle mem.coreconvertAsRefSelf_BufferSliceU8Inst
              mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
              mem.coreconvertAsMutSelf_RunsSliceRunInst row (effNow s now) = ok (true, restarted) ∧
            plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
              mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
              mem.coreconvertAsMutSelf_RunsSliceRunInst row s.key s.built (effNow s now) =
                ok (PLAN_AGAIN, restarted, s.built) ∧
            restarted.incarnation.congestion.cwnd.val = initialWindow restarted.incarnation.congestion.mss.val ∧
            restarted.incarnation.congestion.mss = row.incarnation.congestion.mss ∧
            restarted.owes = true ∧ restarted.reset = .None) := by
        by_cases hPos : plan.text > 0#u64
        · obtain ⟨idle, hidle, _⟩ := TcpLayerTopTimersPlan.sub0_exists (effNow s now) row.incarnation.last_send
          obtain ⟨rto, hrto, _⟩ := TcpLayerTopTimersTickRow.conn_rto_ms_spec
            mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row
          by_cases hgt : idle > rto
          · obtain ⟨reduced, row2, hRest, hFalse, hTrue, _⟩ :=
              restart_after_idle_total_local row (effNow s now) hCongMss
            cases reduced with
            | false =>
              obtain ⟨cc, rfl, epoch⟩ := hFalse rfl
              exact Or.inl ⟨cc, epoch, Or.inr ⟨hPos, idle, rto, hidle, hrto, Or.inr ⟨hgt, hRest⟩⟩⟩
            | true =>
              obtain ⟨hcw, hme, how, hrs⟩ := hTrue rfl
              have hPlanAgain : plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
                  mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
                  mem.coreconvertAsMutSelf_RunsSliceRunInst row s.key s.built (effNow s now) =
                    ok (PLAN_AGAIN, row2, s.built) := by
                unfold plan_row
                simp only [hSynFalse, bind_ok, Bool.false_eq_true, ↓reduceIte]
                rw [show output.Conn.plan _ _ _ _ row = ok (.Segment plan) from hp, bind_ok]
                simp only [hPos, ↓reduceIte, hidle, hrto, hgt, hRest, bind_ok, uncurry_apply_pair]
              exact Or.inr ⟨row2, hPos, hRest, hPlanAgain, hcw, hme, by rwa [owes] at how, by rwa [noReset] at hrs⟩
          · exact Or.inl ⟨row.incarnation.cc, fun _ => rfl, Or.inr ⟨hPos, idle, rto, hidle, hrto, Or.inl ⟨hgt, rfl⟩⟩⟩
        · exact Or.inl ⟨row.incarnation.cc, fun _ => rfl, Or.inl ⟨hPos, rfl⟩⟩
      rcases hGuard with ⟨cc, epoch, hCont⟩ | ⟨restarted, hPos, hRest, hPlanAgain, hcw, hme, how2, hrs2⟩
      · left
        let row2 : conn.Conn Bf Rn := { row with incarnation.cc := cc }
        have hBuildPlan : ∃ ob, output.Conn.build mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst { row2 with now := effNow s now } plan = ok ob := by
          refine TcpLayerTopTimersOfferRow.build_total mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst (bufLaw laws) (runsLaw laws)
            { row2 with now := effNow s now } plan hRing hEarly hShift hWnd ?_
          intro hnoSyn
          by_cases hss : row.state = .SynSent
          · exact (TcpLayerTopTimersOfferRow.plan_segment_synSent_syn
              mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
              mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
              row plan hss hp hnoSyn).elim
          · exact hMss hss
        have finishNowBump :
            (∀ ob, output.Conn.build mem.coreconvertAsRefSelf_BufferSliceU8Inst
                mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
                mem.coreconvertAsMutSelf_RunsSliceRunInst { row2 with now := effNow s now } plan = ok ob →
              match ob with
              | none => plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
                  mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
                  mem.coreconvertAsMutSelf_RunsSliceRunInst row s.key s.built (effNow s now) =
                    ok (0#u8, { row2 with now := effNow s now }, s.built)
              | some b => plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
                  mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
                  mem.coreconvertAsMutSelf_RunsSliceRunInst row s.key s.built (effNow s now) =
                    ok (1#u8, { row2 with now := effNow s now }, b)) →
            ∃ flags selected nextBuilt length after events,
              plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
                mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
                mem.coreconvertAsMutSelf_RunsSliceRunInst row s.key s.built (effNow s now) =
                  ok (flags, selected, nextBuilt) ∧
              (flags = 0#u8 ∨ flags = 1#u8) ∧
              (flags = 0#u8 → nextBuilt = s.built ∧ length = none ∧
                after = { s with rows := back (some selected), clock := effNow s now }) ∧
              (flags = 1#u8 → ∃ len, output.Built.length nextBuilt = ok len ∧ length = some len ∧
                after = { s with rows := back (some selected), prepared := .Row i, built := nextBuilt, clock := effNow s now }) ∧
              TcpLayerTopTimersProgress.offerTail mem s i now row back = ok (length, after) ∧
              TcpTopInvPlus mem laws config key after (l ++ events) h ∧
              r.At (r.clock l now) events ∧
              OnTime r l events (r.clock l now) (r.clock l now) := by
          intro hPlanBranch
          obtain ⟨ob, hob⟩ := hBuildPlan
          let nextRow : conn.Conn Bf Rn := { row2 with now := effNow s now }
          obtain ⟨sameCount, readBack⟩ := laws.rows.2.1 (stepped s now).rows i row back nextMut nextRow
          obtain ⟨sameCountCC, readBackCC⟩ := laws.rows.2.1 (stepped s now).rows i row back nextMut row2
          let sCC : Tcp M Bf Rn Rw Ow := { stepped s now with rows := back (some row2) }
          have updCC : TcpLayerTopTimersTickFrame.SlotUpdate mem (stepped s now) sCC i row2 := by
            refine { clock := rfl, owed := rfl, owed_start := rfl, owed_len := rfl,
                     key_eq := rfl, turn := rfl, deferred_mask := rfl, deferred_at := rfl,
                     count := sameCountCC, other := ?_, at_row := ?_ }
            · intro j dj
              change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some row2)) j = _
              rw [readBackCC]; simp only [dj, ↓reduceIte]
            · change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some row2)) i = _
              rw [readBackCC]; simp
          have H_cc :=
            TcpLayerTopTimersTickFrame.rel_of_slot_update_with_records nextRel nextReads nextRows.1
              nextNotBefore nextDue nextSlot updCC id id rfl rfl rfl rfl rfl rfl rfl rfl
              (fun _ matched => rmi_update_cc_local matched cc epoch)
              (fun invariant => slotInv_update_cc_local invariant cc epoch)
          obtain ⟨relCC, rowsCC, nbCC, dueCC⟩ := TcpLayerTopRowsInvPlusSteps.lift_update_same
            H_cc nextRows.2 nextSlot updCC rfl
            (fun _ hr0 => rowRecords_of_same_fields hr0 rfl (Nat.le_refl _)
              rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
              (fun hss => (hr0.2.1.syn_sent hss).ack_far)
              (fun hss => (hr0.2.1.syn_sent hss).hold_clear)
              rfl rfl (fun old => TcpLayerTopRowReads.finAckOwed_of_same old rfl rfl rfl id)
              rfl rfl rfl (fun o => o.append_quiet (es := []) rfl rfl rfl rfl rfl rfl rfl (by simp) (by simp)) (fun u => u.of_same id rfl rfl rfl rfl rfl) id rfl rfl
              (fun o => TcpLayerTopRowReads.rtoArmed_of_same o rfl rfl rfl rfl rfl rfl (Nat.le_refl _)))
            (ReopenKept.of_same rfl rfl)
          obtain ⟨cntN, hCntN, hLtN, _⟩ := nextSlot
          have slotCC : SlotSome mem sCC i row2 :=
            ⟨cntN, sameCountCC.trans hCntN, hLtN, updCC.at_row⟩
          cases ob with
          | none =>
            let after : Tcp M Bf Rn Rw Ow := { s with rows := back (some nextRow), clock := effNow s now }
            have update : TcpLayerTopTimersTickFrame.SlotUpdate mem sCC after i nextRow := by
              refine { clock := nextClock.symm, owed := ?_, owed_start := ?_, owed_len := ?_,
                       key_eq := ?_, turn := ?_, deferred_mask := ?_, deferred_at := ?_,
                       count := sameCount.trans sameCountCC.symm, other := ?_, at_row := ?_ }
              all_goals first
                | intro j dj
                  change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some nextRow)) j =
                    mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some row2)) j
                  rw [readBack, readBackCC]; simp only [dj, ↓reduceIte]
                | change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some nextRow)) i = _
                  rw [readBack]; simp
                | unfold after sCC stepped; split <;> rfl
            have keptPlus := rel_row_now_bump_plus relCC nextReads rowsCC nbCC dueCC slotCC update
              (by unfold after sCC stepped; split <;> exact id) (by unfold after sCC stepped; split <;> exact id)
              rowNowLe (by rw [show sCC.clock = (stepped s now).clock from rfl, nextClock])
            exact ⟨0#u8, nextRow, s.built, none, after, es, hPlanBranch none hob, Or.inl rfl,
              fun _ => ⟨rfl, rfl, rfl⟩, fun h1 => ((by decide : (0#u8 : U8) ≠ 1#u8) h1).elim,
              offer_tail_plan_row_none_local now owes noReset (hPlanBranch none hob), keptPlus, atClock, timely⟩
          | some built =>
            obtain ⟨len, hlen⟩ := TcpLayerTopTimersOfferRow.built_length_total
              mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
              mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
              nextRow plan built hCold hTx hob
            let after : Tcp M Bf Rn Rw Ow :=
              { s with rows := back (some nextRow), prepared := .Row i, built := built, clock := effNow s now }
            have update : TcpLayerTopTimersTickFrame.SlotUpdate mem sCC after i nextRow := by
              refine { clock := nextClock.symm, owed := ?_, owed_start := ?_, owed_len := ?_,
                       key_eq := ?_, turn := ?_, deferred_mask := ?_, deferred_at := ?_,
                       count := sameCount.trans sameCountCC.symm, other := ?_, at_row := ?_ }
              all_goals first
                | intro j dj
                  change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some nextRow)) j =
                    mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some row2)) j
                  rw [readBack, readBackCC]; simp only [dj, ↓reduceIte]
                | change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some nextRow)) i = _
                  rw [readBack]; simp
                | unfold after sCC stepped; split <;> rfl
            have keptPlus := rel_row_now_bump_plus relCC nextReads rowsCC nbCC dueCC slotCC update
              (by unfold after sCC stepped; split <;> exact id) (by unfold after sCC stepped; split <;> exact id)
              rowNowLe (by rw [show sCC.clock = (stepped s now).clock from rfl, nextClock])
            exact ⟨1#u8, nextRow, built, some len, after, es, hPlanBranch (some built) hob, Or.inr rfl,
              fun h0 => ((by decide : (1#u8 : U8) ≠ 0#u8) h0).elim,
              fun _ => ⟨len, hlen, rfl, rfl⟩,
              offer_tail_plan_row_some_local now owes noReset (hPlanBranch (some built) hob) hlen, keptPlus, atClock, timely⟩
        by_cases hEarlier : plan.seq < row2.send.max
        · by_cases hOcc : ((plan.text > 0#u64) || ((plan.flags &&& (arrive.SYN ||| arrive.FIN)) != 0#u8)) = true
          · obtain ⟨allow, checked, hCheck, _, hAllowed⟩ :=
              TcpLayerTopTimersTickRow.check_retrans_r1_r2_spec
                mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
                mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
                row2 (effNow s now)
            cases allow with
            | true =>
              have hEqRow : checked = row2 := (hAllowed rfl).1
              subst checked
              apply finishNowBump
              intro ob hob
              cases ob <;> (
                unfold plan_row
                simp only [hSynFalse, bind_ok, Bool.false_eq_true, ↓reduceIte]
                rw [show output.Conn.plan _ _ _ _ row = ok (.Segment plan) from hp, bind_ok]
                rcases hCont with ⟨hnt, hreq⟩ | ⟨ht, idle, rto, hidle, hrto, hbr⟩
                · have hrow2 : row2 = row := hreq.symm
                  rw [hrow2] at hEarlier hCheck hob ⊢
                  simp only [hnt, ↓reduceIte, hEarlier, lift, bind_ok, hOcc, hCheck,
                    uncurry_apply_pair, clockUpd, hob, ite_self]
                · rcases hbr with ⟨hngt, hreq⟩ | ⟨hgt, hrest⟩
                  · have hrow2 : row2 = row := hreq.symm
                    rw [hrow2] at hEarlier hCheck hob ⊢
                    simp only [ht, ↓reduceIte, hidle, hrto, hngt, hEarlier, lift, bind_ok, hOcc, hCheck,
                      uncurry_apply_pair, clockUpd, hob, ite_self]
                  · dsimp only [row2] at hEarlier hCheck hob ⊢
                    simp only [ht, ↓reduceIte, hidle, hrto, hgt, hrest, bind_ok, uncurry_apply_pair,
                      Bool.false_eq_true, hEarlier, lift, hOcc, hCheck, clockUpd, hob, ite_self])
            | false =>
              obtain ⟨wake, whenReached, whenNotReached, hDeniedPlan⟩ :=
                TcpLayerTopTimersEmitRow.plan_row_denied_shape
                  mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
                  mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
                  row row row2 checked s.key s.built (effNow s now) false plan
                  hSynFalse rfl hp hCont hEarlier hOcc hCheck
              let reached : Prop := row2.timers.persist.val ≤ (effNow s now).val ∧ row2.timers.persist.val < seq.FAR.val
              let current : conn.Conn Bf Rn :=
                { row2 with
                  incarnation.resend := .No,
                  incarnation.timers := { row2.timers with
                    persist := if reached then seq.FAR else row2.timers.persist,
                    wake := wake } }
              obtain ⟨ackOpt, hAckRun, hAckSome⟩ := TcpLayerTopTimersPlan.plan_ack_total
                mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
                mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst current
              have hClkEq : (if effNow s now > current.now then effNow s now else current.now) = effNow s now := by
                have hcur : current.now = row.now := rfl
                rw [hcur]
                split
                · rfl
                · rename_i hng; have : ¬ row.now.val < (effNow s now).val := hng
                  exact UScalar.eq_of_val_eq (by omega)
              cases ackOpt with
              | none =>
                have hPlanRun : plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
                    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
                    mem.coreconvertAsMutSelf_RunsSliceRunInst row s.key s.built (effNow s now) =
                      ok (0#u8, { current with owes := false }, s.built) := by
                  rw [hDeniedPlan, hAckRun, bind_ok]
                have hNoAckOwed : row2.state ≠ .Closed → row2.state ≠ .Listen → row2.state ≠ .SynSent →
                    row2.ack_owed = false := by
                  intro h1 h2 h3
                  cases ha : row2.ack_owed with
                  | false => rfl
                  | true =>
                    obtain ⟨p', hp'⟩ := hAckSome ha h1 h2 h3
                    cases hp'
                have hUnaLtMax : row2.send.una.val < row2.send.max.val := by
                  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, bounds⟩ := inv.slot_wf
                  obtain ⟨_, hIU, hUN, hNM, _⟩ := bounds four
                  have hle := TcpLayerTopTimersOfferRow.plan_segment_occupies_una_le
                    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
                    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
                    (runsLaw laws) row plan hIU hUN hNM hp hOcc
                  have hlt : plan.seq.val < row.incarnation.send.max.val := hEarlier
                  change row.incarnation.send.una.val < row.incarnation.send.max.val
                  omega
                let nextRow : conn.Conn Bf Rn := { current with owes := false }
                let after : Tcp M Bf Rn Rw Ow :=
                  { s with rows := back (some nextRow), clock := effNow s now }
                obtain ⟨sameCount, readBack⟩ := laws.rows.2.1 (stepped s now).rows i row back nextMut nextRow
                have update : TcpLayerTopTimersTickFrame.SlotUpdate mem (stepped s now) after i nextRow := by
                  refine { clock := nextClock.symm, owed := ?_, owed_start := ?_, owed_len := ?_,
                           key_eq := ?_, turn := ?_, deferred_mask := ?_, deferred_at := ?_,
                           count := sameCount, other := ?_, at_row := ?_ }
                  all_goals first
                    | intro j dj
                      change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some nextRow)) j = _
                      rw [readBack]; simp only [dj, ↓reduceIte]
                    | change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some nextRow)) i = _
                      rw [readBack]; simp
                    | unfold after stepped; split <;> rfl
                have hro : (stepped s now).reports_owed = true → after.reports_owed = true := by
                  unfold after stepped; split <;> exact id
                have hao : (stepped s now).advice_owed = true → after.advice_owed = true := by
                  unfold after stepped; split <;> exact id
                have hRmiNoAck : ∀ inc, RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ es) (slotRecordId i row) row inc →
                    RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ es) (slotRecordId i row) nextRow inc :=
                  fun _ matched => (rmi_denied_shape_update_local (rmi_update_cc_local matched cc epoch)
                    (if reached then seq.FAR else row2.timers.persist) wake (effNow s now) rowNowLe).1
                have hRmiNoAck2 : ∀ inc, RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ es) (slotRecordId i row2) row2 inc →
                    RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ es) (slotRecordId i row2) nextRow inc :=
                  fun _ matched => (rmi_denied_shape_update_local matched
                    (if reached then seq.FAR else row2.timers.persist) wake (effNow s now) rowNowLe).1
                have H_den :=
                  TcpLayerTopTimersTickFrame.rel_of_slot_update_with_records nextRel nextReads nextRows.1
                    nextNotBefore nextDue nextSlot update hro hao rfl rfl rfl rfl rfl rfl rfl rfl hRmiNoAck
                    (fun invariant => by
                      have invEq : TcpLayerTopTimersTickSlot.SlotInv laws config key cs (l ++ es) (effNow s now)
                          (stepped s now).reports_owed (stepped s now).advice_owed i row2 := by
                        rw [nextClock] at invariant
                        exact slotInv_update_cc_local invariant cc epoch
                      exact TcpLayerTopTimersTickFrame.slotInv_host
                        (TcpLayerTopTimersOfferRow.slotInv_denied_no_ack mem nextReads invEq noReset four hUnaLtMax
                          hNoAckOwed whenReached whenNotReached hRmiNoAck2
                          inputs.rto (fun _ last syn => ((nextRows.reads nextSlot last).syn_sent syn).hold_clear)
                          (fun _ last => (nextRows.reads nextSlot last).synack_ack))
                        rfl hro hao)
                obtain ⟨relP, rowsP, nbP, dueP⟩ := TcpLayerTopRowsInvPlusSteps.lift_update_same
                  H_den nextRows.2 nextSlot update rfl
                  (fun _ hr0 => rowRecords_of_same_fields hr0 rfl (Nat.le_refl _)
                    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
                    (fun hss => (hr0.2.1.syn_sent hss).ack_far)
                    (fun hss => (hr0.2.1.syn_sent hss).hold_clear)
                    rfl rfl (fun old => TcpLayerTopRowReads.finAckOwed_of_same old rfl rfl rfl id)
                    rfl rfl rfl (fun o => o.append_quiet (es := []) rfl rfl rfl rfl rfl rfl rfl (by simp) (by simp)) (fun u => u.of_same id rfl rfl rfl rfl rfl) id rfl rfl
                    (fun o => TcpLayerTopRowReads.rtoArmed_of_same o rfl rfl rfl rfl rfl rfl (Nat.le_refl _)))
                  (ReopenKept.of_same rfl rfl)
                have plus' : TcpTopInvPlus mem laws config key after (l ++ es) h :=
                  ⟨relP.kept, relP.clock_inv, relP.host_queue, ⟨cs, nextReads, rowsP, nbP, dueP⟩, relP.no_wire_close, relP.open_first⟩
                exact ⟨0#u8, nextRow, s.built, none, after, es, hPlanRun, Or.inl rfl,
                  fun _ => ⟨rfl, rfl, rfl⟩, fun h1 => ((by decide : (0#u8 : U8) ≠ 1#u8) h1).elim,
                  offer_tail_plan_row_none_local now owes noReset hPlanRun, plus', atClock, timely⟩
              | some ack =>
                let nextRow : conn.Conn Bf Rn := { current with now := effNow s now }
                have hNotSyn : row.state ≠ .SynSent := by
                  intro hss
                  unfold output.Conn.plan_ack at hAckRun
                  simp only [current, row2, hss, bind_ok, not_true_eq_false, decide_false,
                    Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hAckRun
                  cases ok_inj hAckRun
                obtain ⟨ob, hob⟩ := TcpLayerTopTimersOfferRow.build_total
                  mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
                  mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
                  (bufLaw laws) (runsLaw laws) nextRow ack hRing hEarly hShift hWnd (fun _ => hMss hNotSyn)
                have hRmiAck : ∀ inc, RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ es) (slotRecordId i row) row inc →
                    RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ es) (slotRecordId i row) nextRow inc :=
                  fun _ matched => (rmi_denied_shape_update_local (rmi_update_cc_local matched cc epoch)
                    (if reached then seq.FAR else row2.timers.persist) wake (effNow s now) rowNowLe).2
                obtain ⟨sameCount, readBack⟩ := laws.rows.2.1 (stepped s now).rows i row back nextMut nextRow
                cases ob with
                | none =>
                  have hPlanRun : plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
                      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
                      mem.coreconvertAsMutSelf_RunsSliceRunInst row s.key s.built (effNow s now) =
                        ok (0#u8, nextRow, s.built) := by
                    rw [hDeniedPlan, hAckRun, bind_ok]
                    dsimp only
                    rw [hClkEq, hob, bind_ok]
                  let after : Tcp M Bf Rn Rw Ow :=
                    { s with rows := back (some nextRow), clock := effNow s now }
                  have update : TcpLayerTopTimersTickFrame.SlotUpdate mem (stepped s now) after i nextRow := by
                    refine { clock := nextClock.symm, owed := ?_, owed_start := ?_, owed_len := ?_,
                             key_eq := ?_, turn := ?_, deferred_mask := ?_, deferred_at := ?_,
                             count := sameCount, other := ?_, at_row := ?_ }
                    all_goals first
                      | intro j dj
                        change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some nextRow)) j = _
                        rw [readBack]; simp only [dj, ↓reduceIte]
                      | change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some nextRow)) i = _
                        rw [readBack]; simp
                      | unfold after stepped; split <;> rfl
                  have hro : (stepped s now).reports_owed = true → after.reports_owed = true := by
                    unfold after stepped; split <;> exact id
                  have hao : (stepped s now).advice_owed = true → after.advice_owed = true := by
                    unfold after stepped; split <;> exact id
                  have H_den :=
                    TcpLayerTopTimersTickFrame.rel_of_slot_update_with_records nextRel nextReads nextRows.1
                      nextNotBefore nextDue nextSlot update hro hao rfl rfl rfl rfl rfl rfl rfl rfl hRmiAck
                      (fun invariant => by
                        have tr := TcpLayerTopTimersProgress.slotInv_denied_ack_selected mem
                          (slotInv_update_cc_local invariant cc epoch) owes four
                          (effNow s now) wake (by rw [nextClock]) whenReached whenNotReached
                        dsimp only at tr; rw [hClkEq] at tr
                        exact TcpLayerTopTimersTickFrame.slotInv_host tr rfl hro hao)
                  obtain ⟨relP, rowsP, nbP, dueP⟩ := TcpLayerTopRowsInvPlusSteps.lift_update_same
                    H_den nextRows.2 nextSlot update rfl
                    (fun _ hr0 => rowRecords_of_same_fields hr0 rfl rowNowLe
                      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
                      (fun hss => (hNotSyn hss).elim)
                      (fun hss => (hNotSyn hss).elim)
                      rfl rfl (fun old => TcpLayerTopRowReads.finAckOwed_of_same old rfl rfl rfl id)
                      rfl rfl rfl (fun o => o.append_quiet (es := []) rfl rfl rfl rfl rfl rfl rfl (by simp) (by simp)) (fun u => u.of_same id rfl rfl rfl rfl rfl) id rfl rfl
                      (fun o => TcpLayerTopRowReads.rtoArmed_of_same o rfl rfl rfl rfl rfl rfl rowNowLe))
                    (ReopenKept.of_same rfl rfl rowNowLe)
                  have plus' : TcpTopInvPlus mem laws config key after (l ++ es) h :=
                    ⟨relP.kept, relP.clock_inv, relP.host_queue, ⟨cs, nextReads, rowsP, nbP, dueP⟩, relP.no_wire_close, relP.open_first⟩
                  exact ⟨0#u8, nextRow, s.built, none, after, es, hPlanRun, Or.inl rfl,
                    fun _ => ⟨rfl, rfl, rfl⟩, fun h1 => ((by decide : (0#u8 : U8) ≠ 1#u8) h1).elim,
                    offer_tail_plan_row_none_local now owes noReset hPlanRun, plus', atClock, timely⟩
                | some built =>
                  obtain ⟨len, hlen⟩ := TcpLayerTopTimersOfferRow.built_length_total
                    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
                    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
                    nextRow ack built hCold hTx hob
                  have hPlanRun : plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
                      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
                      mem.coreconvertAsMutSelf_RunsSliceRunInst row s.key s.built (effNow s now) =
                        ok (1#u8, nextRow, built) := by
                    rw [hDeniedPlan, hAckRun, bind_ok]
                    dsimp only
                    rw [hClkEq, hob, bind_ok]
                  let after : Tcp M Bf Rn Rw Ow :=
                    { s with rows := back (some nextRow), prepared := .Row i, built := built, clock := effNow s now }
                  have update : TcpLayerTopTimersTickFrame.SlotUpdate mem (stepped s now) after i nextRow := by
                    refine { clock := nextClock.symm, owed := ?_, owed_start := ?_, owed_len := ?_,
                             key_eq := ?_, turn := ?_, deferred_mask := ?_, deferred_at := ?_,
                             count := sameCount, other := ?_, at_row := ?_ }
                    all_goals first
                      | intro j dj
                        change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some nextRow)) j = _
                        rw [readBack]; simp only [dj, ↓reduceIte]
                      | change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some nextRow)) i = _
                        rw [readBack]; simp
                      | unfold after stepped; split <;> rfl
                  have hro : (stepped s now).reports_owed = true → after.reports_owed = true := by
                    unfold after stepped; split <;> exact id
                  have hao : (stepped s now).advice_owed = true → after.advice_owed = true := by
                    unfold after stepped; split <;> exact id
                  have H_den :=
                    TcpLayerTopTimersTickFrame.rel_of_slot_update_with_records nextRel nextReads nextRows.1
                      nextNotBefore nextDue nextSlot update hro hao rfl rfl rfl rfl rfl rfl rfl rfl hRmiAck
                      (fun invariant => by
                        have tr := TcpLayerTopTimersProgress.slotInv_denied_ack_selected mem
                          (slotInv_update_cc_local invariant cc epoch) owes four
                          (effNow s now) wake (by rw [nextClock]) whenReached whenNotReached
                        dsimp only at tr; rw [hClkEq] at tr
                        exact TcpLayerTopTimersTickFrame.slotInv_host tr rfl hro hao)
                  obtain ⟨relP, rowsP, nbP, dueP⟩ := TcpLayerTopRowsInvPlusSteps.lift_update_same
                    H_den nextRows.2 nextSlot update rfl
                    (fun _ hr0 => rowRecords_of_same_fields hr0 rfl rowNowLe
                      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
                      (fun hss => (hNotSyn hss).elim)
                      (fun hss => (hNotSyn hss).elim)
                      rfl rfl (fun old => TcpLayerTopRowReads.finAckOwed_of_same old rfl rfl rfl id)
                      rfl rfl rfl (fun o => o.append_quiet (es := []) rfl rfl rfl rfl rfl rfl rfl (by simp) (by simp)) (fun u => u.of_same id rfl rfl rfl rfl rfl) id rfl rfl
                      (fun o => TcpLayerTopRowReads.rtoArmed_of_same o rfl rfl rfl rfl rfl rfl rowNowLe))
                    (ReopenKept.of_same rfl rfl rowNowLe)
                  have plus' : TcpTopInvPlus mem laws config key after (l ++ es) h :=
                    ⟨relP.kept, relP.clock_inv, relP.host_queue, ⟨cs, nextReads, rowsP, nbP, dueP⟩, relP.no_wire_close, relP.open_first⟩
                  exact ⟨1#u8, nextRow, built, some len, after, es, hPlanRun, Or.inr rfl,
                    fun h0 => ((by decide : (1#u8 : U8) ≠ 0#u8) h0).elim,
                    fun _ => ⟨len, hlen, rfl, rfl⟩,
                    offer_tail_plan_row_some_local now owes noReset hPlanRun hlen, plus', atClock, timely⟩
          · have hOccF : ((plan.text > 0#u64) || ((plan.flags &&& (arrive.SYN ||| arrive.FIN)) != 0#u8)) = false :=
              Bool.eq_false_iff.mpr hOcc
            have hTextNotPos : ¬ plan.text > 0#u64 := by
              intro hpos; simp [hpos] at hOccF
            have hFlagsZero : ((plan.flags &&& (arrive.SYN ||| arrive.FIN)) != 0#u8) = false := by
              simpa [hTextNotPos] using hOccF
            apply finishNowBump
            intro ob hob
            cases ob <;> (
              unfold plan_row
              simp only [hSynFalse, bind_ok, Bool.false_eq_true, ↓reduceIte]
              rw [show output.Conn.plan _ _ _ _ row = ok (.Segment plan) from hp, bind_ok]
              rcases hCont with ⟨hnt, hreq⟩ | ⟨ht, _, _, _, _, _⟩
              · have hrow2 : row2 = row := hreq.symm
                rw [hrow2] at hEarlier hob ⊢
                simp only [hnt, ↓reduceIte, hEarlier, lift, bind_ok, hFlagsZero, decide_false,
                  Bool.false_or, Bool.false_eq_true, clockUpd, hob]
              · exact (hTextNotPos ht).elim)
        · apply finishNowBump
          intro ob hob
          cases ob <;> (
            unfold plan_row
            simp only [hSynFalse, bind_ok, Bool.false_eq_true, ↓reduceIte]
            rw [show output.Conn.plan _ _ _ _ row = ok (.Segment plan) from hp, bind_ok]
            rcases hCont with ⟨hnt, hreq⟩ | ⟨ht, idle, rto, hidle, hrto, hbr⟩
            · have hrow2 : row2 = row := hreq.symm
              rw [hrow2] at hEarlier hob ⊢
              simp only [hnt, ↓reduceIte, hEarlier, clockUpd, bind_ok, hob]
            · rcases hbr with ⟨hngt, hreq⟩ | ⟨hgt, hrest⟩
              · have hrow2 : row2 = row := hreq.symm
                rw [hrow2] at hEarlier hob ⊢
                simp only [ht, ↓reduceIte, hidle, hrto, hngt, hEarlier, clockUpd, bind_ok, hob]
              · dsimp only [row2] at hEarlier hob ⊢
                simp only [ht, ↓reduceIte, hidle, hrto, hgt, hrest, bind_ok, uncurry_apply_pair,
                  Bool.false_eq_true, hEarlier, clockUpd, hob])
      · exact Or.inr ⟨plan, restarted, hSynFalse, hp, hPos, hRest, hPlanAgain, hcw, hme, how2, hrs2⟩

/-- Complete `offerTail` `TcpTopInvPlus` discharge across every planner branch. -/
theorem offer_tail_records_plus
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    (now : U64) (rel : TcpTopRel mem laws config key s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rows : RowsInvPlus mem laws config key s cs l)
    (notBefore : NotBeforeInv mem laws s cs l) (due : DueInv mem laws s cs l)
    (slot : SlotSome mem s i row)
    (mutable : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows i = ok (some row, back))
    (idleRestart : IdleRestartReceiptPlus mem laws config key)
    (offerInputs : ∀ {s0 : Tcp M Bf Rn Rw Ow} {l0 : List (CallsEv Msg)} {h0 : List LayerEv}
      (now0 : U64) {j : Usize} {r0 : conn.Conn Bf Rn},
      TcpTopInvPlus mem laws config key s0 l0 h0 →
      SlotSome mem s0 j r0 →
      OfferRowPlusInputs r0 (effNow s0 now0)) :
    let r := tcpHostForm config.receive_bytes key
    ∃ length after events,
      TcpLayerTopTimersProgress.offerTail mem s i now row back = ok (length, after) ∧
      TcpTopInvPlus mem laws config key after (l ++ events) h ∧
      r.At (r.clock l now) events ∧
      OnTime r l events (r.clock l now) (r.clock l now) := by
  intro r
  have H_s : TcpTopInvPlus mem laws config key s l h :=
    ⟨rel.kept, rel.clock_inv, rel.host_queue, ⟨cs, reads, rows, notBefore, due⟩,
      rel.no_wire_close, rel.open_first⟩
  by_cases quiet : row.owes = false ∨ row.reset ≠ .None
  · exact offer_tail_reset_or_quiet_plus now H_s slot mutable quiet
  · have owes : row.owes = true := by
      cases ho : row.owes with
      | true => rfl
      | false => exact (quiet (Or.inl ho)).elim
    have noReset : row.reset = .None := by
      by_contra hne; exact quiet (Or.inr hne)
    rcases offer_tail_single_pass_plus now rel reads rows notBefore due slot mutable owes noReset
        (offerInputs now H_s slot) with
      ⟨_, _, _, length, after, events, _, _, _, _, hTail, hPlus, hAt, hOn⟩ |
      ⟨plan, restarted, hSynFalse, hp, hPos, hRest, hPlanAgain, hCwndInit, hMssEq, hOwes2, hNoReset2⟩
    · exact ⟨length, after, events, hTail, hPlus, hAt, hOn⟩
    · obtain ⟨_, sameRows, nextClock, _, nextRel, nextReads, nextRows0, nextNotBefore, nextDue,
        atClock, timely⟩ :=
        TcpLayerTopTimersReset.step_clock_rel_with_reads now rel reads rows.1 notBefore due
      let es : List (CallsEv Msg) := if now > s.clock then [.clockTick now.val] else []
      have nextRows : RowsInvPlus mem laws config key (stepped s now) cs (l ++ es) :=
        ⟨nextRows0, recordsInv_of_rows rows.2 (by rw [sameRows]) (fun _ => by rw [sameRows])⟩
      have nextSlot : SlotSome mem (stepped s now) i row := by
        unfold SlotSome; rw [sameRows]; exact slot
      have nextMut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut (stepped s now).rows i =
          ok (some row, back) := by rwa [sameRows]
      have clockSettled : effNow (stepped s now) now = (stepped s now).clock := by
        have clockGe : now.val ≤ (stepped s now).clock.val := by
          rw [nextClock, effNow_val]; exact Nat.le_max_left _ _
        unfold effNow; exact ite_eq_right (Nat.not_lt_of_ge clockGe)
      have hEffStep : effNow (stepped s now) now = effNow s now := clockSettled.trans nextClock
      obtain ⟨esIdle, csIdle, hRel2, hReads2, hRows2, hNb2, hDue2, hAtIdle, hOnIdle⟩ :=
        idleRestart now nextRel nextReads nextRows nextNotBefore nextDue nextSlot nextMut
          clockSettled.symm owes noReset hSynFalse hp hPos (by rwa [hEffStep])
      let s2 : Tcp M Bf Rn Rw Ow := { stepped s now with rows := back (some restarted) }
      obtain ⟨sameCountR, readBackR⟩ := laws.rows.2.1 (stepped s now).rows i row back nextMut restarted
      have hRead2 : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s2.rows i = ok (some restarted) := by
        change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some restarted)) i = _
        rw [readBackR]; simp
      obtain ⟨cntN, hCntN, hLtN, _⟩ := nextSlot
      have hSlot2 : SlotSome mem s2 i restarted :=
        ⟨cntN, sameCountR.trans hCntN, hLtN, hRead2⟩
      obtain ⟨_, back2, act2, mut2⟩ := laws.rows.1 s2.rows i
      rw [hRead2] at act2; obtain rfl := ok_inj act2
      have hEff2 : effNow s2 now = effNow s now := by
        change effNow { stepped s now with rows := back (some restarted) } now = _
        unfold effNow; exact hEffStep
      have hEffClk : (effNow s now).val = r.clock l now :=
        TcpLayerTopTimersReset.effNow_eq_clock now rel.clock_inv
      have hClk2 : r.clock ((l ++ es) ++ esIdle) now = r.clock l now := by
        have hlt := TcpLayerTopTimersReset.effNow_eq_clock now hRel2.clock_inv
        rw [← hlt, hEff2, hEffClk]
      have H_s2 : TcpTopInvPlus mem laws config key s2 ((l ++ es) ++ esIdle) h :=
        ⟨hRel2.kept, hRel2.clock_inv, hRel2.host_queue, ⟨csIdle, hReads2, hRows2, hNb2, hDue2⟩,
          hRel2.no_wire_close, hRel2.open_first⟩
      rcases offer_tail_single_pass_plus now hRel2 hReads2 hRows2 hNb2 hDue2 hSlot2 mut2 hOwes2 hNoReset2
          (offerInputs now H_s2 hSlot2) with
        ⟨_, selected2, nextBuilt2, _, after2, events2, hPlan2, hF01, hF0, hF1, _, hPlusF, hAtF, hOnF⟩ |
        ⟨_, _, _, _, _, hRest2, _, _, _, _, _⟩
      · have hS2Key : s2.key = s.key := by unfold s2 stepped; split <;> rfl
        have hS2Built : s2.built = s.built := by unfold s2 stepped; split <;> rfl
        rw [hEff2, hS2Key, hS2Built] at hPlan2
        rw [hClk2] at hAtF hOnF
        obtain ⟨sameCount1, readBack1⟩ := laws.rows.2.1 s.rows i row back mutable selected2
        obtain ⟨sameCount2, readBack2⟩ := laws.rows.2.1 s2.rows i restarted back2 mut2 selected2
        have hObsRows : ∀ (prep : Prepared) (blt : output.Built),
            TcpLayerTopDataGeneralDefs.TcpObsEq mem
              { s with rows := back (some selected2), prepared := prep, built := blt, clock := effNow s now }
              { s2 with rows := back2 (some selected2), prepared := prep, built := blt, clock := effNow s2 now } := by
          intro prep blt
          refine ⟨?_, ?_, fun j => ?_⟩
          · rw [hEff2]; unfold s2 stepped; split <;> rfl
          · rw [sameCount1, sameCount2, sameCountR, sameRows]
          · change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some selected2)) j =
              mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back2 (some selected2)) j
            rw [readBack1, readBack2]
            by_cases hj : j = i
            · simp [hj]
            · simp only [hj, ↓reduceIte]
              change _ = mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some restarted)) j
              rw [readBackR]; simp only [hj, ↓reduceIte, sameRows]
        have hEventsAt : r.At (r.clock l now) (es ++ esIdle ++ events2) := by
          intro e hmem t ht
          rcases List.mem_append.mp hmem with h12 | h3
          · rcases List.mem_append.mp h12 with h1 | h2
            · exact atClock e h1 t ht
            · rw [← hEffClk, ← hEffStep]; exact hAtIdle e h2 t ht
          · exact hAtF e h3 t ht
        have hEventsOn : OnTime r l (es ++ esIdle ++ events2) (r.clock l now) (r.clock l now) := by
          intro hrec
          have h1 := timely hrec
          have h2 := hOnIdle (by rwa [hEffStep, hEffClk])
          have h3 := hOnF (by simpa only [List.append_assoc, hEffStep, hEffClk] using h2)
          simpa only [List.append_assoc] using h3
        rcases hF01 with rfl | rfl
        · obtain ⟨hBuiltEq, rfl, hAfter2Eq⟩ := hF0 rfl
          rw [hS2Built] at hBuiltEq
          subst hBuiltEq
          let afterFinal : Tcp M Bf Rn Rw Ow :=
            { s with rows := back (some selected2), clock := effNow s now }
          have hObs : TcpLayerTopDataGeneralDefs.TcpObsEq mem afterFinal after2 := by
            rw [hAfter2Eq]
            have h1 := hObsRows s.prepared s.built
            refine ⟨?_, h1.2.1, h1.2.2⟩
            change { s with rows := back2 (some selected2), clock := effNow s now } =
              { s2 with rows := back2 (some selected2), clock := effNow s2 now }
            rw [hEff2]; unfold s2 stepped; split <;> rfl
          have hPlusFinal := tcpTopInvPlus_of_obsEq hObs hPlusF
          exact ⟨none, afterFinal, es ++ esIdle ++ events2,
            offer_tail_plan_row_replan_none_local now owes noReset hPlanAgain hPlan2,
            by simpa only [List.append_assoc] using hPlusFinal, hEventsAt, hEventsOn⟩
        · obtain ⟨len, hlen, rfl, hAfter2Eq⟩ := hF1 rfl
          let afterFinal : Tcp M Bf Rn Rw Ow :=
            { s with rows := back (some selected2), prepared := .Row i, built := nextBuilt2, clock := effNow s now }
          have hObs : TcpLayerTopDataGeneralDefs.TcpObsEq mem afterFinal after2 := by
            rw [hAfter2Eq]
            exact hObsRows (.Row i) nextBuilt2
          have hPlusFinal := tcpTopInvPlus_of_obsEq hObs hPlusF
          exact ⟨some len, afterFinal, es ++ esIdle ++ events2,
            offer_tail_plan_row_replan_some_local now owes noReset hPlanAgain hPlan2 hlen,
            by simpa only [List.append_assoc] using hPlusFinal, hEventsAt, hEventsOn⟩
      · exfalso
        have four := TcpLayerTopTimersOfferRow.plan_segment_four_tuple
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row plan hp
        have inv := TcpLayerTopTimersTickSlot.slotInv_of_invs rel.clock_inv rel.host_queue
          rows.1 notBefore due slot
        have hMssLe : restarted.incarnation.congestion.mss.val ≤ 65535 := by
          rw [hMssEq]
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, bounds⟩ := inv.slot_wf
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcw, _⟩ := bounds four
          exact hcw.1
        obtain ⟨red2, _, hRun2, _, _, hFalseOfLe⟩ :=
          restart_after_idle_total_local restarted (effNow s2 now) hMssLe
        have hEqRed : red2 = true := (Prod.mk.inj (ok_inj (hRun2.symm.trans hRest2))).1
        have hFalse : red2 = false := hFalseOfLe (Nat.le_of_eq hCwndInit)
        rw [hEqRed] at hFalse; cases hFalse

/-- Complete `Tcp.offer` `TcpTopInvPlus` discharge at `(s, l, h, now, i, row)`. -/
theorem offer_row_records_plus
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn}
    (now : U64) (H : TcpTopInvPlus mem laws config key s l h)
    (slot : SlotSome mem s i row)
    (dueOffer : DueOfferReceiptPlus mem laws config key)
    (idleRestart : IdleRestartReceiptPlus mem laws config key)
    (offerInputs : ∀ {s0 : Tcp M Bf Rn Rw Ow} {l0 : List (CallsEv Msg)} {h0 : List LayerEv}
      (now0 : U64) {j : Usize} {r0 : conn.Conn Bf Rn},
      TcpTopInvPlus mem laws config key s0 l0 h0 →
      SlotSome mem s0 j r0 →
      OfferRowPlusInputs r0 (effNow s0 now0)) :
    let r := tcpHostForm config.receive_bytes key
    ∃ length after events,
      Tcp.offer mem s i now = ok (length, after) ∧
      TcpTopInvPlus mem laws config key after (l ++ events) h ∧
      r.At (r.clock l now) events ∧
      OnTime r l events (r.clock l now) (r.clock l now) := by
  intro r
  have rel := H.toRel
  obtain ⟨cs, reads, rows, notBefore, due⟩ := H.witness
  have ⟨count, counted, inside, read⟩ := slot
  obtain ⟨_, back, actual, mutable⟩ := laws.rows.1 s.rows i
  rw [read] at actual; obtain rfl := ok_inj actual
  by_cases hDue : row.timers.wake.val ≤ (effNow s now).val ∧ TcpLayerTier1.offerWakeActive row = true
  · by_cases hDef : (row.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0
    · obtain ⟨ticked, planned, planBack, esTick, csT, hCall, hSlotT, hMutT, hTickClock,
        hRelT, hReadsT, hRowsT, hNbT, hDueT, hAtTick, hOnTick, hAtClk, hOnClk⟩ :=
        dueOffer now rel reads rows notBefore due slot mutable hDue hDef
      have hEffClk : (effNow s now).val = r.clock l now :=
        TcpLayerTopTimersReset.effNow_eq_clock now rel.clock_inv
      have hClockTickEq : r.clock (l ++ (if now > s.clock then [.clockTick now.val] else []) ++ esTick) now =
          r.clock l now := by
        have hlt := TcpLayerTopTimersReset.effNow_eq_clock now hRelT.clock_inv
        have heff : effNow ticked now = effNow s now := by
          unfold effNow
          rw [hTickClock]
          have hge : now.val ≤ (effNow s now).val := by rw [effNow_val]; exact Nat.le_max_left _ _
          exact ite_eq_right (Nat.not_lt_of_ge hge)
        rw [← hlt, heff, hEffClk]
      obtain ⟨length, after, esTail, hTail, hPlusA, hAtTail, hOnTail⟩ :=
        offer_tail_records_plus now hRelT hReadsT hRowsT hNbT hDueT hSlotT hMutT
          idleRestart offerInputs
      rw [hClockTickEq] at hAtTail hOnTail
      let clkEv : List (CallsEv Msg) := if now > s.clock then [.clockTick now.val] else []
      refine ⟨length, after, clkEv ++ esTick ++ esTail, hCall.trans hTail, ?_, ?_, ?_⟩
      · simpa only [List.append_assoc] using hPlusA
      · intro e hmem t ht
        rcases List.mem_append.mp hmem with h12 | h3
        · rcases List.mem_append.mp h12 with h1 | h2
          · exact hAtClk e h1 t ht
          · rw [← hEffClk]; exact hAtTick e h2 t ht
        · exact hAtTail e h3 t ht
      · intro hrec
        have h1 := hOnClk hrec
        have h2 := hOnTick (by rwa [hEffClk])
        have h3 := hOnTail (by simpa only [List.append_assoc, hEffClk] using h2)
        simpa only [List.append_assoc] using h3
    · let written : Tcp M Bf Rn Rw Ow := { s with rows := back (some row) }
      obtain ⟨sameCnt1, readBack1⟩ := laws.rows.2.1 s.rows i row back mutable row
      have hObs1 : TcpLayerTopDataGeneralDefs.TcpObsEq mem written s := by
        refine ⟨rfl, sameCnt1, fun j => ?_⟩
        change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some row)) j = _
        rw [readBack1]; split <;> [rename_i same; rfl]
        rw [same, read]
      have hRead1 : mem.fictionet_corelayerRowsSelf_RowsConnInst.row written.rows i = ok (some row) :=
        (hObs1.2.2 i).trans read
      obtain ⟨rel1, rows1, nb1, due1⟩ :=
        TcpLayerTopRowsInvPlusSteps.tcpTopRel_of_obsEq_with_records_plus
          hObs1 rel reads rows notBefore due
      obtain ⟨_, sameRowsC, _, _, relC, readsC, rowsC0, nbC, dueC, atClk, onClk⟩ :=
        TcpLayerTopTimersReset.step_clock_rel_with_reads now rel1 reads rows1.1 nb1 due1
      let clocked := stepped written now
      have rowsC : RowsInvPlus mem laws config key clocked cs
          (l ++ (if now > written.clock then [.clockTick now.val] else [])) :=
        ⟨rowsC0, recordsInv_of_rows rows1.2 (by rw [sameRowsC]) (fun _ => by rw [sameRowsC])⟩
      have hClockedEq : clocked = { written with clock := effNow s now } := by
        unfold clocked stepped effNow
        change (if now > s.clock then { written with clock := now } else written) =
          { written with clock := if now > s.clock then now else s.clock }
        split <;> rfl
      obtain ⟨_, back1, act1, mut1⟩ := laws.rows.1 written.rows i
      rw [hRead1] at act1; obtain rfl := ok_inj act1
      obtain ⟨sameCnt2, readBack2⟩ := laws.rows.2.1 written.rows i row back1 mut1 row
      have hObs2 : TcpLayerTopDataGeneralDefs.TcpObsEq mem { written with rows := back1 (some row) } written := by
        refine ⟨rfl, sameCnt2, fun j => ?_⟩
        change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back1 (some row)) j = _
        rw [readBack2]; split <;> [rename_i same; rfl]
        rw [same, hRead1]
      have hRead2 : mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back1 (some row)) i = ok (some row) :=
        (hObs2.2.2 i).trans hRead1
      obtain ⟨_, back2, act2, mut2⟩ := laws.rows.1 (back1 (some row)) i
      rw [hRead2] at act2; obtain rfl := ok_inj act2
      let ready : Tcp M Bf Rn Rw Ow := { written with rows := back1 (some row), clock := effNow s now }
      have hObsReady : TcpLayerTopDataGeneralDefs.TcpObsEq mem ready clocked := by
        rw [hClockedEq]
        exact ⟨rfl, hObs2.2.1, hObs2.2.2⟩
      obtain ⟨relR, rowsR, nbR, dueR⟩ :=
        TcpLayerTopRowsInvPlusSteps.tcpTopRel_of_obsEq_with_records_plus
          hObsReady relC readsC rowsC nbC dueC
      have hSlotR : SlotSome mem ready i row :=
        ⟨count, (hObs2.2.1.trans hObs1.2.1).trans counted, inside, hRead2⟩
      have hCall : Tcp.offer mem s i now =
          TcpLayerTopTimersProgress.offerTail mem ready i now row back2 := by
        rw [TcpLayerTopTimersProgress.offer_of_active_wake mem now mutable hDue.1 hDue.2,
          TcpLayerTopTimersProgress.offer_after_tick_of_deferred_row mem mut1 hDef mut2]
      have hClockReady : r.clock (l ++ (if now > s.clock then [.clockTick now.val] else [])) now =
          r.clock l now := by
        have hlt := TcpLayerTopTimersReset.effNow_eq_clock now relR.clock_inv
        have hEffClk := TcpLayerTopTimersReset.effNow_eq_clock now rel.clock_inv
        have heff : effNow ready now = effNow s now := by
          unfold effNow
          change (if now > effNow s now then now else effNow s now) = effNow s now
          have hge : now.val ≤ (effNow s now).val := by rw [effNow_val]; exact Nat.le_max_left _ _
          exact ite_eq_right (Nat.not_lt_of_ge hge)
        rw [← hlt, heff, hEffClk]
      obtain ⟨length, after, esTail, hTail, hPlusA, hAtTail, hOnTail⟩ :=
        offer_tail_records_plus now relR readsC rowsR nbR dueR hSlotR mut2
          idleRestart offerInputs
      rw [hClockReady] at hAtTail hOnTail
      let clkEv : List (CallsEv Msg) := if now > s.clock then [.clockTick now.val] else []
      refine ⟨length, after, clkEv ++ esTail, hCall.trans hTail, ?_, ?_, ?_⟩
      · simpa only [List.append_assoc] using hPlusA
      · intro e hmem t ht
        exact (List.mem_append.mp hmem).elim (fun h1 => atClk e h1 t ht) (fun h2 => hAtTail e h2 t ht)
      · intro hrec
        simpa only [List.append_assoc] using hOnTail (onClk hrec)
  · have hNotDue : TcpLayerTier1.offerWakeActive row = true → effNow s now < row.timers.wake := fun active =>
      Nat.lt_of_not_ge (fun hle => hDue ⟨hle, active⟩)
    obtain ⟨length, after, events, hTail, hPlusA, hAt, hOn⟩ :=
      offer_tail_records_plus now rel reads rows notBefore due slot mutable
        idleRestart offerInputs
    exact ⟨length, after, events,
      (TcpLayerTopTimersProgress.offer_of_not_due mem now mutable hNotDue).trans hTail,
      hPlusA, hAt, hOn⟩

/-- `TcpTopInvPlus` upgrade of `offer_row_records_at_prior`. -/
theorem offer_row_records_at_prior_plus
    {s current : Tcp M Bf Rn Rw Ow} {l prior : List (CallsEv Msg)} {h : List LayerEv}
    (now asked : U64) {i : Usize} {row : conn.Conn Bf Rn}
    (H : TcpTopInvPlus mem laws config key s l h)
    (hAsked : asked = now ∨ asked = effNow s now)
    (currPlus : TcpTopInvPlus mem laws config key current (l ++ prior) h)
    (priorAt : (tcpHostForm config.receive_bytes key).At
      ((tcpHostForm config.receive_bytes key).clock l now) prior)
    (read : mem.fictionet_corelayerRowsSelf_RowsConnInst.row current.rows i = ok (some row))
    (dueOffer : DueOfferReceiptPlus mem laws config key)
    (idleRestart : IdleRestartReceiptPlus mem laws config key)
    (offerInputs : ∀ {s0 : Tcp M Bf Rn Rw Ow} {l0 : List (CallsEv Msg)} {h0 : List LayerEv}
      (now0 : U64) {j : Usize} {r0 : conn.Conn Bf Rn},
      TcpTopInvPlus mem laws config key s0 l0 h0 →
      SlotSome mem s0 j r0 →
      OfferRowPlusInputs r0 (effNow s0 now0)) :
    let r := tcpHostForm config.receive_bytes key
    ∃ length next events, Tcp.offer mem current i asked = ok (length, next) ∧
      TcpTopInvPlus mem laws config key next ((l ++ prior) ++ events) h ∧
      r.At (r.clock l now) events ∧
      OnTime r (l ++ prior) events (r.clock l now) (r.clock l now) := by
  intro r
  obtain ⟨_, _, rowsC, _, _⟩ := currPlus.witness
  obtain ⟨cntC, countedC, _⟩ := rowsC.1.count_ok
  have hBound : i < cntC := by
    change i.val < cntC.val
    by_contra hge
    have hab := laws.rows.2.2.1 current.rows cntC i countedC (Nat.le_of_not_lt hge)
    rw [read] at hab; cases ok_inj hab
  have hSlot : SlotSome mem current i row := ⟨cntC, countedC, hBound, read⟩
  have hClkEq := TcpLayerTopTimersOfferRow.r_clock_append_of_at mem now asked H.toRel hAsked priorAt
  obtain ⟨length, next, events, run, kept, timed, onTime⟩ :=
    offer_row_records_plus asked currPlus hSlot dueOffer idleRestart offerInputs
  rw [hClkEq] at timed onTime
  exact ⟨length, next, events, run, kept, timed, onTime⟩

/-- `TcpTopInvPlus` upgrade of `prepare_records_of_empty_queue_offers_at_prior`. -/
theorem prepare_records_of_empty_queue_offers_at_prior_plus
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (H : TcpTopInvPlus mem laws config key s l h)
    (count : Usize) (counted : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok count)
    (empty : s.owed_len = 0#usize)
    (Selected : Usize → Tcp M Bf Rn Rw Ow → List (CallsEv Msg) → Prop)
    (offer : let r := tcpHostForm config.receive_bytes key
      ∀ current prior i, TcpTopInvPlus mem laws config key current (l ++ prior) h →
      r.At (r.clock l now) prior → i < count →
      ∃ length next events, Tcp.offer mem current i now = ok (length, next) ∧
        TcpTopInvPlus mem laws config key next ((l ++ prior) ++ events) h ∧
        r.At (r.clock l now) events ∧
        OnTime r (l ++ prior) events (r.clock l now) (r.clock l now) ∧
        ∀ len, length = some len → Selected len next ((l ++ prior) ++ events)) :
    let m := tcpTakes mem
    let r := tcpHostForm config.receive_bytes key
    ∃ header after events, m.LayerInst.prepare s now = ok (header, after) ∧
      TcpTopInvPlus mem laws config key after (l ++ events) h ∧
      r.At (r.clock l now) events ∧
      OnTime r l events (r.clock l now) (r.clock l now) ∧
      ∀ hd, header = some hd → Selected hd.len after (l ++ events) := by
  intro m r
  let time := r.clock l now
  let Ready (length : Option Usize) (state : Tcp M Bf Rn Rw Ow) : Prop :=
    ∃ events, TcpTopInvPlus mem laws config key state (l ++ events) h ∧
      r.At time events ∧ OnTime r l events time time ∧
      ∀ len, length = some len → Selected len state (l ++ events)
  have initial : Ready none s := by
    refine ⟨[], by simpa only [List.append_nil] using H, ?_, ?_, fun _ impossible => nomatch impossible⟩
    · intro _ member; cases member
    · intro recoverable; simpa only [List.append_nil] using recoverable
  let clockEvents : List (CallsEv Msg) := if now > s.clock then [.clockTick now.val] else []
  obtain ⟨clockPlus, clockAt, clockOnTime⟩ := step_clock_plus now H
  have clocked : Ready none (stepped s now) :=
    ⟨clockEvents, clockPlus, clockAt, clockOnTime, fun _ impossible => nomatch impossible⟩
  have cleared (next : Tcp M Bf Rn Rw Ow)
      (run : Tcp.clear_deferred mem (stepped s now) = ok next) :
      Ready none next := by
    obtain ⟨clearedState, actual, keptPlus⟩ := clear_deferred_keeps_plus clockPlus
    have same := ok_inj (actual.symm.trans run)
    subst next
    exact ⟨clockEvents, keptPlus, clockAt, clockOnTime, fun _ impossible => nomatch impossible⟩
  have advance (current : Tcp M Bf Rn Rw Ow) (i : Usize)
      (ready : Ready none current) (inside : i < count) :
      ∃ length next, Tcp.offer mem current i now = ok (length, next) ∧ Ready length next := by
    obtain ⟨prior, priorPlus, priorAt, priorOnTime, _⟩ := ready
    obtain ⟨length, next, events, run, kept, timed, onTime, selected⟩ :=
      offer current prior i priorPlus priorAt inside
    refine ⟨length, next, run, prior ++ events, ?_, ?_, ?_, ?_⟩
    · simpa only [List.append_assoc] using kept
    · intro e member
      exact (List.mem_append.1 member).elim (priorAt e) (timed e)
    · intro recoverable
      simpa only [List.append_assoc] using onTime (priorOnTime recoverable)
    · intro len chosen
      simpa only [List.append_assoc] using selected len chosen
  obtain ⟨header, after, run, events, kept, timed, onTime, selected⟩ :=
    TcpLayerTopTimersProgressWrap.prepare_of_row_offers_when_empty mem now H.toRel count counted
      empty Ready initial clocked cleared advance
  cases header with
  | none =>
    obtain ⟨cs, reads, rows, notBefore, due⟩ := kept.witness
    have keptFinal : TcpTopInvPlus mem laws config key { after with prepared := .Nothing } (l ++ events) h :=
      { kept := kept.kept
        clock_inv := { kept.clock_inv with }
        host_queue := { kept.host_queue with }
        witness := ⟨cs, reads, ⟨{ rows.1 with }, rows.2⟩, { notBefore with }, { due with }⟩
        no_wire_close := kept.no_wire_close
        open_first := kept.open_first }
    exact ⟨none, _, events, run, keptFinal, timed, onTime, fun _ impossible => nomatch impossible⟩
  | some hd =>
    exact ⟨some hd, after, events, run, kept, timed, onTime, fun _ same =>
      by cases (Option.some.inj same); exact selected hd.len rfl⟩

/-- `TcpTopInvPlus` upgrade of `prepare_records_of_deferred_owed_offers_at_prior`. -/
theorem prepare_records_of_deferred_owed_offers_at_prior_plus
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (H : TcpTopInvPlus mem laws config key s l h)
    (positive : 0 < s.owed_len.val)
    (mask : (s.deferred_mask &&& DEFERRED_OWED) ≠ 0#u8)
    (deferred : s.deferred_at = effNow s now)
    (count : Usize) (counted : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok count)
    (offer : let r := tcpHostForm config.receive_bytes key
      ∀ current prior i, TcpTopInvPlus mem laws config key current (l ++ prior) h →
      r.At (r.clock l now) prior → i < count →
      ∃ length next events, Tcp.offer mem current i (effNow s now) = ok (length, next) ∧
        TcpTopInvPlus mem laws config key next ((l ++ prior) ++ events) h ∧
        r.At (r.clock l now) events ∧
        OnTime r (l ++ prior) events (r.clock l now) (r.clock l now)) :
    let r := tcpHostForm config.receive_bytes key
    ∃ header after events, (tcpTakes mem).LayerInst.prepare s now = ok (some header, after) ∧
      TcpTopInvPlus mem laws config key after (l ++ events) h ∧
      r.At (r.clock l now) events ∧ OnTime r l events (r.clock l now) (r.clock l now) := by
  intro r
  let time := r.clock l now
  let Ready (current : Tcp M Bf Rn Rw Ow) : Prop :=
    ∃ events, TcpTopInvPlus mem laws config key current (l ++ events) h ∧
      r.At time events ∧ OnTime r l events time time
  let clocked := stepped s now
  let clockEvents : List (CallsEv Msg) := if now > s.clock then [.clockTick now.val] else []
  obtain ⟨clockPlus, clockAt, clockOnTime⟩ := step_clock_plus now H
  have initial : Ready clocked := ⟨clockEvents, clockPlus, clockAt, clockOnTime⟩
  have clockedCount : mem.fictionet_corelayerRowsSelf_RowsConnInst.count clocked.rows =
      ok count := by
    unfold clocked stepped
    split <;> exact counted
  obtain ⟨choice, scanned, scan, ⟨events, scannedPlus, atNow, timely⟩, _⟩ :=
    TcpLayerTopTimersProgressWrap.choose_rows_cold_of_offer mem clocked (effNow s now)
      count clockedCount Ready (fun _ => True) initial trivial (by
        intro current i sound inside
        obtain ⟨prior, priorPlus, priorAt, priorOnTime⟩ := sound
        obtain ⟨length, next, events, actual, kept, timed, onTime⟩ :=
          offer current prior i priorPlus priorAt inside
        refine ⟨length, next, actual, ⟨prior ++ events, ?_, ?_, ?_⟩, fun _ _ _ _ => trivial⟩
        · simpa only [List.append_assoc] using kept
        · intro e member
          exact (List.mem_append.1 member).elim (priorAt e) (timed e)
        · intro recoverable
          simpa only [List.append_assoc] using onTime (priorOnTime recoverable))
  have selected := TcpLayerTopTimersProgressWrap.choose_len_of_deferred_owed_of_cold_walk
    mem now H.toRel positive mask deferred scan
  have finish (len : Usize) (prepared : Prepared)
      (chosen : Tcp.choose_len mem s now = ok (some len, { scanned with prepared := prepared })) :
      ∃ header after events, (tcpTakes mem).LayerInst.prepare s now = ok (some header, after) ∧
        TcpTopInvPlus mem laws config key after (l ++ events) h ∧
        r.At time events ∧ OnTime r l events time time := by
    obtain ⟨header, run, _⟩ := TcpLayerTopTimersProgressWrap.prepare_some_of_choose_len
      mem now len H.toRel chosen
    obtain ⟨cs, reads, rows, notBefore, due⟩ := scannedPlus.witness
    exact ⟨header, _, events, run,
      { kept := scannedPlus.kept
        clock_inv := { scannedPlus.clock_inv with }
        host_queue := { scannedPlus.host_queue with }
        witness := ⟨cs, reads, ⟨{ rows.1 with }, rows.2⟩, { notBefore with }, { due with }⟩
        no_wire_close := scannedPlus.no_wire_close
        open_first := scannedPlus.open_first },
      atNow, timely⟩
  cases choice with
  | none =>
    obtain ⟨head, _, chosen⟩ := selected
    exact finish (TcpLayerTopTimersReset.owedHdrLen head) .Reset chosen
  | some row =>
    obtain ⟨i, len⟩ := row
    exact finish len (.Row i) selected

/-- `TcpTopInvPlus` upgrade of `prepare_records_of_offers_at_prior`. -/
theorem prepare_records_of_offers_at_prior_plus
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (H : TcpTopInvPlus mem laws config key s l h)
    (count : Usize) (counted : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok count)
    (offer : let r := tcpHostForm config.receive_bytes key
      ∀ asked current prior i, (asked = now ∨ asked = effNow s now) →
      TcpTopInvPlus mem laws config key current (l ++ prior) h →
      r.At (r.clock l now) prior → i < count →
      ∃ length next events, Tcp.offer mem current i asked = ok (length, next) ∧
        TcpTopInvPlus mem laws config key next ((l ++ prior) ++ events) h ∧
        r.At (r.clock l now) events ∧
        OnTime r (l ++ prior) events (r.clock l now) (r.clock l now)) :
    let r := tcpHostForm config.receive_bytes key
    ∃ header after events, (tcpTakes mem).LayerInst.prepare s now = ok (header, after) ∧
      TcpTopInvPlus mem laws config key after (l ++ events) h ∧
      r.At (r.clock l now) events ∧ OnTime r l events (r.clock l now) (r.clock l now) := by
  intro r
  by_cases empty : s.owed_len = 0#usize
  · obtain ⟨header, after, events, run, kept, timed, onTime, _⟩ :=
      prepare_records_of_empty_queue_offers_at_prior_plus now H count counted empty (fun _ _ _ => True)
        (by
          dsimp only
          intro current prior i sound priorAt inside
          obtain ⟨length, next, events, run, kept, timed, onTime⟩ :=
            offer now current prior i (Or.inl rfl) sound priorAt inside
          exact ⟨length, next, events, run, kept, timed, onTime, fun _ _ => trivial⟩)
    exact ⟨header, after, events, run, kept, timed, onTime⟩
  · have positive : 0 < s.owed_len.val :=
      Nat.pos_of_ne_zero (fun zero => empty (UScalar.eq_of_val_eq zero))
    by_cases blocked : (s.deferred_mask &&& DEFERRED_OWED) ≠ 0#u8 ∧
        s.deferred_at = effNow s now
    · obtain ⟨header, after, events, run, kept, timed, onTime⟩ :=
        prepare_records_of_deferred_owed_offers_at_prior_plus now H positive blocked.1 blocked.2 count counted
          (fun current prior i sound priorAt inside =>
            offer _ current prior i (Or.inr rfl) sound priorAt inside)
      exact ⟨some header, after, events, run, kept, timed, onTime⟩
    · have immediate : (s.deferred_mask &&& DEFERRED_OWED) = 0#u8 ∨
          s.deferred_at ≠ effNow s now := by
        by_cases bit : (s.deferred_mask &&& DEFERRED_OWED) = 0#u8
        · exact Or.inl bit
        · exact Or.inr (fun same => blocked ⟨bit, same⟩)
      obtain ⟨header, after, events, run, chosen, kept, timed, continues, _⟩ :=
        prepare_owed_reset_step_plus now H positive immediate
      cases header with
      | none => cases chosen
      | some hd => exact ⟨some hd, after, events, run, kept, timed, (continues hd rfl).2.2.1⟩

/-- `TcpTopInvPlus` upgrade of `prepare_none_continuations`. -/
theorem prepare_none_continuations_plus
    {s after : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (H : TcpTopInvPlus mem laws config key s l h)
    (run : (tcpTakes mem).LayerInst.prepare s now = ok (none, after))
    (kept : TcpTopInvPlus mem laws config key after (l ++ es) h)
    (timed : let r := tcpHostForm config.receive_bytes key
      OnTime r l es (r.clock l now) (r.clock l now)) :
    let m := tcpTakes mem
    let r := tcpHostForm config.receive_bytes key
    OnTime r l es (r.clock l now + 1) (r.clock l now) ∧
      ((∃ next, m.pull after now = ok (.Nothing, next)) →
        (∀ w : U64, m.LayerInst.wake after = ok w → r.clock l now < w.val →
          ¬ r.Due (l ++ es) (r.clock l now)) ∧
        ∀ w : U64, m.LayerInst.wake after = ok w → w.val = U64.max →
          r.Recoverable (l ++ es) (r.latest (l ++ es)) → r.Finished (l ++ es)) :=
  TcpLayerTopTimersFinished.prepare_none_continuations mem now H.toRel run kept.toRel timed

end RowTickOfferAndPreparePlus

/-! ## Section 5: `Layer.emit` & `Layer.unsent` on `Prepared.Row at_` over `TcpTopInvPlus` -/

section RowEmitAndUnsentPlus

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

private theorem sent_cold_preserves_path_cmss_reopen {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (r r' : conn.Conn B E) (pl : output.Plan) (pm ex now : U64)
    (hsound : ColdMaskSound r)
    (hrun : output.Conn.sent_cold bR bM eR eM r pl pm ex now = ok r') :
    r'.incarnation.send_cold.path_mss = r.incarnation.send_cold.path_mss ∧
    r'.incarnation.congestion.mss = r.incarnation.congestion.mss ∧
    r'.reopen = r.reopen := by
  obtain ⟨r1, hr1, _, _, _, _, _, _, _, hcong, _, _, _, _, hreop, _⟩ :=
    TcpLayerTopTimersEmitSent.sent_cold_spec bR bM eR eM r pl pm ex now hsound
  obtain rfl := ok_inj (hrun.symm.trans hr1)
  refine ⟨?_, congrArg (·.mss) hcong, hreop⟩
  rw [TcpLayerTopTimersEmitSent.sent_cold_eq] at hrun
  dsimp only at hrun
  have htail : ∀ (r0 out : conn.Conn B E),
      r0.incarnation.send_cold.path_mss = r.incarnation.send_cold.path_mss →
      TcpLayerTopTimersEmitSent.sentColdTail bR bM eR eM r0 pl pm ex now = ok out →
      out.incarnation.send_cold.path_mss = r.incarnation.send_cold.path_mss := by
    intro r0 out hpm ht
    unfold TcpLayerTopTimersEmitSent.sentColdTail at ht
    obtain ⟨s1, hs1, ht⟩ := bind_ok_inv ht
    have hs1_pm : s1.incarnation.send_cold.path_mss = r.incarnation.send_cold.path_mss := by
      split at hs1
      · rw [TcpLayerTopTimersEmitSent.sent_zwp_spec] at hs1
        obtain rfl := ok_inj hs1
        split
        · exact hpm
        · dsimp only; split <;> exact hpm
      · obtain rfl := ok_inj hs1; exact hpm
    obtain ⟨⟨_, _⟩, _, ht⟩ := bind_ok_inv ht; simp only [uncurry_apply_pair, lift, bind_ok] at ht
    obtain ⟨s2, hs2, ht⟩ := bind_ok_inv ht
    have hs2_pm : s2.incarnation.send_cold.path_mss = r.incarnation.send_cold.path_mss := by
      split at hs2
      · obtain ⟨_, hmask, _⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec bR bM eR eM _
        rw [hmask] at hs2; obtain rfl := ok_inj hs2; exact hs1_pm
      · obtain rfl := ok_inj hs2; exact hs1_pm
    obtain ⟨⟨_, _⟩, _, ht⟩ := bind_ok_inv ht; simp only [uncurry_apply_pair, lift, bind_ok] at ht
    obtain ⟨sc0, hsc0, ht⟩ := bind_ok_inv ht
    have hsc0_pm : sc0.path_mss = s2.incarnation.send_cold.path_mss := by
      split at hsc0
      · obtain ⟨_, _, hsc0⟩ := bind_ok_inv hsc0; obtain ⟨_, _, hsc0⟩ := bind_ok_inv hsc0
        obtain rfl := ok_inj hsc0; rfl
      · obtain rfl := ok_inj hsc0; rfl
    obtain ⟨_, _, ht⟩ := bind_ok_inv ht
    obtain ⟨sc1, hsc1, ht⟩ := bind_ok_inv ht
    have hsc1_pm : sc1.path_mss = sc0.path_mss := by
      split at hsc1 <;> (obtain rfl := ok_inj hsc1; rfl)
    obtain ⟨_, _, ht⟩ := bind_ok_inv ht
    obtain ⟨_, _, ht⟩ := bind_ok_inv ht
    obtain ⟨⟨_, _⟩, _, ht⟩ := bind_ok_inv ht; simp only [uncurry_apply_pair] at ht
    split at ht
    · split at ht
      · obtain rfl := ok_inj ht; exact hsc1_pm.trans (hsc0_pm.trans hs2_pm)
      · obtain rfl := ok_inj ht; exact hsc1_pm.trans (hsc0_pm.trans hs2_pm)
    · obtain rfl := ok_inj ht; exact hsc1_pm.trans (hsc0_pm.trans hs2_pm)
  let sc_lim := TcpLayerTopTimersEmitSent.scLimited r pl pm
  let sc_cnt : conn.SendCold := { sc_lim with iw_sent := (TcpLayerTopTimersEmitSent.scIW r pl pm ex).iw_sent }
  split at hrun
  · split at hrun
    · obtain rfl := ok_inj hrun; rfl
    · exact htail { r with incarnation.send_cold := sc_cnt } r' rfl hrun
  · exact htail { r with incarnation.send_cold := sc_lim } r' rfl hrun

private theorem step_bind_ok {α β : Type} {m m' : Result α} {v : α} {k : α → Result β} {out : β}
    (hv : m' = ok v) (heq : m = m') (h : Bind.bind m k = ok out) :
    k v = ok out := by
  rw [heq, hv] at h
  change Aeneas.Std.bind (ok v) k = ok out at h
  rwa [bind_ok] at h

private theorem step_bind2_ok {α β γ : Type} {m m' : Result α} {v : α}
    {k1 : α → Result β} {k2 : β → Result γ} {out : γ}
    (hv : m' = ok v) (heq : m = m') (h : Bind.bind (Bind.bind m k1) k2 = ok out) :
    Bind.bind (k1 v) k2 = ok out := by
  rw [heq, hv] at h
  change Bind.bind (Aeneas.Std.bind (ok v) k1) k2 = ok out at h
  rwa [bind_ok] at h

private theorem step_bind3_ok {α β γ δ : Type} {m m' : Result α} {v : α}
    {k1 : α → Result β} {k2 : β → Result γ} {k3 : γ → Result δ} {out : δ}
    (hv : m' = ok v) (heq : m = m')
    (h : Bind.bind (Bind.bind (Bind.bind m k1) k2) k3 = ok out) :
    Bind.bind (Bind.bind (k1 v) k2) k3 = ok out := by
  rw [heq, hv] at h
  change Bind.bind (Bind.bind (Aeneas.Std.bind (ok v) k1) k2) k3 = ok out at h
  rwa [bind_ok] at h

private theorem sent_finish_after_cold_plus {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c self6 c1 : conn.Conn B E) (now : U64) (idle tc1 : Bool)
    (hpm6 : self6.incarnation.send_cold.path_mss = c.incarnation.send_cold.path_mss)
    (hcm6 : self6.incarnation.congestion.mss = c.incarnation.congestion.mss)
    (hrp6 : self6.reopen = c.reopen ∨ self6.reopen.from_tw = false)
    (ht : (do
      let unsent ← conn.Conn.unsent bR bM eR eM self6
      let (i27, tc2) ←
        if (unsent = 0#u64) || (self6.incarnation.send.next != self6.incarnation.send.una) then
          if self6.incarnation.timers.persist != seq.FAR then ok (seq.FAR, true)
          else ok (self6.incarnation.timers.persist, tc1)
        else
          if self6.incarnation.timers.persist = seq.FAR then do
            let i28 ← output.Conn.persist_ms bR bM eR eM self6
            ok (core.num.U64.saturating_add now i28, true)
          else ok (self6.incarnation.timers.persist, tc1)
      let self7 ←
        if idle then
          alive.Conn.arm_idle bR bM eR eM
            { self6 with incarnation := { self6.incarnation with timers := { self6.incarnation.timers with persist := i27 } } }
        else
          ok { self6 with incarnation := { self6.incarnation with timers := { self6.incarnation.timers with persist := i27 } } }
      let self8 ←
        if tc2 then do
          let t1 ← conn.Timers.settle self7.incarnation.timers
          ok { self7 with incarnation := { self7.incarnation with timers := t1 } }
        else ok self7
      let (self9, more_text) ←
        if unsent > 0#u64 then do
          let (n, b8) ← match self8.settings.nagle with
            | conn.Nagle.On => ok (conn.Nagle.On, false)
            | conn.Nagle.Off => ok (conn.Nagle.Off, true)
          let b9 ← seq.reached self8.incarnation.timers.persist self8.now
          ok ({ self8 with settings := { self8.settings with nagle := n } },
            (((unsent >= self8.incarnation.agreed.send_mss) || b8) ||
              (self8.incarnation.send.next = self8.incarnation.send.una)) || b9)
        else ok (self8, false)
      let (f, b8) ← match self9.incarnation.send.fin with
        | conn.Fin.None => ok (conn.Fin.None, true)
        | conn.Fin.Queued => ok (conn.Fin.Queued, false)
        | conn.Fin.Sent _ => ok (self9.incarnation.send.fin, false)
      let (r9, b9) ← match self9.incarnation.resend with
        | conn.Resend.No => ok (conn.Resend.No, true)
        | conn.Resend.First => ok (conn.Resend.First, false)
        | conn.Resend.Lost => ok (conn.Resend.Lost, false)
      let (ka1, b10) ← match self9.incarnation.keep_alive_owed with
        | conn.KeepAlive.No => ok (conn.KeepAlive.No, false)
        | conn.KeepAlive.Owed => ok (conn.KeepAlive.Owed, true)
      let (r10, b11) ← match self9.reset with
        | conn.Reset.None => ok (conn.Reset.None, true)
        | conn.Reset.Owed _ _ _ _ _ _ _ => ok (self9.reset, false)
      if ((((((¬ self9.incarnation.ack_owed) && (¬ more_text)) && b8) && b9) && (¬ b10)) && b11) &&
          (self9.incarnation.send.next != self9.incarnation.send.iss) then
        ok { self9 with
          incarnation := { self9.incarnation with
            resend := r9,
            keep_alive_owed := ka1,
            send := { self9.incarnation.send with fin := f } },
          owes := false,
          reset := r10 }
      else
        ok { self9 with
          incarnation := { self9.incarnation with
            resend := r9,
            keep_alive_owed := ka1,
            send := { self9.incarnation.send with fin := f } },
          reset := r10 }) = ok c1) :
    c1.incarnation.send_cold.path_mss = c.incarnation.send_cold.path_mss ∧
    c1.incarnation.congestion.mss = c.incarnation.congestion.mss ∧
    (c1.reopen = c.reopen ∨ c1.reopen.from_tw = false) := by
  obtain ⟨_, _, ht⟩ := bind_ok_inv ht
  obtain ⟨⟨i27, tc2⟩, _, ht⟩ := bind_ok_inv ht; simp only [uncurry_apply_pair] at ht
  obtain ⟨self7, hs7, ht⟩ := bind_ok_inv ht
  have hs7_p : self7.incarnation.send_cold.path_mss = c.incarnation.send_cold.path_mss ∧
      self7.incarnation.congestion.mss = c.incarnation.congestion.mss ∧
      (self7.reopen = c.reopen ∨ self7.reopen.from_tw = false) := by
    cases idle with
    | false => obtain rfl := ok_inj hs7; exact ⟨hpm6, hcm6, hrp6⟩
    | true =>
      simp only [↓reduceIte] at hs7
      obtain ⟨_, _, _, _, harm, _⟩ := TcpLayerTopHandshakeConnSpecs.arm_idle_spec bR bM eR eM _
      obtain rfl := ok_inj (hs7.symm.trans harm)
      exact ⟨hpm6, hcm6, hrp6⟩
  obtain ⟨self8, hs8, ht⟩ := bind_ok_inv ht
  have hs8_p : self8.incarnation.send_cold.path_mss = c.incarnation.send_cold.path_mss ∧
      self8.incarnation.congestion.mss = c.incarnation.congestion.mss ∧
      (self8.reopen = c.reopen ∨ self8.reopen.from_tw = false) := by
    cases tc2 with
    | false => obtain rfl := ok_inj hs8; exact hs7_p
    | true =>
      simp only [↓reduceIte] at hs8
      obtain ⟨_, _, hs8⟩ := bind_ok_inv hs8
      obtain rfl := ok_inj hs8; exact hs7_p
  obtain ⟨⟨self9, _⟩, hs9, ht⟩ := bind_ok_inv ht; simp only [uncurry_apply_pair] at ht
  have hs9_p : self9.incarnation.send_cold.path_mss = c.incarnation.send_cold.path_mss ∧
      self9.incarnation.congestion.mss = c.incarnation.congestion.mss ∧
      (self9.reopen = c.reopen ∨ self9.reopen.from_tw = false) := by
    split at hs9
    · obtain ⟨⟨_, _⟩, _, hs9⟩ := bind_ok_inv hs9; simp only [uncurry_apply_pair] at hs9
      obtain ⟨_, _, hs9⟩ := bind_ok_inv hs9
      obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hs9); exact hs8_p
    · obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hs9); exact hs8_p
  obtain ⟨⟨_, _⟩, _, ht⟩ := bind_ok_inv ht; simp only [uncurry_apply_pair] at ht
  obtain ⟨⟨_, _⟩, _, ht⟩ := bind_ok_inv ht; simp only [uncurry_apply_pair] at ht
  obtain ⟨⟨_, _⟩, _, ht⟩ := bind_ok_inv ht; simp only [uncurry_apply_pair] at ht
  obtain ⟨⟨_, _⟩, _, ht⟩ := bind_ok_inv ht; simp only [uncurry_apply_pair] at ht
  split at ht <;> (obtain rfl := ok_inj ht; exact hs9_p)

private theorem sent_finish_syn_fin_cold_plus {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c_tup c1 : conn.Conn B E) (pl : output.Plan) (now : U64) (syn_fin : U8) (end1 : U64)
    (idle tc1 : Bool)
    (hpm_t : c_tup.incarnation.send_cold.path_mss = c.incarnation.send_cold.path_mss)
    (hcm_t : c_tup.incarnation.congestion.mss = c.incarnation.congestion.mss)
    (hrp_t : c_tup.reopen = c.reopen ∨ c_tup.reopen.from_tw = false)
    (hcms_t : pl.text = 0#u64 → ColdMaskSound c_tup)
    (ht : (do
      let self6 ←
        if syn_fin != 0#u8 then
          if pl.text = 0#u64 then
            if (c_tup.incarnation.cold_mask &&& conn.COLD_TX) != 0#u8 then
              output.Conn.sent_cold bR bM eR eM c_tup pl c.incarnation.send.max end1 now
            else ok c_tup
          else ok c_tup
        else ok c_tup
      let unsent ← conn.Conn.unsent bR bM eR eM self6
      let (i27, tc2) ←
        if (unsent = 0#u64) || (self6.incarnation.send.next != self6.incarnation.send.una) then
          if self6.incarnation.timers.persist != seq.FAR then ok (seq.FAR, true)
          else ok (self6.incarnation.timers.persist, tc1)
        else
          if self6.incarnation.timers.persist = seq.FAR then do
            let i28 ← output.Conn.persist_ms bR bM eR eM self6
            ok (core.num.U64.saturating_add now i28, true)
          else ok (self6.incarnation.timers.persist, tc1)
      let self7 ←
        if idle then
          alive.Conn.arm_idle bR bM eR eM
            { self6 with incarnation := { self6.incarnation with timers := { self6.incarnation.timers with persist := i27 } } }
        else
          ok { self6 with incarnation := { self6.incarnation with timers := { self6.incarnation.timers with persist := i27 } } }
      let self8 ←
        if tc2 then do
          let t1 ← conn.Timers.settle self7.incarnation.timers
          ok { self7 with incarnation := { self7.incarnation with timers := t1 } }
        else ok self7
      let (self9, more_text) ←
        if unsent > 0#u64 then do
          let (n, b8) ← match self8.settings.nagle with
            | conn.Nagle.On => ok (conn.Nagle.On, false)
            | conn.Nagle.Off => ok (conn.Nagle.Off, true)
          let b9 ← seq.reached self8.incarnation.timers.persist self8.now
          ok ({ self8 with settings := { self8.settings with nagle := n } },
            (((unsent >= self8.incarnation.agreed.send_mss) || b8) ||
              (self8.incarnation.send.next = self8.incarnation.send.una)) || b9)
        else ok (self8, false)
      let (f, b8) ← match self9.incarnation.send.fin with
        | conn.Fin.None => ok (conn.Fin.None, true)
        | conn.Fin.Queued => ok (conn.Fin.Queued, false)
        | conn.Fin.Sent _ => ok (self9.incarnation.send.fin, false)
      let (r9, b9) ← match self9.incarnation.resend with
        | conn.Resend.No => ok (conn.Resend.No, true)
        | conn.Resend.First => ok (conn.Resend.First, false)
        | conn.Resend.Lost => ok (conn.Resend.Lost, false)
      let (ka1, b10) ← match self9.incarnation.keep_alive_owed with
        | conn.KeepAlive.No => ok (conn.KeepAlive.No, false)
        | conn.KeepAlive.Owed => ok (conn.KeepAlive.Owed, true)
      let (r10, b11) ← match self9.reset with
        | conn.Reset.None => ok (conn.Reset.None, true)
        | conn.Reset.Owed _ _ _ _ _ _ _ => ok (self9.reset, false)
      if ((((((¬ self9.incarnation.ack_owed) && (¬ more_text)) && b8) && b9) && (¬ b10)) && b11) &&
          (self9.incarnation.send.next != self9.incarnation.send.iss) then
        ok { self9 with
          incarnation := { self9.incarnation with
            resend := r9,
            keep_alive_owed := ka1,
            send := { self9.incarnation.send with fin := f } },
          owes := false,
          reset := r10 }
      else
        ok { self9 with
          incarnation := { self9.incarnation with
            resend := r9,
            keep_alive_owed := ka1,
            send := { self9.incarnation.send with fin := f } },
          reset := r10 }) = ok c1) :
    c1.incarnation.send_cold.path_mss = c.incarnation.send_cold.path_mss ∧
    c1.incarnation.congestion.mss = c.incarnation.congestion.mss ∧
    (c1.reopen = c.reopen ∨ c1.reopen.from_tw = false) := by
  obtain ⟨self6, hs6, ht⟩ := bind_ok_inv ht
  have hs6_p : self6.incarnation.send_cold.path_mss = c.incarnation.send_cold.path_mss ∧
      self6.incarnation.congestion.mss = c.incarnation.congestion.mss ∧
      (self6.reopen = c.reopen ∨ self6.reopen.from_tw = false) := by
    split at hs6
    · split at hs6
      · rename_i ht0
        split at hs6
        · obtain ⟨p1, p2, p3⟩ := sent_cold_preserves_path_cmss_reopen bR bM eR eM c_tup self6
            pl c.incarnation.send.max end1 now (hcms_t ht0) hs6
          exact ⟨p1.trans hpm_t, p2.trans hcm_t, hrp_t.imp (p3.trans ·) (by rw [p3]; exact ·)⟩
        · obtain rfl := ok_inj hs6; exact ⟨hpm_t, hcm_t, hrp_t⟩
      · obtain rfl := ok_inj hs6; exact ⟨hpm_t, hcm_t, hrp_t⟩
    · obtain rfl := ok_inj hs6; exact ⟨hpm_t, hcm_t, hrp_t⟩
  exact sent_finish_after_cold_plus bR bM eR eM c self6 c1 now idle tc1 hs6_p.1 hs6_p.2.1 hs6_p.2.2 ht

private theorem sent_close_arm_cms {B E : Type}
    (c self5 s7 : conn.Conn B E) (pl : output.Plan) (end1 now rto pers0 : U64) (tc2 : Bool)
    (hcms7 : pl.text = 0#u64 → ColdMaskSound s7) :
    ∃ (i49 : U64) (rl2 : conn.RetransLimits) (es2 : conn.EcnState) (b14 : Bool),
      (if (end1 != pl.seq) && ((self5.incarnation.timers.retransmit = seq.FAR) ||
          (c.incarnation.send.max = self5.incarnation.send.una)) then do
        let (fh, first_deferred) ← match s7.incarnation.retrans.first_handoff with
          | conn.FirstHandoff.None => ok (conn.FirstHandoff.None, false)
          | conn.FirstHandoff.Deferred => ok (conn.FirstHandoff.Deferred, true)
        let (i50, i51, fh1, b15, es3) ←
          if first_deferred then do
            let fh2 ← if end1 > c.incarnation.send.max then ok conn.FirstHandoff.None else ok fh
            ok (s7.incarnation.retrans.una_since, s7.incarnation.retrans.retransmissions,
              fh2, s7.incarnation.retrans.r1_advised, s7.incarnation.ecn)
          else do
            let (i52, i53, b16) ←
              if (s7.incarnation.timers.retransmit = seq.FAR) || s7.incarnation.ecn.timer_hold then
                ok (now, 0#u8, false)
              else
                ok (s7.incarnation.retrans.una_since, s7.incarnation.retrans.retransmissions,
                  s7.incarnation.retrans.r1_advised)
            ok (i52, i53, fh, b16, s7.incarnation.ecn)
        let (es4, at1) ←
          if first_deferred then do
            let i52 ← if es3.timer_hold then ok s7.incarnation.timers.retransmit
              else ok (core.num.U64.saturating_add now rto)
            ok (es3, i52)
          else
            ok (es3, core.num.U64.saturating_add now rto)
        let (i52, b16) ←
          if ((s7.incarnation.timers.retransmit = seq.FAR) && (¬ es4.timer_hold)) || (at1 > s7.incarnation.timers.retransmit) then
            ok (at1, true)
          else ok (s7.incarnation.timers.retransmit, tc2)
        ok (i52,
          { s7.incarnation.retrans with
            una_since := i50,
            retransmissions := i51,
            first_handoff := fh1,
            r1_advised := b15 },
          es4, b16)
      else ok (s7.incarnation.timers.retransmit, s7.incarnation.retrans, s7.incarnation.ecn, tc2)) =
        ok (i49, rl2, es2, b14) ∧
      (pl.text = 0#u64 →
        ColdMaskSound { s7 with
          incarnation := { s7.incarnation with
            timers := { s7.incarnation.timers with retransmit := i49, persist := pers0 },
            retrans := rl2,
            ecn := es2 } }) := by
  split
  · cases hfh : s7.incarnation.retrans.first_handoff <;>
      simp only [bind_ok, uncurry_apply_pair, ↓reduceIte, Bool.false_eq_true]
    · let arm_rst : Bool := (s7.incarnation.timers.retransmit = seq.FAR) || s7.incarnation.ecn.timer_hold
      set i52_arm : U64 := if arm_rst then now else s7.incarnation.retrans.una_since
      set i53_arm : U8 := if arm_rst then 0#u8 else s7.incarnation.retrans.retransmissions
      set b16_arm : Bool := if arm_rst then false else s7.incarnation.retrans.r1_advised
      have hp_arm : (if (s7.incarnation.timers.retransmit = seq.FAR) || s7.incarnation.ecn.timer_hold
          then ok (now, 0#u8, false)
          else ok (s7.incarnation.retrans.una_since, s7.incarnation.retrans.retransmissions,
            s7.incarnation.retrans.r1_advised)) = ok (i52_arm, i53_arm, b16_arm) := by
        dsimp only [i52_arm, i53_arm, b16_arm, arm_rst]; split <;> rfl
      rw [hp_arm]; simp only [bind_ok, uncurry_apply_pair]
      set at2 := core.num.U64.saturating_add now rto
      set i52 : U64 := if ((s7.incarnation.timers.retransmit = seq.FAR) && (¬ s7.incarnation.ecn.timer_hold)) || (at2 > s7.incarnation.timers.retransmit) then at2 else s7.incarnation.timers.retransmit
      set b16 : Bool := if ((s7.incarnation.timers.retransmit = seq.FAR) && (¬ s7.incarnation.ecn.timer_hold)) || (at2 > s7.incarnation.timers.retransmit) then true else tc2
      have hi52 : (if ((s7.incarnation.timers.retransmit = seq.FAR) && (¬ s7.incarnation.ecn.timer_hold)) || (at2 > s7.incarnation.timers.retransmit)
          then ok (at2, true) else ok (s7.incarnation.timers.retransmit, tc2)) = ok (i52, b16) := by
        dsimp only [i52, b16]; split <;> rfl
      rw [hi52, bind_ok]; simp only [uncurry_apply_pair]
      refine ⟨i52, _, s7.incarnation.ecn, b16, rfl, fun ht0 => ?_⟩
      have hc7 := hcms7 ht0
      refine ⟨hc7.1, fun hcr => hc7.2 ?_⟩
      dsimp only [b16_arm] at hcr
      split at hcr
      · cases hr1 : s7.retrans.r1_advised
        · unfold coldRx; rw [hr1]; exact hcr
        · unfold coldRx; simp only [hr1, Bool.true_or, Bool.or_true]
      · exact hcr
    · set fh2 : conn.FirstHandoff := if end1 > c.incarnation.send.max then .None else .Deferred
      have hfh2 : (if end1 > c.incarnation.send.max then ok conn.FirstHandoff.None else ok conn.FirstHandoff.Deferred) = ok fh2 := by
        dsimp only [fh2]; split <;> rfl
      set at1 : U64 := if s7.incarnation.ecn.timer_hold then s7.incarnation.timers.retransmit else core.num.U64.saturating_add now rto
      have hat1 : (if s7.incarnation.ecn.timer_hold then ok s7.incarnation.timers.retransmit else ok (core.num.U64.saturating_add now rto)) = ok at1 := by
        dsimp only [at1]; split <;> rfl
      set i52 : U64 := if ((s7.incarnation.timers.retransmit = seq.FAR) && (¬ s7.incarnation.ecn.timer_hold)) || (at1 > s7.incarnation.timers.retransmit) then at1 else s7.incarnation.timers.retransmit
      set b16 : Bool := if ((s7.incarnation.timers.retransmit = seq.FAR) && (¬ s7.incarnation.ecn.timer_hold)) || (at1 > s7.incarnation.timers.retransmit) then true else tc2
      have hi52 : (if ((s7.incarnation.timers.retransmit = seq.FAR) && (¬ s7.incarnation.ecn.timer_hold)) || (at1 > s7.incarnation.timers.retransmit)
          then ok (at1, true) else ok (s7.incarnation.timers.retransmit, tc2)) = ok (i52, b16) := by
        dsimp only [i52, b16]; split <;> rfl
      rw [hfh2, bind_ok, bind_ok]; simp only [uncurry_apply_pair]
      rw [hat1, bind_ok, bind_ok]; simp only [uncurry_apply_pair]
      rw [hi52, bind_ok]; simp only [uncurry_apply_pair]
      exact ⟨i52, _, s7.incarnation.ecn, b16, rfl, fun ht0 => hcms7 ht0⟩
  · exact ⟨s7.incarnation.timers.retransmit, s7.incarnation.retrans, s7.incarnation.ecn, tc2, rfl, fun ht0 => hcms7 ht0⟩

/-- **100% Unconditional** preservation of `send_cold.path_mss`, `congestion.mss`, and
reopen state (`reopen = c.reopen ∨ reopen.from_tw = false`) across `output.Conn.sent`
on any row satisfying `ColdMaskSound`. -/
theorem sent_preserves_path_and_cmss {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c1 : conn.Conn B E) (b : output.Built) (now : U64)
    (hcms : ColdMaskSound c)
    (hsent : output.Conn.sent bR bM eR eM c b now = ok c1) :
    c1.incarnation.send_cold.path_mss = c.incarnation.send_cold.path_mss ∧
    c1.incarnation.congestion.mss = c.incarnation.congestion.mss ∧
    (c1.reopen = c.reopen ∨ c1.reopen.from_tw = false) := by
  unfold output.Conn.sent at hsent
  obtain ⟨⟨r_init, b0_init⟩, hrb, hsent⟩ := bind_ok_inv hsent
  simp only [uncurry_apply_pair] at hsent
  have hr_init : r_init = c.incarnation.resend := by
    cases hh : c.incarnation.resend <;> rw [hh] at hrb <;> exact (Prod.mk.inj (ok_inj hrb)).1.symm
  obtain ⟨⟨self1, pl1⟩, hs1, hsent⟩ := bind_ok_inv hsent
  simp only [uncurry_apply_pair, lift, bind_ok] at hsent
  have hpl1 : pl1 = b.plan := by
    cases b0_init with
    | true => simp only [↓reduceIte] at hs1; exact (Prod.mk.inj (ok_inj hs1)).2.symm
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hs1
      obtain ⟨_, _, hs1⟩ := bind_ok_inv hs1
      exact (Prod.mk.inj (ok_inj hs1)).2.symm
  subst pl1
  have hs1_p : self1.incarnation.send_cold.path_mss = c.incarnation.send_cold.path_mss ∧
      self1.incarnation.congestion.mss = c.incarnation.congestion.mss ∧
      (self1.reopen = c.reopen ∨ self1.reopen.from_tw = false) ∧ ColdMaskSound self1 := by
    have hc_id : ({ c with incarnation := { c.incarnation with resend := r_init } } : conn.Conn B E) = c := by
      rw [hr_init]
    rw [hc_id] at hs1
    cases b0_init with
    | true =>
      simp only [↓reduceIte] at hs1
      obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hs1)
      exact ⟨rfl, rfl, Or.inl rfl, hcms⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hs1
      obtain ⟨c0, hc0, hs1_ok⟩ := bind_ok_inv hs1
      obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hs1_ok)
      have hres_direct : ∀ r_out, output.Conn.resent bR bM eR eM c b.plan.seq b.plan.text c.incarnation.send.max = ok r_out →
          r_out.incarnation.send_cold.path_mss = c.incarnation.send_cold.path_mss ∧
          r_out.incarnation.congestion.mss = c.incarnation.congestion.mss ∧
          (r_out.reopen = c.reopen ∨ r_out.reopen.from_tw = false) ∧ ColdMaskSound r_out := by
        intro r_out hro
        unfold output.Conn.resent at hro
        split at hro
        · obtain rfl := ok_inj hro; exact ⟨rfl, rfl, Or.inl rfl, hcms⟩
        · obtain ⟨_, _, hro⟩ := bind_ok_inv hro
          obtain ⟨⟨_, _⟩, _, hro⟩ := bind_ok_inv hro; simp only [uncurry_apply_pair] at hro
          obtain ⟨_, _, hro⟩ := bind_ok_inv hro
          obtain ⟨⟨_, _⟩, _, hro⟩ := bind_ok_inv hro; simp only [uncurry_apply_pair] at hro
          split at hro
          · obtain rfl := ok_inj hro; exact ⟨rfl, rfl, Or.inl rfl, hcms⟩
          · obtain ⟨_, _, hro⟩ := bind_ok_inv hro
            simp only [lift, bind_ok] at hro
            split at hro <;> (obtain rfl := ok_inj hro; exact ⟨rfl, rfl, Or.inl rfl, hcms⟩)
      split at hc0
      · exact hres_direct _ hc0
      · obtain ⟨_, _, hc0⟩ := bind_ok_inv hc0
        split at hc0
        · obtain rfl := ok_inj hc0; exact ⟨rfl, rfl, Or.inl rfl, hcms⟩
        · exact hres_direct _ hc0
  obtain ⟨idle, _, hsent⟩ := bind_ok_inv hsent
  obtain ⟨self2, hs2, hsent⟩ := bind_ok_inv hsent
  have hs2_p : self2.incarnation.send_cold.path_mss = c.incarnation.send_cold.path_mss ∧
      self2.incarnation.congestion.mss = c.incarnation.congestion.mss ∧
      (self2.reopen = c.reopen ∨ self2.reopen.from_tw = false) ∧ ColdMaskSound self2 := by
    cases idle with
    | false => obtain rfl := ok_inj hs2; exact hs1_p
    | true =>
      simp only [↓reduceIte, TcpLayerTopTimersEmitSent.idle_sent_spec] at hs2
      obtain rfl := ok_inj hs2
      exact ⟨hs1_p.1, hs1_p.2.1, hs1_p.2.2.1, ⟨fun h => hs1_p.2.2.2.1 h, fun h => hs1_p.2.2.2.2 h⟩⟩
  set syn_fin := b.plan.flags &&& (arrive.SYN ||| arrive.FIN)
  obtain ⟨⟨self3, end1⟩, hs3, hsent⟩ := bind_ok_inv hsent
  simp only [uncurry_apply_pair] at hsent
  have hs3_p : self3.incarnation.send_cold.path_mss = c.incarnation.send_cold.path_mss ∧
      self3.incarnation.congestion.mss = c.incarnation.congestion.mss ∧
      (self3.reopen = c.reopen ∨ self3.reopen.from_tw = false) ∧ ColdMaskSound self3 := by
    split at hs3
    · obtain ⟨_, _, hs3⟩ := bind_ok_inv hs3
      obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hs3); exact hs2_p
    · obtain ⟨self4_pre, hs4p, hs3⟩ := bind_ok_inv hs3
      obtain ⟨_, _, hs3⟩ := bind_ok_inv hs3
      obtain ⟨_, _, hs3⟩ := bind_ok_inv hs3
      obtain ⟨_, _, hs3⟩ := bind_ok_inv hs3
      obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hs3)
      split at hs4p
      · obtain ⟨_, _, hs4p⟩ := bind_ok_inv hs4p
        rw [TcpLayerTopTimersEmitSent.after_fin_sent_spec] at hs4p
        obtain rfl := ok_inj hs4p
        refine ⟨hs2_p.1, hs2_p.2.1, ?_, ?_⟩
        · dsimp only
          cases self2.incarnation.state
          all_goals dsimp only
          case SynReceived =>
            cases self2.reopen.from_tw
            · exact hs2_p.2.2.1
            · exact Or.inr rfl
          all_goals exact hs2_p.2.2.1
        · constructor
          · intro hct; apply hs2_p.2.2.2.1
            unfold coldTx conn.Conn.state at hct ⊢
            dsimp only at hct ⊢
            cases hst : self2.incarnation.state <;> simp only [hst] at hct ⊢ <;> exact hct
          · intro hcr; apply hs2_p.2.2.2.2
            cases htw : self2.reopen.from_tw
            · unfold coldRx at hcr ⊢
              dsimp only at hcr ⊢
              cases hst : self2.incarnation.state <;>
                simp only [hst, htw, Bool.false_eq_true, ↓reduceIte] at hcr ⊢ <;> exact hcr
            · unfold coldRx; simp [htw]
      · obtain rfl := ok_inj hs4p; exact hs2_p
  obtain ⟨⟨s_st, b1_st⟩, hsb1, hsent⟩ := bind_ok_inv hsent
  simp only [uncurry_apply_pair] at hsent
  have hs_st_eq : s_st = self3.incarnation.agreed.stamps := by
    cases hh : self3.incarnation.agreed.stamps <;> rw [hh] at hsb1 <;> exact (Prod.mk.inj (ok_inj hsb1)).1.symm
  obtain ⟨self4, hs4, hsent⟩ := bind_ok_inv hsent
  have hs4_p : self4.incarnation.send_cold.path_mss = c.incarnation.send_cold.path_mss ∧
      self4.incarnation.congestion.mss = c.incarnation.congestion.mss ∧
      (self4.reopen = c.reopen ∨ self4.reopen.from_tw = false) ∧ ColdMaskSound self4 := by
    have hag_id : ({ self3 with incarnation := { self3.incarnation with agreed := { self3.incarnation.agreed with stamps := s_st } } } : conn.Conn B E) = self3 := by
      rw [hs_st_eq]
    rw [hag_id] at hs4
    split at hs4
    · rw [TcpLayerTopTimersEmitSent.sent_karn_spec] at hs4
      obtain rfl := ok_inj hs4
      split <;> [exact hs3_p; (split <;> exact hs3_p)]
    · obtain rfl := ok_inj hs4; exact hs3_p
  obtain ⟨next1, _, hsent⟩ := bind_ok_inv hsent
  obtain ⟨max1, _, hsent⟩ := bind_ok_inv hsent
  obtain ⟨⟨self5, tc0⟩, hs5, hsent⟩ := bind_ok_inv hsent
  simp only [uncurry_apply_pair] at hsent
  have hs5_p : self5.incarnation.send_cold.path_mss = c.incarnation.send_cold.path_mss ∧
      self5.incarnation.congestion.mss = c.incarnation.congestion.mss ∧
      (self5.reopen = c.reopen ∨ self5.reopen.from_tw = false) ∧ ColdMaskSound self5 := by
    split at hs5
    · obtain ⟨⟨i4_ack, _⟩, _, hs5⟩ := bind_ok_inv hs5; simp only [uncurry_apply_pair] at hs5
      obtain ⟨c0, hc0, hs5_ok⟩ := bind_ok_inv hs5
      obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hs5_ok)
      split at hc0
      · unfold arrive.Conn.offer_window at hc0
        obtain ⟨_, _, hc0⟩ := bind_ok_inv hc0
        obtain ⟨_, _, hc0⟩ := bind_ok_inv hc0
        obtain ⟨_, _, hc0⟩ := bind_ok_inv hc0
        obtain ⟨_, _, hc0⟩ := bind_ok_inv hc0
        obtain ⟨_, _, hc0⟩ := bind_ok_inv hc0
        obtain ⟨_, _, hc0⟩ := bind_ok_inv hc0
        obtain rfl := ok_inj hc0
        exact hs4_p
      · unfold arrive.Conn.offered at hc0
        simp only [lift, bind_ok] at hc0
        obtain ⟨_, _, hc0⟩ := bind_ok_inv hc0
        obtain ⟨_, _, hc0⟩ := bind_ok_inv hc0
        obtain ⟨_, _, hc0⟩ := bind_ok_inv hc0
        obtain rfl := ok_inj hc0
        exact hs4_p
    · obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hs5)
      exact hs4_p
  -- Step 6: step through the 57-field tuple block with `step_bind*_ok` (zero `simp` on 57-tuples!).
  split at hsent
  · obtain ⟨rto, hrto, _⟩ := TcpLayerTopHandshakeConnSpecs.rto_ms_spec bR bM eR eM self5
    have hsent := step_bind2_ok hrto rfl hsent
    split at hsent
    · rename_i htxt_gt
      have hnot_zero : ∀ h0 : b.plan.text = 0#u64, False := fun h0 => by
        have : 0 < b.plan.text.val := htxt_gt
        rw [h0] at this; exact Nat.lt_irrefl 0 this
      obtain ⟨i49, hi49, _⟩ := TcpLayerTopTimersPlan.max64_exists
        self5.incarnation.send_cold.largest_flight_segment b.plan.text
      have hsent := step_bind3_ok hi49 rfl hsent
      let s5_lfs : conn.Conn B E :=
        { self5 with
          incarnation := { self5.incarnation with
            send_cold := { self5.incarnation.send_cold with largest_flight_segment := i49 } } }
      have hs6_txt : ∃ self6 : conn.Conn B E,
          (if (self5.incarnation.cold_mask &&& ((conn.COLD_TX ||| conn.COLD_IW) ||| conn.COLD_LIMITED)) != 0#u8 then
            output.Conn.sent_cold bR bM eR eM s5_lfs b.plan c.incarnation.send.max end1 now
           else ok s5_lfs) = ok self6 ∧
          self6.incarnation.send_cold.path_mss = c.incarnation.send_cold.path_mss ∧
          self6.incarnation.congestion.mss = c.incarnation.congestion.mss ∧
          (self6.reopen = c.reopen ∨ self6.reopen.from_tw = false) := by
        split
        · obtain ⟨sc0, hsc0, _⟩ := TcpLayerTopTimersEmitSent.sent_cold_spec bR bM eR eM s5_lfs b.plan
            c.incarnation.send.max end1 now hs5_p.2.2.2
          obtain ⟨p1, p2, p3⟩ := sent_cold_preserves_path_cmss_reopen bR bM eR eM s5_lfs sc0
            b.plan c.incarnation.send.max end1 now hs5_p.2.2.2 hsc0
          exact ⟨sc0, hsc0, p1.trans hs5_p.1, p2.trans hs5_p.2.1,
            hs5_p.2.2.1.imp (p3.trans ·) (by rw [p3]; exact ·)⟩
        · exact ⟨s5_lfs, rfl, hs5_p.1, hs5_p.2.1, hs5_p.2.2.1⟩
      obtain ⟨self6, hs6_t, hs6_p⟩ := hs6_txt
      have hsent := step_bind3_ok hs6_t rfl hsent
      set pers0 : U64 := if self6.incarnation.timers.persist != seq.FAR then seq.FAR else self6.incarnation.timers.persist
      set b14 : Bool := if self6.incarnation.timers.persist != seq.FAR then true else tc0
      have hp_eq : (if self6.incarnation.timers.persist != seq.FAR then ok (seq.FAR, true)
          else ok (self6.incarnation.timers.persist, tc0)) = ok (pers0, b14) := by
        dsimp only [pers0, b14]; split <;> rfl
      have hsent := step_bind3_ok hp_eq rfl hsent
      have hsent := step_bind2_ok rfl rfl hsent
      let s6_ls : conn.Conn B E := { self6 with incarnation := { self6.incarnation with last_send := now } }
      obtain ⟨i49', rl2, es2, b14', harm_eq, hcms_arm⟩ :=
        sent_close_arm_cms c self5 s6_ls b.plan end1 now rto pers0 b14 (fun h0 => (hnot_zero h0).elim)
      have hsent := step_bind2_ok harm_eq rfl hsent
      have hsent := step_bind_ok rfl rfl hsent
      exact sent_finish_syn_fin_cold_plus bR bM eR eM c
        { s6_ls with
          incarnation := { s6_ls.incarnation with
            timers := { s6_ls.incarnation.timers with retransmit := i49', persist := pers0 },
            retrans := rl2,
            ecn := es2 } }
        c1 b.plan now syn_fin end1 idle b14'
        hs6_p.1 hs6_p.2.1 hs6_p.2.2 hcms_arm hsent
    · have hsent := step_bind2_ok rfl rfl hsent
      obtain ⟨i49', rl2, es2, b14', harm_eq, hcms_arm⟩ :=
        sent_close_arm_cms c self5 self5 b.plan end1 now rto self5.incarnation.timers.persist tc0
          (fun _ => hs5_p.2.2.2)
      have hsent := step_bind2_ok harm_eq rfl hsent
      have hsent := step_bind_ok rfl rfl hsent
      exact sent_finish_syn_fin_cold_plus bR bM eR eM c
        { self5 with
          incarnation := { self5.incarnation with
            timers := { self5.incarnation.timers with retransmit := i49', persist := self5.incarnation.timers.persist },
            retrans := rl2,
            ecn := es2 } }
        c1 b.plan now syn_fin end1 idle b14'
        hs5_p.1 hs5_p.2.1 hs5_p.2.2.1 hcms_arm hsent
  · have hsent := step_bind_ok rfl rfl hsent
    exact sent_finish_syn_fin_cold_plus bR bM eR eM c self5 c1 b.plan now syn_fin end1 idle tc0
      hs5_p.1 hs5_p.2.1 hs5_p.2.2.1 (fun _ => hs5_p.2.2.2) hsent

/-- Per-step `RowEmitStepResidual` extended with the two changed-row `RowRecords` clauses
(`RowRecovery` and `RowReads`), while `RowPathCong`, `RowSackCong`, and `ReopenKept` are
discharged automatically! -/
structure RowEmitPlusStepResidual
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize)
    (s' s'' : Tcp M Bf Rn Rw Ow) (cs : Nat → List (Inc Msg))
    (l : List (CallsEv Msg)) (at_ : Usize) (row row' : conn.Conn Bf Rn)
    (init : List (Inc Msg)) (inc : Inc Msg)
    (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (out' : Slice U8) (seg : TcpProtoSpec.Segment) : Prop
    extends TcpLayerTopTimersRowEmitInputs.RowEmitStepResidual
      mem laws config key s' s'' cs l at_ row row' init inc hd out' seg where
  recovery_after :
    let loc := TcpLayerTopTimersRowEmitInputs.emitSendLocal inc.agreed inc.proto row s'.built.plan.seq seg
    let tx : Tx :=
      { t := s'.clock.val
        seg := seg
        bytes := tcpOcts out'.val
        ect := ((hd.requested.tos.val % 4 == 2) || (hd.requested.tos.val % 4 == 1))
        dontFragment := true
        loc := loc }
    let more := TcpLayerTopTimersRowEmit.rowSendMore row inc.pair
    RowRecovery row inc →
      RowRecovery row' (TcpLayerTopFrame.Inc.appendOwn inc [.entry (.sent tx more)])
  reads_after :
    let loc := TcpLayerTopTimersRowEmitInputs.emitSendLocal inc.agreed inc.proto row s'.built.plan.seq seg
    let tx : Tx :=
      { t := s'.clock.val
        seg := seg
        bytes := tcpOcts out'.val
        ect := ((hd.requested.tos.val % 4 == 2) || (hd.requested.tos.val % 4 == 1))
        dontFragment := true
        loc := loc }
    let more := TcpLayerTopTimersRowEmit.rowSendMore row inc.pair
    RowReads row inc →
      RowReads row' (TcpLayerTopFrame.Inc.appendOwn inc [.entry (.sent tx more)])

/-- Host-wide `RowEmitPlusResidual` bundle over `RowsInvPlus` / `TcpTopInvPlus`. -/
structure RowEmitPlusResidual (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize) : Prop where
  step :
    ∀ {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {at_ : Usize}
      {row row' : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
      {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
      {out out' : Slice U8} {seg : TcpProtoSpec.Segment},
      let nm := slotRecordId at_ row
      let net := TcpLayerTopTimersRowEmit.rowNet row.ends.network
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInvPlus mem laws config key s' cs l →
      NotBeforeInv mem laws s' cs l →
      DueInv mem laws s' cs l →
      SlotSome mem s' at_ row →
      SlotSome mem s'' at_ row' →
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s''.rows =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows →
      (∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s''.rows j =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j) →
      s''.clock = s'.clock →
      s''.reports_owed = s'.reports_owed →
      s''.advice_owed = s'.advice_owed →
      TcpLayerTopTimersBurstHost.PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built hd.len →
      TcpLayerSegmentFin.FinOk row s'.built.plan →
      TcpLayerSegmentFin.PlanTextSpan row s'.built.plan →
      row.now = s'.clock →
      output.Conn.write mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built out = ok (true, out') →
      output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built s'.clock = ok row' →
      TcpLayerTopTimersRowEmit.SentCorePreserved row row' →
      cs nm = init ++ [inc] →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l nm row inc →
      TcpProtoSpec.Encodes net seg (tcpOcts out'.val) →
      seg.header.seq = UInt32.ofNat s'.built.plan.seq.val →
      (seg.header.flags.ack = true → seg.header.ack = UInt32.ofNat row.incarnation.recv.next.val) →
      seg.data.length = s'.built.plan.text.val →
      seg.header.flags.syn = s'.built.plan.flags.val.testBit 1 →
      seg.header.flags.fin = s'.built.plan.flags.val.testBit 0 →
      (∃ h, TcpLayerTopInv.TcpTopRel mem laws config key s' l h) →
      (∃ (s0 : Tcp M Bf Rn Rw Ow) (now0 : U64),
        (tcpTakes mem).LayerInst.prepare s0 now0 = ok (some hd, s')) →
      s'.prepared = .Row at_ →
      RowEmitPlusStepResidual mem laws config key s' s'' cs l at_ row row' init inc hd out' seg

private theorem activeOpen_of_open_not_listens_emit_local (l : List (Ev Msg))
    (hany : (entries l).any Entry.openCall = true) (hnl : listens l = false) :
    activeOpen l = true := by
  unfold activeOpen
  unfold listens at hnl
  generalize entries l = tr at hany hnl ⊢
  unfold lastCall at hnl ⊢
  induction tr using List.reverseRecOn with
  | nil => simp at hany
  | append_singleton tr e ih =>
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.filterMap_cons] at hnl ⊢
    cases e with
    | user t c =>
      cases c with
      | openActive la rb rt => rfl
      | openPassive la => simp at hnl
      | _ =>
        simp only [List.any_append, List.any_cons, List.any_nil, Entry.openCall, Bool.or_false] at hany
        exact ih hany hnl
    | _ =>
      simp only [List.any_append, List.any_cons, List.any_nil, Entry.openCall, Bool.or_false] at hany
      exact ih hany hnl

private theorem mem_stateOf_tcbs_eq_pair_emit_local (init : List (Inc Msg)) (d : Inc Msg)
    (aw : Option (Lookup.Awaits Address)) {p : Lookup.Pair Address}
    (hp : p ∈ (stateOf (init ++ [d]) (TcpLayerTopRecoverable.total init + d.own.length) aw).tcbs) :
    p = d.pair := by
  unfold stateOf at hp
  rw [TcpLayerTopRecoverable.current_last d init] at hp
  dsimp only at hp
  split at hp
  · simp at hp
  · split at hp
    · split at hp
      · cases aw <;> simp at hp
      · split at hp
        · simpa using hp
        · simp at hp
    · simpa using hp

private theorem pair_mem_stateOf_tcbs_of_fourTuple_emit_local
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (init : List (Inc Msg)) (aw : Option (Lookup.Awaits Address))
    (hrm : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm row inc) (hft : HasFourTuple row.state) :
    inc.pair ∈ (stateOf (init ++ [inc]) (TcpLayerTopRecoverable.total init + inc.own.length) aw).tcbs := by
  unfold stateOf
  rw [TcpLayerTopRecoverable.current_last inc init]
  dsimp only
  have hlog : inc.carried ++ inc.own = inc.log := rfl
  have hpr : proj (entries (inc.carried ++ inc.own)) = inc.proto := rfl
  rw [hpr, hrm.not_ended]
  by_cases hph : phase inc.agreed inc.proto = .start
  · have hst : row.state = .SynSent := by
      have h1 : rowPhase row = .start := hrm.phase_eq.symm.trans hph
      unfold rowPhase at h1
      cases hst : row.state with
      | SynSent => rfl
      | Closed => simp [HasFourTuple, hst] at hft
      | Listen => simp [HasFourTuple, hst] at hft
      | _ => rw [hst] at h1; simp at h1
    have hnl : listens inc.log = false := (hrm.live_sync hft).2 hst
    have hlive := (hrm.live_sync hft).1
    have hph' : phase inc.agreed (proj (entries inc.log)) = .start := hph
    have hany : (entries inc.log).any Entry.openCall = true := by
      unfold connectionLive at hlive
      simp only [hph', bne_self_eq_false, Bool.and_false, Bool.or_false, Bool.and_eq_true] at hlive
      exact hlive.1
    have hao := activeOpen_of_open_not_listens_emit_local inc.log hany hnl
    rw [hlog]
    simp [hph, hnl, hao]
  · simp [hph]

/-- Complete `TcpTopInvPlus` emission producer across `Layer.emit` on `Prepared.Row at_`:
automatically discharges `RowPathCong`, `RowSackCong`, and `ReopenKept` via
`sent_preserves_path_and_cmss`, `reopenKept_of_emit`, and the emitted row records. -/
theorem timer_row_emit_plus
    (res : RowEmitPlusResidual mem laws config key)
    {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (at_ : Usize)
    (H : TcpTopInvPlus mem laws config key s l h)
    (prep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s'))
    (selected : s'.prepared = .Row at_)
    (H' : TcpTopInvPlus mem laws config key s' (l ++ es) h)
    (out : Slice U8) (hout : out.length = hd.len.val) :
    let m := tcpTakes mem
    let r := tcpHostForm config.receive_bytes key
    ∃ s'' out' es', m.LayerInst.emit s' now out = ok (s'', out') ∧ out'.length = hd.len.val ∧
      TcpTopInvPlus mem laws config key s'' (l ++ es ++ es')
        (h ++ [.down (.unit hd.requested out'.val)]) ∧
      r.At (r.clock (l ++ es) now) es' ∧
      OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now) := by
  have rel := H.toRel
  have rel' := H'.toRel
  obtain ⟨row0, hslot0, ready0, hfinOk0, hspan0, _, heff_eq, hrow_now0, _⟩ :=
    TcpLayerTopTimersRowEmit.prepare_row_origin_spec now hd at_ rel prep selected rel'
  obtain ⟨s'', out', row, row', hemit, hout'_len, hslot, hslot'', hcnt_eq, hother_eq,
    hwr, hsent, hcore, hs''_clk, hs''_key, hs''_owed, hs''_os, hs''_ol, hs''_dm, hs''_da,
    hs''_ro, hs''_ao, _, hs''_turn⟩ :=
    TcpLayerTopTimersRowEmit.emit_row_exec_spec now hd at_ out rel prep selected rel' hout
  have ⟨_, _, _, hr0_at⟩ := hslot0
  have ⟨_, _, _, hr_at⟩ := hslot
  have ⟨_, _, _, hr''_at⟩ := hslot''
  have hrow0_eq : row0 = row := Option.some.inj (ok_inj (hr0_at.symm.trans hr_at))
  subst row0
  obtain ⟨cs, hR, hRowsP, hNB, hDue⟩ := H'.witness
  have hRows := hRowsP.1
  set nm := slotRecordId at_ row
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hwf_ft0⟩ := hRows.slot_wf at_ row hslot
  have hwf_ft := hwf_ft0 ready0.live
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, inc, hlast_inc, hrm0, _⟩ := hwf_ft
  obtain ⟨init, hcs_nm⟩ := List.getLast?_eq_some_iff.mp hlast_inc
  have hpair_eq : endsToPair row.ends = inc.pair := hrm0.pair_eq ready0.live
  obtain ⟨seg, hencs, _, hseq, hack, hdlen, hsyn, hfin, hrd_down⟩ :=
    TcpLayerTopTimersRowEmit.emit_row_wire_spec now hd at_ row inc.pair out out' rel prep selected
      rel' hslot hpair_eq hout'_len hwr
  have hstepP := res.step hR hRowsP hNB hDue hslot hslot'' hcnt_eq hother_eq hs''_clk
    hs''_ro hs''_ao ready0 hfinOk0 hspan0 hrow_now0 hwr hsent hcore hcs_nm hrm0
    hencs hseq hack hdlen hsyn hfin ⟨_, rel'⟩ ⟨_, _, prep⟩ selected
  have hbuf : ∃ st, mem.coreconvertAsRefSelf_BufferSliceU8Inst.as_ref
      row.send_buffer.storage = ok st :=
    ⟨_, (bufLaw laws).as_ref row.send_buffer.storage⟩
  obtain ⟨hsrcPort, hdstPort, hrst_bit, _⟩ :=
    TcpLayerTopTimersRowEmitInputs.emit_ports_from_pair
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row s'.built hd.len out out' seg inc.pair ready0 hspan0 hbuf hpair_eq hwr hencs
  have hno_rst : seg.header.flags.rst = false := hrst_bit.trans hstepP.no_rst_bit
  set t := s'.clock.val
  set more := TcpLayerTopTimersRowEmit.rowSendMore row inc.pair
  let loc := TcpLayerTopTimersRowEmitInputs.emitSendLocal inc.agreed inc.proto row s'.built.plan.seq seg
  let tx : Tx :=
    { t := t
      seg := seg
      bytes := tcpOcts out'.val
      ect := ((hd.requested.tos.val % 4 == 2) || (hd.requested.tos.val % 4 == 1))
      dontFragment := true
      loc := loc }
  let aux : List TcpLayerTopTimersAuxRfc.TimerAuxEntry := []
  have haux_kinds : ∀ k ∈ aux, (∃ c, k = .congestion c) ∨ k = .cwndReduced :=
    fun _ hk => False.elim (List.not_mem_nil hk)
  set evs := TcpLayerTopTimersRowEmit.emitCallsEvs nm inc.pair t tx more aux
  set sfx : List (Ev Msg) := [.entry (.sent tx more)]
  set inc2 := TcpLayerTopFrame.Inc.appendOwn inc sfx
  set cs' := TcpLayerTopTimersTickReads.csAppend cs nm init inc sfx
  have hevs_eq : evs = [CallsEv.host (.conn nm (TcpLayerTopTimersRowEmit.emitSentTag inc.pair tx more))] := rfl
  have htoHost_evs : toHostLog evs =
      (TcpLayerTopTimersRowEmit.emitTags inc.pair t tx more aux).map (HostEv.conn nm) := rfl
  have hrm' : RowMatchesInc (bufLaw laws) (runsLaw laws) ((l ++ es) ++ evs) nm row' inc2 :=
    TcpLayerTopFrame.rowMatchesInc_frame hrm0 (TcpLayerTopFrame.rowBounds_of_rowsInv hRows hslot)
      TcpLayerTopTimersRowEmit.emitChangedParts hcore.same_untouched
      TcpLayerTopTimersRowEmitInputs.emitBaseKeptObs
      (TcpLayerTopTimersRowEmitInputs.emit_obs_kept_base nm (l ++ es) inc t tx more)
      hstepP.touched_holds
  obtain ⟨hC_rows, hC_nb, hC_due⟩ := hstepP.post_slot hrm'
  have hci := rel'.clock_inv
  have hq := rel'.host_queue
  have hinc_mem : inc ∈ cs nm := by rw [hcs_nm]; simp
  obtain ⟨net0, hnet0, hown0, htr0⟩ := (hR.1 nm hrm0.in_names).2.2.2.2.2.2.2.2 inc hinc_mem
  have hnet_eq : net0 = TcpLayerTopTimersRowEmit.rowNet row.ends.network := by
    rw [← hpair_eq] at hnet0
    cases hn : row.ends.network <;>
      simp [endsToPair, tcpToAddr, network, TcpLayerTopTimersRowEmit.rowNet, hn] at hnet0 ⊢ <;>
      exact hnet0.symm
  subst net0
  have hent_time : ∀ y ∈ entries inc.log, y.time ≤ t :=
    TcpLayerTopRecoverable.entries_time_le_of_hostReads hR hci.host_time_le hrm0.in_names inc hinc_mem
  obtain ⟨htr_sent, _⟩ := TcpLayerTopTimersSendEndpoint.endpointTraceUntimed_and_noPending_snoc_sent
    (tcpLocalConfigOf config.receive_bytes) key (TcpLayerTopTimersRowEmit.rowNet row.ends.network)
    0 tcpEndpointConfig inc.agreed (entries inc.log) inc.start.isReopened tx more
    htr0 hrm0.no_pending_obl hent_time
    (fun hr => by rw [hno_rst] at hr; cases hr) hrm0.not_ended hrm0.no_abort_call
    hstepP.valid_sent hstepP.sent_obl
    (fun hsyn hno => hstepP.syn_ack_ts hsyn (by
      change (ourSyns (proj (entries inc.log))).any (·.isInitialSyn) = false
      simpa using hno))
    (by
      have read := hR.1 nm hrm0.in_names
      rw [hcs_nm] at read
      exact TcpLayerTopTimersRowEmit.openedActively_of_initial_send hrm0 ready0.live read
        (show (init ++ [inc])[init.length]? = some inc by simp) hstepP.valid_sent)
  have hinc2_ok : inc2.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig := by
    refine ⟨TcpLayerTopTimersRowEmit.rowNet row.ends.network, hnet0, fun ev0 hev0 => ?_, ?_⟩
    · have hown_eq : inc2.own = inc.own ++ sfx := by cases inc; rfl
      rw [hown_eq, List.mem_append] at hev0
      rcases hev0 with h1 | h2
      · exact hown0 ev0 h1
      · obtain rfl := List.mem_singleton.mp h2; trivial
    · have hent2 : entries inc2.log = entries inc.log ++ [Entry.sent tx more] := by
        rw [TcpLayerTopFrame.appendOwn_entries]; rfl
      change EndpointTraceUntimed _ _ _ _ _ inc.agreed (entries inc2.log) inc.start.isReopened
      rw [hent2]
      exact htr_sent
  have hsfx_map : (TcpLayerTopTimersRowEmit.emitTags inc.pair t tx more aux).map (·.ev) = sfx := rfl
  have hR' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog ((l ++ es) ++ evs)) cs' := by
    rw [toHostLog_append, htoHost_evs]
    have hext_eq : TcpLayerTopTimersTickReads.extendMany inc
        ((TcpLayerTopTimersRowEmit.emitTags inc.pair t tx more aux).map (·.ev)) = inc2 := by
      cases inc; rfl
    have hnot_ended2 : ended inc2.toConn.proto = false := hrm'.not_ended
    have hhr := TcpLayerTopTimersTickReads.hostReads_append_entries hR hrm0.in_names hcs_nm
      (TcpLayerTopTimersRowEmit.emitTags inc.pair t tx more aux) hci.host_time_le
      (fun x hx => by obtain rfl := List.mem_singleton.mp hx; rfl)
      (fun x hx => by
        obtain rfl := List.mem_singleton.mp hx
        unfold TagOk Fits
        refine ⟨fun q hq => Option.some.inj hq.symm, fun _ => rfl, fun lp rp la h0 => ?_,
          by simp [TcpLayerTopTimersRowEmit.emitSentTag, Ev.openCall, OpensOk]⟩
        simp only [TcpLayerTopTimersRowEmit.emitSentTag, Ev.ends, Option.some.injEq, Prod.mk.injEq] at h0
        obtain ⟨rfl, rfl, rfl⟩ := h0
        exact ⟨hsrcPort, hdstPort, rfl⟩)
      (fun x hx => by obtain rfl := List.mem_singleton.mp hx; rfl)
      (fun x hx _ _ => by obtain rfl := List.mem_singleton.mp hx; simp [EvOk, TcpLayerTopTimersRowEmit.emitSentTag])
      (fun hend => by rw [hext_eq, hnot_ended2] at hend; cases hend)
      (by
        intro ys _ _ p hp
        have hlen_ys : TcpLayerTopRecoverable.total init + inc.own.length + ys.length =
            TcpLayerTopRecoverable.total init +
              (TcpLayerTopTimersTickReads.extendMany inc (ys.map (·.ev))).own.length := by
          rw [TcpLayerTopTimersTickReads.extendMany_own_length, List.length_map, Nat.add_assoc]
        rw [hlen_ys] at hp
        have hp_eq : p = inc.pair :=
          mem_stateOf_tcbs_eq_pair_emit_local init
            (TcpLayerTopTimersTickReads.extendMany inc (ys.map (·.ev))) _ hp
        subst p
        exact pair_mem_stateOf_tcbs_of_fourTuple_emit_local init _ hrm0 ready0.live)
      (by rw [hext_eq]; exact hinc2_ok)
      (by rw [hext_eq]; exact hstepP.reopens_ok)
    simpa only [hsfx_map] using hhr
  have hevs_time : ∀ e ∈ evs, e.time = some t := fun e he => by
    rw [hevs_eq, List.mem_singleton] at he; subst he; rfl
  have hevs_owed : ∀ st, ∀ e ∈ evs, owedStep st e = some st := fun st e he => by
    rw [hevs_eq, List.mem_singleton] at he; subst he; rfl
  have hevs_prs : ∀ prs, ∀ e ∈ evs, reportsStep prs e = some prs := fun prs e he => by
    rw [hevs_eq, List.mem_singleton] at he; subst he; rfl
  have hevs_nwc : NoWireClose (toHostLog evs) := by
    rw [hevs_eq]
    exact NoWireClose.conn (fun _ hc => by cases hc)
  have hevs_nao : NoActiveOpen (toHostLog evs) := by
    rw [hevs_eq]
    exact NoActiveOpen.conn (fun _ _ _ _ hc => by cases hc)
  have hquiet : ∀ h0 ∈ toHostLog evs, TcpLayerTopDataGeneralProcEvs.QuietOf nm t h0 := by
    rw [htoHost_evs]
    intro h0 hh0
    obtain ⟨tg, htg, rfl⟩ := List.mem_map.mp hh0
    obtain rfl := List.mem_singleton.mp htg
    exact ⟨TcpLayerTopTimersRowEmit.emitSentTag inc.pair tx more, rfl, rfl, rfl⟩
  have hStep : TcpLayerTopFrameHost.SlotStep mem laws s' s'' cs cs' (l ++ es) evs t at_ row row' init inc inc2 :=
    { slot := hslot
      at_row := hr''_at
      count := hcnt_eq
      other := hother_eq
      generation_eq := hcore.generation_eq
      cs_nm := hcs_nm
      cs'_nm := by simp [cs', nm, TcpLayerTopTimersTickReads.csAppend, inc2]; cases inc; rfl
      cs'_other := fun n hn => by simp [cs', nm, TcpLayerTopTimersTickReads.csAppend, hn]
      start_eq := rfl
      pair_eq := rfl
      carried_eq := rfl
      agreed_eq := rfl
      match0 := hrm0
      quiet := hquiet
      clk_le := by rw [hs''_clk]
      reports_owed := fun hr => by rw [hs''_ro]; exact hr }
  have hnd' : NonDecreasing ((l ++ es) ++ evs) :=
    TcpLayerTopTimersTickShared.nonDecreasing_append_list hci.non_decreasing
      (TcpLayerTopTimersReset.calls_time_le_clock hci) hevs_time
  have hlat' : (tcpHostForm config.receive_bytes key).latest ((l ++ es) ++ evs) = t :=
    TcpLayerTopTimersTickShared.latest_append_const _ hci.clock_eq.symm hevs_time
  have hClk'' : ClockInv mem laws config.receive_bytes key s'' ((l ++ es) ++ evs) :=
    { key_eq := by rw [hs''_key]; exact hci.key_eq
      non_decreasing := hnd'
      clock_eq := by rw [hs''_clk, hlat']
      host_time_le := fun e he ta hta => by
        rw [hs''_clk]
        rw [toHostLog_append, htoHost_evs, List.mem_append] at he
        rcases he with he | he
        · exact hci.host_time_le e he ta hta
        · obtain ⟨tg, htg, rfl⟩ := List.mem_map.mp he
          obtain rfl := List.mem_singleton.mp htg
          change (TcpLayerTopTimersRowEmit.emitSentTag inc.pair tx more).ev.time = some ta at hta
          have ht_eq : (TcpLayerTopTimersRowEmit.emitSentTag inc.pair tx more).ev.time = some t := rfl
          rw [ht_eq] at hta; obtain rfl := Option.some.inj hta; exact le_refl _
      owed_cap_pos := by rw [hs''_owed]; exact hci.owed_cap_pos
      owed_cap_ok := by rw [hs''_owed]; exact hci.owed_cap_ok
      owed_len_le := by rw [hs''_owed, hs''_ol]; exact hci.owed_len_le
      owed_start_lt := by rw [hs''_owed, hs''_os]; exact hci.owed_start_lt
      turn_bound := hs''_turn
      deferred_clock := fun hm => by
        rw [hs''_dm] at hm; rw [hs''_da, hs''_clk]; exact hci.deferred_clock hm
      row_now_le := fun j r0 hs0 => by
        rw [hs''_clk]
        rcases TcpLayerTopFrameHost.slot_after hStep j r0 hs0 with ⟨hj, hr0⟩ | ⟨_, hs_old⟩
        · subst j; subst r0; rw [hcore.now_eq]; exact hci.row_now_le at_ row hslot
        · exact hci.row_now_le j r0 hs_old
      row_ecn_hold_clock := fun j r0 hs0 => by
        rw [hs''_clk]
        rcases TcpLayerTopFrameHost.slot_after hStep j r0 hs0 with ⟨hj, hr0⟩ | ⟨_, previous⟩
        · subst j; subst r0
          intro _ live held far
          have liveBefore : row.state ≠ .TimeWait := by
            intro tw
            change row.incarnation.state = .TimeWait at tw
            rcases hcore.state_step with same | ⟨oldState, _⟩ | ⟨oldState, _⟩ | ⟨oldState, _⟩
            · exact live (same.trans tw)
            · rw [tw] at oldState; cases oldState
            · rw [tw] at oldState; cases oldState
            · rw [tw] at oldState; cases oldState
          have heldBefore : row.ecn.timer_hold = true := hcore.ecn_hold_eq.symm.trans held
          obtain ⟨_, _, timer, _, _⟩ := TcpLayerTopTimersBurstSent.sent_retransmit_timer
            _ _ _ _ s'.clock row row' s'.built ready0.rto_ge hsent
          rcases timer with retained | allocated
          · exact hci.row_ecn_hold_clock at_ row hslot ready0.live liveBefore heldBefore
              (retained.symm.trans far)
          · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, cap, _⟩ :=
              (hRows.slot_wf at_ row hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ready0.live
            change row'.timers.retransmit.val =
              min (s'.clock.val + min row.rtt.rto.val seq.FAR.val) U64.max at allocated
            rw [far] at allocated
            apply rto_clock_near_max cap
            omega
        · exact hci.row_ecn_hold_clock j r0 previous }
  have hPairs : TcpLayerTopFrameHost.ChangedPairs mem s'' at_ row' :=
    TcpLayerTopTimersRowEmit.changedPairs_of_fourTuple hStep hRows hcore ready0.live
  have hRows'' : RowsInv mem laws config key s'' cs' ((l ++ es) ++ evs) :=
    TcpLayerTopFrameHostRows.rowsInv_after hStep hR hRows hR' hClk'' hC_rows hPairs
  have hNB'' : NotBeforeInv mem laws s'' cs' ((l ++ es) ++ evs) :=
    TcpLayerTopFrameHostDue.notBefore_after hStep hRows hNB hC_nb
  have hDue'' : DueInv mem laws s'' cs' ((l ++ es) ++ evs) :=
    TcpLayerTopFrameHostDue.due_after hStep hRows hDue hC_due
  -- The emitted row carries the new recovery and read records.
  obtain ⟨hpm_eq, hcm_eq, hreop_cases⟩ := sent_preserves_path_and_cmss
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row row' s'.built s'.clock (hRows.cold_mask_sound at_ row hslot) hsent
  have hReopKept : ReopenKept row row' :=
    TcpLayerTopTimersRowEmitInputs.reopenKept_of_emit hcore
      (fun _ hftw' => hreop_cases.elim
        (fun heq => ⟨by rw [← heq]; exact hftw', congrArg (·.saved) heq⟩)
        (fun hfalse => by rw [hfalse] at hftw'; cases hftw'))
  have hRec'' : RecordsInv laws s'' cs' := by
    have hlast : (cs (slotRecordId at_ row)).getLast? = some inc := by
      rw [hStep.cs_nm]; simp
    obtain ⟨recovery, reads, path, sack⟩ := (hRowsP.2 at_ row hStep.slot).last inc hlast
    exact TcpLayerTopRowsInvPlus.recordsInv_after hStep hRowsP.2
      ⟨hstepP.recovery_after recovery, hstepP.reads_after reads,
        TcpLayerTopTimersRowEmitInputs.rowPathCong_after_emit path hcore hpm_eq hcm_eq,
        TcpLayerTopTimersRowEmitInputs.rowSackCong_after_emit sack hcore (by
          obtain ⟨_, cur⟩ := TcpLayerTopTimersBurstSent.sent_cursor _ _ _ _ _ _ _ _ hsent
          show row.incarnation.send.max.val ≤ row'.incarnation.send.max.val
          rw [cur.max_val]
          exact Nat.le_max_right _ _)⟩
      hReopKept
  -- Prove `HostQueueInv`.
  obtain ⟨ost, host0, hq1, hq2, hq3, hq4, hq5⟩ := hq.owed_match
  have host' : owedState ((l ++ es) ++ evs) = some ost := by
    unfold owedState at host0 ⊢
    rw [owedFrom_append, host0]
    exact TcpLayerTopTimersTickShared.owedFrom_append_unchanged (hevs_owed ost)
  obtain ⟨prs, hprs0, hprs_nd, hp2, hp3⟩ := hq.pending_reports_match
  have hprs' : pendingReports ((l ++ es) ++ evs) = some prs := by
    unfold pendingReports at hprs0 ⊢
    rw [pendingReportsFrom_append, hprs0]
    exact TcpLayerTopTimersTickShared.pendingReportsFrom_append_unchanged (hevs_prs prs)
  have hlive' : row'.state ≠ .Closed := (hcore.ne_closed_listen ready0.live).1
  have hlive0 : row.state ≠ .Closed := by
    intro hc; have hf : HasFourTuple row.state := ready0.live; rw [hc] at hf; exact hf
  have hQ'' : HostQueueInv mem laws s'' ((l ++ es) ++ evs) :=
    { owed_match := by
        refine ⟨ost, host', by rw [hs''_ol]; exact hq1,
          fun k hk => by rw [hs''_ol] at hk; rw [hs''_owed, hs''_os]; exact hq2 k hk,
          hq3, ?_, ?_⟩
        · intro n entry hmem
          obtain ⟨j, r0, ends, sq, tos0, hop0, tp, tv, te, hs0, hidr, hrs, hm⟩ := hq4 n entry hmem
          rcases TcpLayerTopFrameHost.slot_before hStep j r0 hs0 with ⟨hj, hr0⟩ | ⟨_, hs_new⟩
          · subst j; subst r0
            exact ⟨at_, row', ends, sq, tos0, hop0, tp, tv, te, hslot'',
              (TcpLayerTopFrameHost.recordId_eq hStep).trans hidr, hcore.reset_eq.trans hrs, hm⟩
          · exact ⟨j, r0, ends, sq, tos0, hop0, tp, tv, te, hs_new, hidr, hrs, hm⟩
        · intro j r0 ends sq tos0 hop0 tp tv te hs0 hrs
          rcases TcpLayerTopFrameHost.slot_after hStep j r0 hs0 with ⟨hj, hr0⟩ | ⟨_, hs_old⟩
          · subst j; subst r0
            rw [TcpLayerTopFrameHost.recordId_eq hStep]
            exact hq5 at_ row ends sq tos0 hop0 tp tv te hslot (hcore.reset_eq.symm.trans hrs)
          · exact hq5 j r0 ends sq tos0 hop0 tp tv te hs_old hrs
      deferred_rows_sync := fun ⟨j, r0, hs0, hst0, hbit⟩ => by
        rw [hs''_dm]
        rcases TcpLayerTopFrameHost.slot_after hStep j r0 hs0 with ⟨hj, hr0⟩ | ⟨_, hs_old⟩
        · subst j; subst r0
          rw [show (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
              (row.cold_mask.val &&& conn.COLD_DEFERRED.val) from hcore.deferred_bit_eq] at hbit
          exact hq.deferred_rows_sync ⟨at_, row, hslot, hlive0, hbit⟩
        · exact hq.deferred_rows_sync ⟨j, r0, hs_old, hst0, hbit⟩
      deferred_row_logged := fun j r0 hs0 hst0 hbit => by
        rw [hs''_da]
        rcases TcpLayerTopFrameHost.slot_after hStep j r0 hs0 with ⟨hj, hr0⟩ | ⟨_, hs_old⟩
        · subst j; subst r0
          rw [TcpLayerTopFrameHost.recordId_eq hStep]
          rw [show (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
              (row.cold_mask.val &&& conn.COLD_DEFERRED.val) from hcore.deferred_bit_eq] at hbit
          exact List.mem_append_left _ (hq.deferred_row_logged at_ row hslot hlive0 hbit)
        · exact List.mem_append_left _ (hq.deferred_row_logged j r0 hs_old hst0 hbit)
      deferred_owed_imp := fun hm => by
        rw [hs''_dm] at hm; rw [hs''_ol]; exact hq.deferred_owed_imp hm
      deferred_mask_bits := by rw [hs''_dm]; exact hq.deferred_mask_bits
      deferred_at_far := fun hm => by
        rw [hs''_dm] at hm; rw [hs''_da]; exact hq.deferred_at_far hm
      reports_owed_sound := fun hro0 j r0 hs0 => by
        rw [hs''_ro] at hro0
        rcases TcpLayerTopFrameHost.slot_after hStep j r0 hs0 with ⟨hj, hr0⟩ | ⟨_, hs_old⟩
        · subst j; subst r0
          rw [hcore.reports_eq]; exact hq.reports_owed_sound hro0 at_ row hslot
        · exact hq.reports_owed_sound hro0 j r0 hs_old
      advice_owed_sound := fun hao0 j r0 hs0 => by
        rw [hs''_ao] at hao0
        rcases TcpLayerTopFrameHost.slot_after hStep j r0 hs0 with ⟨hj, hr0⟩ | ⟨_, hs_old⟩
        · subst j; subst r0
          rw [hcore.neg_advice_eq]
          exact hq.advice_owed_sound hao0 at_ row hslot
        · exact hq.advice_owed_sound hao0 j r0 hs_old
      pending_reports_match := by
        refine ⟨prs, hprs', hprs_nd, fun j r0 hs0 => ?_, fun n rp => ?_⟩
        · rcases TcpLayerTopFrameHost.slot_after hStep j r0 hs0 with ⟨hj, hr0⟩ | ⟨_, hs_old⟩
          · subst j; subst r0
            unfold rowPendingReports; rw [hcore.reports_eq]
            exact hp2 at_ row hslot
          · exact hp2 j r0 hs_old
        · rw [hp3 n rp]
          constructor
          · rintro ⟨j, r0, hs0, hidr, hr⟩
            rcases TcpLayerTopFrameHost.slot_before hStep j r0 hs0 with ⟨hj, hr0⟩ | ⟨_, hs_new⟩
            · subst j; subst r0
              exact ⟨at_, row', hslot'', (TcpLayerTopFrameHost.recordId_eq hStep).trans hidr,
                by unfold rowPendingReports at hr ⊢; rw [hcore.reports_eq]; exact hr⟩
            · exact ⟨j, r0, hs_new, hidr, hr⟩
          · rintro ⟨j, r0, hs0, hidr, hr⟩
            rcases TcpLayerTopFrameHost.slot_after hStep j r0 hs0 with ⟨hj, hr0⟩ | ⟨_, hs_old⟩
            · subst j; subst r0
              exact ⟨at_, row, hslot, (TcpLayerTopFrameHost.recordId_eq hStep).symm.trans hidr,
                by unfold rowPendingReports at hr ⊢; rw [← hcore.reports_eq]; exact hr⟩
            · exact ⟨j, r0, hs_old, hidr, hr⟩ }
  -- Prove `Kept`, `TcpTopInvPlus`, `r.At`, and `OnTime`.
  have hKept'' : Kept (tcpHostForm config.receive_bytes key) tcpReading
      ((l ++ es) ++ evs) (h ++ [.down (.unit hd.requested out'.val)]) :=
    TcpLayerTopTimersRowEmit.kept_append_emit_burst rel'.kept haux_kinds rfl hR' hrd_down
      ⟨ost, host'⟩ ⟨prs, hprs'⟩ hnd'
  have hPlus'' : TcpTopInvPlus mem laws config key s'' ((l ++ es) ++ evs)
      (h ++ [.down (.unit hd.requested out'.val)]) :=
    ⟨hKept'', hClk'', hQ'', ⟨cs', hR', ⟨hRows'', hRec''⟩, hNB'', hDue''⟩,
      rel'.no_wire_close.appendCalls hevs_nwc, rel'.open_first.appendCalls hevs_nao⟩
  have hclk_form : (tcpHostForm config.receive_bytes key).clock (l ++ es) now = t := by
    rw [← TcpLayerTopTimersReset.effNow_eq_clock now hci, heff_eq]
  have hAt : (tcpHostForm config.receive_bytes key).At
      ((tcpHostForm config.receive_bytes key).clock (l ++ es) now) evs := by
    rw [hclk_form]
    exact TcpLayerTopTimersTickShared.at_of_time_list _ hevs_time
  let ext : List Event := [Event.sent tx]
  have hproto_ext : inc2.proto = inc.proto ++ ext := by
    show proj (entries inc2.log) = proj (entries inc.log) ++ ext
    have hent2 : entries inc2.log = entries inc.log ++ [.sent tx more] := by
      rw [TcpLayerTopFrame.appendOwn_entries]; rfl
    rw [hent2, TcpLayerTopDataRfc.proj_append]
    rfl
  have hext_props : (∀ e ∈ ext, ∀ rx, e ≠ Event.received rx) ∧ (∀ e ∈ ext, e.time = t) :=
    ⟨fun e he _ => by obtain rfl := List.mem_singleton.mp he; nofun,
     fun e he => by obtain rfl := List.mem_singleton.mp he; rfl⟩
  have howned : ActiveRowOwns mem laws s'' ((l ++ es) ++ evs) nm inc2 :=
    ⟨at_, row', hslot'', hlive', TcpLayerTopFrameHost.recordId_eq hStep, hrm'⟩
  have hno_unm : ∀ e ∈ evs, ∀ t0 fb, e ≠ .unmatchedIcmp t0 fb := by
    intro e he _ _ heq
    rw [heq] at he
    unfold evs TcpLayerTopTimersRowEmit.emitCallsEvs at he
    obtain ⟨_, _, hc⟩ := List.mem_map.mp he
    cases hc
  have hOnTime : OnTime (tcpHostForm config.receive_bytes key) (l ++ es) evs
      ((tcpHostForm config.receive_bytes key).clock (l ++ es) now)
      ((tcpHostForm config.receive_bytes key).clock (l ++ es) now) := by
    rw [hclk_form]
    apply TcpLayerTopCloseHelpers.onTime_of_close_abort_step hci hR hRows hClk'' hQ'' hR' hRows''
      (le_refl t) (by rw [hs''_clk]) (TcpLayerTopFrameHost.active_before hStep hlive0)
      hStep.cs_nm hStep.cs'_nm hStep.cs'_other
      (fun n named => (TcpLayerTopFrameHost.names_after hStep n).mp named) hStep.agreed_eq ?_
      (Or.inl ⟨⟨ext, hproto_ext, hext_props.1, hext_props.2⟩, howned⟩) hno_unm
    intro j r0 cur hact
    rcases TcpLayerTopFrameHost.active_after hStep hRows j r0 cur hact with
      ⟨hj, hr0, hcur⟩ | ⟨hne_j, hprev⟩
    · subst j; subst r0; subst cur
      exact Or.inl ⟨rfl, rfl, ⟨ext, hproto_ext, hext_props.1⟩, TcpLayerTopFrameHost.recordId_eq hStep⟩
    · exact Or.inr ⟨hne_j, TcpLayerTopFrameHost.other_id_ne j r0 hne_j, hprev⟩
  exact ⟨s'', out', evs, hemit, hout'_len,
    by simpa only [List.append_assoc] using hPlus'', hAt, hOnTime⟩

/-- `TcpTopInvPlus` obligation for `Layer.unsent` on `Prepared.Row at_`. -/
def TimerRowUnsentPlus (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize) : Prop :=
  ∀ {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (at_ : Usize),
    let m := tcpTakes mem
    let r := tcpHostForm config.receive_bytes key
    TcpTopInvPlus mem laws config key s l h →
    m.LayerInst.prepare s now = ok (some hd, s') →
    s'.prepared = .Row at_ →
    TcpTopInvPlus mem laws config key s' (l ++ es) h →
    ∀ f : Nr, ∃ s'' es', m.LayerInst.unsent s' now f = ok s'' ∧
      TcpTopInvPlus mem laws config key s'' (l ++ es ++ es')
        (h ++ [.down (.request hd.requested), .unsent f]) ∧
      r.At (r.clock (l ++ es) now) es' ∧
      OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)

end RowEmitAndUnsentPlus

/-! ## Section 6: Unified `PrepareStepPlus` & `Phase4TimersPlus` -/

section PrepareStepPlusAndPhase4TimersPlus

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- `TcpTopInvPlus` analogue of `TcpLayerTopPhases.PrepareStep`: preserves `TcpTopInvPlus`
across `Layer.prepare` and its `emit`, `unsent`, `deferred`, and `none` continuations. -/
def PrepareStepPlus (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize) : Prop :=
  ∀ {s l h} (now : U64),
    TcpTopInvPlus mem laws config key s l h →
    let m := tcpTakes mem
    let r := tcpHostForm config.receive_bytes key
    let Rel := TcpTopInvPlus mem laws config key
    ∃ o s' es, m.LayerInst.prepare s now = ok (o, s') ∧
      Rel s' (l ++ es) h ∧ r.At (r.clock l now) es ∧
      (∀ hd, o = some hd → hd.len.val ≤ TcpProtoSpec.maxIpPayload ∧ True ∧
        OnTime r l es (r.clock l now) (r.clock l now) ∧
        (∀ out : Slice U8, out.length = hd.len.val →
          ∃ s'' out' es', m.LayerInst.emit s' now out = ok (s'', out') ∧ out'.length = hd.len.val ∧
            Rel s'' (l ++ es ++ es') (h ++ [.down (.unit hd.requested out'.val)]) ∧
            r.At (r.clock (l ++ es) now) es' ∧
            OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∧
        (∀ f : Nr, ∃ s'' es', m.LayerInst.unsent s' now f = ok s'' ∧
          Rel s'' (l ++ es ++ es') (h ++ [.down (.request hd.requested), .unsent f]) ∧
          r.At (r.clock (l ++ es) now) es' ∧
          OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∧
        (∃ s'' es', m.LayerInst.deferred s' now = ok s'' ∧
          Rel s'' (l ++ es ++ es') h ∧
          r.At (r.clock (l ++ es) now) es' ∧
          OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now))) ∧
      (o = none → OnTime r l es (r.clock l now + 1) (r.clock l now) ∧
        ((∃ s'', m.pull s' now = ok (.Nothing, s'')) →
          (∀ w : U64, m.LayerInst.wake s' = ok w → r.clock l now < w.val →
            ¬ r.Due (l ++ es) (r.clock l now)) ∧
          ∀ w : U64, m.LayerInst.wake s' = ok w → w.val = U64.max →
            r.Recoverable (l ++ es) (r.latest (l ++ es)) → r.Finished (l ++ es)))

/-- Project `PrepareStepPlus` onto `TcpTopRel` given a `RecordsInv` bridge. -/
theorem PrepareStepPlus.toPrepareStep
    (hprep : PrepareStepPlus mem laws config key)
    (hplus : ∀ {s l h}, TcpTopRel mem laws config key s l h → TcpTopInvPlus mem laws config key s l h) :
    TcpLayerTopPhases.PrepareStep mem laws config key := by
  intro s l h now rel
  obtain ⟨o, s', es, hrun, hP', hat, hsome, hnone⟩ := hprep now (hplus rel)
  refine ⟨o, s', es, hrun, hP'.toRel, hat, fun hd ho => ?_, hnone⟩
  obtain ⟨hb, _, hot, hemit, huns, hdef⟩ := hsome hd ho
  refine ⟨hb, trivial, hot, fun out hout => ?_, fun f => ?_, ?_⟩
  · obtain ⟨s'', out', es', he, hl, hP'', ha, ho'⟩ := hemit out hout
    exact ⟨s'', out', es', he, hl, hP''.toRel, ha, ho'⟩
  · obtain ⟨s'', es', hu, hP'', ha, ho'⟩ := huns f
    exact ⟨s'', es', hu, hP''.toRel, ha, ho'⟩
  · obtain ⟨s'', es', hd', hP'', ha, ho'⟩ := hdef
    exact ⟨s'', es', hd', hP''.toRel, ha, ho'⟩

/-- `TcpTopInvPlus` analogue of `TcpLayerTopTimersProgressWrap.TimerProgress`. -/
abbrev TimerProgressPlus (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize) : Prop :=
  let m := tcpTakes mem
  let r := tcpHostForm config.receive_bytes key
  let Rel := TcpTopInvPlus mem laws config key
  ∃ (rk bs : Tcp M Bf Rn Rw Ow → Nat),
    (∀ {s l h} (now : U64) s', Rel s l h → m.pull s now = ok (.Taken, s') → rk s' < rk s) ∧
    (∀ {s l h} (now : U64) s', Rel s l h → m.pull s now = ok (.Nothing, s') → rk s' ≤ rk s) ∧
    (∀ {s l h} (now : U64) s', Rel s l h → m.LayerInst.prepare s now = ok (none, s') → rk s' ≤ rk s) ∧
    (∀ {s l h} (now : U64) s' s'' (w : U64),
      Rel s l h → m.LayerInst.prepare s now = ok (none, s') →
      m.pull s' now = ok (.Nothing, s'') →
      m.LayerInst.wake s' = ok w → w.val ≠ U64.max → r.clock l now < U64.max / 2 →
      r.clock l now < w.val ∧
        ∃ o'' s3, m.LayerInst.prepare s' w = ok (o'', s3) ∧
          (o''.isSome = true ∨ (∃ x s4, m.pull s3 w = ok (.Up x, s4)) ∨
            (∃ w'' s4, m.LayerInst.wake s3 = ok w'' ∧ w''.val = U64.max ∧
              m.pull s3 w = ok (.Nothing, s4)) ∨
            rk s3 < rk s')) ∧
    (∀ {s l h} (now : U64) hd s' out s'' out',
      Rel s l h → m.LayerInst.prepare s now = ok (some hd, s') →
      out.length = hd.len.val → m.LayerInst.emit s' now out = ok (s'', out') →
      bs s'' < bs s) ∧
    (∀ {s l h} (now : U64) hd s' f s'',
      Rel s l h → m.LayerInst.prepare s now = ok (some hd, s') →
      m.LayerInst.unsent s' now f = ok s'' →
      bs s'' < bs s)

/-- Assemble `TimerProgressPlus` from `TcpTopInvPlus` preservation across `Layer.prepare`. -/
theorem progress_step_of_prepare_step_plus
    (hprep_plus : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} (now : U64),
      TcpTopInvPlus mem laws config key s l h →
      ∃ o s' es, (tcpTakes mem).LayerInst.prepare s now = ok (o, s') ∧
        TcpTopInvPlus mem laws config key s' (l ++ es) h) :
    TimerProgressPlus mem laws config key := by
  refine ⟨TcpLayerTopTimersProgress.rank, TcpLayerTopTimersBurst.retryBurst mem,
    fun now _ H hpull => TcpLayerTopTimersProgress.progress_clause1 now H.toRel hpull,
    fun now _ H hpull => TcpLayerTopTimersProgress.progress_clause2 now H.toRel hpull,
    fun now _ H hprep => TcpLayerTopTimersProgress.progress_clause3 now H.toRel hprep,
    ?_,
    fun now hd _ out _ out' H hprep hlen hemit =>
      TcpLayerTopTimersBurst.retryBurst_lt_of_burst mem
        (TcpLayerTopTimersBurstHost.prepare_emit_burst_lt now hd out out' H.toRel hprep hlen hemit),
    fun now hd _ f _ H hprep hunsent =>
      TcpLayerTopTimersBurstHost.prepare_unsent_burst_lt now hd f H.toRel hprep hunsent⟩
  intro s l h now s' _ w H hprep _ hwake hw_ne hclk_lt
  obtain ⟨o0, s0, es0, hprep0, hPlus0⟩ := hprep_plus now H
  rw [hprep] at hprep0
  obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hprep0)
  obtain ⟨_, _, hRowsP', _, _⟩ := hPlus0.witness
  have hplan_s' : ∀ (j : Usize) (row : conn.Conn Bf Rn),
      SlotSome mem s' j row → ∃ p, TcpLayerTopTimersWake.planOf mem row = ok p :=
    fun _ _ hslot => TcpLayerTopTimersPlan.planOf_total mem laws config key hRowsP'.1 hslot
  obtain ⟨hlt_w, hadv⟩ :=
    TcpLayerTopTimersQuiet.progress_clause4_quiet now w H.toRel hprep hwake hw_ne hclk_lt hplan_s'
  obtain ⟨o'', s3, _, hprep3, _⟩ := hprep_plus w hPlus0
  refine ⟨hlt_w, o'', s3, hprep3, ?_⟩
  rcases hadv o'' s3 hprep3 with hsome | hrk
  · exact Or.inl hsome
  · exact Or.inr (Or.inr (Or.inr hrk))

/-- `TcpTopInvPlus` analogue of `TcpLayerTopAssembly.Phase4Timers`: complete Phase 4 interface
over `Rel := TcpTopInvPlus mem laws config key`. -/
structure Phase4TimersPlus (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize) : Prop where
  prepare_step : PrepareStepPlus mem laws config key
  unblocked_step : ∀ {s l h},
    TcpTopInvPlus mem laws config key s l h →
    ∃ s', (tcpTakes mem).LayerInst.unblocked s = ok s' ∧
      TcpTopInvPlus mem laws config key s' l h
  wake_step : ∀ {s l h},
    TcpTopInvPlus mem laws config key s l h →
    let r := tcpHostForm config.receive_bytes key
    ∃ w : U64, (tcpTakes mem).LayerInst.wake s = ok w ∧
      (r.Recoverable l (r.latest l) → ∀ t, ¬ r.Recoverable l t → w.val ≠ U64.max ∧ w.val < t)
  progress_step : TimerProgressPlus mem laws config key

/-- Build `Phase4TimersPlus` directly from `PrepareStepPlus`: `unblocked_step_plus` (Section 1),
`wake_step`, and `progress_step_of_prepare_step_plus` are all unconditional! -/
theorem phase_four_timers_plus (prepare : PrepareStepPlus mem laws config key) :
    Phase4TimersPlus mem laws config key where
  prepare_step := prepare
  unblocked_step := unblocked_step_plus
  wake_step := fun H => TcpLayerTopTimersWakeStep.wake_step H.toRel
  progress_step :=
    progress_step_of_prepare_step_plus (fun now H => by
      obtain ⟨o, s', es, run, kept, _⟩ := prepare now H
      exact ⟨o, s', es, run, kept⟩)

/-- Unified `PrepareStepPlus` assembly over `TcpTopInvPlus`: wires
`prepare_owed_reset_step_plus` (Section 2), `prepare_records_of_offers_at_prior_plus` &
`offer_row_records_at_prior_plus` & `dueOfferPlus_of_plus_inputs` (Section 4),
`timerResetColdFallback_plus` (Section 2), `timer_row_emit_plus` (Section 5),
`timerRowDeferred_plus` (**100% unconditional**, Section 3), and
`prepare_none_continuations_plus` (Section 4)! -/
theorem prepareStepPlus_of_plus_inputs
    (tickDeferred : TickDeferredReceiptPlus (mem := mem) laws config key)
    (idleRestart : IdleRestartReceiptPlus mem laws config key)
    (rowEmitResidual : RowEmitPlusResidual mem laws config key)
    (timerRowUnsent : TimerRowUnsentPlus mem laws config key) :
    PrepareStepPlus mem laws config key := by
  have dueOffer : DueOfferReceiptPlus mem laws config key :=
    dueOfferPlus_of_plus_inputs tickDeferred
  intro s l h now H
  have rel := H.toRel
  by_cases hcase : s.owed_len.val > 0 ∧
      ((s.deferred_mask &&& DEFERRED_OWED) = 0#u8 ∨
        s.deferred_at ≠ effNow s now)
  · obtain ⟨o, s', es, run, _, kept, timed, rest, hnone⟩ :=
      prepare_owed_reset_step_plus now H hcase.1 hcase.2
    exact ⟨o, s', es, run, kept, timed, rest, hnone⟩
  · have hrem : s.owed_len = 0#usize ∨
        ((s.deferred_mask &&& DEFERRED_OWED) ≠ 0#u8 ∧
          s.deferred_at = effNow s now) := by
      by_cases hemp : s.owed_len = 0#usize
      · exact Or.inl hemp
      · right
        have hpos : s.owed_len.val > 0 :=
          Nat.pos_of_ne_zero (fun z => hemp (UScalar.eq_of_val_eq z))
        by_cases hbit : (s.deferred_mask &&& DEFERRED_OWED) = 0#u8
        · exact absurd ⟨hpos, Or.inl hbit⟩ hcase
        · refine ⟨hbit, ?_⟩
          by_contra hne
          exact hcase ⟨hpos, Or.inr hne⟩
    obtain ⟨_, _, rowsP, _, _⟩ := H.witness
    obtain ⟨count, counted, _⟩ := rowsP.1.count_ok
    obtain ⟨o, s', es, run, kept, timed, onTime⟩ :=
      prepare_records_of_offers_at_prior_plus now H count counted
        (fun asked current prior i hAsked currPlus priorAt _ => by
          obtain ⟨present, back, actual, write⟩ := laws.rows.1 current.rows i
          cases present with
          | none =>
            have offerNone : Tcp.offer mem current i asked = ok (none, current) := by
              unfold Tcp.offer
              simp only [TcpLayerTier1.offer_time_wait_read, bind_ok, TcpLayerTier1.offer_wake_active_read]
              rw [write, bind_ok]
              have hback := laws.rows.2.2.2 current.rows i back write
              simp [hback]
            exact ⟨none, current, [], offerNone,
              by simpa only [List.append_nil] using currPlus,
              (fun _ hmem => nomatch hmem),
              (fun hrec => by simpa only [List.append_nil] using hrec)⟩
          | some row =>
            exact offer_row_records_at_prior_plus now asked H hAsked currPlus priorAt actual
              dueOffer idleRestart (fun {_ _ _} now0 {_ _} plus0 slot0 =>
                offerRowPlusInputs_of_residual now0 plus0 slot0))
    refine ⟨o, s', es, run, kept, timed, ?_, ?_⟩
    · intro hd eq
      subst o
      obtain ⟨_, hreset | ⟨at_, row, hrow, _, _⟩⟩ :=
        TcpLayerTopTimersBurstHost.prepare_some_spec now hd rel run
      · obtain ⟨hbound, hemit, hunsent, hdef⟩ :=
          timerResetColdFallback_plus now hd H hrem run hreset kept
        exact ⟨hbound, trivial, onTime, hemit, hunsent, hdef⟩
      · exact ⟨TcpLayerTopTimersBurstHost.prepare_row_payload_bound rel run hrow,
          trivial, onTime,
          timer_row_emit_plus rowEmitResidual now hd at_ H run hrow kept,
          timerRowUnsent now hd at_ H run hrow kept,
          timerRowDeferred_plus now hd at_ H run hrow kept⟩
    · intro eq
      subst o
      exact prepare_none_continuations_plus now H run kept onTime

/-- Complete `Phase4TimersPlus` builder from the minimal Phase 4 `RowsInvPlus` inputs. -/
theorem phaseFourTimersPlus_of_plus_inputs
    (tickDeferred : TickDeferredReceiptPlus (mem := mem) laws config key)
    (idleRestart : IdleRestartReceiptPlus mem laws config key)
    (rowEmitResidual : RowEmitPlusResidual mem laws config key)
    (timerRowUnsent : TimerRowUnsentPlus mem laws config key) :
    Phase4TimersPlus mem laws config key :=
  phase_four_timers_plus
    (prepareStepPlus_of_plus_inputs tickDeferred idleRestart
      rowEmitResidual timerRowUnsent)

/-! ### Live Phase-4 Producer Bridges (`IdleRestart`, `HeldFuture`, & `MeetsRfc`) -/

/-- `IdleRestartReceiptPlus`, from `TcpLayerTopTimersIdleRestart.idleRestartReceipt_plus`. -/
theorem idleRestartReceiptPlus : IdleRestartReceiptPlus mem laws config key := by
  intro s cs l h i row restarted back plan now hRel hR hPlus hnb hdue hslot hmut hclk _ _ _
    hplan hpos hrun
  exact TcpLayerTopTimersIdleRestart.idleRestartReceipt_plus now hRel hR hPlus hnb hdue hslot hmut
    hclk hplan hpos hrun

/-- Record the pacing expiry without recording a retransmission timeout. -/
theorem heldFuturePlus :
    SelectedTickReceiptPlus (mem := mem) laws config key
      (fun row now => TcpLayerTopTimersTickRtoOk.TickHeldDeferred row now ∧
        ¬ TcpLayerTopTimersTickRtoOk.DeferredDeadlineDue row now)
      (some fun es => ∀ nm pair t,
        TcpLayerTopTimersTickCloseLog.closeEv nm pair (.timerExpired t) ∉ es) := by
  intro s s' cs l h i r closed rel reads rows notBefore dueBefore present guard tick
  have inv := TcpLayerTopTimersTickSlot.slotInv_of_invs rel.clock_inv rel.host_queue
    rows.1 notBefore dueBefore present
  have four := TcpLayerTopTimersTickRelCalm.hasFourTuple_of_due inv (Or.inl guard.1.1.2.1)
  obtain ⟨_, back, read, readMut⟩ := laws.rows.1 s.rows i
  have mutable : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows i = ok (some r, back) := by
    obtain ⟨_, _, _, slotRead⟩ := present
    rw [read] at slotRead; rw [readMut, ok_inj slotRead]
  obtain ⟨row1, run⟩ := TcpLayerTopTimersTickRelCalm.output_tick_exists
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    s.clock inv four
  have bumped := (TcpLayerTopTimersTickHost.output_tick_bumped
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    r s.clock).trans run
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, live⟩ := inv.slot_wf
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, inc, last, _, _⟩ :=
    live four
  have notTimeWait := TcpLayerTopTimersTickHeldFuture.no_timeWait_of_rowReads_deferred
    (rows.reads present last) guard.1.2
  obtain ⟨out, _, kept, atNow, own, timed, ⟨cs', reads', rows', nb', due', other, recStep⟩, -, -, -⟩ :=
    TcpLayerTopTimersTickHeldFuture.tick_row_out_held_future_with_last
      rel reads rows.1 notBefore dueBefore rfl present mutable guard.1 guard.2 notTimeWait bumped tick
  refine ⟨out, _, ?_, kept, atNow, own, cs', reads', ⟨rows', recStep rows.2⟩,
    nb', due', other, timed⟩
  intro nm pair t present
  have eq := List.mem_singleton.mp present
  cases eq

end PrepareStepPlusAndPhase4TimersPlus

#print axioms step_clock_plus
#print axioms clear_deferred_keeps_plus
#print axioms unblocked_step_plus
#print axioms unblocked_records_preserved
#print axioms deferred_reset_plus
#print axioms emit_reset_plus
#print axioms unsent_reset_plus
#print axioms prepare_selected_reset_plus
#print axioms prepare_owed_reset_step_plus
#print axioms timerResetColdFallback_plus
#print axioms offer_reset_plus
#print axioms offer_tail_reset_or_quiet_plus
#print axioms deferred_row_plus
#print axioms timerRowDeferred_plus
#print axioms rowRecords_tick_calm
#print axioms tick_row_out_calm_plus
#print axioms tick_row_out_ecn_release_plus
#print axioms tick_row_out_backoff_plus
#print axioms tick_row_due_records_plus
#print axioms offer_after_tick_records_plus
#print axioms offer_due_records_plus
#print axioms dueOfferPlus_of_plus_inputs
#print axioms seat_syn_iss_rowRecords
#print axioms restart_after_idle_rowRecords
#print axioms offer_tail_single_pass_plus
#print axioms offer_tail_records_plus
#print axioms offer_row_records_plus
#print axioms offer_row_records_at_prior_plus
#print axioms prepare_records_of_empty_queue_offers_at_prior_plus
#print axioms prepare_records_of_deferred_owed_offers_at_prior_plus
#print axioms prepare_records_of_offers_at_prior_plus
#print axioms prepare_none_continuations_plus
#print axioms sent_preserves_path_and_cmss
#print axioms timer_row_emit_plus
#print axioms progress_step_of_prepare_step_plus
#print axioms phase_four_timers_plus
#print axioms prepareStepPlus_of_plus_inputs
#print axioms phaseFourTimersPlus_of_plus_inputs
#print axioms idleRestartReceiptPlus
#print axioms heldFuturePlus

end TcpLayerTopRowsInvPlusPrepare
