import TcpLayer.Lemmas.RowsInvPlus
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Lemmas.RowsInvPlus.Kit
import TcpLayer.Lemmas.RowsInvPlus.Steps
import TcpLayer.Lemmas.RowsInvPlus.Timers
import TcpLayer.Lemmas.RowsInvPlus.Returns
import TcpLayer.Lemmas.RowsInvPlus.Syn.Emit
import TcpLayer.Lemmas.RowsInvPlus.Syn.Rto
import TcpLayer.Lemmas.Row.Path.Native
import TcpLayer.Lemmas.Timers.Deferred
import TcpLayer.Lemmas.Timers.Chosen
import TcpLayer.Lemmas.Timers.Reset
import TcpLayer.Lemmas.Timers.Progress.Wrap
import TcpLayer.Lemmas.Timers.ColdReset
import TcpLayer.Lemmas.Timers.Row.Deferred
import TcpLayer.Lemmas.Timers.OfferRow
import TcpLayer.Lemmas.Timers.OfferRow.Inputs
import TcpLayer.Lemmas.Timers.IdleRestart
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok
import TcpLayer.Lemmas.Timers.Tick.RecordInputs
import TcpLayer.Lemmas.Timers.Tick.Residual
import TcpLayer.Lemmas.Timers.Tick.HeldFuture
import TcpLayer.Lemmas.Timers.Row.Emit
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs
import TcpLayer.Lemmas.Timers.Emit.Sent
import TcpLayer.Step.Timers.PrepareCompose
import TcpLayer.Lemmas.Timers.Finished
import TcpLayer.Top.Phases
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.MinimalDefs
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

/-! The parts, each its own module:

- `TcpLayerTopRowsInvPlusPrepareStepClock`: witness-preserving helpers, step_clock, clear_deferred and Layer.unblocked
- `TcpLayerTopRowsInvPlusPrepareResetWrite`: taking, writing, encoding and popping an owed reset
- `TcpLayerTopRowsInvPlusPrepareReset`: the queued and pending reset lifecycle: deferred, emit, unsent, prepare
- `TcpLayerTopRowsInvPlusPrepareOfferReset`: offer_reset and the offer tail's reset or quiet case
- `TcpLayerTopRowsInvPlusPrepareSameFields`: RowRecords from the same row fields
- `TcpLayerTopRowsInvPlusPrepareDeferredRow`: Layer.deferred on a prepared row: the deferred row with reads
- `TcpLayerTopRowsInvPlusPrepareLowerDeferred`: the observers after a lowerDeferred entry
- `TcpLayerTopRowsInvPlusPrepareDeferredPlus`: the unconditional Layer.deferred on Prepared.Row
- `TcpLayerTopRowsInvPlusPrepareTickCalm`: the calm row tick
- `TcpLayerTopRowsInvPlusPrepareTickEcn`: the row tick that releases the ECN hold
- `TcpLayerTopRowsInvPlusPrepareTickBackoff`: the row tick that backs off the retransmission
- `TcpLayerTopRowsInvPlusPrepareReceipts`: the tick receipts: TickRowRecordsPlus and TickDeferredReceiptPlus
- `TcpLayerTopRowsInvPlusPrepareTickDue`: the due row tick and the offer after it
- `TcpLayerTopRowsInvPlusPrepareSeat`: RowRecords after seating the SYN's ISS
- `TcpLayerTopRowsInvPlusPrepareOfferInputs`: OfferRowPlusInputs
- `TcpLayerTopRowsInvPlusPrepareIdleRestart`: RowRecords and the receipt after an idle restart
- `TcpLayerTopRowsInvPlusPrepareOfferTailPlan`: the planned row of the offer tail
- `TcpLayerTopRowsInvPlusPrepareSlotUpdate`: the congestion-control update and the slot update in the connection set
- `TcpLayerTopRowsInvPlusPrepareOfferTail`: offer_tail_single_pass_plus
- `TcpLayerTopRowsInvPlusPrepareOfferRows`: offerTail and Tcp.offer records
- `TcpLayerTopRowsInvPlusPreparePrepareRecords`: Layer.prepare records
- `TcpLayerTopRowsInvPlusPrepareSent`: what output.Conn.sent keeps of the path and the congestion state
- `TcpLayerTopRowsInvPlusPrepareEmitDefs`: the row-emit residual structures and the four-tuple facts
- `TcpLayerTopRowsInvPlusPrepareTimerRowEmit`: Layer.emit and Layer.unsent on a prepared row
- `TcpLayerTopRowsInvPlusPreparePhase4`: PrepareStepPlus, Phase4TimersPlus and the live producer bridges
-/

/-! # TcpLayerTopRowsInvPlusPrepare: witness-preserving helpers, step_clock, clear_deferred and Layer.unblocked -/

open Aeneas Aeneas.Std Result

open fictionet_layer_tcp

open Machines Machines.Calls

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup

open TcpLayerTopInv

open TcpLayerTopRowsInvPlus

open TcpLayerTopRowRecovery (RowRecovery KarnUnsampled RtoEst LastSendLe)

open TcpLayerTopRowReads (RowReads SynSentFresh CrossingTaken CrossingAwaited
  OurSynIss PeerSynIrs UnsentWnd UnsentCrossing AwaitedSyns ReopenedSettled FinAckOwed
  AwaitedFresh SynRecvMaxLe)

open TcpLayerTopRowPath (RowPathCong)

open TcpLayerTopRowSack (RowSackCong)

open TcpLayerTopTimersChosen (deferRow canArmDeferredFirst firstDeferredEvent)
open TcpLayerStepClock (effNow effNow_val stepped stepped_clock step_clock_eq)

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

theorem rmi_same_host_local {Bf' Rn' : Type}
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
          have hli := (hRows.slot_wf i row ((hslot_iff i row).1 hs)).listener
          have hft := (hRows.slot_wf i row ((hslot_iff i row).1 hs)).connected
          refine { (hRows.slot_wf i row ((hslot_iff i row).1 hs)) with
              listener := fun hl => ?_
              connected := fun hf => ?_ }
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
    let es : List (CallsEv Msg) := if TcpLayerStepClock.clockAt now > s.clock then [.clockTick (TcpLayerStepClock.clockAt now).val] else []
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
      ⟨cs, hR', ⟨hRows', hRec'⟩, hnb', hdue'⟩, hRel'.no_wire_close, hRel'.no_rtt_cleared, hRel'.open_first⟩
  exact ⟨hstep, hrows_eq, hclk_eq, heff, hPlus, hR', ⟨hRows', hRec'⟩, hnb', hdue', hAt, hOn⟩

/-- Unconditional `TcpTopInvPlus` preservation across `Tcp.step_clock`. -/
theorem step_clock_plus {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (H : TcpTopInvPlus mem laws config key s l h) :
    let es : List (CallsEv Msg) := if TcpLayerStepClock.clockAt now > s.clock then [.clockTick (TcpLayerStepClock.clockAt now).val] else []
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
    (o : Bool) (c : U8) (h : RowRecords lwE row inc)
    (hlim : (row.cold_mask.val &&& conn.COLD_LIMITED.val) ≠ 0 →
      (c.val &&& conn.COLD_LIMITED.val) ≠ 0)
    (hiw : (c.val &&& conn.COLD_IW.val) = (row.cold_mask.val &&& conn.COLD_IW.val)) :
    RowRecords lwE { row with owes := o, incarnation.cold_mask := c } inc :=
  TcpLayerTopRowsInvPlusSteps.rowRecords_of_append (iwRow := fun h =>
    h.of_same id rfl rfl rfl rfl rfl hiw rfl rfl rfl rfl
      (TcpLayerTopRowIwCount.IwLogKept.rfl _)) (es := []) (limitedEq := hlim) h rfl rfl rfl rfl
    (TcpLayerTopRowsInvPlusSteps.SendColdKept.of_eq rfl) rfl rfl rfl rfl rfl (Nat.le_refl _) rfl
    (fun st => TcpLayerTopRowReads.synSent_of_same h.2.1.syn_sent id id rfl rfl rfl rfl rfl rfl rfl id
      rfl rfl (Nat.le_refl _) rfl rfl rfl id rfl rfl
      (fun os => TcpLayerTopRowReads.ourSynIss_of_send os rfl) rfl rfl id id id (fun _ => id) st)
    rfl rfl rfl id id id id rfl rfl rfl (by simp) (by simp) (by simp) id
    rfl rfl rfl rfl rfl rfl id rfl rfl rfl rfl id rfl rfl rfl rfl rfl rfl

/-- `TcpLayerTopTimersDeferred.walkRow` preserves `RowRecords`. -/
theorem walkRow_rowRecords {Bf' Rn' : Type}
    {eR : core.convert.AsRef Rn' (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn' (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM} (b : Bool) (row : conn.Conn Bf' Rn') {inc : Inc Msg}
    (h : RowRecords lwE row inc) :
    RowRecords lwE (TcpLayerTopTimersDeferred.walkRow b row) inc := by
  have hlim := TcpLayerTopTimersDeferred.walkRow_limited b row
  have hiw := TcpLayerTopTimersDeferred.walkRow_iw b row
  obtain ⟨o, c, heq⟩ := TcpLayerTopTimersDeferred.walkRow_eq b row
  rw [heq] at hlim hiw ⊢
  exact rowRecords_of_owes_cold o c h (fun h0 => by rw [← hlim] at h0; exact h0) hiw

/-- `TcpLayerTopTimersDeferred.walkRow` preserves `LastRecords`. -/
theorem walkRow_lastRecords {Bf' Rn' : Type}
    {eR : core.convert.AsRef Rn' (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn' (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM} (b : Bool) (row : conn.Conn Bf' Rn') {L : List (Inc Msg)}
    (h : LastRecords lwE row L) :
    LastRecords lwE (TcpLayerTopTimersDeferred.walkRow b row) L := by
  have hlim := TcpLayerTopTimersDeferred.walkRow_limited b row
  have hiw := TcpLayerTopTimersDeferred.walkRow_iw b row
  obtain ⟨o, c, heq⟩ := TcpLayerTopTimersDeferred.walkRow_eq b row
  rw [heq] at hlim hiw ⊢
  exact h.of_kept (ReopenKept.of_same rfl rfl) (fun _ _ hr => rowRecords_of_owes_cold o c hr
    (fun h0 => by rw [← hlim] at h0; exact h0) hiw)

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
  have hPlus : TcpTopInvPlus mem laws config key (cleared s t') l h :=
    ⟨hRel0.kept, hRel0.clock_inv, hRel0.host_queue,
      ⟨cs, hreads, ⟨hRows', hRec'⟩, hnb', hdue'⟩, hRel0.no_wire_close, hRel0.no_rtt_cleared, hRel0.open_first⟩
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

#print axioms step_clock_plus

#print axioms clear_deferred_keeps_plus

#print axioms unblocked_step_plus

#print axioms unblocked_records_preserved

end TcpLayerTopRowsInvPlusPrepare
