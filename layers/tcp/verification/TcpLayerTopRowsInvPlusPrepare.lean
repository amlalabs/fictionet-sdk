import TcpLayerTopRowsInvPlusPrepareStepClock
import TcpLayerTopRowsInvPlusPrepareResetWrite
import TcpLayerTopRowsInvPlusPrepareReset
import TcpLayerTopRowsInvPlusPrepareOfferReset
import TcpLayerTopRowsInvPlusPrepareSameFields
import TcpLayerTopRowsInvPlusPrepareDeferredRow
import TcpLayerTopRowsInvPlusPrepareLowerDeferred
import TcpLayerTopRowsInvPlusPrepareDeferredPlus
import TcpLayerTopRowsInvPlusPrepareTickCalm
import TcpLayerTopRowsInvPlusPrepareTickEcn
import TcpLayerTopRowsInvPlusPrepareTickBackoff
import TcpLayerTopRowsInvPlusPrepareReceipts
import TcpLayerTopRowsInvPlusPrepareTickDue
import TcpLayerTopRowsInvPlusPrepareSeat
import TcpLayerTopRowsInvPlusPrepareOfferInputs
import TcpLayerTopRowsInvPlusPrepareIdleRestart
import TcpLayerTopRowsInvPlusPrepareOfferTailPlan
import TcpLayerTopRowsInvPlusPrepareSlotUpdate
import TcpLayerTopRowsInvPlusPrepareOfferTail
import TcpLayerTopRowsInvPlusPrepareOfferRows
import TcpLayerTopRowsInvPlusPreparePrepareRecords
import TcpLayerTopRowsInvPlusPrepareSent
import TcpLayerTopRowsInvPlusPrepareEmitDefs
import TcpLayerTopRowsInvPlusPrepareTimerRowEmit
import TcpLayerTopRowsInvPlusPreparePhase4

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
