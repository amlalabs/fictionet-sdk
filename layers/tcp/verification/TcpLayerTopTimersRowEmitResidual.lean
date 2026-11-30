import TcpLayerTopTimersRowEmitResidualBits
import TcpLayerTopTimersRowEmitResidualPlanFlags
import TcpLayerTopTimersRowEmitResidualRowFlags
import TcpLayerTopTimersRowEmitResidualTos
import TcpLayerTopTimersRowEmitResidualSentPostSpec
import TcpLayerTopTimersRowEmitResidualChangedRows
import TcpLayerTopTimersRowEmitResidualDeadlines
import TcpLayerTopTimersRowEmitResidualChangedNotBefore
import TcpLayerTopTimersRowEmitResidualChangedDue
import TcpLayerTopTimersRowEmitResidualPostSlot
import TcpLayerTopTimersRowEmitResidualObsKept
import TcpLayerTopTimersRowEmitResidualRtoFields
import TcpLayerTopTimersRowEmitResidualRowEcn
import TcpLayerTopTimersRowEmitResidualRcvSync
import TcpLayerTopTimersRowEmitResidualTouchedDefs
import TcpLayerTopTimersRowEmitResidualTouched
import TcpLayerTopTimersRowEmitResidualSynAckTs
import TcpLayerTopTimersRowEmitResidualReopens
import TcpLayerTopTimersRowEmitResidualMinimalDefs
import TcpLayerTopTimersRowEmitResidualAssembly

/-! # `RowEmitResidual` Discharges (`TcpLayerTopTimersRowEmitResidual`)

Discharges the residual obligations of `TcpLayerTopTimersRowEmitInputs.RowEmitStepResidual` /
`RowEmitResidual` on `TcpTopInvPlus` (`RowsInvPlus`), using only `TcpLayerTopFrame.rowMatchesInc_frame`
(zero 61-field `RowMatchesInc` constructors), zero edits to existing modules, and zero shortcuts:

1. **Section 1 (`PlanNoRst`):**
   * `plan_no_rst_bit`: every segment returned by `output.Conn.plan` has `flags.val.testBit 2 = false`.
   * `plan_row_no_rst_bit`: every segment returned by `plan_row` with `flags = 1#u8` has
     `built'.plan.flags.val.testBit 2 = false`.
   * `prepare_row_no_rst_bit`: every `Layer.prepare` step selecting `s'.prepared = .Row at_`
     produces `s'.built.plan.flags.val.testBit 2 = false` unconditionally.
   * `ready_text_no_rst_bit`: `PreparedRowReady` with `0 < built.plan.text.val` directly implies
     `built.plan.flags.val.testBit 2 = false`.

2. **Section 2 (`SentPostSpec`):**
   * `SentPost`: exact post-state readback of `output.Conn.sent` (preserving `ColdMaskSound`,
     `congestion`, `cc`, `ts_offset`, `path_mss`, `r2_syn_ms`, `ecn`, `reopen`, `fin`/`state`,
     `ack`/`edge`/`unacknowledged`/`last_ack_sent`, `persist`, `retransmit`, `idle`/`wake`,
     `owes`, `keep_alive`/`outstanding_since`/`probe_answered`, `ts_bytes`/`ts_bytes_at`).
   * `sent_post_spec`: unconditional proof of `SentPost` on any prepared row execution of
     `output.Conn.sent`.

3. **Section 3 (`PostSlot`):**
   * `changedRows_after_emit`: discharge of all 17 fields of `ChangedRows`.
   * `changedNotBefore_after_emit`: discharge of all 10 fields of `ChangedNotBefore`.
   * `changedDue_after_emit`: discharge of all 9 fields of `ChangedDue`.
   * `post_slot_after_emit`: elimination of `RowEmitStepResidual.post_slot`.

4. **Section 4 (`TouchedFields`):**
   * `emitRealChangedParts_same` & `emit_obs_kept_all`: frame decomposition over `emitChangedParts`
     and all preserved observables (`live`, `obl`, `calls`, `rcv`, `sack`, `cong`, `loss`, `rto`).
   * `rto_sync_after_emit`, `last_send_rto_after_emit`, `rcv_sync_after_emit`, and
     `rowMatchesInc_after_emit_of_minimal` (discharging 45 of 62 `RowMatchesInc` fields via
     `rowMatchesInc_frame`, isolating the remaining 14 write-affected fields in `EmitTouchedResidual`).

5. **Section 5 (`SynAckTsAndReopens`):**
   * `options_ts_of_syn_ack`, `outgoing_ts_of_syn_ack`, `write_syn_ack_ts_iff`: unconditional
     wire Timestamps readback on every `<SYN,ACK>` written by `output.Conn.write`.
   * `syn_ack_ts_after_emit`: discharges retransmitted `<SYN,ACK>` consistency unconditionally,
     leaving only first passive `<SYN,ACK>` agreement.
   * `reopens_ok_after_emit`: preserves `IncReopens` unconditionally on all non-reopened, resumed,
     and non-first-SYN sends, isolating only `ReopenIsnOk` on a reopened initial `<SYN>`.

6. **Section 6 (`ValidSentAndMinimalResidual`):**
   * `isnClockOk_tcp`, `valid_sent_of_minimal`, `sent_obl_of_minimal`, `RowEmitMinimalStep`,
     `RowEmitMinimalResidual`, `rowEmitStepResidual_of_minimal`, `rowEmitStep_of_minimal`,
     and `recordsInv_after_emit_of_sent`.
-/

/-! The parts, each its own module:

- `TcpLayerTopTimersRowEmitResidualBits`: PlanFlagFacts and the flag-bit lemmas
- `TcpLayerTopTimersRowEmitResidualPlanFlags`: the flag facts and no_rst_bit of every plan (ACK, again, limited transmit, new, resend, SYN, open)
- `TcpLayerTopTimersRowEmitResidualRowFlags`: the flag facts of the planned row, the offer, the choose loops and prepare_row
- `TcpLayerTopTimersRowEmitResidualTos`: the TOS and ECT bits prepare_row writes
- `TcpLayerTopTimersRowEmitResidualSentPostSpec`: SentPost, the extended post-state of output.Conn.sent, and sent_post_spec (one module: the spec restates SentPost's matches)
- `TcpLayerTopTimersRowEmitResidualChangedRows`: ChangedRows after the emit
- `TcpLayerTopTimersRowEmitResidualDeadlines`: TIME-WAIT anchor, keep-alive and user-timeout deadlines, SND state and owed replies after a sent entry
- `TcpLayerTopTimersRowEmitResidualChangedNotBefore`: ChangedNotBefore after the emit
- `TcpLayerTopTimersRowEmitResidualChangedDue`: ChangedDue after the emit
- `TcpLayerTopTimersRowEmitResidualPostSlot`: the unconditional post_slot discharge
- `TcpLayerTopTimersRowEmitResidualObsKept`: the observers an emit keeps (Obs.Kept)
- `TcpLayerTopTimersRowEmitResidualRtoFields`: rtoAfter, lastSend, reopens, rto_sync and last_send_rto after the emit
- `TcpLayerTopTimersRowEmitResidualRowEcn`: the row's ECN state after the emit of a prepared row
- `TcpLayerTopTimersRowEmitResidualRcvSync`: rcv_sync and no owed RST after the emit
- `TcpLayerTopTimersRowEmitResidualTouchedDefs`: EmitTouchedResidual: the touched fields the emit leaves to its caller
- `TcpLayerTopTimersRowEmitResidualTouched`: RowMatchesInc after the emit from the minimal residual
- `TcpLayerTopTimersRowEmitResidualSynAckTs`: the SYN,ACK Timestamps readback
- `TcpLayerTopTimersRowEmitResidualReopens`: IncReopens after the emit
- `TcpLayerTopTimersRowEmitResidualMinimalDefs`: ValidTraceUntimed, SentEndpointObl and the minimal residual structures
- `TcpLayerTopTimersRowEmitResidualAssembly`: the row-emit step and RecordsInv from the minimal residual
-/
