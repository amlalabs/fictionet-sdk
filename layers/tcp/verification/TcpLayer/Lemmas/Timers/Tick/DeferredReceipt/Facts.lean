import TcpLayer.Lemmas.Row.Reads.Frame
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok
import TcpLayer.Lemmas.Row.DeferredOrigin.Native
import TcpLayer.Lemmas.Row.Recovery
import TcpLayer.Lemmas.RowsInvPlus.Timers
import TcpLayer.Lemmas.RowsInvPlus.Returns
/-! # Phase 4 (`TcpLayerTopTimersTickDeferredReceipt`): waiting deferred first-send tick receipts

Closes the `unheld` (`TickDeferredDue`) and `heldExpiry` (`TickHeldDeferred ∧ DeferredDeadlineDue`)
branches of `TcpLayerTopTimersTickRtoOk.TickDeferredReceipt` for every waiting deferred
first-segment case:
* deferred open-window data/FIN (`una = max > iss`, `window ≠ 0`) — backoff and R2 abort close;
* deferred SYN / SYN-ACK (`una = max = iss`) — backoff, R2 abort close, passive `SYN-RECEIVED`
  return to `LISTEN` (kept and conflict-closed), and reopened `SYN-RECEIVED` return to `TIME-WAIT`
  (kept and immediate 2 MSL close);
* deferred zero-window probe (`una = max > iss`, `window = 0`, whether `probe_since` is finite or
  `FAR` and whether `probe_answered` is `Yes` or `No`) — backoff and R2 abort close.

Both `unheld` and `heldExpiry` share the unified post-ECN-release `retransmit_timeout` core.
Every live `RowMatchesInc` update uses `TcpLayerTopFrame.rowMatchesInc_step` /
`rowMatchesInc_row_step`.

The theorems are cleanly parameterized on `TcpLayerTopRowRecovery.RowRecovery` together with the
three missing deferred-origin invariants (`DeferredOriginFacts`: unheld armed retransmit timer
implies `first_handoff = .Deferred`, deferred origin `syn`/`probe`/finiteness sync, and prefix
SYN-origin sync), leaving `heldFuture` explicitly parameterized pending the `ecn_sync` /
`EceTimerOk` vs `.timerExpired` pacing-release design ruling.
-/

/-! The parts, each its own module:

- `TcpLayerTopTimersTickDeferredReceiptFacts`: DeferredOriginFacts and DeferredHostInputs
- `TcpLayerTopTimersTickDeferredReceiptStall`: probes, RTO stall and count for a waiting deferred handoff
- `TcpLayerTopTimersTickDeferredReceiptR2`: the R2 conditions, the close and the return to LISTEN of a deferred handoff
- `TcpLayerTopTimersTickDeferredReceiptBackoffRfc`: the backoff entries and rto_sync of a deferred handoff
- `TcpLayerTopTimersTickDeferredReceiptShape`: the unified native tick shape for unheld and heldExpiry
- `TcpLayerTopTimersTickDeferredReceiptKeep`: the records each retransmit_timeout branch keeps
- `TcpLayerTopTimersTickDeferredReceiptR2Abort`: the R2 abort branch
- `TcpLayerTopTimersTickDeferredReceiptReturnListen`: the return-to-LISTEN branch
- `TcpLayerTopTimersTickDeferredReceiptReturnTw`: the return-to-TIME-WAIT branch
- `TcpLayerTopTimersTickDeferredReceiptWaiting`: the waiting row fields and the backoff log they keep
- `TcpLayerTopTimersTickDeferredReceiptBackoffRmi`: RowMatchesInc after a deferred backoff
- `TcpLayerTopTimersTickDeferredReceiptBackoffRecords`: RowRecords after a deferred backoff
- `TcpLayerTopTimersTickDeferredReceiptBackoff`: the backoff branch
- `TcpLayerTopTimersTickDeferredReceiptReceipts`: the ready receipt and the exported unheld, heldExpiry and TickDeferredReceipt constructors
-/

/-! # TcpLayerTopTimersTickDeferredReceipt: DeferredOriginFacts and DeferredHostInputs -/

open Aeneas Aeneas.Std Result

open fictionet_layer_tcp

open Machines Machines.Calls

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

open TcpLayerTopInv

open TcpLayerTopFrame

open TcpLayerTopRowRecovery (RowRecovery)

open TcpLayerTopTimersTickSlot

open TcpLayerTopTimersTickFrame

open TcpLayerTopTimersTickTake

open TcpLayerTopTimersTickHost

open TcpLayerTopTimersTickLogParts (awaitsAt_append_conns names_subset_append)

open TcpLayerTopTimersTickCalmIdle (IdleKept IdleNoClose idleKept_fields ne_closed_of_ft
  ne_listen_of_ft)

open TcpLayerTopTimersTickCalmTail (slotInv_tick_tail tick_ack_cases)

open TcpLayerTopTimersTickCloseLog (closeEv closeEvs_frame closeEvs_prs closeEntry_time
  closeEntry_quiet toHostLog_closeEvs)

open TcpLayerTopTimersTickCloseRel (closeEntries closeEntries_close proj_closeEntries
  tick_close_rel_with_timing)

open TcpLayerTopTimersTickCloseSlot (slotInv_closed)

open TcpLayerTopTimersTickCloseRow (tick_premises bumped_le coldTx_close_row coldRx_close_row
  ringWf_cleared runsInv_cleared)

open TcpLayerTopTimersTickCloseR2Row (idle_kept_shape coldMaskSound_r2_cleared
  coldMaskSound_clearLimitedTransmit tick_tail_closed)

open TcpLayerTopTimersCloseRfc (TimerCloseKind TimerCloseCond timerCloseEntries
  proj_timerCloseEntries endpointTraceUntimed_and_noPending_append_timer_close
  validTraceUntimed_snoc_closed)

open TcpLayerTopTimersAuxRfc (TimerAuxEntry TimerAuxCond NotInRxOrLossReaction
  endpointTraceUntimed_and_noPending_snoc_aux)

open TcpLayerTopTimersRtoRfc (rtoBackoffEntries)

open TcpLayerTopTimersTickRto (clearLimitedTransmit rtoExpiryCount rtoExpiryCount_of_eligible)

open TcpLayerTopTimersTickRtoShape (RtoR2Hit RtoR1Due idleKept_more)

open TcpLayerTopTimersTickRtoRmiLog

open TcpLayerTopTimersTickRtoRmiQuiet

open TcpLayerTopTimersTickReturnRun (R1Hit R2Hit R1Marked TwDue tick_tail_stopped
  marked_restore_saved)

open TcpLayerTopTimersTickReturnRows (r1Reports r1Fresh idleKept_eq r1Hit_of_r2Hit)

open TcpLayerTopTimersTickReturnReads (endInc endInc_eq csEnd closedTL)

open TcpLayerTopTimersTickReturnEnded (retEntries retAll retAll_close retEntries_quiet
  retEntries_time proj_retEntries proto_endInc)

open TcpLayerTopTimersTickReturnListenStep (listenOf retEvs)

open TcpLayerTopTimersTickReturnListenClose (closedOf)

open TcpLayerTopTimersTickReturnListenLog (listenAfter)

open TcpLayerTopTimersTickReturnTwSlot (twOf twOf_of_marked)

open TcpLayerTopTimersTickReturnTwClose (saved_restore_of_slot saved_ends_of_slot)

open TcpLayerTopTimersTickEcnShape (TickEcnRelease cong_clean_of_row tick_ecn_deferred_due
  ended_of_nextStart_listen)

open TcpLayerTopTimersTickEcnRfc (ecn_release_deadlines)

open TcpLayerTopTimersTickRtoOk (TickRowRecordsAfter TickRowRecords TickDeferredDue
  TickHeldDeferred DeferredDeadlineDue SelectedTickReceipt TickDeferredReceipt
  backoffKept backoff_log_kept listen_sync_backoff ack_timer_unacked_backoff
  karn_sync_backoff reopenBody_backoff)

open TcpLayerTopTimersTickRelOut (TickRowOut tick_row_out_of_due backToListen_same
  tickFrame_of_slotUpdate slotSome_of_slotUpdate stateClosed_iff)

open TcpLayerTopTimersTickReturnOut (tick_frame_of_run)

open TcpLayerTopHandshakeSynRecvEndNextListen (listenRow)

open TcpLayerTopHandshakeSynRecvResumed (resumedNext resumedNext_entryTimes incOk_resumedNext)

open TcpLayerTopHandshakeSynRecvEndNextRestoreSlot (incReopens_last_pair)

open TcpLayerTopHandshakeSynRecvEndNextResumed (SavedTw)

open TcpLayerTopHandshakeSynRecvSettle (ListenConflict settle_listen_keep_spec
  settle_listen_close_spec)

open TcpLayerScoreboard (ok_inj)

open TcpLayerTopRowsInvPlus (RowRecords LastRecords RecordsInv SavedEst ReopenKept)

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersTickDeferredReceipt

instance : DecidableEq conn.Answered := fun a b => by
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (by intro h; cases h)

/-! ## Parameterized deferred-origin invariants -/

/-- The three deferred first-handoff invariants read by `retransmit_timeout` when
`send.una = send.max` that are not yet carried by `RowsInv` / `RowRecovery`. -/
structure DeferredOriginFacts {B E : Type} (row : conn.Conn B E) (inc : Inc Msg) : Prop where
  /-- With nothing outstanding and no ECN hold, an armed retransmission timer belongs
  to a waiting deferred first handoff. -/
  unheld_deferred : HasFourTuple row.state → row.send.una = row.send.max →
    row.timers.retransmit ≠ seq.FAR → row.ecn.timer_hold = false →
    row.retrans.first_handoff = .Deferred
  /-- The deferred RTO origin's `syn` field matches the row's SYN state; while the
  retransmission timer is armed its `probe` field matches the zero-window-probe
  state and `retry_since` is finite. -/
  origin_shape : HasFourTuple row.state → row.send.una = row.send.max →
    row.retrans.first_handoff = .Deferred →
    ∃ o, deferredRtoOrigin inc.agreed (entries inc.log) = some o ∧
      o.seq = UInt32.ofNat row.send.una.val ∧
      o.time = row.retrans.retry_since.val ∧
      o.syn = decide (row.send.una = row.send.iss) ∧
      (row.timers.retransmit ≠ seq.FAR →
        o.probe = (if row.send.una ≠ row.send.iss ∧ row.send.window = 0#u64 then
          if row.retrans.probe_since = seq.FAR then none else some row.retrans.probe_since.val
          else none) ∧
        row.retrans.retry_since.val < seq.FAR.val)
  /-- While our SYN is unacknowledged, any earlier deferred origin with nothing
  outstanding was also a SYN origin (matching `BackoffRetry` for `rto_sync`). -/
  deferred_syn_prefix : HasFourTuple row.state → row.send.una = row.send.iss →
    ∀ pre, pre <+: entries inc.log → earliestOutstanding inc.agreed (proj pre) = none →
      ∀ origin, deferredRtoOrigin inc.agreed pre = some origin → origin.syn = true

/-- Per-host deferred-origin inputs carrying `RowRecovery` and `DeferredOriginFacts`
for every live slot against its record's latest incarnation. -/
def DeferredHostInputs {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (s : Tcp M Bf Rn Rw Ow) (cs : Nat → List (Inc Msg)) : Prop :=
  ∀ i row, SlotSome mem s i row → ∀ inc, (cs (slotRecordId i row)).getLast? = some inc →
    RowRecovery row inc ∧ DeferredOriginFacts row inc

#print axioms synAcked_false_iff_una_eq_iss

#print axioms zeroWindowRegime_iff_window_zero

end TcpLayerTopTimersTickDeferredReceipt
