import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Row.DeferredOrigin.Native
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Scoreboard

/-! # Phase 4 (`TcpLayerTopTimersTickDeferredReceipt`): waiting deferred first-send tick receipts

The `unheld` (`TickDeferredDue`) and `heldExpiry` (`TickHeldDeferred ∧ DeferredDeadlineDue`)
branches for every waiting deferred first-segment case:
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
SYN-origin sync), leaving `heldFuture` explicitly parameterized (`ecn_sync` /
`EceTimerOk` vs `.timerExpired` pacing release).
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
- `TcpLayerTopTimersTickDeferredReceiptReceipts`: the ready receipt and the exported unheld and heldExpiry receipts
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












open TcpLayerTopTimersCloseRfc (TimerCloseKind TimerCloseCond timerCloseEntries
  proj_timerCloseEntries validTraceUntimed_snoc_closed)

open TcpLayerTopTimersAuxRfc (TimerAuxEntry TimerAuxCond NotInRxOrLossReaction
  endpointTraceUntimed_and_noPending_snoc_aux)

open TcpLayerTopTimersRtoRfc (rtoBackoffEntries)

open TcpLayerTopTimersTickRto (clearLimitedTransmit rtoExpiryCount rtoExpiryCount_of_eligible)



open TcpLayerTopTimersTickRtoRmiQuiet




















open TcpLayerScoreboard (ok_inj)


set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersTickDeferredReceipt

instance : DecidableEq conn.Answered := fun a b => by
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (by intro h; cases h)

/-! ## Parameterized deferred-origin invariants -/

/-- With the window open, or our SYN not acknowledged, no probe is answered. -/
theorem probesAnswered_false_of_open {deviceMtu : Aeneas.Std.U32} {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {nm : Nat} {l : List (CallsEv Msg)} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (matched : RowMatchesInc deviceMtu lwB lwE l nm row inc) (four : HasFourTuple row.state)
    (live : row.state ≠ .TimeWait) (open_ : ¬ (row.send.una ≠ row.send.iss ∧ row.send.window = 0#u64)) :
    probesAnswered inc.agreed inc.proto = false := by
  by_contra answered
  obtain ⟨zero, marked⟩ := ((matched.alive_sync four).2.2.1 live).mpr (by simpa using answered)
  exact open_ ⟨fun syn => (nomatch (matched.syn_probe_unanswered four syn).symm.trans marked), zero⟩

/-- The three deferred first-handoff facts read by `retransmit_timeout` when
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

variable {M Bf Rn Rw Ow : Type}

/-- Per-host deferred-origin inputs carrying `RowRecovery` and `DeferredOriginFacts`
for every live slot against its record's latest incarnation. -/
def DeferredHostInputs (mem : memory.Memory M Bf Rn Rw Ow)
    (s : Tcp M Bf Rn Rw Ow) (cs : Nat → List (Inc Msg)) : Prop :=
  ∀ i row, SlotSome mem s i row → ∀ inc, (cs (slotRecordId i row)).getLast? = some inc →
    RowRecovery row inc ∧ DeferredOriginFacts row inc ∧ TcpLayerTopRowReads.FinPastIss row

#print axioms synAcked_false_iff_una_eq_iss

#print axioms zeroWindowRegime_iff_window_zero

end TcpLayerTopTimersTickDeferredReceipt
