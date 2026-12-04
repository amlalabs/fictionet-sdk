import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpProtoSpec.SendStream
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Handshake.RowSpecs.CallSetRefused
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.SynRecv.Due.RowsInvOfRowsEquiv
import TcpLayer.Lemmas.Handshake.SynRecv.DuePlus.Observers.SynRecvEstablishedFalse
import TcpLayer.Lemmas.Handshake.SynSent.DuePlus.RowsInvPlusOfRowsEquiv
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard

open Aeneas Aeneas.Std Result

open fictionet_layer_tcp

open Machines Machines.Calls

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeArriveBase

open TcpLayerTopHandshakeSynRecvFront TcpLayerTopHandshakeSynRecvClassifyEnv

open TcpLayerTopHandshakeSynRecvDispatchProc

open TcpLayerTopHandshakeSynRecvConnected (SynRecvRoute)

open TcpLayerTopHandshakeSynRecvDue

open TcpLayerTopHandshakeSynSentDue (rowsInv_of_rowsEquiv)

open TcpLayerTopHandshakeSynSentDuePlus (recordsInv_of_rowsEquiv rowsInvPlus_of_rowsEquiv)

open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge

open TcpLayerTopCloseArriveCommon

open TcpLayerTopCloseArriveUntaken hiding netSwap

open TcpLayerTopHandshakeSynRecvEndNextResumed (SavedTw)

open TcpLayerTopHandshakeRowSpecs (TcpRowsEquiv tcpTopRel_of_rowsEquiv)

open TcpLayerTopTimersTickRelOut (TickFrame TickRowOut)

open TcpLayerStepClock (effNow stepped stepped_clock step_clock_eq)

open TcpLayerTopRowRecovery (RowRecovery)

open TcpLayerTopRowReads (RowReads)

open TcpLayerTopRowPath (RowPathCong)

open TcpLayerTopRowSack (RowSackCong)

open TcpLayerTopRowsInvPlus

open TcpLayerTopRowsInvPlusSteps

open TcpLayerTopRowsInvPlusReturns

open TcpLayerTopFrame

open TcpLayerTopTimersTickCloseLog (closeEv)

open TcpLayerTopTimersTickRtoCond

open TcpLayerTopTimersTickRtoRmiLog

open TcpLayerTopTimersTickRtoRmiQuiet

open TcpLayerTopTimersTickRtoShape

open TcpLayerTopHandshakeSynRecvResumed (resumedNext resumedNext_entries)

open TcpLayerArrive (ok_inj)

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvDuePlus

/-! # `SYN-RECEIVED` due-tick arrival over the carried relation (`TcpLayerTopHandshakeSynRecvDuePlus`)

Carries `TcpTopInvPlus` (`RowsInvPlus` = `RowsInv` + `RecordsInv`: `RowRecovery`,
`RowReads`, `RowPathCong`, `RowSackCong`, and `SavedEst`) across a due
`SYN-RECEIVED` timer tick (`Tcp.tick_row_for_take` during `arrive`) and wires
the resulting post-tick `TcpTopInvPlus` state directly into the `SYN-RECEIVED`
and restored-`TIME-WAIT` continuations:

1. **`tcpTopInvPlus_of_rowsEquiv` & `SYN-RECEIVED` observer discharges**:
   transfers `TcpTopInvPlus` across `TcpRowsEquiv` and discharges `CrossingOffers`,
   `hnc` (`RowReads.crossing_taken`), RFC 5961 `challengeCountSince`
   (`RowReads.challenge_sync`), `unsent_route`'s `hfresh` (`RowReads.unsent_wnd`
   + `RowReads.unsent_crossing`), and `twStay` (`TwStayOpen` from `RecordsInv`)
   directly from `RowsInvPlus` / `TcpTopInvPlus`.
2. **`rowRecords_synRecv_calm_tick` & `lastRecords_synRecv_calm_tick`**:
   carries `RowRecords` and `LastRecords` (`SavedEst`) across the calm-tick
   branch of `Conn::tick` on any `SYN-RECEIVED` row unconditionally.
3. **`rowRecords_synRecv_rto_backoff`**:
   carries `RowRecovery` (`RowRecovery.backoff`), `RowReads` (including
   `CrossingTaken`, `CrossingAwaited`, `AwaitedSyns`, `ReopenedSettled`,
   `FinAckOwed`, `AwaitedFresh`, and `SynRecvMaxLe` across `cwOpt`),
   `RowPathCong`, `RowSackCong`, and `ReopenKept` across an RTO backoff on a due
   sent `SYN-RECEIVED` row with zero `recovery ≠ .Fast` guard.
4. **`SavedTwRecords`, `savedTwRecords_of_reopen`, `rowRecords_restore_time_wait`,
   and `rowRecords_synRecv_ecn_release`**:
   carries `RowRecords` across an R2 return from a reopened `SYN-RECEIVED` row
   to its saved `TIME-WAIT` incarnation (`resumedNext prev inc`, using `SavedEst`
   for `RtoEst` and `SavedTw` for `SND.UNA = SND.MAX` and inactive Karn state),
   and across an unsent `SYN-RECEIVED` ECN timer-hold release (`TickEcnRelease`
   with `first_handoff = .None`).
5. **`synRecv_due_tick_plus` & `synRecv_unsent_due_tick_plus`**:
   upgrades `synRecv_arrival_due_tick` to preserve `RowsInvPlus` and
   `TcpTopInvPlus` across all six reachable branches of `Tcp.tick_row_for_take`
   on a due sent `SYN-RECEIVED` row (idle close, R2 return to `TIME-WAIT`,
   R2 passive return to `LISTEN`, R2 active abort, RTO backoff, and calm tick,
   discharging `SynRetryMatches` unconditionally from `RowsInvPlus`), and
   provides the companion carried tick dispatcher on due unsent `SYN-RECEIVED`
   rows (`send.max = send.iss`).
6. `TickRecordInputs` on sent `SYN-RECEIVED` rows come from `RowsInvPlus` alone
   (`tickRecordInputsCs_of_rowsInvPlus`).
7. **`SynRecvProcArmTakenPlus`, `SynRecvDuePlusInputs`,
   `arrive_synRecv_due_sent_plus`, `synRecv_due_arrive_plus`,
   `synRecv_unsent_route_plus`, and `connected_synRecv_plus`**:
   eliminates `twStay`, `hco`, `hnc`, `hchallenge`, `synRecvUnsentFresh`, and
   the global `RowReads` assumption via carried `TcpTopInvPlus`, while handing
   `TcpTopInvPlus` directly to the post-tick continuations.
-/

/-! The parts, each its own module:

- `TcpLayerTopHandshakeSynRecvDuePlusObservers`: TcpRowsEquiv transfer and the RowsInvPlus observer discharges in SYN-RECEIVED
- `TcpLayerTopHandshakeSynRecvDuePlusCalmTick`: RowRecords and LastRecords across a SYN-RECEIVED calm tick
- `TcpLayerTopHandshakeSynRecvDuePlusRtoBackoff`: RowRecords across a SYN-RECEIVED RTO backoff
- `TcpLayerTopHandshakeSynRecvDuePlusSavedTw`: SavedTwRecords: the R2 return to TIME-WAIT
- `TcpLayerTopHandshakeSynRecvDuePlusEcnRelease`: RowRecords across an unsent TickEcnRelease
- `TcpLayerTopHandshakeSynRecvDuePlusSentDue`: the six-branch sent SYN-RECEIVED due-tick dispatcher
- `TcpLayerTopHandshakeSynRecvDuePlusUnsentSteps`: the unsent SYN-RECEIVED native ticks: quiet, ECN release, deferred retry
- `TcpLayerTopHandshakeSynRecvDuePlusUnsentDue`: the unsent SYN-RECEIVED due-tick dispatcher
- `TcpLayerTopHandshakeSynRecvDuePlusArmTaken`: SynRecvProcArmTakenPlus and its discharge from the go step
- `TcpLayerTopHandshakeSynRecvDuePlusOutcomeTaken`: SYN-RECEIVED from a taken outcome
- `TcpLayerTopHandshakeSynRecvDuePlusInputs`: SynRecvDuePlusInputs and the selected due tick
- `TcpLayerTopHandshakeSynRecvDuePlusSelected`: arrive_synRecv_due_sent_plus and the due arrival
- `TcpLayerTopHandshakeSynRecvDuePlusUnsentQuiet`: the unsent quiet route and calm arrival
- `TcpLayerTopHandshakeSynRecvDuePlusUnsentArrive`: the unsent arrivals: deferred waiting, deferred R2, held future, paced, calm owed
- `TcpLayerTopHandshakeSynRecvDuePlusConnected`: connected_synRecv_plus
-/

/-! # TcpLayerTopHandshakeSynRecvDuePlus: TcpRowsEquiv transfer and the RowsInvPlus observer discharges in SYN-RECEIVED -/

/-! ## Section 1: `TcpRowsEquiv` transfer & `RowsInvPlus` observer discharges -/

/-- Transfer `TcpTopInvPlus` across `TcpRowsEquiv`. -/
theorem tcpTopInvPlus_of_rowsEquiv {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s0 s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (heq : TcpRowsEquiv mem s0 s)
    (H : TcpTopInvPlus mem laws config key s l h) :
    TcpTopInvPlus mem laws config key s0 l h := by
  have rel0 := tcpTopRel_of_rowsEquiv heq H.toRel
  obtain ⟨cs, reads, rowsPlus, nb, due⟩ := H.witness
  exact ⟨rel0.kept, rel0.clock_inv, rel0.host_queue,
    ⟨cs, reads, rowsInvPlus_of_rowsEquiv heq rowsPlus,
      notBeforeInv_of_rowsEquiv heq nb, dueInv_of_rowsEquiv heq due⟩,
    rel0.no_wire_close, rel0.no_rtt_cleared, rel0.open_first⟩

/-- Discharge `unsent_route`'s `hfresh` directly from `TcpTopInvPlus`. -/
theorem synRecv_unsent_fresh_of_plus {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (H : TcpTopInvPlus mem laws config key s l h) :
    ∀ (at_ : Usize) (row : conn.Conn Bf Rn), SlotSome mem s at_ row →
      row.state = .SynReceived → row.send.max = row.send.iss →
      row.recv.edge.val - row.recv.next.val ≤ 65535 ∧
        row.incarnation.send_cold.crossing ≠ .Awaited := by
  obtain ⟨_, _, rowsPlus, _, _⟩ := H.witness
  exact fun at_ row hslot hsr hmax =>
    synRecv_unsent_fresh_of_rowsInvPlus rowsPlus hslot hsr hmax

#print axioms tcpTopInvPlus_of_rowsEquiv

#print axioms synRecv_unsent_fresh_of_plus

end TcpLayerTopHandshakeSynRecvDuePlus
