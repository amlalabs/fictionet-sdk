import TcpLayerTopRowEmitRecordsRecoveryA
import TcpLayerTopRowEmitRecordsRecoveryB
import TcpLayerTopRowEmitRecordsRecoveryC
import TcpLayerTopRowEmitRecordsReads

/-! # TcpLayerTopRowEmitRecords: the changed row's `RowRecovery` and `RowReads` across a row emit -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopFrame (Inc.appendOwn appendOwn_log appendOwn_entries appendOwn_proto)
open TcpLayerTopRowsInvPlus (RowsInvPlus)
open TcpLayerTopRowRecovery (RowRecovery KarnBefore KarnAfter RtoEst LastSendLe
  DeferredOriginRowInv UnaSinceFar FlightCover ResentSync)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopTimersBurstHost (PreparedRowReady)
open TcpLayerTopTimersBurstSent (SentCursor)
open TcpLayerTopTimersRowEmit (rowNet SentCorePreserved rowSendMore emitCallsEvs)
open TcpLayerTopTimersRowEmitInputs (emitSendLocal emitAuxNil RowEmitStepResidual)
open TcpLayerTopTimersRowEmitResidual (SentPost PlanFlagFacts HeldBelow)
set_option autoImplicit false

namespace TcpLayerTopRowEmitRecords

section Emit

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
  {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg}
  {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
  {out out' : Slice U8} {seg : TcpProtoSpec.Segment} {tx : Tx} {more : SendMore} {end1 : U64}

/-- **`RowRecovery` of the emitting row after `Layer.emit`.** -/
theorem emit_recovery_after (C : EmitRecCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (h : RowRecovery row inc) :
    RowRecovery row' (Inc.appendOwn inc [.entry (.sent tx more)]) :=
  ⟨emit_newreno_sync C h, emit_limited_sync C h, emit_retrans_origin_sync C h, emit_rto_sync C h,
    emit_handoff_sync C h, emit_syn_resent_timeout C h, emit_karn_before C h, emit_rto_est_sync C h,
    emit_last_send_sync C h, emit_karn_after C h, emit_deferred_origin C h, emit_una_since_far C h,
    emit_flight_cover C h, emit_resent_sync C h⟩

end Emit

#print axioms emit_recovery_after
#print axioms emit_reads_after

end TcpLayerTopRowEmitRecords
