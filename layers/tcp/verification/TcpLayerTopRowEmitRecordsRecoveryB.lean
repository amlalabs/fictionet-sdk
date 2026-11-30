import TcpLayerTopRowEmitRecordsCtx

/-! # TcpLayerTopRowEmitRecordsRecoveryB: `RowRecovery` clauses of the changed row across a row emit -/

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

theorem emit_retrans_origin_sync (C : EmitRecCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (h : RowRecovery row inc) :
    HasFourTuple row'.state → row'.send.una.val < row'.send.max.val →
      earliestRtoPosition (Inc.appendOwn inc [.entry (.sent tx more)]).agreed (entries (Inc.appendOwn inc [.entry (.sent tx more)]).log) = some (UInt32.ofNat row'.send.una.val) ∧
      ordinaryRtoStallSince (Inc.appendOwn inc [.entry (.sent tx more)]).agreed (entries (Inc.appendOwn inc [.entry (.sent tx more)]).log) (UInt32.ofNat row'.send.una.val) =
        some row'.retrans.una_since.val ∧
      row'.retrans.retransmissions.val =
        min (retransmissionTimeouts (Inc.appendOwn inc [.entry (.sent tx more)]).agreed (entries (Inc.appendOwn inc [.entry (.sent tx more)]).log) (UInt32.ofNat row'.send.una.val))
          U8.max := by
  sorry

theorem emit_handoff_sync (C : EmitRecCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (h : RowRecovery row inc) :
    HasFourTuple row'.state → row'.send.una = row'.send.max →
      (row'.retrans.first_handoff = .Deferred →
        ∃ o, deferredRtoOrigin (Inc.appendOwn inc [.entry (.sent tx more)]).agreed (entries (Inc.appendOwn inc [.entry (.sent tx more)]).log) = some o ∧
          o.seq = UInt32.ofNat row'.send.una.val ∧ o.time = row'.retrans.una_since.val ∧
          earliestRtoPosition (Inc.appendOwn inc [.entry (.sent tx more)]).agreed (entries (Inc.appendOwn inc [.entry (.sent tx more)]).log) = some (UInt32.ofNat row'.send.una.val) ∧
          row'.retrans.retransmissions.val =
            min (retransmissionTimeouts (Inc.appendOwn inc [.entry (.sent tx more)]).agreed (entries (Inc.appendOwn inc [.entry (.sent tx more)]).log) (UInt32.ofNat row'.send.una.val))
              U8.max) ∧
      (row'.retrans.first_handoff = .None → deferredRtoOrigin (Inc.appendOwn inc [.entry (.sent tx more)]).agreed (entries (Inc.appendOwn inc [.entry (.sent tx more)]).log) = none) := by
  sorry

theorem emit_deferred_origin (C : EmitRecCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (h : RowRecovery row inc) :
    HasFourTuple row'.state → DeferredOriginRowInv row' (Inc.appendOwn inc [.entry (.sent tx more)]) := by
  sorry

end Emit

end TcpLayerTopRowEmitRecords
