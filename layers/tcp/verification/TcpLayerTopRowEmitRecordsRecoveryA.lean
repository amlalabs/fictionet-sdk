import TcpLayerTopRowEmitRecordsCtx

/-! # TcpLayerTopRowEmitRecordsRecoveryA: `RowRecovery` clauses of the changed row across a row emit -/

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

theorem emit_newreno_sync (C : EmitRecCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (h : RowRecovery row inc) :
    HasFourTuple row'.state → row'.send.iss.val < row'.send.max.val →
      (∀ e, newRenoRecoveryEnd (Inc.appendOwn inc [.entry (.sent tx more)]).agreed (entries (Inc.appendOwn inc [.entry (.sent tx more)]).log) = some e →
        e = UInt32.ofNat (row'.congestion.recover.val + 1) ∧
        row'.send.una.val ≤ row'.congestion.recover.val + 1 ∧
        row'.congestion.recover.val + 1 ≤ row'.send.max.val) ∧
      (newRenoRecoveryEnd (Inc.appendOwn inc [.entry (.sent tx more)]).agreed (entries (Inc.appendOwn inc [.entry (.sent tx more)]).log) = none →
        row'.congestion.recover.val + 1 < row'.send.una.val) := by
  sorry

theorem emit_limited_sync (C : EmitRecCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (h : RowRecovery row inc) :
    HasFourTuple row'.state → established (Inc.appendOwn inc [.entry (.sent tx more)]).agreed (Inc.appendOwn inc [.entry (.sent tx more)]).proto = true →
      (lossEpisode (Inc.appendOwn inc [.entry (.sent tx more)]).agreed (entries (Inc.appendOwn inc [.entry (.sent tx more)]).log)).1 = none →
      dupAcks (Inc.appendOwn inc [.entry (.sent tx more)]).agreed (entries (Inc.appendOwn inc [.entry (.sent tx more)]).log) < 3 →
      limitedSent (Inc.appendOwn inc [.entry (.sent tx more)]).agreed (entries (Inc.appendOwn inc [.entry (.sent tx more)]).log) ≤ row'.send_cold.limited_sent.val := by
  sorry

theorem emit_rto_sync (C : EmitRecCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (h : RowRecovery row inc) :
    HasFourTuple row'.state → row'.send.iss.val < row'.send.max.val →
      ∀ rp, rtoRecoveryPoint (Inc.appendOwn inc [.entry (.sent tx more)]).agreed (entries (Inc.appendOwn inc [.entry (.sent tx more)]).log) = some rp →
        rp = UInt32.ofNat (row'.congestion.recover.val + 1) ∧
        row'.send.una.val ≤ row'.congestion.recover.val ∧
        row'.congestion.recover.val + 1 ≤ row'.send.max.val := by
  sorry

theorem emit_syn_resent_timeout (C : EmitRecCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (h : RowRecovery row inc) :
    row'.state = .SynSent →
      1 < ((ourSyns (Inc.appendOwn inc [.entry (.sent tx more)]).proto).filter (·.isInitialSyn)).length →
      row'.congestion.recovery = .Timeout := by
  sorry

theorem emit_rto_est_sync (C : EmitRecCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (h : RowRecovery row inc) :
    RtoEst row' (Inc.appendOwn inc [.entry (.sent tx more)]) := by
  sorry

theorem emit_last_send_sync (C : EmitRecCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (h : RowRecovery row inc) :
    LastSendLe row' (Inc.appendOwn inc [.entry (.sent tx more)]) := by
  sorry

theorem emit_una_since_far (C : EmitRecCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (h : RowRecovery row inc) :
    UnaSinceFar row' := by
  sorry

end Emit

end TcpLayerTopRowEmitRecords
