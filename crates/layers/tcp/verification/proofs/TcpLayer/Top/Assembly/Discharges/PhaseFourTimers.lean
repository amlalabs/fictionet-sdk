import TcpLayer.Lemmas.Timers.Tick.Residual.DeferredHostInputsOfRowsInvPlus
import TcpLayer.Top.Assembly.Discharges.ArrivePhaseOnePlus

/-! # The timer steps of the TCP host, with no premise left

The receipts of a tick on a row whose first handoff was put off, and from them the steps of
`prepare`, `unblocked` and `wake` under the invariant. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostCalls TcpLayerTopInv
open TcpLayerTopRowsInvPlusPrepare

set_option autoImplicit false

namespace TcpLayerTopAssemblyDischarges

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}

/-- The two deferred ticks that log an expiry: the timer runs, or it is held and its deadline has come. -/
theorem selectedDeferredTickReceiptsPlus :
    SelectedDeferredTickReceiptPlus (mem := mem) laws config key cookieKey deviceMtu
      TcpLayerTopTimersTickRtoOk.TickDeferredDue ∧
    SelectedDeferredTickReceiptPlus (mem := mem) laws config key cookieKey deviceMtu
      (fun row now => TcpLayerTopTimersTickRtoOk.TickHeldDeferred row now ∧
        TcpLayerTopTimersTickRtoOk.DeferredDeadlineDue row now) :=
  selectedDeferredTickReceiptsPlus_of_native fun _ reads rows _ _ _ _ selected _ last =>
    ⟨rows.recovery selected last,
      TcpLayerTopTimersTickResidual.deferredOriginFacts_of_rowsInvPlus reads rows selected last,
      ((rows.2.records _ _ selected).last _ last).2.1.fin_past_iss⟩

theorem tickDeferredReceiptPlus :
    TickDeferredReceiptPlus (mem := mem) laws config key cookieKey deviceMtu where
  unheld := selectedDeferredTickReceiptsPlus.1.toSelectedTickReceiptPlus
  heldFuture := heldFuturePlus
  heldExpiry := selectedDeferredTickReceiptsPlus.2.toSelectedTickReceiptPlus

theorem phaseFourTimersPlus : Phase4TimersPlus mem laws config key cookieKey deviceMtu :=
  phaseFourTimersPlus_of_minimal tickDeferredReceiptPlus idleRestartReceiptPlus

end TcpLayerTopAssemblyDischarges

#print axioms TcpLayerTopAssemblyDischarges.phaseFourTimersPlus
