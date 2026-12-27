import TcpLayer.Lemmas.Timers.Burst.Sent.CursorSteps.SentIdleFacts
import TcpLayer.Lemmas.Timers.Tick.Residual.DeferredHostInputsOfRowsInvPlus

/-! # The clocks of a held row with no flight (`QuietClocks`) -/

open Aeneas Aeneas.Std
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopTimersBurstSent

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

theorem QuietClocks.of_slot {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (rel : TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    {i : Usize} {row : conn.Conn Bf Rn} (slot : SlotSome mem s i row) (live : HasFourTuple row.state) :
    QuietClocks row := by
  obtain ⟨_, reads, rows, _, _⟩ := rel.witness
  obtain ⟨inc, last, _, _⟩ := ((rows.1.slot_wf i row slot).connected live).matched
  exact ⟨(TcpLayerTopTimersTickResidual.deferredOriginFacts_of_rowsInvPlus reads rows slot last).unheld_deferred live,
    ((rows.recovery slot last).deferred_origin live).idle_probe_far⟩

end TcpLayerTopTimersBurstSent
