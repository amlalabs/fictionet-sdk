import TcpLayer.Top.Join.RowsKeptResolution
import TcpLayer.Lemmas.Timers.Burst.Host.PrepareRowPayloadBound

/-! Ordinary deferral keeps a prepared row's existing waiter. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostCalls
open TcpLayerStepClock (effNow)
open TcpLayerTopInv TcpLayerTopTimersBurst TcpLayerTopTimersBurstHost TcpLayerTopTimersChosen

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

theorem RowsKept.of_deferred
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
    {before prepared after : Tcp M Bf Rn Rw Ow} {origin : Tcp M Bf Rn Rw Ow}
    {events : List (CallsEv Msg)} {history : List LayerEv}
    {now : U64} {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    (held : RowsKept mem origin prepared)
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu before events history)
    (prep : (tcpTakes mem).LayerInst.prepare before now = ok (some hd, prepared))
    (run : (tcpTakes mem).LayerInst.deferred prepared now = ok after) :
    RowsKept mem origin after := by
  obtain ⟨_, _, chosen⟩ := prepare_retry_flight_spec now rel prep
  exact held.of_deferred_chosen laws ((chosen hd rfl).imp_right fun ⟨i, row, selected, present, _⟩ =>
    ⟨i, row, selected, present⟩) run

#print axioms RowsKept.of_deferred

end TcpLayerTopJoin
