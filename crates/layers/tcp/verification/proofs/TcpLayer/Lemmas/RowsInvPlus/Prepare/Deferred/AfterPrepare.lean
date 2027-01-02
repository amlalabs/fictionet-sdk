import TcpLayer.Lemmas.Queue.RowSent
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Deferred.Plus
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Reset.AfterPrepare
import TcpLayer.Lemmas.Timers.Burst.Host.PrepareRowPayloadBound

/-! # `Layer::deferred` on what `prepare` chose, with its log steps named -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus

set_option autoImplicit false

namespace TcpLayerTopRowsInvPlusPrepare

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}

/-- The layer below did not take what `prepare` chose. That `prepare` kept the invariant (`planned`)
supplies the facts on the plan; the log and the history that grow may be others (`ready`). -/
theorem deferred_after_prepare_plus {priorConfig : TcpHostConfig} {s chosen : Tcp M Bf Rn Rw Ow} {l es after : List (CallsEv Msg)}
    {h crossed : List LayerEv} (now : U64) {hd : fictionet_core.layer.Header Rd}
    (H : TcpTopInvPlus mem laws priorConfig key cookieKey deviceMtu s l h)
    (prepared : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, chosen))
    (planned : TcpTopInvPlus mem laws priorConfig key cookieKey deviceMtu chosen (l ++ es) h)
    (ready : TcpTopInvPlus mem laws config key cookieKey deviceMtu chosen after crossed) :
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    ∃ next, (tcpTakes mem).LayerInst.deferred chosen now = ok next ∧
      TcpTopInvPlus mem laws config key cookieKey deviceMtu next (after ++ deferredSteps mem chosen now) crossed ∧
      r.At (r.clock after now) (deferredSteps mem chosen now) ∧
      OnTime r after (deferredSteps mem chosen now) (r.clock after now) (r.clock after now) ∧
      OwedAfter laws chosen next after (deferredSteps mem chosen now) := by
  obtain ⟨-, reset | ⟨at_, _, selected, -⟩⟩ :=
    TcpLayerTopTimersBurstHost.prepare_some_spec now hd H.toRel prepared
  · exact (resetAfterPrepare_plus now hd H prepared reset ready).2.2.2
  · obtain ⟨next, run, kept, atTime, onTime⟩ := timerRowDeferred_plus now hd at_ H prepared selected planned ready
    exact ⟨next, run, kept, atTime, onTime, .stays (TcpLayerQueue.stays_of_deferred selected run)⟩

end TcpLayerTopRowsInvPlusPrepare
