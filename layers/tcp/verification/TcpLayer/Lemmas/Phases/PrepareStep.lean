import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopPhases

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section Phases

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-! # The four phase instances of `tcp_meets_rfc_of_phases`

Builds `Phase1Handshake`, `Phase2Data`, `Phase3Close` and `Phase4Timers` from
the checked producers, and takes each producer that is not yet checked as a
named argument. The top theorem is
`TcpLayerTopAssemblyDischarges.tcp_meets_rfc_discharged`.

Supplied here by checked producers:

* Phase 1: `ProbeDue` arrivals (`TcpLayerTopHandshakeRowSpecs.arrive_probe_due`),
  `Status` (`TcpLayerTopHandshakeStatusSet.call_status_impl`) and `Set`
  (`TcpLayerTopHandshakeStatusSet.call_set_impl`).
* Phase 2: `Send` (`TcpLayerTopDataSend.call_send`) and `Receive`
  (`TcpLayerTopDataRecv.call_receive`).
* Phase 3: `Close`, `Abort`, `pull`, the decoded group discard and the dispatch
  of every unicast close arrival to its row state
  (`TcpLayerTopCloseArrivalRoute.phase_three_close`).
* Phase 4: `unblocked` (`TcpLayerTopTimersDeferred.unblocked_step`), `wake`
  (`TcpLayerTopTimersWakeStep.wake_step`) and `progress`
  (`TcpLayerTopTimersProgressWrap.progress_step_of_prepare_step`, fed by the
  relation half of `prepare_step`).

Named arguments, each with the module that produces it:

* `icmpArrive`: ICMP error arrivals. Producer
  `TcpLayerTopHandshakeArriveIcmpEnd.arrive_icmp_plus`, which waits on
  `TcpLayerTopHandshakeArriveIcmp`.
* `handshakeTransport`: Phase 1 transport arrivals. Producer
  `TcpLayerTopHandshakeArrivalRoute.arrive_transport_of_decoded` with
  `arrive_phase_one_transport_decoded`, which import the ICMP module above and
  still take `recover` (a `Recoverable` premise for every related state),
  `prepare`, `listenerTimestamp` and the SYN-SENT and SYN-RECEIVED
  continuations (`TcpLayerTopHandshakeSynRecvDispatch.synRecv_dispatch_crossing`
  still has open premises; SYN-SENT has only drop and reset steps).
* `openActive`, `openPassive`: Producers
  `TcpLayerTopHandshakeOpen.call_open_active_impl` and
  `call_open_passive_impl`, which still take `hrec`, the same `Recoverable`
  premise for every related state.
* `dataArrive`: Phase 2 arrivals. Assembly route
  `TcpLayerTopDataPhase.arrive_data_of_general_step`; its general step waits on
  `TcpLayerTopDataGeneralGo` (fresh loss) and the advancing-ACK, retained-FIN
  receive carrier.
* `closeInputs`: the receive continuations of
  `TcpLayerTopCloseArrivalRoute.CloseArrivalInputs` (TIME-WAIT due, stay,
  timer and setting reads, full reset queue, CLOSING, LAST-ACK, and a FIN on an
  open data row).
* `prepare`: `Layer.prepare` with its emit, unsent and deferred continuations
  and the quiet branch. Pieces in `TcpLayerTopTimersProgressWrap`,
  `TcpLayerTopTimersFinished`, `TcpLayerTopTimersQuiet` and
  `TcpLayerTopTimersBurstHost`; the retry path waits on
  `TcpLayerTopTimersTickReturnOut`.
-/

/-! ## Phase 1 -/

/-- ICMP error arrivals (`.Upward (.Error p e)`). -/
def IcmpArrive (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32) : Prop :=
  ∀ {s l h} (now : U64) (p : U8)
    (e : fictionet_interface_datagrams.Errored (Slice U8)),
    TcpTopRel mem laws config key cookieKey deviceMtu s l h →
    ArriveObl mem laws config key cookieKey deviceMtu s l h now (.Upward (.Error p e))

/-! ## Phase 2 -/

/-- Synchronized non-FIN arrivals on an open data row. -/
def DataArrive (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32) : Prop :=
  ∀ {s l h} (now : U64) (b : Bl),
    TcpTopRel mem laws config key cookieKey deviceMtu s l h →
    IsPhase2Arrival mem s b → ArriveObl mem laws config key cookieKey deviceMtu s l h now b

/-! ## Phase 4 -/

/-- `Layer.prepare`: the `prepare_step` field of `Phase4Timers`. -/
def PrepareStep (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32) : Prop :=
  ∀ {s l h} (now : U64),
    TcpTopRel mem laws config key cookieKey deviceMtu s l h →
    let m := tcpTakes mem
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    let Rel := TcpTopRel mem laws config key cookieKey deviceMtu
    ∃ o s' es, m.LayerInst.prepare s now = ok (o, s') ∧
      Rel s' (l ++ es) h ∧ r.At (r.clock l now) es ∧
      (∀ hd, o = some hd → hd.len.val ≤ TcpProtoSpec.maxIpPayload ∧ True ∧
        OnTime r l es (r.clock l now) (r.clock l now) ∧
        (∀ out : Slice U8, out.length = hd.len.val →
          ∃ s'' out' es', m.LayerInst.emit s' now out = ok (s'', out') ∧ out'.length = hd.len.val ∧
            Rel s'' (l ++ es ++ es') (h ++ [.down (.unit hd.requested out'.val)]) ∧
            r.At (r.clock (l ++ es) now) es' ∧
            OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∧
        (∀ f : Nr, ∃ s'' es', m.LayerInst.unsent s' now f = ok s'' ∧
          Rel s'' (l ++ es ++ es') (h ++ [.down (.request hd.requested), .unsent f]) ∧
          r.At (r.clock (l ++ es) now) es' ∧
          OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∧
        (∃ s'' es', m.LayerInst.deferred s' now = ok s'' ∧
          Rel s'' (l ++ es ++ es') h ∧
          r.At (r.clock (l ++ es) now) es' ∧
          OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now))) ∧
      (o = none → OnTime r l es (r.clock l now + 1) (r.clock l now) ∧
        ((∃ s'', m.pull s' now = ok (.Nothing, s'')) →
          (∀ w : U64, m.LayerInst.wake s' = ok w → r.clock l now < w.val →
            ¬ r.Due (l ++ es) (r.clock l now)) ∧
          ∀ w : U64, m.LayerInst.wake s' = ok w → w.val = U64.max →
            r.Recoverable (l ++ es) (r.latest (l ++ es)) → r.Finished (l ++ es)))

end Phases
end TcpLayerTopPhases
