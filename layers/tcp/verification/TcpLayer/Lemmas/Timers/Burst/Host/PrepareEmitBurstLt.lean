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
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Burst.ClearDeferredBurstLt
import TcpLayer.Lemmas.Timers.Burst.Host.PrepareRowPayloadBound
import TcpLayer.Lemmas.Timers.Burst.Host.RefusedPreparedRow
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Burst.Lex6Le
import TcpLayer.Lemmas.Timers.Burst.Sent.Plan.Facts
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Facts.SentCursorTimeout
import TcpLayer.Lemmas.Timers.Burst.TakeOwedBurstLt

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopTimersBurst
open TcpLayerStepClock
  TcpLayerTopTimersBurstRows TcpLayerTopTimersBurstSent TcpLayerTopTimersProgress
open TcpLayerTopTimersWake (far_val)
open TcpLayerTopTimersDeferred (clear_deferred_spec)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec min64_val)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersBurstHost

theorem prepare_emit_burst_lt {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' s'' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (out out' : Slice U8)
    (hRel : TcpTopRel mem laws config key s l h)
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s'))
    (hlen : out.length = hd.len.val)
    (hemit : (tcpTakes mem).LayerInst.emit s' now out = ok (s'', out')) :
    burst mem s'' < burst mem s := by
  change Tcp.write_chosen mem s' now out = ok (s'', out') at hemit
  obtain ⟨hb, hp | ⟨at_, row, hp, ⟨n, hcnt, hbound, hrow⟩, hready⟩⟩ :=
    prepare_some_spec now hd hRel hprep
  · exact lt_of_lt_of_le (write_chosen_reset_burst_lt mem s' s'' now out out' hp hemit) hb
  · exact lt_of_lt_of_le (write_chosen_row_burst_lt mem laws.rows s' s'' now out out' at_ n row
      hp hcnt hbound hrow
      (fun bw out2 hwr => write_ok_of_built _ _ _ _ row s'.built.plan s'.built out out2 bw
        hready.cold_tx_sound hready.tx_ok hready.built_ok (by rw [hlen, hready.len_eq]) hwr)
      (fun row' hsent => sent_burst_lt _ _ _ _ (effNow s' now) (rowAtClock (effNow s' now) row) row' s'.built
        (lt_of_le_of_lt hready.next_max hready.max_lt) hready.max_lt hready.iss_una hready.iss_next
        hready.next_max hready.una_max hready.rto_ge hready.ka_ms_ok hready.ut_ms_ok hready.idle_ok
        (hready.plan_facts.at_clock (effNow s' now)) hsent)
      hemit) hb

theorem prepare_unsent_burst_lt {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' s'' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (f : fictionet_interface_datagrams.SendRefusal)
    (hRel : TcpTopRel mem laws config key s l h)
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s'))
    (hunsent : (tcpTakes mem).LayerInst.unsent s' now f = ok s'') :
    retryBurst mem s'' < retryBurst mem s := by
  change Tcp.refused_chosen mem s' now = ok s'' at hunsent
  obtain ⟨bound, reset | ⟨at_, row, selected, present, ready⟩⟩ :=
    prepare_some_retry_spec now hd hRel hprep
  · have terminal : Tcp.unsent_chosen mem s' now = ok s'' := by
      simpa only [Tcp.refused_chosen, reset] using hunsent
    exact lt_of_lt_of_le
      (retryBurst_lt_of_burst mem (unsent_chosen_reset_burst_lt mem s' s'' now reset terminal)) bound
  · exact lt_of_lt_of_le (refused_prepared_row laws.rows selected present ready hunsent).1 bound

#print axioms prepare_emit_burst_lt
#print axioms prepare_unsent_burst_lt

end TcpLayerTopTimersBurstHost
