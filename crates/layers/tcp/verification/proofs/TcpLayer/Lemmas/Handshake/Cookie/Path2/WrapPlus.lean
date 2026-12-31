import TcpLayer.Lemmas.Handshake.Cookie.Path2.SeatStep
import TcpLayer.Lemmas.RowsInvPlus.Arrive.OpenData.FinishOpenDueUntakenPlus

/-!
# The seated step over the carried relation

A step whose events after the tick are `events` meets `ArriveOblPlus` from the
seated step's `SeatOut` at a witness of the host the tick left with its
records: the take's host related with its records
(`TcpTopInvPlus.of_step`), the arrival's host equal to it up to `TcpObsEq`,
the events composed (`compose_arriveOblPlus_after_events`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopRowsInvPlus

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerCookieListenSplit

variable {M Bf Rn Rw Ow : Type}

/-- `ArriveOblPlus` from the seated step's `SeatOut`. -/
theorem arriveOblPlus_of_seatOut {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s after start : Tcp M Bf Rn Rw Ow} {l events : List (CallsEv Msg)} {h : List LayerEv}
    {now startNow clock : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {sy : Syns} {traffic : U8}
    {cs : Nat → List (Inc Msg)}
    (out : SeatOut mem laws config key cookieKey deviceMtu after cs l events h start startNow clock proto dg
      net bytes sy traffic)
    (records : RecordsInv deviceMtu laws after cs)
    (clockBefore : clock.val =
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (priorAt : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At clock.val events)
    (priorOnTime : OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l events
      clock.val clock.val)
    (publicRun : ∀ r final,
      TcpEffect.takeGeneral mem start net bytes sy traffic startNow deviceMtu = ok (r, final) →
      ∃ sf, Tcp.arrive_ready mem s now (.Upward (.Transport proto dg)) = ok (.Done, sf) ∧
        TcpLayerTopDataGeneralDefs.TcpObsEq mem { sf with flows := final.flows } final ∧
          TcpLayerTopJoin.RowsKept mem after sf fun _ => True) :
    TcpLayerTopArriveOver.ArriveOblOver mem config key cookieKey deviceMtu
      (fun final log crossings => TcpTopInvPlus mem laws config key cookieKey deviceMtu final log crossings ∧
        TcpLayerTopJoin.RedispatchWaits mem after final (log.drop l.length))
      s l h now (.Upward (.Transport proto dg)) := by
  obtain ⟨r, final, suffix, run, related, atTime, onTime, step, retired⟩ := out
  obtain ⟨sf, arrived, obs, rowsKept⟩ := publicRun r final run
  have explained : TcpLayerTopJoin.RetiresWaits mem after sf (events ++ suffix) :=
    (retired.after_reads obs.2.1 obs.2.2).of_suffix
  exact TcpLayerTopRowsInvPlusArriveOpenData.compose_arriveOblPlus_after_events_with now clock _
    clockBefore priorAt priorOnTime arrived obs (TcpTopInvPlus.of_step related step records)
    atTime onTime ⟨rowsKept, explained⟩

end TcpLayerCookieListenSplit
