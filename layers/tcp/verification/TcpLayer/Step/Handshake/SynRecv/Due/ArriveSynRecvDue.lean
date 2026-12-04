import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.SynRecv.Connected
import TcpLayer.Lemmas.Handshake.SynRecv.Due.ArriveSynRecvDueSentCs
import TcpLayer.Lemmas.Handshake.SynRecv.Due.SettleListenEquiv
import TcpLayer.Lemmas.Handshake.SynRecv.Due.SynRecvProcArmTaken
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Rel.Out
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.IdleBoundsBackoff

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeSynRecvFront TcpLayerTopHandshakeSynRecvClassifyEnv
open TcpLayerTopHandshakeSynRecvConnected (SynRecvRoute)
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge
open TcpLayerTopHandshakeRowSpecs (TcpRowsEquiv tcpTopRel_of_rowsEquiv)
open TcpLayerTopCloseArriveUntaken (NetMatches SameRows find_for_conn_ends below_transport_eq find_for_congr_ok)
open TcpLayerTopTimersTickRelOut (TickFrame)
open TcpLayerStepClock (effNow stepped stepped_clock step_clock_eq)

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynRecvDue

open TcpLayerArrive (ok_inj)

/-- Legacy `TickRecordInputs` wrapper around `synRecv_arrival_due_tick_cs`. -/
theorem synRecv_arrival_due_tick {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s0 : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    {slot : Usize} {row : conn.Conn Bf Rn} {eff : U64}
    (hRel : TcpTopRel mem laws config key s0 l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s0 cs l)
    (hNB : NotBeforeInv mem laws s0 cs l)
    (hDue : DueInv mem laws s0 cs l)
    (hclk : s0.clock = eff)
    (hslot : SlotSome mem s0 slot row)
    (hsr : row.state = .SynReceived)
    (hsent : row.send.iss.val < row.send.max.val)
    (hwake : row.timers.wake.val ≤ eff.val ∧ row.timers.wake < seq.FAR)
    (hinputs : TcpLayerTopTimersTickRtoOk.TickRecordInputs laws config key cs slot row eff) :
    ∃ closed after current events cs',
      Tcp.tick_row_for_take mem s0 slot eff = ok (closed, after) ∧
      TickFrame mem s0 after slot ∧
      SlotSome mem after slot current ∧
      TcpTopRel mem laws config key after (l ++ events) h ∧
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog (l ++ events)) cs' ∧
      RowsInv mem laws config key after cs' (l ++ events) ∧
      NotBeforeInv mem laws after cs' (l ++ events) ∧
      DueInv mem laws after cs' (l ++ events) ∧
      (tcpHostForm config.receive_bytes key).At eff.val events ∧
      OnTime (tcpHostForm config.receive_bytes key) l events eff.val eff.val ∧
      SynRecvDueTickOutcome row eff closed current :=
  synRecv_arrival_due_tick_cs hRel hR hRows hNB hDue hclk hslot hsr hsent hwake
    (hinputs.toCs l hRows hslot)

/-- **Main theorem (sent `<SYN,ACK>`):** legacy `SynRecvDueInputs` wrapper around
`arrive_synRecv_due_sent_cs`. -/
theorem arrive_synRecv_due_sent {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    (rel : TcpTopRel mem laws config key s l h)
    (prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (inputs : SynRecvDueInputs mem laws config key s l h now) :
    SynRecvRoute mem laws config key s l h now
      (fun row => row.send.iss.val < row.send.max.val ∧
        row.timers.wake.val ≤ max (callTime now) s.clock.val ∧ row.timers.wake < seq.FAR) :=
  arrive_synRecv_due_sent_cs rel prepare
    { tickInputs := fun cs slot row reads rows hslot hsr =>
        (inputs.tickInputs cs slot row reads rows hslot hsr).toCs l rows hslot
      twStay := inputs.twStay
      twChallenge := inputs.twChallenge
      twTakenEmptyQueue := inputs.twTakenEmptyQueue
      prepareAfter := inputs.prepareAfter
      awaitedTaken := inputs.awaitedTaken
      hco := inputs.hco
      hnc := inputs.hnc
      hchallenge := inputs.hchallenge
      hprocTaken := inputs.hprocTaken
      sendMax := inputs.sendMax }

/-- **Wrapper matching `connected_synRecv_of_routes`'s `due` parameter verbatim:**
dispatches unsent rows (`send.max ≤ send.iss`) to `unsent` and sent due rows to
`arrive_synRecv_due_sent`. -/
theorem arrive_synRecv_due {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    (rel : TcpTopRel mem laws config key s l h)
    (prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (unsent : SynRecvRoute mem laws config key s l h now
      (fun row => row.send.max.val ≤ row.send.iss.val))
    (inputs : SynRecvDueInputs mem laws config key s l h now) :
    SynRecvRoute mem laws config key s l h now
      (fun row => row.timers.wake.val ≤ max (callTime now) s.clock.val ∧ row.timers.wake < seq.FAR) := by
  intro proto dg src dst net bytes decoded sy slot row haddr hnet hbytes hdec hunicast
    hsy hign hfind hslot hsr hwake
  by_cases hsent : row.send.iss.val < row.send.max.val
  · exact arrive_synRecv_due_sent rel prepare inputs proto dg src dst net bytes decoded sy slot row
      haddr hnet hbytes hdec hunicast hsy hign hfind hslot hsr ⟨hsent, hwake⟩
  · exact unsent proto dg src dst net bytes decoded sy slot row haddr hnet hbytes hdec hunicast
      hsy hign hfind hslot hsr (Nat.le_of_not_gt hsent)

#print axioms synRecv_arrival_due_tick
#print axioms arrive_synRecv_due_sent
#print axioms arrive_synRecv_due

end TcpLayerTopHandshakeSynRecvDue
