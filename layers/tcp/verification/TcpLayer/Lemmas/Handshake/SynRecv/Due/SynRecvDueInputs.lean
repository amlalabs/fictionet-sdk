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
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Challenge.Count
import TcpLayer.Lemmas.Data.General.Env.Trace.Syn
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.SynRecv.Due.SynRecvProcArmTaken
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.IdleBoundsBackoff
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeArriveBase
open TcpLayerStepClock (effNow)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopHandshakeSynRecvDue

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- Named post-tick continuations of a due sent `SYN-RECEIVED` arrival — collecting the
observer reads and open arms that the four post-tick branches read on the ticked
host `after`. -/
structure SynRecvDueInputs
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32)
    (s : Tcp M Bf Rn Rw Ow) (l : List (CallsEv Msg)) (h : List LayerEv) (now : U64) : Prop where
  /-- Phase 4 `TickRecordInputs` for any due sent `SYN-RECEIVED` row of `s` at `effNow s now`. -/
  tickInputs : ∀ (cs : Nat → List (Inc Msg)) (slot : Usize) (row : conn.Conn Bf Rn),
    HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey) →
    RowsInv mem laws config key cookieKey deviceMtu s cs l →
    SlotSome mem s slot row → row.state = .SynReceived →
    TcpLayerTopTimersTickRtoOk.TickRecordInputs deviceMtu laws config key cs slot row (effNow s now)
  /-- `Layer.prepare` totality for `0 < owed_len` on the ticked host. -/
  prepareAfter : ∀ {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)},
    TcpTopRel mem laws config key cookieKey deviceMtu after l' h →
    0 < after.owed_len.val → (OwesPrepare (tcpTakes mem) after (effNow s now) ∨ HeldBack (tcpTakes mem) after (effNow s now))
  /-- `awaited` arm (`crossing = .Awaited`, taken) on a ticked `SYN-RECEIVED` row. -/
  awaitedTaken : ∀ {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)},
    TcpTopRel mem laws config key cookieKey deviceMtu after l' h →
    after.clock = effNow s now →
    ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
      (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
      (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
      (sy : Syns) (slot : Usize) (current : conn.Conn Bf Rn),
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      ((match dg.delivery with | .Unicast => false | _ => true) ||
        (netSwap (netOf net)).localGroup) = false →
      syns_of dg = ok sy →
      syn_ignored decoded.fields.flags sy net = ok false →
      Tcp.find_for mem after net decoded.fields.source_port decoded.fields.destination_port =
        ok (some slot) →
      SlotSome mem after slot current → current.state = .SynReceived →
      current.incarnation.send_cold.crossing = .Awaited →
      TakenArriveObl mem laws config key cookieKey deviceMtu after l' h (effNow s now) (.Upward (.Transport proto dg))
  /-- `synRecv_dispatch`'s `CrossingOffers` premise on a ticked `SYN-RECEIVED` row. -/
  hco : ∀ {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)} {slot : Usize}
    {current : conn.Conn Bf Rn} {cs' : Nat → List (Inc Msg)} {inc : Inc Msg},
    TcpTopRel mem laws config key cookieKey deviceMtu after l' h →
    HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l') cs' (tcpCookieTags cookieKey) →
    RowsInv mem laws config key cookieKey deviceMtu after cs' l' →
    SlotSome mem after slot current → current.state = .SynReceived →
    (cs' (slotRecordId slot current)).getLast? = some inc →
    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId slot current) current inc →
    TcpLayerTopDataGeneralEnvTrace.CrossingOffers current inc.agreed inc.proto
  /-- `synRecv_dispatch`'s `hnc` premise on a ticked `SYN-RECEIVED` row. -/
  hnc : ∀ {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)}
    {slot : Usize} {current : conn.Conn Bf Rn} {inc : Inc Msg},
    TcpTopRel mem laws config key cookieKey deviceMtu after l' h →
    SlotSome mem after slot current → current.state = .SynReceived →
    current.incarnation.send_cold.crossing ≠ .Awaited →
    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId slot current) current inc →
    (ourSyns inc.proto).any (·.isInitialSyn) = true → (peerSyns inc.proto).any (·.isSynAck) = true
  /-- `synRecv_dispatch`'s challenge-ACK observer facts on a ticked `SYN-RECEIVED` row. -/
  hchallenge : ∀ {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)} {slot : Usize}
    {current : conn.Conn Bf Rn} {inc : Inc Msg},
    TcpTopRel mem laws config key cookieKey deviceMtu after l' h →
    SlotSome mem after slot current → current.state = .SynReceived →
    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId slot current) current inc →
    current.settings.challenge_limit.val = challengeLimitNow tcpEndpointConfig (entries inc.log) ∧
    current.settings.challenge_interval_ms.val = challengeIntervalNow tcpEndpointConfig (entries inc.log) ∧
    current.incarnation.challenge.count.val ≤ TcpLayerTopDataRfcRx.challengeCountSince
      (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc.agreed (entries inc.log)
      current.incarnation.challenge.window_ms.val
  /-- Open `Outcome.process` arm (taken) for a ticked quiet `SYN-RECEIVED` row. -/
  hprocTaken : (SynRecvProcArmTaken cookieKey deviceMtu)
  /-- The selected row still has only its SYN,ACK in flight after the tick. -/
  sendMax : ∀ {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)}
    {slot : Usize} {current : conn.Conn Bf Rn},
    TcpTopRel mem laws config key cookieKey deviceMtu after l' h →
    SlotSome mem after slot current → current.state = .SynReceived →
    current.send.max.val ≤ current.send.iss.val + 1

end TcpLayerTopHandshakeSynRecvDue
