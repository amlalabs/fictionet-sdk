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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Lemmas.Challenge.Count
import TcpLayer.Lemmas.Data.Arrive.Prep.TargetsRowDispatchTcb
import TcpLayer.Lemmas.Data.General.Env.Trace.Syn
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveReadyOfTakeWithCe
import TcpLayer.Lemmas.Handshake.Arrive.Base.CeRoute
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.SynRecv.Arm.Other.Untaken
import TcpLayer.Lemmas.Handshake.SynRecv.Arm.Rst
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.ClassifySynReceived
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Env
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.SendBounds
import TcpLayer.Lemmas.Handshake.SynRecv.Connected
import TcpLayer.Lemmas.Handshake.SynRecv.Dispatch.Proc
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Defs
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Listen.Slot.HostReadsPassiveResetListen
import TcpLayer.Lemmas.Handshake.SynRecv.Env
import TcpLayer.Lemmas.Handshake.SynRecv.Front
import TcpLayer.Lemmas.Handshake.SynRecv.Front.Step
import TcpLayer.Lemmas.Handshake.SynRecv.Open
import TcpLayer.Lemmas.Handshake.SynRecv.Total
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.Frame.Frame
import TcpLayer.Lemmas.Row.Reads.Frame.OfStates
import TcpLayer.Lemmas.Row.Reads.Log
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Effect.Tcp.TransportNetwork

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopDataRfcRx (challengeCountSince)
open TcpLayerTopRowReads (RowReads)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopChallengeWire

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section CoreReadback

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Extract the RFC 5961 challenge window count bound from `RowReads` on any
four-tuple row. -/
theorem challengeCount_of_rowReads {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (rb : Usize) (key : Std.Array U8 32#usize)
    (reads : RowReads deviceMtu row inc) (four : HasFourTuple row.state) :
    row.incarnation.challenge.count.val ≤
      challengeCountSince (tcpLocalConfigOf rb deviceMtu key) inc.agreed (entries inc.log)
        row.incarnation.challenge.window_ms.val :=
  (reads.challenge_sync four).2 rb key

/-- Full 3-conjunct challenge-ACK triple (`challenge_limit`, `challenge_interval_ms`,
and `challenge.count ≤ challengeCountSince`) from `RowMatchesInc` and `RowReads`. -/
theorem challengeTriple_of_rowReads
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {L : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (rb : Usize) (key : Std.Array U8 32#usize)
    (hm : RowMatchesInc deviceMtu lwB lwE L nm row inc)
    (reads : RowReads deviceMtu row inc) (four : HasFourTuple row.state) :
    row.settings.challenge_limit.val = challengeLimitNow tcpEndpointConfig (entries inc.log) ∧
    row.settings.challenge_interval_ms.val = challengeIntervalNow tcpEndpointConfig (entries inc.log) ∧
    row.incarnation.challenge.count.val ≤
      challengeCountSince (tcpLocalConfigOf rb deviceMtu key) inc.agreed (entries inc.log)
        row.incarnation.challenge.window_ms.val :=
  ⟨hm.settings_reads.2.1, hm.settings_reads.2.2.1,
    challengeCount_of_rowReads rb key reads four⟩

/-- Moving a row's clock forward preserves `RowReads` against the same incarnation. -/
theorem rowReads_of_now_bump {row : conn.Conn Bf Rn} {inc : Inc Msg} {now' : U64}
    (reads : RowReads deviceMtu row inc) (hle : row.now.val ≤ now'.val) :
    RowReads deviceMtu { row with now := now' } inc :=
  TcpLayerTopRowReads.RowReads.frame reads [] (by parts_same) [] (by xparts_same)
    TcpLayerTopRowReads.RObs.all (TcpLayerTopRowReads.RObs.kept_of_eq rfl _)
    TcpLayerTopRowReads.allStates (TcpLayerTopRowReads.mem_allStates _) (by reads_rest)

end CoreReadback

#print axioms challengeCount_of_rowReads
#print axioms challengeTriple_of_rowReads
#print axioms rowReads_of_now_bump
end TcpLayerTopChallengeWire
