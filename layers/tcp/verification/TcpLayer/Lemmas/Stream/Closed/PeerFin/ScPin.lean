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
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.Pin
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Entry.SameAckEntryFacts
import TcpLayer.Lemmas.Data.General.Go.Adv.React.AdvSettle
import TcpLayer.Lemmas.Data.General.Go.React.SameAckTailKarn
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Cut
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Stream.Closed.PeerFin.ScPinAdv

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopStreamClosed (RxClosed)
open TcpLayerTopDataProcBurst (optEntry optCwnd)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataGeneralGoAdvReact (burstEs)
open TcpLayerTopDataGeneralGoSameAckFields (eceCut)
open TcpLayerTopCloseArrivePeerFinResidual (pinCong pinCwndRed pinReaction pinEntryRed exitCong)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopStreamClosedPeerFin

variable {Bf Rn : Type}
  {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
  {rR : core.convert.AsRef Rn (Slice assemble.Run)} {rM : core.convert.AsMut Rn (Slice assemble.Run)}
  {lwB : PoolProofs.Lawful bR bM} {lwR : PoolProofs.Lawful rR rM}
  {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}

/-- **The pinned reaction of a peer-`<FIN>` arrival keeps `StreamClosed`** (`pinCong`,
`pinCwndRed`, `pinReaction`): an advancing ACK with or without the SACK entry
(`sc_adv_noEntry`, `sc_adv_entry`), an ACK of nothing new with or without it
(`sc_nonAdv_entry`, `sc_nonAdv_quiet`; no RTT sample there). -/
theorem sc_pin {rs0 : ReceiveState}
    (env : TcpLayerTopDataGeneralClassify.OpenEnv deviceMtu lwB lwR row inc.agreed inc.proto rs0)
    (hm : RowMatchesInc deviceMtu lwB lwR l nm row inc) (hrd : TcpLayerTopRowReads.RowReads deviceMtu row inc)
    (hft : HasFourTuple row.state) (hne : row.state ≠ .TimeWait)
    (hnsr : row.state ≠ .SynReceived) (hncl : row.state ≠ .Closing)
    (hsent : row.state ≠ .SynSent)
    (hest : established inc.agreed inc.proto = true)
    (hiu : row.send.iss.val < row.send.una.val)
    {sg : arrive.Seg} {x : Rx} {m : RecvMore}
    (hseg : TcpLayerTopDataGeneralRxBridge.SegRel sg x.seg)
    (hnd : sg.text ≠ 0#usize ∨ ((sg.flags &&& arrive.FIN) != 0#u8) = true)
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {c2 c' : conn.Conn Bf Rn} {ack : U64}
    (hgo : arrive.Conn.arrive_ack_with bR bM rR rM row sg sack sack_len = ok (.Go, c2))
    (hlift : seq.lift_seq row.send.una sg.ack = ok ack) (hle : ack.val ≤ row.send.max.val)
    (hnew : row.send.una.val < ack.val → acksNew inc.agreed inc.proto x = true)
    (hcong : c'.congestion = c2.congestion)
    (hru : c'.ecn.reduced_until = c2.ecn.reduced_until)
    (hsaved : row.congestion.recovery = .Fast → row.send_cold.loss_flight.val ≤ 1073741821)
    (t : Nat) (optRtt optUrg : Option Nat)
    (hrtt : ¬ row.send.una.val < ack.val → optRtt = none) :
    StreamClosed deviceMtu (network inc.pair) inc.agreed (entries inc.log ++ Entry.received x m ::
      (burstEs t optRtt optUrg (pinCong row c2 c' ack) (pinCwndRed row c2 ack sg) ++
        pinReaction row c2 c' ack sg t)) := by
  obtain ⟨-, -, -, hpinN⟩ := TcpLayerTopCloseArrivePeerFinResidual.pin_facts (c := row)
    (c2 := c2) (c' := c') (ack := ack) (sg := sg) (t := t)
  by_cases hadv : row.send.una.val < ack.val
  · exact sc_pin_adv env hm hrd hft hne hnsr hest hiu hseg hgo hlift hadv hle (hnew hadv) hcong
      hsaved t optRtt optUrg
  · obtain ⟨hoc, hoe⟩ := hpinN hadv
    rw [hoc, hoe, hrtt hadv]
    exact sc_pin_nonAdv env hm hrd hft hne hncl hsent hest hiu hseg hnd hgo hlift hadv hcong hru
      t optUrg

#print axioms sc_pin

end TcpLayerTopStreamClosedPeerFin
