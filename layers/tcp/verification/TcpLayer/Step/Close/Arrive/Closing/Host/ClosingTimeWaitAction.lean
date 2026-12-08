import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Classify.Run.ArriveOpenOptionsAdvancingAckWithBackedFin
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Scoreboard

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
open TcpLayerArrive (ok_inj bind_ok_inv)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveClosingHost

/-- The shared classifier supplies the processing action of a non-RST
CLOSING arrival that put its selected row in TIME-WAIT. -/
theorem closing_timeWait_action {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (rb : Usize) (key : Std.Array U8 32#usize) (net : TcpProtoSpec.Network)
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    {row final : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : TcpLayerTopDataGeneralClassify.OpenEnv lwB lwE row a p rs)
    {sg : arrive.Seg} {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ce : Bool} {reply : arrive.Reply}
    (bts : Bytes) (arv : Arrival)
    (hseg : TcpLayerTopDataGeneralRxBridge.SegRel sg arv.segment)
    (hrecv : Received net bts (.accept arv.segment))
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hce : ce = true → arv.ce = true)
    (hcl : row.state = .Closing) (htw : final.state = .TimeWait)
    (hrst : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false)
    (hrun : arrive.Conn.arrive_open_general_with bR bM eR eM row sg bytes sack sack_len ce =
      ok (reply, final))
    (hnow : row.now.val < seq.FAR.val) :
    (TcpLayerTopDataGeneralRx.rxVerd row arv.segment ≠ .rejectSendAck ∧
      TcpLayerTopDataGeneralRx.rxVerd row arv.segment ≠ .dropMissingTs) ∧
    (arv.segment.header.flags.rst = false ∧ arv.segment.header.flags.syn = false ∧
      arv.segment.header.flags.ack = true) ∧
    ∀ ceHon q samp, ActionOk (tcpLocalConfigOf rb key) a p
      (TcpLayerTopDataGeneralRx.openRx row row.now.val bts arv .process ceHon q samp) := by
  have outcome := TcpLayerTopDataGeneralClassifyRun.classify_general_with
    rb key net lwB lwE env row.now.val bts arv hseg rfl hrecv hdisc hce hrun hnow
  cases outcome with
  | nonProc act ceHon throttled hnone hact hrecv hrow hece hreply hthrottle _ =>
    have hstate : final.state = row.state := by
      rw [hrow.eq]; rfl
    rw [htw, hcl] at hstate
    cases hstate
  | reset hnone hrecv hseq hreset =>
    rw [hseg.flags, hrst] at hreset
    cases hreset
  | ackStage hverd hflags haction hstep hretransmit _ => exact ⟨hverd, hflags, haction⟩

#print axioms closing_timeWait_action

end TcpLayerTopCloseArriveClosingHost
