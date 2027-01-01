import TcpLayer.Lemmas.Data.General.Classify.Run.ArriveOpenOptionsAdvancingAckWithBackedFin

/-!
# The action of the arrival that closes a LAST-ACK row
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpLayerTopCloseArriveLastAckFinish

variable {deviceMtu : Aeneas.Std.U32}

/-- The shared classifier supplies the processing action of a non-RST
LAST-ACK arrival that closed its selected row. -/
theorem lastAck_closed_action {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (rb : Usize) (key : Std.Array U8 32#usize) (net : TcpProtoSpec.Network)
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    {row final : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : TcpLayerTopDataGeneralClassify.OpenEnv deviceMtu lwB lwE row a p rs)
    {sg : arrive.Seg} {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ce : Bool} {reply : arrive.Reply}
    (bts : Bytes) (arv : Arrival)
    (hseg : TcpLayerTopDataGeneralRxBridge.SegRel sg arv.segment)
    (hrecv : Received net bts (.accept arv.segment))
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hce : ce = true → arv.ce = true)
    (hla : row.state = .LastAck) (hclosed : final.state = .Closed)
    (hrst : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false)
    (hrun : arrive.Conn.arrive_open_general_with bR bM eR eM row sg bytes sack sack_len ce =
      ok (reply, final))
    (hnow : row.now.val < seq.FAR.val) :
    (TcpLayerTopDataGeneralRx.rxVerd row arv.segment ≠ .rejectSendAck ∧
      TcpLayerTopDataGeneralRx.rxVerd row arv.segment ≠ .dropMissingTs) ∧
    (arv.segment.header.flags.rst = false ∧ arv.segment.header.flags.syn = false ∧
      arv.segment.header.flags.ack = true) ∧
    ∀ ceHon q samp, ActionOk net (tcpLocalConfigOf rb deviceMtu key) a p
      (TcpLayerTopDataGeneralRx.openRx row row.now.val bts arv .process ceHon q samp) := by
  have outcome := TcpLayerTopDataGeneralClassifyRun.classify_general_with
    rb key net lwB lwE env row.now.val bts arv hseg rfl hrecv hdisc hce hrun hnow
  cases outcome with
  | nonProc act ceHon throttled hnone hact hrecv hrow hece hreply hthrottle _ =>
    have hstate : final.state = row.state := by
      rw [hrow.eq]; rfl
    rw [hclosed, hla] at hstate
    cases hstate
  | reset hnone hrecv hseq hreset =>
    rw [hseg.flags, hrst] at hreset
    cases hreset
  | ackStage hverd hflags haction hstep hretransmit _ => exact ⟨hverd, hflags, haction⟩

#print axioms lastAck_closed_action

end TcpLayerTopCloseArriveLastAckFinish
