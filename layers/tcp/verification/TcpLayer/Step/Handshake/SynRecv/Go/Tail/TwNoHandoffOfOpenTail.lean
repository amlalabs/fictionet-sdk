import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Close.Arrive.Fin.Take.ArriveTextFinBoard
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Text.Steps
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Tail.FinTailAck
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Tail.FinWait1FinUnackedOfGo
import TcpLayer.Lemmas.Row.Recovery.Base.DeferredOriginRowInv
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.Scoreboard

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge
open TcpLayerTopDataGeneralGo (tailOwes aogw_go_tail)
open TcpLayerTopDataGeneralOpenBranch (pawsRejects missingStamp ChecksPass)
open TcpLayerTopCloseArriveClosingGoTailAny (pre_text_shape_any)
open TcpLayerTopDataGeneralGo (aogw_go_tail_shape)
open TcpLayerTopDataProcText (ArriveTextOpenPost arrive_text_nofin_open_bytes_spec)
open TcpLayerSackInv (boardOf RunsInv)
open TcpLayerTopDataRunsMem (inBoard)

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynRecvGoTail

section Tail

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

open TcpLayerTopCloseArriveTextSpec (OpenTailState) in
/-- **`RowReads.tw_no_handoff` across the receive tail of an open row** past
the ACK check: a row the tail leaves in TIME-WAIT was in TIME-WAIT or
FIN-WAIT-2, and has no hand-off by its recovery record
(`DeferredOriginRowInv.non_live_no_handoff`,
`DeferredOriginRowInv.fin_acked_no_handoff`); the tail keeps the
retransmission state (`TailKeep.retrans`). -/
theorem twNoHandoff_of_open_tail (lwB : PoolProofs.Lawful iR iM)
    (lwE : PoolProofs.Lawful eR eM)
    {c c2 c5 c6 : conn.Conn B E} {a p rs}
    {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {inc : TcpProtoSpec.HostForm.Inc Msg}
    (env : TcpLayerTopDataGeneralClassify.OpenEnv lwB lwE c a p rs)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hst5 : c5.state = c2.state) (hsend5 : c5.send = c2.send)
    (h : TcpLayerTopRowRecovery.RowRecovery c5 inc) (four : HasFourTuple c5.state)
    (open_ : OpenTailState c5 c6) (k : TcpLayerTopRowRecovery.TailKeep c5 c6) :
    c6.state = .TimeWait → c6.retrans.first_handoff = conn.FirstHandoff.None := by
  intro tw
  rw [k.retrans]
  rcases openTail_timeWait_of open_ (finWait1_fin_unacked_of_go lwB lwE env hgo hst5 hsend5) tw
    with e | f2
  · exact (h.deferred_origin four).non_live_no_handoff (Or.inr (Or.inr (e.symm.trans tw)))
  · exact (h.deferred_origin four).fin_acked_no_handoff f2

#print axioms twNoHandoff_of_open_tail

end Tail
end TcpLayerTopHandshakeSynRecvGoTail
