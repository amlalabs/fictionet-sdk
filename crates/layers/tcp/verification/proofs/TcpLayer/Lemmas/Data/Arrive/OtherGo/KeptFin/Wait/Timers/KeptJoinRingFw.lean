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
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Inputs.PeerFinCloseWaitDupOutsideEcn
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Backed.Fin.TakeTextReachesBackedFinWithBytes
import TcpLayer.Lemmas.Data.Arrive.OtherGo.KeptFin.Wait
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.KeptJoinFw
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Go.Text.Urg
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopRowsInvPlus (RowRecords)
open TcpLayerTopDataArriveQuietInputs (open_go_ack_lift)
open TcpLayerTopCloseArrivePeerFin (open_data_has_four_tuple open_data_ack_go_fields)
open TcpLayerTopCloseArrivePeerFinResidual
open TcpLayerTopHandshakeSynRecvEndNextDefs (slotWf_of_rowsInv)
open TcpLayerTopDataGeneralGoTakesText (TakesText TextAckKept)
open TcpLayerTopDataArriveOtherGoKeptFinWait (KeptJoinTextFw)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopDataArriveOtherGoKeptFinWaitTimers

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-- **The receive ring of the CLOSING / TIME-WAIT row** (the FIN-WAIT analog of
`TcpLayerTopDataArriveOtherGoKeptFin.kept_join_ring`): `BackedFinReceiveBytes` keeps the storage
and writes the octets up to the FIN, so the shift and capacity carry and the window to the old
edge fits the free room. -/
theorem kept_join_ring_fw
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {inc : Inc Msg} {rs0 : ReceiveState} {arv : Arrival} {sg : arrive.Seg}
    {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ce : Bool}
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hslot : SlotSome mem s at_ c)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hfin : TcpLayerTopDataGeneralGoTakesText.KeptFinOk c c' sg arv.segment)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hkf1 : TextAckKept c sg)
    (hrfin : c.recv.fin = false)
    (hslice : KeptJoinTextFw laws c arv sg) :
    tcpShiftFor ((bufLaw laws).view c'.recv_buffer.storage).length =
        tcpShiftFor (config.receive_bytes (slotRecordId at_ c)).val ∧
      RingWf (bufLaw laws) c'.recv_buffer ∧
      ((bufLaw laws).view c'.recv_buffer.storage).length = (config.receive_bytes (slotRecordId at_ c)).val ∧
      c'.recv.edge.val - c'.recv.next.val ≤
        ((bufLaw laws).view c'.recv_buffer.storage).length - c'.recv_buffer.len.val := by
  obtain ⟨-, -, -, -, hnext', -, hedge', -, -, -, -, -, _, _, beforeFin, -, -, hb, hring, -⟩ :=
    TcpLayerTopDataArriveOtherGoKeptFinWait.kept_join_step_fw hRows hslot env hseg hrst hsyn hack
      hfin hgo hrun hbytes hkf1 hrfin hslice
  obtain ⟨hwf', hlen, -, hblen, -⟩ := hb
  have hft : HasFourTuple c.state := by rcases hslice.1 with h | h <;> rw [h] <;> trivial
  have w_rc := (hRows.slot_wf at_ c hslot).recv_storage
  have w_four := (hRows.slot_wf at_ c hslot).connected
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, o_room,
    -⟩ := w_four hft
  refine ⟨by rw [hring, hlen]; exact hRows.rx_shift_eq at_ c hslot, by rw [hring]; exact hwf',
    by rw [hring, hlen]; exact w_rc, ?_⟩
  rw [hring, hlen, hedge', hnext']
  have : c.recv.next.val ≤ c.recv_cold.early_fin.val := hslice.2.1.1
  have : c.recv_cold.early_fin.val < c.recv.edge.val := hslice.2.1.2
  omega

end TcpLayerTopDataArriveOtherGoKeptFinWaitTimers
