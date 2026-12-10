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
import TcpLayer.Lemmas.Close.Arrive.Fin.Step.ActiveCloseOfCloseRequested
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Backed.Fin.TakeTextReachesBackedFinWithBytes
import TcpLayer.Lemmas.Data.Arrive.OtherGo.KeptFin.Wait
import TcpLayer.Lemmas.Data.Arrive.OtherGo.KeptFin.Wait.Sync.KeptJoinStateSyncFwOpen
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Go.Text.Spec.NeZeroOfFlag
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Frame.Fields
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
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopRowsInvPlus (RowRecords)
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralGoAckObs (ReactEntry)
open TcpLayerTopDataArriveQuietInputs (open_go_ack_lift)
open TcpLayerTopCloseArrivePeerFin (open_data_has_four_tuple)
open TcpLayerTopCloseArrivePeerFinInputs (FinTailKeep peerFin_go_acks_new)
open TcpLayerTopCloseArriveFinStep (StateSyncAt)
open TcpLayerTopDataGeneralGoKeptJoinFw (KeptFinWaitMove OurFinAcked)
open TcpLayerTopDataGeneralGoTakesText (TakesText TextAckKept finAckedBy ackedState)
open TcpLayerTopDataArriveOtherGoKeptFinWait (KeptJoinTextFw kept_join_step_fw)
open TcpLayerAcceptable (lifted)
open TcpLayerSackInv (boardOf RunsInv)

set_option autoImplicit false

namespace TcpLayerTopDataArriveOtherGoKeptFinWaitSync

variable {cookieKey : Option TcpCookieKey}

section receive

variable {cookieKey : Option TcpCookieKey}

/-- `retained_fin_receive_of_open_row_sync` on an established log. -/
theorem retained_fin_receive_of_open_row {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (TcpProtoSpec.HostCalls.CallsEv Msg)} {nm : Nat}
    {inc : TcpProtoSpec.HostForm.Inc Msg}
    {c final beforeFin : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8} {textPosition : U64}
    {rs : ReceiveState} {bts : Bytes} {arv : Arrival}
    (env : TcpLayerTopDataGeneralClassify.OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (rowMatch : RowMatchesInc lwB lwE l nm c inc)
    (connected : HasFourTuple c.state) (notSynSent : c.state ≠ .SynSent)
    (establishedHistory : established inc.agreed inc.proto = true)
    (segment : SegRel sg arv.segment)
    (data : ∀ i, i < sg.text.val →
      arv.segment.data.getD i 0 = UInt8.ofNat (bytes.val.getD (sg.at.val + i) 0#u8).val)
    (noSyn : arv.segment.header.flags.syn = false)
    (finPast : arv.segment.header.flags.fin = false ∨
      (lifted c.recv.next.val sg.seq.val ≤ c.recv.next.val ∧
        c.recv_cold.early_fin.val < lifted c.recv.next.val sg.seq.val + sg.text.val))
    (verdict : TcpLayerTopDataGeneralRx.rxVerd c arv.segment = .accept)
    (fresh : c.recv.fin = false) (kept : TcpLayerArrive.KeptFin c)
    (position : textPosition.val = lifted c.recv.next.val sg.seq.val)
    (runs : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val (c.recv.next.val +
        ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (consumed : final.recv.fin = true) (next : final.recv.next.val = c.recv_cold.early_fin.val + 1)
    (received : TcpLayerTopCloseArriveTextSpec.BackedFinReceiveBytes lwB lwE c beforeFin sg bytes textPosition)
    (ring : final.recv_buffer = beforeFin.recv_buffer) (empty : final.early.len = 0#usize)
    (edge : final.recv.edge = c.recv.edge) (irs : final.recv.irs = c.recv.irs)
    (ceHonored : Bool) (sample : Option UInt32) :
    let x := TcpLayerTopDataGeneralRx.openRx c c.now.val bts arv .process ceHonored [] sample
    ReceiveQueueOk inc.agreed inc.proto x ∧
    TcpLayerTopDataGeneralGoTextSpec.RcvSyncAt lwE final inc.agreed (inc.proto ++ [.received x]) ∧
    TcpLayerTopDataGeneralGoTextSpec.RecvBufAt lwB final inc.agreed (inc.proto ++ [.received x])
      (receivedStream (entries inc.log)).length ∧
    TcpLayerTopDataGeneralGoTextSpec.RecvEarlyAt lwB lwE final inc.agreed
      (inc.proto ++ [.received x]) :=
  retained_fin_receive_of_open_row_sync lwB lwE env rowMatch connected notSynSent
    (Bool.or_eq_true_iff.mpr (Or.inl establishedHistory)) segment data noSyn finPast verdict fresh
    kept position runs consumed next received ring empty edge irs ceHonored sample

end receive

end TcpLayerTopDataArriveOtherGoKeptFinWaitSync

namespace TcpLayerTopDataArriveOtherGoKeptFinWaitSync

variable {cookieKey : Option TcpCookieKey}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- `kept_join_recv_fw_open` (which does not read `TextIss`). -/
theorem kept_join_recv_fw
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {inc : Inc Msg} {rs0 : ReceiveState}
    {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg}
    {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ce : Bool}
    (hRows : RowsInv mem laws config key cookieKey s cs l)
    (hslot : SlotSome mem s at_ c)
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hseg : SegRel sg arv.segment)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hdata : ∀ i, i < sg.text.val →
      arv.segment.data.getD i 0 = UInt8.ofNat (bytes.val.getD (sg.at.val + i) 0#u8).val)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true) (hfin : TcpLayerTopDataGeneralGoTakesText.KeptFinOk c c' sg arv.segment)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    (hkf1 : TextAckKept c sg) (_hkiss : TcpLayerTopDataGeneralGoTakesText.TextIss c)
    (hrfin : c.recv.fin = false)
    (ceHonored : Bool) (samp : Option UInt32) (es : List (Entry Msg)) (rest : List (CallsEv Msg))
    (hes : ∀ e ∈ es, ReactEntry e)
    (hslice : KeptJoinTextFw laws c arv sg) :
    let x := openRx c c.now.val bts arv .process ceHonored [] samp
    let l' := l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest
    let inc' := procInc inc (Entry.received x m :: es)
    ReceiveQueueOk inc.agreed inc.proto x ∧
    Fld.rcv_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c) c' inc' ∧
    Fld.recv_buf_bytes.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c) c' inc' ∧
    Fld.recv_early_bytes.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c) c' inc' ∧
    Fld.early_above_next.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c) c' inc' ∧
    Fld.kept_fin_backed.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c) c' inc' :=
  kept_join_recv_fw_open hRows hslot hmatch0 env hseg hbytes hdata hrst hsyn hack hfin hgo hrun hkf1
    hrfin ceHonored samp es rest hes hslice

/-- `kept_join_state_sync_fw_open` (which does not read `TextIss`). -/
theorem kept_join_state_sync_fw
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {bts : Bytes} {arv : Arrival} {sg : arrive.Seg}
    {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ce : Bool} {ack : U64}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hseg : SegRel sg arv.segment)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true) (hfin : TcpLayerTopDataGeneralGoTakesText.KeptFinOk c c' sg arv.segment)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (hkf1 : TextAckKept c sg) (_hkiss : TcpLayerTopDataGeneralGoTakesText.TextIss c)
    (hrfin : c.recv.fin = false)
    (hslice : KeptJoinTextFw laws c arv sg)
    (ceHonored : Bool) (samp : Option UInt32)
    (hpeer : (peerFinSeq inc.agreed
      (inc.proto ++ [.received (openRx c c.now.val bts arv .process ceHonored [] samp)])).isSome =
        true) :
    let x := openRx c c.now.val bts arv .process ceHonored [] samp
    (c'.state = .Closing ∨ c'.state = .TimeWait) ∧
    StateSyncAt inc.agreed (inc.proto ++ [.received x]) c'.state ∧
    c'.send.fin ≠ conn.Fin.None :=
  kept_join_state_sync_fw_open hR hRows hslot hcs_nm hmatch0 env hseg hbytes hrst hsyn hack hfin hgo
    hrun hlift hkf1 hrfin hslice ceHonored samp hpeer

end TcpLayerTopDataArriveOtherGoKeptFinWaitSync
