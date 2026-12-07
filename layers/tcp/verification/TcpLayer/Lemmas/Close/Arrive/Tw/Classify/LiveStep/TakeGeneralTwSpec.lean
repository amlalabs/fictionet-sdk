import TcpProtoSpec.Progress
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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.LiveStep.TakeGeneralTwNoReopenSpec
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec
open TcpLayerTopCloseArriveRfc TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseArriveCommon
open TcpLayerTopCloseHelpers
open TcpLayerTopCloseArriveTwRfc TcpLayerTopCloseArriveTwSpec
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveTwClassify

variable {M Bf Rn Rw Ow : Type}

/-- The ordinary receive uses the shared live TIME-WAIT row walk. -/
theorem take_general_tw_spec
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (rows' : Rw) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (syns : Syns) (ce : Bool) (now1 : U64)
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg}
    {i : Usize} {row : conn.Conn Bf Rn}
    (hsame : SameRows mem rows' s.rows)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok seg)
    (hign : syn_ignored seg.flags syns net = ok false)
    (hfind : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some i))
    (hrow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some row))
    (htw : row.state = conn.State.TimeWait)
    (hrfin : row.recv.fin = true)
    (hB : 4294967296 ≤ row.recv.next.val) (hrx_lim : row.recv.next.val < seq.LIMIT.val)
    (hW : row.recv.edge.val - row.recv.next.val ≤ 1073741824)
    (huna_lim : row.send.una.val < seq.LIMIT.val) (hsh : row.agreed.send_shift.val ≤ 14)
    (htext : seg.text.val ≤ 65535)
    (hnow : row.now.val ≤ now1.val)
    (hnot_tw : isTimeWaitDue row now1 = false)
    (hnot_ut : ¬ (row.user_timeout_at.val < seq.FAR.val ∧ row.user_timeout_at.val ≤ now1.val))
    (farRto : row.incarnation.timers.retransmit = seq.FAR)
    (hka_far : row.keep_alive_at = seq.FAR)
    (hidle_eq : row.timers.idle = row.user_timeout_at)
    (hwake0 : row.timers.wake.val =
      min row.timers.retransmit.val (min row.timers.ack.val
        (min row.timers.time_wait.val (min row.timers.persist.val row.timers.idle.val))))
    (hrep_sound : row.reports.pending = true → s.reports_owed = true)
    (hadv_sound : row.retrans.negative_advice_owed = true → s.advice_owed = true)
    (hends : ends_of net decoded.fields.source_port decoded.fields.destination_port = ok row.ends)
    (hno_reop : reopenTwScope row seg = false) :
    ∃ row2 c' rows_final,
      TwLiveStep row row2 now1 ∧
      arrive.Conn.arrive_open_with
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row2 decoded seg bytes row.ends ce now1 = ok (arrive.Reply.None, c') ∧
      (c'.incarnation.state ≠ .SynReceived →
        Tcp.take_general mem { s with clock := now1, rows := rows' } net bytes syns ce now1 =
          ok (.Row i,
            { s with
              clock := now1,
              rows := rows_final,
              reports_owed := if c'.reports.pending then true else s.reports_owed }) ∧
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count rows_final =
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows_final i = ok (some c') ∧
        (∀ j, j ≠ i → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows_final j =
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)) := by
  obtain ⟨ticked, row', rows, step, _, received, written⟩ :=
    take_general_tw_no_reopen_spec mem laws s rows' net bytes syns ce now1
      hsame hdec hseg hign hfind hrow htw hrfin hB hrx_lim hW huna_lim hsh htext hnow hnot_tw
      hnot_ut farRto hka_far hidle_eq hwake0 hrep_sound hadv_sound hends (Or.inl hno_reop)
  exact ⟨ticked, row', rows, step, received, written⟩

#print axioms TcpLayerTopCloseArriveTwClassify.take_general_tw_spec

end TcpLayerTopCloseArriveTwClassify
