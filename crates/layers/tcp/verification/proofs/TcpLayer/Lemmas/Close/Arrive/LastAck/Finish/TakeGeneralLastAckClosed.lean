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
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Close.Arrive.LastAck.Burst
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.SynRecv.Take
import TcpLayer.Lemmas.Handshake.TakeRow
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Cookie.NoKeyTactic

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseLog TcpLayerTopCloseFrame
open TcpLayerTopCloseHelpers
open TcpLayerTopCloseArriveLastAckLog TcpLayerTopCloseArriveLastAckBurst

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveLastAckFinish

open TcpLayerTopHandshakeSynRecvTake (StampMarks ResetMarks)
open TcpLayerTopHandshakeTakeRow (TakeOut)

/-! # Phase 3 (close): LAST-ACK -> CLOSED on the ACK of our FIN (`lastAck_close_step`)

RFC 9293 §3.10.7.4, fifth check, LAST-ACK STATE: "If our FIN is now
acknowledged, delete the TCB, enter the CLOSED state, and return." The Rust
(`after_ack`, `State::LastAck`) sets the Normal close report, closes the row
(`close_row`) and returns `Step::Drop`.

`lastAck_close_step` proves the host step of such an arrival (`TcpTopRel` of
the host holding the closed row, the burst at the call's clock and on time)
from:
* the state before it (`TcpTopRel`, the row in LAST-ACK and its last log);
* the RFC facts of the protocol log after `.received x` (our FIN
  acknowledged, LAST-ACK, not ended);
* the endpoint log through the ACK's reaction entries `rsE` (`.rtt`,
  `.congestion`), correct at every prefix, with nothing pending at its end;
* the closed row `c'` (`LastAckCloseRel`).

The call-layer burst is `.received x m`, the entries `rsE`,
`.wire (.closed t .finished)` and `.queueReport nm t .closedNormally`, all
at the arrival's time `t = x.t`. The record's last log ends
(`closed_inc_ended`), and the Normal close report is pending
(`pending_reports_match`).
-/

variable {M Bf Rn Rw Ow : Type}

/-- A selected LAST-ACK row at the host clock is written back with its
normal close report after the actual decoded arrival closes it. The
quiet timer guard excludes a preceding timer transition. -/
theorem take_general_lastAck_closed
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config)
    (s : Tcp M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (sy : Syns) (ce : Bool) (now : U64)
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    {i : Usize} {row closed : conn.Conn Bf Rn}
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy net = ok false)
    (hfind : Tcp.find_for mem { s with clock := row.now } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i))
    (hslot : SlotSome mem s i row)
    (hla : row.state = .LastAck)
    (hclk : Tcp.step_clock mem s now = ok (row.now, { s with clock := row.now }))
    (hwake : ¬ (row.timers.wake ≤ row.now ∧ row.timers.wake < seq.FAR))
    (htw : ¬ (row.now = seq.FAR ∧ row.tw_at_far = true))
    (harr : arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s.key s.micros decoded sg bytes net
      decoded.fields.source_port decoded.fields.destination_port ce (TcpEffect.rowSynOffer row sg) row.now =
        ok (arrive.Reply.None, closed))
    (hclose : LastAckCloseRel laws config deviceMtu i row closed row.now) :
    ∃ rows_final, Tcp.take_general mem s net bytes sy ce now =
        ok (.Row i, { s with
          clock := row.now
          rows := rows_final
          reports_owed := true
          advice_owed := row.retrans.negative_advice_owed || s.advice_owed }) ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count rows_final =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows_final i = ok (some closed) ∧
      (∀ j, j ≠ i → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows_final j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j) ∧
      closed.reports.close = .Normal ∧ closed.reports.pending = true := by
  obtain ⟨n, hcount, hi, hrow⟩ := hslot
  obtain ⟨o, back, erow, emut⟩ := laws.rows.1 s.rows i
  rw [hrow] at erow
  obtain rfl := TcpLayerArrive.ok_inj erow
  obtain ⟨ecount, eread⟩ := laws.rows.2.1 s.rows i row back emut row
  let s2 : Tcp M Bf Rn Rw Ow := { s with
    clock := row.now
    rows := back (some row)
    reports_owed := row.reports.pending || s.reports_owed
    advice_owed := row.retrans.negative_advice_owed || s.advice_owed }
  have htick : Tcp.tick_row_for_take mem { s with clock := row.now } i row.now =
      ok (false, s2) := by
    have e := TcpLayerTopHandshakeSynRecvTake.tick_row_for_take_quiet_spec mem
      { s with clock := row.now } i row.now row back emut hwake htw
      (by rw [show row.incarnation.state = .LastAck from hla]; exact conn.State.noConfusion)
    simpa only [TcpLayerTopHandshakeSynRecvTake.now_step_idem row row.now (le_refl _)] using e
  have hrow2 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows i = ok (some row) := by
    change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some row)) i = _
    rw [eread]; simp
  obtain ⟨o2, back2, erow2, emut2⟩ := laws.rows.1 s2.rows i
  rw [hrow2] at erow2
  obtain rfl := TcpLayerArrive.ok_inj erow2
  obtain ⟨ecount2, eread2⟩ := laws.rows.2.1 s2.rows i row back2 emut2 closed
  have hslot2 : SlotSome mem s2 i row :=
    ⟨n, ecount.trans hcount, hi, hrow2⟩
  have hreset := TcpLayerTopCloseArriveSpec.row_would_owe_reset_phase3_spec mem s2 i row sg
    hrow2 (Or.inl (by simp [TcpLayerTopAssembly.IsClosingState, hla]))
  obtain ⟨ends, hends, -, -, -⟩ := TcpLayerTopHandshakeRowSpecs.ends_of_spec net
    decoded.fields.source_port decoded.fields.destination_port
  obtain ⟨present, ecr, hmarks⟩ := TcpLayerTopHandshakeSynRecvTake.stampMarks_exists sg
  have hout := TcpLayerTopHandshakeTakeRow.take_general_lastAck_spec mem laws s net bytes sy ce now row.now
    decoded sg i s2 row back2 ends false present ecr hclk hdec hseg hign hmarks hfind
    htick emut2 hla hends (fun _ => hreset)
  have hnormal : closed.reports.close = .Normal := by rw [hclose.reports]
  have hpending : closed.reports.pending = true := by rw [hclose.reports]
  have hmarksClosed : ResetMarks mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst closed 0#u8 none :=
    ⟨fun _ => ⟨rfl, rfl⟩, fun hn => False.elim (hn.1 hclose.state)⟩
  have htake := (hout.2 (by rintro ⟨_, h⟩; cases h) .None closed 0#u8 none harr hmarksClosed).1 rfl
  refine ⟨back2 (some closed), ?_, ecount2.trans ecount, ?_, ?_, hnormal, hpending⟩
  · simpa only [hpending, Bool.true_or] using htake
  · rw [eread2]; simp
  · intro j hj
    rw [eread2]; simp only [hj, ↓reduceIte]
    change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some row)) j = _
    rw [eread]; simp only [hj, ↓reduceIte]

#print axioms take_general_lastAck_closed

end TcpLayerTopCloseArriveLastAckFinish
