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
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.CloseRun
import TcpLayer.Lemmas.Close.Arrive.Closing.Host.ClosingTakeGeneralStay
import TcpLayer.Lemmas.Close.Arrive.Closing.Host.GoTailTimeWait
import TcpLayer.Lemmas.Close.Arrive.Closing.LastAck.DecodeReceivedSegFacts
import TcpLayer.Lemmas.Close.Arrive.Closing.Tw
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Take.FindForCongr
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
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseArriveClosingHost
open TcpLayerTopCloseArriveClosingLastAck (step_now openEnv_now)

set_option autoImplicit false

namespace TcpLayerTopCloseArriveClosingGo

open TcpLayerTopHandshakeSynRecvTake (StampMarks ResetMarks)

variable {M Bf Rn Rw Ow : Type}

/-- The selected CLOSING or LAST-ACK row, its clock stepped to the arrival's
clock `now1` by the quiet tick, is written back by the actual
`Tcp.take_general` when the decoded arrival leaves it neither CLOSED nor
LISTEN with no reply. -/
theorem take_general_closing_ticked
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (sy : Syns) (ce : Bool) (now now1 : U64)
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    {i : Usize} {row final : conn.Conn Bf Rn}
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy net = ok false)
    (hfind : Tcp.find_for mem { s with clock := now1 } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i))
    (hslot : SlotSome mem s i row)
    (hst : row.state = .Closing ∨ row.state = .LastAck)
    (hclk : Tcp.step_clock mem s now = ok (now1, { s with clock := now1 }))
    (hle : row.now.val ≤ now1.val)
    (hwake : ¬ (row.timers.wake ≤ now1 ∧ row.timers.wake < seq.FAR))
    (htw : ¬ (now1 = seq.FAR ∧ row.tw_at_far = true))
    (harr : arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := now1 } s.key decoded sg bytes net
      decoded.fields.source_port decoded.fields.destination_port ce (TcpEffect.rowSynOffer { row with now := now1 } sg) now1 =
        ok (arrive.Reply.None, final))
    (hfinal : final.state ≠ .Closed ∧ final.state ≠ .Listen)
    (noKey : s.cookies = none := by cookie_none) :
    ∃ rows_final, Tcp.take_general mem s net bytes sy ce now =
        ok (.Row i, { s with
          clock := now1
          rows := rows_final
          reports_owed := final.reports.pending || (row.reports.pending || s.reports_owed)
          advice_owed := row.retrans.negative_advice_owed || s.advice_owed }) ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count rows_final =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows_final i = ok (some final) ∧
      (∀ j, j ≠ i → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows_final j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j) := by
  let row0 : conn.Conn Bf Rn := { row with now := now1 }
  have hite : (if now1 > row.now then now1 else row.now) = now1 := step_now hle
  obtain ⟨n, hcount, hi, hrow⟩ := hslot
  obtain ⟨o, back, erow, emut⟩ := laws.rows.1 s.rows i
  rw [hrow] at erow
  obtain rfl := TcpLayerArrive.ok_inj erow
  obtain ⟨ecount, eread⟩ := laws.rows.2.1 s.rows i row back emut row0
  let s2 : Tcp M Bf Rn Rw Ow := { s with
    clock := now1
    rows := back (some row0)
    reports_owed := row.reports.pending || s.reports_owed
    advice_owed := row.retrans.negative_advice_owed || s.advice_owed }
  have htick : Tcp.tick_row_for_take mem { s with clock := now1 } i now1 = ok (false, s2) := by
    have e := TcpLayerTopHandshakeSynRecvTake.tick_row_for_take_quiet_spec mem
      { s with clock := now1 } i now1 row back emut hwake htw
      (close_state_ne hst).1
    rw [hite] at e
    exact e
  have hrow2 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows i = ok (some row0) := by
    change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some row0)) i = _
    rw [eread]; simp
  obtain ⟨o2, back2, erow2, emut2⟩ := laws.rows.1 s2.rows i
  rw [hrow2] at erow2
  obtain rfl := TcpLayerArrive.ok_inj erow2
  obtain ⟨ecount2, eread2⟩ := laws.rows.2.1 s2.rows i row0 back2 emut2 final
  have hst0 : row0.state = .Closing ∨ row0.state = .LastAck := hst
  have hreset := TcpLayerTopCloseArriveSpec.row_would_owe_reset_phase3_spec mem s2 i row0 sg
    hrow2 (Or.inl (close_state_closing hst0))
  obtain ⟨ends, hends, -, -, -⟩ := TcpLayerTopHandshakeRowSpecs.ends_of_spec net
    decoded.fields.source_port decoded.fields.destination_port
  obtain ⟨present, ecr, hmarks⟩ := TcpLayerTopHandshakeSynRecvTake.stampMarks_exists sg
  have hout : TcpLayerTopHandshakeTakeRow.TakeOut mem laws s net bytes sy ce now now1 decoded sg i
      s2 row0 back2 ends false present ecr := by
    rcases hst0 with hcl0 | hla0
    · exact take_general_closing_spec mem laws s net bytes sy ce now now1
        decoded sg i s2 row0 back2 ends false present ecr hclk hdec hseg hign hmarks hfind
        htick emut2 hcl0 hends (fun _ => hreset)
    · exact TcpLayerTopHandshakeTakeRow.take_general_lastAck_spec mem laws s net bytes sy ce now
        now1 decoded sg i s2 row0 back2 ends false present ecr hclk hdec hseg hign hmarks hfind
        htick emut2 hla0 hends (fun _ => hreset)
  obtain ⟨tos, htos⟩ := TcpLayerTopDataTake.conn_tx_tos_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    final 0#u64 0#u64 arrive.RST
  have hmarksF : ResetMarks mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst final tos final.hop_limit :=
    ⟨fun hc => (by rcases hc with hc | hc; exact absurd hc hfinal.1; exact absurd hc hfinal.2),
      fun _ => ⟨htos, rfl⟩⟩
  have htake := (hout.2 (by rintro ⟨_, h⟩; cases h) .None final tos final.hop_limit harr hmarksF).1 rfl
  refine ⟨back2 (some final), htake, ecount2.trans ecount, ?_, ?_⟩
  · rw [eread2]; simp
  · intro j hj
    rw [eread2]; simp only [hj, ↓reduceIte]
    change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some row0)) j = _
    rw [eread]; simp only [hj, ↓reduceIte]

#print axioms take_general_closing_ticked

/-- **CLOSING -> TIME-WAIT through the actual take path, from the stored
row** (RFC 9293 §3.10.7.4): `closing_take_general_timeWait` with the stored
row's clock at or below the arrival's clock `now1`. The run, its verdict and
its ACK are read on the row the quiet tick hands the arrival
(`{ row with now := now1 }`); the row written back is in TIME-WAIT at `now1`,
and the log after the arrival `x` at `now1` is in TIME-WAIT with its anchor
at the arrival. -/
theorem closing_take_general_timeWait_ticked
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (sy : Syns) (ce : Bool) (now now1 : U64)
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {rs : ReceiveState} {ack : U64} {seg : Segment} {x : Rx}
    (hslot : SlotSome mem s i row)
    (hmatch : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row inc)
    (env : TcpLayerTopDataGeneralClassify.OpenEnv (bufLaw laws) (runsLaw laws)
      row inc.agreed inc.proto rs)
    (hcl : row.state = .Closing)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy net = ok false)
    (hfind : Tcp.find_for mem { s with clock := now1 } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i))
    (hclk : Tcp.step_clock mem s now = ok (now1, { s with clock := now1 }))
    (hle : row.now.val ≤ now1.val)
    (hwake : ¬ (row.timers.wake ≤ now1 ∧ row.timers.wake < seq.FAR))
    (htw : ¬ (now1 = seq.FAR ∧ row.tw_at_far = true))
    (hsr : TcpLayerTopDataGeneralRxBridge.SegRel sg seg)
    (hrst : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false)
    (hsyn : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = false)
    (hack_flag : (TcpProtoSpec.Flags.ofNat sg.flags.val).ack = true)
    (hverd : TcpLayerTopDataGeneralRx.rxVerd { row with now := now1 } seg = .accept)
    (hlift : seq.lift_seq row.send.una sg.ack = ok ack)
    (hin : TcpEffect.AckInside row ack)
    (hfin : ∃ at' : U64, row.send.fin = conn.Fin.Sent at' ∧
      at'.val < (if row.send.una.val < ack.val then ack.val else row.send.una.val))
    (hxt : x.t = now1.val)
    (hofa : ourFinAcked inc.agreed (inc.proto ++ [.received x]) = true)
    (noKey : s.cookies = none := by cookie_none) :
    let useWith : Bool :=
      ((match row.agreed.sack with | .On => true | .Off => false) &&
        decide (decoded.options.sack_len > 0#u8) && ((sg.flags &&& arrive.ACK) != 0#u8)) ||
        (ce && (match row.agreed.ecn with | .On => true | .Off => false))
    let sack := if useWith then decoded.options.sack
      else Array.repeat 4#usize { left := 0#u32, right := 0#u32 }
    let sack_len := if useWith then decoded.options.sack_len else 0#u8
    let ce' := if useWith then ce else false
    ∀ reply final,
      arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := now1 } sg bytes sack sack_len ce' =
          ok (reply, final) →
    ∃ rows_final,
      Tcp.take_general mem s net bytes sy ce now =
        ok (.Row i, { s with
          clock := now1
          rows := rows_final
          reports_owed := final.reports.pending || (row.reports.pending || s.reports_owed)
          advice_owed := row.retrans.negative_advice_owed || s.advice_owed }) ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count rows_final =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows_final i = ok (some final) ∧
      (∀ j, j ≠ i → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows_final j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j) ∧
      reply = .None ∧
      TwEntered final now1 ∧
      timeWait inc.agreed (inc.proto ++ [.received x]) = true ∧
      closing inc.agreed (inc.proto ++ [.received x]) = false ∧
      lastAck inc.agreed (inc.proto ++ [.received x]) = false ∧
      twAnchor inc.agreed (inc.proto ++ [.received x]) = x.t ∧
      final.timers.time_wait.val =
        min (twAnchor inc.agreed (inc.proto ++ [.received x]) + 2 * mslMs) seq.FAR.val ∧
      final.tw_at_far =
        decide (twAnchor inc.agreed (inc.proto ++ [.received x]) + 2 * mslMs = seq.FAR.val) := by
  intro useWith sack sack_len ce' reply final run
  let row0 : conn.Conn Bf Rn := { row with now := now1 }
  have hrfin : row0.recv.fin = true := (closing_recv_fin hmatch hcl : row.recv.fin = true)
  obtain ⟨ends, hends, -, -, -⟩ := TcpLayerTopHandshakeRowSpecs.ends_of_spec net
    decoded.fields.source_port decoded.fields.destination_port
  obtain ⟨_, -, -, hnone, harr, htwF⟩ := closing_arrive_row_timeWait laws row0 s.key decoded sg
    bytes net decoded.fields.source_port decoded.fields.destination_port ce ends (openEnv_now env hle)
    hcl hrfin hwake hends hsr hrst hsyn hack_flag hverd hlift ⟨hin.low, hin.high⟩ hfin reply final run
  obtain ⟨rows_final, htake, hcount, hrow, hother⟩ := take_general_closing_ticked mem laws s net
    bytes sy ce now now1 hdec hseg hign hfind hslot (.inl hcl) hclk hle hwake htw harr
      ⟨by rw [htwF.state]; exact conn.State.noConfusion, by rw [htwF.state]; exact conn.State.noConfusion⟩
  have hclosing := TcpLayerTopCloseArriveClosingTw.closing_of_row hmatch hcl
  obtain ⟨htw1, hcl1, hla1, hanc, htwv, hfar⟩ :=
    TcpLayerTopCloseArriveClosingTw.closing_ack_timeWait inc.agreed inc.proto x row0 final
      hclosing hofa hxt htwF.time_wait htwF.tw_at_far
  exact ⟨rows_final, htake, hcount, hrow, hother, hnone, htwF, htw1, hcl1, hla1, hanc, htwv, hfar⟩

#print axioms closing_take_general_timeWait_ticked

/-- **The CLOSING stay through the actual take path, from the stored row**
(RFC 9293 §3.10.7.4, CLOSING STATE, "otherwise, ignore the segment"):
`closing_take_general_stay` with the stored row's clock at or below the
arrival's clock `now1`; the row written back is still CLOSING. -/
theorem closing_take_general_stay_ticked
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (sy : Syns) (ce : Bool) (now now1 : U64)
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {rs : ReceiveState} {ack : U64} {seg : Segment}
    (hslot : SlotSome mem s i row)
    (hmatch : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row inc)
    (env : TcpLayerTopDataGeneralClassify.OpenEnv (bufLaw laws) (runsLaw laws)
      row inc.agreed inc.proto rs)
    (hcl : row.state = .Closing)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy net = ok false)
    (hfind : Tcp.find_for mem { s with clock := now1 } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i))
    (hclk : Tcp.step_clock mem s now = ok (now1, { s with clock := now1 }))
    (hle : row.now.val ≤ now1.val)
    (hwake : ¬ (row.timers.wake ≤ now1 ∧ row.timers.wake < seq.FAR))
    (htw : ¬ (now1 = seq.FAR ∧ row.tw_at_far = true))
    (hsr : TcpLayerTopDataGeneralRxBridge.SegRel sg seg)
    (hrst : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false)
    (hsyn : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = false)
    (hack_flag : (TcpProtoSpec.Flags.ofNat sg.flags.val).ack = true)
    (hverd : TcpLayerTopDataGeneralRx.rxVerd { row with now := now1 } seg = .accept)
    (hlift : seq.lift_seq row.send.una sg.ack = ok ack)
    (hin : TcpEffect.AckInside row ack)
    (hnfa : ∀ at' : U64, row.send.fin = conn.Fin.Sent at' →
      (if row.send.una.val < ack.val then ack.val else row.send.una.val) ≤ at'.val)
    (noKey : s.cookies = none := by cookie_none) :
    let useWith : Bool :=
      ((match row.agreed.sack with | .On => true | .Off => false) &&
        decide (decoded.options.sack_len > 0#u8) && ((sg.flags &&& arrive.ACK) != 0#u8)) ||
        (ce && (match row.agreed.ecn with | .On => true | .Off => false))
    let sack := if useWith then decoded.options.sack
      else Array.repeat 4#usize { left := 0#u32, right := 0#u32 }
    let sack_len := if useWith then decoded.options.sack_len else 0#u8
    let ce' := if useWith then ce else false
    ∀ reply final,
      arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := now1 } sg bytes sack sack_len ce' =
          ok (reply, final) →
    ∃ rows_final,
      Tcp.take_general mem s net bytes sy ce now =
        ok (.Row i, { s with
          clock := now1
          rows := rows_final
          reports_owed := final.reports.pending || (row.reports.pending || s.reports_owed)
          advice_owed := row.retrans.negative_advice_owed || s.advice_owed }) ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count rows_final =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows_final i = ok (some final) ∧
      (∀ j, j ≠ i → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows_final j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j) ∧
      reply = .None ∧ final.state = .Closing := by
  intro useWith sack sack_len ce' reply final run
  let row0 : conn.Conn Bf Rn := { row with now := now1 }
  have hrfin : row0.recv.fin = true := (closing_recv_fin hmatch hcl : row.recv.fin = true)
  obtain ⟨ends, hends, -, -, -⟩ := TcpLayerTopHandshakeRowSpecs.ends_of_spec net
    decoded.fields.source_port decoded.fields.destination_port
  obtain ⟨_, -, -, hnone, harr, hclF⟩ := closing_arrive_row_stay laws row0 s.key decoded sg
    bytes net decoded.fields.source_port decoded.fields.destination_port ce ends (openEnv_now env hle)
    hcl hrfin hwake hends hsr hrst hsyn hack_flag hverd hlift ⟨hin.low, hin.high⟩ hnfa reply final run
  obtain ⟨rows_final, htake, hcount, hrow, hother⟩ := take_general_closing_ticked mem laws s net
    bytes sy ce now now1 hdec hseg hign hfind hslot (.inl hcl) hclk hle hwake htw harr
      ⟨by rw [hclF]; exact conn.State.noConfusion, by rw [hclF]; exact conn.State.noConfusion⟩
  exact ⟨rows_final, htake, hcount, hrow, hother, hnone, hclF⟩

#print axioms closing_take_general_stay_ticked

open TcpLayerTopCloseArriveClosingLastAck (arrivalClock DecodedArrival sackUsed)
open TcpLayerTopDataGeneralProcEvs (procEv)

/-- The ACK check of that run answers `step` with the row `c2`. -/
def CloseAck (mem : memory.Memory M Bf Rn Rw Ow)
    (row : conn.Conn Bf Rn) (decoded : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg)
    (ce : Bool) (now1 : U64) (step : arrive.Step) (c2 : conn.Conn Bf Rn) : Prop :=
  arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := now1 } sg
    (runSack row decoded sg ce) (runSackLen row decoded sg ce) = ok (step, c2)

end TcpLayerTopCloseArriveClosingGo
