import TcpLayer.Lemmas.Close.Arrive.Closing.LastAck
import TcpLayer.Lemmas.Data.General.Go.Ack.Arm
import TcpLayer.Lemmas.Handshake.SynRecv.Front.Now
import TcpLayer.Lemmas.Data.Arrive.Prep
import TcpLayer.Lemmas.Data.General.Defs
import TcpLayer.Lemmas.Data.General.Classify.Run
import TcpLayer.Lemmas.Handshake.SynRecv.Arm.Other.Rx
import TcpLayer.Lemmas.Close.Arrive.Open.FinRfc
import TcpLayer.Lemmas.Handshake.Host.Specs
/-! # Phase 3 (close): CLOSING arrivals that pass the ACK check

RFC 9293 §3.10.7.4, fifth check, CLOSING STATE: "In addition to the
processing for the ESTABLISHED state, if the ACK acknowledges our FIN, then
enter the TIME-WAIT state; otherwise, ignore the segment."

`TcpLayerTopCloseArriveClosingHost` runs a CLOSING arrival through the actual
take path with the stored row's clock already at the arrival's clock
(`closing_take_general_timeWait`, `closing_take_general_stay`). The stored
row's clock is only at or below the host clock (`ClockInv.row_now_le`); the
native take first steps it to the arrival's clock (`tick_row_for_take`, no
timer due). This module removes that restriction and gives the host step:

* `take_general_closing_ticked`: the selected-row writer on the row after the
  quiet tick.
* `closing_take_general_timeWait_ticked`, `closing_take_general_stay_ticked`:
  CLOSING -> TIME-WAIT and the CLOSING stay on the ticked row, with the
  TIME-WAIT log facts of the first.
* `below_of_dgArrival`: the below reading of the datagram is the received
  entry's segment.
* `close_quiet` (`closing_quiet`, `lastAck_quiet`): the public arrival on a
  CLOSING or LAST-ACK row with no timer due: the clock tick
  (`tcpTopRel_clock_step_core`), the row's clock moved to the arrival's
  (`rel_row_now_bump`), and the shared classifier on the native run. A
  dropped segment goes through `arrive_nonProcess_step_rel`; a `Go` past the
  ACK check writes the processed row back and keeps `TcpTopRel` through
  `arrive_process_step_rel_of_out`, its row-level half `CloseGoStep`, the
  Phase 2 Go machinery (`GoStep`) for these two states with the received
  entry's arrival and IP facts fixed to the datagram's. An <RST> and an ACK
  check other than `Go` are given arms.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseArriveClosingHost
open TcpLayerTopCloseArriveClosingLastAck (step_now openEnv_now)
open TcpLayerTopDataGeneralDefs

set_option autoImplicit false

namespace TcpLayerTopCloseArriveClosingGo

open TcpLayerTopHandshakeSynRecvTake (StampMarks ResetMarks)

/-! ## The take path on the ticked CLOSING or LAST-ACK row -/

/-- What a CLOSING or LAST-ACK state is not. -/
theorem close_state_ne {st : conn.State} (h : st = .Closing ∨ st = .LastAck) :
    st ≠ .Closed ∧ st ≠ .TimeWait ∧ st ≠ .Established ∧ st ≠ .Listen := by
  rcases h with rfl | rfl <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> cases h

/-- A CLOSING or LAST-ACK state is a closing state. -/
theorem close_state_closing {st : conn.State} (h : st = .Closing ∨ st = .LastAck) :
    IsClosingState st := by
  rcases h with rfl | rfl <;> trivial

/-- The selected CLOSING or LAST-ACK row, its clock stepped to the arrival's
clock `now1` by the quiet tick, is written back by the actual
`Tcp.take_general` when the decoded arrival leaves it neither CLOSED nor
LISTEN with no reply. -/
theorem take_general_closing_ticked {M Bf Rn Rw Ow : Type}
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
      decoded.fields.source_port decoded.fields.destination_port ce now1 =
        ok (arrive.Reply.None, final))
    (hfinal : final.state ≠ .Closed ∧ final.state ≠ .Listen) :
    ∃ rows_final, Tcp.take_general mem s net bytes sy ce now =
        ok (.Row i, { s with
          clock := now1
          rows := rows_final
          reports_owed := final.reports.pending || (row.reports.pending || s.reports_owed)
          advice_owed := row.retrans.negative_advice_owed || s.advice_owed }) ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count rows_final =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows_final i = ok (some final) ∧
      (∀ j, j ≠ i → mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows_final j =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j) := by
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
  have hrow2 : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s2.rows i = ok (some row0) := by
    change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some row0)) i = _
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
    change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some row0)) j = _
    rw [eread]; simp only [hj, ↓reduceIte]

#print axioms take_general_closing_ticked

/-- **CLOSING -> TIME-WAIT through the actual take path, from the stored
row** (RFC 9293 §3.10.7.4): `closing_take_general_timeWait` with the stored
row's clock at or below the arrival's clock `now1`. The run, its verdict and
its ACK are read on the row the quiet tick hands the arrival
(`{ row with now := now1 }`); the row written back is in TIME-WAIT at `now1`,
and the log after the arrival `x` at `now1` is in TIME-WAIT with its anchor
at the arrival. -/
theorem closing_take_general_timeWait_ticked {M Bf Rn Rw Ow : Type}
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
    (hin : row.send.una.val - row.send.max_window.val ≤ ack.val ∧ ack.val ≤ row.send.max.val)
    (hfin : ∃ at' : U64, row.send.fin = conn.Fin.Sent at' ∧
      at'.val < (if row.send.una.val < ack.val then ack.val else row.send.una.val))
    (hxt : x.t = now1.val)
    (hofa : ourFinAcked inc.agreed (inc.proto ++ [.received x]) = true) :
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
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count rows_final =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows_final i = ok (some final) ∧
      (∀ j, j ≠ i → mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows_final j =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j) ∧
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
    hcl hrfin hwake hends hsr hrst hsyn hack_flag hverd hlift hin hfin reply final run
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
theorem closing_take_general_stay_ticked {M Bf Rn Rw Ow : Type}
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
    (hin : row.send.una.val - row.send.max_window.val ≤ ack.val ∧ ack.val ≤ row.send.max.val)
    (hnfa : ∀ at' : U64, row.send.fin = conn.Fin.Sent at' →
      (if row.send.una.val < ack.val then ack.val else row.send.una.val) ≤ at'.val) :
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
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count rows_final =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows_final i = ok (some final) ∧
      (∀ j, j ≠ i → mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows_final j =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j) ∧
      reply = .None ∧ final.state = .Closing := by
  intro useWith sack sack_len ce' reply final run
  let row0 : conn.Conn Bf Rn := { row with now := now1 }
  have hrfin : row0.recv.fin = true := (closing_recv_fin hmatch hcl : row.recv.fin = true)
  obtain ⟨ends, hends, -, -, -⟩ := TcpLayerTopHandshakeRowSpecs.ends_of_spec net
    decoded.fields.source_port decoded.fields.destination_port
  obtain ⟨_, -, -, hnone, harr, hclF⟩ := closing_arrive_row_stay laws row0 s.key decoded sg
    bytes net decoded.fields.source_port decoded.fields.destination_port ce ends (openEnv_now env hle)
    hcl hrfin hwake hends hsr hrst hsyn hack_flag hverd hlift hin hnfa reply final run
  obtain ⟨rows_final, htake, hcount, hrow, hother⟩ := take_general_closing_ticked mem laws s net
    bytes sy ce now now1 hdec hseg hign hfind hslot (.inl hcl) hclk hle hwake htw harr
      ⟨by rw [hclF]; exact conn.State.noConfusion, by rw [hclF]; exact conn.State.noConfusion⟩
  exact ⟨rows_final, htake, hcount, hrow, hother, hnone, hclF⟩

#print axioms closing_take_general_stay_ticked

/-! ## The below reading of the arrival -/

/-- The below reading of the transport datagram `dg` is the segment of a
received entry whose octets are the datagram's and whose arrival is
`dgArrival dg net segSpec`, on the record's pair, with the datagram's local
address and no IP options. -/
theorem below_of_dgArrival (h : List LayerEv) (proto : U8)
    (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {segSpec : TcpProtoSpec.Segment} {x : Rx} {inc : Inc Msg}
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (hnet : network_of src dst = ok (some net))
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hxb : x.bytes = tcpOcts bytes.val) (hxarr : x.arrival = dgArrival dg net segSpec)
    (hrem : toAddr src = inc.pair.remoteSocket.address)
    (hloc : toAddr dst = inc.pair.localSocket.address) :
    tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address
        (x.input { localAddress := toAddr dst, ipOptions := [] })) := by
  rw [below_transport_exact h proto dg haddr hnet hbytes, ← hrem, ← hloc]
  have source : (TcpSegmentRfc.netOf net).localAddress = toAddr src :=
    TcpLayerTopHandshakeArriveBase.netOf_source_of_network hnet
  simp only [Rx.input, hxb, hxarr, dgArrival, source]

#print axioms below_of_dgArrival

/-! ## The segment the host form reads -/

/-- The octets are accepted as `takeSeg hdec` (on the swapped network the
row's record reads), whose header is the decoded fields and whose options are
the decoded ones. -/
theorem takeSeg_facts {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg}
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok seg) :
    Received (netSwap (TcpSegmentRfc.netOf net)) (tcpOcts bytes.val)
        (.accept (TcpLayerTopDataGeneralGoHost.takeSeg hdec)) ∧
      TcpSegmentRfc.Rep decoded.options (TcpLayerTopDataGeneralGoHost.takeSeg hdec).options ∧
      TcpLayerTopDataGeneralRxBridge.SegRel seg (TcpLayerTopDataGeneralGoHost.takeSeg hdec) ∧
      (TcpLayerTopDataGeneralGoHost.takeSeg hdec).header.srcPort =
        UInt16.ofNat decoded.fields.source_port.val ∧
      (TcpLayerTopDataGeneralGoHost.takeSeg hdec).header.dstPort =
        UInt16.ofNat decoded.fields.destination_port.val := by
  obtain ⟨hrecv, hrep⟩ := TcpLayerTopDataGeneralGoHost.takeSeg_spec hdec
  have hrecv' : Received (TcpSegmentRfc.netOf net) (tcpOcts bytes.val)
      (.accept (TcpLayerTopDataGeneralGoHost.takeSeg hdec)) := hrecv
  obtain ⟨hsr, -⟩ := TcpLayerTopDataGeneralGo.segRel_of_take hdec hseg hrecv' hrep
  obtain ⟨-, hhdr, -⟩ :=
    Classical.choose_spec (TcpLayerCalls.decode_received_rfc_with_options net bytes _ hdec)
  refine ⟨received_netSwap hrecv', hrep, hsr, ?_, ?_⟩
  · unfold TcpLayerTopDataGeneralGoHost.takeSeg
    rw [hhdr]
  · unfold TcpLayerTopDataGeneralGoHost.takeSeg
    rw [hhdr]

#print axioms takeSeg_facts

/-- A segment without <SYN> crosses no SYN,ACK. -/
theorem crossingSynAck_false_of_no_syn (p : List Event) (x : Rx)
    (hsyn : x.seg.header.flags.syn = false) : crossingSynAck p x = false := by
  have noSynAck : x.seg.isSynAck = false := by
    unfold Segment.isSynAck; rw [hsyn]; simp
  apply crossingSynAck_false_of_tests
  unfold crossingSynAckTests
  split <;> simp [noSynAck]

#print axioms crossingSynAck_false_of_no_syn

/-! ## The Go branch: the host step -/

open TcpLayerTopCloseArriveClosingLastAck (arrivalClock DecodedArrival sackUsed)
open TcpLayerTopDataGeneralProcEvs (procEv)

/-- The row-level half of a CLOSING or LAST-ACK arrival that passed the ACK
check (`arrive_ack_with` answered `Go`): `TcpLayerTopDataGeneralGo.GoStep`
for these two states, with the arrival `arv` and the IP facts `m` of the
received entry given by the caller (the datagram's), and the host `s'` the
take leaves. The segment is not discarded at ingress and the processing
action is the right one for it (`ActionOk`, the shared classifier's
`ackStage`): the native result alone does not tell a `Go` past the window
check from an unacceptable segment's return. The processed row `c'` meets `ProcOut` for the received entry
`openRx c c.now.val bts arv .process ceHon q samp`. This is the Phase 2 Go
machinery (`GoStep`) for CLOSING and LAST-ACK rows. -/
def CloseGoStep : Prop :=
  ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool},
    TcpTopRel mem laws config key s l h →
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
    TcpLayerTopRowsInvPlus.RowsInvPlus mem laws config key s cs l → NotBeforeInv mem laws s cs l →
    DueInv mem laws s cs l →
    SlotSome mem s at_ c →
    (c.state = .Closing ∨ c.state = .LastAck) →
    cs (slotRecordId at_ c) = init ++ [inc] →
    RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc →
    TcpLayerTopDataGeneralClassify.OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs →
    c.now.val = (tcpHostForm config.receive_bytes key).clock l now →
    Received net bts (.accept arv.segment) →
    fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded) →
    arrive.seg_of decoded (Slice.len bytes) = ok sg →
    bts = tcpOcts bytes.val →
    TcpSegmentRfc.Rep decoded.options arv.segment.options →
    (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false →
    (∀ x : Rx, x.arrival = arv → crossingSynAck inc.proto x = false) →
    (ce = true → arv.ce = true) →
    (arv.ce = true → c.agreed.ecn = .On → ce = true) →
    network inc.pair = some net →
    m.localAddress = inc.pair.localSocket.address →
    arv.segment.header.dstPort = inc.pair.localSocket.port →
    arv.segment.header.srcPort = inc.pair.remoteSocket.port →
    arv.returnRoute = none →
    TcpLayerTopDataGeneralRx.rxVerd c arv.segment ≠ .rejectSendAck →
    TcpLayerTopDataGeneralRx.rxVerd c arv.segment ≠ .dropMissingTs →
    arv.segment.header.flags.rst = false → arv.segment.header.flags.syn = false →
    arv.segment.header.flags.ack = true →
    Lookup.discardsIngress arv = false →
    (∀ ceHon q samp, ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
      (TcpLayerTopDataGeneralRx.openRx c c.now.val bts arv .process ceHon q samp)) →
    arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2) →
    arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c') →
    s'.clock.val = (tcpHostForm config.receive_bytes key).clock l now →
    s'.owed = s.owed → s'.owed_start = s.owed_start → s'.owed_len = s.owed_len →
    s'.key = s.key → s'.turn = s.turn →
    s'.reports_owed = (s.reports_owed || c.reports.pending || c'.reports.pending) →
    s'.advice_owed = s.advice_owed →
    s'.deferred_mask = s.deferred_mask → s'.deferred_at = s.deferred_at →
    mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows →
    (∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j) →
    mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ = ok (some c') →
    -- the SACK arguments the run hands the ACK check (`runSack_arg`)
    ((sack = decoded.options.sack ∧ sack_len = decoded.options.sack_len) ∨
      (sack_len = 0#u8 ∧ (c.agreed.sack = conn.Sack.Off ∨ decoded.options.sack_len = 0#u8))) →
    ∃ ceHon q samp rest inc' urg,
      TcpLayerTopDataGeneralGo.ProcOut mem laws config key s' cs l
        ((tcpHostForm config.receive_bytes key).clock l now) at_ c c' init inc
        (TcpLayerTopDataGeneralRx.openRx c c.now.val bts arv .process ceHon q samp) m rest inc' urg

/-- The sack blocks and CE mark `arrive_open_with` hands the open-row arrival. -/
def runSack {B E : Type} (row : conn.Conn B E) (decoded : fictionet_proto_tcp.segment.Decoded)
    (sg : arrive.Seg) (ce : Bool) : Array fictionet_proto_tcp.segment.SackBlock 4#usize :=
  if sackUsed row decoded sg ce then decoded.options.sack
  else Array.repeat 4#usize { left := 0#u32, right := 0#u32 }

/-- The sack length `arrive_open_with` hands the open-row arrival. -/
def runSackLen {B E : Type} (row : conn.Conn B E) (decoded : fictionet_proto_tcp.segment.Decoded)
    (sg : arrive.Seg) (ce : Bool) : U8 :=
  if sackUsed row decoded sg ce then decoded.options.sack_len else 0#u8

/-- **The SACK arguments `arrive_open_with` hands an ACK segment** (the dispatch the SACK loss
entry step reads, `same_ack_sack_entry_step`'s `hsackArg`): the decoded blocks and their count, or
no block when SACK is off or the segment carries none. -/
theorem runSack_arg {B E : Type} (row : conn.Conn B E)
    (decoded : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg) (ce : Bool)
    (hack : ((sg.flags &&& arrive.ACK) != 0#u8) = true) :
    (runSack row decoded sg ce = decoded.options.sack ∧
        runSackLen row decoded sg ce = decoded.options.sack_len) ∨
      (runSackLen row decoded sg ce = 0#u8 ∧
        (row.agreed.sack = conn.Sack.Off ∨ decoded.options.sack_len = 0#u8)) := by
  unfold runSack runSackLen
  by_cases hu : sackUsed row decoded sg ce = true
  · left; simp only [hu, ↓reduceIte, and_self]
  · right
    simp only [hu, Bool.false_eq_true, ↓reduceIte, true_and]
    unfold sackUsed at hu
    cases hs : row.agreed.sack with
    | Off => exact Or.inl rfl
    | On =>
      right
      rw [hs] at hu
      by_cases hl : decoded.options.sack_len > 0#u8
      · simp [hl, hack] at hu
      · have h0 : decoded.options.sack_len.val = 0 := by
          have : ¬ (0 < decoded.options.sack_len.val) := hl
          omega
        exact UScalar.eq_of_val_eq (by rw [h0]; rfl)

#print axioms runSack_arg

/-- The native open-row arrival of a CLOSING or LAST-ACK row ticked to the
arrival clock `now1` returns `reply` and the row `final`. -/
def CloseRun {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (row : conn.Conn Bf Rn) (decoded : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg)
    (bytes : Slice U8) (ce : Bool) (now1 : U64) (reply : arrive.Reply) (final : conn.Conn Bf Rn) :
    Prop :=
  arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := now1 } sg bytes
    (runSack row decoded sg ce) (runSackLen row decoded sg ce)
    (if sackUsed row decoded sg ce then ce else false) = ok (reply, final)

/-- The ACK check of that run answers `step` with the row `c2`. -/
def CloseAck {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (row : conn.Conn Bf Rn) (decoded : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg)
    (ce : Bool) (now1 : U64) (step : arrive.Step) (c2 : conn.Conn Bf Rn) : Prop :=
  arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := now1 } sg
    (runSack row decoded sg ce) (runSackLen row decoded sg ce) = ok (step, c2)

end TcpLayerTopCloseArriveClosingGo
