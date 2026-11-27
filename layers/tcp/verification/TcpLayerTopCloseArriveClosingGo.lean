import TcpLayerTopCloseArriveClosingLastAck
import TcpLayerTopDataGeneralGo
import TcpLayerTopHandshakeSynRecvFrontNow
import TcpLayerTopDataArrivePrep
import TcpLayerTopDataGeneralDefs
import TcpLayerTopDataGeneralClassifyRun
import TcpLayerTopDataArriveRfcCore
import TcpLayerTopHandshakeSynRecvArmOtherRx
import TcpLayerTopCloseArriveOpenFinRfc
import TcpLayerTopHandshakeHostSpecs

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
  unfold crossingSynAck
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
    RowsInv mem laws config key s cs l → NotBeforeInv mem laws s cs l → DueInv mem laws s cs l →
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
    network inc.pair = some net →
    m.localAddress = inc.pair.localSocket.address →
    arv.segment.header.dstPort = inc.pair.localSocket.port →
    arv.segment.header.srcPort = inc.pair.remoteSocket.port →
    (arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood) →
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

/-- **A CLOSING or LAST-ACK arrival with no timer due, the public arrival**
(RFC 9293 §3.10.7.4). The selected CLOSING or LAST-ACK row, any clock at or
below the arrival clock and no timer due there. The host steps its clock (a
clock tick at the call's clock) and ticks the row; the shared classifier
reads the native run on the ticked row (`classify_general_with`):

* a dropped segment, with or without an ACK owed (first to fourth checks,
  "send an acknowledgment ... and drop the segment"): the row changes only in
  what it owes, written back by the actual take
  (`arrive_nonProcess_step_rel`);
* past the ACK check with `Go` (fifth check: on CLOSING, "In addition to the
  processing for the ESTABLISHED state, if the ACK acknowledges our FIN, then
  enter the TIME-WAIT state; otherwise, ignore the segment"; on LAST-ACK, an
  ACK that does not yet acknowledge our FIN): the processed row written back,
  through `CloseGoStep` and `arrive_process_step_rel_of_out`;
* an <RST> (`reset`) and an ACK check that answers other than `Go` (`nonGo`,
  for LAST-ACK the close of `lastAck_fin_acked`) are the given arms.

Named inputs: `CloseGoStep` (the Go machinery for these states),
`CrossingOffers` (`offers`), no crossing SYN,ACK for a SYN (`crossing`), and
the challenge-ACK reads of the row's record (`challenge`). -/
theorem close_quiet {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl) (rel : TcpTopRel mem laws config key s l h)
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (selected : TcpLayerTopCloseArrivalRoute.SelectedCloseArrival mem laws config key s l b i row hasFin)
    (state : row.state = .Closing ∨ row.state = .LastAck)
    (quiet : ¬ (row.timers.wake ≤ arrivalClock s now ∧ row.timers.wake < seq.FAR))
    (go : CloseGoStep)
    (offers : ∀ (L : List (CallsEv Msg)) nm (inc : Inc Msg),
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm { row with now := arrivalClock s now } inc →
      TcpLayerTopDataGeneralEnvTrace.CrossingOffers { row with now := arrivalClock s now }
        inc.agreed inc.proto)
    (crossing : ∀ (L : List (CallsEv Msg)) nm (inc : Inc Msg),
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm { row with now := arrivalClock s now } inc →
      ∀ x : Rx, x.seg.header.flags.syn = true → crossingSynAck inc.proto x = false)
    (challenge : ∀ (L : List (CallsEv Msg)) nm (inc : Inc Msg),
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm { row with now := arrivalClock s now } inc →
      row.settings.challenge_limit.val = challengeLimitNow tcpEndpointConfig (entries inc.log) ∧
      row.settings.challenge_interval_ms.val = challengeIntervalNow tcpEndpointConfig (entries inc.log) ∧
      row.incarnation.challenge.count.val ≤ TcpLayerTopDataRfcRx.challengeCountSince
        (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log)
        row.incarnation.challenge.window_ms.val)
    (returns : ∀ dg src dst net bytes decoded sg, DecodedArrival b dg src dst net bytes decoded sg →
      ∃ (reply : arrive.Reply) (final : conn.Conn Bf Rn),
        CloseRun mem row decoded sg bytes (dgCeBit dg) (arrivalClock s now) reply final)
    (reset : ∀ dg src dst net bytes decoded sg, DecodedArrival b dg src dst net bytes decoded sg →
      (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = true → ArriveObl mem laws config key s l h now b)
    (nonGo : ∀ dg src dst net bytes decoded sg, DecodedArrival b dg src dst net bytes decoded sg →
      ∀ (step : arrive.Step) (c2 : conn.Conn Bf Rn),
        CloseAck mem row decoded sg (dgCeBit dg) (arrivalClock s now) step c2 → step ≠ .Go →
        ArriveObl mem laws config key s l h now b) :
    ArriveObl mem laws config key s l h now b := by
  have hphase3 : IsPhase3Arrival mem s b :=
    ⟨i, row, hasFin, selected.target, .inl (close_state_closing state)⟩
  refine TcpLayerTopCloseArrivalRoute.arrive_close_transport now b rel hphase3 fun unicast => ?_
  let now1 : U64 := arrivalClock s now
  let t : Nat := (tcpHostForm config.receive_bytes key).clock l now
  have hnow1_eq : now1.val = max now.val s.clock.val := by
    dsimp only [now1, arrivalClock]
    by_cases hgt : now > s.clock
    · have : s.clock.val < now.val := hgt; simp only [hgt, ↓reduceIte]; omega
    · have : ¬ (s.clock.val < now.val) := hgt; simp only [hgt, ↓reduceIte]; omega
  have hclk_le : s.clock.val ≤ now1.val := by omega
  have hnow1_t : now1.val = t := by
    show now1.val = (tcpHostForm config.receive_bytes key).clock l now
    unfold Machines.Rfc.clock; rw [← rel.clock_inv.clock_eq]; omega
  obtain ⟨proto, dg, src, dst, net, bytes, decoded, sy, hb_eq, haddr, hnet, hbytes, hdec, hsy,
    hign, hfind, hslot, hfin_eq⟩ := selected.target
  obtain ⟨_, _, -, -, hNb0, -, -⟩ := selected.active
  obtain ⟨_, _, _, h4do, _⟩ := decode_received_ok_hdr_facts hdec
  obtain ⟨sg, hseg, -, -, hseg_fl, -, -, -, -, -⟩ := seg_of_spec decoded bytes h4do
  have harrival : DecodedArrival b dg src dst net bytes decoded sg :=
    ⟨⟨proto, hb_eq⟩, haddr, hnet, hbytes, hdec, hseg⟩
  have hign_seg : syn_ignored sg.flags sy net = ok false := by rw [hseg_fl]; exact hign
  have hce : ce_of net dg = ok (dgCeBit dg) := ce_of_eq_dgCeBit haddr hnet
  have h4t : HasFourTuple row.state := by rcases state with h | h <;> rw [h] <;> trivial
  -- the take path
  have hp3 : IsClosingState row.state ∨ (IsOpenDataState row.state ∧ hasFin = true) :=
    Or.inl (close_state_closing state)
  obtain ⟨rows', hsame, htwc⟩ := take_with_ce_phase3_to_general_received mem laws s net bytes sy
    (dgCeBit dg) now hdec hfind hslot hfin_eq hp3
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := now1, rows := rows' }
  -- the clock tick
  obtain ⟨relC, atC, onC⟩ := TcpLayerTopDataArrivePrep.tcpTopRel_clock_step_core now []
    (by simp [tookBelow]) (by simp [tookAbove]) (by simp [ups]) (by simp [downs]) rel
  let L : List (CallsEv Msg) := l ++ [.clockTick t]
  have hobs : TcpObsEq mem s1 (if now > s.clock then { s with clock := now } else s) := by
    have hrows : (if now > s.clock then { s with clock := now } else s).rows = s.rows := by
      split <;> rfl
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [s1, now1, arrivalClock]
      by_cases hgt : now > s.clock <;> simp only [hgt, ↓reduceIte]
    · rw [hrows]; exact hsame.1
    · intro j; rw [hrows]; exact hsame.2 j
  have rel1 : TcpTopRel mem laws config key s1 L h :=
    tcpTopRel_of_obsEq hobs (by simpa only [List.append_nil] using relC)
  have hL : (tcpHostForm config.receive_bytes key).clock L now1 = t := by
    have latestClock : (tcpHostForm config.receive_bytes key).latest L = t :=
      TcpLayerTopDataKept.latest_snoc_at
        (TcpLayerTopDataKept.latest_le_clock (receiveBytes := config.receive_bytes) (key := key) l now) rfl
    unfold Machines.Rfc.clock
    rw [latestClock]
    omega
  -- the ticked row
  have hle : row.now.val ≤ now1.val :=
    Nat.le_trans (rel.clock_inv.row_now_le i row hslot) hclk_le
  let row0 : conn.Conn Bf Rn := { row with now := now1 }
  have hslot1 : SlotSome mem s1 i row := by
    obtain ⟨n, hcount, hi, hread⟩ := hslot
    exact ⟨n, hsame.1.trans hcount, hi, (hsame.2 i).trans hread⟩
  obtain ⟨n1, hcount1, hi1, hread1⟩ := hslot1
  obtain ⟨o, back, erow, emut⟩ := laws.rows.1 s1.rows i
  rw [hread1] at erow
  obtain rfl := TcpLayerArrive.ok_inj erow
  obtain ⟨ecount, eread⟩ := laws.rows.2.1 s1.rows i row back emut row0
  let s1b : Tcp M Bf Rn Rw Ow := { s1 with rows := back (some row0) }
  have hup : TcpLayerTopTimersTickFrame.SlotUpdate mem s1 s1b i row0 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ecount,
      fun j hj => by
        change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some row0)) j = _
        rw [eread]; simp only [hj, ↓reduceIte],
      by
        change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some row0)) i = _
        rw [eread]; simp⟩
  have rel1b : TcpTopRel mem laws config key s1b L h :=
    TcpLayerTopHandshakeSynRecvFrontNow.rel_row_now_bump rel1 ⟨n1, hcount1, hi1, hread1⟩ hup rfl rfl
      hle (le_refl _)
  have hslot1b : SlotSome mem s1b i row0 :=
    ⟨n1, ecount.trans hcount1, hi1, hup.at_row⟩
  -- the record of the ticked row
  obtain ⟨cs, hR, hRows, hNb, hDue⟩ := rel1b.witness
  have h4t0 : HasFourTuple row0.state := h4t
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    inc, hlast, hmatch, _⟩ := (hRows.slot_wf i row0 hslot1b).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h4t0
  obtain ⟨init, hcs_eq⟩ : ∃ init, cs (slotRecordId i row0) = init ++ [inc] := by
    cases h0 : cs (slotRecordId i row0) with
    | nil => rw [h0] at hlast; simp at hlast
    | cons a rest =>
      rw [h0] at hlast
      have hne : (a :: rest) ≠ [] := List.cons_ne_nil _ _
      rw [List.getLast?_eq_some_getLast hne] at hlast
      obtain rfl := Option.some.inj hlast
      exact ⟨(a :: rest).dropLast, (List.dropLast_append_getLast hne).symm⟩
  have hst6 : row0.state = .Established ∨ row0.state = .FinWait1 ∨ row0.state = .FinWait2 ∨
      row0.state = .CloseWait ∨ row0.state = .Closing ∨ row0.state = .LastAck :=
    by rcases state with h | h
       · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
       · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  obtain ⟨rs, env⟩ := TcpLayerTopDataGeneralEnv.openEnv_of_slot hRows hslot1b hst6 hmatch
    (TcpLayerTopDataGeneralEnvTrace.envTrace_of_slot_of_crossingOffers hRows hR hslot1b hst6
      hlast hmatch (offers L _ inc hmatch))
  -- addresses and ports
  obtain ⟨hdp_eq, hsp_eq, hnet_m⟩ := find_for_conn_ends mem s net decoded.fields.source_port
    decoded.fields.destination_port i row hfind hslot h4t
  have hnet_m_sym : NetMatches net row.ends.network := by
    cases h1 : net <;> cases h2 : row.ends.network <;> rw [h1, h2] at hnet_m <;>
      unfold NetMatches at hnet_m ⊢ <;> first | exact False.elim hnet_m | exact ⟨hnet_m.2.symm, hnet_m.1.symm⟩
  obtain ⟨_, _, _, haddr0, hnet0, _, _, hfam⟩ := dg_addresses_ok dg
  rw [haddr] at haddr0; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective haddr0)
  rw [hnet] at hnet0; obtain rfl := Option.some.inj (Result.ok_injective hnet0)
  obtain ⟨hrem_a, hloc_a, hnet_pair⟩ := pair_addrs_and_network_of_match hfam hnet_m_sym
  have hpair_eq : endsToPair row.ends = inc.pair := hmatch.pair_eq h4t0
  rw [hpair_eq] at hrem_a hloc_a hnet_pair
  -- the segment the host form reads
  obtain ⟨hrecv, hrep, hsr, hsrcp, hdstp⟩ := takeSeg_facts hdec hseg
  let segSpec : Segment := TcpLayerTopDataGeneralGoHost.takeSeg hdec
  let arv : Arrival := dgArrival dg net segSpec
  let m : RecvMore := { localAddress := toAddr dst, ipOptions := [] }
  have hloc_port : arv.segment.header.dstPort = inc.pair.localSocket.port := by
    rw [← hpair_eq]; change segSpec.header.dstPort = _; rw [hdstp]; unfold endsToPair; rw [hdp_eq]
  have hrem_port : arv.segment.header.srcPort = inc.pair.remoteSocket.port := by
    rw [← hpair_eq]; change segSpec.header.srcPort = _; rw [hsrcp]; unfold endsToPair; rw [hsp_eq]
  -- the segment facts the classifier reads
  have hfl : segSpec.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val := hsr.flags
  obtain ⟨hdis_f, hsyn_lg⟩ := syn_ignored_false_facts hsy hign_seg hfl
  have hdisc : (discardsSyn arv ||
      (arv.segment.header.flags.syn && (netSwap (TcpSegmentRfc.netOf net)).localGroup)) = false := by
    change (discardsSyn arv || (segSpec.header.flags.syn && _)) = false
    rw [hdis_f, hsyn_lg]; rfl
  have hnc : ∀ x : Rx, x.arrival = arv → crossingSynAck inc.proto x = false := by
    intro x _
    cases hs : x.seg.header.flags.syn with
    | true => exact crossing L _ inc hmatch x hs
    | false => exact crossingSynAck_false_of_no_syn inc.proto x hs
  have hnd : Lookup.discardsIngress arv = false := by
    change (_ || discardsSyn (dgArrival dg net segSpec)) = false
    exact Bool.or_eq_false_iff.mpr ⟨unicast _ _ _ _ _ hb_eq haddr hnet, hdis_f⟩
  have hce' : (if sackUsed row decoded sg (dgCeBit dg) = true then dgCeBit dg else false) = true →
      arv.ce = true := by
    intro hc
    change dgCeBit dg = true
    split at hc
    · exact hc
    · exact absurd hc Bool.false_ne_true
  -- the actual run of the ticked row
  have htick : TcpLayerTopDataGeneralRowWith.rowTick
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row0 now1 = ok row0 := by
    have hng : ¬ (now1 > row0.now) := Nat.lt_irrefl _
    have hwake0 : ¬ (row0.timers.wake ≤ now1 ∧ row0.timers.wake < seq.FAR) := quiet
    simp only [TcpLayerTopDataGeneralRowWith.rowTick, hng, ↓reduceIte,
      Bool.and_eq_true, decide_eq_true_eq, hwake0]
  obtain ⟨ends, hends, -, -, -⟩ := TcpLayerTopHandshakeRowSpecs.ends_of_spec net
    decoded.fields.source_port decoded.fields.destination_port
  have hrow := TcpLayerTopDataGeneralRowWith.arrive_row_with_open_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row0 row0 s.key decoded sg bytes net decoded.fields.source_port decoded.fields.destination_port
    (dgCeBit dg) now1 ends htick
    (by rcases state with h | h
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))) hends
  have hroute := TcpLayerTopCloseArriveSyncSpec.arrive_open_with_reduce_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row0 decoded sg bytes ends (dgCeBit dg) now1
    (TcpLayerTopCloseArriveSpec.reopenTwScope_false_of_state row0 sg
      (close_state_ne state).2.1)
    (Or.inl (close_state_ne state).2.2.1)
    (by
      change row.state ≠ .SynReceived
      rcases state with st | st <;> rw [st] <;> exact conn.State.noConfusion)
  dsimp only at hroute
  -- the take
  have hclk1 : Tcp.step_clock mem s1 now1 = ok (now1, { s1 with clock := now1 }) := by
    unfold Tcp.step_clock
    have hng : ¬ (now1 > s1.clock) := Nat.lt_irrefl _
    simp only [hng, ↓reduceIte]
    rfl
  have hfind1 : Tcp.find_for mem { s1 with clock := now1 } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i) :=
    TcpLayerTopDataTake.find_for_congr mem s { s1 with clock := now1 } net _ _ hsame.1 hsame.2 _ hfind
  have htw : ¬ (now1 = seq.FAR ∧ row.tw_at_far = true) := by
    rw [(hNb0.time_wait_only i row hslot (close_state_ne state).2.1).2]
    exact fun h => Bool.false_ne_true h.2
  have hadvice : (row.retrans.negative_advice_owed || s.advice_owed) = s.advice_owed := by
    cases he : s.advice_owed with
    | false => rw [rel.host_queue.advice_owed_sound he i row hslot]; rfl
    | true => exact Bool.or_true _
  have harrive_of : ∀ (after : Tcp M Bf Rn Rw Ow),
      Tcp.take_general mem s1 net bytes sy (dgCeBit dg) now1 = ok (.Row i, after) →
      (tcpTakes mem).arrive s now b = ok (.Done, after) := by
    intro after htake
    rw [hb_eq]
    exact takes_arrive_of_take_with_ce mem s after now proto dg haddr hnet hbytes hsy hce
      (htwc.trans htake) (unicast _ _ _ _ _ hb_eq haddr hnet)
  -- the run and its classification
  obtain ⟨reply, final, hrun⟩ := returns dg src dst net bytes decoded sg harrival
  have harr : arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row0 s.key decoded sg bytes net
      decoded.fields.source_port decoded.fields.destination_port (dgCeBit dg) now1 =
        ok (reply, final) := by
    rw [hrow, hroute]; exact hrun
  have outcome := TcpLayerTopDataGeneralClassifyRun.classify_general_with config.receive_bytes key
    (netSwap (TcpSegmentRfc.netOf net)) (bufLaw laws) (runsLaw laws) env now1.val (tcpOcts bytes.val)
    arv hsr rfl hrecv hdisc hnc hce' hrun
  have hnow0 : row0.now.val = (tcpHostForm config.receive_bytes key).clock L now1 := by
    rw [hL]; exact hnow1_t
  cases outcome with
  | reset _ _ _ hrst =>
    exact reset dg src dst net bytes decoded sg harrival (by rw [← hfl]; exact hrst)
  | nonProc act ceHon throttled hnone hact hrecvN hrowN hece hreply hthrottle =>
    subst hnone
    have hne : act ≠ .process := by rcases hact with rfl | rfl <;> decide
    obtain ⟨ak, ow, ch, ece, cm, rfl⟩ : ∃ ak ow ch ece cm,
        final = TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm := ⟨_, _, _, _, _, hrowN.eq⟩
    obtain ⟨rows_final, htake, hcount, hrowF, hotherF⟩ := take_general_closing_ticked mem laws s1 net
      bytes sy (dgCeBit dg) now1 now1 hdec hseg hign_seg hfind1 ⟨n1, hcount1, hi1, hread1⟩ state hclk1
      hle quiet htw harr ⟨(close_state_ne state).1, (close_state_ne state).2.2.2⟩
    let xN : Rx := TcpLayerTopDataGeneralRx.openRxWithThrottle row0 now1.val (tcpOcts bytes.val) arv
      act ceHon rs.queued none throttled
    have hb : tcpReading.below (downs h) (.record b) =
        .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (xN.input m)) := by
      rw [hb_eq]
      exact below_of_dgArrival h proto dg haddr hnet hbytes rfl rfl hrem_a.symm hloc_a.symm
    obtain ⟨hlim, hint, hcnt⟩ := challenge L _ inc hmatch
    have hchallenge := TcpLayerTopHandshakeSynRecvArmOtherRx.challengeArrivalOk_openRx
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row0 (tcpOcts bytes.val) arv act ceHon rs.queued throttled
      (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig inc.agreed (entries inc.log)
      hlim hint hcnt (fun ht => (hthrottle ht).2.2)
    have hon_of : row.agreed.stamps = conn.Stamps.On →
        TcpLayerTopDataGeneralRx.rxTsOn row0 = true := by
      intro hst
      show (match row.agreed.stamps with | .On => true | .Off => false) = true
      rw [hst]
    have hnss : row0.state ≠ .SynSent := fun h0 => by
      rcases state with h1 | h1 <;> (have h2 := h1.symm.trans h0; cases h2)
    have hts' : (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).agreed.stamps =
        conn.Stamps.On →
        ∀ tc, tsState inc.agreed (inc.proto ++ [.received xN]) = some tc →
          tc.st.tsRecent = UInt32.ofNat
            (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).ts_recent.val ∧
          tc.st.lastAckSent = UInt32.ofNat
            (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).last_ack_sent.val ∧
          tc.lastRecordMs =
            (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).recv_cold.ts_recent_at.val ∧
          (tc.st.tsRecentValid = false →
            TcpProtoSpec.tsIdleLimitMs <
              (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).now.val -
              (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).recv_cold.ts_recent_at.val) ∧
          (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).last_ack_sent.val ≤
            (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).recv.next.val ∧
          (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).recv.edge.val -
            (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).last_ack_sent.val ≤ 1073741824 := by
      intro hst tc htc
      have hT := TcpLayerTopDataGeneralRx.tsState_snoc_open_stay inc.agreed inc.proto row0
        (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm) _
        env.peer_syn env.paws env.ts_now env.ts_some env.ts_sync rfl hne rfl rfl rfl (Nat.le_refl _)
        (hon_of hst) tc htc
      have hts := hmatch.ts_sync h4t0 hst
      obtain ⟨tc0, htc0⟩ := Option.isSome_iff_exists.mp (hts.1 hnss)
      have h6 := hts.2.2.2.2.2.2 tc0 htc0
      exact ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2, h6.2.2.2.2.1, h6.2.2.2.2.2⟩
    have hece' : eceOn (inc.proto ++ [.received xN]) = true ↔
        (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).ecn.ece_owed = true := by
      show eceOn (inc.proto ++ [.received _]) = true ↔ ece = true
      rw [TcpLayerTopCloseArriveOpenFinRfc.eceOn_snoc_received_open]
      simp only [xN, TcpLayerTopDataGeneralRx.openRxWithThrottle, TcpLayerTopDataGeneralRx.openRx]
      have hece2 : ece = (row.ecn.ece_owed || ceHon) := hece
      have hbeq : (act == .process) = false := by simpa using hne
      cases ceHon with
      | true => simp [hece2]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, hbeq, Bool.and_false]
        rw [hece2, Bool.or_false]
        exact (hmatch.ecn_sync h4t0).2.2.2.1
    have hrep : ((TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).reports.pending ||
        (row.reports.pending || s.reports_owed)) = s.reports_owed := by
      show (row.reports.pending || (row.reports.pending || s.reports_owed)) = s.reports_owed
      cases hp : row.reports.pending with
      | false => rfl
      | true =>
        cases hro : s.reports_owed with
        | true => rfl
        | false =>
          have := rel.host_queue.reports_owed_sound hro i row hslot
          rw [hp] at this; cases this
    have H := TcpLayerTopDataArriveRfcCore.arrive_nonProcess_step_rel (x := xN) (m := m)
      (s' := { s1 with
        clock := now1
        rows := rows_final
        reports_owed := (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).reports.pending ||
          (row.reports.pending || s1.reports_owed)
        advice_owed := row.retrans.negative_advice_owed || s1.advice_owed })
      (now := now1) (b := b)
      rel1b hR hRows hNb hDue hslot1b h4t0 (close_state_ne state).2.1
      (by rw [env.phase]; intro h0; cases h0) hcs_eq hmatch hact.symm (hnc xN rfl)
      (fun rs' hrs' => by rw [env.rcv] at hrs'; obtain rfl := Option.some.inj hrs'; rfl)
      hnow0 hb ⟨hloc_port, hrem_port, hloc_a.symm⟩
      (fun hr => absurd hr (by simp [xN, arv, dgArrival, TcpLayerTopDataGeneralRx.openRxWithThrottle,
        TcpLayerTopDataGeneralRx.openRx]))
      ⟨hnd, rfl, (TcpLayerTopHandshakeArriveDispatch.mem_held_tcbs_iff hR hRows inc.pair).mpr
        ⟨i, row0, hslot1b, h4t0, hpair_eq⟩⟩
      hchallenge
      (fun net' hnet' => by rw [hnet_pair] at hnet'; obtain rfl := Option.some.inj hnet'; exact hrecvN)
      (by change now1.val = max now1.val now1.val; rw [Nat.max_self])
      rfl rfl rfl rfl rfl hrep hadvice rfl rfl (hcount.trans ecount.symm)
      (fun j hj => (hotherF j hj).trans (hup.other j hj).symm) hrowF
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl
      hrowN.challenge_le (Nat.le_refl _) (Nat.le_refl _) hrowN.deferred hrowN.cold hrowN.owes_mono
      hrowN.ack_mono (fun h0 => Or.inl (hreply h0).1) (fun h0 => (hreply h0).2) hts' hece'
    obtain ⟨hR1, hAt, hOT⟩ := H
    let evN : CallsEv Msg :=
      .host (.conn (slotRecordId i row0) ⟨some inc.pair, none, .entry (.received xN m)⟩)
    let afterN : Tcp M Bf Rn Rw Ow := { s1 with
      clock := now1
      rows := rows_final
      reports_owed := (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).reports.pending ||
        (row.reports.pending || s1.reports_owed)
      advice_owed := row.retrans.negative_advice_owed || s1.advice_owed }
    refine ⟨.Done, afterN, harrive_of afterN htake, trivial, Or.inl ⟨[.clockTick t] ++ [evN], ?_, ?_, ?_,
      (fun h => by cases h), (fun _ h => by cases h)⟩⟩
    · exact (by simpa only [L, List.append_assoc] using hR1 :
        TcpTopRel mem laws config key afterN (l ++ ([.clockTick t] ++ [evN])) (h ++ [.below b]))
    · intro event member at' time
      rcases List.mem_append.mp member with inClock | inStep
      · exact atC event inClock at' time
      · rw [hL] at hAt
        exact hAt event inStep at' time
    · intro recover
      rw [hL] at hOT
      simpa only [L, List.append_assoc] using hOT (onC recover)
  | ackStage hverd hflags hact hstep _ =>
    obtain ⟨ack, step, c2, hgo, -, -, -, -, hgo_reply⟩ := hstep
    by_cases hstepGo : step = .Go
    · subst hstepGo
      have hnone := hgo_reply rfl
      subst hnone
      -- the processed row written back, and the Go machinery's output for it
      obtain ⟨o', back', erow', emut'⟩ := laws.rows.1 s1b.rows i
      rw [hup.at_row] at erow'
      obtain rfl := TcpLayerArrive.ok_inj erow'
      obtain ⟨ecount', eread'⟩ := laws.rows.2.1 s1b.rows i row0 back' emut' final
      let s' : Tcp M Bf Rn Rw Ow := { s1b with
        rows := back' (some final)
        reports_owed := final.reports.pending || (row.reports.pending || s1.reports_owed)
        advice_owed := row.retrans.negative_advice_owed || s1.advice_owed }
      have hrep' : s'.reports_owed =
          (s1b.reports_owed || row0.reports.pending || final.reports.pending) := by
        change (final.reports.pending || (row.reports.pending || s.reports_owed)) =
          (s.reports_owed || row.reports.pending || final.reports.pending)
        cases final.reports.pending <;> cases row.reports.pending <;> cases s.reports_owed <;> rfl
      have hadv' : s'.advice_owed = s1b.advice_owed := hadvice
      have hclk' : s'.clock.val = (tcpHostForm config.receive_bytes key).clock L now1 := by
        rw [hL]; exact hnow1_t
      have hcnt' : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
          mem.fictionet_corelayerRowsSelf_RowsConnInst.count s1b.rows := ecount'
      have hother' : ∀ j, j ≠ i → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
          mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1b.rows j := by
        intro j hj
        change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back' (some final)) j = _
        rw [eread']; simp only [hj, ↓reduceIte]
      have hat' : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows i = ok (some final) := by
        change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back' (some final)) i = _
        rw [eread']; simp
      obtain ⟨ceHon, q, samp, rest, inc', urg, hout⟩ := go (m := m) rel1b hR hRows hNb hDue hslot1b
        state hcs_eq hmatch env hnow0 hrecv hdec hseg rfl hrep hdisc hnc hce' hnet_pair hloc_a.symm
        hloc_port hrem_port (fun hr => absurd hr (by simp [arv, dgArrival]))
        hverd.1 hverd.2 hflags.1 hflags.2.1 hflags.2.2 hnd hact
        hgo hrun hclk' rfl rfl rfl rfl rfl hrep' hadv' rfl rfl hcnt' hother' hat'
      -- the host step
      have hb : tcpReading.below (downs h) (.record b) =
          .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address
            ((TcpLayerTopDataGeneralRx.openRx row0 row0.now.val (tcpOcts bytes.val) arv .process
              ceHon q samp).input m)) := by
        rw [hb_eq]
        exact below_of_dgArrival h proto dg haddr hnet hbytes rfl rfl hrem_a.symm hloc_a.symm
      obtain ⟨relS, atS, onS⟩ := TcpLayerTopDataGeneralGo.arrive_process_step_rel_of_out rel1b hR
        hRows hNb hDue hslot1b h4t0 hcs_eq hmatch hb hout
        (by change now1.val = max now1.val now1.val; rw [Nat.max_self]) rfl rfl rfl rfl rfl hrep'
        hadv' rfl rfl hcnt' hother' hat'
      -- the take writes the same row back
      obtain ⟨rows_final, htake, hcount, hrowF, hotherF⟩ := take_general_closing_ticked mem laws s1
        net bytes sy (dgCeBit dg) now1 now1 hdec hseg hign_seg hfind1 ⟨n1, hcount1, hi1, hread1⟩
        state hclk1 hle quiet htw harr ⟨hout.not_closed, hout.not_listen⟩
      let after : Tcp M Bf Rn Rw Ow := { s1 with
        clock := now1
        rows := rows_final
        reports_owed := final.reports.pending || (row.reports.pending || s1.reports_owed)
        advice_owed := row.retrans.negative_advice_owed || s1.advice_owed }
      have hobs' : TcpObsEq mem after s' := by
        refine ⟨rfl, ?_, ?_⟩
        · rw [hcount, hcnt', ecount]
        · intro j
          by_cases hj : j = i
          · subst hj; rw [hrowF, hat']
          · rw [hotherF j hj, hother' j hj, hup.other j hj]
      let es : List (CallsEv Msg) := procEv (slotRecordId i row0) inc.pair
        (TcpLayerTopDataGeneralRx.openRx row0 row0.now.val (tcpOcts bytes.val) arv .process ceHon q
          samp) m :: rest
      have relA : TcpTopRel mem laws config key after (L ++ es) (h ++ [.below b]) :=
        tcpTopRel_of_obsEq hobs' relS
      refine ⟨.Done, after, harrive_of after htake, trivial, Or.inl ⟨[.clockTick t] ++ es, ?_, ?_, ?_,
        (fun h => by cases h), (fun _ h => by cases h)⟩⟩
      · exact (by simpa only [L, List.append_assoc] using relA :
          TcpTopRel mem laws config key after (l ++ ([.clockTick t] ++ es)) (h ++ [.below b]))
      · intro event member at' time
        rcases List.mem_append.mp member with inClock | inStep
        · exact atC event inClock at' time
        · rw [hL] at atS
          exact atS event inStep at' time
      · intro recover
        rw [hL] at onS
        simpa only [L, List.append_assoc] using onS (onC recover)
    · exact nonGo dg src dst net bytes decoded sg harrival step c2 hgo hstepGo

#print axioms close_quiet

/-- `close_quiet` on a CLOSING row. -/
theorem closing_quiet {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl) (rel : TcpTopRel mem laws config key s l h)
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (selected : TcpLayerTopCloseArrivalRoute.SelectedCloseArrival mem laws config key s l b i row hasFin)
    (state : row.state = .Closing)
    (quiet : ¬ (row.timers.wake ≤ arrivalClock s now ∧ row.timers.wake < seq.FAR))
    (go : CloseGoStep)
    (offers : ∀ (L : List (CallsEv Msg)) nm (inc : Inc Msg),
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm { row with now := arrivalClock s now } inc →
      TcpLayerTopDataGeneralEnvTrace.CrossingOffers { row with now := arrivalClock s now }
        inc.agreed inc.proto)
    (crossing : ∀ (L : List (CallsEv Msg)) nm (inc : Inc Msg),
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm { row with now := arrivalClock s now } inc →
      ∀ x : Rx, x.seg.header.flags.syn = true → crossingSynAck inc.proto x = false)
    (challenge : ∀ (L : List (CallsEv Msg)) nm (inc : Inc Msg),
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm { row with now := arrivalClock s now } inc →
      row.settings.challenge_limit.val = challengeLimitNow tcpEndpointConfig (entries inc.log) ∧
      row.settings.challenge_interval_ms.val = challengeIntervalNow tcpEndpointConfig (entries inc.log) ∧
      row.incarnation.challenge.count.val ≤ TcpLayerTopDataRfcRx.challengeCountSince
        (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log)
        row.incarnation.challenge.window_ms.val)
    (returns : ∀ dg src dst net bytes decoded sg, DecodedArrival b dg src dst net bytes decoded sg →
      ∃ (reply : arrive.Reply) (final : conn.Conn Bf Rn),
        CloseRun mem row decoded sg bytes (dgCeBit dg) (arrivalClock s now) reply final)
    (reset : ∀ dg src dst net bytes decoded sg, DecodedArrival b dg src dst net bytes decoded sg →
      (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = true → ArriveObl mem laws config key s l h now b)
    (nonGo : ∀ dg src dst net bytes decoded sg, DecodedArrival b dg src dst net bytes decoded sg →
      ∀ (step : arrive.Step) (c2 : conn.Conn Bf Rn),
        CloseAck mem row decoded sg (dgCeBit dg) (arrivalClock s now) step c2 → step ≠ .Go →
        ArriveObl mem laws config key s l h now b) :
    ArriveObl mem laws config key s l h now b :=
  close_quiet now b rel selected (.inl state) quiet go offers crossing challenge returns reset nonGo

#print axioms closing_quiet

/-- `close_quiet` on a LAST-ACK row. -/
theorem lastAck_quiet {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl) (rel : TcpTopRel mem laws config key s l h)
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (selected : TcpLayerTopCloseArrivalRoute.SelectedCloseArrival mem laws config key s l b i row hasFin)
    (state : row.state = .LastAck)
    (quiet : ¬ (row.timers.wake ≤ arrivalClock s now ∧ row.timers.wake < seq.FAR))
    (go : CloseGoStep)
    (offers : ∀ (L : List (CallsEv Msg)) nm (inc : Inc Msg),
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm { row with now := arrivalClock s now } inc →
      TcpLayerTopDataGeneralEnvTrace.CrossingOffers { row with now := arrivalClock s now }
        inc.agreed inc.proto)
    (crossing : ∀ (L : List (CallsEv Msg)) nm (inc : Inc Msg),
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm { row with now := arrivalClock s now } inc →
      ∀ x : Rx, x.seg.header.flags.syn = true → crossingSynAck inc.proto x = false)
    (challenge : ∀ (L : List (CallsEv Msg)) nm (inc : Inc Msg),
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm { row with now := arrivalClock s now } inc →
      row.settings.challenge_limit.val = challengeLimitNow tcpEndpointConfig (entries inc.log) ∧
      row.settings.challenge_interval_ms.val = challengeIntervalNow tcpEndpointConfig (entries inc.log) ∧
      row.incarnation.challenge.count.val ≤ TcpLayerTopDataRfcRx.challengeCountSince
        (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log)
        row.incarnation.challenge.window_ms.val)
    (returns : ∀ dg src dst net bytes decoded sg, DecodedArrival b dg src dst net bytes decoded sg →
      ∃ (reply : arrive.Reply) (final : conn.Conn Bf Rn),
        CloseRun mem row decoded sg bytes (dgCeBit dg) (arrivalClock s now) reply final)
    (reset : ∀ dg src dst net bytes decoded sg, DecodedArrival b dg src dst net bytes decoded sg →
      (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = true → ArriveObl mem laws config key s l h now b)
    (nonGo : ∀ dg src dst net bytes decoded sg, DecodedArrival b dg src dst net bytes decoded sg →
      ∀ (step : arrive.Step) (c2 : conn.Conn Bf Rn),
        CloseAck mem row decoded sg (dgCeBit dg) (arrivalClock s now) step c2 → step ≠ .Go →
        ArriveObl mem laws config key s l h now b) :
    ArriveObl mem laws config key s l h now b :=
  close_quiet now b rel selected (.inr state) quiet go offers crossing challenge returns reset nonGo

#print axioms lastAck_quiet

end TcpLayerTopCloseArriveClosingGo
