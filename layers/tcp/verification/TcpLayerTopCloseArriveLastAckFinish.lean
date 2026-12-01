import TcpLayerTopCloseArriveLastAckBurst
import TcpLayerTopCloseArriveLastAckRow
import TcpLayerTopHandshakeTakeRow
import TcpLayerTopHandshakeRowSpecs
import TcpLayerTopCloseArriveSpec
import TcpLayerTopDataGeneralRowWith
import TcpLayerTopDataGeneralOpenBranch
import TcpLayerTopDataGeneralClassifyRun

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

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseLog TcpLayerTopCloseFrame
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseHelpers TcpLayerTopCloseReopen
open TcpLayerTopCloseArriveLastAckLog TcpLayerTopCloseArriveLastAckBurst

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveLastAckFinish

open TcpLayerTopHandshakeSynRecvTake (StampMarks ResetMarks)
open TcpLayerTopHandshakeTakeRow (TakeOut)


/-- A selected LAST-ACK row at the host clock is written back with its
normal close report after the actual decoded arrival closes it. The
quiet timer guard excludes a preceding timer transition. -/
theorem take_general_lastAck_closed {M Bf Rn Rw Ow : Type}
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
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s.key decoded sg bytes net
      decoded.fields.source_port decoded.fields.destination_port ce row.now =
        ok (arrive.Reply.None, closed))
    (hclose : LastAckCloseRel laws config i row closed row.now) :
    ∃ rows_final, Tcp.take_general mem s net bytes sy ce now =
        ok (.Row i, { s with
          clock := row.now
          rows := rows_final
          reports_owed := true
          advice_owed := row.retrans.negative_advice_owed || s.advice_owed }) ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count rows_final =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows_final i = ok (some closed) ∧
      (∀ j, j ≠ i → mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows_final j =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j) ∧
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
  have hrow2 : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s2.rows i = ok (some row) := by
    change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some row)) i = _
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
    change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some row)) j = _
    rw [eread]; simp only [hj, ↓reduceIte]

#print axioms take_general_lastAck_closed


/-- The native LAST-ACK arrival uses the decoded SACK and CE branch. An
in-range ACK beyond our transmitted FIN supplies the closed-row frame and
the actual `arrive_row_with` result, after the preceding checks passed. -/
theorem lastAck_arrive_row_closed {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} (laws : TcpStorageLaws mem) (config : memory.Config)
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {i : Usize}
    (row : conn.Conn Bf Rn) (key : Std.Array U8 32#usize)
    (decoded : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg) (bytes : Slice U8)
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) (ce : Bool) (ends : conn.Ends)
    {a : Agreed} {p : List Event} {rs : ReceiveState} {ack : U64}
    (hwf : SlotWf laws config cs l i row)
    (env : TcpLayerTopDataGeneralClassify.OpenEnv (bufLaw laws) (runsLaw laws) row a p rs)
    (hla : row.state = .LastAck) (hreset : row.reset = .None)
    (hwake : ¬ (row.timers.wake ≤ row.now ∧ row.timers.wake < seq.FAR))
    (hends : ends_of net sp dp = ok ends)
    (hrst : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false)
    (hmissing : TcpLayerTopDataGeneralOpenBranch.missingStamp row sg = false)
    (hchecks : TcpLayerTopDataGeneralOpenBranch.ChecksPass
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row sg)
    (hsyn : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = false)
    (hack_flag : (TcpProtoSpec.Flags.ofNat sg.flags.val).ack = true)
    (hlift : seq.lift_seq row.send.una sg.ack = ok ack)
    (hin : row.send.una.val - row.send.max_window.val ≤ ack.val ∧ ack.val ≤ row.send.max.val)
    (hfin : ∃ at' : U64, row.send.fin = conn.Fin.Sent at' ∧
      at'.val < (if row.send.una.val < ack.val then ack.val else row.send.una.val)) :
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
        mem.coreconvertAsMutSelf_RunsSliceRunInst row sg bytes sack sack_len ce' = ok (reply, final) →
      ∃ ackRow,
        arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row sg sack sack_len = ok (.Drop, ackRow) ∧
        reply = .None ∧ final = { ackRow with owes := ackRow.ack_owed || ackRow.owes } ∧
        arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row key decoded sg bytes net sp dp ce row.now =
            ok (.None, final) ∧ LastAckCloseRel laws config i row final row.now := by
  intro useWith sack sack_len ce' reply final run
  have inactive : row.state ≠ .SynReceived := by
    rw [hla]
    exact conn.State.noConfusion
  have hunsent := TcpLayerArrive.syn_ack_unsent_false
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row (.inl inactive)
  obtain ⟨step, ackRow, hack, hstop, -⟩ := TcpLayerTopDataGeneralOpenBranch.aogw_ack
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row sg bytes sack sack_len ce' reply final row run hrst hunsent hmissing hchecks
    ⟨hsyn, rfl⟩ hack_flag
  obtain ⟨hdrop, -, -, hclose⟩ := TcpLayerTopCloseArriveLastAckRow.lastAck_close_row_fin_acked
    laws config hwf env hla hreset (now1 := row.now) (le_refl _) hack hlift hin hfin
  have hnotgo : step ≠ .Go := by rw [hdrop]; exact arrive.Step.noConfusion
  obtain ⟨hreply, hframe⟩ := hstop hnotgo
  have hnone : reply = .None := by
    simpa only [hdrop, TcpLayerTopDataGeneralOpenBranch.stepReply] using hreply
  have htick : TcpLayerTopDataGeneralRowWith.rowTick
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row row.now = ok row := by
    have hng : ¬ (row.now > row.now) := Nat.lt_irrefl _
    simp only [TcpLayerTopDataGeneralRowWith.rowTick, hng, ↓reduceIte,
      Bool.and_eq_true, decide_eq_true_eq, hwake]
  have hrow := TcpLayerTopDataGeneralRowWith.arrive_row_with_open_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row row key decoded sg bytes net sp dp ce row.now ends htick
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hla)))))) hends
  have hroute := TcpLayerTopCloseArriveSyncSpec.arrive_open_with_reduce_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row decoded sg bytes ends ce row.now
    (TcpLayerTopCloseArriveSpec.reopenTwScope_false_of_state row sg
      (by rw [hla]; exact conn.State.noConfusion))
    (Or.inl (by rw [show row.incarnation.state = .LastAck from hla]; exact conn.State.noConfusion))
    (by rw [show row.incarnation.state = .LastAck from hla]; exact conn.State.noConfusion)
  change _ = arrive.Conn.arrive_open_general_with _ _ _ _ row sg bytes sack sack_len ce' at hroute
  refine ⟨ackRow, ?_, hnone, hframe, ?_, ?_⟩
  · simpa only [hdrop] using hack
  · rw [hrow, hroute, run, hnone]
  · rw [hframe]; exact hclose

#print axioms lastAck_arrive_row_closed

/-- **LAST-ACK -> CLOSED, the host step** (RFC 9293 §3.10.7.4): on a
LAST-ACK row whose arrival's ACK acknowledges our FIN, the host that holds
the closed row, the call's clock and the pending report keeps `TcpTopRel`
with the burst's events, all at the call's clock and on time. -/
theorem lastAck_close_step {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize)
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl)
    (hrel : TcpTopRel mem laws config key s l h)
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {i : Usize} {row c' : conn.Conn Bf Rn} {rows_final : Rw}
    {cs : Nat → List (Inc Msg)} {pre : List (Inc Msg)} {inc : Inc Msg}
    {segSpec : TcpProtoSpec.Segment} {x : Rx} {rs : ReceiveState} {now1 : U64}
    {rsE : List (Entry Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNb : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hact : ActiveRowInc mem laws s cs l i row inc)
    (hcs_eq : cs (slotRecordId i row) = pre ++ [inc])
    (hla : row.state = conn.State.LastAck)
    (hclk_le : s.clock.val ≤ now1.val)
    (hnow1_clk : now1.val = (tcpHostForm config.receive_bytes key).clock l now)
    (hb_eq : b = .Upward (.Transport proto dg))
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (hnet : network_of src dst = ok (some net))
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hrem_a : toAddr src = inc.pair.remoteSocket.address)
    (hloc_a : toAddr dst = inc.pair.localSocket.address)
    (hloc_port : segSpec.header.dstPort = inc.pair.localSocket.port)
    (hrem_port : segSpec.header.srcPort = inc.pair.remoteSocket.port)
    (hnet_pair : network inc.pair = some (netSwap (TcpSegmentRfc.netOf net)))
    (hcnt_f : mem.fictionet_corelayerRowsSelf_RowsConnInst.count rows_final =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (hget_fi : mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows_final i = ok (some c'))
    (hget_fne : ∀ j, j ≠ i → mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows_final j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (hxt : x.t = now1.val) (hxb : x.bytes = tcpOcts bytes.val)
    (hxarr : x.arrival = dgArrival dg net segSpec)
    (hact_proc : x.d.action = .process)
    (hnd : Lookup.discardsIngress x.arrival = false)
    (hrs : receiveState inc.agreed inc.proto = some rs) (hdone : rs.finDone = true)
    (hiss1 : (sndState inc.agreed (inc.proto ++ [.received x])).iss = (sndState inc.agreed inc.proto).iss)
    (hend1 : ended (inc.proto ++ [.received x]) = false)
    (hnrst1 : awaitingRstClose (inc.proto ++ [.received x]) = false)
    (hpab1 : pendingAbort inc.agreed (inc.proto ++ [.received x]) = false)
    (hla1 : lastAck inc.agreed (inc.proto ++ [.received x]) = true)
    (hfa1 : ourFinAcked inc.agreed (inc.proto ++ [.received x]) = true)
    (htw1 : timeWait inc.agreed (inc.proto ++ [.received x]) = false)
    (hws1 : crossingSyns (inc.proto ++ [.received x]) = false →
      (∀ s1 ∈ ourSyns (inc.proto ++ [.received x]), ∀ s2 ∈ ourSyns (inc.proto ++ [.received x]),
        s1.wsValues.isEmpty = s2.wsValues.isEmpty) ∧
      (∀ s1 ∈ peerSyns (inc.proto ++ [.received x]), ∀ s2 ∈ peerSyns (inc.proto ++ [.received x]),
        s1.wsValues.isEmpty = s2.wsValues.isEmpty))
    (hrsE : ∀ e ∈ rsE, IsAckReact e ∧ e.time = x.t)
    (htrk : ∀ k, k ≤ rsE.length →
      EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key (netSwap (TcpSegmentRfc.netOf net)) 0
        tcpEndpointConfig inc.agreed
        (entries inc.log ++ .received x { localAddress := toAddr dst, ipOptions := [] } :: rsE.take k)
        inc.start.isReopened)
    (hno1 : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log ++ .received x { localAddress := toAddr dst, ipOptions := [] } :: rsE)
      inc.start.isReopened)
    (hclose : LastAckCloseRel laws config i row c' now1) :
    let r := tcpHostForm config.receive_bytes key
    ∃ es, TcpTopRel mem laws config key
        { s with clock := now1, rows := rows_final, reports_owed := true } (l ++ es) (h ++ [.below b]) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) ∧
      -- the step's witness, the other records unchanged (for `lastAck_close_recordsStep`)
      ∃ cs', HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
          (toHostLog (l ++ es)) cs' ∧
        RowsInv mem laws config key { s with clock := now1, rows := rows_final, reports_owed := true }
          cs' (l ++ es) ∧
        NotBeforeInv mem laws { s with clock := now1, rows := rows_final, reports_owed := true }
          cs' (l ++ es) ∧
        DueInv mem laws { s with clock := now1, rows := rows_final, reports_owed := true }
          cs' (l ++ es) ∧
        ∀ n, n ≠ slotRecordId i row → cs' n = cs n := by
  intro _
  let s' : Tcp M Bf Rn Rw Ow := { s with clock := now1, rows := rows_final, reports_owed := true }
  let net' := netSwap (TcpSegmentRfc.netOf net)
  let m : RecvMore := { localAddress := toAddr dst, ipOptions := [] }
  let nmId : Nat := slotRecordId i row
  let e1 : Ev Msg := .entry (.received x m)
  let x1 : Tagged Msg := { pair := some inc.pair, opens := none, ev := e1 }
  let ec : Ev Msg := .entry (.wire (.closed x.t .finished))
  let xc : Tagged Msg := reactTag (.wire (.closed x.t .finished))
  let er : Ev Msg := .entry (.report x.t .closedNormally)
  let xr : Tagged Msg := { pair := none, opens := none, ev := er }
  let qs : List (Entry Msg) := rsE ++ [.wire (.closed x.t .finished)]
  let es : List (CallsEv Msg) :=
    ((x1 :: qs.map reactTag).map fun y => CallsEv.host (HostEv.conn nmId y)) ++
      [.queueReport nmId x.t .closedNormally]
  let xs : List (Tagged Msg) := (x1 :: qs.map reactTag) ++ [xr]
  let l' : List (CallsEv Msg) := l ++ es
  let inc1 : Inc Msg := TcpLayerTopRecoverable.extendLast inc e1
  let cs1 : Nat → List (Inc Msg) := TcpLayerTopRecoverable.csSnoc cs nmId pre inc e1
  let incR : Inc Msg := reactExtend inc1 rsE
  let cs2 : Nat → List (Inc Msg) := fun n => if n = nmId then pre ++ [incR] else cs1 n
  let incC : Inc Msg := TcpLayerTopRecoverable.extendLast incR ec
  let cs3 : Nat → List (Inc Msg) := TcpLayerTopRecoverable.csSnoc cs2 nmId pre incR ec
  let incF : Inc Msg := TcpLayerTopRecoverable.extendLast incC er
  let cs' : Nat → List (Inc Msg) := TcpLayerTopRecoverable.csSnoc cs3 nmId pre incC er
  have hClk := hrel.clock_inv
  have hQ := hrel.host_queue
  have hslot := hact.1
  have hrmi := hact.2.2.2
  have hinc_mem : inc ∈ cs nmId := by rw [hcs_eq]; simp
  obtain ⟨net0, hnet0_p, hev_inc, -⟩ := (hR.1 nmId hrmi.in_names).2.2.2.2.2.2.2.2 inc hinc_mem
  have hnet0_eq : net0 = net' := by rw [hnet_pair] at hnet0_p; exact (Option.some.inj hnet0_p).symm
  subst hnet0_eq
  have hrsE' : ∀ e ∈ rsE, IsAckReact e := fun e he => (hrsE e he).1
  -- the record's logs and protocol logs
  have hinc1_ent : entries inc1.log = entries inc.log ++ [.received x m] :=
    entries_extendLast_entry inc (.received x m)
  have hinc1_proto : inc1.proto = inc.proto ++ [.received x] := by
    show proj (entries inc1.log) = _
    rw [hinc1_ent]; simp [proj, List.filterMap_append, Entry.event?]; rfl
  have hincR_ent : entries incR.log = entries inc.log ++ .received x m :: rsE := by
    rw [entries_reactExtend, hinc1_ent]; simp
  have hincR_proto : incR.proto = inc.proto ++ [.received x] := by
    rw [proto_reactExtend inc1 rsE hrsE', hinc1_proto]
  have hprojR : proj (entries inc.log ++ .received x m :: rsE) = inc.proto ++ [.received x] := by
    rw [← hincR_ent]; exact hincR_proto
  have hincC_ent : entries incC.log =
      (entries inc.log ++ .received x m :: rsE) ++ [.wire (.closed x.t .finished)] := by
    rw [entries_extendLast_entry, hincR_ent]
  have hincC_proto : incC.proto = (inc.proto ++ [.received x]) ++ [.closed x.t .finished] := by
    show proj (entries incC.log) = _
    rw [hincC_ent, TcpLayerTopHandshakeReclaim.proj_snoc_closed, hprojR]
  have hincF_ent : entries incF.log =
      (entries inc.log ++ .received x m :: rsE) ++ [.wire (.closed x.t .finished)] ++
        [.report x.t .closedNormally] := by
    rw [entries_extendLast_entry, hincC_ent]
  have hincF_proto : incF.proto = (inc.proto ++ [.received x]) ++ [.closed x.t .finished] := by
    show proj (entries incF.log) = _
    rw [hincF_ent, TcpLayerTopCloseUserRfc.proj_snoc_report, TcpLayerTopHandshakeReclaim.proj_snoc_closed, hprojR]
  -- times
  have hhost_le : ∀ e ∈ toHostLog l, ∀ ta, e.time = some ta → ta ≤ x.t := fun e he ta hta =>
    by rw [hxt]; exact Nat.le_trans (hClk.host_time_le e he ta hta) hclk_le
  have htr_le : ∀ e ∈ entries inc.log, e.time ≤ x.t :=
    TcpLayerTopRecoverable.entries_time_le_of_hostReads hR hhost_le hrmi.in_names inc hinc_mem
  have htimesR : ∀ y ∈ entries inc.log ++ .received x m :: rsE, y.time ≤ x.t := by
    intro y hy
    rcases List.mem_append.mp hy with h0 | h0
    · exact htr_le y h0
    · rcases List.mem_cons.mp h0 with rfl | h1
      · exact le_refl _
      · exact le_of_eq (hrsE y h1).2
  -- the endpoint log after the reaction entries, then closed
  have htrR : EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net' 0 tcpEndpointConfig
      inc.agreed (entries inc.log ++ .received x m :: rsE) inc.start.isReopened := by
    have h0 := htrk rsE.length (le_refl _)
    rwa [List.take_of_length_le (le_refl _)] at h0
  have hno_abortR : (entries inc.log ++ .received x m :: rsE).any Entry.abortCall = false := by
    have hr : rsE.any Entry.abortCall = false := List.any_eq_false.mpr (fun e he => by
      rcases hrsE' e he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [Entry.abortCall])
    rw [List.any_append, hrmi.no_abort_call, Bool.false_or, List.any_cons, hr]; rfl
  obtain ⟨htrC, htrF, hnoF⟩ := lastAck_close_endpoint (t := x.t) htrR hno1 hno_abortR htimesR
    (by rw [hprojR]; exact hend1) (by rw [hprojR]; exact hnrst1) (by rw [hprojR]; exact hpab1)
    (by rw [hprojR]; exact hla1) (by rw [hprojR]; exact hfa1) (by rw [hprojR]; exact htw1)
  -- `HostReads`, step 1: `.received x m`
  have hok1 : inc1.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig := by
    refine ⟨net', hnet_pair, ?_, ?_⟩
    · intro ev hev
      simp only [inc1, TcpLayerTopRecoverable.extendLast, List.mem_append, List.mem_singleton] at hev
      rcases hev with h0 | rfl
      · exact hev_inc ev h0
      · trivial
    · have h0 := htrk 0 (Nat.zero_le _)
      rw [List.take_zero] at h0
      rw [hinc1_ent]; exact h0
  have hxs : x.seg = segSpec := by unfold Rx.seg; rw [hxarr]; rfl
  have hrec_nm := hR.1 nmId hrmi.in_names
  have hlen_sub : (subLog nmId (toHostLog l)).length = TcpLayerTopRecoverable.total pre + inc.own.length := by
    have hflat := hrec_nm.2.2.2.2.2.1; rw [hcs_eq] at hflat
    have := congrArg List.length hflat; simp only [List.length_map] at this
    rw [this]; simp [TcpLayerTopRecoverable.total]
  have hcur_nm : current (pre ++ [inc]) (TcpLayerTopRecoverable.total pre + inc.own.length) =
      some (inc, inc.log) :=
    TcpLayerTopRecoverable.current_last inc pre
  have hph_sync : phase inc.agreed inc.proto = .synchronized := by
    have := hrmi.phase_eq; unfold rowPhase at this; rw [hla] at this; exact this
  have hph_ne_start : (phase inc.agreed inc.proto == .start) = false := by rw [hph_sync]; rfl
  have hrecAt_nm : recordAt cs (toHostLog l) nmId = ⟨[inc.pair], []⟩ := by
    unfold recordAt stateOf; rw [hcs_eq, hlen_sub, hcur_nm]; dsimp only
    rw [show proj (entries inc.log) = inc.proto from rfl, hrmi.not_ended, hph_ne_start]; rfl
  have hdisp1 : Lookup.Dispatch (held cs (toHostLog l)) inc.pair x.arrival (.tcb inc.pair) :=
    ⟨hnd, rfl, List.mem_flatMap.mpr ⟨nmId, hrmi.in_names, by rw [hrecAt_nm]; simp⟩⟩
  have hre1 : IncReopens (tcpLocalConfigOf config.receive_bytes) key 0 (pre ++ [inc1]) :=
    incReopens_extendLast_nonToListen hR hrmi.in_names hcs_eq hhost_le rfl
      (fun r m0 he => by
        obtain ⟨rfl, rfl⟩ := Entry.received.inj (Ev.entry.inj he)
        rw [hact_proc]; decide)
      (fun _ h0 => by dsimp only [e1] at h0; cases h0)
      (by rw [hinc1_proto]; exact hiss1) hok1
  have hR1 : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog l ++ [HostEv.conn nmId x1]) cs1 :=
    TcpLayerTopDataRfcHostRx.hostReads_snoc_conn_received hR hrmi.in_names hcs_eq hrmi.not_ended
      (by rw [hph_sync]; decide) hhost_le hok1
      ⟨by rw [hxs]; exact hloc_port, by rw [hxs]; exact hrem_port, hloc_a⟩
      ⟨by rw [hact_proc]; decide, by rw [hact_proc]; decide⟩ hre1 hdisp1
  -- `HostReads`, step 2: the reaction entries
  have hcs1_nm : cs1 nmId = pre ++ [inc1] := by simp [cs1, TcpLayerTopRecoverable.csSnoc, inc1]
  have hnm1 : nmId ∈ names (toHostLog l ++ [HostEv.conn nmId x1]) := by
    rw [TcpLayerTopRecoverable.names_append]; exact List.mem_append_left _ hrmi.in_names
  have hhost_le1 : ∀ e ∈ toHostLog l ++ [HostEv.conn nmId x1], ∀ ta, e.time = some ta → ta ≤ x.t := by
    intro e he ta hta; rw [List.mem_append, List.mem_singleton] at he
    rcases he with h0 | rfl
    · exact hhost_le e h0 ta hta
    · simp [x1, e1, HostEv.time, Ev.time, Entry.time] at hta; omega
  have hokR : ∀ k, k ≤ rsE.length →
      (reactExtend inc1 (rsE.take k)).Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig := by
    intro k hk
    refine reactExtend_ok hok1 (fun n0 hn0 => ?_) (fun e he => hrsE' e (List.mem_of_mem_take he))
    have hn0' : network inc.pair = some n0 := hn0
    rw [hnet_pair] at hn0'; obtain rfl := Option.some.inj hn0'
    have h0 := htrk k hk
    rw [hinc1_ent, List.append_assoc]; exact h0
  have hns1 : nextStart inc1.toConn ≠ .listen := by
    have hp : inc1.toConn.proto = inc.proto ++ [.received x] := hinc1_proto
    unfold nextStart
    rw [hp, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    simp [hact_proc]
  have hR2 := hostReads_reacts (t := x.t) rsE hR1 hnm1 hcs1_nm hns1 hhost_le1
    (fun e he => ⟨hrsE' e he, (hrsE e he).2⟩) hokR
  -- `HostReads`, step 3: `.wire (.closed t .finished)`
  let L2 : List (HostEv Msg) :=
    (toHostLog l ++ [HostEv.conn nmId x1]) ++ rsE.map (fun e => HostEv.conn nmId (reactTag e))
  have hcs2_nm : cs2 nmId = pre ++ [incR] := by simp [cs2]
  have hnm2 : nmId ∈ names L2 := by
    rw [TcpLayerTopRecoverable.names_append]; exact List.mem_append_left _ hnm1
  have hhost_le2 : ∀ e ∈ L2, ∀ ta, e.time = some ta → ta ≤ x.t := by
    intro e he ta hta
    rcases List.mem_append.mp he with h0 | h0
    · exact hhost_le1 e h0 ta hta
    · obtain ⟨e', he', rfl⟩ := List.mem_map.mp h0
      simp [reactTag, HostEv.time, Ev.time] at hta
      rw [← hta, (hrsE e' he').2]
  have hokR_full : incR.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig := by
    have h0 := hokR rsE.length (le_refl _)
    rwa [List.take_of_length_le (le_refl _)] at h0
  obtain ⟨nR, hnR, hownR, -⟩ := hokR_full
  have hnR_eq : nR = net' := by
    have h0 : network inc.pair = some nR := hnR
    rw [hnet_pair] at h0; exact (Option.some.inj h0).symm
  subst hnR_eq
  have hendC : ended incC.proto = true := by
    rw [hincC_proto]; exact TcpLayerTopHandshakeReclaim.ended_snoc_closed _ _ _
  have hokC : incC.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig := by
    refine ⟨net', hnet_pair, ?_, by rw [hincC_ent]; exact htrC⟩
    intro ev hev
    simp only [incC, TcpLayerTopRecoverable.extendLast, List.mem_append, List.mem_singleton] at hev
    rcases hev with h0 | rfl
    · exact hownR ev h0
    · trivial
  have hreC : IncReopens (tcpLocalConfigOf config.receive_bytes) key 0 (pre ++ [incC]) :=
    incReopens_extendLast_closeAbort hR2 hnm2 hcs2_nm hhost_le2 rfl
      (fun _ _ h0 => by dsimp only [ec] at h0; cases h0) (fun _ h0 => by dsimp only [ec] at h0; cases h0)
      (by rw [hincC_proto, hincR_proto, TcpLayerTopHandshakeReclaim.sndState_snoc_closed]) hokC
  have hR3 : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (L2 ++ [HostEv.conn nmId xc]) cs3 :=
    TcpLayerTopRecoverable.hostReads_snoc hR2 hnm2 hcs2_nm xc hhost_le2 rfl
      (tagOk_none incR.pair (.wire (.closed x.t .finished)) rfl rfl rfl)
      rfl rfl (fun _ _ => trivial)
      (fun _ => nextStart_of_closed incR x.t .finished (by decide))
      (fun p hp => by rw [stateOf_end_tcbs_empty pre incR xc.ev _ hendC] at hp; cases hp)
      hokC hreC
  -- `HostReads`, step 4: `.report t .closedNormally`
  have hcs3_nm : cs3 nmId = pre ++ [incC] := by simp [cs3, TcpLayerTopRecoverable.csSnoc, incC]
  have hnm3 : nmId ∈ names (L2 ++ [HostEv.conn nmId xc]) := by
    rw [TcpLayerTopRecoverable.names_append]; exact List.mem_append_left _ hnm2
  have hhost_le3 : ∀ e ∈ L2 ++ [HostEv.conn nmId xc], ∀ ta, e.time = some ta → ta ≤ x.t := by
    intro e he ta hta; rw [List.mem_append, List.mem_singleton] at he
    rcases he with h0 | rfl
    · exact hhost_le2 e h0 ta hta
    · simp [xc, reactTag, HostEv.time, Ev.time, Entry.time, Event.time] at hta; omega
  have hendF : ended incF.proto = true := by
    rw [hincF_proto]; exact TcpLayerTopHandshakeReclaim.ended_snoc_closed _ _ _
  have hokF : incF.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig := by
    refine ⟨net', hnet_pair, ?_, by rw [hincF_ent]; exact htrF⟩
    intro ev hev
    simp only [incF, incC, TcpLayerTopRecoverable.extendLast, List.mem_append, List.mem_singleton] at hev
    rcases hev with (h0 | rfl) | rfl
    · exact hownR ev h0
    · trivial
    · trivial
  have hreF : IncReopens (tcpLocalConfigOf config.receive_bytes) key 0 (pre ++ [incF]) :=
    incReopens_extendLast_closeAbort hR3 hnm3 hcs3_nm hhost_le3 rfl
      (fun _ _ h0 => by dsimp only [er] at h0; cases h0) (fun _ h0 => by dsimp only [er] at h0; cases h0)
      (by rw [hincF_proto, hincC_proto]) hokF
  have hnsF : nextStart incF.toConn = .fresh := by
    have hp : incF.toConn.proto = (inc.proto ++ [.received x]) ++ [.closed x.t .finished] :=
      hincF_proto
    unfold nextStart
    rw [hp, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
  have hR4 : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      ((L2 ++ [HostEv.conn nmId xc]) ++ [HostEv.conn nmId xr]) cs' :=
    TcpLayerTopRecoverable.hostReads_snoc hR3 hnm3 hcs3_nm xr hhost_le3 rfl
      (tagOk_none incC.pair (.report x.t .closedNormally) rfl rfl rfl)
      rfl rfl (fun _ _ => trivial)
      (fun _ => hnsF)
      (fun p hp => by rw [stateOf_end_tcbs_empty pre incC xr.ev _ hendF] at hp; cases hp)
      hokF hreF
  have hhost_eq : toHostLog l' = toHostLog l ++ xs.map (HostEv.conn nmId) := by
    show toHostLog (l ++ es) = _
    rw [toHostLog_append, toHostLog_append, toHostLog_map_host, List.map_append]
    simp [toHostLog, xs, qs, xr, er]
  have hL4 : (L2 ++ [HostEv.conn nmId xc]) ++ [HostEv.conn nmId xr] =
      toHostLog l ++ xs.map (HostEv.conn nmId) := by
    simp [L2, xs, qs, xc, List.map_append, List.map_map, Function.comp_def, List.append_assoc]
  have hR' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l') cs' := by
    rw [hhost_eq, ← hL4]; exact hR4
  have hcs'_nm : cs' nmId = pre ++ [incF] := by simp [cs', TcpLayerTopRecoverable.csSnoc, incF]
  have hcs'_ne : ∀ n, n ≠ nmId → cs' n = cs n := fun n hn => by
    simp [cs', cs3, cs2, cs1, TcpLayerTopRecoverable.csSnoc, hn]
  -- slots and records
  have hnames_sub : ∀ n, n ∈ names (toHostLog l') → n ∈ names (toHostLog l) := by
    intro n hn
    rw [hhost_eq, TcpLayerTopRecoverable.names_append] at hn
    rcases List.mem_append.mp hn with h0 | h0
    · exact h0
    · rw [mem_names_map_conn h0]; exact hrmi.in_names
  have hslot_back : ∀ j r', SlotSome mem s' j r' → (j = i ∧ r' = c') ∨ (j ≠ i ∧ SlotSome mem s j r') := by
    intro j r' ⟨n, hn, hjlt, hrj⟩
    rw [hcnt_f] at hn
    by_cases hji : j = i
    · subst hji; rw [hget_fi] at hrj; exact Or.inl ⟨rfl, (Option.some.inj (Result.ok_injective hrj)).symm⟩
    · rw [hget_fne j hji] at hrj; exact Or.inr ⟨hji, n, hn, hjlt, hrj⟩
  have hslot_i' : SlotSome mem s' i c' := by
    obtain ⟨n, hn, hilt, -⟩ := hslot; exact ⟨n, by rw [hcnt_f]; exact hn, hilt, hget_fi⟩
  have hslot_other_fwd : ∀ j r, j ≠ i → SlotSome mem s j r → SlotSome mem s' j r := by
    intro j r hji ⟨n, hn, hjlt, hrj⟩
    exact ⟨n, by rw [hcnt_f]; exact hn, hjlt, by rw [hget_fne j hji]; exact hrj⟩
  have hid_c' : slotRecordId i c' = nmId := by
    dsimp only [nmId]; unfold slotRecordId; rw [hclose.generation]
  have hne_nm_other : ∀ j (r : conn.Conn Bf Rn), j ≠ i → slotRecordId j r ≠ nmId := by
    intro j r hji heq; unfold slotRecordId nmId at heq
    exact hji (congrArg fictionet_interface_streams.tcp.TcpName.row (tcpNameId_inj heq))
  have hact_back : ∀ j r' c0, ActiveRowInc mem laws s' cs' l' j r' c0 →
      j ≠ i ∧ slotRecordId j r' ≠ nmId ∧ ActiveRowInc mem laws s cs l j r' c0 := by
    intro j r' c0 ⟨hsl', hne_cl', hlast', hrmi'⟩
    rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨hji, hsl0⟩
    · exact absurd hclose.state hne_cl'
    · have hne_n := hne_nm_other j r' hji
      rw [hcs'_ne _ hne_n] at hlast'
      have hwfj := hRows.slot_wf j r' hsl0
      by_cases hlis : r'.state = .Listen
      · obtain ⟨-, c1, hlast1, hrmi1, -⟩ := hwfj.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hlis
        rw [hlast'] at hlast1; obtain rfl := Option.some.inj hlast1
        exact ⟨hji, hne_n, hsl0, hne_cl', hlast', hrmi1⟩
      · have hftj : HasFourTuple r'.state := by
          cases h0 : r'.state <;> first | exact absurd h0 hne_cl' | exact absurd h0 hlis | trivial
        obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
          c1, hlast1, hrmi1, -⟩ := hwfj.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hftj
        rw [hlast'] at hlast1; obtain rfl := Option.some.inj hlast1
        exact ⟨hji, hne_n, hsl0, hne_cl', hlast', hrmi1⟩
  -- `ClockInv`
  have hes_t : ∀ e ∈ es, e.time = some x.t := by
    intro e he
    rcases List.mem_append.mp he with h0 | h0
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h0
      rcases List.mem_cons.mp hy with rfl | hy'
      · rfl
      · obtain ⟨e', he', rfl⟩ := List.mem_map.mp hy'
        rcases List.mem_append.mp he' with h1 | h1
        · simp [CallsEv.time, HostEv.time, reactTag, Ev.time, (hrsE e' h1).2]
        · rw [List.mem_singleton] at h1; subst h1; rfl
    · rw [List.mem_singleton] at h0; subst h0; rfl
  have hl_le : ∀ a ∈ l, ∀ ta, a.time = some ta → ta ≤ x.t := fun a ha ta hta => by
    have h0 := time_le_latest config.receive_bytes key l a ha ta hta
    rw [← hClk.clock_eq] at h0; omega
  have hnd' : NonDecreasing l' := nonDecreasing_append_at hClk.non_decreasing hl_le hes_t
  have hlat_l' : (tcpHostForm config.receive_bytes key).latest l' = now1.val := by
    rw [TcpLayerTopCloseLog.latest_append,
      latest_all_at config.receive_bytes key es (by simp [es]) hes_t, ← hClk.clock_eq]
    omega
  have hhost_le' : ∀ e ∈ toHostLog l', ∀ ta, e.time = some ta → ta ≤ now1.val := by
    intro e he ta hta
    rw [hhost_eq, ← hL4, List.mem_append, List.mem_singleton] at he
    rcases he with h0 | rfl
    · rw [← hxt]; exact hhost_le3 e h0 ta hta
    · simp [xr, er, HostEv.time, Ev.time, Entry.time] at hta; omega
  have hClk' : ClockInv mem laws config.receive_bytes key s' l' :=
    { key_eq := hClk.key_eq, non_decreasing := hnd', clock_eq := hlat_l'.symm,
      host_time_le := hhost_le',
      owed_cap_pos := hClk.owed_cap_pos, owed_cap_ok := hClk.owed_cap_ok,
      owed_len_le := hClk.owed_len_le, owed_start_lt := hClk.owed_start_lt,
      turn_bound := fun n hn => hClk.turn_bound n (by rw [← hcnt_f]; exact hn),
      deferred_clock := fun hm0 => Nat.le_trans (hClk.deferred_clock hm0) hclk_le,
      row_now_le := fun j r' hsl' => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
        · exact hclose.now_le
        · exact Nat.le_trans (hClk.row_now_le j r' hsl0) hclk_le
      row_ecn_hold_clock := fun j r' hsl' => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨_, previous⟩
        · exact EcnHoldClock.of_closed hclose.state
        · exact (hClk.row_ecn_hold_clock j r' previous).clock_mono hclk_le
      row_fresh_isn := fun j r' hsl' => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨_, previous⟩
        · exact FreshIsnClock.of_closed hclose.state
        · exact (hClk.row_fresh_isn j r' previous).clock_mono hclk_le }
  -- `HostQueueInv`
  have hrow_get : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows i = ok (some row) := by
    obtain ⟨_, _, _, hr⟩ := hslot; exact hr
  have hne_cl : row.state ≠ conn.State.Closed := by rw [hla]; intro h0; cases h0
  have hQ' : HostQueueInv mem laws s' l' := by
    obtain ⟨ost, host, hlen, hk1, hnd, hab1, hab2⟩ := hQ.owed_match
    obtain ⟨prs, hprs, hpnd, hp1, hp2⟩ := hQ.pending_reports_match
    have howed_l' : owedState l' = some ost := by
      unfold owedState at host ⊢
      rw [show l' = l ++ es from rfl, owedFrom_append, host]
      show owedFrom ost (((x1 :: qs.map reactTag).map fun y => CallsEv.host (HostEv.conn nmId y)) ++
          [CallsEv.queueReport nmId x.t .closedNormally]) = some ost
      rw [owedFrom_append, owedFrom_map_host]
      simp [owedFrom, HostCalls.owedStep]
    have hprs' : pendingReports l' = some (prs ++ [(nmId, .closedNormally)]) := by
      unfold pendingReports at hprs ⊢
      rw [show l' = l ++ es from rfl, pendingReportsFrom_append, hprs]
      show pendingReportsFrom prs (((x1 :: qs.map reactTag).map fun y => CallsEv.host (HostEv.conn nmId y)) ++
          [CallsEv.queueReport nmId x.t .closedNormally]) = some (prs ++ [(nmId, .closedNormally)])
      rw [pendingReportsFrom_append, reportsFrom_map_host]
      simp [pendingReportsFrom, reportsStep, upsertReport_closedNormally]
    have hcl_none : row.reports.close = conn.CloseReport.None := hRows.live_no_close_report i row hslot hne_cl
    have hrpr_c' : rowPendingReports c' = .closedNormally :: rowPendingReports row := by
      unfold rowPendingReports; rw [hclose.reports]; simp [hcl_none]
    have hnot_mem_prs : (nmId, Report.closedNormally) ∉ prs := by
      intro hmem
      obtain ⟨j, rj, hslj, hidj, hrj⟩ := (hp2 nmId .closedNormally).mp hmem
      by_cases hji : j = i
      · subst hji; obtain ⟨_, _, _, hr0⟩ := hslj
        rw [hrow_get] at hr0; obtain rfl := Option.some.inj (Result.ok_injective hr0)
        unfold rowPendingReports at hrj; simp [hcl_none] at hrj
      · exact hne_nm_other j rj hji hidj
    refine
      { owed_match := ⟨ost, howed_l', hlen, hk1, hnd, ?_, ?_⟩
        deferred_rows_sync := ?_, deferred_row_logged := ?_, deferred_tw_live := ?_,
        deferred_owed_imp := hQ.deferred_owed_imp, deferred_mask_bits := hQ.deferred_mask_bits,
        deferred_at_far := hQ.deferred_at_far,
        reports_owed_sound := (fun h0 => by cases h0),
        advice_owed_sound := ?_,
        pending_reports_match := ⟨prs ++ [(nmId, .closedNormally)], hprs',
          List.nodup_append.mpr ⟨hpnd, List.nodup_singleton _, fun a ha b hb => by
            simp only [List.mem_singleton] at hb; subst hb; intro heq; subst heq; exact hnot_mem_prs ha⟩,
          ?_, ?_⟩ }
    · intro nm entry hmem
      obtain ⟨j, r, ends0, seqNo, tos, hop, tsp, tsv, tse, hsl0, hid0, hre0, hm0⟩ := hab1 nm entry hmem
      by_cases hji : j = i
      · subst hji; obtain ⟨_, _, _, hr0⟩ := hsl0
        rw [hrow_get] at hr0; obtain rfl := Option.some.inj (Result.ok_injective hr0)
        rw [hRows.live_no_reset j row hslot hne_cl] at hre0; cases hre0
      · exact ⟨j, r, ends0, seqNo, tos, hop, tsp, tsv, tse, hslot_other_fwd j r hji hsl0, hid0, hre0, hm0⟩
    · intro j r' ends0 seqNo tos hop tsp tsv tse hsl' hre'
      rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
      · rw [hclose.reset] at hre'; cases hre'
      · exact hab2 j r' ends0 seqNo tos hop tsp tsv tse hsl0 hre'
    · rintro ⟨j, r', hsl', hst', hdef'⟩
      rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
      · exact absurd hclose.state hst'
      · exact hQ.deferred_rows_sync ⟨j, r', hsl0, hst', hdef'⟩
    · intro j r' hsl' hst' hdef'
      rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
      · exact absurd hclose.state hst'
      · exact List.mem_append_left _ (hQ.deferred_row_logged j r' hsl0 hst' hdef')
    · intro j r' hsl' hst' hdef'
      rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
      · exact absurd hclose.state hst'
      · deferred_tw (hQ.deferred_tw_live j r' hsl0 hst' hdef')
    · intro hadv j r' hsl'
      rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
      · exact hclose.advice (hQ.advice_owed_sound hadv j row hslot)
      · exact hQ.advice_owed_sound hadv j r' hsl0
    · intro j r' hsl'
      rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
      · rw [hclose.reports, hrpr_c']; simp
      · exact hp1 j r' hsl0
    · intro nm rr; rw [List.mem_append, List.mem_singleton, hp2]; constructor
      · rintro (⟨j, r, hsl0, hid0, hin⟩ | heq)
        · by_cases hji : j = i
          · subst hji; obtain ⟨_, _, _, hr0⟩ := hsl0
            rw [hrow_get] at hr0; obtain rfl := Option.some.inj (Result.ok_injective hr0)
            exact ⟨j, c', hslot_i', hid_c'.trans hid0, by rw [hrpr_c']; exact List.mem_cons_of_mem _ hin⟩
          · exact ⟨j, r, hslot_other_fwd j r hji hsl0, hid0, hin⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          exact ⟨i, c', hslot_i', hid_c', by rw [hrpr_c']; exact List.mem_cons_self ..⟩
      · rintro ⟨j, r', hsl', hid', hin⟩
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
        · rw [hrpr_c', List.mem_cons] at hin
          rcases hin with rfl | hin0
          · exact Or.inr (Prod.ext (hid'.symm.trans hid_c') rfl)
          · exact Or.inl ⟨j, row, hslot, hid_c'.symm.trans hid', hin0⟩
        · exact Or.inl ⟨j, r', hsl0, hid', hin⟩
  -- `RowsInv`
  have hreop' : ∀ nm ∈ names (toHostLog l'), ∀ inc0 ∈ cs' nm,
      ∀ y0 m0, (inc0.start = .reopened ∧
        inc0.carried.getLast? = some (.entry (.received y0 m0))) → y0.d.queued = [] ∧ y0.seg.header.flags.fin = false := by
    intro nm hnm inc0 hinc0 y0 m0 hcar
    by_cases hnn : nm = nmId
    · subst hnn; rw [hcs'_nm, List.mem_append, List.mem_singleton] at hinc0
      rcases hinc0 with hpre | rfl
      · exact hRows.reopen_no_syn_data _ hrmi.in_names inc0 (by rw [hcs_eq]; exact List.mem_append_left _ hpre) y0 m0 hcar
      · exact hRows.reopen_no_syn_data _ hrmi.in_names inc hinc_mem y0 m0 hcar
    · rw [hcs'_ne nm hnn] at hinc0
      exact hRows.reopen_no_syn_data nm (hnames_sub nm hnm) inc0 hinc0 y0 m0 hcar
  have hall_ws' : ∀ nm ∈ names (toHostLog l'), ∀ inc0 ∈ cs' nm,
      crossingSyns inc0.proto = false →
      (∀ s1 ∈ ourSyns inc0.proto, ∀ s2 ∈ ourSyns inc0.proto, s1.wsValues.isEmpty = s2.wsValues.isEmpty) ∧
      (∀ s1 ∈ peerSyns inc0.proto, ∀ s2 ∈ peerSyns inc0.proto, s1.wsValues.isEmpty = s2.wsValues.isEmpty) := by
    intro nm hnm inc0 hinc0 hnc
    by_cases hnn : nm = nmId
    · subst hnn; rw [hcs'_nm, List.mem_append, List.mem_singleton] at hinc0
      rcases hinc0 with hpre | rfl
      · exact hRows.all_syns_ws _ hrmi.in_names inc0 (by rw [hcs_eq]; exact List.mem_append_left _ hpre) hnc
      · have hos : ourSyns incF.proto = ourSyns (inc.proto ++ [.received x]) := by
          rw [hincF_proto, TcpLayerTopHandshakeReclaim.ourSyns_snoc_closed]
        have hps : peerSyns incF.proto = peerSyns (inc.proto ++ [.received x]) := by
          rw [hincF_proto, peerSyns_snoc_closed]
        have hcr : crossingSyns incF.proto = crossingSyns (inc.proto ++ [.received x]) := by
          unfold crossingSyns; rw [hos, hincF_proto, TcpLayerTopHandshakeReclaim.rxs_snoc_closed]
        rw [hcr] at hnc; rw [hos, hps]; exact hws1 hnc
    · rw [hcs'_ne nm hnn] at hinc0
      exact hRows.all_syns_ws nm (hnames_sub nm hnm) inc0 hinc0 hnc
  have hls' : ∀ nm ∈ names (toHostLog l'), ∀ inc0 ∈ cs' nm,
      nextStart inc0.toConn = .listen →
        proj (entries (startPrefix inc0.agreed inc0.log)) = [] := by
    intro nm hnm inc0 hinc0 hns
    by_cases hnn : nm = nmId
    · subst hnn; rw [hcs'_nm, List.mem_append, List.mem_singleton] at hinc0
      rcases hinc0 with hpre | rfl
      · exact hRows.listen_start_clean _ hrmi.in_names inc0
          (by rw [hcs_eq]; exact List.mem_append_left _ hpre) hns
      · rw [hnsF] at hns; cases hns
    · rw [hcs'_ne nm hnn] at hinc0
      exact hRows.listen_start_clean nm (hnames_sub nm hnm) inc0 hinc0 hns
  have hRows' : RowsInv mem laws config key s' cs' l' :=
    { count_ok := by obtain ⟨n, hn, hle⟩ := hRows.count_ok; exact ⟨n, by rw [hcnt_f]; exact hn, hle⟩
      gen_mono := fun j r' g hsl' hg => by
        have hg0 := hnames_sub _ hg
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
        · rw [hclose.generation]; exact hRows.gen_mono j row g hslot hg0
        · exact hRows.gen_mono j r' g hsl0 hg0
      cold_mask_sound := fun j r' hsl' => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
        · exact hclose.cold_sound
        · exact hRows.cold_mask_sound j r' hsl0
      live_no_reset := fun j r' hsl' hst => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
        · exact absurd hclose.state hst
        · exact hRows.live_no_reset j r' hsl0 hst
      live_no_close_report := fun j r' hsl' hst => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
        · exact absurd hclose.state hst
        · exact hRows.live_no_close_report j r' hsl0 hst
      est_fin_none := fun j r' hsl' established => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
        · rw [hclose.state] at established; cases established
        · exact hRows.est_fin_none j r' hsl0 established
      est_recv_fin := fun j r' hsl' established => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
        · rw [hclose.state] at established; cases established
        · exact hRows.est_recv_fin j r' hsl0 established
      rx_shift_eq := fun j r' hsl' => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
        · rw [hclose.recv_storage]; exact hRows.rx_shift_eq j row hslot
        · exact hRows.rx_shift_eq j r' hsl0
      retrans_limits_wf := fun j r' hsl' => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
        · rw [hclose.r2_syn_ms]; exact hRows.retrans_limits_wf j row hslot
        · exact hRows.retrans_limits_wf j r' hsl0
      syn_una_iss_sync := fun j r' hsl' hft => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
        · rw [hclose.state] at hft; cases hft
        · exact hRows.syn_una_iss_sync j r' hsl0 hft
      ts_offset_sync := fun j r' hsl' hft => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
        · rw [hclose.state] at hft; cases hft
        · exact hRows.ts_offset_sync j r' hsl0 hft
      receive_shift_sync := fun j r' hsl' hft => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
        · rw [hclose.state] at hft; cases hft
        · exact hRows.receive_shift_sync j r' hsl0 hft
      pre_sync_clean := fun j r' hsl' => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
        · exact ⟨fun _ => hclose.recv_window, (fun h0 => by rw [hclose.state] at h0; cases h0),
            (fun h0 => by rw [hclose.state] at h0; cases h0)⟩
        · exact hRows.pre_sync_clean j r' hsl0
      send_max_le_buf := fun j r' hsl' hft => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
        · rw [hclose.state] at hft; cases hft
        · exact hRows.send_max_le_buf j r' hsl0 hft
      reopen_no_syn_data := hreop'
      all_syns_ws := hall_ws'
      listen_start_clean := hls'
      slot_wf := fun j r' hsl' => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨hji, hsl0⟩
        · exact hclose.slot_wf cs' l'
        · exact slotWf_other_slot (xs := xs) hji (fun _ _ => hne_nm_other j r' hji)
            hcs'_ne hhost_eq (hne_nm_other j r' hji) (hRows.slot_wf j r' hsl0)
      closed_inc_ended := fun nm hnm c0 hc0 hna' => by
        have hack_of_end : ended c0.proto = true →
            (tcpHostForm config.receive_bytes key).Recoverable l'
                ((tcpHostForm config.receive_bytes key).latest l') →
              AckDeadlinesOkCalls l' nm c0.agreed c0.proto ∧
              FinishedAckOkCalls l' nm c0.agreed c0.proto := fun hend hrec' =>
          closed_inc_ack_of_recoverable hR' (hreop' nm hnm)
            (hls' nm hnm)
            (hall_ws' nm hnm c0 hc0)
            (fun e he ta hta => by rw [hlat_l']; exact hClk'.host_time_le e he ta hta)
            hrec' hnm hc0 hend
        by_cases hnn : nm = nmId
        · subst hnn; rw [hcs'_nm, List.mem_append, List.mem_singleton] at hc0
          rcases hc0 with hpre | rfl
          · have hc0_old : c0 ∈ cs nmId := by rw [hcs_eq]; exact List.mem_append_left _ hpre
            have hna0 : ¬ ActiveRowOwns mem laws s l nmId c0 := by
              rintro ⟨_, _, _, _, _, hrmi0⟩
              have hlink := (hR.1 nmId hrmi.in_names).2.1; rw [hcs_eq] at hlink
              have hend0 := ended_pre_of_linked none pre inc hlink c0 hpre
              rw [hrmi0.not_ended] at hend0; cases hend0
            have hold := hRows.closed_inc_ended nmId hrmi.in_names c0 hc0_old hna0
            exact ⟨hold.1, hold.2.1, hack_of_end hold.1⟩
          · refine ⟨hendF, ⟨net', hnet_pair, by rw [hincF_ent]; exact htrF,
              by rw [hincF_proto]; exact TcpLayerTopHandshakeReclaim.owedReplies_snoc_closed _ _ _ _,
              by rw [hincF_proto]; exact TcpLayerTopHandshakeReclaim.pendingAbort_snoc_closed _ _ _ _,
              fun _ => hendF, by rw [hincF_ent]; exact hnoF, fun _ => Or.inr hendF,
              fun _ => hendF, fun _ _ _ _ _ => Or.inr (Or.inr hendF),
              fun _ _ _ _ _ _ _ => Or.inr hendF⟩, hack_of_end hendF⟩
        · have hc0_old : c0 ∈ cs nm := by rw [hcs'_ne nm hnn] at hc0; exact hc0
          have hna0 : ¬ ActiveRowOwns mem laws s l nm c0 := by
            rintro ⟨j, r, hsl0, hst0, hid0, hrmi0⟩
            have hji : j ≠ i := by
              intro heq; subst heq; obtain ⟨_, _, _, hr0⟩ := hsl0
              rw [hrow_get] at hr0; obtain rfl := Option.some.inj (Result.ok_injective hr0)
              exact hnn hid0.symm
            exact hna' ⟨j, r, hslot_other_fwd j r hji hsl0, hst0, hid0,
              rmi_other_slot (xs := xs) hnn hhost_eq hrmi0⟩
          have hold := hRows.closed_inc_ended nm (hnames_sub nm hnm) c0 hc0_old hna0
          exact ⟨hold.1, hold.2.1, hack_of_end hold.1⟩
      unique_tcb := fun j1 j2 r1 r2 hne hsl1 hsl2 hft1 hft2 => by
        rcases hslot_back j1 r1 hsl1 with ⟨rfl, rfl⟩ | ⟨_, hsl10⟩ <;>
          rcases hslot_back j2 r2 hsl2 with ⟨rfl, rfl⟩ | ⟨_, hsl20⟩
        · exact absurd rfl hne
        · rw [hclose.state] at hft1; cases hft1
        · rw [hclose.state] at hft2; cases hft2
        · exact hRows.unique_tcb j1 j2 r1 r2 hne hsl10 hsl20 hft1 hft2
      unique_listen := fun j1 j2 r1 r2 hne hsl1 hsl2 hl1 hl2 => by
        rcases hslot_back j1 r1 hsl1 with ⟨rfl, rfl⟩ | ⟨_, hsl10⟩ <;>
          rcases hslot_back j2 r2 hsl2 with ⟨rfl, rfl⟩ | ⟨_, hsl20⟩
        · exact absurd rfl hne
        · rw [hclose.state] at hl1; cases hl1
        · rw [hclose.state] at hl2; cases hl2
        · exact hRows.unique_listen j1 j2 r1 r2 hne hsl10 hsl20 hl1 hl2
      reopen_saved_sync := fun j r' c0 hact' hftw' => by
        obtain ⟨_, hne_n, hact0⟩ := hact_back j r' c0 hact'
        rw [hcs'_ne _ hne_n]; exact hRows.reopen_saved_sync j r' c0 hact0 hftw' }
  -- `NotBeforeInv`
  have hNb' : NotBeforeInv mem laws s' cs' l' :=
    { rto_floor := fun j r' c0 hact' hne => hNb.rto_floor j r' c0 (hact_back j r' c0 hact').2.2 hne
      persist_floor := fun j r' c0 hact' hne => hNb.persist_floor j r' c0 (hact_back j r' c0 hact').2.2 hne
      persist_at_una := fun j r' c0 hact' =>
        (hNb.persist_at_una j r' c0 (hact_back j r' c0 hact').2.2).clock_mono hclk_le
      time_wait_exact := fun j r' c0 hact' htw' => hNb.time_wait_exact j r' c0 (hact_back j r' c0 hact').2.2 htw'
      time_wait_only := fun j r' hsl' hne_tw => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
        · exact ⟨by rw [hclose.timers]; unfold conn.Timers.NONE; rfl, hclose.reopen_tw_far⟩
        · exact hNb.time_wait_only j r' hsl0 hne_tw
      user_timeout_valid := fun j r' hsl' hne_ut => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
        · exact absurd hclose.user_timeout_at hne_ut
        · exact hNb.user_timeout_valid j r' hsl0 hne_ut
      idle_positive_and_eligible := fun j r' hsl' hne_id => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
        · rw [hclose.timers] at hne_id; simp [conn.Timers.NONE] at hne_id
        · exact hNb.idle_positive_and_eligible j r' hsl0 hne_id
      idle_deadlines_exact := fun j r' hsl' => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
        · exact closed_idle_deadlines_exact hclose.state hclose.timers
            hclose.keep_alive_at hclose.user_timeout_at hclose.keep_alive_owed
        · exact hNb.idle_deadlines_exact j r' hsl0
      rtt_min_floor := fun j r' hsl' => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
        · rw [hclose.rtt_config]; exact hNb.rtt_min_floor j row hslot
        · exact hNb.rtt_min_floor j r' hsl0
      timers_wake_eq := fun j r' hsl' => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
        · rw [hclose.timers]; simp [conn.Timers.NONE]
        · exact hNb.timers_wake_eq j r' hsl0 }
  -- `DueInv`
  have hDue' : DueInv mem laws s' cs' l' :=
    { owed_conn_replies := fun j r' c0 hact' hne => hDue.owed_conn_replies j r' c0 (hact_back j r' c0 hact').2.2 hne
      active_open_syn_due := fun j r' c0 hact' hss hnxt =>
        (hDue.active_open_syn_due j r' c0 (hact_back j r' c0 hact').2.2 hss hnxt).imp id (fun h2 => ⟨h2.1, h2.2.imp id (fun h3 => by show seq.FAR.val ≤ now1.val + _; omega)⟩)
      ack_deadline_armed := fun j r' c0 idx rx hact' hidx hna hnoack => by
        obtain ⟨h1, h2, h3, hdisj⟩ :=
          hDue.ack_deadline_armed j r' c0 idx rx (hact_back j r' c0 hact').2.2 hidx hna hnoack
        refine ⟨h1, h2, h3, ?_⟩
        rcases hdisj with ha | ⟨ha, hb, hd⟩ | hc
        · exact Or.inl ha
        · exact Or.inr (Or.inl ⟨ha, hb, hd.imp TcpLayerTopRecoverable.ackDeferredBelow_append_right
            (fun h0 => by show rx.t + ackDelayMs ≤ now1.val; omega)⟩)
        · exact Or.inr (Or.inr hc)
      unacked_rto_armed := fun j r' c0 t0 hact' heo => by
        obtain ⟨h1, hdisj⟩ := hDue.unacked_rto_armed j r' c0 t0 (hact_back j r' c0 hact').2.2 heo
        exact ⟨h1, hdisj.imp id (fun h2 => h2.imp id (fun progress => progress.clock_mono (by show s.clock.val ≤ now1.val; omega)))⟩
      unacked_retransmit_armed := fun j r' c0 hact' hlt =>
        (hDue.unacked_retransmit_armed j r' c0 (hact_back j r' c0 hact').2.2 hlt).imp id
          (fun h2 => h2.imp (fun progress => progress.clock_mono (by show s.clock.val ≤ now1.val; omega)) id)
      zwp_armed := fun j r' c0 b0 hact' hpw hbuf => by
        obtain ⟨h1, h2⟩ := hDue.zwp_armed j r' c0 b0 (hact_back j r' c0 hact').2.2 hpw hbuf
        exact ⟨fun h0 => (h1 h0).imp id (fun h' => h'.imp id (fun hz3 => hz3.imp id (fun progress => progress.clock_mono (by show s.clock.val ≤ now1.val; omega)))),
          fun h0 => (h2 h0).imp id (fun h' => h'.imp id (fun progress => progress.clock_mono (by show s.clock.val ≤ now1.val; omega)))⟩
      fin_queued_ready := fun j r' c0 hact' h1 h2 h3 hfree =>
        hDue.fin_queued_ready j r' c0 (hact_back j r' c0 hact').2.2 h1 h2 h3 hfree
      fin_queued_progress := fun j r' c0 hact' hfq =>
        (hDue.fin_queued_progress j r' c0 (hact_back j r' c0 hact').2.2 hfq).imp id
          (fun h' => h'.imp id (fun h'' => h''.imp id (fun h3 => by show seq.FAR.val ≤ now1.val + _; omega)))
      unsent_progress := fun j r' c0 hact' h4 hss hlen hum =>
        (hDue.unsent_progress j r' c0 (hact_back j r' c0 hact').2.2 h4 hss hlen hum).imp id
          (fun h' => h'.imp id (fun h3 => by show seq.FAR.val ≤ now1.val + _; omega))
      pending_reset_tracked := fun j r' hsl' hne => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
        · exact absurd hclose.reset hne
        · exact hDue.pending_reset_tracked j r' hsl0 hne
      pending_report_pullable := fun j r' c0 hact' hnot =>
        ⟨(hDue.pending_report_pullable j r' c0 (hact_back j r' c0 hact').2.2 hnot).1, rfl⟩ }
  -- `Kept`
  have hquiet : ∀ e ∈ qs, Quiet e := by
    intro e he
    rcases List.mem_append.mp he with h0 | h0
    · rcases hrsE' e h0 with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
    · rw [List.mem_singleton] at h0; subst h0; exact Or.inr (Or.inr ⟨_, _, rfl⟩)
  have hq := quiet_flatMap config.receive_bytes key nmId qs hquiet
  have unmatched : UnmatchedIcmpOk (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig l' := by
    apply unmatchedIcmpOk_append hrel.kept.allowed.2.2.2.2.1
    intro event member t err equal
    rcases List.mem_append.mp member with host | report
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp host
      cases equal
    · obtain rfl := List.mem_singleton.mp report
      cases equal
  have hkept' : Kept (tcpHostForm config.receive_bytes key) tcpReading l' (h ++ [.below b]) := by
    obtain ⟨hal, hbe, hab, hu, hd⟩ := hrel.kept
    have hes_split : es = [CallsEv.host (HostEv.conn nmId x1)] ++
        ((qs.map reactTag).map fun y => CallsEv.host (HostEv.conn nmId y)) ++
        [.queueReport nmId x.t .closedNormally] := rfl
    refine ⟨⟨⟨cs', hR'⟩, ⟨_, hQ'.owed_match.choose_spec.1⟩,
        ⟨_, hQ'.pending_reports_match.choose_spec.1⟩, hClk'.non_decreasing, unmatched,
        TcpLayerTopRecoverable.hostChallengeThrottleOk_without_host_limit rfl⟩, ?_, ?_, ?_, ?_⟩
    · rw [List.flatMap_append, hbe, tookBelow_append]; congr 1
      rw [hes_split, List.flatMap_append, List.flatMap_append, hq.1]
      rw [hb_eq]
      have hbl := below_transport_exact h proto dg haddr hnet hbytes
      simp only [tookBelow, List.filterMap, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.nil_append, List.map_cons, List.map_nil, hbl]
      simp only [tcpHostForm, HostCalls.form, CallsEv.below, hostBelowToCalls,
        HostEv.below, Tagged.below, x1, e1, TcpProtoSpec.Ev.below, Rx.input, hxb, hxarr, dgArrival, m,
        hrem_a, hloc_a, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil]
      have source : (TcpSegmentRfc.netOf net).localAddress = toAddr src :=
        TcpLayerTopHandshakeArriveBase.netOf_source_of_network hnet
      rw [source, hrem_a]
    · rw [List.flatMap_append, hab, tookAbove_append, hes_split, List.flatMap_append, List.flatMap_append, hq.2.1]
      simp [tookAbove, tcpHostForm, HostCalls.form, CallsEv.above, HostEv.above, Tagged.above, x1, e1,
        TcpProtoSpec.Ev.above]
    · have hups : ups (h ++ [.below b]) = ups h := by simp [ups, Calls.Ev.asUp]
      have hmade : (tcpHostForm config.receive_bytes key).madeUp l' =
          (tcpHostForm config.receive_bytes key).madeUp l := by
        unfold Machines.Rfc.madeUp
        rw [List.flatMap_append, hes_split, List.flatMap_append, List.flatMap_append, hq.2.2.1]
        simp [tcpHostForm, HostCalls.form, CallsEv.up, HostEv.up, Tagged.up, x1, e1,
          TcpProtoSpec.Ev.up, TcpProtoSpec.Ev.isOpen]
      rw [hups, hmade]; exact hu
    · have hdowns : downs (h ++ [.below b]) = downs h := by simp [downs, Calls.Ev.asDown]
      have hmade : (tcpHostForm config.receive_bytes key).madeDown l' =
          (tcpHostForm config.receive_bytes key).madeDown l := by
        unfold Machines.Rfc.madeDown
        rw [List.flatMap_append, hes_split, List.flatMap_append, List.flatMap_append, hq.2.2.2]
        simp [tcpHostForm, HostCalls.form, CallsEv.down, HostEv.down, Tagged.down, x1, e1,
          TcpProtoSpec.Ev.down]
      rw [hdowns, hmade]; exact hd
  have hrel' : TcpTopRel mem laws config key s' l' (h ++ [.below b]) :=
    { kept := hkept'
      clock_inv := hClk'
      host_queue := hQ'
      witness := ⟨cs', hR', hRows', hNb', hDue'⟩
      no_wire_close := by
        rw [hhost_eq]
        apply hrel.no_wire_close.append
        apply NoWireClose.taggedList
        intro tag member _
        rcases List.mem_append.mp member with earlier | report
        · rcases List.mem_cons.mp earlier with rfl | reacted
          · intro equal; cases equal
          · obtain ⟨entry, inQs, rfl⟩ := List.mem_map.mp reacted
            rcases List.mem_append.mp inQs with reaction | close
            · rcases (hrsE entry reaction).1 with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
                intro equal <;> cases equal
            · obtain rfl := List.mem_singleton.mp close
              intro equal; cases equal
        · obtain rfl := List.mem_singleton.mp report
          intro equal; cases equal
      no_rtt_cleared := by
        rw [hhost_eq]
        apply hrel.no_rtt_cleared.append
        apply NoRttClearLog.taggedList
        intro tag member _
        rcases List.mem_append.mp member with earlier | report
        · rcases List.mem_cons.mp earlier with rfl | reacted
          · intro equal; cases equal
          · obtain ⟨entry, inQs, rfl⟩ := List.mem_map.mp reacted
            rcases List.mem_append.mp inQs with reaction | close
            · rcases (hrsE entry reaction).1 with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
                intro equal <;> cases equal
            · obtain rfl := List.mem_singleton.mp close
              intro equal; cases equal
        · obtain rfl := List.mem_singleton.mp report
          intro equal; cases equal
      open_first := by
        rw [hhost_eq]
        apply hrel.open_first.append
        apply NoActiveOpen.taggedList
        intro tag member _ _ _ _
        rcases List.mem_append.mp member with earlier | report
        · rcases List.mem_cons.mp earlier with rfl | reacted
          · intro equal; cases equal
          · obtain ⟨entry, inQs, rfl⟩ := List.mem_map.mp reacted
            rcases List.mem_append.mp inQs with reaction | close
            · rcases (hrsE entry reaction).1 with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
                intro equal <;> cases equal
            · obtain rfl := List.mem_singleton.mp close
              intro equal; cases equal
        · obtain rfl := List.mem_singleton.mp report
          intro equal; cases equal }
  -- `OnTime`
  have honTime : OnTime (tcpHostForm config.receive_bytes key) l es
      ((tcpHostForm config.receive_bytes key).clock l now)
      ((tcpHostForm config.receive_bytes key).clock l now) := by
    rw [← hnow1_clk]
    intro hrec
    obtain ⟨hack_l, hfin_l, hlive_l⟩ :=
      TcpLayerTopRecoverable.ackDeadlines_and_live_of_rel_recoverable hClk hR hRows hclk_le hrec
    have hlive_i := hlive_l i row inc hact
    rw [← hxt] at hlive_i
    have haf := lastAck_ack_and_fin (es := es) (hack_l nmId hrmi.in_names inc hinc_mem) hlive_i hrs hdone rfl
    refine TcpLayerTopRecoverable.recoverable_of_rel_at hClk' hQ' hR' hRows' (le_refl _) ?_ ?_ ?_ unmatched
    · intro n hn c0 hc0
      by_cases hnn : n = nmId
      · subst hnn; rw [hcs'_nm, List.mem_append, List.mem_singleton] at hc0
        rcases hc0 with hpre | rfl
        · exact TcpLayerTopRecoverable.ackDeadlinesOkCalls_append_right
            (hack_l _ hrmi.in_names c0 (by rw [hcs_eq]; exact List.mem_append_left _ hpre))
        · rw [hincF_proto]; exact haf.1
      · rw [hcs'_ne n hnn] at hc0
        exact TcpLayerTopRecoverable.ackDeadlinesOkCalls_append_right (hack_l n (hnames_sub n hn) c0 hc0)
    · intro n hn c0 hc0 hna'
      by_cases hnn : n = nmId
      · subst hnn; rw [hcs'_nm, List.mem_append, List.mem_singleton] at hc0
        rcases hc0 with hpre | rfl
        · have hc0_old : c0 ∈ cs nmId := by rw [hcs_eq]; exact List.mem_append_left _ hpre
          have hend0 : ended c0.proto = true :=
            (hRows'.closed_inc_ended _ hn c0 (by rw [hcs'_nm]; exact List.mem_append_left _ hpre) hna').1
          have hna0 : ¬ ActiveRowOwns mem laws s l nmId c0 := by
            rintro ⟨_, _, _, _, _, hr0⟩; rw [hr0.not_ended] at hend0; cases hend0
          exact TcpLayerTopRecoverable.finishedAckOkCalls_append_right (hfin_l _ hrmi.in_names c0 hc0_old hna0)
        · rw [hincF_proto]; exact haf.2
      · have hc0_old : c0 ∈ cs n := by rw [hcs'_ne n hnn] at hc0; exact hc0
        have hend0 : ended c0.proto = true := (hRows'.closed_inc_ended n hn c0 hc0 hna').1
        have hna0 : ¬ ActiveRowOwns mem laws s l n c0 := by
          rintro ⟨_, _, _, _, _, hr0⟩; rw [hr0.not_ended] at hend0; cases hend0
        exact TcpLayerTopRecoverable.finishedAckOkCalls_append_right (hfin_l n (hnames_sub n hn) c0 hc0_old hna0)
    · intro j r' c0 hact' idx rx hri hna
      rcases hlive_l j r' c0 (hact_back j r' c0 hact').2.2 idx rx hri hna with
        ⟨k, tx, hik, hk, htime, hacks⟩ | hlt_t | hdef
      · exact Or.inl ⟨k, tx, hik, hk, htime.imp id TcpLayerTopRecoverable.ackDeferredBelow_append_right, hacks⟩
      · exact Or.inr (Or.inl hlt_t)
      · exact Or.inr (Or.inr (TcpLayerTopRecoverable.ackDeferredBelow_append_right hdef))
  refine ⟨es, hrel', ?_, honTime, cs', hR', hRows', hNb', hDue', hcs'_ne⟩
  intro y hy t' ht'
  have ht'' : y.time = some t' := ht'
  rw [hes_t y hy] at ht''
  obtain rfl := Option.some.inj ht''
  rw [← hnow1_clk]; exact hxt

#print axioms TcpLayerTopCloseArriveLastAckFinish.lastAck_close_step

/-- The actual selected-row writer feeds the close history at the row clock. -/
theorem lastAck_close_take_general {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize)
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl)
    (hrel : TcpTopRel mem laws config key s l h)
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {i : Usize} {row c' : conn.Conn Bf Rn}
    {cs : Nat → List (Inc Msg)} {pre : List (Inc Msg)} {inc : Inc Msg}
    {segSpec : TcpProtoSpec.Segment} {x : Rx} {rs : ReceiveState}
    {rsE : List (Entry Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNb : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hact : ActiveRowInc mem laws s cs l i row inc)
    (hcs_eq : cs (slotRecordId i row) = pre ++ [inc])
    (hla : row.state = conn.State.LastAck)
    (hclk_le : s.clock.val ≤ row.now.val)
    (hnow1_clk : row.now.val = (tcpHostForm config.receive_bytes key).clock l now)
    (hb_eq : b = .Upward (.Transport proto dg))
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (hnet : network_of src dst = ok (some net))
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hrem_a : toAddr src = inc.pair.remoteSocket.address)
    (hloc_a : toAddr dst = inc.pair.localSocket.address)
    (hloc_port : segSpec.header.dstPort = inc.pair.localSocket.port)
    (hrem_port : segSpec.header.srcPort = inc.pair.remoteSocket.port)
    (hnet_pair : network inc.pair = some (netSwap (TcpSegmentRfc.netOf net)))
    (hxt : x.t = row.now.val) (hxb : x.bytes = tcpOcts bytes.val)
    (hxarr : x.arrival = dgArrival dg net segSpec)
    (hact_proc : x.d.action = .process)
    (hnd : Lookup.discardsIngress x.arrival = false)
    (hrs : receiveState inc.agreed inc.proto = some rs) (hdone : rs.finDone = true)
    (hiss1 : (sndState inc.agreed (inc.proto ++ [.received x])).iss = (sndState inc.agreed inc.proto).iss)
    (hend1 : ended (inc.proto ++ [.received x]) = false)
    (hnrst1 : awaitingRstClose (inc.proto ++ [.received x]) = false)
    (hpab1 : pendingAbort inc.agreed (inc.proto ++ [.received x]) = false)
    (hla1 : lastAck inc.agreed (inc.proto ++ [.received x]) = true)
    (hfa1 : ourFinAcked inc.agreed (inc.proto ++ [.received x]) = true)
    (htw1 : timeWait inc.agreed (inc.proto ++ [.received x]) = false)
    (hws1 : crossingSyns (inc.proto ++ [.received x]) = false →
      (∀ s1 ∈ ourSyns (inc.proto ++ [.received x]), ∀ s2 ∈ ourSyns (inc.proto ++ [.received x]),
        s1.wsValues.isEmpty = s2.wsValues.isEmpty) ∧
      (∀ s1 ∈ peerSyns (inc.proto ++ [.received x]), ∀ s2 ∈ peerSyns (inc.proto ++ [.received x]),
        s1.wsValues.isEmpty = s2.wsValues.isEmpty))
    (hrsE : ∀ e ∈ rsE, IsAckReact e ∧ e.time = x.t)
    (htrk : ∀ k, k ≤ rsE.length →
      EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key (netSwap (TcpSegmentRfc.netOf net)) 0
        tcpEndpointConfig inc.agreed
        (entries inc.log ++ .received x { localAddress := toAddr dst, ipOptions := [] } :: rsE.take k)
        inc.start.isReopened)
    (hno1 : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log ++ .received x { localAddress := toAddr dst, ipOptions := [] } :: rsE)
      inc.start.isReopened)
    (sy : Syns) (ce : Bool)
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy net = ok false)
    (hfind : Tcp.find_for mem { s with clock := row.now } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i))
    (hclk : Tcp.step_clock mem s now = ok (row.now, { s with clock := row.now }))
    (hwake : ¬ (row.timers.wake ≤ row.now ∧ row.timers.wake < seq.FAR))
    (htw : ¬ (row.now = seq.FAR ∧ row.tw_at_far = true))
    (harr : arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s.key decoded sg bytes net
      decoded.fields.source_port decoded.fields.destination_port ce row.now =
        ok (arrive.Reply.None, c'))
    {ackRow : conn.Conn Bf Rn} {ack : U64} {ackState : ReceiveState}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {step : arrive.Step}
    (env : TcpLayerTopDataGeneralClassify.OpenEnv (bufLaw laws) (runsLaw laws)
      row inc.agreed inc.proto ackState)
    (hack : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row sg sack sack_len = ok (step, ackRow))
    (hlift : seq.lift_seq row.send.una sg.ack = ok ack)
    (hin : row.send.una.val - row.send.max_window.val ≤ ack.val ∧ ack.val ≤ row.send.max.val)
    (hfin : ∃ at' : U64, row.send.fin = conn.Fin.Sent at' ∧
      at'.val < (if row.send.una.val < ack.val then ack.val else row.send.una.val))
    (hclosed : c' = { ackRow with owes := ackRow.ack_owed || ackRow.owes }) :
    let r := tcpHostForm config.receive_bytes key
    ∃ rows_final es, Tcp.take_general mem s net bytes sy ce now =
        ok (.Row i, { s with clock := row.now, rows := rows_final, reports_owed := true }) ∧
      TcpTopRel mem laws config key
        { s with clock := row.now, rows := rows_final, reports_owed := true } (l ++ es) (h ++ [.below b]) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) := by
  intro _
  obtain ⟨-, -, -, hclose⟩ := TcpLayerTopCloseArriveLastAckRow.lastAck_close_row_fin_acked laws config
    (hRows.slot_wf i row hact.1) env hla
    (hRows.live_no_reset i row hact.1 (by rw [hla]; exact conn.State.noConfusion))
    (now1 := row.now) (le_refl _) hack hlift hin hfin
  rw [← hclosed] at hclose
  obtain ⟨rows_final, htake, hcount, hrow, hother, -, -⟩ :=
    take_general_lastAck_closed mem laws config s net bytes sy ce now hdec hseg hign hfind
      hact.1 hla hclk hwake htw harr hclose
  have hadvice : (row.retrans.negative_advice_owed || s.advice_owed) = s.advice_owed := by
    cases he : s.advice_owed with
    | false => rw [hrel.host_queue.advice_owed_sound he i row hact.1]; rfl
    | true => exact Bool.or_true _
  rw [hadvice] at htake
  obtain ⟨es, hrel', hat, htime, -⟩ := lastAck_close_step mem laws config key now b hrel
    hR hRows hNb hDue hact hcs_eq hla hclk_le hnow1_clk hb_eq haddr hnet hbytes
    hrem_a hloc_a hloc_port hrem_port hnet_pair hcount hrow hother
    hxt hxb hxarr hact_proc hnd hrs hdone hiss1 hend1 hnrst1 hpab1 hla1 hfa1 htw1 hws1
    hrsE htrk hno1 hclose
  exact ⟨rows_final, es, htake, hrel', hat, htime⟩

#print axioms lastAck_close_take_general

/-- The native general-call output supplies the selected close writeback. -/
theorem lastAck_close_take_general_from_source {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize)
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl)
    (hrel : TcpTopRel mem laws config key s l h)
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {i : Usize} {row c' : conn.Conn Bf Rn}
    {cs : Nat → List (Inc Msg)} {pre : List (Inc Msg)} {inc : Inc Msg}
    {segSpec : TcpProtoSpec.Segment} {x : Rx} {rs : ReceiveState}
    {rsE : List (Entry Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNb : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hact : ActiveRowInc mem laws s cs l i row inc)
    (hcs_eq : cs (slotRecordId i row) = pre ++ [inc])
    (hla : row.state = conn.State.LastAck)
    (hclk_le : s.clock.val ≤ row.now.val)
    (hnow1_clk : row.now.val = (tcpHostForm config.receive_bytes key).clock l now)
    (hb_eq : b = .Upward (.Transport proto dg))
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (hnet : network_of src dst = ok (some net))
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hrem_a : toAddr src = inc.pair.remoteSocket.address)
    (hloc_a : toAddr dst = inc.pair.localSocket.address)
    (hloc_port : segSpec.header.dstPort = inc.pair.localSocket.port)
    (hrem_port : segSpec.header.srcPort = inc.pair.remoteSocket.port)
    (hnet_pair : network inc.pair = some (netSwap (TcpSegmentRfc.netOf net)))
    (hxt : x.t = row.now.val) (hxb : x.bytes = tcpOcts bytes.val)
    (hxarr : x.arrival = dgArrival dg net segSpec)
    (hact_proc : x.d.action = .process)
    (hnd : Lookup.discardsIngress x.arrival = false)
    (hrs : receiveState inc.agreed inc.proto = some rs) (hdone : rs.finDone = true)
    (hiss1 : (sndState inc.agreed (inc.proto ++ [.received x])).iss = (sndState inc.agreed inc.proto).iss)
    (hend1 : ended (inc.proto ++ [.received x]) = false)
    (hnrst1 : awaitingRstClose (inc.proto ++ [.received x]) = false)
    (hpab1 : pendingAbort inc.agreed (inc.proto ++ [.received x]) = false)
    (hla1 : lastAck inc.agreed (inc.proto ++ [.received x]) = true)
    (hfa1 : ourFinAcked inc.agreed (inc.proto ++ [.received x]) = true)
    (htw1 : timeWait inc.agreed (inc.proto ++ [.received x]) = false)
    (hws1 : crossingSyns (inc.proto ++ [.received x]) = false →
      (∀ s1 ∈ ourSyns (inc.proto ++ [.received x]), ∀ s2 ∈ ourSyns (inc.proto ++ [.received x]),
        s1.wsValues.isEmpty = s2.wsValues.isEmpty) ∧
      (∀ s1 ∈ peerSyns (inc.proto ++ [.received x]), ∀ s2 ∈ peerSyns (inc.proto ++ [.received x]),
        s1.wsValues.isEmpty = s2.wsValues.isEmpty))
    (hrsE : ∀ e ∈ rsE, IsAckReact e ∧ e.time = x.t)
    (htrk : ∀ k, k ≤ rsE.length →
      EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key (netSwap (TcpSegmentRfc.netOf net)) 0
        tcpEndpointConfig inc.agreed
        (entries inc.log ++ .received x { localAddress := toAddr dst, ipOptions := [] } :: rsE.take k)
        inc.start.isReopened)
    (hno1 : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log ++ .received x { localAddress := toAddr dst, ipOptions := [] } :: rsE)
      inc.start.isReopened)
    (sy : Syns) (ce : Bool)
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy net = ok false)
    (hfind : Tcp.find_for mem { s with clock := row.now } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i))
    (hclk : Tcp.step_clock mem s now = ok (row.now, { s with clock := row.now }))
    (hwake : ¬ (row.timers.wake ≤ row.now ∧ row.timers.wake < seq.FAR))
    (htw : ¬ (row.now = seq.FAR ∧ row.tw_at_far = true))
    {ack : U64} {ackState : ReceiveState}
    (env : TcpLayerTopDataGeneralClassify.OpenEnv (bufLaw laws) (runsLaw laws)
      row inc.agreed inc.proto ackState)
    (hlift : seq.lift_seq row.send.una sg.ack = ok ack)
    (hin : row.send.una.val - row.send.max_window.val ≤ ack.val ∧ ack.val ≤ row.send.max.val)
    (hfin : ∃ at' : U64, row.send.fin = conn.Fin.Sent at' ∧
      at'.val < (if row.send.una.val < ack.val then ack.val else row.send.una.val))
    (hrst : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false)
    (hmissing : TcpLayerTopDataGeneralOpenBranch.missingStamp row sg = false)
    (hchecks : TcpLayerTopDataGeneralOpenBranch.ChecksPass
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row sg)
    (hsyn : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = false)
    (hack_flag : (TcpProtoSpec.Flags.ofNat sg.flags.val).ack = true) :
    let useWith : Bool :=
      ((match row.agreed.sack with | .On => true | .Off => false) &&
        decide (decoded.options.sack_len > 0#u8) && ((sg.flags &&& arrive.ACK) != 0#u8)) ||
        (ce && (match row.agreed.ecn with | .On => true | .Off => false))
    let sack := if useWith then decoded.options.sack
      else Array.repeat 4#usize { left := 0#u32, right := 0#u32 }
    let sack_len := if useWith then decoded.options.sack_len else 0#u8
    let ce' := if useWith then ce else false
    ∀ reply,
      arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row sg bytes sack sack_len ce' = ok (reply, c') →
    let r := tcpHostForm config.receive_bytes key
    ∃ rows_final es, Tcp.take_general mem s net bytes sy ce now =
        ok (.Row i, { s with clock := row.now, rows := rows_final, reports_owed := true }) ∧
      TcpTopRel mem laws config key
        { s with clock := row.now, rows := rows_final, reports_owed := true } (l ++ es) (h ++ [.below b]) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) := by
  intro useWith sack sack_len ce' reply run r
  obtain ⟨ends, hends, -, -, -⟩ := TcpLayerTopHandshakeRowSpecs.ends_of_spec net
    decoded.fields.source_port decoded.fields.destination_port
  have hreset := hRows.live_no_reset i row hact.1
    (by rw [hla]; exact conn.State.noConfusion)
  obtain ⟨ackRow, hack, -, hframe, harr, -⟩ := lastAck_arrive_row_closed laws config
    row s.key decoded sg bytes net decoded.fields.source_port decoded.fields.destination_port
    ce ends (hRows.slot_wf i row hact.1) env hla hreset hwake hends
    hrst hmissing hchecks hsyn hack_flag hlift hin hfin reply c' run
  exact lastAck_close_take_general mem laws config key now b hrel
    hR hRows hNb hDue hact hcs_eq hla hclk_le hnow1_clk hb_eq haddr hnet hbytes
    hrem_a hloc_a hloc_port hrem_port hnet_pair
    hxt hxb hxarr hact_proc hnd hrs hdone hiss1 hend1 hnrst1 hpab1 hla1 hfa1 htw1 hws1
    hrsE htrk hno1 sy ce hdec hseg hign hfind hclk hwake htw harr env hack hlift hin hfin hframe

#print axioms lastAck_close_take_general_from_source

/-- The shared classifier supplies the processing action of a non-RST
LAST-ACK arrival that closed its selected row. -/
theorem lastAck_closed_action {B E : Type}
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
    (hla : row.state = .LastAck) (hclosed : final.state = .Closed)
    (hrst : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false)
    (hrun : arrive.Conn.arrive_open_general_with bR bM eR eM row sg bytes sack sack_len ce =
      ok (reply, final)) :
    (TcpLayerTopDataGeneralRx.rxVerd row arv.segment ≠ .rejectSendAck ∧
      TcpLayerTopDataGeneralRx.rxVerd row arv.segment ≠ .dropMissingTs) ∧
    (arv.segment.header.flags.rst = false ∧ arv.segment.header.flags.syn = false ∧
      arv.segment.header.flags.ack = true) ∧
    ∀ ceHon q samp, ActionOk (tcpLocalConfigOf rb key) a p
      (TcpLayerTopDataGeneralRx.openRx row row.now.val bts arv .process ceHon q samp) := by
  have outcome := TcpLayerTopDataGeneralClassifyRun.classify_general_with
    rb key net lwB lwE env row.now.val bts arv hseg rfl hrecv hdisc hce hrun
  cases outcome with
  | nonProc act ceHon throttled hnone hact hrecv hrow hece hreply hthrottle =>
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
