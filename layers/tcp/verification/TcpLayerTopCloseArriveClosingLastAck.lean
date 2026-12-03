import TcpLayerTopCloseArrivalRoute
import TcpLayerStepClock
import TcpLayerTopCloseArriveLastAckFinish
import TcpLayerTopCloseArriveClosingHost
import TcpLayerTopCloseArriveFinAckRfc
import TcpLayerTopDataGeneralGoSyns
import TcpLayerTopDataGeneralEnvTrace

/-! # Phase 3 (close): arrivals on a CLOSING or LAST-ACK row

RFC 9293 §3.10.7.4, fifth check, LAST-ACK STATE: "The only thing that can
arrive in this state is an acknowledgment of our FIN. If our FIN is now
acknowledged, delete the TCB, enter the CLOSED state, and return."

The LAST-ACK close step of `TcpLayerTopCloseArriveLastAckFinish`
(`lastAck_close_take_general`) runs the arrival on the stored row with its
clock already at the arrival's clock (`row.now` is the stepped host clock).
The stored row's clock is only at or below the host clock
(`ClockInv.row_now_le`); the native take steps it to the arrival's clock
first (`tick_row_for_take`, no timer due). This module removes that
restriction:

* `take_general_lastAck_closed_ticked`: the selected-row writer on the row
  after the quiet tick.
* `openEnv_now`, `lastAckCloseRel_untick`: the open-row facts move to the
  ticked row, and the closed-row facts move back to the stored row.
* `lastAck_close_take_general_ticked`: the LAST-ACK -> CLOSED host step on
  the ticked row, from `lastAck_close_step`.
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

namespace TcpLayerTopCloseArriveClosingLastAck

open TcpLayerTopHandshakeSynRecvTake (StampMarks ResetMarks)
open TcpLayerTopHandshakeTakeRow (TakeOut)

/-- The quiet tick's clock step lands on the arrival's clock. -/
theorem step_now {B E : Type} {row : conn.Conn B E} {now1 : U64} (hle : row.now.val ≤ now1.val) :
    (if now1 > row.now then now1 else row.now) = now1 := by
  split
  · rfl
  · rename_i hng
    have : ¬ (row.now.val < now1.val) := hng
    exact UScalar.eq_of_val_eq (by omega)

/-- The open-row facts hold on the row with its clock stepped forward. -/
theorem openEnv_now {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {c : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState} {n : U64}
    (env : TcpLayerTopDataGeneralClassify.OpenEnv lwB lwE c a p rs) (hle : c.now.val ≤ n.val) :
    TcpLayerTopDataGeneralClassify.OpenEnv lwB lwE { c with now := n } a p rs where
  state := env.state
  next_lo := env.next_lo
  next_lim := env.next_lim
  wnd_le := env.wnd_le
  cold := env.cold
  send_buf := env.send_buf
  sacked := env.sacked
  iss_lo := env.iss_lo
  iss_le_una := env.iss_le_una
  una_le_max := env.una_le_max
  max_lim := env.max_lim
  flight_le := env.flight_le
  max_window_le := env.max_window_le
  send_shift := env.send_shift
  cong := env.cong
  rtt_valid := env.rtt_valid
  rtt_bounded := env.rtt_bounded
  challenge_le := env.challenge_le
  phase := env.phase
  time_wait := env.time_wait
  peer_syn := env.peer_syn
  paws := env.paws
  ts_now := env.ts_now
  ts_some := env.ts_some
  ts_sync := fun on tc htc => by
    obtain ⟨h1, h2, h3, h4⟩ := env.ts_sync on tc htc
    refine ⟨h1, h2, h3, fun hv => ?_⟩
    have := h4 hv
    change TcpProtoSpec.tsIdleLimitMs < n.val - c.recv_cold.ts_recent_at.val
    omega
  lr_le := env.lr_le
  rcv := env.rcv
  rcv_next := env.rcv_next
  in_window := env.in_window
  eff_wnd := env.eff_wnd
  wnd_bound := env.wnd_bound
  snd_una := env.snd_una
  snd_nxt := env.snd_nxt
  snd_max_wnd := env.snd_max_wnd

/-- The closed-row facts against the ticked row are the facts against the
stored row: the tick changes only the row clock. -/
theorem lastAckCloseRel_untick {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
    {laws : TcpStorageLaws mem} {config : memory.Config} {i : Usize}
    {row c' : conn.Conn Bf Rn} {n now1 : U64}
    (h : LastAckCloseRel laws config i { row with now := n } c' now1) :
    LastAckCloseRel laws config i row c' now1 :=
  ⟨h.state, h.now_le, h.generation, h.reset, h.timers, h.cold_sound, h.keep_alive_at,
    h.user_timeout_at, h.keep_alive_owed, h.reopen_tw_far, h.rtt_config, h.r2_syn_ms,
    h.reports, h.advice, h.recv_storage, h.recv_window, h.slot_wf⟩

/-- The selected LAST-ACK row, its clock stepped to the arrival's clock by
the quiet tick, is written back with its normal close report after the
decoded arrival closes it. -/
theorem take_general_lastAck_closed_ticked {M Bf Rn Rw Ow Ls : Type}
    (mem : memory.Memory M Bf Rn Rw Ow Ls) (laws : TcpStorageLaws mem)
    (config : memory.Config)
    (s : Tcp M Bf Rn Rw Ow Ls) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (sy : Syns) (ce : Bool) (now now1 : U64)
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    {i : Usize} {row closed : conn.Conn Bf Rn}
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy net = ok false)
    (hfind : Tcp.find_for mem { s with clock := now1 } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i))
    (hslot : SlotSome mem s i row)
    (hla : row.state = .LastAck)
    (hclk : Tcp.step_clock mem s now = ok (now1, { s with clock := now1 }))
    (hle : row.now.val ≤ now1.val)
    (hwake : ¬ (row.timers.wake ≤ now1 ∧ row.timers.wake < seq.FAR))
    (htw : ¬ (now1 = seq.FAR ∧ row.tw_at_far = true))
    (harr : arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := now1 } s.key decoded sg bytes net
      decoded.fields.source_port decoded.fields.destination_port ce now1 =
        ok (arrive.Reply.None, closed))
    (hclose : LastAckCloseRel laws config i row closed now1) :
    ∃ rows_final, Tcp.take_general mem s net bytes sy ce now =
        ok (.Row i, { s with
          clock := now1
          rows := rows_final
          reports_owed := true
          advice_owed := row.retrans.negative_advice_owed || s.advice_owed }) ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count rows_final =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows_final i = ok (some closed) ∧
      (∀ j, j ≠ i → mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows_final j =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j) ∧
      closed.reports.close = .Normal ∧ closed.reports.pending = true := by
  let row0 : conn.Conn Bf Rn := { row with now := now1 }
  have hite : (if now1 > row.now then now1 else row.now) = now1 := step_now hle
  obtain ⟨n, hcount, hi, hrow⟩ := hslot
  obtain ⟨o, back, erow, emut⟩ := laws.rows.1 s.rows i
  rw [hrow] at erow
  obtain rfl := TcpLayerArrive.ok_inj erow
  obtain ⟨ecount, eread⟩ := laws.rows.2.1 s.rows i row back emut row0
  let s2 : Tcp M Bf Rn Rw Ow Ls := { s with
    clock := now1
    rows := back (some row0)
    reports_owed := row.reports.pending || s.reports_owed
    advice_owed := row.retrans.negative_advice_owed || s.advice_owed }
  have htick : Tcp.tick_row_for_take mem { s with clock := now1 } i now1 = ok (false, s2) := by
    have e := TcpLayerTopHandshakeSynRecvTake.tick_row_for_take_quiet_spec mem
      { s with clock := now1 } i now1 row back emut hwake htw
      (by rw [show row.incarnation.state = .LastAck from hla]; exact conn.State.noConfusion)
    rw [hite] at e
    exact e
  have hrow2 : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s2.rows i = ok (some row0) := by
    change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some row0)) i = _
    rw [eread]; simp
  obtain ⟨o2, back2, erow2, emut2⟩ := laws.rows.1 s2.rows i
  rw [hrow2] at erow2
  obtain rfl := TcpLayerArrive.ok_inj erow2
  obtain ⟨ecount2, eread2⟩ := laws.rows.2.1 s2.rows i row0 back2 emut2 closed
  have hla0 : row0.state = .LastAck := hla
  have hreset := TcpLayerTopCloseArriveSpec.row_would_owe_reset_phase3_spec mem s2 i row0 sg
    hrow2 (Or.inl (by simp [TcpLayerTopAssembly.IsClosingState, hla0]))
  obtain ⟨ends, hends, -, -, -⟩ := TcpLayerTopHandshakeRowSpecs.ends_of_spec net
    decoded.fields.source_port decoded.fields.destination_port
  obtain ⟨present, ecr, hmarks⟩ := TcpLayerTopHandshakeSynRecvTake.stampMarks_exists sg
  have hout := TcpLayerTopHandshakeTakeRow.take_general_lastAck_spec mem laws s net bytes sy ce now
    now1 decoded sg i s2 row0 back2 ends false present ecr hclk hdec hseg hign hmarks hfind
    htick emut2 hla0 hends (fun _ => hreset)
  have hnormal : closed.reports.close = .Normal := by rw [hclose.reports]
  have hpending : closed.reports.pending = true := by rw [hclose.reports]
  have hmarksClosed : ResetMarks mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst closed 0#u8 none :=
    ⟨fun _ => ⟨rfl, rfl⟩, fun hn => False.elim (hn.1 hclose.state)⟩
  have htake := (hout.2 (by rintro ⟨_, h⟩; cases h) .None closed 0#u8 none harr hmarksClosed).1 rfl
  refine ⟨back2 (some closed), ?_, ecount2.trans ecount, ?_, ?_, hnormal, hpending⟩
  · simpa only [s2, hpending, Bool.true_or] using htake
  · rw [eread2]; simp
  · intro j hj
    rw [eread2]; simp only [hj, ↓reduceIte]
    change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some row0)) j = _
    rw [eread]; simp only [hj, ↓reduceIte]

#print axioms take_general_lastAck_closed_ticked

/-- **LAST-ACK -> CLOSED through the native take** (RFC 9293 §3.10.7.4,
fifth check): on a LAST-ACK row whose clock is at or below the arrival's
clock `now1` and no timer is due, the arrival whose in-range ACK
acknowledges our FIN runs on the ticked row, closes it, and the host keeps
`TcpTopRel` with the burst at the call's clock and on time. -/
theorem lastAck_close_take_general_ticked {M Bf Rn Rw Ow Ls : Type}
    (mem : memory.Memory M Bf Rn Rw Ow Ls) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize)
    {s : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now now1 : U64) (b : Bl)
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
    (sy : Syns) (ce : Bool)
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy net = ok false)
    (hfind : Tcp.find_for mem s net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i))
    {rows' : Rw} (hsame : TcpLayerTopCloseArriveUntaken.SameRows mem rows' s.rows)
    (hwake : ¬ (row.timers.wake ≤ now1 ∧ row.timers.wake < seq.FAR))
    (htw : ¬ (now1 = seq.FAR ∧ row.tw_at_far = true))
    {ack : U64} {ackState : ReceiveState}
    (env : TcpLayerTopDataGeneralClassify.OpenEnv (bufLaw laws) (runsLaw laws)
      row inc.agreed inc.proto ackState)
    (hlift : seq.lift_seq row.send.una sg.ack = ok ack)
    (hin : row.send.una.val - row.send.max_window.val ≤ ack.val ∧ ack.val ≤ row.send.max.val)
    (hfin : ∃ at' : U64, row.send.fin = conn.Fin.Sent at' ∧
      at'.val < (if row.send.una.val < ack.val then ack.val else row.send.una.val))
    (hrst : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false)
    (hmissing : TcpLayerTopDataGeneralOpenBranch.missingStamp { row with now := now1 } sg = false)
    (hchecks : TcpLayerTopDataGeneralOpenBranch.ChecksPass
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := now1 } sg)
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
        mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := now1 } sg bytes sack sack_len ce' =
          ok (reply, c') →
    let r := tcpHostForm config.receive_bytes key
    ∃ rows_final es, Tcp.take_general mem { s with clock := now1, rows := rows' } net bytes sy ce now1 =
        ok (.Row i, { s with clock := now1, rows := rows_final, reports_owed := true }) ∧
      TcpTopRel mem laws config key
        { s with clock := now1, rows := rows_final, reports_owed := true } (l ++ es) (h ++ [.below b]) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) := by
  intro useWith sack sack_len ce' reply run r
  let s0 : Tcp M Bf Rn Rw Ow Ls := { s with clock := now1, rows := rows' }
  have hclk0 : Tcp.step_clock mem s0 now1 = ok (now1, { s0 with clock := now1 }) := by
    rw [TcpLayerStepClock.step_clock_ite]
    have hng : ¬ (now1 > s0.clock) := Nat.lt_irrefl _
    simp only [hng, ↓reduceIte]
    rfl
  have hslot0 : SlotSome mem s0 i row := by
    obtain ⟨n, hcount, hi, hread⟩ := hact.1
    exact ⟨n, hsame.1.trans hcount, hi, (hsame.2 i).trans hread⟩
  have hfind0 : Tcp.find_for mem { s0 with clock := now1 } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i) :=
    TcpLayerTopDataTake.find_for_congr mem s { s0 with clock := now1 } net _ _ hsame.1 hsame.2 _ hfind
  have hle : row.now.val ≤ now1.val :=
    Nat.le_trans (hrel.clock_inv.row_now_le i row hact.1) hclk_le
  obtain ⟨ends, hends, -, -, -⟩ := TcpLayerTopHandshakeRowSpecs.ends_of_spec net
    decoded.fields.source_port decoded.fields.destination_port
  have hreset := hRows.live_no_reset i row hact.1
    (by rw [hla]; exact conn.State.noConfusion)
  have hwf0 : SlotWf laws config cs l i { row with now := now1 } :=
    slotWf_now laws config (hRows.slot_wf i row hact.1) rfl hle
  have hwake0 : ¬ (({ row with now := now1 } : conn.Conn Bf Rn).timers.wake ≤
      ({ row with now := now1 } : conn.Conn Bf Rn).now ∧
      ({ row with now := now1 } : conn.Conn Bf Rn).timers.wake < seq.FAR) := hwake
  obtain ⟨ackRow, hack, -, hframe, harr, hclose0⟩ := TcpLayerTopCloseArriveLastAckFinish.lastAck_arrive_row_closed
    laws config { row with now := now1 } s.key decoded sg bytes net decoded.fields.source_port
    decoded.fields.destination_port ce ends hwf0 (openEnv_now env hle) hla hreset hwake0 hends
    hrst hmissing hchecks hsyn hack_flag hlift hin hfin reply c' run
  have hclose : LastAckCloseRel laws config i row c' now1 := lastAckCloseRel_untick hclose0
  obtain ⟨rows_final, htake, hcount0, hrow, hother0, -, -⟩ :=
    take_general_lastAck_closed_ticked mem laws config s0 net bytes sy ce now1 now1 hdec hseg hign
      hfind0 hslot0 hla hclk0 hle hwake htw harr hclose
  have hcount : mem.fictionet_corelayerRowsSelf_RowsConnInst.count rows_final =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows := hcount0.trans hsame.1
  have hother : ∀ j, j ≠ i → mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows_final j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j :=
    fun j hj => (hother0 j hj).trans (hsame.2 j)
  have hadvice : (row.retrans.negative_advice_owed || s.advice_owed) = s.advice_owed := by
    cases he : s.advice_owed with
    | false => rw [hrel.host_queue.advice_owed_sound he i row hact.1]; rfl
    | true => exact Bool.or_true _
  have htake' : Tcp.take_general mem s0 net bytes sy ce now1 =
      ok (.Row i, { s with clock := now1, rows := rows_final, reports_owed := true }) := by
    rw [htake]
    simp only [s0, hadvice]
  obtain ⟨es, hrel', hat, htime, -⟩ := TcpLayerTopCloseArriveLastAckFinish.lastAck_close_step mem laws
    config key now b hrel
    hR hRows hNb hDue hact hcs_eq hla hclk_le hnow1_clk hb_eq haddr hnet hbytes
    hrem_a hloc_a hloc_port hrem_port hnet_pair hcount hrow hother
    hxt hxb hxarr hact_proc hnd hrs hdone hiss1 hend1 hnrst1 hpab1 hla1 hfa1 htw1 hws1
    hrsE htrk hno1 hclose
  exact ⟨rows_final, es, htake', hrel', hat, htime⟩

#print axioms lastAck_close_take_general_ticked

/-! ## The LAST-ACK arrival that acknowledges our FIN, from the selected row -/

/-- The arrival clock: the host clock stepped to `now`. -/
def arrivalClock {M Bf Rn Rw Ow Ls : Type} (s : Tcp M Bf Rn Rw Ow Ls) (now : U64) : U64 :=
  if now > s.clock then now else s.clock

/-- `b` is the transport datagram `dg` from `src` to `dst` on `net`, whose
octets `bytes` decode to `decoded` and the native segment `sg`. -/
def DecodedArrival (b : Bl) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg) : Prop :=
  (∃ proto, b = .Upward (.Transport proto dg)) ∧
  fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) ∧
  network_of src dst = ok (some net) ∧
  fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes ∧
  fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) ∧
  arrive.seg_of decoded (Slice.len bytes) = ok sg

/-- Whether the native open-row arrival reads the decoded SACK blocks and
the CE mark (`arrive_open_with`). -/
def sackUsed {B E : Type} (row : conn.Conn B E) (decoded : fictionet_proto_tcp.segment.Decoded)
    (sg : arrive.Seg) (ce : Bool) : Bool :=
  ((match row.agreed.sack with | .On => true | .Off => false) &&
    decide (decoded.options.sack_len > 0#u8) && ((sg.flags &&& arrive.ACK) != 0#u8)) ||
    (ce && (match row.agreed.ecn with | .On => true | .Off => false))

/-- The native LAST-ACK run on the row ticked to the arrival clock `now1`:
no RST, no missing timestamp, the preceding checks pass, no SYN, an ACK in
range that takes SND.UNA past our FIN, and the open-row arrival returns. -/
def FinAckedRun {M Bf Rn Rw Ow Ls : Type} (mem : memory.Memory M Bf Rn Rw Ow Ls)
    (row : conn.Conn Bf Rn) (decoded : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg)
    (bytes : Slice U8) (ce : Bool) (now1 : U64) : Prop :=
  (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false ∧
  TcpLayerTopDataGeneralOpenBranch.missingStamp { row with now := now1 } sg = false ∧
  TcpLayerTopDataGeneralOpenBranch.ChecksPass
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    { row with now := now1 } sg ∧
  (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = false ∧
  (TcpProtoSpec.Flags.ofNat sg.flags.val).ack = true ∧
  ∃ (ack : U64) (reply : arrive.Reply) (final : conn.Conn Bf Rn),
    seq.lift_seq row.send.una sg.ack = ok ack ∧
    (row.send.una.val - row.send.max_window.val ≤ ack.val ∧ ack.val ≤ row.send.max.val) ∧
    (∃ at' : U64, row.send.fin = conn.Fin.Sent at' ∧
      at'.val < (if row.send.una.val < ack.val then ack.val else row.send.una.val)) ∧
    arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := now1 } sg bytes
      (if sackUsed row decoded sg ce then decoded.options.sack
       else Array.repeat 4#usize { left := 0#u32, right := 0#u32 })
      (if sackUsed row decoded sg ce then decoded.options.sack_len else 0#u8)
      (if sackUsed row decoded sg ce then ce else false) = ok (reply, final)

/-- The endpoint log of the arrival: the received entry `x` and the ACK's
reaction entries `rsE` at its time keep the endpoint trace at every prefix,
with nothing pending at the end. -/
def FinAckedLog (rb : Usize) (key : Std.Array U8 32#usize)
    (net : fictionet_proto_tcp.segment.Network) (dst : fictionet_core.addresses.Address)
    (inc : Inc Msg) (x : Rx) (rsE : List (Entry Msg)) : Prop :=
  (∀ e ∈ rsE, IsAckReact e ∧ e.time = x.t) ∧
  (∀ k, k ≤ rsE.length →
    EndpointTraceUntimed (tcpLocalConfigOf rb) key (netSwap (TcpSegmentRfc.netOf net)) 0
      tcpEndpointConfig inc.agreed
      (entries inc.log ++ .received x { localAddress := toAddr dst, ipOptions := [] } :: rsE.take k)
      inc.start.isReopened) ∧
  NoPendingEndpointObligations tcpEndpointConfig inc.agreed
    (entries inc.log ++ .received x { localAddress := toAddr dst, ipOptions := [] } :: rsE)
    inc.start.isReopened

/-- The segment facts of a decoded arrival (a copy of the TIME-WAIT
module's private `decode_received_seg_facts`). -/
theorem decode_received_seg_facts {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg}
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok seg) :
    ∃ segSpec : TcpProtoSpec.Segment,
      Received (netSwap (TcpSegmentRfc.netOf net)) (tcpOcts bytes.val) (.accept segSpec) ∧
      segSpec.header.flags = TcpProtoSpec.Flags.ofNat seg.flags.val ∧
      segSpec.header.ack = UInt32.ofNat seg.ack.val ∧
      segSpec.header.srcPort = UInt16.ofNat decoded.fields.source_port.val ∧
      segSpec.header.dstPort = UInt16.ofNat decoded.fields.destination_port.val := by
  have h := TcpLayerCalls.decode_received_rfc_with_options net bytes _ hdec
  dsimp only at h
  obtain ⟨sS, hrec, hhdr, _⟩ := h
  obtain ⟨_, _, _, h4do, _⟩ := decode_received_ok_hdr_facts hdec
  obtain ⟨seg0, hseg0, _, hak, hfl, _, _, _, _, _⟩ := seg_of_spec decoded bytes h4do
  rw [hseg] at hseg0; obtain rfl := Result.ok_injective hseg0
  have hrec' : Received (TcpSegmentRfc.netOf net) (tcpOcts bytes.val) (.accept sS) := by
    cases net <;> exact hrec
  exact ⟨sS, received_netSwap hrec', by rw [hhdr, hfl], by rw [hhdr, hak], by rw [hhdr], by rw [hhdr]⟩

/-- **LAST-ACK -> CLOSED, the public arrival** (RFC 9293 §3.10.7.4, fifth
check, LAST-ACK STATE: "If our FIN is now acknowledged, delete the TCB,
enter the CLOSED state, and return."): the selected LAST-ACK row, no timer
due at the arrival clock, and an arrival whose in-range ACK acknowledges our
FIN (`FinAckedRun`). The endpoint log of the received entry and the ACK's
reactions (`FinAckedLog`) is the receive obligation of the processed
segment. -/
theorem lastAck_fin_acked {M Bf Rn Rw Ow Ls : Type}
    {mem : memory.Memory M Bf Rn Rw Ow Ls} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl) (rel : TcpTopRel mem laws config key s l h)
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (selected : TcpLayerTopCloseArrivalRoute.SelectedCloseArrival mem laws config key s l b i row hasFin)
    (state : row.state = .LastAck)
    (quiet : ¬ (row.timers.wake ≤ arrivalClock s now ∧ row.timers.wake < seq.FAR))
    (acked : ∀ dg src dst net bytes decoded sg, DecodedArrival b dg src dst net bytes decoded sg →
      FinAckedRun mem row decoded sg bytes (dgCeBit dg) (arrivalClock s now))
    (log : ∀ cs inc, ActiveRowInc mem laws s cs l i row inc →
      ∀ dg src dst net bytes decoded sg (segSpec : TcpProtoSpec.Segment),
        DecodedArrival b dg src dst net bytes decoded sg →
        Received (netSwap (TcpSegmentRfc.netOf net)) (tcpOcts bytes.val) (.accept segSpec) →
        ∃ (x : Rx) (rsE : List (Entry Msg)),
          x.t = (arrivalClock s now).val ∧ x.bytes = tcpOcts bytes.val ∧
          x.arrival = dgArrival dg net segSpec ∧ x.d.action = .process ∧
          FinAckedLog config.receive_bytes key net dst inc x rsE) :
    ArriveObl mem laws config key s l h now b := by
  have hphase3 : IsPhase3Arrival mem s b :=
    ⟨i, row, hasFin, selected.target, .inl (by rw [state]; trivial)⟩
  refine TcpLayerTopCloseArrivalRoute.arrive_close_transport now b rel hphase3 fun unicast => ?_
  let now1 : U64 := arrivalClock s now
  have hnow1_eq : now1.val = max now.val s.clock.val := by
    dsimp only [now1, arrivalClock]
    by_cases hgt : now > s.clock
    · have : s.clock.val < now.val := hgt; simp only [hgt, ↓reduceIte]; omega
    · have : ¬ (s.clock.val < now.val) := hgt; simp only [hgt, ↓reduceIte]; omega
  have hclk_le : s.clock.val ≤ now1.val := by omega
  have hnow1_clk : now1.val = (tcpHostForm config.receive_bytes key).clock l now := by
    unfold Machines.Rfc.clock; rw [← rel.clock_inv.clock_eq]; omega
  obtain ⟨proto, dg, src, dst, net, bytes, decoded, sy, hb_eq, haddr, hnet, hbytes, hdec, hsy,
    hign, hfind, hslot, hfin_eq⟩ := selected.target
  obtain ⟨cs, inc, hR, hRows, hNb, hDue, hact⟩ := selected.active
  obtain ⟨_, _, _, h4do, _⟩ := decode_received_ok_hdr_facts hdec
  obtain ⟨sg, hseg, -, -, hseg_fl, -, -, -, -, -⟩ := seg_of_spec decoded bytes h4do
  have harrival : DecodedArrival b dg src dst net bytes decoded sg :=
    ⟨⟨proto, hb_eq⟩, haddr, hnet, hbytes, hdec, hseg⟩
  obtain ⟨segSpec, hrec_net, hfl_s, hack_s, hsrcp_s, hdstp_s⟩ := decode_received_seg_facts hdec hseg
  have hign_seg : syn_ignored sg.flags sy net = ok false := by rw [hseg_fl]; exact hign
  obtain ⟨hdis_f, -⟩ := syn_ignored_false_facts hsy hign_seg hfl_s
  have hce : ce_of net dg = ok (dgCeBit dg) := ce_of_eq_dgCeBit haddr hnet
  have h4t : HasFourTuple row.state := by rw [state]; trivial
  have hrmi := hact.2.2.2
  have hinc_last := hact.2.2.1
  have hinc_mem := List.mem_of_getLast? hinc_last
  -- the take path
  have hp3 : IsClosingState row.state ∨ (IsOpenDataState row.state ∧ hasFin = true) :=
    Or.inl (by rw [state]; trivial)
  obtain ⟨rows', hsame, htwc⟩ := take_with_ce_phase3_to_general_received mem laws s net bytes sy
    (dgCeBit dg) now hdec hfind hslot hfin_eq hp3
  -- addresses, ports, the record
  obtain ⟨hdp_eq, hsp_eq, hnet_m⟩ := find_for_conn_ends mem s net decoded.fields.source_port
    decoded.fields.destination_port i row hfind hslot h4t
  have hnet_m_sym : NetMatches net row.ends.network := by
    cases h1 : net <;> cases h2 : row.ends.network <;> rw [h1, h2] at hnet_m <;>
      unfold NetMatches at hnet_m ⊢ <;> first | exact False.elim hnet_m | exact ⟨hnet_m.2.symm, hnet_m.1.symm⟩
  obtain ⟨_, _, _, haddr0, hnet0, _, _, hfam⟩ := dg_addresses_ok dg
  rw [haddr] at haddr0; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective haddr0)
  rw [hnet] at hnet0; obtain rfl := Option.some.inj (Result.ok_injective hnet0)
  obtain ⟨hrem_a, hloc_a, hnet_pair⟩ := pair_addrs_and_network_of_match hfam hnet_m_sym
  have hpair_eq := hrmi.pair_eq h4t
  rw [hpair_eq] at hrem_a hloc_a hnet_pair
  have hloc_port : segSpec.header.dstPort = inc.pair.localSocket.port := by
    rw [← hpair_eq, hdstp_s]; unfold endsToPair; rw [hdp_eq]
  have hrem_port : segSpec.header.srcPort = inc.pair.remoteSocket.port := by
    rw [← hpair_eq, hsrcp_s]; unfold endsToPair; rw [hsp_eq]
  obtain ⟨pre, hcs_eq⟩ : ∃ pre, cs (slotRecordId i row) = pre ++ [inc] := by
    cases h0 : cs (slotRecordId i row) with
    | nil => rw [h0] at hinc_last; simp at hinc_last
    | cons a rest =>
      rw [h0] at hinc_last
      have hne : (a :: rest) ≠ [] := List.cons_ne_nil _ _
      rw [List.getLast?_eq_some_getLast hne] at hinc_last
      obtain rfl := Option.some.inj hinc_last
      exact ⟨(a :: rest).dropLast, (List.dropLast_append_getLast hne).symm⟩
  -- the native run and the endpoint log
  obtain ⟨hrst, hmissing, hchecks, hsyn, hack_flag, ack, reply, final, hlift, hin, hfin, hrun⟩ :=
    acked dg src dst net bytes decoded sg harrival
  obtain ⟨x, rsE, hxt, hxb, hxarr, hact_proc, hrsE, htrk, hno1⟩ :=
    log cs inc hact dg src dst net bytes decoded sg segSpec harrival hrec_net
  have hxs : x.seg = segSpec := by unfold Rx.seg; rw [hxarr]; rfl
  have hnd : Lookup.discardsIngress x.arrival = false := by
    rw [hxarr]
    change (_ || discardsSyn (dgArrival dg net segSpec)) = false
    exact Bool.or_eq_false_iff.mpr ⟨unicast _ _ _ _ _ hb_eq haddr hnet, hdis_f⟩
  -- the row's send facts
  have hwf0 := hRows.slot_wf i row hslot
  have hiss_lo := (hwf0.connected h4t).iss_min
  have hiss_una := (hwf0.connected h4t).iss_le_una
  have huna_nxt := (hwf0.connected h4t).una_le_next
  have hnxt_max := (hwf0.connected h4t).next_le_max
  have hmax_lim := (hwf0.connected h4t).max_lt_limit
  have hflight := (hwf0.connected h4t).send_room
  have hmaxw := (hwf0.connected h4t).max_window_limit
  have hfin_wf := (hwf0.connected h4t).fin_sent
  have hmax_buf := hRows.send_max_le_buf i row hslot h4t
  have huna_iss := (hRows.syn_una_iss_sync i row hslot h4t).2
  have hcyc : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; rfl
  have hlim : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
  have hiss_lt_una : row.send.iss.val < row.send.una.val := by
    rcases Nat.lt_or_eq_of_le hiss_una with hlt | heq
    · exact hlt
    · exfalso
      rcases huna_iss (UScalar.eq_of_val_eq heq.symm) with h1 | h1 | h1 | h1 <;>
        rw [state] at h1 <;> cases h1
  have hiss_lt_max : row.send.iss.val < row.send.max.val := by omega
  -- the record is established, LAST-ACK, with the peer's FIN taken
  have hph : phase inc.agreed inc.proto = .synchronized := by
    rw [hrmi.phase_eq]; unfold rowPhase; rw [state]
  have hpeer := TcpLayerTopDataGeneralEnv.peerSyn_of_sync _ _ hph
  have hsynack := (hrmi.snd_sync h4t hiss_lt_max).2.2.2.1
  have hest : established inc.agreed inc.proto = true := by
    unfold established; rw [hpeer, hsynack]; simp [hiss_lt_una]
  have hss := hrmi.state_sync h4t
  rw [state] at hss
  obtain ⟨-, -, hla_log, -⟩ := hss
  have hnss : row.state ≠ .SynSent := by rw [state]; exact conn.State.noConfusion
  obtain ⟨rs, hrs, -, hfinDone, -, hpeerFin, -⟩ := hrmi.rcv_sync h4t hnss
  have hdone : rs.finDone = true := by
    rw [hfinDone, ← hpeerFin]
    have hla' := hla_log
    unfold lastAck at hla'
    simp only [Bool.and_eq_true] at hla'
    exact hla'.2
  -- the open-row facts
  have hst6 : row.state = .Established ∨ row.state = .FinWait1 ∨ row.state = .FinWait2 ∨
      row.state = .CloseWait ∨ row.state = .Closing ∨ row.state = .LastAck :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr state))))
  have hco : TcpLayerTopDataGeneralEnvTrace.CrossingOffers row inc.agreed inc.proto := by
    intro hne; rw [hest] at hne; cases hne
  obtain ⟨ackState, env⟩ := TcpLayerTopDataGeneralEnv.openEnv_of_slot hRows hslot hst6 hrmi
    (TcpLayerTopDataGeneralEnvTrace.envTrace_of_slot_of_crossingOffers hRows hR hslot hst6
      hinc_last hrmi hco)
  -- the log after the arrival
  obtain ⟨_net0, _hnet0, _hown, hev_inc⟩ := (hR.1 (slotRecordId i row) hrmi.in_names).2.2.2.2.2.2.2.2 inc hinc_mem
  have hack_x : x.seg.header.flags.ack = true := by rw [hxs, hfl_s]; exact hack_flag
  have hlift_v : ack.val = TcpLayerAcceptable.lifted row.send.una.val sg.ack.val := by
    have spec := TcpLayerAcceptable.lift_seq_spec row.send.una sg.ack (by omega)
    rw [hlift] at spec
    simpa using spec
  obtain ⟨hiss1, hend1, hnrst1, hpab1, hla1, hfa1, htw1⟩ :=
    TcpLayerTopCloseArriveFinAckRfc.lastAck_rfc_after hrmi state hev_inc hiss_una (by omega) (span_of_room hflight)
      hfin_wf hmax_buf huna_iss x sg.ack.val ack.val row.send.max_window.val hact_proc hack_x
      (by rw [hxs, hack_s]) sg.ack.hBounds (by omega) hlift_v hin hmaxw hfin
  have hws1 := TcpLayerTopDataGeneralGoSyns.syns_agree_append_quiet inc.proto [.received x]
    (by
      intro e he
      rw [List.mem_singleton] at he
      subst he
      refine ⟨rfl, fun r hr => ?_⟩
      cases hr
      rw [hxs, hfl_s]; exact hsyn)
    (hRows.all_syns_ws (slotRecordId i row) hrmi.in_names inc hinc_mem)
  have hwake : ¬ (row.timers.wake ≤ now1 ∧ row.timers.wake < seq.FAR) := quiet
  have htw : ¬ (now1 = seq.FAR ∧ row.tw_at_far = true) := by
    rw [(hNb.time_wait_only i row hslot (by rw [state]; exact conn.State.noConfusion)).2]
    exact fun h => Bool.false_ne_true h.2
  obtain ⟨rows_final, es, htake, hrel', hat, htime⟩ :=
    lastAck_close_take_general_ticked mem laws config key now now1 b rel hR hRows hNb hDue hact
      hcs_eq state hclk_le hnow1_clk hb_eq haddr hnet hbytes hrem_a.symm hloc_a.symm hloc_port
      hrem_port hnet_pair hxt hxb hxarr hact_proc hnd hrs hdone hiss1 hend1 hnrst1 hpab1 hla1 hfa1
      htw1 hws1 hrsE htrk hno1 sy (dgCeBit dg) hdec hseg hign_seg hfind hsame hwake htw env hlift
      hin hfin hrst hmissing hchecks hsyn hack_flag reply hrun
  have harr : (tcpTakes mem).arrive s now b =
      ok (.Done, { s with clock := now1, rows := rows_final, reports_owed := true }) := by
    rw [hb_eq]
    exact takes_arrive_of_take_with_ce mem s
      { s with clock := now1, rows := rows_final, reports_owed := true } now proto dg
      haddr hnet hbytes hsy hce (htwc.trans htake) (unicast _ _ _ _ _ hb_eq haddr hnet)
  exact ⟨.Done, _, harr, trivial,
    Or.inl ⟨es, hrel', hat, htime, (fun h => by cases h), (fun _ h => by cases h)⟩⟩

#print axioms lastAck_fin_acked

end TcpLayerTopCloseArriveClosingLastAck
