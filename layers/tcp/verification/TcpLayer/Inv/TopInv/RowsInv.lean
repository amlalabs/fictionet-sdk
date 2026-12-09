import TcpLayer.Inv.TopInv.RowDefs.ActiveRow
import TcpLayer.Inv.TopInv.RowDefs.ColdMask
import TcpLayer.Inv.TopInv.RowDefs.FlightWf
import TcpLayer.Inv.TopInv.RowDefs.SlotWf
import TcpLayer.Inv.TopInv.RowDefs.TsOffset
import TcpLayer.Lemmas.Frame.ToListen

/-! # Group 1 of the invariant: the rows (`RowsInv`)

* `RowClauses`: the clauses that read one row and nothing else;
* `RowsBody`: the rows' clauses: `RowClauses` of every slot (`rows`) and the
  clauses that read several rows or the call log;
* `RowsInv`: `RowsBody` and the host's clause, names below the host's generation.

The frames: `RowsInv.keep` (`RowsInvKeep`) for a step that gives no name,
`RowClauses.of_reads` / `RowClauses.of_cold` (`Frame/Rows/Parts`) for a row
that keeps what the row clauses read, `rowsInv_same_slots` (`Frame/Rows/Same`)
for a step that keeps every slot.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpLayerTopTimersTickLogParts

open TcpLayerTopInv

/-- The terminal obligations of a record that no live row owns. The full
endpoint trace is read from `RecReads.incOk` using the actual host context. -/
def ClosedIncOk (config : memory.Config) (key : Std.Array U8 32#usize)
    (l : List (CallsEv Msg)) (nm : Nat) (inc : Inc Msg) : Prop :=
  ended inc.proto = true ∧
  (∃ net, network inc.pair = some net ∧
    owedReplies inc.agreed inc.proto = [] ∧
    pendingAbort inc.agreed inc.proto = false ∧
    (((lastAck inc.agreed inc.proto && ourFinAcked inc.agreed inc.proto) ||
      timeWait inc.agreed inc.proto) = true → ended inc.proto = true) ∧
    NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log) inc.start.isReopened ∧
    ((entries inc.log).any Entry.closeCall = true →
      (ourFinSeq inc.proto).isSome = true ∨ ended inc.proto = true) ∧
    ((entries inc.log).any Entry.abortCall = true → ended inc.proto = true) ∧
    RetransmittedOnExpiry inc.agreed (entries inc.log) ∧
    ActiveOpenSentOk net inc.agreed (entries inc.log)) ∧
  ((tcpHostForm config.receive_bytes key).Recoverable l
      ((tcpHostForm config.receive_bytes key).latest l) →
    AckDeadlinesOkCalls l nm inc.agreed inc.proto ∧
    FinishedAckOkCalls l nm inc.agreed inc.proto)

end TcpLayerTopTimersTickLogParts

namespace TcpLayerTopInv

variable {M Bf Rn Rw Ow : Type}

/-- A row's flight groups and retry cursor respect its send bounds. -/
abbrev RowFlightWf
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    (law : PoolProofs.Lawful eR eM) (row : conn.Conn Bf Rn) : Prop :=
  FlightWf law row.flight row.send.iss.val row.send.una.val row.send.max.val
    (textStart row + row.send_buffer.len.val)

/-- The packet store has no sequence history at an unsent SYN. -/
def EmptyFlightBeforeSyn (row : conn.Conn Bf Rn) : Prop :=
  row.send.max = row.send.iss → row.flight.len.val = 0 ∧ row.flight.retry_end.val = 0

/-- Flight facts the planner needs when it can change the initial sequence number. -/
structure PlanningFlightWf
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    (law : PoolProofs.Lawful eR eM) (row : conn.Conn Bf Rn) : Prop where
  bounds : RowFlightWf law row
  beforeSyn : EmptyFlightBeforeSyn row

theorem EmptyFlightBeforeSyn.of_frame {before after : conn.Conn Bf Rn}
    (initial : EmptyFlightBeforeSyn before)
    (max : after.send.max = before.send.max) (iss : after.send.iss = before.send.iss)
    (groups : after.flight.len = before.flight.len)
    (retry : after.flight.retry_end.val ≤ before.flight.retry_end.val) :
    EmptyFlightBeforeSyn after := by
  intro unsent
  rw [max, iss] at unsent
  obtain ⟨empty, noRetry⟩ := initial unsent
  exact ⟨by rw [groups]; exact empty, by omega⟩

/-- Every seated row has valid flight bounds. -/
def RowsFlightWf {mem : memory.Memory M Bf Rn Rw Ow} (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) : Prop :=
  ∀ i row, SlotSome mem s i row → RowFlightWf (runsLaw laws) row

/-- Every seated row has valid packet history, including before SYN seating. -/
def RowsPlanningFlightWf {mem : memory.Memory M Bf Rn Rw Ow} (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) : Prop :=
  ∀ i row, SlotSome mem s i row → PlanningFlightWf (runsLaw laws) row

theorem RowsPlanningFlightWf.bounds {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {s : Tcp M Bf Rn Rw Ow}
    (wf : RowsPlanningFlightWf laws s) : RowsFlightWf laws s :=
  fun i row present => (wf i row present).bounds

theorem RowFlightWf.of_frame
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {law : PoolProofs.Lawful eR eM} {before after : conn.Conn Bf Rn} {flight : flight.Flight Rn}
    (wf : FlightWf law flight before.send.iss.val before.send.una.val before.send.max.val
      (textStart before + before.send_buffer.len.val))
    (tracked : after.flight = flight)
    (iss : after.send.iss = before.send.iss) (una : after.send.una = before.send.una)
    (max : after.send.max = before.send.max) (len : after.send_buffer.len = before.send_buffer.len) :
    RowFlightWf law after := by
  change FlightWf law after.flight after.send.iss.val after.send.una.val after.send.max.val _
  unfold textStart at wf ⊢
  rw [tracked, iss, una, max, len]
  exact wf

theorem PlanningFlightWf.buffer_grows
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {law : PoolProofs.Lawful eR eM} {before after : conn.Conn Bf Rn}
    (wf : PlanningFlightWf law before)
    (tracked : after.flight = before.flight) (send : after.send = before.send)
    (length : before.send_buffer.len.val ≤ after.send_buffer.len.val) :
    PlanningFlightWf law after := by
  have iss := congrArg conn.Sending.iss send
  have max := congrArg conn.Sending.max send
  have una := congrArg conn.Sending.una send
  refine ⟨?_, EmptyFlightBeforeSyn.of_frame wf.beforeSyn max iss
    (congrArg flight.Flight.len tracked) (by rw [tracked])⟩
  obtain ⟨textStartLe, _⟩ := textStart_bounds_of_ack iss (congrArg UScalar.val una.symm).le
  change FlightWf law after.flight after.send.iss.val after.send.una.val after.send.max.val _
  rw [tracked, iss, una, max]
  exact wf.bounds.mono (Nat.le_refl _) (Nat.add_le_add textStartLe length) id

theorem PlanningFlightWf.kept
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {law : PoolProofs.Lawful eR eM} {before after : conn.Conn Bf Rn}
    (wf : PlanningFlightWf law before)
    (tracked : after.flight = before.flight) (send : after.send = before.send)
    (buffer : after.send_buffer = before.send_buffer) :
    PlanningFlightWf law after :=
  wf.buffer_grows tracked send (congrArg (fun buf => buf.len.val) buffer.symm).le

/-- The clauses of `RowsBody` that read one row only, for row `row`: cold mask,
no reset or close report while live, FIN and shift bounds, `MUST-41`
retransmission limit, ISS / timestamp offset (`TsOffsetSync`) / window-shift links, the clean
pre-sync states and SND.MAX within the queued text. -/
structure RowClauses {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Std.Array U8 32#usize)
    (row : conn.Conn Bf Rn) : Prop where
  cold_mask_sound : ColdMaskSound row
  live_no_reset : row.state ≠ .Closed → row.reset = conn.Reset.None
  live_no_close_report : row.state ≠ .Closed →
    row.reports.close = conn.CloseReport.None
  est_fin_none : row.state = .Established → row.send.fin = .None
  /-- An ESTABLISHED row has not taken the peer's FIN: `arrive_fin` (arrive.rs) is the
  only `recv.fin := true` and moves ESTABLISHED to CLOSE-WAIT in the same call. -/
  est_recv_fin : row.state = .Established → row.recv.fin = false
  rx_shift_eq :
    tcpShiftFor ((bufLaw laws).view row.recv_buffer.storage).length =
      tcpShiftFor config.receive_bytes.val
  retrans_limits_wf : row.retrans.r2_syn_ms = 180000#u64
  next_rtt_default : row.next_rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT
  syn_una_iss_sync : HasFourTuple row.state →
    ((row.state = .SynSent ∨ row.state = .SynReceived) → row.send.una = row.send.iss) ∧
    (row.send.una = row.send.iss →
      row.state = .SynSent ∨ row.state = .SynReceived ∨ row.state = .FinWait1 ∨ row.state = .Closing)
  ts_offset_sync : TsOffsetSync key row
  receive_shift_sync : HasFourTuple row.state →
    row.agreed.receive_shift.val =
      (match row.state, row.agreed.scaling with
       | .SynSent, _ => tcpShiftFor config.receive_bytes.val
       | _, .On => tcpShiftFor config.receive_bytes.val
       | _, .Off => 0)
  pre_sync_clean :
    (row.state = .Closed →
      row.recv.edge.val - row.recv.next.val ≤ 1073741824) ∧
    (row.state = .Listen →
      row.send.fin = conn.Fin.None ∧ row.recv.fin = false ∧
      row.recv_buffer.len = 0#usize ∧
      row.recv.edge.val - row.recv.next.val ≤ 1073741824) ∧
    (row.state = .SynSent →
      row.recv.fin = false ∧ row.recv_buffer.len = 0#usize ∧
      row.send.max.val ≤ row.send.iss.val + 1 ∧
      row.agreed.receive_shift.val = tcpShiftFor config.receive_bytes.val ∧
      row.early.len = 0#usize)
  send_max_le_buf : HasFourTuple row.state →
    row.send.max.val ≤ textStart row + row.send_buffer.len.val +
      (match row.send.fin with | .Sent at' => if row.send.una.val ≤ at'.val then 1 else 0 | _ => 0)

/-- The rows' clauses of group 1: the row clauses of every slot (`rows`),
per-slot buffer/ring/run-table well-formedness, SACK scoreboard `RunsInv`
(`Apart` + `[una, max]`), sequence liftoff bounds (`CYCLE..LIMIT`), cached
`tx_base_sum`/`tx_max_len`, `TcpLayerSegmentFin` FIN offset, RTT / idle / shift
/ window bounds, 1-to-1 link to `HostReads` (`cs`), and 4-tuple uniqueness
(`MUST-41`). -/
structure RowsBody (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config)
    (key : Std.Array U8 32#usize)
    (s : Tcp M Bf Rn Rw Ow) (cs : Nat → List (Inc Msg))
    (l : List (CallsEv Msg)) : Prop where
  count_ok : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n ∧
    config.connections.val ≤ n.val
  rows : ∀ i row, SlotSome mem s i row → RowClauses laws config key row
  /-- A reopened SYN stays clean when preceded by carried settings. -/
  reopen_no_syn_data : ∀ nm ∈ names (toHostLog l), ∀ inc ∈ cs nm,
    ∀ y m, (inc.start = .reopened ∧
      inc.carried.getLast? = some (.entry (.received y m))) →
      y.d.queued = [] ∧ y.seg.header.flags.fin = false
  listen_start_clean : ∀ nm ∈ names (toHostLog l), ∀ inc ∈ cs nm,
    TcpProtoSpec.nextStart inc.toConn = .listen →
      TcpProtoSpec.proj (TcpProtoSpec.entries (TcpProtoSpec.startPrefix inc.agreed inc.log)) = []
  all_syns_ws : ∀ nm ∈ names (toHostLog l), ∀ inc ∈ cs nm,
    TcpProtoSpec.crossingSyns inc.proto = false →
    (∀ s1 ∈ TcpProtoSpec.ourSyns inc.proto, ∀ s2 ∈ TcpProtoSpec.ourSyns inc.proto,
      s1.wsValues.isEmpty = s2.wsValues.isEmpty) ∧
    (∀ s1 ∈ TcpProtoSpec.peerSyns inc.proto, ∀ s2 ∈ TcpProtoSpec.peerSyns inc.proto,
      s1.wsValues.isEmpty = s2.wsValues.isEmpty)
  slot_wf : ∀ i row, SlotSome mem s i row →
    RowSlotWf laws config (cs (slotRecordId i row)).getLast? l (slotRecordId i row) row
  closed_inc_ended : ∀ nm ∈ names (toHostLog l), ∀ inc ∈ cs nm,
    ¬ ActiveRowOwns mem laws s l nm inc →
      TcpLayerTopTimersTickLogParts.ClosedIncOk config key l nm inc
  unique_tcb : ∀ i j r1 r2, i ≠ j →
    SlotSome mem s i r1 → SlotSome mem s j r2 →
    HasFourTuple r1.state → HasFourTuple r2.state → r1.ends ≠ r2.ends
  /-- The listener that took the SYN uses the old row's sequence floor
  when seating its first ISS. -/
  reopen_saved_sync : ∀ i row inc, ActiveRowInc mem laws s cs l i row inc →
    row.reopen.from_tw = true →
    row.state = .SynReceived ∧ row.opened = conn.Opened.Passive ∧ ReopenSeatIss row

/-! The row clauses of a slot, read one at a time. -/

section RowClauseReads

variable {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}
  {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}

theorem RowsBody.cold_mask_sound (h : RowsBody mem laws config key s cs l) :
    ∀ i row, SlotSome mem s i row → ColdMaskSound row :=
  fun i row hs => (h.rows i row hs).cold_mask_sound
theorem RowsBody.live_no_reset (h : RowsBody mem laws config key s cs l) :
    ∀ i row, SlotSome mem s i row → row.state ≠ .Closed → row.reset = conn.Reset.None :=
  fun i row hs => (h.rows i row hs).live_no_reset
theorem RowsBody.live_no_close_report (h : RowsBody mem laws config key s cs l) :
    ∀ i row, SlotSome mem s i row → row.state ≠ .Closed →
      row.reports.close = conn.CloseReport.None :=
  fun i row hs => (h.rows i row hs).live_no_close_report
theorem RowsBody.est_fin_none (h : RowsBody mem laws config key s cs l) :
    ∀ i row, SlotSome mem s i row → row.state = .Established → row.send.fin = .None :=
  fun i row hs => (h.rows i row hs).est_fin_none
theorem RowsBody.est_recv_fin (h : RowsBody mem laws config key s cs l) :
    ∀ i row, SlotSome mem s i row → row.state = .Established → row.recv.fin = false :=
  fun i row hs => (h.rows i row hs).est_recv_fin
theorem RowsBody.rx_shift_eq (h : RowsBody mem laws config key s cs l) :
    ∀ i row, SlotSome mem s i row →
      tcpShiftFor ((bufLaw laws).view row.recv_buffer.storage).length =
        tcpShiftFor config.receive_bytes.val :=
  fun i row hs => (h.rows i row hs).rx_shift_eq
theorem RowsBody.retrans_limits_wf (h : RowsBody mem laws config key s cs l) :
    ∀ i row, SlotSome mem s i row → row.retrans.r2_syn_ms = 180000#u64 :=
  fun i row hs => (h.rows i row hs).retrans_limits_wf
theorem RowsBody.next_rtt_default (h : RowsBody mem laws config key s cs l) :
    ∀ i row, SlotSome mem s i row → row.next_rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT :=
  fun i row hs => (h.rows i row hs).next_rtt_default
theorem RowsBody.syn_una_iss_sync (h : RowsBody mem laws config key s cs l) :
    ∀ i row, SlotSome mem s i row → HasFourTuple row.state →
      ((row.state = .SynSent ∨ row.state = .SynReceived) → row.send.una = row.send.iss) ∧
      (row.send.una = row.send.iss →
        row.state = .SynSent ∨ row.state = .SynReceived ∨ row.state = .FinWait1 ∨
          row.state = .Closing) :=
  fun i row hs => (h.rows i row hs).syn_una_iss_sync
theorem RowsBody.ts_offset_sync (h : RowsBody mem laws config key s cs l) :
    ∀ i row, SlotSome mem s i row → TsOffsetSync key row :=
  fun i row hs => (h.rows i row hs).ts_offset_sync
theorem RowsBody.receive_shift_sync (h : RowsBody mem laws config key s cs l) :
    ∀ i row, SlotSome mem s i row → HasFourTuple row.state →
      row.agreed.receive_shift.val =
        (match row.state, row.agreed.scaling with
         | .SynSent, _ => tcpShiftFor config.receive_bytes.val
         | _, .On => tcpShiftFor config.receive_bytes.val
         | _, .Off => 0) :=
  fun i row hs => (h.rows i row hs).receive_shift_sync
theorem RowsBody.pre_sync_clean (h : RowsBody mem laws config key s cs l) :
    ∀ i row, SlotSome mem s i row →
      (row.state = .Closed →
        row.recv.edge.val - row.recv.next.val ≤ 1073741824) ∧
      (row.state = .Listen →
        row.send.fin = conn.Fin.None ∧ row.recv.fin = false ∧
        row.recv_buffer.len = 0#usize ∧
        row.recv.edge.val - row.recv.next.val ≤ 1073741824) ∧
      (row.state = .SynSent →
        row.recv.fin = false ∧ row.recv_buffer.len = 0#usize ∧
        row.send.max.val ≤ row.send.iss.val + 1 ∧
        row.agreed.receive_shift.val = tcpShiftFor config.receive_bytes.val ∧
        row.early.len = 0#usize) :=
  fun i row hs => (h.rows i row hs).pre_sync_clean
theorem RowsBody.send_max_le_buf (h : RowsBody mem laws config key s cs l) :
    ∀ i row, SlotSome mem s i row → HasFourTuple row.state →
      row.send.max.val ≤ textStart row + row.send_buffer.len.val +
        (match row.send.fin with
         | .Sent at' => if row.send.una.val ≤ at'.val then 1 else 0 | _ => 0) :=
  fun i row hs => (h.rows i row hs).send_max_le_buf

end RowClauseReads

/-- Before the recipient sends its SYN, the sequence floor on its row
is the last sequence position sent by the TIME-WAIT donor at this host index. -/
def HandoffIsnFloorAt (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (s : Tcp M Bf Rn Rw Ow)
    (cs : Nat → List (Inc Msg)) (l : List (CallsEv Msg)) (i : Nat) : Prop :=
  ∀ twNm x t at_ row inc y,
    ActiveRowInc mem laws s cs l at_ row inc →
    (toHostLog l)[i]? = some (.conn twNm x) →
    x.ev = .entry (.wire (.closed t .handOff)) →
    i + 1 < (toHostLog l).length →
    (toHostLog l)[i + 1]? = some (.conn (slotRecordId at_ row) y) →
    incAt (cs (slotRecordId at_ row))
      (subLog (slotRecordId at_ row) ((toHostLog l).take (i + 1))).length = some inc →
    (sndState inc.agreed inc.proto).iss = none →
    ∃ twC twEvs,
      current (cs twNm) (subLog twNm ((toHostLog l).take i)).length = some (twC, twEvs) ∧
      row.reopen.from_tw = true ∧
      UInt32.ofNat ((row.reopen.prev_max.val - 1) % 4294967296) =
        (sndState twC.agreed (proj (entries twEvs))).nxt - 1

/-- The inherited ISS floor matches the donor at every completed handoff. -/
def HandoffIsnFloor (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (s : Tcp M Bf Rn Rw Ow)
    (cs : Nat → List (Inc Msg)) (l : List (CallsEv Msg)) : Prop :=
  ∀ i, HandoffIsnFloorAt mem laws s cs l i

/-- Group 1 (`rows`): the rows' clauses (`RowsBody`) and the host's: names
below the host's generation. -/
structure RowsInv (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config)
    (key : Std.Array U8 32#usize)
    (s : Tcp M Bf Rn Rw Ow) (cs : Nat → List (Inc Msg))
    (l : List (CallsEv Msg)) : Prop extends RowsBody mem laws config key s cs l where
  /-- Every name the host gave has a generation at most the host's, the
  generation of the last name an OPEN gave: the next OPEN's name is new,
  whatever row is seated in its place. -/
  gen_mono : ∀ i g, tcpNameId { row := i, generation := g } ∈ names (toHostLog l) →
    g.val ≤ s.generation.val
  /-- A handoff close is followed immediately by its recipient event. -/
  handOffs_complete : TcpLayerTopFrameToListen.HandOffsComplete (toHostLog l)
  /-- The native floor is used only by the recipient incarnation selected
  by the completed pair in the host log. -/
  handoff_recipient : ∀ i row inc, ActiveRowInc mem laws s cs l i row inc →
    row.reopen.from_tw = true →
    hostHandedOff (toHostLog l) cs (slotRecordId i row) inc = true
  handoff_isn_floor : HandoffIsnFloor mem laws s cs l

end TcpLayerTopInv
