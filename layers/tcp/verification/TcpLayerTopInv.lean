import RfcFormTcpReading
import TcpLayerSackInv
import TcpLayerSegmentFin
import StorageLaws

/-! # Frozen 4-group relational invariant (`TcpTopInv` / `TcpTopRel`) for `layers/tcp`

The frozen top-level invariant shared by all 4 parallel proof phases:
* Phase 1 (`Handshake`): `TcpLayerTopHandshake` — `Tcp.new`, `take_general` dispatch,
  CLOSED/LISTEN/SYN-SENT/SYN-RECEIVED, `OpenActive`/`OpenPassive`/`Status`/`Set`.
* Phase 2 (`Data`): `TcpLayerTopData` — hot `Tcp.take`, synchronized data/ACK/window/PAWS,
  `Send`/`Receive`, Reno/NewReno/CUBIC/SACK/ECN, `StreamOver`.
* Phase 3 (`Close`): `TcpLayerTopClose` — `Close`/`Abort`, `Fin::Queued -> Sent -> Acked`
  via `TcpLayerSegmentFin`, incoming `<FIN>`, `abortOwe`, `pull` draining `CloseReport`.
* Phase 4 (`Timers`): `TcpLayerTopTimers` — `tick`, RTO/R1/R2, delayed ACK, ZWP persist,
  2 MSL, `alive.rs` keep-alive/user-timeout, `choose_len`/`emit`/`unsent`/`deferred`,
  `unblocked`, `wake`, and `MeetsRfc.progress` (`rank`, `burst`).

Design invariants (Carbon blueprint + durability rules):
1. **No `prepared_ok` in `Rel`** (`Reach.prepare` can be followed by `call`/`arrive`
   without `emit`; prepared validity is established locally inside `MeetsRfc.prepare`).
2. **4 disjoint invariant groups**: `RowsInv`, `NotBeforeInv`, `DueInv`, `CleanAt`
   plus host-level `ClockInv`, `HostQueueInv`, and `HostWakeEq`.
3. **SACK scoreboard `RunsInv`** inside `RowsInv` discharging `hlost` of
   `TcpLayerSegmentOut.segment_out_rfc`, `TcpLayerSegmentFin.segment_fin_rfc`, and
   `TcpLayerSegmentFin.fin_after_close_rfc` in one line.
4. **Named field projections ONLY** (zero positional destructuring of Aeneas structs).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopInv

/-! ## Boundary type abbreviations matching `RfcFormTcpReading.tcpReading` -/

abbrev Msg := fictionet_interface_datagrams.IcmpMessage

abbrev Bl :=
  fictionet_interface_datagrams.Up
    (fictionet_interface_datagrams.Datagram (Slice U8))
    (fictionet_interface_datagrams.Errored (Slice U8))

abbrev Ab :=
  fictionet_interface_streams.Notice
    fictionet_interface_streams.tcp.TcpRowReport
    fictionet_interface_streams.tcp.TcpError

abbrev Rf :=
  fictionet_interface_datagrams.PortUnreachable
    (fictionet_interface_datagrams.Datagram (Slice U8))

abbrev Ur := fictionet_interface_streams.tcp.TcpError
abbrev Rd := fictionet_interface_datagrams.IpSend U32 Unit
abbrev Nr := fictionet_interface_datagrams.SendRefusal

abbrev HostQ := fictionet_interface_streams.tcp.TcpHostCall × Slice U8 × Slice U8
abbrev HostA := fictionet_interface_streams.tcp.TcpHostAnswer × Slice U8

abbrev LayerEv :=
  Calls.Ev Bl Ab fictionet_core.layer.NoUnit Ur Rd Rf HostQ HostA Nr

/-- The translated `Takes` instance for `Tcp`. -/
abbrev tcpTakes {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow) :=
  Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple
    mem

/-- The unified host API (`Api.admits := True`, running translated `Tcp.host_call`). -/
def tcpHostApi {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow) :
    Api (Tcp M Bf Rn Rw Ow) HostQ HostA where
  call := fun s now q => do
    let (ans, s', out') ← Tcp.host_call mem s now q.1 q.2.1 q.2.2
    ok ((ans, out'), s')
  admits := fun _ _ => True

/-! ## Bundled storage laws (`StorageLaws` only — Check B1 compatible) -/

/-- The four `StorageLaws` for `memory.Memory M Bf Rn Rw Ow`. -/
structure TcpStorageLaws {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow) : Prop where
  buf : Machines.Storage.SliceLawful
    mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst
  runs : Machines.Storage.SliceLawful
    mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst
  rows : Machines.Storage.RowsLawful
    mem.fictionet_corelayerRowsSelf_RowsConnInst
  owed : Machines.Storage.SliceLawful
    mem.coreconvertAsRefSelf_OwedSliceOwedInst
    mem.coreconvertAsMutSelf_OwedSliceOwedInst

/-- Lawful `PoolProofs.Lawful` view for buffer slices. -/
noncomputable def bufLaw {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) :
    PoolProofs.Lawful
      mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst :=
  TcpLayerSackInv.lawfulOfSlice laws.buf

/-- Lawful `PoolProofs.Lawful` view for run-table slices (`recv.early` and `sacked`). -/
noncomputable def runsLaw {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) :
    PoolProofs.Lawful
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst :=
  TcpLayerSackInv.lawfulOfSlice laws.runs

/-- Lawful `PoolProofs.Lawful` view for the host owed-reset ring. -/
noncomputable def owedLaw {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) :
    PoolProofs.Lawful
      mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst :=
  TcpLayerSackInv.lawfulOfSlice laws.owed

/-! ## Pure helper predicates over rows, rings, and ends -/

/-- Row slot `i` in `s.rows` holds `some row` (with `i.val < count`). -/
def SlotSome {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (s : Tcp M Bf Rn Rw Ow) (i : Usize) (row : conn.Conn Bf Rn) : Prop :=
  ∃ n, mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok n ∧
    i.val < n.val ∧
    mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows i = ok (some row)

/-- Canonical `HostForm` record ID for row slot `i` at its current `generation`. -/
def slotRecordId {Bf Rn : Type} (i : Usize) (row : conn.Conn Bf Rn) : Nat :=
  tcpNameId { row := i, generation := row.generation }

/-- Ring buffer well-formedness (`Ring<B>` on lawful slice storage, bounded by `MAX_HALF`). -/
def RingWf {B : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (lw : PoolProofs.Lawful bR bM) (r : ring.Ring B) : Prop :=
  let cap := (lw.view r.storage).length
  cap ≤ Usize.max / 2 ∧
  r.len.val ≤ cap ∧
  (cap > 0 → r.start.val < cap) ∧
  (cap = 0 → r.start.val = 0 ∧ r.len.val = 0)

/-- State has a full 4-tuple (`Ends`) in `HostForm.held.tcbs`. -/
def HasFourTuple : conn.State → Prop
  | .Closed | .Listen => False
  | _ => True

/-- Convert translated `conn.Ends` to `TcpProtoSpec.Lookup.Pair Address`. -/
def endsToPair (e : conn.Ends) : Lookup.Pair AddressesRoutes.Address :=
  let (la, ra) : AddressesRoutes.Address × AddressesRoutes.Address :=
    match e.network with
    | .V4 l r => (.v4 l.bv, .v4 r.bv)
    | .V6 l r => (.v6 l.bv, .v6 r.bv)
  ⟨⟨la, UInt16.ofNat e.local_port.val⟩, ⟨ra, UInt16.ofNat e.remote_port.val⟩⟩

/-- Convert translated `conn.Bound` to `Option AddressesRoutes.Address`. -/
def boundToAddr : conn.Bound → Option AddressesRoutes.Address
  | .Any => none
  | .V4 a => some (.v4 a.bv)
  | .V6 a => some (.v6 a.bv)

/-- Cached incremental checksum constant and max segment length invariant
(required by `TcpLayerCalls.take_dispatch_rfc`, `TcpLayerSegmentOut`, and
`TcpLayerSegmentFin`). -/
def TxChecksumAndMtuOk {Bf Rn : Type} (row : conn.Conn Bf Rn) : Prop :=
  (∃ pc, fictionet_proto_tcp.segment.pseudo_const row.ends.network = ok pc ∧
    row.tx_base_sum.val = pc.val + row.ends.local_port.val + row.ends.remote_port.val) ∧
  fictionet_proto_tcp.segment.max_segment_len row.ends.network = ok row.tx_max_len

/-- Congestion control well-formedness (`Congestion` + `Cubic` + `iss`). -/
def CongestionWf (c : congestion.Congestion) (_cb : congestion.Cubic) (iss : U64) : Prop :=
  0 < c.mss.val ∧
  0 < c.cwnd.val ∧
  iss.val ≤ c.recover.val ∧
  c.recover.val < seq.LIMIT.val

/-- Row is either ready to transmit (`owes = true`) or currently deferred by the
layer below (`COLD_DEFERRED` bit set in `cold_mask`). -/
def RowReadyOrDeferred {Bf Rn : Type} (row : conn.Conn Bf Rn) : Prop :=
  row.owes = true ∨ (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0

/-- Row's `Owed` entry matches a queued `HostCalls.QueuedReply` entry. -/
def OwedItemMatches (o : Owed) (entry : QueuedReply) : Prop :=
  let src := match o.ends.network with
    | .V4 l _ => AddressesRoutes.Address.v4 l.bv
    | .V6 l _ => AddressesRoutes.Address.v6 l.bv
  let dst := match o.ends.network with
    | .V4 _ r => AddressesRoutes.Address.v4 r.bv
    | .V6 _ r => AddressesRoutes.Address.v6 r.bv
  let net := match o.ends.network with
    | .V4 l r => TcpProtoSpec.Network.ipv4 l.bv r.bv
    | .V6 l r => TcpProtoSpec.Network.ipv6 l.bv r.bv
  match entry with
  | .reply a seg bs =>
      a.destination = src ∧ a.source = dst ∧
      o.tos = 0#u8 ∧ o.hop_limit = none ∧
      seg.header.srcPort = UInt16.ofNat o.ends.local_port.val ∧
      seg.header.dstPort = UInt16.ofNat o.ends.remote_port.val ∧
      seg.header.seq = UInt32.ofNat o.seq.val ∧
      seg.header.ack = UInt32.ofNat o.ack.val ∧
      seg.header.flags = Flags.ofNat o.flags.val ∧
      seg.data = [] ∧ seg.options = [] ∧
      Encodes net seg bs
  | .conn src' dst' tx more =>
      src' = src ∧ dst' = dst ∧
      o.tos.val / 4 = more.diffserv ∧
      (∀ v, o.hop_limit = some v → v.val = more.ttl) ∧
      tx.seg.header.srcPort = UInt16.ofNat o.ends.local_port.val ∧
      tx.seg.header.dstPort = UInt16.ofNat o.ends.remote_port.val ∧
      tx.seg.header.seq = UInt32.ofNat o.seq.val ∧
      tx.seg.header.ack = UInt32.ofNat o.ack.val ∧
      tx.seg.header.flags = Flags.ofNat o.flags.val ∧
      tx.seg.data = [] ∧ tx.seg.options = [] ∧
      Encodes net tx.seg tx.bytes

/-! ## Host-level invariants (`ClockInv` and `HostQueueInv`) -/

/-- Host clock, owed-ring geometry, and `turn` / `deferred` bounds. -/
structure ClockInv {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (receiveBytes : Usize) (key : Std.Array U8 32#usize)
    (s : Tcp M Bf Rn Rw Ow) (l : List (CallsEv Msg)) : Prop where
  key_eq         : s.key = key
  non_decreasing : NonDecreasing l
  owed_cap_pos   : 0 < ((owedLaw laws).view s.owed).length
  owed_cap_ok    : ((owedLaw laws).view s.owed).length ≤ Usize.max / 2
  owed_len_le    : s.owed_len.val ≤ ((owedLaw laws).view s.owed).length
  owed_start_lt  : s.owed_start.val < ((owedLaw laws).view s.owed).length
  turn_bound     : ∀ n, mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok n →
                     0 < n.val → s.turn.val < n.val
  deferred_clock : s.deferred_mask ≠ 0#u8 →
                     s.deferred_at.val ≤ (tcpHostForm receiveBytes key).latest l
  row_now_le     : ∀ i row, SlotSome mem s i row →
                     row.now.val ≤ (tcpHostForm receiveBytes key).latest l

/-- Host-level pending `<RST>` ring (`self.owed`), Form 2 `deferred_mask`
(`DEFERRED_ROWS` / `DEFERRED_OWED`), and `reports_owed` synchronization.
NOTE: `s.prepared` is intentionally NOT constrained here (Carbon §3.1 Bug #1). -/
structure HostQueueInv {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (s : Tcp M Bf Rn Rw Ow)
    (l : List (CallsEv Msg)) : Prop where
  owed_match : ∃ q, owedQueue l = some q ∧
    q.length = s.owed_len.val ∧
    ∀ k, k < s.owed_len.val →
      let cap := ((owedLaw laws).view s.owed).length
      let idx := (s.owed_start.val + k) % cap
      ∃ item entry,
        ((owedLaw laws).view s.owed).val[idx]? = some item ∧
        q[k]? = some entry ∧
        OwedItemMatches item entry
  deferred_rows_sync :
    (s.deferred_mask &&& DEFERRED_ROWS) ≠ 0#u8 ↔
      ∃ i row, SlotSome mem s i row ∧
        row.state ≠ .Closed ∧ (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0
  deferred_owed_imp :
    (s.deferred_mask &&& DEFERRED_OWED) ≠ 0#u8 → 0 < s.owed_len.val
  deferred_mask_bits :
    (s.deferred_mask &&& ~~~(DEFERRED_ROWS ||| DEFERRED_OWED)) = 0#u8
  deferred_at_far :
    s.deferred_mask = 0#u8 → s.deferred_at = seq.FAR
  reports_owed_sound :
    s.reports_owed = false →
      ∀ i row, SlotSome mem s i row → row.reports.pending = false

/-! ## Group 1 (`RowsInv`): Per-slot state, SACK scoreboard, FIN, and `HostReads` link -/

/-- Connection-level alignment between a live row `row` and its current
`HostForm.Inc` incarnation `inc` (`TcpLayerSegmentFin` + `TcpLayerArrive` +
`TcpLayerUser` + `TcpLayerSegmentOut` side-conditions). -/
structure RowMatchesInc {Bf Rn : Type} (row : conn.Conn Bf Rn)
    (inc : Inc Msg) : Prop where
  pair_eq  : HasFourTuple row.state → endsToPair row.ends = inc.pair
  not_ended : ended inc.proto = false
  fin_called : row.send.fin ≠ conn.Fin.None →
    List.any (entries inc.log) TcpProtoSpec.Entry.closeCall = true
  sent_before : ∀ y : Nat,
    row.send.una.val ≤ y → y < row.send.una.val + row.send.buffer.len.val →
    TcpProtoSpec.sentBefore inc.agreed inc.proto (UInt32.ofNat y) =
      decide (y < row.send.max.val)
  written_eq : TcpProtoSpec.written (entries inc.log) =
    TcpProtoSpec.sentNew inc.agreed (entries inc.log) +
      (row.send.una.val + row.send.buffer.len.val - row.send.max.val)

/-- Whether slot `i` currently owns the live (last) incarnation `inc` of record
`slotRecordId i row`. -/
def ActiveRowInc {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (s : Tcp M Bf Rn Rw Ow) (cs : Nat → List (Inc Msg))
    (i : Usize) (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
  SlotSome mem s i row ∧
  row.state ≠ .Closed ∧
  (cs (slotRecordId i row)).getLast? = some inc ∧
  RowMatchesInc row inc

/-- Whether some active non-Closed slot in `s` owns incarnation `inc` of record `nm`. -/
def ActiveRowOwns {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (s : Tcp M Bf Rn Rw Ow) (nm : Nat) (inc : Inc Msg) : Prop :=
  ∃ i row, SlotSome mem s i row ∧ row.state ≠ .Closed ∧
    slotRecordId i row = nm ∧ RowMatchesInc row inc

/-- Group 1 (`rows`): Per-slot buffer/ring/run-table well-formedness, SACK
scoreboard `RunsInv` (`Apart` + `[una, max]`), sequence liftoff bounds
(`CYCLE..LIMIT`), cached `tx_base_sum`/`tx_max_len`, `TcpLayerSegmentFin` FIN
offset (`at' = una + buf.len`), 1-to-1 link to `HostReads` (`cs`), and
4-tuple / listener uniqueness (`MUST-41`/`MUST-42`). -/
structure RowsInv {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config)
    (s : Tcp M Bf Rn Rw Ow) (cs : Nat → List (Inc Msg))
    (l : List (CallsEv Msg)) : Prop where
  count_ge : ∀ n, mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok n →
    config.connections.val ≤ n.val
  slot_wf : ∀ i row, SlotSome mem s i row →
    RingWf (bufLaw laws) row.recv.buffer ∧
    RingWf (bufLaw laws) row.send.buffer ∧
    config.receive_bytes.val ≤ ((bufLaw laws).view row.recv.buffer.storage).length ∧
    config.send_bytes.val ≤ ((bufLaw laws).view row.send.buffer.storage).length ∧
    config.runs.val ≤ ((runsLaw laws).view row.recv.early.rows).length ∧
    config.runs.val ≤ ((runsLaw laws).view row.sacked.rows).length ∧
    TcpLayerSackInv.SackBoardInv (runsLaw laws) row ∧
    TcpLayerSackInv.RunsInv (runsLaw laws) row.recv.early row.recv.next.val
      (seq.LIMIT.val + 1073741824) ∧
    row.ack_delay_ms.val ≤ 200 ∧
    row.challenge.count.val ≤ row.challenge.limit.val ∧
    (row.state = .Closed →
      row.owes = false ∧ row.timers.wake = seq.FAR ∧
      (row.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0) ∧
    (row.state = .Listen →
      row.timers.wake = seq.FAR ∧
      ∃ inc, (cs (slotRecordId i row)).getLast? = some inc ∧ RowMatchesInc row inc ∧
        row.generation.val > 0) ∧
    (HasFourTuple row.state →
      seq.CYCLE.val ≤ row.send.iss.val ∧
      row.send.iss.val ≤ row.send.una.val ∧
      row.send.una.val ≤ row.send.next.val ∧
      row.send.next.val ≤ row.send.max.val ∧
      row.send.max.val < seq.LIMIT.val ∧
      row.send.max.val - row.send.una.val ≤ 1073741826 ∧
      row.send.window.val ≤ 1073741824 ∧
      seq.CYCLE.val ≤ row.recv.irs.val ∧
      row.recv.irs.val ≤ row.recv.next.val ∧
      row.recv.next.val ≤ row.recv.edge.val ∧
      row.recv.edge.val < seq.LIMIT.val + 1073741824 ∧
      TxChecksumAndMtuOk row ∧
      CongestionWf row.congestion row.cc.cubic row.send.iss ∧
      (∀ at' : U64, row.send.fin = conn.Fin.Sent at' →
        at'.val = row.send.una.val + row.send.buffer.len.val) ∧
      ∃ inc, (cs (slotRecordId i row)).getLast? = some inc ∧ RowMatchesInc row inc ∧
        row.generation.val > 0)
  closed_inc_ended : ∀ nm ∈ names (toHostLog l), ∀ inc ∈ cs nm,
    ¬ ActiveRowOwns mem s nm inc → ended inc.proto = true
  unique_tcb : ∀ i j r1 r2, i ≠ j →
    SlotSome mem s i r1 → SlotSome mem s j r2 →
    HasFourTuple r1.state → HasFourTuple r2.state → r1.ends ≠ r2.ends
  unique_listen : ∀ i j r1 r2, i ≠ j →
    SlotSome mem s i r1 → SlotSome mem s j r2 →
    r1.state = .Listen → r2.state = .Listen →
    r1.ends.local_port = r2.ends.local_port →
    bounds_overlap r1.bound r2.bound = ok false

/-! ## Group 2 (`NotBeforeInv`): Timer lower bounds & `timers.wake` exactness -/

/-- Whether a row's idle timer (`keep_alive` or `user_timeout`) is validly armed
(Carbon Showstopper C-2: never fires as a no-op re-arm). -/
def IdleEligibleOrUserTimeoutActive {Bf Rn : Type} (row : conn.Conn Bf Rn) : Prop :=
  row.idle = conn.Idle.On ∧
  ((row.keep_alive_at ≠ seq.FAR ∧
      (row.state = .Established ∨ row.state = .CloseWait ∨ row.state = .FinWait2) ∧
      row.send.max = row.send.una) ∨
   (row.user_timeout_at ≠ seq.FAR ∧
      HasFourTuple row.state ∧
      row.state ≠ .SynSent ∧ row.state ≠ .SynReceived ∧
      ¬ (row.send.window = 0#u64 ∧ row.probe_answered = conn.Answered.Yes)))

/-- Group 2 (`notBefore`): Lower bounds on armed timers (RTO floor, persist floor,
exact `TIME-WAIT = anchor + 2 * mslMs`, positive eligible idle timer, and exact
`timers.wake = min` across all 5 deadlines). -/
structure NotBeforeInv {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (s : Tcp M Bf Rn Rw Ow) (cs : Nat → List (Inc Msg)) : Prop where
  rto_floor : ∀ i row inc, ActiveRowInc mem s cs i row inc →
    row.timers.retransmit ≠ seq.FAR →
    ∃ t_arm, t_arm ≤ row.now.val ∧
      t_arm + max 1000 row.rtt.rto.val ≤ row.timers.retransmit.val
  persist_floor : ∀ i row inc, ActiveRowInc mem s cs i row inc →
    row.timers.persist ≠ seq.FAR →
    ∃ t_arm, t_arm ≤ row.now.val ∧
      t_arm + 1 ≤ row.timers.persist.val
  time_wait_exact : ∀ i row inc, ActiveRowInc mem s cs i row inc →
    row.state = .TimeWait →
    row.timers.time_wait.val = TcpProtoSpec.twAnchor inc.agreed inc.proto + 2 * TcpProtoSpec.mslMs
  idle_positive_and_eligible : ∀ i row, SlotSome mem s i row →
    row.timers.idle ≠ seq.FAR →
    IdleEligibleOrUserTimeoutActive row ∧
    row.now.val < row.timers.idle.val
  timers_wake_eq : ∀ i row, SlotSome mem s i row →
    row.timers.wake.val =
      min row.timers.retransmit.val
        (min row.timers.ack.val
          (min row.timers.time_wait.val
            (min row.timers.persist.val row.timers.idle.val)))

/-! ## Group 3 (`DueInv`): Liveness & obligation tracking -/

/-- Group 3 (`due`): Every pending RFC obligation (owed replies, delayed ACK
deadline `< rx_t + 500`, unacked RTO, gated ZWP persist/RTO, queued FIN,
pending abort reset, pending upward report) is armed or immediately ready. -/
structure DueInv {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (s : Tcp M Bf Rn Rw Ow) (cs : Nat → List (Inc Msg)) : Prop where
  owed_conn_replies : ∀ i row inc, ActiveRowInc mem s cs i row inc →
    TcpProtoSpec.owedReplies inc.agreed inc.proto ≠ [] →
    RowReadyOrDeferred row
  ack_deadline_armed : ∀ i row inc idx rx, ActiveRowInc mem s cs i row inc →
    inc.proto[idx]? = some (.received rx) →
    TcpProtoSpec.needsAck inc.agreed (inc.proto.take idx) rx = true →
    (∀ k tx, idx < k → inc.proto[k]? = some (.sent tx) →
      TcpProtoSpec.acksRx inc.agreed (inc.proto.take idx) rx tx = false) →
    RowReadyOrDeferred row ∨
      (row.timers.ack ≠ seq.FAR ∧ row.timers.ack.val < rx.t + TcpProtoSpec.ackDelayMs)
  unacked_rto_armed : ∀ i row inc t0, ActiveRowInc mem s cs i row inc →
    TcpProtoSpec.earliestOutstanding inc.agreed inc.proto = some t0 →
    row.send.una.val < row.send.next.val ∧
    (RowReadyOrDeferred row ∨ row.timers.retransmit ≠ seq.FAR)
  zwp_armed : ∀ i row inc b, ActiveRowInc mem s cs i row inc →
    TcpProtoSpec.peerAckWindow inc.agreed inc.proto = some (b, 0) →
    0 < row.send.buffer.len.val →
    (row.send.una = row.send.next →
      RowReadyOrDeferred row ∨ row.timers.persist ≠ seq.FAR) ∧
    (row.send.una.val < row.send.next.val →
      RowReadyOrDeferred row ∨ row.timers.retransmit ≠ seq.FAR)
  fin_queued_progress : ∀ i row inc, ActiveRowInc mem s cs i row inc →
    row.send.fin = conn.Fin.Queued →
    RowReadyOrDeferred row ∨ 0 < row.send.buffer.len.val
  pending_reset_tracked : ∀ i row, SlotSome mem s i row →
    row.reset ≠ conn.Reset.None → RowReadyOrDeferred row
  pending_report_pullable : ∀ i row inc, ActiveRowInc mem s cs i row inc →
    ¬ TcpProtoSpec.NoPendingEndpointObligations tcpEndpointConfig inc.agreed
        (entries inc.log) (inc.start == .reopened) →
    row.reports.pending = true ∧ s.reports_owed = true

/-! ## Group 4 (`CleanAt`) & `HostWakeEq` -/

/-- Group 4 (`clean`): Holds after `prepare s now = ok (none, s')` and
`pull s' now = ok (.Nothing, _)`: the owed-reset ring is empty (unconditionally
guaranteed by 3-step `choose_len`), no row has a pending report, and every
non-Closed non-deferred row has `owes = false`, `reset = .None`, and
`now < timers.wake`. -/
def CleanAt {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (s : Tcp M Bf Rn Rw Ow) (now : U64) : Prop :=
  s.owed_len = 0#usize ∧
  (∀ i row, SlotSome mem s i row → row.reports.pending = false) ∧
  (∀ i row, SlotSome mem s i row → row.state ≠ .Closed →
    (row.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 →
    row.owes = false ∧ row.reset = conn.Reset.None ∧ now.val < row.timers.wake.val)

/-- Exact wake characterization of `Tcp.earliest` (matching `Layer.wake` in
`layers/tcp/src/lib.rs`, including Form 2 `DEFERRED_OWED` / `COLD_DEFERRED`
clamping strictly past `deferred_at`). -/
def HostWakeEq {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (s : Tcp M Bf Rn Rw Ow) (w : U64) : Prop :=
  (tcpTakes mem).LayerInst.wake s = ok w ∧
  (w = seq.FAR →
    s.owed_len = 0#usize ∧
    s.deferred_mask = 0#u8 ∧
    ∀ i row, SlotSome mem s i row → row.timers.wake = seq.FAR) ∧
  (s.deferred_mask ≠ 0#u8 →
    (∀ i row, SlotSome mem s i row →
      (row.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 →
      row.owes = false ∧ s.deferred_at.val < row.timers.wake.val) →
    s.deferred_at.val < seq.FAR.val - 1 →
    s.deferred_at.val < w.val)

/-! ## Top-level frozen relational invariant `TcpTopInv` / `TcpTopRel` -/

/-- Frozen 4-group relational invariant for `Tcp` over `HostCalls.form`. -/
structure TcpTopInv {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config)
    (key : Std.Array U8 32#usize)
    (s : Tcp M Bf Rn Rw Ow) (l : List (CallsEv Msg)) (h : List LayerEv) : Prop where
  kept       : Kept (tcpHostForm config.receive_bytes key) tcpReading l h
  clock_inv  : ClockInv mem laws config.receive_bytes key s l
  host_queue : HostQueueInv mem laws s l
  witness    : ∃ cs,
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs ∧
    RowsInv mem laws config s cs l ∧
    NotBeforeInv mem s cs ∧
    DueInv mem s cs

/-- Relation alias passed to `MeetsRfc`. -/
abbrev TcpTopRel {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config)
    (key : Std.Array U8 32#usize) :
    Tcp M Bf Rn Rw Ow → List (CallsEv Msg) → List LayerEv → Prop :=
  TcpTopInv mem laws config key

/-! ## Convenience projections for Phases 1–4 -/

/-- Extract `hlost` directly from `RowsInv` for any present slot `i`. -/
theorem hlost_of_rowsInv {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (hrows : RowsInv mem laws config s cs l) {i : Usize} {row : conn.Conn Bf Rn}
    (hslot : SlotSome mem s i row) :
    row.resend = conn.Resend.Lost →
      ∃ lw : PoolProofs.Lawful
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst,
        TcpProtoSpec.SackRecovery.Apart (TcpLayerSackInv.boardOf (lw.view row.sacked.rows) row.sacked.len) ∧
        ∀ r ∈ TcpLayerSackInv.boardOf (lw.view row.sacked.rows) row.sacked.len,
          r.2 ≤ row.send.max.val :=
  TcpLayerSackInv.hlost_of_sack_inv (runsLaw laws) (hrows.slot_wf i row hslot).2.2.2.2.2.2.1

/-- Extract `finAt` directly from `RowsInv` for any non-Closed, non-Listen slot `i`. -/
theorem finAt_of_rowsInv {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (hrows : RowsInv mem laws config s cs l) {i : Usize} {row : conn.Conn Bf Rn}
    (hslot : SlotSome mem s i row) (hft : HasFourTuple row.state) :
    ∀ at' : U64, row.send.fin = conn.Fin.Sent at' →
      row.send.una.val ≤ at'.val →
      row.send.una.val + row.send.buffer.len.val ≤ at'.val := by
  intro at' hfin _
  have hwf := (hrows.slot_wf i row hslot).2.2.2.2.2.2.2.2.2.2.2.2 hft
  have heq := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.1 at' hfin
  omega

end TcpLayerTopInv
