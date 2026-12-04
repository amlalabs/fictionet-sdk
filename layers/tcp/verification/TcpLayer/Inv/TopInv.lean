import RfcFormTcpReading
import RfcFormTcpHeldReadings
import TcpProtoSpec.WireRoundTrip
import TcpLayer.Lemmas.Sack.Inv
import TcpLayer.Lemmas.AckStay
import TcpLayer.Lemmas.Segment.Fin
import StorageLaws
import RttProofs

/-! # Frozen v2 4-group relational invariant (`TcpTopInv` / `TcpTopRel`) for `layers/tcp`

The frozen top-level invariant shared by all 4 parallel proof phases:
* Phase 1 (`Handshake`): `TcpLayerTopHandshake` — `Tcp.new`, `take_general` dispatch,
  CLOSED/LISTEN/SYN-SENT/SYN-RECEIVED, `OpenActive`/`OpenPassive`/`Status`/`Set`.
* Phase 2 (`Data`): `TcpLayerTopData` — hot `Tcp.take`, synchronized data/ACK/window/PAWS,
  `Send`/`Receive`, Reno/NewReno/CUBIC/SACK/ECN, `StreamOver`.
* Phase 3 (`Close`): `TcpLayerTopClose` — `Close`/`Abort`, `Fin::Queued -> Sent -> Acked`
  via `TcpLayerSegmentFin`, incoming `<FIN>`, `abortOwe`/`flushAbort`, `pull` draining
  pending upward reports (`CloseReport`, `Urgent`, `Icmp`, `R1`).
* Phase 4 (`Timers`): `TcpLayerTopTimers` — `tick`, RTO/R1/R2, delayed ACK, ZWP persist,
  2 MSL, `alive.rs` keep-alive/user-timeout, `choose_len`/`emit`/`unsent`/`deferred`,
  `unblocked`, `wake`, and `MeetsRfc.progress` (`rank`, `burst`).

Design invariants (Carbon blueprint + durability rules + v2 4-phase audit):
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

/-! ## Pure helper predicates over rows, rings, reports, and ends -/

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

/-- Logical octet at offset `k` (`0 ≤ k < r.len.val`) of ring buffer `r`. -/
noncomputable def ringByteAt {B : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (lw : PoolProofs.Lawful bR bM) (r : ring.Ring B) (k : Nat) : UInt8 :=
  let s := lw.view r.storage
  let cap := s.length
  if cap = 0 then 0
  else UInt8.ofNat (s.val.getD ((r.start.val + k) % cap) 0#u8).val

/-- Sequence position of the first byte stored in `row.send_buffer` (`iss + 1`
while the initial SYN is unacknowledged, `una` once synchronized). -/
def textStart {Bf Rn : Type} (row : conn.Conn Bf Rn) : Nat :=
  max row.send.una.val (row.send.iss.val + 1)

/-- The octet our FIN still takes past SND.MAX: 1 until the FIN has gone (`Fin::Sent`), then 0.
`RowsInv.slot_wf` keeps SND.MAX - SND.UNA plus it within 2^30 + 2, so the FIN sent last at
SND.MAX still ends within 2^30 + 2 of SND.UNA. -/
def finRoom : conn.Fin → Nat
  | .Sent _ => 0
  | _ => 1

theorem finRoom_le_one (f : conn.Fin) : finRoom f ≤ 1 := by
  cases f <;> simp [finRoom]

/-- Where our send sequence space ends: the end of the queued text, plus our FIN's octet until
the FIN is acknowledged (`Fin::None` and `Fin::Queued` count it: a CLOSE may still queue it).
`Conn::send` refuses text once SND.UNA + capacity + 4 reaches `LIMIT` (user.rs), so this end
stays 3 below `LIMIT` (`RowsInv.slot_wf`): no position a segment takes reaches `LIMIT`. -/
def sendEnd {Bf Rn : Type} (row : conn.Conn Bf Rn) : Nat :=
  textStart row + row.send_buffer.len.val +
    (match row.send.fin with
     | .Sent at' => if row.send.una.val ≤ at'.val then 1 else 0
     | _ => 1)

/-- `sendEnd` reads only the send variables and the send queue. -/
theorem sendEnd_congr {Bf Rn : Type} {row row' : conn.Conn Bf Rn} (hs : row'.send = row.send)
    (hb : row'.send_buffer = row.send_buffer) : sendEnd row' = sendEnd row := by
  unfold sendEnd textStart; rw [hs, hb]

/-- CLOSE queuing the FIN keeps `sendEnd`: both `Fin::None` and `Fin::Queued` count the FIN's octet. -/
theorem sendEnd_fin_queued {Bf Rn : Type} {row row' : conn.Conn Bf Rn} (hf : row.send.fin = .None)
    (hf' : row'.send.fin = .Queued) (hu : row'.send.una = row.send.una)
    (hi : row'.send.iss = row.send.iss) (hb : row'.send_buffer = row.send_buffer) :
    sendEnd row' = sendEnd row := by
  unfold sendEnd textStart; rw [hf, hf', hu, hi, hb]

/-- One ISN cycle of headroom while the ISS is still due (`Isn::Due`): seating it (`seat_syn_iss`,
lib.rs) moves SND.UNA, SND.MAX and the queue's start up by less than `CYCLE`, and
`Conn::send_past_limit` (user.rs) keeps `CYCLE` of room on every SEND. -/
def isnRoom {Bf Rn : Type} (row : conn.Conn Bf Rn) : Nat :=
  match row.incarnation.isn with
  | .Due => seq.CYCLE.val
  | .Seated => 0

theorem isnRoom_congr {Bf Rn : Type} {row row' : conn.Conn Bf Rn}
    (h : row'.incarnation.isn = row.incarnation.isn) : isnRoom row' = isnRoom row := by
  unfold isnRoom; rw [h]

theorem isnRoom_le {Bf Rn : Type} (row : conn.Conn Bf Rn) : isnRoom row ≤ seq.CYCLE.val := by
  unfold isnRoom; split <;> omega

/-- The `slot_wf` send-space clause from its form with a full cycle of headroom. -/
theorem sendCeil_of_cycle {Bf Rn : Type} {row : conn.Conn Bf Rn}
    (h : sendEnd row + 3 + seq.CYCLE.val ≤ seq.LIMIT.val) :
    sendEnd row + 3 + isnRoom row ≤ seq.LIMIT.val := by
  have := isnRoom_le row; omega

/-- Seating the ISS (`seat_syn_iss`, lib.rs) keeps the `slot_wf` send-space clause: the queue's start moves
from ISS + 1 to start + 1, less than CYCLE higher, and the CYCLE of headroom kept while the ISS was due
is dropped. -/
theorem sendCeil_seat {Bf Rn : Type} {row seated : conn.Conn Bf Rn} {start : U64}
    (hce : sendEnd row + 3 + isnRoom row ≤ seq.LIMIT.val)
    (hDue : row.incarnation.isn = conn.Isn.Due) (hiss : seq.CYCLE.val ≤ row.send.iss.val)
    (hUnaIss : row.send.una = row.send.iss)
    (hStartCy : start.val < seq.CYCLE.val + seq.CYCLE.val)
    (hS : seated.incarnation.isn = conn.Isn.Seated) (hbuf : seated.send_buffer = row.send_buffer)
    (hfin : seated.send.fin = row.send.fin) (huna : seated.send.una = start)
    (hiss' : seated.send.iss = start) (hNotSent : ∀ at', row.send.fin = conn.Fin.Sent at' → False) :
    sendEnd seated + 3 + isnRoom seated ≤ seq.LIMIT.val := by
  have hR : isnRoom row = seq.CYCLE.val := by unfold isnRoom; rw [hDue]
  have hS0 : isnRoom seated = 0 := by unfold isnRoom; rw [hS]
  rw [hS0]; rw [hR] at hce
  unfold sendEnd textStart at hce ⊢
  rw [hbuf, hfin, huna, hiss']
  rw [hUnaIss] at hce
  cases hf : row.send.fin with
  | Sent at' => exact (hNotSent at' hf).elim
  | None => simp only [hf] at hce ⊢; omega
  | Queued => simp only [hf] at hce ⊢; omega

/-- The `slot_wf` send-space clauses across a step that keeps the send variables and the ISN state and
does not grow the send queue. -/
theorem slotSpan_of_eqs {Bf Rn : Type} {row row' : conn.Conn Bf Rn}
    (h : row.send.max.val - row.send.una.val + finRoom row.send.fin ≤ 1073741826 ∧
      sendEnd row + 3 + isnRoom row ≤ seq.LIMIT.val)
    (hs : row'.send = row.send) (hb : row'.send_buffer.len.val ≤ row.send_buffer.len.val)
    (hi : row'.incarnation.isn = row.incarnation.isn) :
    row'.send.max.val - row'.send.una.val + finRoom row'.send.fin ≤ 1073741826 ∧
      sendEnd row' + 3 + isnRoom row' ≤ seq.LIMIT.val := by
  refine ⟨by rw [hs]; exact h.1, ?_⟩
  have h2 := h.2
  rw [isnRoom_congr hi]
  unfold sendEnd textStart at h2 ⊢
  rw [hs]
  omega

/-- The flight bound of `RowsInv.slot_wf` without the FIN's octet. -/
theorem span_of_room {m u f : Nat} {P : Prop} (h : m - u + f ≤ 1073741826 ∧ P) :
    m - u ≤ 1073741826 := by
  have := h.1; omega

/-- The flight bound survives SND.UNA rising. -/
theorem room_span_mono {m u u' r : Nat} (hu : u ≤ u') (h : m - u + r ≤ 1073741826) :
    m - u' + r ≤ 1073741826 := by
  omega

/-- CLOSE queues the FIN on a row whose FIN was not queued: the octet kept for it stays. -/
theorem room_span_fin_queued {m u : Nat} {f : conn.Fin} (hf : f = .None)
    (h : m - u + finRoom f ≤ 1073741826) : m - u + finRoom conn.Fin.Queued ≤ 1073741826 := by
  subst hf; exact h

/-- A flight one octet below the bound leaves room for the FIN's octet. -/
theorem room_span_le {m u : Nat} (f : conn.Fin) (h : m - u ≤ 1073741825) :
    m - u + finRoom f ≤ 1073741826 := by
  have := finRoom_le_one f; omega

/-- Whether `row`'s `State` has a full 4-tuple (`Ends`). -/
def HasFourTuple : conn.State → Prop
  | .Closed | .Listen => False
  | _ => True

/-- `TcpProtoSpec.Phase` corresponding to `row.state` and whether the initial
SYN has been emitted (`row.send.iss.val < row.send.max.val`). -/
def rowPhase {Bf Rn : Type} (row : conn.Conn Bf Rn) : Phase :=
  match row.state with
  | .Closed | .Listen => .start
  | .SynSent => if row.send.iss.val < row.send.max.val then .synSent else .start
  | .SynReceived => .synReceived
  | _ => .synchronized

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

/-- Pending reports in native drain order. The R1 report comes first when
an abort was queued with it; the abandoned-SEND notice comes last. -/
def rowPendingReports {Bf Rn : Type} (row : conn.Conn Bf Rn) : List Report :=
  let close := match row.reports.close with
    | .None => []
    | .Normal => [.closedNormally]
    | .Aborted => [.aborted]
    | .Refused => [.refused]
    | .UserTimeout => [.userTimeout]
    | .Closing => [.closing]
  let urgent := if row.reports.urgent then [.urgent row.reports.urgent_remaining.val] else []
  let icmp := if row.reports.icmp.active then
    [.icmp row.reports.icmp.ipv6 row.reports.icmp.kind.val row.reports.icmp.code.val]
    else []
  let r1 := if row.reports.r1 then [.excessiveRetransmission] else []
  let abandoned := if 0 < row.reports.abandoned.val then [.abandoned row.reports.abandoned.val] else []
  match row.reports.close with
  | .Aborted => r1 ++ close ++ urgent ++ icmp ++ abandoned
  | _ => close ++ urgent ++ icmp ++ r1 ++ abandoned

/-- Cached incremental checksum constant and max segment length invariant
(required by `TcpLayerCalls.take_dispatch_rfc`, `TcpLayerSegmentOut`, and
`TcpLayerSegmentFin`). -/
def TxChecksumAndMtuOk {Bf Rn : Type} (row : conn.Conn Bf Rn) : Prop :=
  (∃ pc, fictionet_proto_tcp.segment.pseudo_const row.ends.network = ok pc ∧
    row.tx_base_sum.val = pc.val + row.ends.local_port.val + row.ends.remote_port.val) ∧
  fictionet_proto_tcp.segment.max_segment_len row.ends.network = ok row.tx_max_len

/-- Congestion control well-formedness (`Congestion` + `Cubic`):
* `c.mss.val ≤ 65535`: prevents `2*mss`/`3*mss`/`4*mss` overflow while allowing
  `send_mss = 0` on tiny peer MSS + Timestamps (RFC 9293 §3.7.1).
* `cwnd` may reach `0` during NewReno partial-ACK deflation (`recovery_ack`).
* `seq.CYCLE.val ≤ c.recover.val < seq.LIMIT.val`: lifted sequence range. -/
def CongestionWf (c : congestion.Congestion) (_cb : congestion.Cubic) : Prop :=
  c.mss.val ≤ 65535 ∧
  seq.CYCLE.val ≤ c.recover.val ∧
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
      seg.header.window = 0 ∧
      seg.header.urgent = 0 ∧
      seg.data = [] ∧
      seg.options = (if o.ts_present then
        [TcpProtoSpec.TcpOption.timestamps (UInt32.ofNat o.ts_val.val) (UInt32.ofNat o.ts_ecr.val)]
      else []) ∧
      bs = TcpProtoSpec.WireRoundTrip.encode net seg ∧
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
      tx.seg.header.window = 0 ∧
      tx.seg.header.urgent = 0 ∧
      tx.seg.data = [] ∧
      tx.seg.options = (if o.ts_present then
        [TcpProtoSpec.TcpOption.timestamps (UInt32.ofNat o.ts_val.val) (UInt32.ofNat o.ts_ecr.val)]
      else []) ∧
      tx.bytes = TcpProtoSpec.WireRoundTrip.encode net tx.seg ∧
      tx.dontFragment = true ∧
      tx.ect = ((o.tos.val % 4 == 2) || (o.tos.val % 4 == 1)) ∧
      Encodes net tx.seg tx.bytes

/-- Convert a per-row `Reset.Owed` payload into its corresponding `Owed` wire
reset record (`ack = 0`, `flags = RST`). -/
def abortResetOwed (ends : conn.Ends) (seqNo : U32) (tos : U8) (hop : Option U8)
    (ts_present : Bool) (ts_val ts_ecr : U32) : Owed :=
  { ends := ends, seq := seqNo, ack := 0#u32, flags := arrive.RST, tos := tos, hop_limit := hop,
    ts_present := ts_present, ts_val := ts_val, ts_ecr := ts_ecr }

/-! ## Host-level invariants (`ClockInv` and `HostQueueInv`) -/

/-- A saturated ECN pacing timer on a live connection requires a clock near
its limit. TIME-WAIT stops the retransmission timer. -/
def EcnHoldClock {Bf Rn : Type} (row : conn.Conn Bf Rn) (clock : U64) : Prop :=
  HasFourTuple row.state → row.state ≠ .TimeWait →
    row.ecn.timer_hold = true → row.timers.retransmit = seq.FAR →
    seq.FAR.val / 2 ≤ clock.val

/-- A row at either side of the handshake whose first SYN has yet to go. -/
def FirstSynPending {B E : Type} (row : conn.Conn B E) : Prop :=
  (row.incarnation.state = .SynSent ∨ row.incarnation.state = .SynReceived) ∧
  row.incarnation.send.max = row.incarnation.send.iss

/-- The recorded clock and the selected ISS of a fresh connection. -/
def FreshIssSelected {B E : Type} (key : Std.Array U8 32#usize) (row : conn.Conn B E) : Prop :=
  let ends := row.incarnation.ends
  let net : Network := match ends.network with
    | .V4 s d => .ipv4 s.bv d.bv
    | .V6 s d => .ipv6 s.bv d.bv
  UInt32.ofNat row.incarnation.send.iss.val =
    UInt32.ofNat (250 * row.incarnation.isn_chosen_at.val +
      tcpIsnOffset key net (UInt16.ofNat ends.local_port.val) (UInt16.ofNat ends.remote_port.val))

theorem FreshIssSelected.frame {B E : Type} {key : Std.Array U8 32#usize} {row next : conn.Conn B E}
    (selected : FreshIssSelected key row)
    (ends : next.incarnation.ends = row.incarnation.ends)
    (iss : next.incarnation.send.iss = row.incarnation.send.iss)
    (clock : next.incarnation.isn_chosen_at = row.incarnation.isn_chosen_at) :
    FreshIssSelected key next := by
  unfold FreshIssSelected at *
  rwa [ends, iss, clock]

/-- A fresh row whose seated ISS still waits for its first SYN was selected
from `key` at its recorded clock, no later than the host clock `clock`
(RFC 9293 section 3.4.1: the ISN is chosen when the connection is initiated). -/
def FreshIsnClock {B E : Type} (key : Std.Array U8 32#usize) (row : conn.Conn B E) (clock : U64) : Prop :=
  row.reopen.from_tw = false → row.incarnation.isn = .Seated → FirstSynPending row →
    FreshIssSelected key row ∧ row.incarnation.isn_chosen_at.val ≤ clock.val

theorem FreshIsnClock.of_step {B E : Type} {key : Std.Array U8 32#usize}
    {before after : conn.Conn B E}
    {beforeClock afterClock : U64} (prior : FreshIsnClock key before beforeClock)
    (step : after.reopen.from_tw = false → after.incarnation.isn = .Seated → FirstSynPending after →
      before.reopen.from_tw = false ∧ before.incarnation.isn = .Seated ∧ FirstSynPending before)
    (ends : after.incarnation.ends = before.incarnation.ends)
    (iss : after.incarnation.send.iss = before.incarnation.send.iss)
    (chosen : after.incarnation.isn_chosen_at = before.incarnation.isn_chosen_at)
    (clock : beforeClock.val ≤ afterClock.val) : FreshIsnClock key after afterClock := by
  intro f seated waiting
  obtain ⟨f0, s0, w0⟩ := step f seated waiting
  obtain ⟨sel, le⟩ := prior f0 s0 w0
  exact ⟨sel.frame ends iss chosen, by rw [chosen]; omega⟩

theorem FreshIsnClock.of_frame {B E : Type} {key : Std.Array U8 32#usize} {before after : conn.Conn B E}
    {beforeClock afterClock : U64} (prior : FreshIsnClock key before beforeClock)
    (fresh : after.reopen.from_tw = false → before.reopen.from_tw = false)
    (isn : after.incarnation.isn = before.incarnation.isn)
    (state : after.incarnation.state = before.incarnation.state)
    (send : after.incarnation.send = before.incarnation.send)
    (ends : after.incarnation.ends = before.incarnation.ends)
    (chosen : after.incarnation.isn_chosen_at = before.incarnation.isn_chosen_at)
    (clock : beforeClock.val ≤ afterClock.val) : FreshIsnClock key after afterClock :=
  prior.of_step (fun f seated pending => ⟨fresh f, isn ▸ seated,
      by unfold FirstSynPending at *; rw [state, send] at pending; exact pending⟩)
    ends (congrArg conn.Sending.iss send) chosen clock

theorem FreshIsnClock.of_parts {B E : Type} {key : Std.Array U8 32#usize}
    {before after : conn.Conn B E}
    {beforeClock afterClock : U64} (prior : FreshIsnClock key before beforeClock)
    (fresh : after.reopen.from_tw = before.reopen.from_tw)
    (isn : after.incarnation.isn = before.incarnation.isn)
    (state : after.incarnation.state = before.incarnation.state)
    (max : after.incarnation.send.max = before.incarnation.send.max)
    (iss : after.incarnation.send.iss = before.incarnation.send.iss)
    (ends : after.incarnation.ends = before.incarnation.ends)
    (chosen : after.incarnation.isn_chosen_at = before.incarnation.isn_chosen_at)
    (clock : beforeClock.val ≤ afterClock.val) : FreshIsnClock key after afterClock :=
  prior.of_step (fun f seated pending => ⟨fresh ▸ f, isn ▸ seated,
      by unfold FirstSynPending at *; rw [state, max, iss] at pending; exact pending⟩)
    ends iss chosen clock

theorem FreshIsnClock.clock_mono {B E : Type} {key : Std.Array U8 32#usize} {row : conn.Conn B E}
    {beforeClock afterClock : U64} (prior : FreshIsnClock key row beforeClock)
    (clock : beforeClock.val ≤ afterClock.val) : FreshIsnClock key row afterClock :=
  prior.of_frame id rfl rfl rfl rfl rfl clock

theorem FreshIsnClock.of_due {B E : Type} {key : Std.Array U8 32#usize} {row : conn.Conn B E}
    {clock : U64} (due : row.incarnation.isn = .Due) : FreshIsnClock key row clock := by
  intro _ seated
  rw [due] at seated
  cases seated

theorem FreshIsnClock.of_reopened {B E : Type} {key : Std.Array U8 32#usize} {row : conn.Conn B E}
    {clock : U64} (reopened : row.reopen.from_tw = true) : FreshIsnClock key row clock := by
  intro fresh
  rw [reopened] at fresh
  cases fresh

theorem FreshIsnClock.of_not_pending {B E : Type} {key : Std.Array U8 32#usize} {row : conn.Conn B E}
    {clock : U64} (sent : ¬ FirstSynPending row) : FreshIsnClock key row clock :=
  fun _ _ pending => (sent pending).elim

theorem FreshIsnClock.of_state {B E : Type} {key : Std.Array U8 32#usize} {row : conn.Conn B E}
    {clock : U64} (state : row.incarnation.state ≠ .SynSent ∧ row.incarnation.state ≠ .SynReceived) :
    FreshIsnClock key row clock :=
  FreshIsnClock.of_not_pending fun pending => by
    rcases pending.1 with h | h
    · exact state.1 h
    · exact state.2 h

theorem FreshIsnClock.of_state_eq {B E : Type} {key : Std.Array U8 32#usize} {row : conn.Conn B E}
    {clock : U64} {st : conn.State} (state : row.incarnation.state = st)
    (other : st ≠ .SynSent ∧ st ≠ .SynReceived) : FreshIsnClock key row clock :=
  FreshIsnClock.of_state (by rw [state]; exact other)

theorem FreshIsnClock.of_no_four {B E : Type} {key : Std.Array U8 32#usize} {row : conn.Conn B E}
    {clock : U64} (none : ¬ HasFourTuple row.state) : FreshIsnClock key row clock :=
  FreshIsnClock.of_state ⟨fun h => none (show HasFourTuple row.incarnation.state by rw [h]; trivial),
    fun h => none (show HasFourTuple row.incarnation.state by rw [h]; trivial)⟩

theorem FreshIsnClock.of_takes_text {B E : Type} {key : Std.Array U8 32#usize} {row : conn.Conn B E}
    {clock : U64}
    (text : row.state = .Established ∨ row.state = .FinWait1 ∨ row.state = .FinWait2) :
    FreshIsnClock key row clock := by
  rcases text with st | st | st <;> exact FreshIsnClock.of_state_eq st ⟨nofun, nofun⟩

theorem FreshIsnClock.of_closed {B E : Type} {key : Std.Array U8 32#usize} {row : conn.Conn B E}
    {clock : U64} (closed : row.incarnation.state = .Closed) : FreshIsnClock key row clock :=
  FreshIsnClock.of_state (by rw [closed]; exact ⟨nofun, nofun⟩)

theorem FreshIsnClock.of_time_wait {B E : Type} {key : Std.Array U8 32#usize} {row : conn.Conn B E}
    {clock : U64} (waiting : row.incarnation.state = .TimeWait) : FreshIsnClock key row clock :=
  FreshIsnClock.of_state (by rw [waiting]; exact ⟨nofun, nofun⟩)

theorem FreshIsnClock.of_sent {B E : Type} {key : Std.Array U8 32#usize} {row : conn.Conn B E}
    {clock : U64} (sent : row.incarnation.send.max ≠ row.incarnation.send.iss) :
    FreshIsnClock key row clock :=
  FreshIsnClock.of_not_pending fun pending => sent pending.2

/-- Host monotonic clock, owed-ring geometry, and `turn` / `deferred` bounds. -/
structure ClockInv {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (receiveBytes : Usize) (key : Std.Array U8 32#usize)
    (s : Tcp M Bf Rn Rw Ow) (l : List (CallsEv Msg)) : Prop where
  key_eq          : s.key = key
  non_decreasing  : NonDecreasing l
  clock_eq        : s.clock.val = (tcpHostForm receiveBytes key).latest l
  host_time_le    : ∀ e ∈ toHostLog l, ∀ ta, e.time = some ta → ta ≤ s.clock.val
  owed_cap_pos    : 0 < ((owedLaw laws).view s.owed).length
  owed_cap_ok     : ((owedLaw laws).view s.owed).length ≤ Usize.max / 2
  owed_len_le     : s.owed_len.val ≤ ((owedLaw laws).view s.owed).length
  owed_start_lt   : s.owed_start.val < ((owedLaw laws).view s.owed).length
  turn_bound      : ∀ n, mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok n →
                      0 < n.val → s.turn.val < n.val
  deferred_clock  : s.deferred_mask ≠ 0#u8 → s.deferred_at.val ≤ s.clock.val
  row_now_le      : ∀ i row, SlotSome mem s i row → row.now.val ≤ s.clock.val
  row_ecn_hold_clock : ∀ i row, SlotSome mem s i row → EcnHoldClock row s.clock
  row_fresh_isn : ∀ i row, SlotSome mem s i row → FreshIsnClock key row s.clock
  /-- The host clock stays below `FAR`: `step_clock` reads every call at `callTime now`, which
  is below `FAR` (`seq::clock_at`), so the clock never takes the value that reads as no clock. -/
  clock_lt_far : s.clock.val < seq.FAR.val

/-- A TIME-WAIT row deferred at `at_` (`deferred_chosen`, lib.rs) has its 2 MSL
deadline past `at_`, or a FAR deadline that never fires (`tw_at_far` clear): the
row was live when the layer below deferred it, and only a TIME-WAIT restart
(a later deadline) moves the deadline while the row stays deferred. -/
def DeferredTwLive {Bf Rn : Type} (at_ : U64) (row : conn.Conn Bf Rn) : Prop :=
  row.state = .TimeWait →
    at_.val < row.timers.time_wait.val ∨
      (row.timers.time_wait = seq.FAR ∧ row.tw_at_far = false)

/-- Frame: `DeferredTwLive` reads the state, the TIME-WAIT deadline and
`tw_at_far`; a step keeping those (and `deferred_at`) keeps it. -/
theorem DeferredTwLive.frame {Bf Rn : Type} {at_ : U64} {row row' : conn.Conn Bf Rn}
    (h : DeferredTwLive at_ row) (est : row'.state = row.state)
    (etw : row'.timers.time_wait = row.timers.time_wait)
    (efar : row'.tw_at_far = row.tw_at_far) : DeferredTwLive at_ row' := by
  intro htw
  rcases h (est ▸ htw) with h | ⟨h1, h2⟩
  · exact Or.inl (by rw [etw]; exact h)
  · exact Or.inr ⟨etw.trans h1, efar.trans h2⟩

/-- A row out of TIME-WAIT satisfies `DeferredTwLive` vacuously. -/
theorem DeferredTwLive.of_ne {Bf Rn : Type} {at_ : U64} {row : conn.Conn Bf Rn}
    (h : row.state ≠ .TimeWait) : DeferredTwLive at_ row :=
  fun htw => absurd htw h

/-- `cm` with `COLD_DEFERRED` and `COLD_IW` cleared: `COLD_DEFERRED` clear, `COLD_TX` and
`COLD_RX` kept. -/
theorem clear_deferred_iw_bits (cm : U8) :
    ((cm &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW)).val &&& conn.COLD_DEFERRED.val) = 0 ∧
    ((cm &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW)).val &&& conn.COLD_TX.val) =
      (cm.val &&& conn.COLD_TX.val) ∧
    ((cm &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW)).val &&& conn.COLD_RX.val) =
      (cm.val &&& conn.COLD_RX.val) := by
  have hn : (~~~(conn.COLD_DEFERRED ||| conn.COLD_IW) : U8).val = 243 := by
    unfold conn.COLD_DEFERRED conn.COLD_IW; decide
  have hd : conn.COLD_DEFERRED.val = 4 := by unfold conn.COLD_DEFERRED; decide
  have ht : conn.COLD_TX.val = 1 := by unfold conn.COLD_TX; decide
  have hr : conn.COLD_RX.val = 2 := by unfold conn.COLD_RX; decide
  rw [UScalar.val_and, hn, hd, ht, hr, Nat.and_assoc, Nat.and_assoc, Nat.and_assoc]
  refine ⟨?_, ?_, ?_⟩
  · rw [show (243 : Nat) &&& 4 = 0 by decide, Nat.and_zero]
  · rw [show (243 : Nat) &&& 1 = 1 by decide]
  · rw [show (243 : Nat) &&& 2 = 2 by decide]

/-- Clearing `COLD_DEFERRED` and `COLD_IW` keeps `COLD_LIMITED`. -/
theorem clear_deferred_iw_limited (cm : U8) :
    ((cm &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW)).val &&& conn.COLD_LIMITED.val) =
      (cm.val &&& conn.COLD_LIMITED.val) := by
  have hn : (~~~(conn.COLD_DEFERRED ||| conn.COLD_IW) : U8).val = 243 := by
    unfold conn.COLD_DEFERRED conn.COLD_IW; decide
  have hl : conn.COLD_LIMITED.val = 16 := by unfold conn.COLD_LIMITED; decide
  rw [UScalar.val_and, hn, hl, Nat.and_assoc, show (243 : Nat) &&& 16 = 16 by decide]

/-- Clearing `COLD_DEFERRED` and `COLD_IW` twice is clearing them once. -/
theorem clear_deferred_iw_idem (cm : U8) :
    ((cm &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW)) &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW)) =
      (cm &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW)) := by
  apply UScalar.eq_of_val_eq
  simp only [UScalar.val_and, Nat.and_assoc, Nat.and_self]

/-- `DeferredTwLive` of a TIME-WAIT row whose deadline is `min (A + 2 MSL) FAR`
(`tw_at_far` exactly when that sum is FAR) and `at_` lies below `A + 2 MSL`. -/
theorem DeferredTwLive.of_exact {Bf Rn : Type} {at_ : U64} {row : conn.Conn Bf Rn} {A : Nat}
    (hex : row.timers.time_wait.val = min (A + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
      row.tw_at_far = decide (A + 2 * TcpProtoSpec.mslMs = seq.FAR.val))
    (hlt : at_.val < A + 2 * TcpProtoSpec.mslMs) : DeferredTwLive at_ row := by
  intro _
  have hfar : seq.FAR.val = 18446744073709551615 := by unfold seq.FAR; rfl
  have hat : at_.val ≤ 18446744073709551615 := by scalar_tac
  obtain ⟨htw, hflag⟩ := hex
  by_cases hgt : seq.FAR.val < A + 2 * TcpProtoSpec.mslMs
  · right
    rw [Nat.min_eq_right (Nat.le_of_lt hgt)] at htw
    refine ⟨UScalar.eq_of_val_eq htw, ?_⟩
    rw [hflag]; exact decide_eq_false (by omega)
  · left; rw [htw, Nat.min_eq_left (by omega)]; exact hlt

/-- A deferred TIME-WAIT row with deadline `min (A + 2 MSL) FAR` was deferred
below `A + 2 MSL`. -/
theorem DeferredTwLive.lt_anchor {Bf Rn : Type} {at_ : U64} {row : conn.Conn Bf Rn} {A : Nat}
    (h : DeferredTwLive at_ row) (hst : row.state = .TimeWait)
    (hex : row.timers.time_wait.val = min (A + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
      row.tw_at_far = decide (A + 2 * TcpProtoSpec.mslMs = seq.FAR.val)) :
    at_.val < A + 2 * TcpProtoSpec.mslMs := by
  have hfar : seq.FAR.val = 18446744073709551615 := by unfold seq.FAR; rfl
  have hat : at_.val ≤ 18446744073709551615 := by scalar_tac
  obtain ⟨htw, hflag⟩ := hex
  rcases h hst with hlt | ⟨hf, hff⟩
  · rw [htw] at hlt; exact Nat.lt_of_lt_of_le hlt (Nat.min_le_left _ _)
  · rw [hf] at htw
    rw [hff] at hflag
    have hne : A + 2 * TcpProtoSpec.mslMs ≠ seq.FAR.val := of_decide_eq_false hflag.symm
    by_cases hle : A + 2 * TcpProtoSpec.mslMs ≤ seq.FAR.val
    · rw [Nat.min_eq_left hle] at htw; exact absurd htw.symm hne
    · omega

/-- Carry `DeferredTwLive` from the old row `h` to the goal's row: by
definitional equality when the step keeps `deferred_at`, the state, the
TIME-WAIT deadline and `tw_at_far`, otherwise through `DeferredTwLive.frame`
with the step's field equations from the context. -/
macro "deferred_tw " h:term : tactic => `(tactic| first
  | exact $h
  | exact TcpLayerTopInv.DeferredTwLive.frame $h (by first | rfl | assumption)
      (by first | rfl | assumption) (by first | rfl | assumption))

/-- The `hdtw` premise of the one-slot frames (`rel_of_slot_update_log` and the
others): `DeferredTwLive` carried from the old row to the new one, from a premise
in scope or by `deferred_tw`. -/
macro "dtw_step" : tactic => `(tactic| first
  | assumption
  | (intro _ h _ _; deferred_tw h))

/-- `dtw_step` for a frame whose premise names the host's `deferred_at`. -/
macro "dtw_step_at" : tactic => `(tactic| first
  | assumption
  | (intro h _ _; deferred_tw h))

/-- Host-level two-stage pending `<RST>` queues (`self.owed` + per-row
`Reset::Owed`), Form 2 `deferred_mask` (`DEFERRED_ROWS` / `DEFERRED_OWED`), and
asynchronous upward report synchronization (`reports_owed` + `pendingReports`).
NOTE: `s.prepared` is intentionally NOT constrained here (Carbon §3.1 Bug #1). -/
structure HostQueueInv {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (s : Tcp M Bf Rn Rw Ow)
    (l : List (CallsEv Msg)) : Prop where
  owed_match : ∃ ost, owedState l = some ost ∧
    ost.replies.length = s.owed_len.val ∧
    (∀ k, k < s.owed_len.val →
      let cap := ((owedLaw laws).view s.owed).length
      let idx := (s.owed_start.val + k) % cap
      ∃ item entry,
        ((owedLaw laws).view s.owed).val[idx]? = some item ∧
        ost.replies[k]? = some entry ∧
        OwedItemMatches item entry) ∧
    (ost.aborts.map Prod.fst).Nodup ∧
    (∀ nm entry, (nm, entry) ∈ ost.aborts →
      ∃ i row ends seqNo tos hop ts_p ts_v ts_e,
        SlotSome mem s i row ∧ slotRecordId i row = nm ∧
        row.reset = conn.Reset.Owed ends seqNo tos hop ts_p ts_v ts_e ∧
        OwedItemMatches (abortResetOwed ends seqNo tos hop ts_p ts_v ts_e) entry) ∧
    (∀ i row ends seqNo tos hop ts_p ts_v ts_e,
      SlotSome mem s i row →
      row.reset = conn.Reset.Owed ends seqNo tos hop ts_p ts_v ts_e →
      ∃ entry, (slotRecordId i row, entry) ∈ ost.aborts ∧
        OwedItemMatches (abortResetOwed ends seqNo tos hop ts_p ts_v ts_e) entry)
  deferred_rows_sync :
    (∃ i row, SlotSome mem s i row ∧
      row.state ≠ .Closed ∧ (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0) →
    (s.deferred_mask &&& DEFERRED_ROWS) ≠ 0#u8
  deferred_row_logged : ∀ i row, SlotSome mem s i row →
    row.state ≠ .Closed → (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 →
    CallsEv.deferred s.deferred_at.val (slotRecordId i row) ∈ l
  deferred_tw_live : ∀ i row, SlotSome mem s i row →
    row.state ≠ .Closed → (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 →
    DeferredTwLive s.deferred_at row
  deferred_owed_imp :
    (s.deferred_mask &&& DEFERRED_OWED) ≠ 0#u8 → 0 < s.owed_len.val
  deferred_mask_bits :
    (s.deferred_mask &&& ~~~(DEFERRED_ROWS ||| DEFERRED_OWED)) = 0#u8
  deferred_at_far :
    s.deferred_mask = 0#u8 → s.deferred_at = seq.FAR
  reports_owed_sound :
    s.reports_owed = false →
      ∀ i row, SlotSome mem s i row → row.reports.pending = false
  advice_owed_sound :
    s.advice_owed = false →
      ∀ i row, SlotSome mem s i row → row.retrans.negative_advice_owed = false
  pending_reports_match : ∃ prs, pendingReports l = some prs ∧
    prs.Nodup ∧
    (∀ i row, SlotSome mem s i row →
      (row.reports.pending = true ↔ rowPendingReports row ≠ [])) ∧
    (∀ nm r, (nm, r) ∈ prs ↔
      ∃ i row, SlotSome mem s i row ∧ slotRecordId i row = nm ∧ r ∈ rowPendingReports row)

/-! ## Group 1 (`RowsInv`): Per-slot state, SACK scoreboard, FIN, and `HostReads` link -/

/-! ### The loss episode's recovery round (RFC 5681 section 4.3)

RFC 5681 section 4.3: "until all lost segments in the window of data in
question are repaired, the number of segments transmitted in each RTT MUST be
no more than half the number of outstanding segments when the loss was
detected". The native row counts the sends of the current round in
`ep_seg_sent` against `ep_seg_budget`, and ends a round (`ep_round_check`) at
an ACK past the round's last send (`ep_last_seq`), at
a SACK block over it, or, with SACK repair, one smoothed RTT after it. The
log reads the round per send: the round from a send ends at the first
processed ACK after it that `roundEnds` reads, and `RoundSync` bounds the
sends counted since a send whose round is still open. NewReno's partial-ACK
retransmissions (RFC 6582 section 3.2 step 3, "retransmit the first
unacknowledged segment") are not in the count: native sends them whatever
the round has counted. -/

/-- `tr[k]` is a send the native round counts: a stream send with octets
while a loss episode runs. -/
def episodeDataSend (a : Agreed) (tr : List (Entry Msg)) (k : Nat) : Bool :=
  match tr[k]? with
  | some (.sent z _) =>
      streamSend a (proj (tr.take k)) z.seg && decide (0 < z.seg.segLen) &&
        (lossEpisode a (tr.take k)).1.isSome
  | _ => false

/-- A partial-ACK retransmission (RFC 6582 section 3.2 step 3): without SACK,
a send that starts at an outstanding position after an ACK of new data in the
same loss episode. -/
def partialAckResend (a : Agreed) (tr : List (Entry Msg)) (k : Nat) : Bool :=
  match tr[k]? with
  | some (.sent z _) =>
      !sackAgreed (proj (tr.take k)) &&
        outstanding (sndState a (proj (tr.take k))) z.seg.header.seq &&
        (List.range k).any fun j =>
          match tr[j]? with
          | some (.received y _) =>
              acksNew a (proj (tr.take j)) y && (lossEpisode a (tr.take j)).1.isSome &&
                lossEpisodeStart a (tr.take j) == lossEpisodeStart a (tr.take k)
          | _ => false
  | _ => false

/-- The sends from `i` on that the round's budget counts: episode data sends
that are not partial-ACK retransmissions. -/
def roundCount (a : Agreed) (tr : List (Entry Msg)) (i : Nat) : Nat :=
  ((List.range tr.length).filter fun k =>
    decide (i ≤ k) && episodeDataSend a tr k && !partialAckResend a tr k).length

/-- The log's smoothed RTT in ms, at least one (RFC 6298 SRTT; `recoveryRoundBound`
takes `max 1` the same way), one before any sample. -/
def roundTripOf (a : Agreed) (tr : List (Entry Msg)) : Rat :=
  max 1 (((rtoAfter tcpEndpointConfig.rto a tr).estimate.map Prod.fst).getD 0)

/-- The received entry `tr[j]` ends the round from `i`: a processed ACK, and
with SACK any (a SACK block can hold the round's last send, and the round
ends one smoothed RTT after it), or one of new data (the native round ends
at an ACK past its last send, and with SACK repair one smoothed RTT after
it by the estimate this ACK's own sample updates), or one a smoothed RTT
(by the estimate before it) after an episode data send of the round. -/
def roundEnds (a : Agreed) (tr : List (Entry Msg)) (i j : Nat) : Bool :=
  match tr[j]? with
  | some (.received y _) =>
      y.d.action == .process && y.seg.header.flags.ack &&
        (sackAgreed (proj (tr.take j)) || acksNew a (proj (tr.take j)) y ||
          (List.range j).any fun k =>
            decide (i ≤ k) && episodeDataSend a tr k &&
              match tr[k]? with
              | some (.sent z _) =>
                  decide (((z.t : Nat) : Rat) + roundTripOf a (tr.take j) ≤ ((y.t : Nat) : Rat))
              | _ => false)
  | _ => false

/-- No received entry after `i` ends the round from `i`. -/
def RoundOpen (a : Agreed) (tr : List (Entry Msg)) (i : Nat) : Prop :=
  ∀ j, i < j → j < tr.length → roundEnds a tr i j = false

/-- The native round's last send, starting at `seq`, is the log's latest
episode data send. -/
def RoundLast (a : Agreed) (tr : List (Entry Msg)) (seq : Nat) : Prop :=
  ∃ L z n, L < tr.length ∧ tr[L]? = some (.sent z n) ∧ episodeDataSend a tr L = true ∧
    (∀ k, L < k → k < tr.length → episodeDataSend a tr k = false) ∧
    z.seg.header.seq = UInt32.ofNat seq

/-- The episode `ep`'s rounds against the native count `sent` and budget
`budget`: from every send of the episode that still occupies a position in
`[una, max)` and whose round is open, the counted sends are at most both.
The episode is identified by its trace position, not by its record: the
send is in the episode running at the log's end exactly when an episode
runs at every prefix from the send on (a timeout can end an episode and a
later loss reopen one with an identical record). -/
def RoundSync (a : Agreed) (tr : List (Entry Msg)) (ep : LossEpisode)
    (una max sent budget : Nat) : Prop :=
  ∀ i s n, i < tr.length → tr[i]? = some (.sent s n) →
    streamSend a (proj (tr.take i)) s.seg = true →
    (lossEpisode a (tr.take i)).1 = some ep →
    (∀ k, i ≤ k → k ≤ tr.length → (lossEpisode a (tr.take k)).1.isSome = true) →
    (∃ y : Nat, una ≤ y ∧ y < max ∧ occupies s.seg (UInt32.ofNat y) = true) →
    RoundOpen a tr i → roundCount a tr i ≤ sent ∧ roundCount a tr i ≤ budget

/-! #### The round across appended entries -/

section RoundAppend

variable {a : Agreed} {tr es : List (Entry Msg)}

theorem any_range_congr {n : Nat} {p q : Nat → Bool} (h : ∀ k, k < n → p k = q k) :
    (List.range n).any p = (List.range n).any q := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨k, hk, hp⟩; exact ⟨k, hk, by rw [← h k hk]; exact hp⟩
  · rintro ⟨k, hk, hq⟩; exact ⟨k, hk, by rw [h k hk]; exact hq⟩

theorem episodeDataSend_append_lt {k : Nat} (hk : k < tr.length) :
    episodeDataSend a (tr ++ es) k = episodeDataSend a tr k := by
  unfold episodeDataSend
  rw [List.getElem?_append_left hk, List.take_append_of_le_length (Nat.le_of_lt hk)]

theorem partialAckResend_append_lt {k : Nat} (hk : k < tr.length) :
    partialAckResend a (tr ++ es) k = partialAckResend a tr k := by
  unfold partialAckResend
  rw [List.getElem?_append_left hk, List.take_append_of_le_length (Nat.le_of_lt hk)]
  cases tr[k]? with
  | none => rfl
  | some e =>
    cases e <;> try rfl
    dsimp only
    congr 1
    apply any_range_congr
    intro j hjk
    rw [List.getElem?_append_left (Nat.lt_trans hjk hk),
      List.take_append_of_le_length (Nat.le_of_lt (Nat.lt_trans hjk hk))]

theorem episodeDataSend_append_ge (hes : ∀ e ∈ es, ∀ s n, e ≠ .sent s n) {k : Nat}
    (hk : tr.length ≤ k) : episodeDataSend a (tr ++ es) k = false := by
  unfold episodeDataSend
  cases h : (tr ++ es)[k]? with
  | none => rfl
  | some e =>
    rw [List.getElem?_append_right hk] at h
    cases e with
    | sent z n => exact absurd rfl (hes _ (List.mem_of_getElem? h) z n)
    | _ => rfl

theorem roundCount_append (hes : ∀ e ∈ es, ∀ s n, e ≠ .sent s n) (i : Nat) :
    roundCount a (tr ++ es) i = roundCount a tr i := by
  unfold roundCount
  rw [List.length_append, List.range_add, List.filter_append, List.length_append]
  have hz : ((List.range es.length).map (tr.length + ·)).filter (fun k =>
      decide (i ≤ k) && episodeDataSend a (tr ++ es) k && !partialAckResend a (tr ++ es) k) = [] := by
    rw [List.filter_eq_nil_iff]
    intro k hk
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hk
    have hz := episodeDataSend_append_ge (a := a) (tr := tr) (es := es) hes (k := tr.length + j)
      (Nat.le_add_right _ _)
    simp [hz]
  rw [hz, List.length_nil, Nat.add_zero]
  congr 1
  apply List.filter_congr
  intro k hk
  have hk' := List.mem_range.mp hk
  rw [episodeDataSend_append_lt hk', partialAckResend_append_lt hk']

theorem roundEnds_append_lt {i j : Nat} (hj : j < tr.length) :
    roundEnds a (tr ++ es) i j = roundEnds a tr i j := by
  unfold roundEnds
  rw [List.getElem?_append_left hj, List.take_append_of_le_length (Nat.le_of_lt hj)]
  cases tr[j]? with
  | none => rfl
  | some e =>
    cases e <;> try rfl
    dsimp only
    congr 2
    apply any_range_congr
    intro k hkj
    rw [episodeDataSend_append_lt (Nat.lt_trans hkj hj),
      List.getElem?_append_left (Nat.lt_trans hkj hj)]

theorem RoundOpen.of_append {i : Nat} (h : RoundOpen a (tr ++ es) i) : RoundOpen a tr i := by
  intro j hij hj
  rw [← roundEnds_append_lt (es := es) hj]
  exact h j hij (by rw [List.length_append]; omega)

/-- The round's last send across entries with no episode data send. -/
theorem RoundLast.append_quiet {seq : Nat}
    (hq : ∀ k, tr.length ≤ k → episodeDataSend a (tr ++ es) k = false)
    (h : RoundLast a tr seq) : RoundLast a (tr ++ es) seq := by
  obtain ⟨L, z, n, hL, hget, hdata, hlast, hseq⟩ := h
  refine ⟨L, z, n, by rw [List.length_append]; omega, by rw [List.getElem?_append_left hL]; exact hget,
    by rw [episodeDataSend_append_lt hL]; exact hdata, fun k hLk hk => ?_, hseq⟩
  by_cases hkt : k < tr.length
  · rw [episodeDataSend_append_lt hkt]; exact hlast k hLk hkt
  · exact hq k (Nat.le_of_not_lt hkt)

theorem RoundLast.append (hes : ∀ e ∈ es, ∀ s n, e ≠ .sent s n) {seq : Nat}
    (h : RoundLast a tr seq) : RoundLast a (tr ++ es) seq :=
  h.append_quiet fun _ hk => episodeDataSend_append_ge hes hk

theorem RoundLast.of_append (hes : ∀ e ∈ es, ∀ s n, e ≠ .sent s n) {seq : Nat}
    (h : RoundLast a (tr ++ es) seq) : RoundLast a tr seq := by
  obtain ⟨L, z, n, -, hget, hdata, hlast, hseq⟩ := h
  have hLt : L < tr.length := by
    by_contra hn
    rw [List.getElem?_append_right (Nat.le_of_not_lt hn)] at hget
    exact hes _ (List.mem_of_getElem? hget) z n rfl
  rw [List.getElem?_append_left hLt] at hget
  rw [episodeDataSend_append_lt hLt] at hdata
  refine ⟨L, z, n, hLt, hget, hdata, fun k hLk hk => ?_, hseq⟩
  rw [← episodeDataSend_append_lt (es := es) hk]
  exact hlast k hLk (by rw [List.length_append]; omega)

theorem RoundLast.append_iff (hes : ∀ e ∈ es, ∀ s n, e ≠ .sent s n) {seq : Nat} :
    RoundLast a (tr ++ es) seq ↔ RoundLast a tr seq :=
  ⟨RoundLast.of_append hes, RoundLast.append hes⟩

/-- An episode running at every prefix of `tr ++ es` from `i` on runs at every
prefix of `tr` from `i` on. -/
theorem RoundSync.cont_of_append {i : Nat}
    (h : ∀ k, i ≤ k → k ≤ (tr ++ es).length → (lossEpisode a ((tr ++ es).take k)).1.isSome = true) :
    ∀ k, i ≤ k → k ≤ tr.length → (lossEpisode a (tr.take k)).1.isSome = true := by
  intro k hik hk
  have hk' := h k hik (by rw [List.length_append]; omega)
  rwa [List.take_append_of_le_length hk] at hk'

/-- The rounds across entries that send nothing, with SND.UNA not lowered, SND.MAX
not raised, and the count and budget not lowered. -/
theorem RoundSync.append (hes : ∀ e ∈ es, ∀ s n, e ≠ .sent s n) {ep : LossEpisode}
    {una una' max max' sent sent' budget budget' : Nat}
    (h : RoundSync a tr ep una max sent budget) (hu : una ≤ una') (hm : max' ≤ max)
    (hs : sent ≤ sent') (hb : budget ≤ budget') :
    RoundSync a (tr ++ es) ep una' max' sent' budget' := by
  intro i s n hi hget hss hep hcont hocc hopen
  have hit : i < tr.length := by
    by_contra hn
    rw [List.getElem?_append_right (Nat.le_of_not_lt hn)] at hget
    exact hes _ (List.mem_of_getElem? hget) s n rfl
  rw [List.getElem?_append_left hit] at hget
  rw [List.take_append_of_le_length (Nat.le_of_lt hit)] at hss hep
  obtain ⟨y, hy1, hy2, hy3⟩ := hocc
  obtain ⟨c1, c2⟩ := h i s n hit hget hss hep (RoundSync.cont_of_append hcont)
    ⟨y, by omega, by omega, hy3⟩ hopen.of_append
  rw [roundCount_append hes]
  exact ⟨by omega, by omega⟩

/-- The rounds when every round from a send of the old log has ended in the new
one: nothing is open, for any count and budget. -/
theorem RoundSync.ended {tr' : List (Entry Msg)} {ep : LossEpisode}
    {una max sent budget : Nat}
    (hold : ∀ i s n, i < tr'.length → tr'[i]? = some (.sent s n) → i < tr.length ∧
      ∃ j, i < j ∧ j < tr'.length ∧ roundEnds a tr' i j = true) :
    RoundSync a tr' ep una max sent budget := by
  intro i s n hi hget _ _ _ _ hopen
  obtain ⟨-, j, hij, hj, hend⟩ := hold i s n hi hget
  rw [hopen j hij hj] at hend
  cases hend

/-- A processed ACK of new data, or any processed ACK with SACK, appended after
the log ends the round from every earlier position. -/
theorem roundEnds_at_arrival {x : Rx} {m : RecvMore} {rest : List (Entry Msg)} (i : Nat)
    (hact : x.d.action = .process) (hack : x.seg.header.flags.ack = true)
    (hend : sackAgreed (proj tr) = true ∨ acksNew a (proj tr) x = true) :
    roundEnds a (tr ++ Entry.received x m :: rest) i tr.length = true := by
  unfold roundEnds
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
    List.take_left' rfl]
  simp only [hact, hack, beq_self_eq_true, Bool.true_and]
  rcases hend with h | h <;> simp [h]

/-- The round conjuncts of `cong_sync`'s episode part across entries that send
nothing, with the count and the round's last send kept, SND.UNA not lowered,
SND.MAX kept and the budget not lowered. -/
theorem round_part_append (hes : ∀ e ∈ es, ∀ s n, e ≠ .sent s n) {ep : LossEpisode}
    {una una' max max' sent sent' budget budget' lastSeq : Nat}
    (h1 : sent > 0 → lastSeq < max ∧ RoundLast a tr lastSeq)
    (h2 : RoundSync a tr ep una max sent budget)
    (hu : una ≤ una') (hm : max' = max) (hs : sent' = sent) (hb : budget ≤ budget') :
    (sent' > 0 → lastSeq < max' ∧ RoundLast a (tr ++ es) lastSeq) ∧
      RoundSync a (tr ++ es) ep una' max' sent' budget' := by
  subst hm hs
  exact ⟨fun hpos => ⟨(h1 hpos).1, (h1 hpos).2.append hes⟩,
    h2.append hes hu (Nat.le_refl _) (Nat.le_refl _) hb⟩

/-- The round conjuncts after a processed ACK of new data, or any processed ACK
with SACK: every round from the old log ends at it, and the count either is
kept or ends the round (zero). -/
theorem round_part_at_arrival {x : Rx} {m : RecvMore} {rest : List (Entry Msg)}
    (hrest : ∀ e ∈ rest, ∀ s n, e ≠ .sent s n) {ep : LossEpisode}
    {una' max max' sent sent' budget' lastSeq : Nat}
    (hact : x.d.action = .process) (hack : x.seg.header.flags.ack = true)
    (hend : sackAgreed (proj tr) = true ∨ acksNew a (proj tr) x = true)
    (h1 : sent > 0 → lastSeq < max ∧ RoundLast a tr lastSeq)
    (hm : max' = max) (hs : sent' = sent ∨ sent' = 0) :
    (sent' > 0 → lastSeq < max' ∧ RoundLast a (tr ++ Entry.received x m :: rest) lastSeq) ∧
      RoundSync a (tr ++ Entry.received x m :: rest) ep una' max' sent' budget' := by
  have hes : ∀ e ∈ Entry.received x m :: rest, ∀ s n, e ≠ .sent s n := by
    intro e he s n
    rcases List.mem_cons.mp he with rfl | he
    · intro h; cases h
    · exact hrest e he s n
  subst hm
  refine ⟨fun hpos => ?_, RoundSync.ended (tr := tr) fun i s n hi hget => ?_⟩
  · have hpos' : sent > 0 := by rcases hs with hs | hs <;> omega
    exact ⟨(h1 hpos').1, (h1 hpos').2.append hes⟩
  · have hit : i < tr.length := by
      by_contra hn
      rw [List.getElem?_append_right (Nat.le_of_not_lt hn)] at hget
      exact hes _ (List.mem_of_getElem? hget) s n rfl
    exact ⟨hit, tr.length, hit, by simp, roundEnds_at_arrival i hact hack hend⟩

end RoundAppend

/-- The lifted sequence positions for the previous loss window. Its end is
within 2^31 of SND.UNA: it is SND.MAX, or one loss flight past SND.MAX at a
timeout, and both spans are bounded by the peer window. Outside a loss
episode SND.UNA is below its end; inside one a partial ACK can carry SND.UNA
past it while the log and the row both keep the window (RFC 6582 section 3.2
step 3 clears nothing). -/
def rowPreviousLoss {Bf Rn : Type} (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
  match (lossEpisode inc.agreed (entries inc.log)).2 with
   | none => row.send_cold.prev_loss_end = 0#u64
   | some w =>
       row.send_cold.prev_loss_end ≠ 0#u64 ∧
       UInt32.ofNat row.send_cold.prev_loss_start.val = w.start ∧
       UInt32.ofNat row.send_cold.prev_loss_end.val = w.windowEnd ∧
       row.send_cold.prev_loss_start.val < row.send_cold.prev_loss_end.val ∧
       ((lossEpisode inc.agreed (entries inc.log)).1 = none →
         row.send.una.val < row.send_cold.prev_loss_end.val) ∧
       row.send_cold.prev_loss_end.val - row.send_cold.prev_loss_start.val < 2147483648 ∧
       row.send_cold.prev_loss_start.val - row.send.una.val < 2147483648 ∧
       row.send_cold.prev_loss_end.val - row.send.una.val < 2147483648

/-- A position that stayed outstanding from send `i` to the end of a log
stayed outstanding to the end of each prefix of it. -/
theorem stay_of_prefix {a : Agreed} {tr tr' : List (Entry Msg)} {i : Nat} {y : UInt32}
    (hpre : tr <+: tr')
    (h : ∀ k, i < k → k ≤ tr'.length → outstanding (sndState a (proj (tr'.take k))) y = true) :
    ∀ k, i < k → k ≤ tr.length → outstanding (sndState a (proj (tr.take k))) y = true := by
  intro k hik hk
  obtain ⟨es, rfl⟩ := hpre
  have h' := h k hik (by rw [List.length_append]; omega)
  rwa [List.take_append_of_le_length hk] at h'

/-- The congestion avoidance budget over outstanding segments: a logged send
counts for position `y` only while `y` stayed outstanding from that send to
now (a 32-bit position sent 2^32 octets ago names a different octet). -/
def rowAvoidanceHistory {Bf Rn : Type} (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
    let tr := entries inc.log
    ∀ i s n, i < tr.length → tr[i]? = some (.sent s n) →
      streamSend inc.agreed (proj (tr.take i)) s.seg = true →
      ∀ y : Nat, row.send.una.val ≤ y → y < row.send.max.val →
        occupies s.seg (UInt32.ofNat y) = true →
        (∀ k, i < k → k ≤ tr.length →
          outstanding (sndState inc.agreed (proj (tr.take k))) (UInt32.ofNat y) = true) →
        let caSum := (((List.range tr.length).filter (fun k => i < k ∧ k ≤ tr.length - 1)).map
          fun k => match tr[k]?, congestionNow (tr.take k) with
            | some (.congestion _ c), some pc =>
              if cubicOn (tr.take k) = false ∧ pc.ssthresh ≤ pc.cwnd ∧
                 caGrowth inc.agreed (tr.take k) = true
              then c.cwnd - pc.cwnd else 0
            | _, _ => 0).sum
        (row.congestion.round_end.val ≤ y → caSum = 0) ∧
        (y < row.congestion.round_end.val → caSum ≤ maxSmssInRange tr i (tr.length - 1))

/-- The growth budget after a repair (RFC 5681 section 4.3: after the repair,
congestion avoidance), over outstanding segments sent after it: while no loss,
timeout or restart after idle follows the repair and no record after its
reaction burst lowers cwnd, ssthresh is at most cwnd outside TIME-WAIT, and the cwnd growth recorded since a later
send is zero at or past `round_end` and at most the largest SMSS since the
send before it. -/
def rowRepairHistory {Bf Rn : Type} (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
  let tr := entries inc.log
  ∀ i x0 m0, i < tr.length → tr[i]? = some (.received x0 m0) →
    repairs inc.agreed (tr.take i) x0 = true →
    (∀ k, i < k → k < tr.length → ∀ e', tr[k]? = some e' →
      (match e' with
       | .lossDetected _ _ | .timerExpired _ | .idleRestart _ _ => False
       | .congestion _ c' =>
           reactionEnd tr i ≤ k →
           ∀ pc', congestionNow (tr.take k) = some pc' → pc'.cwnd ≤ c'.cwnd
       | _ => True)) →
    (row.state ≠ .TimeWait → row.congestion.ssthresh.val ≤ row.congestion.cwnd.val) ∧
    ∀ i' s n, i < i' → i' < tr.length → tr[i']? = some (.sent s n) →
      streamSend inc.agreed (proj (tr.take i')) s.seg = true →
      ∀ y : Nat, row.send.una.val ≤ y → y < row.send.max.val →
        occupies s.seg (UInt32.ofNat y) = true →
        (∀ k, i' < k → k ≤ tr.length →
          outstanding (sndState inc.agreed (proj (tr.take k))) (UInt32.ofNat y) = true) →
        let gSum := (((List.range tr.length).filter (fun k => i' < k ∧ k ≤ tr.length - 1)).map
          fun k => match tr[k]?, congestionNow (tr.take k) with
            | some (.congestion _ c), some pc =>
              if cubicOn (tr.take k) = false then c.cwnd - pc.cwnd else 0
            | _, _ => 0).sum
        (row.congestion.round_end.val ≤ y → gSum = 0) ∧
        (y < row.congestion.round_end.val → gSum ≤ maxSmssInRange tr i' (tr.length - 1))

/-- The row invariant and the frame read the same congestion history. -/
def rowCongestionHistory {Bf Rn : Type} (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
  rowPreviousLoss row inc ∧ rowAvoidanceHistory row inc ∧ rowRepairHistory row inc

/-! ### `rowRepairHistory` across appended entries that grow nothing -/

theorem repairHist_reactionEnd_append {M : Type} (tr es : List (Entry M)) (i : Nat)
    (h : reactionEnd tr i < tr.length) : reactionEnd (tr ++ es) i = reactionEnd tr i := by
  unfold reactionEnd at h ⊢
  dsimp only at h ⊢
  have hlen : ((tr.drop (i + 1)).takeWhile Entry.isReaction).length < (tr.drop (i + 1)).length := by
    rw [List.length_drop]; omega
  rw [List.drop_append_of_le_length (by omega), List.takeWhile_append]
  split
  · rename_i heq; exact absurd heq (Nat.ne_of_lt hlen)
  · rfl

/-- Sums over the entries after `i'` of a log with entries appended: the old
terms agree and the appended ones are zero. -/
theorem repairHist_sum_append (L E i' : Nat) (F G : Nat → Nat)
    (hFG : ∀ k < L, F k = G k) (hz : ∀ k, L ≤ k → k < L + E → F k = 0) :
    (((List.range (L + E)).filter (fun k => decide (i' < k ∧ k ≤ L + E - 1))).map F).sum =
      (((List.range L).filter (fun k => decide (i' < k ∧ k ≤ L - 1))).map G).sum := by
  have e1 : (List.range (L + E)).filter (fun k => decide (i' < k ∧ k ≤ L + E - 1)) =
      (List.range (L + E)).filter (fun k => decide (i' < k)) := by
    apply List.filter_congr; intro k hk; rw [List.mem_range] at hk
    simp only [decide_eq_decide]; omega
  have e2 : (List.range L).filter (fun k => decide (i' < k ∧ k ≤ L - 1)) =
      (List.range L).filter (fun k => decide (i' < k)) := by
    apply List.filter_congr; intro k hk; rw [List.mem_range] at hk
    simp only [decide_eq_decide]; omega
  rw [e1, e2]
  have hL : (((List.range L).filter (fun k => decide (i' < k))).map F).sum =
      (((List.range L).filter (fun k => decide (i' < k))).map G).sum := by
    congr 1
    apply List.map_congr_left
    intro k hk
    exact hFG k (List.mem_range.mp (List.mem_filter.mp hk).1)
  rw [← hL]
  clear hL e1 e2
  induction E with
  | zero => rfl
  | succ E ih =>
    rw [show L + (E + 1) = (L + E) + 1 by omega, List.range_succ, List.filter_append,
      List.map_append, List.sum_append, ih (fun k h1 h2 => hz k h1 (by omega))]
    have h0 : (([L + E].filter (fun k => decide (i' < k))).map F).sum = 0 := by
      by_cases hc : i' < L + E
      · rw [List.filter_cons_of_pos (by simpa using hc), List.filter_nil, List.map_singleton,
          List.sum_singleton]
        exact hz (L + E) (by omega) (by omega)
      · rw [List.filter_cons_of_neg (by simpa using hc), List.filter_nil]; rfl
    rw [h0, Nat.add_zero]

theorem repairHist_foldl_max_ge (l : List Nat) (a : Nat) : a ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => exact Nat.le_refl _
  | cons y l ih => exact Nat.le_trans (Nat.le_max_left a y) (ih (max a y))

theorem repairHist_foldl_max_range_add (n m : Nat) (P Q : Nat → Bool) (F G : Nat → Option Nat)
    (hPQ : ∀ k < n, P k = Q k) (hFG : ∀ k < n, F k = G k) :
    (((List.range n).filter Q).filterMap G).foldl max 0 ≤
      (((List.range (n + m)).filter P).filterMap F).foldl max 0 := by
  rw [List.range_add, List.filter_append, List.filterMap_append, List.foldl_append]
  have h1 : ((List.range n).filter P).filterMap F = ((List.range n).filter Q).filterMap G := by
    rw [List.filter_congr (fun k hk => hPQ k (List.mem_range.mp hk))]
    apply List.filterMap_congr
    intro k hk
    exact hFG k (List.mem_range.mp (List.mem_filter.mp hk).1)
  rw [h1]
  exact repairHist_foldl_max_ge _ _

theorem repairHist_maxSmss_append {M : Type} (tr es : List (Entry M)) (i : Nat) :
    maxSmssInRange tr i (tr.length - 1) ≤
      maxSmssInRange (tr ++ es) i ((tr ++ es).length - 1) := by
  unfold maxSmssInRange
  rw [List.length_append]
  exact repairHist_foldl_max_range_add tr.length es.length _ _ _ _
    (fun k hk => by simp only [decide_eq_decide]; omega)
    (fun k hk => by rw [List.getElem?_append_left hk])


/-- After a timer expiry with no receive after it, no repair before it has an
expiry-free tail, so `rowRepairHistory` holds of any row. -/
theorem rowRepairHistory_after_timer {Bf Rn : Type} {c : conn.Conn Bf Rn} {inc : Inc Msg}
    (tr es : List (Entry Msg)) (t : Nat)
    (hlog : entries inc.log = tr ++ Entry.timerExpired t :: es)
    (hes : ∀ e ∈ es, ∀ x m, e ≠ .received x m) :
    rowRepairHistory c inc := by
  unfold rowRepairHistory
  dsimp only
  rw [hlog]
  intro i x0 m0 hi hget _ hprem
  have hiL : i < tr.length := by
    by_contra hge
    rcases Nat.lt_or_ge tr.length i with hlt | hle
    · obtain ⟨j, rfl⟩ : ∃ j, i = tr.length + 1 + j := ⟨i - tr.length - 1, by omega⟩
      rw [List.getElem?_append_right (by omega),
        show tr.length + 1 + j - tr.length = j + 1 by omega, List.getElem?_cons_succ] at hget
      exact absurd rfl (hes _ (List.mem_of_getElem? hget) x0 m0)
    · rw [show i = tr.length by omega, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem?_cons_zero] at hget
      cases hget
  exact (hprem tr.length hiL (by simp) (.timerExpired t)
    (by rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl)).elim


/-- A log entry that ends the premise of `rowRepairHistory` for every repair
before it: a loss detection or a timer expiry. -/
theorem rowRepairHistory_of_kill {Bf Rn : Type} {c : conn.Conn Bf Rn} {inc : Inc Msg}
    (k : Nat) (e : Entry Msg) (hk : (entries inc.log)[k]? = some e)
    (hkill : (∃ t y, e = .lossDetected t y) ∨ ∃ t, e = .timerExpired t)
    (hnorep : ∀ i x m, k < i → (entries inc.log)[i]? = some (.received x m) →
      repairs inc.agreed ((entries inc.log).take i) x = false) :
    rowRepairHistory c inc := by
  unfold rowRepairHistory
  dsimp only
  intro i x0 m0 hi hget hrep hprem
  rcases Nat.lt_trichotomy i k with hlt | heq | hgt
  · have hkL : k < (entries inc.log).length := by
      by_contra h; rw [List.getElem?_eq_none (by omega)] at hk; cases hk
    rcases hkill with ⟨t, y, rfl⟩ | ⟨t, rfl⟩
    · exact (hprem k hlt hkL _ hk).elim
    · exact (hprem k hlt hkL _ hk).elim
  · subst heq; rw [hget] at hk
    rcases hkill with ⟨t, y, rfl⟩ | ⟨t, rfl⟩ <;> cases hk
  · rw [hnorep i x0 m0 hgt hget] at hrep; cases hrep

theorem lossEpisode_snoc_step (a : Agreed) (tr : List (Entry Msg)) (e : Entry Msg)
    (h : (lossEpisode a tr).1 = none) (he : ∀ t y, e ≠ .lossDetected t y) :
    (lossEpisode a (tr ++ [e])).1 = none := by
  unfold lossEpisode at h ⊢
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  generalize List.foldl _ (none, none) (prefixes tr) = acc at h ⊢
  obtain ⟨a1, a2⟩ := acc
  dsimp only at h
  subst h
  cases e with
  | lossDetected t y => exact absurd rfl (he t y)
  | sent x m =>
    dsimp only
    cases a2 with
    | none => rfl
    | some w =>
      dsimp only
      split
      · split <;> rfl
      · rfl
  | received x m =>
    dsimp only
    cases a2 with
    | none => rfl
    | some w => dsimp only; split <;> rfl
  | timerExpired t => rfl
  | _ => rfl

theorem lossEpisode_none_append (a : Agreed) (L rest : List (Entry Msg))
    (h : (lossEpisode a L).1 = none) (hrest : ∀ e ∈ rest, ∀ t y, e ≠ .lossDetected t y) :
    (lossEpisode a (L ++ rest)).1 = none := by
  induction rest using List.reverseRecOn with
  | nil => rw [List.append_nil]; exact h
  | append_singleton rs e ih =>
    rw [← List.append_assoc]
    exact lossEpisode_snoc_step a _ e (ih (fun e' he' => hrest e' (List.mem_append_left _ he')))
      (hrest e (List.mem_append_right _ (List.mem_singleton_self e)))

/-- After a repairing receive no loss episode runs. -/
theorem lossEpisode_after_repair (a : Agreed) (tr : List (Entry Msg)) (x : Rx) (m : RecvMore)
    (hrep : repairs a tr x = true) : (lossEpisode a (tr ++ [.received x m])).1 = none := by
  unfold repairs at hrep
  unfold lossEpisode at hrep ⊢
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  generalize List.foldl _ (none, none) (prefixes tr) = acc at hrep ⊢
  obtain ⟨a1, a2⟩ := acc
  cases a1 with
  | none => cases hrep
  | some ep =>
    dsimp only at hrep ⊢
    have hp : proj (tr ++ [Entry.received x m]) = proj tr ++ [.received x] := by
      unfold proj; rw [List.filterMap_append]; rfl
    rw [hp, hrep]
    simp only [↓reduceIte]
    split <;> rfl

/-- In a log with a loss episode running, every repairing receive is followed
by a loss detection. -/
theorem lossDetected_after_repair (a : Agreed) (tr : List (Entry Msg)) (i : Nat) (x : Rx)
    (m : RecvMore) (hi : tr[i]? = some (.received x m)) (hrep : repairs a (tr.take i) x = true)
    (hep : (lossEpisode a tr).1.isSome = true) :
    ∃ k t y, i < k ∧ tr[k]? = some (.lossDetected t y) := by
  have hiL : i < tr.length := by
    by_contra h; rw [List.getElem?_eq_none (by omega)] at hi; cases hi
  obtain ⟨_, hti⟩ := List.getElem?_eq_some_iff.mp hi
  have hsplit : tr = (tr.take i ++ [.received x m]) ++ tr.drop (i + 1) := by
    conv_lhs => rw [← List.take_append_drop i tr, List.drop_eq_getElem_cons hiL, hti]
    simp
  by_contra hno
  have hrest : ∀ e ∈ tr.drop (i + 1), ∀ t y, e ≠ .lossDetected t y := by
    intro e he t y hey
    subst hey
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp he
    rw [List.getElem?_drop] at hj
    exact hno ⟨i + 1 + j, t, y, by omega, hj⟩
  have hnone := lossEpisode_none_append a _ _ (lossEpisode_after_repair a _ x m hrep) hrest
  rw [hsplit, hnone] at hep
  cases hep

/-- While a loss episode runs, every repair in the log is followed by a loss
detection, so `rowRepairHistory` holds of any row after entries that make no
repair. -/
theorem rowRepairHistory_in_episode {Bf Rn : Type} {c' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (es : List (Entry Msg))
    (hlog : entries inc'.log = entries inc.log ++ es) (hag : inc'.agreed = inc.agreed)
    (hep : (lossEpisode inc.agreed (entries inc.log)).1.isSome = true)
    (hnoRepair : ∀ j x m, es[j]? = some (.received x m) →
      repairs inc.agreed ((entries inc.log ++ es).take ((entries inc.log).length + j)) x = false) :
    rowRepairHistory c' inc' := by
  unfold rowRepairHistory
  dsimp only
  rw [hlog, hag]
  set tr := entries inc.log with htr
  intro i x0 m0 hi hget hrep hprem
  have hiL : i < tr.length := by
    by_contra hge
    obtain ⟨j, rfl⟩ : ∃ j, i = tr.length + j := ⟨i - tr.length, by omega⟩
    rw [List.getElem?_append_right (by omega), show tr.length + j - tr.length = j by omega] at hget
    rw [hnoRepair j x0 m0 hget] at hrep
    cases hrep
  rw [List.getElem?_append_left hiL] at hget
  rw [List.take_append_of_le_length (Nat.le_of_lt hiL)] at hrep
  obtain ⟨k, t, y, hik, hk⟩ := lossDetected_after_repair inc.agreed tr i x0 m0 hget hrep hep
  have hkL : k < tr.length := by
    by_contra h; rw [List.getElem?_eq_none (by omega)] at hk; cases hk
  exact (hprem k hik (by rw [List.length_append]; omega) (.lossDetected t y)
    (by rw [List.getElem?_append_left hkL]; exact hk)).elim

theorem repairHist_takeWhile_le {α : Type} (p : α → Bool) (l : List α) (k : Nat) (e : α)
    (h : l[k]? = some e) (hp : p e = false) : (l.takeWhile p).length ≤ k := by
  induction l generalizing k with
  | nil => cases h
  | cons a l ih =>
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp [List.takeWhile_cons, hp]
    | succ k =>
      simp only [List.getElem?_cons_succ] at h
      rw [List.takeWhile_cons]
      split
      · simp only [List.length_cons]; exact Nat.succ_le_succ (ih k h)
      · simp

/-- A record after the old log that lowers cwnd ends the premise of
`rowRepairHistory` for every repair in the old log (the receive or ICMP entry
before it is not a reaction), so `rowRepairHistory` holds of any row after
entries that make no repair. -/
theorem rowRepairHistory_of_cut {Bf Rn : Type} {c' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (es : List (Entry Msg))
    (hlog : entries inc'.log = entries inc.log ++ es) (hag : inc'.agreed = inc.agreed)
    (e0 : Entry Msg) (he0 : es[0]? = some e0) (hr0 : e0.isReaction = false)
    (j : Nat) (t : Nat) (cv pc : CongestionVars) (hj : es[j]? = some (.congestion t cv))
    (hpc : congestionNow ((entries inc.log ++ es).take ((entries inc.log).length + j)) = some pc)
    (hlt : cv.cwnd < pc.cwnd)
    (hnoRepair : ∀ j x m, es[j]? = some (.received x m) →
      repairs inc.agreed ((entries inc.log ++ es).take ((entries inc.log).length + j)) x = false) :
    rowRepairHistory c' inc' := by
  unfold rowRepairHistory
  dsimp only
  rw [hlog, hag]
  set tr := entries inc.log with htr
  intro i x0 m0 hi hget hrep hprem
  have hiL : i < tr.length := by
    by_contra hge
    obtain ⟨j, rfl⟩ : ∃ j, i = tr.length + j := ⟨i - tr.length, by omega⟩
    rw [List.getElem?_append_right (by omega), show tr.length + j - tr.length = j by omega] at hget
    rw [hnoRepair j x0 m0 hget] at hrep
    cases hrep
  have hjL : j < es.length := by
    by_contra h; rw [List.getElem?_eq_none (by omega)] at hj; cases hj
  have hre : reactionEnd (tr ++ es) i ≤ tr.length := by
    unfold reactionEnd
    dsimp only
    have hget0 : ((tr ++ es).drop (i + 1))[tr.length - (i + 1)]? = some e0 := by
      rw [List.getElem?_drop, show i + 1 + (tr.length - (i + 1)) = tr.length by omega,
        List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      exact he0
    have := repairHist_takeWhile_le Entry.isReaction _ _ _ hget0 hr0
    omega
  have h := hprem (tr.length + j) (by omega) (by rw [List.length_append]; omega)
    (.congestion t cv)
    (by rw [List.getElem?_append_right (by omega), show tr.length + j - tr.length = j by omega]
        exact hj)
  have := h (by omega) pc hpc
  omega

/-- `rowRepairHistory` across entries appended after the old log that make no
repair and record no cwnd growth, with ssthresh not raised, cwnd not lowered, `round_end` kept or moved to SND.MAX,
SND.UNA not lowered, SND.MAX not raised, and TIME-WAIT not left. -/
theorem rowRepairHistory_append {Bf Rn : Type} {c c' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (es : List (Entry Msg)) (hold : rowRepairHistory c inc)
    (hlog : entries inc'.log = entries inc.log ++ es) (hag : inc'.agreed = inc.agreed)
    (hss : c'.congestion.ssthresh.val ≤ c.congestion.ssthresh.val)
    (hcw : c.congestion.cwnd.val ≤ c'.congestion.cwnd.val)
    (hre : c'.congestion.round_end.val = c.congestion.round_end.val ∨
      c'.congestion.round_end.val = c.send.max.val)
    (huna : c.send.una.val ≤ c'.send.una.val) (hmax : c'.send.max.val ≤ c.send.max.val)
    (hst : c'.state ≠ .TimeWait → c.state ≠ .TimeWait)
    (hnoRepair : ∀ j x m, es[j]? = some (.received x m) →
      repairs inc.agreed ((entries inc.log ++ es).take ((entries inc.log).length + j)) x = false)
    (hnoGrow : ∀ j t cv pc, es[j]? = some (.congestion t cv) →
      congestionNow ((entries inc.log ++ es).take ((entries inc.log).length + j)) = some pc →
      cv.cwnd ≤ pc.cwnd) :
    rowRepairHistory c' inc' := by
  unfold rowRepairHistory at hold ⊢
  dsimp only at hold ⊢
  rw [hlog, hag]
  set tr := entries inc.log with htr
  intro i x0 m0 hi hget hrep hprem
  -- the repair is one of the old log's receives
  have hiL : i < tr.length := by
    by_contra hge
    obtain ⟨j, rfl⟩ : ∃ j, i = tr.length + j := ⟨i - tr.length, by omega⟩
    rw [List.getElem?_append_right (by omega), show tr.length + j - tr.length = j by omega] at hget
    rw [hnoRepair j x0 m0 hget] at hrep
    cases hrep
  have hget' : tr[i]? = some (.received x0 m0) := by
    rw [List.getElem?_append_left hiL] at hget; exact hget
  have hrep' : repairs inc.agreed (tr.take i) x0 = true := by
    rw [List.take_append_of_le_length (Nat.le_of_lt hiL)] at hrep; exact hrep
  have hprem' : ∀ k, i < k → k < tr.length → ∀ e', tr[k]? = some e' →
      (match e' with
       | .lossDetected _ _ | .timerExpired _ | .idleRestart _ _ => False
       | .congestion _ c' =>
           reactionEnd tr i ≤ k →
           ∀ pc', congestionNow (tr.take k) = some pc' → pc'.cwnd ≤ c'.cwnd
       | _ => True) := by
    intro k hk1 hk2 e' he
    have h := hprem k hk1 (by rw [List.length_append]; omega) e'
      (by rw [List.getElem?_append_left hk2]; exact he)
    cases e' <;> try exact h
    intro hre' pc' hpc'
    exact h (by rw [repairHist_reactionEnd_append _ _ _ (by omega)]; exact hre') pc'
      (by rw [List.take_append_of_le_length (by omega)]; exact hpc')
  obtain ⟨hssOld, hsum⟩ := hold i x0 m0 hiL hget' hrep' hprem'
  refine ⟨fun h => by have := hssOld (hst h); omega, ?_⟩
  intro i' s n hii' hi' hget2 hstream y hy1 hy2 hocc hstay
  -- the appended terms are zero
  have hz : ∀ k, tr.length ≤ k → k < tr.length + es.length →
      (match (tr ++ es)[k]?, congestionNow ((tr ++ es).take k) with
        | some (.congestion _ c), some pc =>
          if cubicOn ((tr ++ es).take k) = false then c.cwnd - pc.cwnd else 0
        | _, _ => 0) = 0 := by
    intro k hk1 hk2
    obtain ⟨j, rfl⟩ : ∃ j, k = tr.length + j := ⟨k - tr.length, by omega⟩
    rw [List.getElem?_append_right (by omega), show tr.length + j - tr.length = j by omega]
    cases hj : es[j]? with
    | none => rfl
    | some e =>
      cases e with
      | congestion t cv =>
        cases hpc : congestionNow ((tr ++ es).take (tr.length + j)) with
        | none => rfl
        | some pc =>
          dsimp only
          rw [Nat.sub_eq_zero_of_le (hnoGrow j t cv pc hj hpc)]
          split <;> rfl
      | _ => rfl
  have hlenA : (tr ++ es).length = tr.length + es.length := List.length_append
  by_cases hi'L : i' < tr.length
  · have hget2' : tr[i']? = some (.sent s n) := by
      rw [List.getElem?_append_left hi'L] at hget2; exact hget2
    have hstream' : streamSend inc.agreed (proj (tr.take i')) s.seg = true := by
      rw [List.take_append_of_le_length (Nat.le_of_lt hi'L)] at hstream; exact hstream
    obtain ⟨o1, o2⟩ := hsum i' s n hii' hi'L hget2' hstream' y (by omega) (by omega) hocc (stay_of_prefix (by simp) hstay)
    have heq := repairHist_sum_append tr.length es.length i' _ _
      (fun k hk => by
        show (match (tr ++ es)[k]?, congestionNow ((tr ++ es).take k) with
          | some (.congestion _ c), some pc =>
            if cubicOn ((tr ++ es).take k) = false then c.cwnd - pc.cwnd else 0
          | _, _ => 0) = (match tr[k]?, congestionNow (tr.take k) with
          | some (.congestion _ c), some pc =>
            if cubicOn (tr.take k) = false then c.cwnd - pc.cwnd else 0
          | _, _ => 0)
        rw [List.getElem?_append_left hk, List.take_append_of_le_length (Nat.le_of_lt hk)])
      hz
    have hM := repairHist_maxSmss_append tr es i'
    rw [hlenA] at hM
    rw [hlenA, heq]
    rcases hre with hre | hre
    · rw [hre]
      exact ⟨o1, fun h => Nat.le_trans (o2 h) hM⟩
    · rw [hre]
      refine ⟨fun h => absurd h (by omega), fun _ => ?_⟩
      by_cases hr : c.congestion.round_end.val ≤ y
      · rw [o1 hr]; exact Nat.zero_le _
      · exact Nat.le_trans (o2 (by omega)) hM
  · rw [hlenA, repairHist_sum_append tr.length es.length i' _ _ (fun _ _ => rfl) hz]
    have hnil : (List.range tr.length).filter (fun k => decide (i' < k ∧ k ≤ tr.length - 1)) = [] :=
      List.filter_eq_nil_iff.mpr (fun k hk => by
        rw [List.mem_range] at hk; simp only [decide_eq_true_eq]; omega)
    rw [hnil]
    exact ⟨fun _ => rfl, fun _ => Nat.zero_le _⟩


/-- The queued FIN position before peer FIN completion. A marker outside
the receive window or left over after completion does not describe queued data. -/
def keptPeerFin {Bf Rn : Type} (row : conn.Conn Bf Rn) : Option UInt32 :=
  if row.recv.fin = false ∧ row.recv.next.val ≤ row.recv_cold.early_fin.val ∧
      row.recv_cold.early_fin.val < row.recv.edge.val then
    some (UInt32.ofNat row.recv_cold.early_fin.val)
  else none

/-- Octet `y` belongs to the segment that triggered the next ACK (`sackTrigger`) and that
segment did not advance the Acknowledgment Number: `SackState.newest` of RFC 2018 sections 4
and 8 for the log `tr`. -/
def newestOctet (a : TcpProtoSpec.Agreed) (tr : List TcpProtoSpec.Event) (y : UInt32) : Bool :=
  match TcpProtoSpec.sackTrigger a tr with
  | some t => !t.advancedAck && TcpProtoSpec.inRange32 t.firstSeq t.len y
  | none => false

/-- The run at `early_last` holds every octet of the newest segment at or past RCV.NXT that did
not advance the Acknowledgment Number (`newestOctet`): `hold_early` names the run it adds or
merges the segment into (RFC 2018 section 4, the first SACK block). -/
def EarlyLastNewest {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    (lwE : PoolProofs.Lawful eR eM) (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
  HasFourTuple row.state → 0 < row.early.len.val →
    ∀ y, newestOctet inc.agreed inc.proto y = true →
      TcpProtoSpec.le32 (UInt32.ofNat row.recv.next.val) y = true →
      row.recv_cold.early_last.val < row.early.len.val ∧
      ∃ r ∈ (lwE.view row.early.rows).val[row.recv_cold.early_last.val]?,
        ∃ p, r.start.val ≤ p ∧ p < r.«end».val ∧ y = UInt32.ofNat p

theorem keptPeerFin_none_iff {Bf Rn : Type} (row : conn.Conn Bf Rn) :
    keptPeerFin row = none ↔
      ¬ (row.recv.fin = false ∧ row.recv.next.val ≤ row.recv_cold.early_fin.val ∧
        row.recv_cold.early_fin.val < row.recv.edge.val) := by
  unfold keptPeerFin
  split <;> simp_all

theorem keptPeerFin_fresh {Bf Rn : Type} (row : conn.Conn Bf Rn)
    (marker : row.recv_cold.early_fin = seq.FAR) : keptPeerFin row = none := by
  rw [keptPeerFin_none_iff]
  rintro ⟨_, _, inside⟩
  rw [marker] at inside
  have far : seq.FAR.val = 2 ^ 64 - 1 := by unfold seq.FAR; rfl
  have edge : row.recv.edge.val < 2 ^ 64 := row.recv.edge.hBounds
  omega

/-- Entries without a successful SET call keep the future Timestamps offer and
the challenge ACK limit and interval. -/
theorem settingsReads_append_noSettings {M : Type} (a a' : Agreed) (r r' : Bool)
    (tr es : List (Entry M)) (h : ∀ e ∈ es, e.setting = false) :
    tsOfferSetting a' (tr ++ es) r' = tsOfferSetting a tr r ∧
    challengeLimitNow tcpEndpointConfig (tr ++ es) = challengeLimitNow tcpEndpointConfig tr ∧
    challengeIntervalNow tcpEndpointConfig (tr ++ es) =
      challengeIntervalNow tcpEndpointConfig tr := by
  have defaults : Settings.read {} (tr ++ es) = Settings.read {} tr := by
    rw [Settings.read_append, Settings.read_of_noSettings _ _ h]
  have configured :
      settingsNow tcpEndpointConfig (tr ++ es) = settingsNow tcpEndpointConfig tr := by
    show Settings.read _ (tr ++ es) = Settings.read _ tr
    rw [Settings.read_append, Settings.read_of_noSettings _ _ h]
  exact ⟨congrArg Settings.timestamps defaults, congrArg Settings.challengeLimit configured,
    congrArg Settings.challengeIntervalMs configured⟩

/-- The settings reads of a row with the same settings after entries without
a successful SET call. -/
theorem settingsReads_of_append {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {M : Type}
    {a a' : Agreed} {r r' : Bool} {tr es : List (Entry M)}
    (h : ∀ e ∈ es, e.setting = false) (same : row'.settings = row.settings)
    (old : row.settings.offer_timestamps = tsOfferSetting a tr r ∧
      row.settings.challenge_limit.val = challengeLimitNow tcpEndpointConfig tr ∧
      row.settings.challenge_interval_ms.val = challengeIntervalNow tcpEndpointConfig tr) :
    row'.settings.offer_timestamps = tsOfferSetting a' (tr ++ es) r' ∧
      row'.settings.challenge_limit.val = challengeLimitNow tcpEndpointConfig (tr ++ es) ∧
      row'.settings.challenge_interval_ms.val = challengeIntervalNow tcpEndpointConfig (tr ++ es) := by
  obtain ⟨e1, e2, e3⟩ := settingsReads_append_noSettings a a' r r' tr es h
  rw [e1, e2, e3, same]
  exact old

/-- The serial window of an owed ACK of `n` across a receive: while RCV.NXT
moves forward from `a` to `b`, up to the offered edge `e`, the distance from
`n` to RCV.NXT plus the rest of the window stays below 2^31, so `n` stays at or
below RCV.NXT in the 32-bit sequence order (RFC 9293 section 3.4). -/
theorem owedWindow_after_receive (n : UInt32) {a b e : Nat}
    (hd : (UInt32.ofNat a - n).toNat + (e - a) < 2147483648) (hab : a ≤ b) (hbe : b ≤ e) :
    le32 n (UInt32.ofNat b) = true ∧ (UInt32.ofNat b - n).toNat + (e - b) < 2147483648 := by
  have h32 : (2 : Nat) ^ 32 = 4294967296 := by decide
  have hn : n.toNat < 4294967296 := n.toNat_lt
  have ka : (UInt32.ofNat a - n).toNat = (4294967296 - n.toNat + a % 4294967296) % 4294967296 := by
    rw [UInt32.toNat_sub, UInt32.toNat_ofNat', h32]
  have kb : (UInt32.ofNat b - n).toNat = (4294967296 - n.toNat + b % 4294967296) % 4294967296 := by
    rw [UInt32.toNat_sub, UInt32.toNat_ofNat', h32]
  rw [ka] at hd
  refine ⟨?_, ?_⟩
  · rw [TcpLayerArrive.le32_nat]
    simp only [UInt32.toNat_ofNat', decide_eq_true_eq]
    rw [h32]
    omega
  · rw [kb]
    omega

/-- An ACK owed for RCV.NXT itself: its serial window is the offered window. -/
theorem owedWindow_self (x e : Nat) (h : e - x ≤ 1073741824) :
    (UInt32.ofNat x - UInt32.ofNat x).toNat + (e - x) < 2147483648 := by
  rw [UInt32.sub_self, UInt32.toNat_zero]
  omega

private theorem cappedDeadline_le_of_lt {required clock cap : Rat}
    (finite : clock < cap) (bound : min required cap ≤ clock) : required ≤ clock := by
  by_cases fits : required ≤ cap
  · rwa [min_eq_left fits] at bound
  · rw [min_eq_right (le_of_lt (lt_of_not_ge fits))] at bound
    exact (not_le_of_gt finite bound).elim

/-- A finite native timer covers the full interval carried by its capped deadline. -/
theorem ecnDeadline_le_of_finite {required : Rat} {timer : U64}
    (finite : timer.val < seq.FAR.val)
    (bound : min required (seq.FAR.val : Rat) ≤ (timer.val : Rat)) :
    required ≤ (timer.val : Rat) :=
  cappedDeadline_le_of_lt (by exact_mod_cast finite) bound

theorem EcnHoldClock.of_closed {Bf Rn : Type} {row : conn.Conn Bf Rn} {clock : U64}
    (closed : row.state = .Closed) : EcnHoldClock row clock := by
  intro four
  rw [closed] at four
  exact False.elim four

theorem EcnHoldClock.of_time_wait {Bf Rn : Type} {row : conn.Conn Bf Rn} {clock : U64}
    (waiting : row.state = .TimeWait) : EcnHoldClock row clock :=
  fun _ live => (live waiting).elim

theorem EcnHoldClock.of_frame {Bf Rn : Type} {before after : conn.Conn Bf Rn}
    {beforeClock afterClock : U64} (prior : EcnHoldClock before beforeClock)
    (state : after.state = before.state)
    (hold : after.ecn.timer_hold = true → before.ecn.timer_hold = true)
    (timer : after.timers.retransmit = before.timers.retransmit)
    (clock : beforeClock.val ≤ afterClock.val) : EcnHoldClock after afterClock :=
  fun four live held far =>
    (prior (state ▸ four) (state ▸ live) (hold held) (timer.symm.trans far)).trans clock

theorem EcnHoldClock.clock_mono {Bf Rn : Type} {row : conn.Conn Bf Rn}
    {beforeClock afterClock : U64} (prior : EcnHoldClock row beforeClock)
    (clock : beforeClock.val ≤ afterClock.val) : EcnHoldClock row afterClock :=
  prior.of_frame rfl id rfl clock

theorem rto_clock_near_max {clock rto : Nat} (rtoBound : rto ≤ 60000)
    (saturated : seq.FAR.val ≤ clock + max 1000 rto) : seq.FAR.val / 2 ≤ clock := by
  have far : seq.FAR.val = 18446744073709551615 := by
    simp [seq.FAR, core.num.U64.MAX, U64.rMax]
  rw [far] at saturated ⊢
  omega

/-- A saturated retransmission deadline is either explained by the current
RTO or by a pacing hold allocated near the host clock limit. -/
def RtoProgressClock {Bf Rn : Type} (row : conn.Conn Bf Rn) (clock : U64) : Prop :=
  seq.FAR.val ≤ clock.val + max 1000 row.rtt.rto.val ∨
    (row.ecn.timer_hold = true ∧ seq.FAR.val / 2 ≤ clock.val)

theorem RtoProgressClock.of_frame {Bf Rn : Type} {before after : conn.Conn Bf Rn}
    {beforeClock afterClock : U64} (progress : RtoProgressClock before beforeClock)
    (rto : before.rtt.rto.val ≤ after.rtt.rto.val)
    (hold : before.ecn.timer_hold = true → after.ecn.timer_hold = true)
    (clock : beforeClock.val ≤ afterClock.val) : RtoProgressClock after afterClock :=
  progress.imp
    (fun bound => by omega)
    (fun ⟨held, near⟩ => ⟨hold held, near.trans clock⟩)

theorem RtoProgressClock.clock_mono {Bf Rn : Type} {row : conn.Conn Bf Rn}
    {beforeClock afterClock : U64} (progress : RtoProgressClock row beforeClock)
    (clock : beforeClock.val ≤ afterClock.val) : RtoProgressClock row afterClock :=
  progress.of_frame le_rfl id clock

theorem RtoProgressClock.unheld {Bf Rn : Type} {row : conn.Conn Bf Rn}
    {clock : U64} (progress : RtoProgressClock row clock) (off : row.ecn.timer_hold = false) :
    seq.FAR.val ≤ clock.val + max 1000 row.rtt.rto.val :=
  progress.resolve_right (fun held => by rw [off] at held; cases held.1)

theorem RtoProgressClock.near_max {Bf Rn : Type} {row : conn.Conn Bf Rn}
    {clock : U64} (progress : RtoProgressClock row clock) (rtoBound : row.rtt.rto.val ≤ 60000) :
    seq.FAR.val / 2 ≤ clock.val :=
  progress.elim (rto_clock_near_max rtoBound) And.right

theorem EcnHoldClock.rto_progress {Bf Rn : Type} {row : conn.Conn Bf Rn} {clock : U64}
    (prior : EcnHoldClock row clock) (four : HasFourTuple row.state) (live : row.state ≠ .TimeWait)
    (held : row.ecn.timer_hold = true) (far : row.timers.retransmit = seq.FAR) :
    RtoProgressClock row clock :=
  Or.inr ⟨held, prior four live held far⟩

/-! ## The zero-window probe clock (`rtoProbeSince`) across one log entry

`RowMatchesInc.retrans_sync` reads the probe clock as the spec's `rtoProbeSince`:
the probe clock of a first segment the layer below deferred, else the time of
the first zero-window probe. These lemmas carry it across entries. -/

section ProbeClock

variable {M : Type}

/-- The probe clock depends only on the deferred origin and the probe count. -/
theorem rtoProbeSince_congr {a a' : Agreed} {tr tr' : List (Entry M)} {y : UInt32}
    (horigin : deferredRtoOrigin a' tr' = deferredRtoOrigin a tr)
    (hprobe : probeTransmissions a' tr' y = probeTransmissions a tr y) :
    rtoProbeSince a' tr' y = rtoProbeSince a tr y := by
  unfold rtoProbeSince
  rw [horigin, hprobe]

/-- An entry that is no received segment, no lower-layer deferral and no close
keeps the deferred origin. -/
theorem deferredRtoOrigin_snoc_keep (a : Agreed) (tr : List (Entry M)) (e : Entry M)
    (hr : ∀ x m, e ≠ .received x m) (hd : ∀ t y s, e ≠ .lowerDeferred t y s)
    (hc : ∀ t c, e ≠ .wire (.closed t c)) :
    deferredRtoOrigin a (tr ++ [e]) = deferredRtoOrigin a tr := by
  unfold deferredRtoOrigin
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  cases e with
  | received x m => exact absurd rfl (hr x m)
  | lowerDeferred t y s => exact absurd rfl (hd t y s)
  | wire w =>
    cases w with
    | closed t c => exact absurd rfl (hc t c)
    | _ => rfl
  | _ => rfl

/-- The same over several entries. -/
theorem deferredRtoOrigin_append_keep (a : Agreed) (tr es : List (Entry M))
    (hes : ∀ e ∈ es, (∀ x m, e ≠ .received x m) ∧ (∀ t y s, e ≠ .lowerDeferred t y s) ∧
      (∀ t c, e ≠ .wire (.closed t c))) :
    deferredRtoOrigin a (tr ++ es) = deferredRtoOrigin a tr := by
  induction es using List.reverseRecOn with
  | nil => rw [List.append_nil]
  | append_singleton pre e ih =>
    have he := hes e (List.mem_append_right _ List.mem_cons_self)
    rw [← List.append_assoc, deferredRtoOrigin_snoc_keep a _ e he.1 he.2.1 he.2.2]
    exact ih (fun z hz => hes z (List.mem_append_left _ hz))

/-- An entry that keeps the deferred origin and the probe count keeps the probe clock. -/
theorem rtoProbeSince_snoc_keep (a : Agreed) (tr : List (Entry M)) (e : Entry M) (y : UInt32)
    (hr : ∀ x m, e ≠ .received x m) (hd : ∀ t y s, e ≠ .lowerDeferred t y s)
    (hc : ∀ t c, e ≠ .wire (.closed t c))
    (hprobe : probeTransmissions a (tr ++ [e]) y = probeTransmissions a tr y) :
    rtoProbeSince a (tr ++ [e]) y = rtoProbeSince a tr y :=
  rtoProbeSince_congr (deferredRtoOrigin_snoc_keep a tr e hr hd hc) hprobe

/-- A received segment that keeps the oldest outstanding position and is no
processed ACK in the zero-window regime keeps the deferred origin. -/
theorem deferredRtoOrigin_snoc_received_keep (a : Agreed) (tr : List (Entry M)) (x : Rx)
    (m : RecvMore)
    (hsame : earliestOutstanding a (proj (tr ++ [.received x m])) = earliestOutstanding a (proj tr))
    (hquiet : (x.seg.header.flags.ack && x.d.action == .process &&
      (zeroWindowRegime a (proj tr) || zeroWindowRegime a (proj (tr ++ [.received x m])))) = false) :
    deferredRtoOrigin a (tr ++ [.received x m]) = deferredRtoOrigin a tr := by
  unfold deferredRtoOrigin
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  dsimp only
  rw [hsame, hquiet]
  simp

/-- A received segment that is not processed keeps the deferred origin when it
keeps the sending state. -/
theorem deferredRtoOrigin_snoc_received_np (a : Agreed) (tr : List (Entry M)) (x : Rx)
    (m : RecvMore) (hnp : x.d.action ≠ .process)
    (hsnd : sndState a (proj (tr ++ [.received x m])) = sndState a (proj tr)) :
    deferredRtoOrigin a (tr ++ [.received x m]) = deferredRtoOrigin a tr := by
  refine deferredRtoOrigin_snoc_received_keep a tr x m (by unfold earliestOutstanding; rw [hsnd]) ?_
  have hb : (x.d.action == .process) = false := by
    cases hx : x.d.action <;> first | exact absurd hx hnp | rfl
  simp [hb]

/-- A segment that the layer below sent keeps the probe clock when it keeps the
probe count. -/
theorem rtoProbeSince_snoc_sent (a : Agreed) (tr : List (Entry M)) (x : Tx) (m : SendMore)
    (y : UInt32) (hprobe : probeTransmissions a (tr ++ [.sent x m]) y = probeTransmissions a tr y) :
    rtoProbeSince a (tr ++ [.sent x m]) y = rtoProbeSince a tr y :=
  rtoProbeSince_congr (deferredRtoOrigin_snoc_sent a tr x m) hprobe

/-- A received segment that is not processed and keeps the sending state keeps
the probe clock when it keeps the probe count. -/
theorem rtoProbeSince_snoc_received_np (a : Agreed) (tr : List (Entry M)) (x : Rx)
    (m : RecvMore) (y : UInt32) (hnp : x.d.action ≠ .process)
    (hsnd : sndState a (proj (tr ++ [.received x m])) = sndState a (proj tr))
    (hprobe : probeTransmissions a (tr ++ [.received x m]) y = probeTransmissions a tr y) :
    rtoProbeSince a (tr ++ [.received x m]) y = rtoProbeSince a tr y :=
  rtoProbeSince_congr (deferredRtoOrigin_snoc_received_np a tr x m hnp hsnd) hprobe

/-- After a processed ACK in the zero-window regime no deferred origin carries
a probe clock. -/
theorem deferredProbe_snoc_received_zw (a : Agreed) (tr : List (Entry M)) (x : Rx)
    (m : RecvMore) (y : UInt32)
    (h : (x.seg.header.flags.ack && x.d.action == .process &&
      (zeroWindowRegime a (proj tr) || zeroWindowRegime a (proj (tr ++ [.received x m])))) = true) :
    ((deferredRtoOrigin a (tr ++ [.received x m])).filter (fun o => o.seq == y)).bind (·.probe) =
      none := by
  unfold deferredRtoOrigin
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  generalize List.foldl _ none (prefixes tr) = prev
  dsimp only
  split
  · rfl
  · split
    · rfl
    · cases prev with
      | none => rfl
      | some o =>
        simp only [Option.map, Option.filter]
        split <;> rfl

/-- After a processed ACK in the zero-window regime the probe count restarts. -/
theorem probeTransmissions_snoc_received_zw (a : Agreed) (tr : List (Entry M)) (x : Rx)
    (m : RecvMore) (y : UInt32)
    (h : (x.seg.header.flags.ack && x.d.action == .process &&
      (zeroWindowRegime a (proj tr) || zeroWindowRegime a (proj (tr ++ [.received x m])))) = true) :
    probeTransmissions a (tr ++ [.received x m]) y = (0, none) := by
  unfold probeTransmissions
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  generalize List.foldl _ (0, none) (prefixes tr) = prev
  dsimp only
  rw [h, Bool.or_true]
  rfl

/-- After a processed ACK in the zero-window regime the probe clock is off. -/
theorem rtoProbeSince_snoc_received_zw (a : Agreed) (tr : List (Entry M)) (x : Rx)
    (m : RecvMore) (y : UInt32)
    (h : (x.seg.header.flags.ack && x.d.action == .process &&
      (zeroWindowRegime a (proj tr) || zeroWindowRegime a (proj (tr ++ [.received x m])))) = true) :
    rtoProbeSince a (tr ++ [.received x m]) y = none := by
  unfold rtoProbeSince
  dsimp only
  rw [deferredProbe_snoc_received_zw a tr x m y h, probeTransmissions_snoc_received_zw a tr x m y h]
  rfl

/-- After entries that keep the deferred origin, a probe clock that is off
stays off when the probe count is kept. -/
theorem rtoProbeSince_append_keep (a : Agreed) (tr es : List (Entry M)) (y : UInt32)
    (hes : ∀ e ∈ es, (∀ x m, e ≠ .received x m) ∧ (∀ t y s, e ≠ .lowerDeferred t y s) ∧
      (∀ t c, e ≠ .wire (.closed t c)))
    (hprobe : probeTransmissions a (tr ++ es) y = probeTransmissions a tr y) :
    rtoProbeSince a (tr ++ es) y = rtoProbeSince a tr y :=
  rtoProbeSince_congr (deferredRtoOrigin_append_keep a tr es hes) hprobe

/-- Two entries, neither a received segment, a lower-layer deferral nor a close,
keep the probe clock when they keep the probe count. -/
theorem rtoProbeSince_append2_keep (a : Agreed) (tr : List (Entry M)) (e1 e2 : Entry M) (y : UInt32)
    (h1 : (∀ x m, e1 ≠ .received x m) ∧ (∀ t y s, e1 ≠ .lowerDeferred t y s) ∧
      (∀ t c, e1 ≠ .wire (.closed t c)))
    (h2 : (∀ x m, e2 ≠ .received x m) ∧ (∀ t y s, e2 ≠ .lowerDeferred t y s) ∧
      (∀ t c, e2 ≠ .wire (.closed t c)))
    (hprobe : probeTransmissions a (tr ++ [e1, e2]) y = probeTransmissions a tr y) :
    rtoProbeSince a (tr ++ [e1, e2]) y = rtoProbeSince a tr y :=
  rtoProbeSince_append_keep a tr [e1, e2] y (fun e he => by
    rcases List.mem_cons.mp he with rfl | he
    · exact h1
    · rcases List.mem_cons.mp he with rfl | he
      · exact h2
      · cases he) hprobe

/-- A received segment that moves the oldest outstanding position clears the
deferred origin: the probe clock is the probe count's. -/
theorem rtoProbeSince_snoc_received_moved (a : Agreed) (tr : List (Entry M)) (x : Rx)
    (m : RecvMore) (y : UInt32)
    (hmoved : ((earliestOutstanding a (proj tr)).isSome &&
      earliestOutstanding a (proj (tr ++ [.received x m])) != earliestOutstanding a (proj tr)) = true) :
    rtoProbeSince a (tr ++ [.received x m]) y = (probeTransmissions a (tr ++ [.received x m]) y).2 := by
  have hnone : deferredRtoOrigin a (tr ++ [.received x m]) = none := by
    unfold deferredRtoOrigin
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only
    rw [ite_eq_left hmoved]
  unfold rtoProbeSince
  rw [hnone]
  rfl

end ProbeClock

/-- Entries that carry neither a receive, a congestion update nor a timeout
leave the CUBIC bounds unchanged. -/
theorem cubicCaBounds_snoc_quiet {M : Type} (a : Agreed) (tr : List (Entry M)) (e : Entry M)
    (noReceive : ∀ x m, e ≠ .received x m) (noCongestion : ∀ t c, e ≠ .congestion t c)
    (noTimeout : ∀ t, e ≠ .timerExpired t) :
    cubicCaBounds a (tr ++ [e]) = cubicCaBounds a tr := by
  unfold cubicCaBounds
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append]
  cases e <;> first
    | rfl
    | exact absurd rfl (noReceive _ _)
    | exact absurd rfl (noCongestion _ _)
    | exact absurd rfl (noTimeout _)

/-- A receive that acknowledges no new sequence space keeps the CUBIC bounds. -/
theorem cubicCaBounds_snoc_no_new_ack {M : Type} (a : Agreed) (tr : List (Entry M))
    (x : Rx) (m : RecvMore) (noAdvance : acksNew a (proj tr) x = false) :
    cubicCaBounds a (tr ++ [.received x m]) = cubicCaBounds a tr := by
  unfold cubicCaBounds
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  cases current : congestionNow tr <;> simp [current, noAdvance]

/-- The reduction marker covers the log's last reduction (RFC 3168 section
6.1.2: "the TCP sender's congestion window should be reduced only once in
response to a series of dropped and/or CE packets from a single window of
data"): under the guard `G` (ECN agreed, or SYN-SENT, where ECN may still be
agreed), at the log's last reduction offset `off` the octets past
`reduced_until` up to the data end, counted from ISS + 1 at least (the SYN's
own window, which a timeout before the SYN goes out also reduces), were all
sent after that reduction. With the data sent at most the data acknowledged
plus the octets in flight, a reduced window then has SND.UNA below
`reduced_until` or the data end at most `reduced_until`
(`reduced_window_guard`). -/
def MarkerCovers {M : Type} (G : Prop) (a : Agreed) (tr : List (Entry M)) (de iss ru : Nat) : Prop :=
  G → ∀ off, lastReductionOffset a tr = some off → off + (max de (iss + 1) - ru) ≤ sentNew a tr

/-- CUBIC's congestion-avoidance state against the log (RFC 9438 sections 4.2-4.3).
While a CUBIC avoidance epoch is active (`epoch_active`, set only by the
avoidance arm of `congestion::cubic_new_ack`) and the row is not in TIME-WAIT, the
connection is synchronized, runs CUBIC outside fast recovery, has acknowledged data
past its SYN, and its Reno-friendly estimate `W_est` is within the log's
`cubicCaBounds` W_est bound (or the current cwnd), with the carried remainders
`est_rem` and `cwnd_cnt` below one step (`17 * cwnd`, `cwnd`). The next avoidance
ACK then grows cwnd within `cubicCaBounds` (`TcpLayerTopCubicSync`). -/
def rowCubicSync {Bf Rn : Type} (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
  HasFourTuple row.state → row.state ≠ .TimeWait → row.cc.cubic.epoch_active = true →
    established inc.agreed inc.proto = true ∧ row.settings.algorithm = .Cubic ∧
    row.congestion.recovery ≠ .Fast ∧ row.send.iss.val + 1 < row.send.una.val ∧
    row.cc.cubic.w_est.val ≤
      max (cubicCaBounds inc.agreed (entries inc.log)).2 row.congestion.cwnd.val ∧
    row.cc.cubic.est_rem.val < 17 * row.congestion.cwnd.val ∧
    row.cc.cubic.cwnd_cnt.val < row.congestion.cwnd.val

/-- conn.rs `window_offered` on naturals: the window kept (RCV.NXT + RCV.WND where it was), the
free room once it grew by the update step (RFC 9293 section 3.8.6.2.2), and near the lifted
sequence ceiling the largest window keeping the right edge below `LIMIT - 1`. -/
def wndOf (room kept next shift step : Nat) : Nat :=
  if room = kept then kept
  else if kept + step ≤ room then
    if 4611686018427387904 - 2 ^ 31 ≤ next then
      if next + min room (65535 * 2 ^ shift) < 4611686018427387904 - 1 then room
      else 4611686018427387904 - 2 - next
    else room
  else kept

/-- The window a segment announces for an offer `w`, in octets: `w` scaled down by
Rcv.Wind.Shift, capped at 65535, scaled back up (RFC 7323 section 2.3). -/
def wndScaled (w shift : Nat) : Nat := (min (w >>> shift) 65535) <<< shift

/-- The window the row would announce now (`window_offered` scaled for the window field)
lies beyond the one it keeps: an ACK sent now is a window update (RFC 5681 section 4.2). -/
def OfferOpens {Bf Rn : Type} {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    (lwB : PoolProofs.Lawful bR bM) (row : conn.Conn Bf Rn) : Prop :=
  row.recv.edge.val - row.recv.next.val <
    wndScaled
      (wndOf ((lwB.view row.recv_buffer.storage).length - row.recv_buffer.len.val)
        (row.recv.edge.val - row.recv.next.val) row.recv.next.val row.agreed.receive_shift.val
        (min (((lwB.view row.recv_buffer.storage).length + 1) / 2) row.agreed.send_mss.val))
      row.agreed.receive_shift.val

theorem wndScaled_le (w sh : Nat) : wndScaled w sh ≤ w := by
  unfold wndScaled
  rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  exact (Nat.mul_le_mul_right _ (Nat.min_le_left _ _)).trans (Nat.div_mul_le_self _ _)

theorem wndScaled_mono {a b : Nat} (sh : Nat) (h : a ≤ b) : wndScaled a sh ≤ wndScaled b sh := by
  unfold wndScaled
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  exact Nat.mul_le_mul_right _ (min_le_min (Nat.div_le_div_right h) (Nat.le_refl _))

theorem wndScaled_min (w sh : Nat) : wndScaled (min w (65535 * 2 ^ sh)) sh = wndScaled w sh := by
  unfold wndScaled
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  by_cases hw : w ≤ 65535 * 2 ^ sh
  · rw [Nat.min_eq_left hw]
  · rw [Nat.min_eq_right (a := w) (b := 65535 * 2 ^ sh) (by omega), Nat.mul_div_cancel _ (Nat.two_pow_pos sh)]
    have : 65535 ≤ w / 2 ^ sh := (Nat.le_div_iff_mul_le (Nat.two_pow_pos sh)).mpr (by omega)
    rw [Nat.min_eq_right this]; simp

/-- The offer grows with the room: an offer that announces more than the kept window still
does after more room is freed. -/
theorem wndOf_scaled_mono {r1 r2 kept next sh step : Nat} (hr : r1 ≤ r2)
    (h : kept < wndScaled (wndOf r1 kept next sh step) sh) :
    kept < wndScaled (wndOf r2 kept next sh step) sh := by
  have hle := wndScaled_le (wndOf r1 kept next sh step) sh
  unfold wndOf at h hle ⊢
  by_cases e1 : r1 = kept
  · rw [ite_eq_left e1] at h hle; omega
  rw [ite_eq_right e1] at h hle
  by_cases s1 : kept + step ≤ r1
  swap
  · rw [ite_eq_right s1] at h hle; omega
  rw [ite_eq_left s1] at h hle
  rw [ite_eq_right (by omega : ¬ r2 = kept), ite_eq_left (by omega : kept + step ≤ r2)]
  by_cases n1 : 4611686018427387904 - 2 ^ 31 ≤ next
  · rw [ite_eq_left n1] at h
    rw [ite_eq_left n1]
    by_cases c1 : next + min r1 (65535 * 2 ^ sh) < 4611686018427387904 - 1
    · rw [ite_eq_left c1] at h
      by_cases c2 : next + min r2 (65535 * 2 ^ sh) < 4611686018427387904 - 1
      · rw [ite_eq_left c2]; exact lt_of_lt_of_le h (wndScaled_mono sh hr)
      · rw [ite_eq_right c2]
        rw [← wndScaled_min] at h
        exact lt_of_lt_of_le h (wndScaled_mono sh (by omega))
    · rw [ite_eq_right c1] at h
      rw [ite_eq_right (by
        have : min r1 (65535 * 2 ^ sh) ≤ min r2 (65535 * 2 ^ sh) := min_le_min hr (Nat.le_refl _)
        omega)]
      exact h
  · rw [ite_eq_right n1] at h
    rw [ite_eq_right n1]
    exact lt_of_lt_of_le h (wndScaled_mono sh hr)

/-- A smaller update step keeps an offer that opens the window: only the room branch opens it. -/
theorem wndOf_scaled_step_mono {room kept next sh s1 s2 : Nat} (hs : s2 ≤ s1)
    (h : kept < wndScaled (wndOf room kept next sh s1) sh) :
    kept < wndScaled (wndOf room kept next sh s2) sh := by
  have hle := wndScaled_le (wndOf room kept next sh s1) sh
  unfold wndOf at h hle ⊢
  by_cases e1 : room = kept
  · rw [ite_eq_left e1] at h hle; omega
  rw [ite_eq_right e1] at h hle ⊢
  by_cases c1 : kept + s1 ≤ room
  · rw [ite_eq_left c1] at h; rw [ite_eq_left (by omega : kept + s2 ≤ room)]; exact h
  · rw [ite_eq_right c1] at h hle; omega

/-- An offer that opens the window is not the kept window: it announces more than `kept`. -/
theorem wndOf_opens_room {room kept next sh step : Nat}
    (h : kept < wndScaled (wndOf room kept next sh step) sh) :
    kept < wndOf room kept next sh step :=
  lt_of_lt_of_le h (wndScaled_le _ _)

/-- `snd_sync`'s last conjunct: with the peer's SYN `ps` taken and no window
update yet (`wnd = none`), the row's SND.WL1 is IRS, its SND.WL2 (on the wire)
the initial WL2 of the spec's update test (`initialWl2`: ISS on a passive open,
the SYN's SEG.ACK when it arrived in SYN-SENT, native arrive.rs SYN-SENT ->
SYN-RECEIVED storing it with the CYCLE offset), and the SYN's sequence number
is IRS. One `ps` binder, so the conjunct names `peerSyn` once; the row's fields are
arguments, so rewriting them reaches the conjunct. -/
def WndUnsetSync (wl1 irs wl2 iss : U64) (ps : Option Rx)
    (wnd : Option (UInt32 × UInt32 × Nat)) : Prop :=
  ∀ p, ps = some p → wnd = none →
    wl1 = irs ∧
    UInt32.ofNat wl2.val = initialWl2 p (UInt32.ofNat iss.val) ∧
    p.seg.header.seq = UInt32.ofNat irs.val

/-- The entry at which a passive open accepts its first peer SYN (`passiveSynOffer`'s test). -/
def synTakenPe (pe : List (Entry Msg) × Entry Msg) : Bool :=
  match pe.2 with
  | .received x _ => x.seg.isInitialSyn && x.d.action == .process
  | _ => false

theorem prefixesAux_append {α : Type} (acc l r : List α) :
    prefixesAux acc (l ++ r) = prefixesAux acc l ++ prefixesAux (acc ++ l) r := by
  induction l generalizing acc with
  | nil => simp [prefixesAux]
  | cons x xs ih =>
    simp only [List.cons_append, prefixesAux, ih (acc ++ [x]), List.append_assoc,
      List.singleton_append, List.nil_append]

/-- Once found, the first accepted peer SYN stays found when entries are appended. -/
theorem synTaken_find_append {tr es : List (Entry Msg)} {pe : List (Entry Msg) × Entry Msg}
    (h : (prefixes tr).find? synTakenPe = some pe) :
    (prefixes (tr ++ es)).find? synTakenPe = some pe := by
  unfold prefixes at h ⊢
  rw [prefixesAux_append, List.find?_append, h]
  rfl

/-- The first accepted initial SYN is the initial SYN among the handshake SYNs. -/
theorem peerInitialSyn_eq_find (p : List Event) :
    peerInitialSyn p = (peerSyns p).find? (·.isInitialSyn) := by
  unfold peerInitialSyn peerSyns
  cases h : (rxs p).find? (fun r => r.seg.isInitialSyn && r.d.action == .process) with
  | none =>
    cases h2 : (withPrefix p).findSome? (fun pe =>
        match pe.2 with
        | .received r =>
          if r.seg.isSynAck && (r.d.action == .process || crossingSynAck pe.1 r) then some r.seg
          else none
        | _ => none) with
    | none => rfl
    | some s =>
      obtain ⟨pe, -, hpe⟩ := List.exists_of_findSome?_eq_some h2
      have hsa : s.isSynAck = true := by
        split at hpe
        · split at hpe
          · cases hpe; simp_all
          · cases hpe
        · cases hpe
      simp [Segment.isSynAck, Segment.isInitialSyn] at hsa ⊢
      simp [hsa]
  | some r =>
    have hr := List.find?_some h
    simp only [Bool.and_eq_true] at hr
    simp [hr.1]

theorem peerInitialSyn_append (p q : List Event) :
    peerInitialSyn (p ++ q) = (peerInitialSyn p).or (peerInitialSyn q) := by
  unfold peerInitialSyn rxs
  rw [List.filterMap_append, List.find?_append]
  cases (List.filterMap Event.rx? p).find? (fun r => r.seg.isInitialSyn && r.d.action == .process) <;> rfl

/-- Appending an event other than an accepted initial SYN keeps the first accepted peer SYN. -/
theorem peerInitialSyn_snoc_of {p : List Event} {e : Event}
    (h : ∀ x, e = .received x → (x.seg.isInitialSyn && x.d.action == .process) = false) :
    peerInitialSyn (p ++ [e]) = peerInitialSyn p := by
  rw [peerInitialSyn_append]
  have h1 : peerInitialSyn [e] = none := by
    cases e
    case received x => simp [peerInitialSyn, rxs, Event.rx?, h x rfl]
    all_goals simp [peerInitialSyn, rxs, Event.rx?]
  rw [h1]; cases peerInitialSyn p <;> rfl

/-- Appending to a log that has accepted a peer SYN keeps it. -/
theorem peerInitialSyn_append_of_some {p q : List Event} {s : Segment}
    (h : peerInitialSyn p = some s) : peerInitialSyn (p ++ q) = some s := by
  rw [peerInitialSyn_append, h]; rfl

theorem peerInitialSyn_of_peerSyns_eq {p p' : List Event} (h : peerSyns p' = peerSyns p) :
    peerInitialSyn p' = peerInitialSyn p := by
  rw [peerInitialSyn_eq_find, peerInitialSyn_eq_find, h]

theorem prefixesAux_snd_mem {α : Type} (acc l : List α) :
    ∀ pe ∈ prefixesAux acc l, pe.2 ∈ l := by
  induction l generalizing acc with
  | nil => intro pe h; cases h
  | cons x xs ih =>
    intro pe h
    simp only [prefixesAux, List.mem_cons] at h
    rcases h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih _ pe h)

/-- With no processed arrival before it, an accepted initial SYN is the first one found. -/
theorem synTaken_find_snoc_of_noProc {tr : List (Entry Msg)} {e : Entry Msg}
    (h0 : ∀ y, Event.received y ∈ proj tr → y.d.action ≠ .process) (he : synTakenPe (tr, e) = true) :
    (prefixes (tr ++ [e])).find? synTakenPe = some (tr, e) := by
  unfold prefixes
  rw [prefixesAux_append, List.find?_append]
  have hnone : (prefixesAux [] tr).find? synTakenPe = none := by
    rw [List.find?_eq_none]
    intro pe hpe
    have hm := prefixesAux_snd_mem [] tr pe hpe
    unfold synTakenPe
    split
    · rename_i x m heq
      rw [heq] at hm
      have : Event.received x ∈ proj tr := by
        unfold proj; exact List.mem_filterMap.mpr ⟨_, hm, rfl⟩
      intro hb
      simp only [Bool.and_eq_true, beq_iff_eq] at hb
      exact h0 x this hb.2
    · simp
  rw [hnone]
  simp [prefixesAux, he]

/-- With no protocol events before it, an accepted initial SYN is the first one found. -/
theorem synTaken_find_snoc_of_proj_nil {tr : List (Entry Msg)} {e : Entry Msg}
    (h0 : proj tr = []) (he : synTakenPe (tr, e) = true) :
    (prefixes (tr ++ [e])).find? synTakenPe = some (tr, e) :=
  synTaken_find_snoc_of_noProc (fun y hy => by rw [h0] at hy; cases hy) he

theorem optionChoice_isEmpty {α : Type} {vs : List α} {o : Option α} (h : OptionChoice vs o) :
    vs.isEmpty = o.isNone := by
  cases o with
  | none => simp only [OptionChoice] at h; subst h; rfl
  | some v =>
    simp only [OptionChoice] at h
    cases vs with
    | nil => cases h
    | cons _ _ => rfl

/-- `passiveSynOffer` reads the setting before the entry `synTakenPe` finds. -/
theorem passiveSynOffer_of_find {a : Agreed} {tr : List (Entry Msg)} {r : Bool}
    {pre : List (Entry Msg)} {e : Entry Msg}
    (h : (prefixes tr).find? synTakenPe = some (pre, e)) :
    passiveSynOffer a tr r = tsOfferSetting a pre r := by
  unfold passiveSynOffer
  split
  next pre' e' hfind =>
    have h' : (prefixes tr).find? synTakenPe = some (pre', e') := by
      rw [← hfind]; congr 1; funext pe; rcases pe with ⟨q, en⟩; cases en <;> rfl
    rw [h] at h'; cases h'; rfl
  next hnone =>
    have h' : (prefixes tr).find? synTakenPe = none := by
      rw [← hnone]; congr 1; funext pe; rcases pe with ⟨q, en⟩; cases en <;> rfl
    rw [h] at h'; cases h'

/-- The arrivals still waiting for our acknowledgment, for a row in state `st` with RCV.NXT
`next` and right edge `edge` (unwrapped), against log `p` under Agreed `a`: none is taken in
SYN-SENT (only a SYN or a SYN,ACK is taken there, and either leaves SYN-SENT), and each one
not acknowledged by a later segment of ours left RCV.NXT at a point `n` that RCV.NXT has not
moved back from and that the right edge is less than half a sequence cycle past. RCV.NXT
moves only inside the window offered, and offering more takes an ACK, which acknowledges the
arrival (RFC 9293 sections 3.8.6.2.2 and 3.10.7.4). The comparison is on the unwrapped line
because `le32` is not transitive. -/
def UnackedRxLe (st : conn.State) (next edge : Nat) (a : Agreed) (p : List TcpProtoSpec.Event) :
    Prop :=
  HasFourTuple st →
    (st = .SynSent → ∀ rx, TcpProtoSpec.Event.received rx ∈ p → rx.taken = false) ∧
    ∀ idx rx q, idx < p.length →
      p[idx]? = some (.received rx) →
      TcpProtoSpec.needsAck a (p.take idx) rx = true →
      TcpProtoSpec.receiveArrival a (p.take idx) (TcpProtoSpec.receiveState a (p.take idx)) rx =
        some q →
      (∀ k t, idx < k → k < p.length → p[k]? = some (.sent t) →
        TcpProtoSpec.acksRx a (p.take idx) rx t = false) →
      ∃ n, q.next = UInt32.ofNat n ∧ n ≤ next ∧ edge < n + 2 ^ 31

/-- The log is in TIME-WAIT with its ISS chosen. Once true it stays true over every later
entry but a processed arrival (`TcpLayerTopStreamClosed.twLive_snoc`): sending keeps SND.UNA,
the FINs taken and sent stay, and a processed arrival may advance SND.UNA only where SND.NXT
allows. -/
def twLive (a : Agreed) (p : List Event) : Bool :=
  timeWait a p && (sndState a p).iss.isSome

/-- Every trigger of a mandatory congestion or CWR response in a connection log is followed in
the log by its closing record; the native logs each in the trigger's own reaction. With these, a
later data segment finds every response already recorded (`SentEndpointObl`'s `congRec_new_ack`,
`congRec_new_pmtu`, `ecnResp_new`, `cwndRed_new_cong`, `cwndRed_new_ece`):

* `ack`: an ACK of new data in fast recovery outside a loss episode is followed by a congestion
  record with cwnd at most the ssthresh before it (RFC 5681 section 3.2 step 6, section 4.3);
* `pmtu`: a path-MTU reduction that leaves the sender unable to send a segment of the recorded
  SMSS is followed by a congestion record (RFC 1191 section 6.4, RFC 5681 section 2);
* `ecn`: a processed ECN-Echo in ESTABLISHED, ECN on and no reduction this window, is followed
  by the halving record (RFC 3168 section 6.1.2), unless the log is now in TIME-WAIT
  (`twLive`; no data send follows in TIME-WAIT, and the native answers no ECN-Echo there);
* `cwndCong`, `cwndEce`: once ECT was sent, a cut of cwnd (not the deflation at the end of fast
  recovery), and a processed ECN-Echo at cwnd <= SMSS, are followed by `.cwndReduced`
  (RFC 3168 sections 6.1.1, 6.1.2);
* `tim`, `cwndTim`: a retransmission-timer expiry in ESTABLISHED with something outstanding
  that is not the lone zero-window probe (`onlyZeroWindowProbeOutstanding`) is followed by a
  congestion record with cwnd at most SMSS and, on a first timeout, ssthresh at most the loss
  threshold (RFC 5681 section 3.1, RFC 9293 section 3.8.6.1), and, once ECT was sent, by
  `.cwndReduced` (RFC 3168 section 6.1.2). -/
structure StreamClosed (net? : Option Network) (a : Agreed) (tr : List (Entry Msg)) : Prop where
  ack : ∀ i r m', tr[i]? = some (.received r m') →
    acksNew a (proj (tr.take i)) r = true → inRecovery a (tr.take i) = true →
    (lossEpisode a (tr.take i)).1.isNone = true →
    ∀ pc, congestionNow (tr.take i) = some pc →
    ∃ k t c, i < k ∧ k < tr.length ∧ tr[k]? = some (.congestion t c) ∧ c.cwnd ≤ pc.ssthresh
  pmtu : ∀ i t n, tr[i]? = some (.wire (.pathMtuReduced t n)) →
    ∀ pc, congestionNow (tr.take i) = some pc →
    ∀ net rb key, net? = some net →
    smssCap (tcpLocalConfigOf rb key) net a (tr.take (i + 1)) < pc.smss →
    ∃ k t' c, i < k ∧ k < tr.length ∧ tr[k]? = some (.congestion t' c)
  ecn : ∀ i r m' pc, tr[i]? = some (.received r m') → r.d.action = .process →
    r.seg.header.flags.ece = true → established a (proj (tr.take i)) = true →
    twLive a (proj tr) = false →
    ecnMayMark (proj (tr.take i)) = true → congestionNow (tr.take i) = some pc →
    reducedThisWindow a (tr.take i) = false →
    ∃ k t c, i < k ∧ k < tr.length ∧ tr[k]? = some (.congestion t c) ∧
      c.cwnd ≤ (if cubicOn (tr.take i) then max (7 * flightSize a (proj (tr.take i)) / 10) c.smss
        else max (pc.cwnd / 2) c.smss) ∧
      c.ssthresh ≤ lossThresholdFor (cubicOn (tr.take i)) (flightSize a (proj (tr.take i))) c.smss
  cwndCong : ∀ i t c pc, tr[i]? = some (.congestion t c) →
    congestionNow (tr.take i) = some pc → (c.cwnd < pc.cwnd ∧ c.cwnd < pc.cwnd * c.smss / pc.smss) →
    isRecoveryDeflation a (tr.take i) = false → ectEver (proj (tr.take i)) = true →
    ∃ k t', i < k ∧ k < tr.length ∧ tr[k]? = some (.wire (.cwndReduced t'))
  cwndEce : ∀ i r m' pc, tr[i]? = some (.received r m') → r.d.action = .process →
    r.seg.header.flags.ece = true → established a (proj (tr.take i)) = true →
    twLive a (proj tr) = false →
    ecnMayMark (proj (tr.take i)) = true → ectEver (proj (tr.take i)) = true →
    congestionNow (tr.take i) = some pc →
    pc.cwnd ≤ pc.smss → reducedThisWindow a (tr.take i) = false →
    ∃ k t', i < k ∧ k < tr.length ∧ tr[k]? = some (.wire (.cwndReduced t'))
  tim : ∀ i t, tr[i]? = some (.timerExpired t) →
    established a (proj (tr.take i)) = true → (congestionNow (tr.take i)).isSome = true →
    earliestOutstanding a (proj (tr.take i)) ≠ none →
    onlyZeroWindowProbeOutstanding a (proj (tr.take i)) = false →
    ∃ k t' c, i < k ∧ k < tr.length ∧ tr[k]? = some (.congestion t' c) ∧ c.cwnd ≤ c.smss ∧
      (resentByTimer a (tr.take i) = false →
        c.ssthresh ≤ lossThresholdFor (cubicOn (tr.take i)) (flightSize a (proj (tr.take i))) c.smss)
  cwndTim : ∀ i t, tr[i]? = some (.timerExpired t) →
    established a (proj (tr.take i)) = true → ectEver (proj (tr.take i)) = true →
    earliestOutstanding a (proj (tr.take i)) ≠ none →
    onlyZeroWindowProbeOutstanding a (proj (tr.take i)) = false →
    ∃ k t', i < k ∧ k < tr.length ∧ tr[k]? = some (.wire (.cwndReduced t'))

/-- An entry that is an ACK-bearing segment sent without SYN or RST. -/
def AckSend (e : Entry Msg) : Bool :=
  match e with
  | .sent y _ => y.seg.header.flags.ack && !y.seg.header.flags.syn && !y.seg.header.flags.rst
  | _ => false

/-- Since the last ACK-bearing segment sent without SYN or RST, a RECEIVE returned octets:
a bare ACK that updates the window then answers the room the application freed
(RFC 5681 section 4.2, "to update the offered window as the receiving application consumes
new data"). -/
def ReadSinceAck (tr : List (Entry Msg)) : Prop :=
  ∀ j t n, j < tr.length → tr[j]? = some (.sent t n) →
    t.seg.header.flags.ack = true → t.seg.header.flags.syn = false →
    t.seg.header.flags.rst = false →
    (∀ k, j < k → k < tr.length → ∀ y o, tr[k]? = some (.sent y o) →
      !(y.seg.header.flags.ack && !y.seg.header.flags.syn && !y.seg.header.flags.rst)) →
    (receivedStream (tr.take j)).length < (receivedStream tr).length

theorem receivedStream_append' (a b : List (Entry Msg)) :
    receivedStream (a ++ b) = receivedStream a ++ receivedStream b := by
  unfold receivedStream
  rw [List.filterMap_append, List.flatten_append]

/-- Entries that send no ACK-bearing segment without SYN or RST keep `ReadSinceAck`. -/
theorem readSinceAck_append {tr es : List (Entry Msg)} (hes : ∀ e ∈ es, AckSend e = false)
    (h : ReadSinceAck tr) : ReadSinceAck (tr ++ es) := by
  intro j t n hj hjt hack hsyn hrst hlater
  have hjl : j < tr.length := by
    by_contra hge
    have hmem : (tr ++ es)[j]'hj ∈ es := by
      rw [List.getElem_append_right (by omega)]; exact List.getElem_mem _
    have hjt' : (tr ++ es)[j]'hj = .sent t n := by
      rw [List.getElem?_eq_getElem hj] at hjt; exact Option.some.inj hjt
    have := hes _ hmem
    rw [hjt'] at this
    simp [AckSend, hack, hsyn, hrst] at this
  rw [List.getElem?_append_left hjl] at hjt
  have hold := h j t n hjl hjt hack hsyn hrst (fun k hjk hk y o hy => by
    have := hlater k hjk (by simp; omega) y o (by rw [List.getElem?_append_left hk]; exact hy)
    exact this)
  rw [List.take_append_of_le_length (Nat.le_of_lt hjl), receivedStream_append', List.length_append]
  omega

/-- A RECEIVE that returned octets gives `ReadSinceAck`. -/
theorem readSinceAck_snoc_receive (tr : List (Entry Msg)) (t : Nat) (d : Bytes)
    (hd : 0 < d.length) : ReadSinceAck (tr ++ [.user t (.receive d)]) := by
  intro j t0 n hj hjt _ _ _ _
  have hjl : j < tr.length := by
    simp only [List.length_append, List.length_singleton] at hj
    by_contra hge
    have : j = tr.length := by omega
    subst this
    simp at hjt
  rw [List.take_append_of_le_length (Nat.le_of_lt hjl), receivedStream_append',
    List.length_append]
  have hle : (receivedStream (tr.take j)).length ≤ (receivedStream tr).length := by
    conv_rhs => rw [← List.take_append_drop j tr]
    rw [receivedStream_append', List.length_append]; omega
  have hr : (receivedStream ([Entry.user t (.receive d)] : List (Entry Msg))).length = d.length := by
    simp [receivedStream]
  omega

private theorem withPrefix_snoc_inv (p : List Event) (e : Event) :
    withPrefix (p ++ [e]) = withPrefix p ++ [(p, e)] := by
  have haux : ∀ (acc xs : List Event), withPrefixAux acc (xs ++ [e]) =
      withPrefixAux acc xs ++ [(acc ++ xs, e)] := by
    intro acc xs
    induction xs generalizing acc with
    | nil => simp [withPrefixAux]
    | cons u v ih =>
      simp only [List.cons_append, withPrefixAux]; rw [ih (acc ++ [u])]; simp [List.append_assoc]
  simpa [withPrefix] using haux [] p

/-- After a received segment the ACK credit is positive (RFC 5681 section 4.2). -/
theorem ackAllowance_snoc_received_pos (a : Agreed) (p : List Event) (x : Rx) :
    0 < (ackAllowance a (p ++ [.received x])).1 := by
  unfold ackAllowance
  rw [withPrefix_snoc_inv, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil]
  split <;> simp

/-- Events that neither send nor receive a segment leave the ACK credit of an arrival. -/
theorem ackAllowance_received_quiet_pos (a : Agreed) (p q : List Event) (x : Rx)
    (hq : ∀ e ∈ q, (∀ t, e ≠ .sent t) ∧ (∀ r, e ≠ .received r)) :
    0 < (ackAllowance a (p ++ [.received x] ++ q)).1 := by
  induction q using List.reverseRecOn with
  | nil => simpa using ackAllowance_snoc_received_pos a p x
  | append_singleton q e ih =>
    have ih' := ih (fun e' h => hq e' (List.mem_append_left _ h))
    obtain ⟨hs, hr⟩ := hq e (by simp)
    rw [← List.append_assoc]
    unfold ackAllowance at ih' ⊢
    rw [withPrefix_snoc_inv, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    cases e with
    | sent t => exact absurd rfl (hs t)
    | received r => exact absurd rfl (hr r)
    | _ => exact ih'
/-- The persist-probe latch of `onlyZeroWindowProbeOutstanding`: some segment was sent
as the one-octet probe at SND.UNA with nothing else outstanding into a zero effective
window, and no ACK has moved SND.UNA since. -/
def probeLatched (a : TcpProtoSpec.Agreed) (p : List TcpProtoSpec.Event) : Bool :=
  let zero q := TcpProtoSpec.adoptedZero a q
  (TcpProtoSpec.withPrefix p).foldl (fun probe pe =>
    let before := TcpProtoSpec.sndState a pe.1
    match pe.2 with
    | .sent x =>
      probe || (zero pe.1 && before.synAcked && before.nxt == before.una &&
        x.seg.firstDataSeq == before.una && x.seg.data.length == 1 && x.seg.segLen == 1)
    | .received _ => probe && (TcpProtoSpec.sndStep a before pe).una == before.una
    | .closed .. => false
    | _ => probe) false

private theorem withPrefix_snoc_latch (p : List TcpProtoSpec.Event) (e : TcpProtoSpec.Event) :
    TcpProtoSpec.withPrefix (p ++ [e]) = TcpProtoSpec.withPrefix p ++ [(p, e)] := by
  have haux : ∀ acc xs, TcpProtoSpec.withPrefixAux acc (xs ++ [e]) =
      TcpProtoSpec.withPrefixAux acc xs ++ [(acc ++ xs, e)] := by
    intro acc xs; induction xs generalizing acc with
    | nil => simp [TcpProtoSpec.withPrefixAux]
    | cons u v ihv =>
      simp only [List.cons_append, TcpProtoSpec.withPrefixAux, ihv (acc ++ [u]), List.append_assoc,
        List.singleton_append, List.nil_append]
  simpa [TcpProtoSpec.withPrefix] using haux [] p

/-- The latch after one more event. -/
theorem probeLatched_snoc (a : TcpProtoSpec.Agreed) (p : List TcpProtoSpec.Event)
    (e : TcpProtoSpec.Event) :
    probeLatched a (p ++ [e]) =
      (let before := TcpProtoSpec.sndState a p
       match e with
       | .sent x =>
         probeLatched a p || (TcpProtoSpec.adoptedZero a p && before.synAcked &&
           before.nxt == before.una && x.seg.firstDataSeq == before.una &&
           x.seg.data.length == 1 && x.seg.segLen == 1)
       | .received _ =>
         probeLatched a p && (TcpProtoSpec.sndStep a before (p, e)).una == before.una
       | .closed .. => false
       | _ => probeLatched a p) := by
  unfold probeLatched
  rw [withPrefix_snoc_latch, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- A send keeps the latch. -/
theorem probeLatched_snoc_sent (a : TcpProtoSpec.Agreed) (p : List TcpProtoSpec.Event)
    (x : TcpProtoSpec.Tx) (h : probeLatched a p = true) :
    probeLatched a (p ++ [.sent x]) = true := by
  rw [probeLatched_snoc]; simp [h]

/-- An arrival that leaves SND.UNA where it was keeps the latch. -/
theorem probeLatched_snoc_received (a : TcpProtoSpec.Agreed) (p : List TcpProtoSpec.Event)
    (x : TcpProtoSpec.Rx) (h : probeLatched a p = true)
    (huna : (TcpProtoSpec.sndState a (p ++ [.received x])).una = (TcpProtoSpec.sndState a p).una) :
    probeLatched a (p ++ [.received x]) = true := by
  have hs : TcpProtoSpec.sndState a (p ++ [.received x]) =
      TcpProtoSpec.sndStep a (TcpProtoSpec.sndState a p) (p, .received x) := by
    unfold TcpProtoSpec.sndState
    rw [withPrefix_snoc_latch, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [hs] at huna
  rw [probeLatched_snoc]; simp [h, huna]

/-- A send of the one-octet probe at SND.UNA with nothing outstanding into a zero effective
window sets the latch. -/
theorem probeLatched_snoc_probe (a : TcpProtoSpec.Agreed) (p : List TcpProtoSpec.Event)
    (x : TcpProtoSpec.Tx) (hz : TcpProtoSpec.adoptedZero a p = true)
    (hsa : (TcpProtoSpec.sndState a p).synAcked = true)
    (hnx : (TcpProtoSpec.sndState a p).nxt = (TcpProtoSpec.sndState a p).una)
    (hfd : x.seg.firstDataSeq = (TcpProtoSpec.sndState a p).una)
    (hlen : x.seg.data.length = 1) (hsl : x.seg.segLen = 1) :
    probeLatched a (p ++ [.sent x]) = true := by
  rw [probeLatched_snoc]; simp [hz, hsa, hnx, hfd, hlen, hsl]

/-- An event other than a send, an arrival or the close keeps the latch. -/
theorem probeLatched_snoc_of (a : TcpProtoSpec.Agreed) (p : List TcpProtoSpec.Event)
    (e : TcpProtoSpec.Event) (hs : ∀ x, e ≠ .sent x) (hr : ∀ x, e ≠ .received x)
    (hc : ∀ t c, e ≠ .closed t c) :
    probeLatched a (p ++ [e]) = probeLatched a p := by
  rw [probeLatched_snoc]
  cases e <;> simp_all

theorem onlyZeroWindowProbeOutstanding_eq (a : TcpProtoSpec.Agreed) (p : List TcpProtoSpec.Event) :
    TcpProtoSpec.onlyZeroWindowProbeOutstanding a p =
      ((TcpProtoSpec.adoptedZero a p && TcpProtoSpec.flightSize a p == 1) && probeLatched a p) := rfl

/-- `RowMatchesInc.probe_at_sync`: no persist probe is recorded (`retrans.probe_at = FAR`) in
LISTEN, SYN-SENT or SYN-RECEIVED (`sent_zwp` sets it only on a non-SYN send into a zero window),
or a recorded one lies at or below SND.UNA, and while it names SND.UNA that octet is outstanding
and the specification's probe latch is set. Outside TIME-WAIT, which sends no data. -/
def ProbeAtSync {Bf Rn : Type} (row : conn.Conn Bf Rn) (a : TcpProtoSpec.Agreed)
    (p : List TcpProtoSpec.Event) : Prop :=
  (HasFourTuple row.state ∨ row.state = .Listen) → row.state ≠ .TimeWait →
    row.retrans.probe_at = seq.FAR ∨
    ((HasFourTuple row.state ∧ row.state ≠ .SynSent ∧ row.state ≠ .SynReceived) ∧
      row.retrans.probe_at.val ≤ row.send.una.val ∧
      (row.retrans.probe_at = row.send.una →
        row.send.una.val < row.send.max.val ∧ probeLatched a p = true))

/-- The peer's Window Scale offer a row follows, read from the peer's SYN segments `ss`
(`peerSyns`): the offer of its initial SYN when there is one, else of any of them
(RFC 7323 section 2.2). -/
def peerWsOffered (ss : List TcpProtoSpec.Segment) : Bool :=
  match ss.find? (·.isInitialSyn) with
  | some ps => !ps.wsValues.isEmpty
  | none => ss.any (fun s => !s.wsValues.isEmpty)

theorem peerWsOffered_of_find_none {ss : List TcpProtoSpec.Segment}
    (h : ss.find? (·.isInitialSyn) = none) :
    peerWsOffered ss = ss.any (fun s => !s.wsValues.isEmpty) := by
  unfold peerWsOffered; rw [h]

theorem peerWsOffered_of_find_some {ss : List TcpProtoSpec.Segment} {ps : TcpProtoSpec.Segment}
    (h : ss.find? (·.isInitialSyn) = some ps) :
    peerWsOffered ss = !ps.wsValues.isEmpty := by
  unfold peerWsOffered; rw [h]

/-- A segment after the initial SYN leaves the offer `peerWsOffered` reads. -/
theorem peerWsOffered_append_of_initial {ss : List TcpProtoSpec.Segment}
    {ps : TcpProtoSpec.Segment} (s : TcpProtoSpec.Segment)
    (hps : ss.find? (·.isInitialSyn) = some ps) :
    peerWsOffered (ss ++ [s]) = peerWsOffered ss := by
  unfold peerWsOffered
  rw [List.find?_append, hps]
  rfl

/-- An offer `peerWsOffered` reads is an offer on one of the segments. -/
theorem any_of_peerWsOffered {ss : List TcpProtoSpec.Segment}
    (h : peerWsOffered ss = true) : ss.any (fun s => !s.wsValues.isEmpty) = true := by
  unfold peerWsOffered at h
  cases hf : ss.find? (·.isInitialSyn) with
  | none => rw [hf] at h; exact h
  | some ps =>
    rw [hf] at h
    exact List.any_eq_true.mpr ⟨ps, List.mem_of_find?_eq_some hf, h⟩

/-- With every segment of `ss` agreeing on the offer, `peerWsOffered` is that offer. -/
theorem peerWsOffered_of_all_same {ss : List TcpProtoSpec.Segment}
    (h : ∀ s ∈ ss, ∀ s' ∈ ss, s.wsValues.isEmpty = s'.wsValues.isEmpty) :
    peerWsOffered ss = ss.any (fun s => !s.wsValues.isEmpty) := by
  unfold peerWsOffered
  cases hf : ss.find? (·.isInitialSyn) with
  | none => rfl
  | some ps =>
    have hm := List.mem_of_find?_eq_some hf
    cases ha : ss.any (fun s => !s.wsValues.isEmpty) with
    | true =>
      obtain ⟨s, hs, hsw⟩ := List.any_eq_true.mp ha
      simp only
      rw [h ps hm s hs]; exact hsw
    | false =>
      have := List.any_eq_false.mp ha ps hm
      simpa using this

/-- Full row <-> incarnation refinement map between a live row `row` (at record
ID `nm`) and its current `HostForm.Inc` incarnation `inc` across Phases 1–4. -/
structure RowMatchesInc {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (l : List (CallsEv Msg)) (nm : Nat)
    (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop where
  in_names          : nm ∈ names (toHostLog l)
  not_ended         : ended inc.proto = false
  not_awaiting_rst  : awaitingRstClose inc.proto = false
  not_pending_abort : pendingAbort inc.agreed inc.proto = false
  no_abort_call     : (entries inc.log).any TcpProtoSpec.Entry.abortCall = false
  no_owed_rst       : ∀ o, TcpProtoSpec.Reply.rst o ∉ TcpProtoSpec.owedReplies inc.agreed inc.proto
  no_pending_obl    : TcpProtoSpec.NoPendingEndpointObligations tcpEndpointConfig inc.agreed
    (entries inc.log) inc.start.isReopened
  sent_le_now       : ∀ t, row.now.val ≤ t → bytesSent inc.proto t = bytesSent inc.proto row.now.val
  pair_eq           : HasFourTuple row.state → endsToPair row.ends = inc.pair
  phase_eq          : phase inc.agreed inc.proto = rowPhase row
  listening_eq      : listening (entries inc.log) =
    (match row.state with | .Listen => true | _ => false)
  listen_sync       : row.state = .Listen →
    listens inc.log = true ∧
    listening (entries inc.log) = true ∧
    inc.proto = [] ∧
    awaitsAt nm (toHostLog l) =
      some ⟨boundToAddr row.bound, UInt16.ofNat row.ends.local_port.val, none⟩ ∧
    (∀ e ∈ entries inc.log,
      match e with
      | .user _ (.openPassive la) => la = boundToAddr row.bound
      | .user _ .status => True
      | .user _ (.receive []) => True
      | .user _ c => c.isSetting = true
      | .refused _ (.openActive ..) _ => False
      | .refused _ _ _ => True
      | _ => False) ∧
    (∀ x ∈ (subLog nm (toHostLog l)).drop ((subLog nm (toHostLog l)).length - inc.own.length),
      x.pair = none)
  syn_sent_syns     : row.state = .SynSent →
    ∀ s ∈ TcpProtoSpec.ourSyns inc.proto,
      s.wsValues = [row.agreed.receive_shift.val] ∧
      (!s.tsValues.isEmpty) = TcpLayerUser.connSynTimestampOffer row ∧
      s.isEcnSetup = (match row.ecn.enabled with | .On => true | .Off => false) ∧
      s.isNonEcnSetup = (match row.ecn.enabled with | .Off => true | .On => false) ∧
      s.header.window.toNat = min (lwB.view row.recv_buffer.storage).length 65535 ∧
      s.hasSackPermitted = true
  syn_recv_passive  : row.state = .SynReceived →
    (TcpProtoSpec.passiveOpen inc.proto = true ↔
      (row.opened = conn.Opened.Passive ∨ row.reopen.from_tw = true))
  syn_recv_reopened : row.state = .SynReceived → inc.start = .reopened → row.reopen.from_tw = true
  syn_recv_not_resumed : row.state = .SynReceived → inc.start.isResumed = false
  syn_recv_listen_carried : row.state = .SynReceived → row.opened = conn.Opened.Passive →
    row.reopen.from_tw = false →
    let lc := listenCarried inc.agreed inc.log
    inc.start ≠ .reopened ∧
    listens lc = true ∧
    listening (entries lc) = true ∧
    proj (entries lc) = [] ∧
    awaitsAt nm (toHostLog l) =
      some ⟨boundToAddr row.bound, UInt16.ofNat row.ends.local_port.val, none⟩ ∧
    (∀ e ∈ entries lc,
      match e with
      | .user _ (.openPassive la) => la = boundToAddr row.bound
      | .user _ .status => True
      | .user _ (.receive []) => True
      | .user _ c => c.isSetting = true
      | .refused _ (.openActive ..) _ => False
      | .refused _ _ _ => True
      | _ => False) ∧
    (∀ (Secret : Type) (cfgOf : Secret → LocalConfig) (secret : Secret) (net : Network)
        (a : TcpProtoSpec.Agreed),
      (cfgOf secret).timestampsForNew = tcpEndpointConfig.timestampsForNew →
      TcpProtoSpec.ValidTraceUntimed cfgOf secret net 0 a [] →
      (∀ l, boundToAddr row.bound = some l → net.localAddress = l) →
      EndpointTraceUntimed cfgOf secret net 0 tcpEndpointConfig a (entries lc) false ∧
      NoPendingEndpointObligations tcpEndpointConfig a (entries lc) false)
  /-- Outside SYN-SENT, Window Scale is on exactly when the peer's initial SYN offered it, or,
  with no initial SYN of the peer in the log, when a SYN of the peer offered it
  (`peerWsOffered`); then the send shift is that offer clamped to 14 (RFC 7323 section 2.2,
  2.3). A Window Scale option only on a crossed `<SYN,ACK>` is not taken (arrive.rs
  `crossing_syn_ack`; rfc/tcp/DEVIATIONS.md). Timestamps are on only when a SYN of the peer
  carried them (RFC 7323 section 3.2). -/
  agreed_scaling_sync : HasFourTuple row.state → row.state ≠ .SynSent →
    (row.agreed.scaling = conn.Scaling.On ↔
      peerWsOffered (TcpProtoSpec.peerSyns inc.proto) = true) ∧
    (row.agreed.scaling = conn.Scaling.On →
      ∃ ps ∈ TcpProtoSpec.peerSyns inc.proto, ∃ sc ∈ ps.wsValues,
        row.agreed.send_shift.val = TcpProtoSpec.effectiveShift sc) ∧
    (row.agreed.stamps = conn.Stamps.On →
      (TcpProtoSpec.peerSyns inc.proto).any (fun s => !s.tsValues.isEmpty) = true)
  /-- Outside TIME-WAIT, SACK is on exactly when the peer's SYN permitted it
  (RFC 2018 section 2), and once this end has sent a SYN, one of its SYNs
  permitted it. -/
  agreed_sack_sync  : HasFourTuple row.state → row.state ≠ .SynSent → row.state ≠ .TimeWait →
    (row.agreed.sack = conn.Sack.On ↔
      (TcpProtoSpec.peerSyn inc.proto).any (fun r => r.seg.hasSackPermitted) = true) ∧
    (row.agreed.sack = conn.Sack.On → TcpProtoSpec.ourSyns inc.proto ≠ [] →
      (TcpProtoSpec.ourSyns inc.proto).any (·.hasSackPermitted) = true)
  /-- SACK repair is selected only when the connection negotiated SACK. -/
  repair_sack_sync : HasFourTuple row.state → row.congestion.repair = .Sack →
    row.agreed.sack = .On
  live_sync         : HasFourTuple row.state →
    connectionLive inc.agreed (entries inc.log) inc.start.isReopened = true ∧
    (row.state = .SynSent → listens inc.log = false)
  state_sync        : HasFourTuple row.state →
    timeWait inc.agreed inc.proto = (match row.state with | .TimeWait => true | _ => false) ∧
    closing inc.agreed inc.proto = (match row.state with | .Closing => true | _ => false) ∧
    lastAck inc.agreed inc.proto = (match row.state with | .LastAck => true | _ => false) ∧
    ourFinAcked inc.agreed inc.proto =
      (match row.state with | .FinWait2 | .TimeWait => true | _ => false)
  fin_called_iff    : HasFourTuple row.state →
    (row.send.fin ≠ conn.Fin.None ↔ List.any (entries inc.log) TcpProtoSpec.Entry.closeCall = true)
  fin_in_closing    :
    (row.state = .FinWait1 ∨ row.state = .FinWait2 ∨ row.state = .Closing ∨
      row.state = .LastAck ∨ row.state = .TimeWait) →
    row.send.fin ≠ conn.Fin.None
  fin_sent_iff      : HasFourTuple row.state →
    (∀ at' : U64, row.send.fin = conn.Fin.Sent at' →
      ourFinSeq inc.proto = some (UInt32.ofNat at'.val)) ∧
    ((row.send.fin = conn.Fin.None ∨ row.send.fin = conn.Fin.Queued) →
      ourFinSeq inc.proto = none)
  snd_sync          : HasFourTuple row.state → row.send.iss.val < row.send.max.val →
    let st := sndState inc.agreed inc.proto
    st.iss = some (UInt32.ofNat row.send.iss.val) ∧
    st.una = UInt32.ofNat row.send.una.val ∧
    st.nxt = UInt32.ofNat row.send.max.val ∧
    st.synAcked = decide (row.send.iss.val < row.send.una.val) ∧
    st.maxWnd = row.send.max_window.val ∧
    (row.state ≠ .TimeWait →
      ∀ wl1 wl2 wnd, st.wnd = some (wl1, wl2, wnd) →
        wl1 = UInt32.ofNat row.send.wl1.val ∧
        wl2 = UInt32.ofNat row.send.wl2.val ∧
        st.effWnd = row.send.window.val) ∧
    (row.state ≠ .TimeWait → WndUnsetSync row.send.wl1 row.recv.irs row.send.wl2 row.send.iss
      (peerSyn inc.proto) st.wnd)
  unsent_syn_no_syns : HasFourTuple row.state → row.send.max.val = row.send.iss.val →
    TcpProtoSpec.ourSyns inc.proto = [] ∧
      row.send.max_window.val = (peerSyn inc.proto).elim 0 (fun r => peerWindow r.seg 0) ∧
      WndUnsetSync row.send.wl1 row.recv.irs row.send.wl2 row.send.iss (peerSyn inc.proto) none
  rcv_sync          : HasFourTuple row.state → row.state ≠ .SynSent →
    ∃ rs, receiveState inc.agreed inc.proto = some rs ∧
      rs.next = UInt32.ofNat row.recv.next.val ∧
      rs.finDone = row.recv.fin ∧
      (row.recv.fin = false → rs.fin = keptPeerFin row) ∧
      (peerFinSeq inc.agreed inc.proto).isSome = row.recv.fin ∧
      (∀ w ∈ sentAcks inc.agreed inc.proto, ∀ y,
        le32 (UInt32.ofNat row.recv.next.val) y = true →
        inRange32 w.1 w.2 y = true →
        inRange32 (UInt32.ofNat row.recv.next.val) (row.recv.edge.val - row.recv.next.val) y = true) ∧
      (∀ sa ∈ TcpProtoSpec.sentAcks inc.agreed inc.proto, ∀ w,
        TcpProtoSpec.remainingWindow (UInt32.ofNat row.recv.next.val) sa = some w →
        w.1 = UInt32.ofNat row.recv.next.val ∧ w.2 ≤ row.recv.edge.val - row.recv.next.val) ∧
      (∀ y ∈ rs.queued,
        (∃ r ∈ TcpLayerSackInv.boardOf (lwE.view row.early.rows) row.early.len,
          ∃ p, r.1 ≤ p ∧ p < r.2 ∧ y = UInt32.ofNat p) ∨ rs.fin = some y)
  rx_ack_window_sync : HasFourTuple row.state →
    (if row.has_rx_ack_window then some (UInt16.ofNat row.last_rx_ack_window.val) else none) =
      ((rxs inc.proto).filter (fun r => r.d.action == .process && r.seg.header.flags.ack)).getLast?.map
        (·.seg.header.window)
  rx_urgent_sync    : HasFourTuple row.state → row.state ≠ .SynSent → row.recv.fin = false →
    let delivered := (receivedStream (entries inc.log)).length
    (rcvUpOffset inc.agreed inc.proto = none →
      row.recv_cold.urgent_signaled = false ∧ row.recv.urgent.val ≤ row.recv.irs.val + 1) ∧
    (∀ v, rcvUpOffset inc.agreed inc.proto = some v →
      row.recv.urgent.val = row.recv.irs.val + 1 + v ∧
      (v ≤ delivered → row.recv_cold.urgent_signaled = false))
  agreed_sync       : HasFourTuple row.state → row.state ≠ .SynSent →
    row.agreed.send_mss.val ≤
      min inc.agreed.sendMss (match row.ends.network with | .V4 _ _ => 1460 | .V6 _ _ => 1220) -
        (match row.agreed.stamps with | .On => 12 | .Off => 0) ∧
    inc.agreed.rcvShift = row.agreed.receive_shift.val ∧
    inc.agreed.sndShift = row.agreed.send_shift.val ∧
    inc.agreed.tsOk = (match row.agreed.stamps with | .On => true | .Off => false) ∧
    inc.agreed.pawsEnabled = true ∧
    (TcpProtoSpec.established inc.agreed inc.proto = true →
      TcpProtoSpec.crossingSyns inc.proto = true →
      TcpProtoSpec.crossingOptionsSettled inc.proto = true)
  our_syns_ws       : TcpProtoSpec.crossingSyns inc.proto = false →
    ∀ s1 ∈ TcpProtoSpec.ourSyns inc.proto, ∀ s2 ∈ TcpProtoSpec.ourSyns inc.proto,
      s1.wsValues.isEmpty = s2.wsValues.isEmpty
  ts_sync           : HasFourTuple row.state → row.agreed.stamps = conn.Stamps.On →
    (row.state ≠ .SynSent → (tsState inc.agreed inc.proto).isSome = true) ∧
    row.send_cold.ts_bytes.val < 2147483648 ∧
    row.send_cold.ts_bytes_at.val ≤ row.now.val ∧
    (∀ t, bytesSent inc.proto t - (if t = 0 then 0 else bytesSent inc.proto (t - 1)) < 2147483648) ∧
    (bytesSent inc.proto row.send_cold.ts_bytes_at.val -
      (if row.send_cold.ts_bytes_at.val = 0 then 0 else bytesSent inc.proto (row.send_cold.ts_bytes_at.val - 1)) ≤
      row.send_cold.ts_bytes.val) ∧
    (∀ t, row.send_cold.ts_bytes_at.val < t →
      bytesSent inc.proto t = (if t = 0 then 0 else bytesSent inc.proto (t - 1))) ∧
    ∀ tc, tsState inc.agreed inc.proto = some tc →
      tc.st.tsRecent = UInt32.ofNat row.ts_recent.val ∧
      tc.st.lastAckSent = UInt32.ofNat row.last_ack_sent.val ∧
      tc.lastRecordMs = row.recv_cold.ts_recent_at.val ∧
      (tc.st.tsRecentValid = false →
        TcpProtoSpec.tsIdleLimitMs < row.now.val - row.recv_cold.ts_recent_at.val) ∧
      row.last_ack_sent.val ≤ row.recv.next.val ∧
      row.recv.edge.val - row.last_ack_sent.val ≤ 1073741824
  settings_sync     :
    nagleOn tcpEndpointConfig (entries inc.log) =
      (match row.nagle with | .On => true | .Off => false) ∧
    cubicOn (entries inc.log) =
      (match row.settings.algorithm with | .Cubic => true | .Reno => false) ∧
    r2AboveR1 tcpEndpointConfig.r1 (r2Now tcpEndpointConfig (entries inc.log)) =
      (if row.settings.r2_ms = seq.FAR then none else some (.timeoutsAndElapsed 4 row.settings.r2_ms.val)) ∧
    userTimeoutNow (entries inc.log) =
      (if row.user_timeout_ms = seq.FAR then none else some row.user_timeout_ms.val) ∧
    (keepAliveNow tcpEndpointConfig (entries inc.log)).1 =
      (row.keep_alive_ms != seq.FAR) ∧
    (row.keep_alive_ms ≠ seq.FAR →
      (keepAliveNow tcpEndpointConfig (entries inc.log)).2 = row.keep_alive_ms.val) ∧
    reportsOn tcpEndpointConfig (entries inc.log) =
      (match row.settings.reports with | .On => true | .Off => false) ∧
    diffservNow tcpEndpointConfig (entries inc.log) = row.tos.val / 4 ∧
    ttlNow tcpEndpointConfig (entries inc.log) =
      (match row.hop_limit with | none => tcpEndpointConfig.ttl | some v => v.val) ∧
    openedPassively (entries inc.log) =
      (match row.opened with | .Passive => true | .Active => false)
  cong_sync         : HasFourTuple row.state → established inc.agreed inc.proto = true →
    (∃ c, congestionNow (entries inc.log) = some c ∧
      c.cwnd = row.congestion.cwnd.val ∧
      c.ssthresh = row.congestion.ssthresh.val ∧
      c.smss = row.congestion.mss.val) ∧
    row.agreed.send_mss.val ≤ row.congestion.mss.val ∧
    row.congestion.mss.val ≤
      min inc.agreed.sendMss (match row.ends.network with | .V4 _ _ => 1460 | .V6 _ _ => 1220) -
        (match row.agreed.stamps with | .On => 12 | .Off => 0) ∧
    (row.congestion.duplicate_acks.val ≥ 3 ↔ dupAcks inc.agreed (entries inc.log) ≥ 3) ∧
    (row.congestion.duplicate_acks.val < 3 →
      row.congestion.duplicate_acks.val = dupAcks inc.agreed (entries inc.log)) ∧
    (row.congestion.recovery = .Fast ↔
      (inRecovery inc.agreed (entries inc.log) = true ∨
       (lossEpisode inc.agreed (entries inc.log)).1.isSome = true)) ∧
    (inRecovery inc.agreed (entries inc.log) = true →
      (lossEpisode inc.agreed (entries inc.log)).1.isSome = true) ∧
    (∀ ep, (lossEpisode inc.agreed (entries inc.log)).1 = some ep →
      ep.recover = UInt32.ofNat (row.congestion.recover.val + 1) ∧
      ep.flight = row.send_cold.loss_flight.val ∧
      row.send.una.val ≤ row.congestion.recover.val + 1 ∧
      row.congestion.recover.val + 1 ≤ row.send.max.val ∧
      row.send_cold.ep_seg_budget.val ≤ max (ep.segments / 2) 1 ∧
      (row.send_cold.ep_seg_sent.val > 0 → row.send_cold.ep_last_seq.val < row.send.max.val ∧
        RoundLast inc.agreed (entries inc.log) row.send_cold.ep_last_seq.val) ∧
      RoundSync inc.agreed (entries inc.log) ep row.send.una.val row.send.max.val
        row.send_cold.ep_seg_sent.val row.send_cold.ep_seg_budget.val) ∧
    ((rtoRecoveryPoint inc.agreed (entries inc.log) ≠ none →
        row.send.una.val ≤ row.congestion.recover.val + 1) ∧
      (∀ rp, rtoRecoveryPoint inc.agreed (entries inc.log) = some rp →
        rp = UInt32.ofNat (row.congestion.recover.val + 1) ∧
        row.congestion.recover.val + 1 ≤ row.send.max.val)) ∧
    (row.has_rx_ack_window = true ↔
      ((rxs inc.proto).filter (fun r => r.d.action == .process && r.seg.header.flags.ack)).isEmpty = false) ∧
    (∀ r, ((rxs inc.proto).filter (fun r => r.d.action == .process && r.seg.header.flags.ack)).getLast? = some r →
      row.last_rx_ack_window.val = r.seg.header.window.toNat) ∧
    rowCongestionHistory row inc
  cubic_sync        : rowCubicSync row inc
  ecn_sync          : HasFourTuple row.state →
    (ectEver inc.proto = true → row.agreed.ecn = .On) ∧
    (ecnMayMark inc.proto = true → row.agreed.ecn = .On) ∧
    (ecnRequired inc.proto = true → (peerSyn inc.proto).isSome = true → row.agreed.ecn = .On) ∧
    (eceOn inc.proto = true ↔ row.ecn.ece_owed = true) ∧
    (cwrPending inc.agreed inc.proto = true → row.ecn.cwr_owed = true) ∧
    (row.ecn.cwr_owed = true → ectEver inc.proto = true →
      cwrPending inc.agreed inc.proto = true) ∧
    ((row.send.una.val < row.ecn.reduced_until.val ∨
        (TcpLayerTier1.eceDataEnd row.send).val ≤ row.ecn.reduced_until.val) →
      reducedThisWindow inc.agreed (entries inc.log) = true) ∧
    (row.state ≠ .TimeWait →
      let tr := entries inc.log
      ∀ i x m, tr[i]? = some (.received x m) → x.d.action = .process →
        x.seg.header.flags.ece = true → ecnMayMark (proj (tr.take i)) = true →
        reducedThisWindow inc.agreed (tr.take i) = false →
        ∀ c, congestionNow (tr.take i) = some c → c.cwnd ≤ c.smss →
        (∀ j, i < j → j < tr.length → ∀ e', tr[j]? = some e' →
          e'.ecnHoldExpiry? = none) →
        row.ecn.timer_hold = true ∧
        min ((x.t : Rat) + rtoAtReaction tcpEndpointConfig.rto inc.agreed tr i)
          (seq.FAR.val : Rat) ≤ (row.timers.retransmit.val : Rat)) ∧
    ((row.send.una.val < row.ecn.reduced_until.val ∨
        (TcpLayerTier1.eceDataEnd row.send).val ≤ row.ecn.reduced_until.val) →
      ∃ off, lastReductionOffset inc.agreed (entries inc.log) = some off ∧
        (row.send.una.val < row.ecn.reduced_until.val →
          sentNew inc.agreed (entries inc.log) ≤ off ∨
          ackedStreamOffset inc.agreed inc.proto +
            (row.ecn.reduced_until.val - row.send.una.val) ≤ off) ∧
        ((TcpLayerTier1.eceDataEnd row.send).val ≤ row.ecn.reduced_until.val →
          sentNew inc.agreed (entries inc.log) ≤ off)) ∧
    row.ecn.reduced_until.val ≤ TcpLayerTier1.ecnReductionCeiling row.send ∧
    MarkerCovers (row.agreed.ecn = .On ∨ row.state = .SynSent) inc.agreed (entries inc.log)
      (TcpLayerTier1.eceDataEnd row.send).val row.send.iss.val row.ecn.reduced_until.val
  owed_sync         : HasFourTuple row.state →
    ∀ r ∈ TcpProtoSpec.owedReplies inc.agreed inc.proto,
      (∃ n, r = .ack n ∧ row.ack_owed = true ∧ le32 n (UInt32.ofNat row.recv.next.val) = true ∧
        (UInt32.ofNat row.recv.next.val - n).toNat + (row.recv.edge.val - row.recv.next.val) <
          2147483648) ∨
      (r = .ackData ∧ row.ack_owed = true ∧ row.send.next = row.send.max ∧
        row.send.una = row.send.max ∧ row.incarnation.resend = conn.Resend.No ∧
        row.send.iss.val < row.send.una.val) ∨
      (r = .synAck ∧ row.send.next = row.send.iss)
  receive_mss_ok    : HasFourTuple row.state → row.agreed.receive_mss.val + 20 ≤ 1480
  path_room         : ∀ e ∈ inc.proto, ∀ t n,
    (e = .pathMtuReduced t n ∨ e = .pathMtuConfirmed t n) →
    TcpProtoSpec.fixedHeaderLen + 12 ≤ n
  syn_unacked_no_text : HasFourTuple row.state → row.send.una = row.send.iss →
    row.state = .FinWait1 → row.send_buffer.len = 0#usize
  -- SYN-RECEIVED only: the FIN-WAIT-1 row a CLOSE in SYN-RECEIVED left takes text at
  -- SND.UNA = ISS (RFC 9293 section 3.10.7.4), moving RCV.NXT past IRS + 1.
  syn_ack_peer_sync : HasFourTuple row.state →
    row.state = .SynReceived →
    row.send.una = row.send.iss →
    ∃ ps, TcpProtoSpec.peerSyn inc.proto = some ps ∧
      UInt32.ofNat row.recv.next.val = ps.seg.header.seq + 1
  ecn_setup_syn_ack : HasFourTuple row.state →
    row.agreed.ecn = .On →
    row.send.una = row.send.iss →
    (TcpProtoSpec.peerSyns inc.proto).any TcpProtoSpec.Segment.isEcnSetupSyn = true
  urgent_sync       : HasFourTuple row.state →
    match urgentEndOffset (entries inc.log) with
    | none => row.send_cold.urgent_active = false
    | some off =>
        (row.send_cold.urgent_active = true →
          row.send_cold.urgent.val = row.send.iss.val + 1 + off) ∧
        (row.send_cold.urgent_active = true ↔ ackedStreamOffset inc.agreed inc.proto < off)
  /-- TIME-WAIT retains its dormant send window and probe bookkeeping while
  incoming ACKs still record their advertised window. -/
  alive_sync        : HasFourTuple row.state →
    row.probes_unanswered.val ≤ keepAlivesUnanswered inc.agreed inc.proto ∧
    (row.idle = conn.Idle.On →
      (∀ r ∈ (rxs inc.proto).filter (fun r => r.d.action == .process), r.t ≤ row.last_heard.val) ∧
      (∀ r ∈ (rxs inc.proto).filter (fun r => r.d.action == .process), r.t ≤ row.keep_alive_from.val) ∧
      (∀ t0, lastKeepAliveTime inc.agreed inc.proto = some t0 →
        t0 ≤ row.keep_alive_from.val)) ∧
    (row.state ≠ .TimeWait →
      ((row.send.window = 0#u64 ∧ row.probe_answered = conn.Answered.Yes) ↔
        probesAnswered inc.agreed inc.proto = true)) ∧
    (row.state ≠ .TimeWait →
      ∀ t0, lastKeepAliveTime inc.agreed inc.proto = some t0 → row.last_keep_alive.val = t0)
  ack_allowance_sync : HasFourTuple row.state → row.state ≠ .SynSent →
    row.recv.unacknowledged.val ≤ (ackAllowance inc.agreed inc.proto).1 ∧
    ((ackAllowance inc.agreed inc.proto).2 = true → row.recv.unacknowledged = 0#u8) ∧
    (row.ack_owed = true →
      0 < (ackAllowance inc.agreed inc.proto).1 ∨
      (owedReplies inc.agreed inc.proto).any Reply.isAck = true ∨
      OfferOpens lwB row)
  /-- An ACK owed with no ACK credit left and no owed acknowledgment is a window update owed
  to a RECEIVE that returned octets since the last ACK-bearing segment sent (user.rs
  `consume` owes one only when it freed octets; RFC 5681 section 4.2). -/
  ack_owed_read : HasFourTuple row.state → row.state ≠ .SynSent → row.ack_owed = true →
    (ackAllowance inc.agreed inc.proto).1 = 0 →
    (owedReplies inc.agreed inc.proto).any Reply.isAck = false →
    ReadSinceAck (entries inc.log)
  /-- A running delayed-ACK timer means received text is not yet acknowledged: the
  timer is armed only after `recv.unacknowledged` was raised (`text_taken_delayed`),
  and every write of `unacknowledged := 0` also stops it. -/
  ack_timer_unacked : HasFourTuple row.state → row.state ≠ .SynSent →
    row.timers.ack ≠ seq.FAR → 0 < row.recv.unacknowledged.val
  /-- While our SYN is unacknowledged no zero-window probe was answered:
  `probe_answered := Yes` only in `zwp_acked` after a text segment was sent
  (`retrans.probe_seen`), and no text is sent while `send.una = send.iss`. -/
  syn_probe_unanswered : HasFourTuple row.state → row.send.una = row.send.iss →
    row.probe_answered = conn.Answered.No
  /-- In TIME-WAIT everything we sent is acknowledged: every entry to TIME-WAIT has our
  FIN acknowledged or is `restore_time_wait` (`una := max`), and TIME-WAIT sends only
  ACKs, so `send.max` does not grow. -/
  tw_una_max : row.state = .TimeWait → row.send.una = row.send.max
  /-- TIME-WAIT keeps no pending keepalive probe. -/
  tw_probe_clear : row.state = .TimeWait → row.keep_alive_owed = .No
  /-- TIME-WAIT runs no retransmission timer: entering and restoring TIME-WAIT
  clear every timer but the 2 MSL one, and TIME-WAIT sends only ACKs. -/
  tw_retransmit_clear : row.state = .TimeWait → row.timers.retransmit = seq.FAR
  /-- The Timestamps offer for a future handshake and the RFC 5961 challenge
  ACK limit and interval follow the connection's SET calls. -/
  settings_reads :
    row.settings.offer_timestamps = tsOfferSetting inc.agreed (entries inc.log) inc.start.isReopened ∧
    row.settings.challenge_limit.val = challengeLimitNow tcpEndpointConfig (entries inc.log) ∧
    row.settings.challenge_interval_ms.val = challengeIntervalNow tcpEndpointConfig (entries inc.log)
  retrans_sync      : HasFourTuple row.state → row.send.una.val < row.send.max.val →
    stalledSince inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val) =
      some row.retrans.una_since.val ∧
    (row.idle = conn.Idle.On → row.outstanding_since = row.retrans.una_since) ∧
    (row.send.window = 0#u64 →
      rtoProbeSince inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val) =
        (if row.retrans.probe_since = seq.FAR then none else some row.retrans.probe_since.val)) ∧
    (row.retrans.r1_advised = true →
      reportsOn tcpEndpointConfig (entries inc.log) = true →
      ∃ k t, sameR1Stall inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val) k
        (entries inc.log).length ∧
        reached inc.agreed ((entries inc.log).take k) (UInt32.ofNat row.send.una.val) t
          (thresholds tcpEndpointConfig inc.agreed ((entries inc.log).take k)
            (UInt32.ofNat row.send.una.val)).1 = true ∧
        (entries inc.log)[k]? = some (.report t .excessiveRetransmission))
  /-- No persist probe is recorded (`retrans.probe_at = FAR`) in LISTEN, or a recorded one
  (set by `sent_zwp`) lies at or below SND.UNA, and while it names SND.UNA that octet is
  outstanding and the specification's probe latch is set: it was sent as the one-octet probe
  at SND.UNA with nothing else outstanding into a zero effective window, and SND.UNA has not
  moved since. Outside TIME-WAIT, which sends no data. -/
  probe_at_sync     : ProbeAtSync row inc.agreed inc.proto
  rto_sync          : HasFourTuple row.state →
    let rt := rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)
    rt.rto ≤ (row.rtt.rto.val : Rat) ∧
    row.rtt.short_syn_timeout = rt.shortSyn
  retrans_timer_ge_lastSend : HasFourTuple row.state →
    row.timers.retransmit ≠ seq.FAR →
    row.send.una.val < row.send.max.val →
    ∀ t0 r0,
      lastSend tcpEndpointConfig.rto inc.agreed (entries inc.log)
        (UInt32.ofNat row.send.una.val) = some (t0, r0) →
      (t0 : Rat) + r0 ≤ (row.timers.retransmit.val : Rat)
  /-- After establishment the RTO an outstanding position's last send recorded is at most
  the RTO now: the send recorded the RTO in force, a timer expiry only raises it (capped), and
  an RTT sample resets both (RFC 6298 sections 2, 5.5); the drop to 3 s at establishment
  (RFC 6298 section 5.7) comes before any position past the SYN is outstanding. -/
  last_send_rto     : HasFourTuple row.state → established inc.agreed inc.proto = true →
    ∀ y t0 r0, outstanding (sndState inc.agreed inc.proto) y = true →
      lastSend tcpEndpointConfig.rto inc.agreed (entries inc.log) y = some (t0, r0) →
      r0 ≤ (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).rto
  karn_sync         : HasFourTuple row.state →
    (row.karn.active = true →
      let tr := entries inc.log
      row.send.una.val < row.karn.seq.val ∧ row.karn.seq.val ≤ row.send.max.val ∧
      ∃ i s n, i < tr.length ∧ tr[i]? = some (.sent s n) ∧
        s.t = row.karn.sent_at.val ∧
        streamSend inc.agreed (proj (tr.take i)) s.seg = true ∧
        sentOnce inc.agreed tr i s ∧
        occupies s.seg (UInt32.ofNat (row.karn.seq.val - 1)) = true) ∧
    (row.agreed.stamps = .Off → row.karn.active = false →
      let tr := entries inc.log
      ∀ i s n, i < tr.length → tr[i]? = some (.sent s n) →
        streamSend inc.agreed (proj (tr.take i)) s.seg = true →
        sentOnce inc.agreed tr i s →
        ∀ y : Nat, row.send.una.val ≤ y → y < row.send.max.val →
          occupies s.seg (UInt32.ofNat y) = true →
          (∃ k t r, i < k ∧ k < tr.length ∧ tr[k]? = some (.rtt t r)) ∨
          (∃ k e, i < k ∧ k < tr.length ∧ tr[k]? = some e ∧
            match e with
            | .lossDetected _ _ | .timerExpired _ => True
            | .sent z _ => ∃ y', retransmits inc.agreed (proj (tr.take k)) z.seg y' = true
            | _ => False)) ∧
    (row.karn.active = true → row.agreed.stamps = .Off)
  sent_before       : HasFourTuple row.state →
    ∀ y : Nat, textStart row ≤ y →
      y < min (textStart row + row.send_buffer.len.val) (row.send.una.val + 2147483648) →
      TcpProtoSpec.sentBefore inc.agreed inc.proto (UInt32.ofNat y) =
        decide (y < row.send.max.val)
  written_eq        : HasFourTuple row.state →
    TcpProtoSpec.written (entries inc.log) =
      TcpProtoSpec.sentNew inc.agreed (entries inc.log) +
        (textStart row + row.send_buffer.len.val - max row.send.max.val (textStart row))
  send_buf_bytes    : HasFourTuple row.state →
    let s := sendStream (entries inc.log)
    let finAcked : Nat :=
      match row.send.fin with
      | .Sent at' => if at'.val < row.send.una.val then 1 else 0
      | _ => 0
    let off := textStart row - (row.send.iss.val + 1) - finAcked
    s.length = off + row.send_buffer.len.val ∧
    ∀ k, k < row.send_buffer.len.val →
      s[off + k]? = some (ringByteAt lwB row.send_buffer k)
  recv_buf_bytes    : HasFourTuple row.state → row.state ≠ .SynSent →
    let delivered := (receivedStream (entries inc.log)).length
    rcvdData inc.agreed inc.proto = delivered + row.recv_buffer.len.val ∧
    row.recv.next.val - (if row.recv.fin then 1 else 0) =
      row.recv.irs.val + 1 + rcvdData inc.agreed inc.proto ∧
    (row.recv_cold.urgent_signaled = true → row.recv.fin = false →
      row.recv_cold.consumed.val = row.recv.irs.val + 1 + delivered) ∧
    ∀ k, k < row.recv_buffer.len.val →
      let b := ringByteAt lwB row.recv_buffer k
      (peerOctets inc.agreed inc.proto)[delivered + k]? = some (some b) ∧
      (delivered + k, b) ∈ acceptedBytes inc.agreed inc.proto
  recv_early_bytes  : HasFourTuple row.state → row.state ≠ .SynSent →
    ∀ r ∈ TcpLayerSackInv.boardOf (lwE.view row.early.rows) row.early.len,
      ∀ p, r.1 ≤ p → p < r.2 →
        let k := row.recv_buffer.len.val + (p - row.recv.next.val)
        let b := ringByteAt lwB row.recv_buffer k
        (recvOctets inc.agreed inc.proto).held.lookup (UInt32.ofNat p) = some b ∧
        (p - (row.recv.irs.val + 1), b) ∈ acceptedBytes inc.agreed inc.proto
  /-- Every out-of-order run starts above RCV.NXT: the in-order advance drops
  the runs it reaches, and new runs are held only above RCV.NXT. -/
  early_above_next  : HasFourTuple row.state →
    ∀ r ∈ TcpLayerSackInv.boardOf (lwE.view row.early.rows) row.early.len,
      row.recv.next.val < r.1
  /-- A queued FIN is backed by a retained run ending at its position. -/
  kept_fin_backed : HasFourTuple row.state → (keptPeerFin row).isSome = true →
    ∃ r ∈ TcpLayerSackInv.boardOf (lwE.view row.early.rows) row.early.len,
      r.2 = row.recv_cold.early_fin.val
  /-- RCV.UP never falls below IRS + 1, and while no urgent report is
  outstanding the peer's urgent pointer is within the data already delivered. -/
  rx_urgent_floor   : HasFourTuple row.state → row.state ≠ .SynSent → row.recv.fin = false →
    row.recv.irs.val + 1 ≤ row.recv.urgent.val ∧
    (row.recv_cold.urgent_signaled = false →
      ∀ v, rcvUpOffset inc.agreed inc.proto = some v →
        v ≤ (receivedStream (entries inc.log)).length)
  /-- Before ESTABLISHED, crossing SYNs whose options are not settled yet carry our
  window scale offer (every SYN we send offers it), and with timestamps agreed both
  SYNs offered timestamps (RFC 7323 sections 2.2 and 3.2). -/
  crossing_offers   : HasFourTuple row.state → established inc.agreed inc.proto = false →
    TcpProtoSpec.crossingSyns inc.proto = true → TcpProtoSpec.crossingOptionsSettled inc.proto = false →
    (TcpProtoSpec.ourSyns inc.proto).any (fun s => !s.wsValues.isEmpty) = true ∧
    (row.agreed.stamps = .On →
      (TcpProtoSpec.peerSyns inc.proto).any (fun s => !s.tsValues.isEmpty) = true ∧
      (TcpProtoSpec.ourSyns inc.proto).any (fun s => !s.tsValues.isEmpty) = true)
  /-- In the SYN-RECEIVED of a simultaneous open (our initial SYN was sent), until
  the crossed SYN,ACK settles the options, our SYNs carried a Timestamps option
  exactly when the offer pinned for this handshake is on (RFC 7323 section 3.2). -/
  syn_recv_crossing_offer : row.state = .SynReceived → row.send_cold.crossing ≠ .Settled →
    (TcpProtoSpec.ourSyns inc.proto).any (·.isInitialSyn) = true →
    (TcpProtoSpec.ourSyns inc.proto).any (fun s => !s.tsValues.isEmpty) =
      TcpLayerUser.connSynTimestampOffer row
  /-- FIN-WAIT-1 or CLOSING before our SYN is acknowledged: the FIN has gone.
  CLOSE in SYN-RECEIVED queues the FIN and stays there until it is sent
  (`after_fin_sent`) or the SYN is acknowledged (RFC 9293 section 3.10.4), and
  CLOSING is entered only from FIN-WAIT-1. -/
  syn_unacked_fin_sent : HasFourTuple row.state → row.send.una = row.send.iss →
    (row.state = .FinWait1 ∨ row.state = .Closing) → row.send.fin ≠ conn.Fin.Queued
  /-- Until the peer's FIN is taken, a FIN kept ahead of RCV.NXT lies below the
  right window edge: `hold_fin` keeps one only inside the window, the edge never
  falls, and a new incarnation starts with none kept (RFC 9293 section 3.10.7.4);
  in SYN-SENT no segment is held. -/
  early_fin_below_edge : HasFourTuple row.state → row.recv.fin = false →
    row.recv_cold.early_fin = seq.FAR ∨
      (row.state ≠ .SynSent ∧ row.recv_cold.early_fin.val < row.recv.edge.val)
  /-- Outside SYN-SENT and before our SYN is acknowledged, without crossing SYNs every SYN
  of ours is a `<SYN,ACK>` (SYN-RECEIVED is entered from SYN-SENT only by a crossing `<SYN>`,
  RFC 9293 section 3.10.7.3), and it carries a Window Scale option exactly when scaling is
  agreed on the row (RFC 7323 section 2.2: the `<SYN,ACK>` answers the peer's offer). -/
  syn_unacked_syn_acks : HasFourTuple row.state → row.send.una = row.send.iss →
    row.state ≠ .SynSent → TcpProtoSpec.crossingSyns inc.proto = false →
    ∀ s ∈ TcpProtoSpec.ourSyns inc.proto, s.isSynAck = true ∧
      (s.wsValues.isEmpty = true ↔ row.agreed.scaling = conn.Scaling.Off)
  /-- Our first SYN,ACK went after SYN-SENT and carried a Timestamps option exactly when the
  agreement has them: only `agree` (the accept of a LISTEN SYN, or a SYN in SYN-SENT) sets
  them, before any SYN,ACK of ours, and nothing changes them after (RFC 7323 section 3.2). -/
  syn_ack_ts_stamps : HasFourTuple row.state →
    ∀ s, (TcpProtoSpec.ourSyns inc.proto).find? (·.isSynAck) = some s →
      row.state ≠ .SynSent ∧
      (!s.tsValues.isEmpty) = (match row.agreed.stamps with | .On => true | .Off => false)
  /-- In SYN-SENT RCV.NXT and the right edge are where OPEN put them (`seq.CYCLE`): our SYN
  carries no ACK, so sending it offers no window that moves the edge (output.rs `sent`). -/
  syn_sent_edge : row.state = .SynSent → row.recv.next = seq.CYCLE ∧ row.recv.edge = row.recv.next
  /-- Before any SYN of ours on a passive open, the Timestamps agreement is the offer in
  effect when the first peer SYN was accepted together with that SYN's option (RFC 7323
  section 3.2): `agree` at the listener's accept sets it, and nothing changes it before
  our `<SYN,ACK>`. -/
  syn_ack_ts_offer : HasFourTuple row.state → row.send.una = row.send.iss →
    row.state ≠ .SynSent → TcpProtoSpec.ourSyns inc.proto = [] →
    ∀ syn, TcpProtoSpec.peerInitialSyn inc.proto = some syn →
      ∃ pre e, (prefixes (entries inc.log)).find? synTakenPe = some (pre, e) ∧
        (match row.agreed.stamps with | .On => true | .Off => false) =
          (tsOfferSetting inc.agreed pre inc.start.isReopened && !syn.tsValues.isEmpty)
  /-- The arrivals still waiting for our acknowledgment left RCV.NXT where it has not moved
  back from and less than half a cycle before the right edge (`UnackedRxLe`). -/
  unacked_rx_le : UnackedRxLe row.state row.recv.next.val row.recv.edge.val inc.agreed inc.proto
  /-- Every congestion or CWR response trigger in the log is followed by its record
  (`StreamClosed`). -/
  stream_closed : StreamClosed (network inc.pair) inc.agreed (entries inc.log)
  /-- The run at `early_last` holds every octet of the newest segment at or past RCV.NXT that
  did not advance the Acknowledgment Number: `hold_early` names the run it adds or merges the
  segment into (RFC 2018 section 4, the first SACK block; call 21 of the 2026-12-03 rulings). -/
  early_last_newest : EarlyLastNewest lwE row inc

/-- `syn_ack_ts_offer` for a row with the old row's state, SND.UNA, ISS and Timestamps
agreement after a step that appends entries and keeps our SYNs and the first accepted peer SYN. -/
theorem syn_ack_ts_offer_of_append' {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c row : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (hm : RowMatchesInc lwB lwE l nm c inc) (hft0 : HasFourTuple row.state → HasFourTuple c.state)
    (hns0 : row.state ≠ .SynSent → c.state ≠ .SynSent)
    (hag : row.agreed.stamps = c.agreed.stamps) (hu : row.send.una = c.send.una)
    (hi : row.send.iss = c.send.iss)
    (hos : TcpProtoSpec.ourSyns inc'.proto = TcpProtoSpec.ourSyns inc.proto)
    (hpi : TcpProtoSpec.peerInitialSyn inc'.proto = TcpProtoSpec.peerInitialSyn inc.proto)
    (hent : ∃ X, entries inc'.log = entries inc.log ++ X) :
    HasFourTuple row.state → row.send.una = row.send.iss →
    row.state ≠ .SynSent → TcpProtoSpec.ourSyns inc'.proto = [] →
    ∀ syn, TcpProtoSpec.peerInitialSyn inc'.proto = some syn →
      ∃ pre e, (prefixes (entries inc'.log)).find? synTakenPe = some (pre, e) ∧
        (match row.agreed.stamps with | .On => true | .Off => false) =
          (tsOfferSetting inc'.agreed pre inc'.start.isReopened && !syn.tsValues.isEmpty) := by
  intro hft hun hns hnil syn hp
  replace hft := hft0 hft
  replace hns := hns0 hns
  rw [hu, hi] at hun
  rw [hos] at hnil
  rw [hpi] at hp
  obtain ⟨pre, e, hf, hv⟩ := hm.syn_ack_ts_offer hft hun hns hnil syn hp
  obtain ⟨X, hX⟩ := hent
  refine ⟨pre, e, by rw [hX]; exact synTaken_find_append hf, ?_⟩
  rw [hag]
  simpa only [tsOfferSetting] using hv

theorem syn_ack_ts_offer_of_append {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c row : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (hm : RowMatchesInc lwB lwE l nm c inc) (hst : row.state = c.state)
    (hag : row.agreed.stamps = c.agreed.stamps) (hu : row.send.una = c.send.una)
    (hi : row.send.iss = c.send.iss)
    (hos : TcpProtoSpec.ourSyns inc'.proto = TcpProtoSpec.ourSyns inc.proto)
    (hpi : TcpProtoSpec.peerInitialSyn inc'.proto = TcpProtoSpec.peerInitialSyn inc.proto)
    (hent : ∃ X, entries inc'.log = entries inc.log ++ X) :
    HasFourTuple row.state → row.send.una = row.send.iss →
    row.state ≠ .SynSent → TcpProtoSpec.ourSyns inc'.proto = [] →
    ∀ syn, TcpProtoSpec.peerInitialSyn inc'.proto = some syn →
      ∃ pre e, (prefixes (entries inc'.log)).find? synTakenPe = some (pre, e) ∧
        (match row.agreed.stamps with | .On => true | .Off => false) =
          (tsOfferSetting inc'.agreed pre inc'.start.isReopened && !syn.tsValues.isEmpty) :=
  syn_ack_ts_offer_of_append' hm (fun h => hst ▸ h) (fun h => hst ▸ h) hag hu hi hos hpi hent

/-- `syn_ack_ts_offer` holds while we have sent a SYN. -/
theorem syn_ack_ts_offer_of_ourSyns_ne {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc' : Inc Msg}
    (hne : TcpProtoSpec.ourSyns inc'.proto ≠ []) :
    HasFourTuple row.state → row.send.una = row.send.iss →
    row.state ≠ .SynSent → TcpProtoSpec.ourSyns inc'.proto = [] →
    ∀ syn, TcpProtoSpec.peerInitialSyn inc'.proto = some syn →
      ∃ pre e, (prefixes (entries inc'.log)).find? synTakenPe = some (pre, e) ∧
        (match row.agreed.stamps with | .On => true | .Off => false) =
          (tsOfferSetting inc'.agreed pre inc'.start.isReopened && !syn.tsValues.isEmpty) :=
  fun _ _ _ hnil => absurd hnil hne

/-- `syn_ack_ts_offer` holds before any peer SYN is accepted. -/
theorem syn_ack_ts_offer_of_peer_none {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc' : Inc Msg}
    (hnone : TcpProtoSpec.peerInitialSyn inc'.proto = none) :
    HasFourTuple row.state → row.send.una = row.send.iss →
    row.state ≠ .SynSent → TcpProtoSpec.ourSyns inc'.proto = [] →
    ∀ syn, TcpProtoSpec.peerInitialSyn inc'.proto = some syn →
      ∃ pre e, (prefixes (entries inc'.log)).find? synTakenPe = some (pre, e) ∧
        (match row.agreed.stamps with | .On => true | .Off => false) =
          (tsOfferSetting inc'.agreed pre inc'.start.isReopened && !syn.tsValues.isEmpty) :=
  fun _ _ _ _ syn hp => by rw [hnone] at hp; cases hp

/-- A step whose processed arrivals are the old ones appends no taken arrival. -/
theorem unacked_quiet_of_rxProc {p p' X : List TcpProtoSpec.Event} (hX : p' = p ++ X)
    (h : (TcpProtoSpec.rxs p').filter (fun r => r.d.action == .process) =
      (TcpProtoSpec.rxs p).filter (fun r => r.d.action == .process)) :
    ∀ r, TcpProtoSpec.Event.received r ∈ X → r.taken = false := by
  intro r hr
  subst hX
  unfold TcpProtoSpec.rxs at h
  rw [List.filterMap_append, List.filter_append] at h
  have hl := congrArg List.length h
  rw [List.length_append] at hl
  have hnil : (List.filterMap TcpProtoSpec.Event.rx? X).filter (fun r => r.d.action == .process) = [] :=
    List.eq_nil_of_length_eq_zero (by omega)
  have hmem : r ∈ List.filterMap TcpProtoSpec.Event.rx? X := List.mem_filterMap.mpr ⟨_, hr, rfl⟩
  have hnp : ¬ ((r.d.action == .process) = true) := fun hp => by
    have hin := (List.mem_filter (p := fun r : TcpProtoSpec.Rx => r.d.action == .process)).mpr ⟨hmem, hp⟩
    rw [hnil] at hin
    cases hin
  unfold TcpProtoSpec.Rx.taken
  simp only [Bool.not_eq_true] at hnp
  rw [hnp, Bool.and_false]

theorem needsAck_taken {a : Agreed} {p : List TcpProtoSpec.Event} {x : TcpProtoSpec.Rx}
    (h : TcpProtoSpec.needsAck a p x = true) : x.taken = true := by
  unfold TcpProtoSpec.needsAck at h
  exact (Bool.and_eq_true _ _ |>.mp h).1

/-- `UnackedRxLe` after a step that appends the events `X`: out of SYN-SENT the Agreed stays,
RCV.NXT does not move back and the right edge does not move forward (`hold`); in SYN-SENT no
old arrival is taken; each arrival of `X` still waiting for an acknowledgment is `hnew`. -/
theorem unackedRxLe_append {st st' : conn.State} {nx nx' ed ed' : Nat} {a a' : Agreed}
    {p X : List TcpProtoSpec.Event} (h : UnackedRxLe st nx ed a p)
    (hft0 : HasFourTuple st' → HasFourTuple st) (hss : st' = .SynSent → st = .SynSent)
    (hold : st ≠ .SynSent → a' = a ∧ nx ≤ nx' ∧ ed' ≤ ed)
    (hXq : st' = .SynSent → ∀ r, TcpProtoSpec.Event.received r ∈ X → r.taken = false)
    (hnew : HasFourTuple st' → ∀ j rx q, p.length + j < (p ++ X).length →
      X[j]? = some (.received rx) →
      TcpProtoSpec.needsAck a' ((p ++ X).take (p.length + j)) rx = true →
      TcpProtoSpec.receiveArrival a' ((p ++ X).take (p.length + j))
        (TcpProtoSpec.receiveState a' ((p ++ X).take (p.length + j))) rx = some q →
      (∀ k t, p.length + j < k → k < (p ++ X).length → (p ++ X)[k]? = some (.sent t) →
        TcpProtoSpec.acksRx a' ((p ++ X).take (p.length + j)) rx t = false) →
      ∃ n, q.next = UInt32.ofNat n ∧ n ≤ nx' ∧ ed' < n + 2 ^ 31) :
    UnackedRxLe st' nx' ed' a' (p ++ X) := by
  intro hft'
  obtain ⟨hS, hU⟩ := h (hft0 hft')
  refine ⟨fun hs' rx hr => ?_, ?_⟩
  · rcases List.mem_append.mp hr with hr | hr
    · exact hS (hss hs') rx hr
    · exact hXq hs' rx hr
  · intro idx rx q hlt hidx hneeds hra hno
    by_cases hi : idx < p.length
    · have htake : (p ++ X).take idx = p.take idx := List.take_append_of_le_length (Nat.le_of_lt hi)
      rw [htake] at hneeds hra hno
      rw [List.getElem?_append_left hi] at hidx
      by_cases hsyn : st = .SynSent
      · exfalso
        have ht := needsAck_taken hneeds
        rw [hS hsyn rx (List.mem_of_getElem? hidx)] at ht
        cases ht
      · obtain ⟨hag, hnx, hed⟩ := hold hsyn
        subst hag
        obtain ⟨n, h1, h2, h3⟩ := hU idx rx q hi hidx hneeds hra
          (fun k t hik hk hkt => hno k t hik (by rw [List.length_append]; omega)
            (by rw [List.getElem?_append_left hk]; exact hkt))
        exact ⟨n, h1, Nat.le_trans h2 hnx, Nat.lt_of_le_of_lt hed h3⟩
    · obtain ⟨j, rfl⟩ : ∃ j, idx = p.length + j := ⟨idx - p.length, by omega⟩
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left] at hidx
      exact hnew hft' j rx q hlt hidx hneeds hra hno

/-- `UnackedRxLe` after a step that appends events with no taken arrival. -/
theorem unackedRxLe_quiet {st st' : conn.State} {nx nx' ed ed' : Nat} {a a' : Agreed}
    {p p' : List TcpProtoSpec.Event} (h : UnackedRxLe st nx ed a p)
    (hft0 : HasFourTuple st' → HasFourTuple st) (hss : st' = .SynSent → st = .SynSent)
    (hold : st ≠ .SynSent → a' = a ∧ nx ≤ nx' ∧ ed' ≤ ed) (X : List TcpProtoSpec.Event)
    (hp : p' = p ++ X) (hX : ∀ r, TcpProtoSpec.Event.received r ∈ X → r.taken = false) :
    UnackedRxLe st' nx' ed' a' p' := by
  subst hp
  exact unackedRxLe_append h hft0 hss hold (fun _ => hX) (fun _ j rx _ _ hx hn _ _ => by
    have ht := needsAck_taken hn
    rw [hX rx (List.mem_of_getElem? hx)] at ht
    cases ht)

/-- `UnackedRxLe` for the same state, RCV.NXT, right edge, Agreed and events. -/
theorem unackedRxLe_congr {st st' : conn.State} {nx nx' ed ed' : Nat} {a a' : Agreed}
    {p p' : List TcpProtoSpec.Event} (h : UnackedRxLe st nx ed a p) (hst : st' = st)
    (hnx : nx' = nx) (hed : ed' = ed) (hag : a' = a) (hp : p' = p) :
    UnackedRxLe st' nx' ed' a' p' := by
  subst hst hnx hed hag hp
  exact h

/-- `UnackedRxLe` for a log with no protocol events. -/
theorem unackedRxLe_nil (st : conn.State) (nx ed : Nat) (a : Agreed) :
    UnackedRxLe st nx ed a [] :=
  fun _ => ⟨fun _ _ hr => absurd hr List.not_mem_nil, fun _ _ _ hlt => absurd hlt (Nat.not_lt_zero _)⟩

theorem withPrefixAux_snoc_inv (acc p : List TcpProtoSpec.Event) (e : TcpProtoSpec.Event) :
    TcpProtoSpec.withPrefixAux acc (p ++ [e]) =
      TcpProtoSpec.withPrefixAux acc p ++ [(acc ++ p, e)] := by
  induction p generalizing acc with
  | nil => simp [TcpProtoSpec.withPrefixAux]
  | cons u p ih =>
    simp only [List.cons_append, TcpProtoSpec.withPrefixAux]
    rw [ih (acc ++ [u])]
    simp [List.append_assoc]

theorem receiveState_snoc_inv (a : Agreed) (p : List TcpProtoSpec.Event) (e : TcpProtoSpec.Event) :
    TcpProtoSpec.receiveState a (p ++ [e]) =
      TcpProtoSpec.receiveStep a (TcpProtoSpec.receiveState a p) (p, e) := by
  unfold TcpProtoSpec.receiveState TcpProtoSpec.withPrefix
  rw [withPrefixAux_snoc_inv, List.foldl_append]
  simp

/-- Events other than arrivals keep RCV.NXT of the protocol's receive state. -/
theorem receiveState_next_append_nonrx (a : Agreed) (p Y : List TcpProtoSpec.Event)
    (hY : ∀ r, TcpProtoSpec.Event.received r ∈ Y → False) :
    (TcpProtoSpec.receiveState a (p ++ Y)).map (·.next) =
      (TcpProtoSpec.receiveState a p).map (·.next) := by
  induction Y using List.reverseRecOn with
  | nil => simp
  | append_singleton Y e ih =>
    have ih' := ih (fun r h => hY r (List.mem_append_left _ h))
    rw [← List.append_assoc, receiveState_snoc_inv]
    cases e
    case received r => exact (hY r (by simp)).elim
    all_goals
      simp only [TcpProtoSpec.receiveStep]
      cases hs : TcpProtoSpec.receiveState a (p ++ Y) <;> simp_all

/-- `UnackedRxLe` after an arrival `x` followed by events other than arrivals: the new row's
RCV.NXT is the protocol's (`hrs`) and its right edge is less than half a cycle past it
(`hwin`); out of SYN-SENT before, the Agreed stays, RCV.NXT does not move back and the right
edge does not move forward (`hold`). -/
theorem unackedRxLe_arrival {st st' : conn.State} {nx nx' ed ed' : Nat} {a a' : Agreed}
    {p p' : List TcpProtoSpec.Event} (h : UnackedRxLe st nx ed a p)
    (hft0 : HasFourTuple st' → HasFourTuple st) (hss : st' = .SynSent → st = .SynSent)
    (hold : st ≠ .SynSent → a' = a ∧ nx ≤ nx' ∧ ed' ≤ ed)
    (x : TcpProtoSpec.Rx) (Y : List TcpProtoSpec.Event) (hp : p' = p ++ [.received x] ++ Y)
    (hY : ∀ r, TcpProtoSpec.Event.received r ∈ Y → False)
    (hxq : st' = .SynSent → x.taken = false)
    (hrs : HasFourTuple st' → x.taken = true → ∃ rs,
      TcpProtoSpec.receiveState a' (p ++ [.received x] ++ Y) = some rs ∧ rs.next = UInt32.ofNat nx')
    (hwin : HasFourTuple st' → ed' < nx' + 2 ^ 31) :
    UnackedRxLe st' nx' ed' a' p' := by
  have hp' : p' = p ++ ([.received x] ++ Y) := by rw [hp, List.append_assoc]
  rw [hp']
  refine unackedRxLe_append h hft0 hss hold (fun hs r hr => ?_) ?_
  · rcases List.mem_append.mp hr with hr | hr
    · simp only [List.mem_singleton, TcpProtoSpec.Event.received.injEq] at hr
      subst hr
      exact hxq hs
    · exact (hY r hr).elim
  · intro hft j rx q _ hx hn hra _
    cases j with
    | zero =>
      simp only [List.singleton_append, List.getElem?_cons_zero, Option.some.injEq,
        TcpProtoSpec.Event.received.injEq] at hx
      subst hx
      have htake : (p ++ ([TcpProtoSpec.Event.received x] ++ Y)).take (p.length + 0) = p := by
        simp
      rw [htake] at hn hra
      obtain ⟨rs, hrs1, hrs2⟩ := hrs hft (needsAck_taken hn)
      have hmap := receiveState_next_append_nonrx a' (p ++ [.received x]) Y hY
      rw [hrs1, receiveState_snoc_inv] at hmap
      simp only [TcpProtoSpec.receiveStep, hra, Option.map_some] at hmap
      refine ⟨nx', ?_, Nat.le_refl _, hwin hft⟩
      rw [← hrs2]
      exact (Option.some.inj hmap).symm
    | succ j =>
      simp only [List.singleton_append, List.getElem?_cons_succ] at hx
      exact (hY rx (List.mem_of_getElem? hx)).elim

/-- `UnackedRxLe` right after the first processed arrival of a log with none processed before,
a SYN that leaves RCV.NXT at SEG.SEQ + 1 (where the default before it puts it), in a state
other than SYN-SENT: it needs no acknowledgment of its own. -/
theorem unackedRxLe_first_syn {st : conn.State} {nx ed : Nat} {a' : Agreed} {p : List Event}
    {x : Rx} {qd : List UInt32} {fn : Option UInt32} {fd : Bool} (hnp : ∀ r ∈ TcpProtoSpec.rxs p, r.d.action ≠ .process)
    (hnone : TcpProtoSpec.receiveState a' p = none)
    (hrs : receiveState a' (p ++ [.received x]) =
      some { next := x.seg.header.seq + 1, queued := qd, fin := fn, finDone := fd })
    (hst : st ≠ .SynSent) :
    UnackedRxLe st nx ed a' (p ++ [.received x]) := by
  intro _
  refine ⟨fun h => absurd h hst, fun idx rx q hlt hidx hn _ _ => ?_⟩
  have htk := needsAck_taken hn
  have hlt' : idx < p.length + 1 := by simpa using hlt
  by_cases hi : idx < p.length
  · exfalso
    rw [List.getElem?_append_left hi] at hidx
    have hmem : rx ∈ TcpProtoSpec.rxs p :=
      List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hidx, rfl⟩
    have hproc : rx.d.action = .process := by
      unfold Rx.taken at htk
      simp only [Bool.and_eq_true, beq_iff_eq] at htk
      exact htk.2
    exact hnp rx hmem hproc
  · have h0 : idx = p.length := by omega
    subst h0
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hidx
    simp only [List.getElem?_cons_zero, Option.some.injEq, Event.received.injEq] at hidx
    subst rx
    rw [List.take_left] at hn
    have hs := receiveState_snoc_inv a' p (.received x)
    rw [hrs, hnone] at hs
    have hlt_self : lt32 (x.seg.header.seq + 1) (x.seg.header.seq + 1) = false := by
      rw [← TcpProtoSpec.SerialEquivalence.lt32_eq]
      unfold TcpProtoSpec.Before.lt32
      simp
    unfold needsAck at hn
    rw [hnone] at hn
    cases hra : receiveArrival a' p none x with
    | none => rw [hra] at hn; simp at hn
    | some q' =>
      rw [hra] at hn
      simp only [receiveStep, hra, Option.map_some, Option.some.injEq] at hs
      have hnx : q'.next = x.seg.header.seq + 1 := by
        have := congrArg ReceiveState.next hs
        simpa using this.symm
      simp only [Option.map_none, Option.getD_none, hnx, hlt_self, Bool.and_false] at hn
      cases hn

/-- `syn_ack_ts_stamps` for a row with the old row's state and Timestamps agreement after a
step that sends no SYN. -/
theorem syn_ack_ts_stamps_of_same {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c row : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (hm : RowMatchesInc lwB lwE l nm c inc) (hst : row.state = c.state)
    (hag : row.agreed.stamps = c.agreed.stamps)
    (hsyns : TcpProtoSpec.ourSyns inc'.proto = TcpProtoSpec.ourSyns inc.proto) :
    HasFourTuple row.state →
      ∀ s, (TcpProtoSpec.ourSyns inc'.proto).find? (·.isSynAck) = some s →
        row.state ≠ .SynSent ∧
        (!s.tsValues.isEmpty) = (match row.agreed.stamps with | .On => true | .Off => false) := by
  intro hft s hf
  rw [hsyns] at hf
  rw [hst] at hft ⊢
  rw [hag]
  exact hm.syn_ack_ts_stamps hft s hf

/-- `syn_ack_ts_stamps` for a row past SYN-SENT with the old row's Timestamps agreement after a
step that sends no SYN. -/
theorem syn_ack_ts_stamps_of_live {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c row : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (hm : RowMatchesInc lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hns : row.state ≠ .SynSent) (hag : row.agreed.stamps = c.agreed.stamps)
    (hsyns : TcpProtoSpec.ourSyns inc'.proto = TcpProtoSpec.ourSyns inc.proto) :
    HasFourTuple row.state →
      ∀ s, (TcpProtoSpec.ourSyns inc'.proto).find? (·.isSynAck) = some s →
        row.state ≠ .SynSent ∧
        (!s.tsValues.isEmpty) = (match row.agreed.stamps with | .On => true | .Off => false) := by
  intro _ s hf
  rw [hsyns] at hf
  rw [hag]
  exact ⟨hns, (hm.syn_ack_ts_stamps hft s hf).2⟩

/-- `syn_ack_ts_stamps` holds while we have sent no SYN. -/
theorem syn_ack_ts_stamps_of_nil {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc' : Inc Msg}
    (hsyns : TcpProtoSpec.ourSyns inc'.proto = []) :
    HasFourTuple row.state →
      ∀ s, (TcpProtoSpec.ourSyns inc'.proto).find? (·.isSynAck) = some s →
        row.state ≠ .SynSent ∧
        (!s.tsValues.isEmpty) = (match row.agreed.stamps with | .On => true | .Off => false) := by
  intro _ s hf
  rw [hsyns] at hf
  cases hf

/-- A SYN-SENT row has sent no SYN,ACK, so `syn_ack_ts_stamps` holds for any row after a step
that sends no SYN. -/
theorem syn_ack_ts_stamps_of_synSent {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn Bf Rn} {row : conn.Conn Bf Rn}
    {inc inc' : Inc Msg}
    (hm : RowMatchesInc lwB lwE l nm c inc) (hst : c.state = .SynSent)
    (hsyns : TcpProtoSpec.ourSyns inc'.proto = TcpProtoSpec.ourSyns inc.proto) :
    HasFourTuple row.state →
      ∀ s, (TcpProtoSpec.ourSyns inc'.proto).find? (·.isSynAck) = some s →
        row.state ≠ .SynSent ∧
        (!s.tsValues.isEmpty) = (match row.agreed.stamps with | .On => true | .Off => false) := by
  intro _ s hf
  rw [hsyns] at hf
  exact ((hm.syn_ack_ts_stamps (by rw [hst]; trivial) s hf).1 hst).elim

/-- Crossing SYNs include a processed peer SYN. -/
theorem peerSyn_isSome_of_crossingSyns {p : List TcpProtoSpec.Event}
    (h : TcpProtoSpec.crossingSyns p = true) : (TcpProtoSpec.peerSyn p).isSome = true := by
  unfold TcpProtoSpec.crossingSyns at h
  rw [Bool.and_eq_true] at h
  obtain ⟨r, hr, hp⟩ := List.any_eq_true.mp h.2
  unfold TcpProtoSpec.peerSyn
  rw [Option.isSome_iff_ne_none, Ne, List.find?_eq_none]
  intro none
  apply none r hr
  simp only [TcpProtoSpec.Segment.isInitialSyn, Bool.and_eq_true] at hp
  simp [TcpProtoSpec.Segment.isSyn, hp.1.1, hp.2]

/-- `crossing_offers` for a row with the same state and agreed options against a
log with the same SYN observers. -/
theorem crossingOffers_of_same {Bf Rn : Type} {row row' : conn.Conn Bf Rn}
    {a a' : TcpProtoSpec.Agreed} {p p' : List TcpProtoSpec.Event}
    (old : HasFourTuple row.state → TcpProtoSpec.established a p = false →
      TcpProtoSpec.crossingSyns p = true → TcpProtoSpec.crossingOptionsSettled p = false →
      (TcpProtoSpec.ourSyns p).any (fun s => !s.wsValues.isEmpty) = true ∧
      (row.agreed.stamps = .On →
        (TcpProtoSpec.peerSyns p).any (fun s => !s.tsValues.isEmpty) = true ∧
        (TcpProtoSpec.ourSyns p).any (fun s => !s.tsValues.isEmpty) = true))
    (state : row'.state = row.state) (agreed : row'.agreed.stamps = row.agreed.stamps)
    (est : TcpProtoSpec.established a' p' = TcpProtoSpec.established a p)
    (crossing : TcpProtoSpec.crossingSyns p' = TcpProtoSpec.crossingSyns p)
    (settled : TcpProtoSpec.crossingOptionsSettled p' = TcpProtoSpec.crossingOptionsSettled p)
    (ours : TcpProtoSpec.ourSyns p' = TcpProtoSpec.ourSyns p)
    (peers : TcpProtoSpec.peerSyns p' = TcpProtoSpec.peerSyns p) :
    HasFourTuple row'.state → TcpProtoSpec.established a' p' = false →
      TcpProtoSpec.crossingSyns p' = true → TcpProtoSpec.crossingOptionsSettled p' = false →
      (TcpProtoSpec.ourSyns p').any (fun s => !s.wsValues.isEmpty) = true ∧
      (row'.agreed.stamps = .On →
        (TcpProtoSpec.peerSyns p').any (fun s => !s.tsValues.isEmpty) = true ∧
        (TcpProtoSpec.ourSyns p').any (fun s => !s.tsValues.isEmpty) = true) := by
  intro four e c st
  rw [state] at four
  rw [est] at e
  rw [crossing] at c
  rw [settled] at st
  rw [ours, peers, agreed]
  exact old four e c st

/-- `agreed_sack_sync` for a row with the same state and SACK agreement against
a log with the same peer SYN and the same SYNs of ours. -/
theorem agreedSackSync_of_same {Bf Rn : Type} {row row' : conn.Conn Bf Rn}
    {p p' : List TcpProtoSpec.Event}
    (old : HasFourTuple row.state → row.state ≠ .SynSent → row.state ≠ .TimeWait →
      (row.agreed.sack = conn.Sack.On ↔
        (TcpProtoSpec.peerSyn p).any (fun r => r.seg.hasSackPermitted) = true) ∧
      (row.agreed.sack = conn.Sack.On → TcpProtoSpec.ourSyns p ≠ [] →
        (TcpProtoSpec.ourSyns p).any (·.hasSackPermitted) = true))
    (state : row'.state = row.state) (sack : row'.agreed.sack = row.agreed.sack)
    (peer : TcpProtoSpec.peerSyn p' = TcpProtoSpec.peerSyn p)
    (ours : TcpProtoSpec.ourSyns p' = TcpProtoSpec.ourSyns p) :
    HasFourTuple row'.state → row'.state ≠ .SynSent → row'.state ≠ .TimeWait →
      (row'.agreed.sack = conn.Sack.On ↔
        (TcpProtoSpec.peerSyn p').any (fun r => r.seg.hasSackPermitted) = true) ∧
      (row'.agreed.sack = conn.Sack.On → TcpProtoSpec.ourSyns p' ≠ [] →
        (TcpProtoSpec.ourSyns p').any (·.hasSackPermitted) = true) := by
  intro four ns ntw
  rw [state] at four ns ntw
  rw [sack, peer, ours]
  exact old four ns ntw

/-- A received segment that is not a processed SYN keeps the peer's SYN. -/
theorem peerSyn_snoc_rx_keep (p : List TcpProtoSpec.Event) (x : TcpProtoSpec.Rx)
    (h : x.seg.isSyn = false ∨ x.d.action ≠ .process) :
    TcpProtoSpec.peerSyn (p ++ [.received x]) = TcpProtoSpec.peerSyn p := by
  have hx : (x.seg.isSyn && x.d.action == .process) = false := by
    rcases h with h | h
    · rw [h, Bool.false_and]
    · rw [beq_false_of_ne h, Bool.and_false]
  unfold TcpProtoSpec.peerSyn TcpProtoSpec.rxs
  rw [List.filterMap_append, List.find?_append]
  simp [TcpProtoSpec.Event.rx?, List.find?_cons, hx]

/-- An event that is not a received segment keeps the peer's SYN. -/
theorem peerSyn_snoc_nonRx_keep (p : List TcpProtoSpec.Event) (e : TcpProtoSpec.Event)
    (h : ∀ x, e ≠ .received x) : TcpProtoSpec.peerSyn (p ++ [e]) = TcpProtoSpec.peerSyn p := by
  cases e with
  | received x => exact absurd rfl (h x)
  | _ => unfold TcpProtoSpec.peerSyn; simp [TcpProtoSpec.rxs, List.filterMap_append, TcpProtoSpec.Event.rx?]

/-- An event that is not a sent segment keeps our SYNs. -/
theorem ourSyns_snoc_nonSent_keep (p : List TcpProtoSpec.Event) (e : TcpProtoSpec.Event)
    (h : ∀ tx, e ≠ .sent tx) : TcpProtoSpec.ourSyns (p ++ [e]) = TcpProtoSpec.ourSyns p := by
  cases e with
  | sent tx => exact absurd rfl (h tx)
  | _ => simp [TcpProtoSpec.ourSyns, TcpProtoSpec.txs, List.filterMap_append, TcpProtoSpec.Event.tx?]

/-- A sent segment without SYN keeps our SYNs. -/
theorem ourSyns_snoc_sent_keep (p : List TcpProtoSpec.Event) (tx : TcpProtoSpec.Tx)
    (h : tx.seg.isSyn = false) :
    TcpProtoSpec.ourSyns (p ++ [.sent tx]) = TcpProtoSpec.ourSyns p := by
  simp [TcpProtoSpec.ourSyns, TcpProtoSpec.txs, List.filterMap_append, TcpProtoSpec.Event.tx?, h]

/-- `syn_recv_crossing_offer` for a row with the same state, crossing marker and
pinned Timestamps offer against a log with the same SYNs of ours. -/
theorem synRecvCrossingOffer_of_same {Bf Rn : Type} {row row' : conn.Conn Bf Rn}
    {p p' : List TcpProtoSpec.Event}
    (old : row.state = .SynReceived → row.send_cold.crossing ≠ .Settled →
      (TcpProtoSpec.ourSyns p).any (·.isInitialSyn) = true →
      (TcpProtoSpec.ourSyns p).any (fun s => !s.tsValues.isEmpty) =
        TcpLayerUser.connSynTimestampOffer row)
    (state : row'.state = row.state) (crossing : row'.send_cold.crossing = row.send_cold.crossing)
    (offer : TcpLayerUser.connSynTimestampOffer row' = TcpLayerUser.connSynTimestampOffer row)
    (ours : TcpProtoSpec.ourSyns p' = TcpProtoSpec.ourSyns p) :
    row'.state = .SynReceived → row'.send_cold.crossing ≠ .Settled →
      (TcpProtoSpec.ourSyns p').any (·.isInitialSyn) = true →
      (TcpProtoSpec.ourSyns p').any (fun s => !s.tsValues.isEmpty) =
        TcpLayerUser.connSynTimestampOffer row' := by
  intro hsr hcr initial
  rw [state] at hsr
  rw [crossing] at hcr
  rw [ours] at initial
  rw [ours, offer]
  exact old hsr hcr initial

/-- Established connections using SACK repair have SACK permission in both SYNs. -/
theorem RowMatchesInc.sack_agreed_of_repair {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (matching : RowMatchesInc lwB lwE l nm row inc) (four : HasFourTuple row.state)
    (sent : row.state ≠ .SynSent) (live : row.state ≠ .TimeWait)
    (est : established inc.agreed inc.proto = true) (repair : row.congestion.repair = .Sack) :
    sackAgreed inc.proto = true := by
  have acknowledged : (sndState inc.agreed inc.proto).synAcked = true :=
    ((Bool.and_eq_true _ _).mp est).2
  have ours : ourSyns inc.proto ≠ [] := by
    intro empty
    rw [sndState_synAcked_false_of_ourSyns_nil inc.agreed inc.proto empty] at acknowledged
    cases acknowledged
  have sack := matching.repair_sack_sync four repair
  obtain ⟨peer, localPermitted⟩ := matching.agreed_sack_sync four sent live
  exact (Bool.and_eq_true _ _).mpr ⟨localPermitted sack ours, peer.mp sack⟩

/-- In the SYN-RECEIVED of a simultaneous open whose options are not settled, an
offer that is on was carried by one of our SYNs: the case `crossing_syn_ack` turns
Timestamps on in (RFC 7323 section 3.2). -/
theorem RowMatchesInc.ourSyns_ts_of_offer {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hm : RowMatchesInc lwB lwE l nm row inc)
    (hsr : row.state = .SynReceived) (hcr : row.send_cold.crossing ≠ .Settled)
    (initial : (TcpProtoSpec.ourSyns inc.proto).any (·.isInitialSyn) = true)
    (hoff : TcpLayerUser.connSynTimestampOffer row = true) :
    (TcpProtoSpec.ourSyns inc.proto).any (fun s => !s.tsValues.isEmpty) = true :=
  (hm.syn_recv_crossing_offer hsr hcr initial).trans hoff

/-- Whether slot `i` currently owns the live (last) incarnation `inc` of record
`slotRecordId i row`. -/
def ActiveRowInc {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (s : Tcp M Bf Rn Rw Ow)
    (cs : Nat → List (Inc Msg)) (l : List (CallsEv Msg))
    (i : Usize) (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
  SlotSome mem s i row ∧
  row.state ≠ .Closed ∧
  (cs (slotRecordId i row)).getLast? = some inc ∧
  RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row inc

/-- Whether some active non-Closed slot in `s` owns incarnation `inc` of record `nm`. -/
def ActiveRowOwns {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (s : Tcp M Bf Rn Rw Ow)
    (l : List (CallsEv Msg)) (nm : Nat) (inc : Inc Msg) : Prop :=
  ∃ i row, SlotSome mem s i row ∧ row.state ≠ .Closed ∧
    slotRecordId i row = nm ∧ RowMatchesInc (bufLaw laws) (runsLaw laws) l nm row inc

/-- Hot-line `COLD_TX` condition matching `Conn::refresh_cold_mask`
(`layers/tcp/src/conn.rs:1112-1121`). -/
def coldTx {Bf Rn : Type} (row : conn.Conn Bf Rn) : Bool :=
  (row.tos != 0#u8) ||
  row.hop_limit.isSome ||
  (match row.ecn.enabled with | .On => true | .Off => false) ||
  (match row.agreed.ecn with | .On => true | .Off => false) ||
  (match row.agreed.stamps with | .On => true | .Off => false) ||
  row.ecn.timer_hold ||
  row.ecn.ece_owed ||
  row.ecn.cwr_owed ||
  row.send_cold.urgent_active ||
  (row.send_cold.prev_loss_end != 0#u64) ||
  (match row.congestion.recovery with | .Fast | .Timeout => true | .None => false) ||
  ((match row.state with | .Closed | .Listen | .SynSent => false | _ => true) &&
    (row.send.window == 0#u64)) ||
  (0 < row.early.len.val) ||
  (match row.settings.algorithm with | .Reno => false | .Cubic => true)

/-- Hot-line `COLD_RX` condition matching `Conn::refresh_cold_mask`
(`layers/tcp/src/conn.rs`). -/
def coldRx {Bf Rn : Type} (row : conn.Conn Bf Rn) : Bool :=
  row.send_cold.urgent_active ||
  (row.send_cold.prev_loss_end != 0#u64) ||
  (match row.congestion.recovery with | .Fast => true | _ => false) ||
  (0 < row.sacked.len.val) ||
  row.reopen.from_tw ||
  row.retrans.r1_advised ||
  row.ecn.timer_hold ||
  (match row.agreed.ecn with | .On => true | .Off => false) ||
  (match row.settings.algorithm with | .Reno => false | .Cubic => true) ||
  row.recv_cold.urgent_signaled

/-- Sound over-approximation of `cold_mask` summary bits (`COLD_TX`, `COLD_RX`):
whenever any cold TX/RX flag is active, the corresponding hot-line bit is set
(one-way implication, since `arrive.rs:765` and `output.rs:936` may clear
`ece_owed`/`r1_advised` lazily without recomputing `cold_mask`). -/
def ColdMaskSound {Bf Rn : Type} (row : conn.Conn Bf Rn) : Prop :=
  (coldTx row = true → (row.cold_mask.val &&& conn.COLD_TX.val) ≠ 0) ∧
  (coldRx row = true → (row.cold_mask.val &&& conn.COLD_RX.val) ≠ 0)

/-- Marking `COLD_RX` (the R1 write of `retransmit_timeout`) leaves the
`COLD_DEFERRED` bit as it was. -/
theorem or_cold_rx_deferred (m : U8) :
    ((m ||| conn.COLD_RX).val &&& conn.COLD_DEFERRED.val) = (m.val &&& conn.COLD_DEFERRED.val) := by
  have hor : (m ||| conn.COLD_RX).val = m.val ||| conn.COLD_RX.val := rfl
  have hrx : conn.COLD_RX.val = 2 := by simp [conn.COLD_RX]
  have hdef : conn.COLD_DEFERRED.val = 4 := by simp [conn.COLD_DEFERRED]
  rw [hor, hrx, hdef, Nat.and_or_distrib_right]
  have h24 : (2 &&& 4 : Nat) = 0 := by decide
  rw [h24, Nat.or_zero]

/-- The last three clauses of `RowMatchesInc.ecn_sync` (the reduction window's
offsets, `reduced_until ≤ ecnReductionCeiling` and `MarkerCovers`, RFC 3168 section
6.1.2) carry to a row with the same SND.UNA, data end
(`TcpLayerTier1.eceDataEnd`), reduction ceiling, ISS and `reduced_until`, whose guard
implies the old one, and a log with the same last reduction offset, new data
sent and data acknowledged. -/
theorem reductionWindow_keep {M : Type} {una de max ru una' de' max' ru' iss iss' : Nat}
    {G G' : Prop} {a a' : Agreed}
    {tr tr' : List (Entry M)} {p p' : List Event}
    (h : ((una < ru ∨ de ≤ ru) →
      ∃ off, lastReductionOffset a tr = some off ∧
        (una < ru → sentNew a tr ≤ off ∨ ackedStreamOffset a p + (ru - una) ≤ off) ∧
        (de ≤ ru → sentNew a tr ≤ off)) ∧ ru ≤ max ∧ MarkerCovers G a tr de iss ru)
    (hl : lastReductionOffset a' tr' = lastReductionOffset a tr)
    (hs : sentNew a' tr' = sentNew a tr) (hk : ackedStreamOffset a' p' = ackedStreamOffset a p)
    (hu : una' = una) (hm : max' = max) (hr : ru' = ru) (hd : de' = de)
    (hG : G' → G) (hi : iss' = iss) :
    ((una' < ru' ∨ de' ≤ ru') →
      ∃ off, lastReductionOffset a' tr' = some off ∧
        (una' < ru' → sentNew a' tr' ≤ off ∨ ackedStreamOffset a' p' + (ru' - una') ≤ off) ∧
        (de' ≤ ru' → sentNew a' tr' ≤ off)) ∧ ru' ≤ max' ∧ MarkerCovers G' a' tr' de' iss' ru' := by
  subst hu hm hr hd hi
  obtain ⟨h9, h10, h11⟩ := h
  refine ⟨?_, h10, fun g off hoff => ?_⟩
  · rw [hl, hs, hk]
    exact h9
  · rw [hl] at hoff
    rw [hs]
    exact h11 (hG g) off hoff

/-- The old (SND.MAX) form of the reduction window clauses of
`RowMatchesInc.ecn_sync` from the data-end form: the data end is at most
SND.MAX (`TcpLayerTier1.eceDataEnd_le_max`). -/
theorem reductionWindow_of_dataEnd {M : Type} {una de max ru : Nat} {a : Agreed}
    {tr : List (Entry M)} {p : List Event} (hde : de ≤ max)
    (h7 : (una < ru ∨ de ≤ ru) → reducedThisWindow a tr = true)
    (h9 : (una < ru ∨ de ≤ ru) →
      ∃ off, lastReductionOffset a tr = some off ∧
        (una < ru → sentNew a tr ≤ off ∨ ackedStreamOffset a p + (ru - una) ≤ off) ∧
        (de ≤ ru → sentNew a tr ≤ off)) :
    ((una < ru ∨ max ≤ ru) → reducedThisWindow a tr = true) ∧
    ((una < ru ∨ max ≤ ru) →
      ∃ off, lastReductionOffset a tr = some off ∧
        (una < ru → sentNew a tr ≤ off ∨ ackedStreamOffset a p + (ru - una) ≤ off) ∧
        (max ≤ ru → sentNew a tr ≤ off)) := by
  have hg : (una < ru ∨ max ≤ ru) → (una < ru ∨ de ≤ ru) :=
    fun g => g.imp id (fun hm => Nat.le_trans hde hm)
  refine ⟨fun g => h7 (hg g), fun g => ?_⟩
  obtain ⟨off, hoff, h1, h2⟩ := h9 (hg g)
  exact ⟨off, hoff, h1, fun hm => h2 (Nat.le_trans hde hm)⟩

/-- Clauses 7 and 9 of `RowMatchesInc.ecn_sync` in their SND.MAX form, for
readers of the old guard (`reductionWindow_of_dataEnd`). -/
theorem RowMatchesInc.ecn_window_old {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hm : RowMatchesInc lwB lwE l nm row inc) (hft : HasFourTuple row.state) :
    ((row.send.una.val < row.ecn.reduced_until.val ∨
        row.send.max.val ≤ row.ecn.reduced_until.val) →
      reducedThisWindow inc.agreed (entries inc.log) = true) ∧
    ((row.send.una.val < row.ecn.reduced_until.val ∨
        row.send.max.val ≤ row.ecn.reduced_until.val) →
      ∃ off, lastReductionOffset inc.agreed (entries inc.log) = some off ∧
        (row.send.una.val < row.ecn.reduced_until.val →
          sentNew inc.agreed (entries inc.log) ≤ off ∨
          ackedStreamOffset inc.agreed inc.proto +
            (row.ecn.reduced_until.val - row.send.una.val) ≤ off) ∧
        (row.send.max.val ≤ row.ecn.reduced_until.val →
          sentNew inc.agreed (entries inc.log) ≤ off)) := by
  obtain ⟨_, _, _, _, _, _, h7, _, h9, _⟩ := hm.ecn_sync hft
  exact reductionWindow_of_dataEnd (TcpLayerTier1.eceDataEnd_le_max row.send) h7 h9

/-- The `handle_ece` guard on SND.MAX gives the guard on the data end. -/
theorem ecnGuard_of_max {una ru : Nat} {send : conn.Sending}
    (g : una < ru ∨ send.max.val ≤ ru) : una < ru ∨ (TcpLayerTier1.eceDataEnd send).val ≤ ru :=
  g.imp id (fun hm => Nat.le_trans (TcpLayerTier1.eceDataEnd_le_max send) hm)

/-- A receive, a send and a user call are no reductions (`lastReductionOffset`). -/
theorem lro_snoc_received {M : Type} (a : Agreed) (tr : List (Entry M)) (x : Rx) (m : RecvMore) :
    lastReductionOffset a (tr ++ [.received x m]) = lastReductionOffset a tr := by
  unfold lastReductionOffset; rw [TcpLayerUser.prefixes_snoc, List.foldl_append]; rfl

theorem lro_snoc_sent {M : Type} (a : Agreed) (tr : List (Entry M)) (x : Tx) (m : SendMore) :
    lastReductionOffset a (tr ++ [.sent x m]) = lastReductionOffset a tr := by
  unfold lastReductionOffset; rw [TcpLayerUser.prefixes_snoc, List.foldl_append]; rfl

theorem lro_snoc_user {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat) (c : UserCall) :
    lastReductionOffset a (tr ++ [.user t c]) = lastReductionOffset a tr := by
  unfold lastReductionOffset; rw [TcpLayerUser.prefixes_snoc, List.foldl_append]; rfl

/-- An entry other than a window cut, an expiry, a loss detection and a
congestion record is no reduction (`lastReductionOffset`). -/
theorem lro_snoc_other {M : Type} (a : Agreed) (tr : List (Entry M)) (e : Entry M)
    (h : (match e with
      | .wire (.cwndReduced _) | .timerExpired _ | .lossDetected _ _ | .congestion _ _ => False
      | _ => True)) :
    lastReductionOffset a (tr ++ [e]) = lastReductionOffset a tr := by
  unfold lastReductionOffset; rw [TcpLayerUser.prefixes_snoc, List.foldl_append]
  cases e with
  | wire ev => cases ev <;> first | exact h.elim | rfl
  | timerExpired _ => exact h.elim
  | lossDetected _ _ => exact h.elim
  | congestion _ _ => exact h.elim
  | _ => rfl

/-- An entry other than a send sends no new data (`sentNew`). -/
theorem sentNew_snoc_other {M : Type} (a : Agreed) (tr : List (Entry M)) (e : Entry M)
    (h : ∀ s m, e ≠ .sent s m) : sentNew a (tr ++ [e]) = sentNew a tr := by
  unfold sentNew; rw [TcpLayerUser.prefixes_snoc, List.map_append, List.sum_append]
  cases e <;> first | exact absurd rfl (h _ _) | simp

/-- A receive and a user call send no new data (`sentNew`). -/
theorem sentNew_snoc_rx_kept {M : Type} (a : Agreed) (tr : List (Entry M)) (x : Rx)
    (m : RecvMore) : sentNew a (tr ++ [.received x m]) = sentNew a tr := by
  unfold sentNew; rw [TcpLayerUser.prefixes_snoc, List.map_append, List.sum_append]; simp

theorem sentNew_snoc_user_kept {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat)
    (c : UserCall) : sentNew a (tr ++ [.user t c]) = sentNew a tr := by
  unfold sentNew; rw [TcpLayerUser.prefixes_snoc, List.map_append, List.sum_append]; simp

/-- The reduction-window clause of `RowMatchesInc.ecn_sync` holds of any row
when the log's last reduction is at the data sent so far (a reduction just
recorded, nothing sent since: RFC 3168 section 6.1.2). -/
theorem reductionWindow_at_sent {M : Type} {una de max ru iss : Nat} {G : Prop} {a : Agreed}
    {tr : List (Entry M)} {p : List Event}
    (hl : lastReductionOffset a tr = some (sentNew a tr)) (hru : ru ≤ max)
    (hcov : Max.max de (iss + 1) ≤ ru) :
    ((una < ru ∨ de ≤ ru) →
      ∃ off, lastReductionOffset a tr = some off ∧
        (una < ru → sentNew a tr ≤ off ∨ ackedStreamOffset a p + (ru - una) ≤ off) ∧
        (de ≤ ru → sentNew a tr ≤ off)) ∧ ru ≤ max ∧ MarkerCovers G a tr de iss ru :=
  ⟨fun _ => ⟨_, hl, fun _ => Or.inl (Nat.le_refl _), fun _ => Nat.le_refl _⟩, hru,
    fun _ off hoff => by
      rw [hl] at hoff
      cases hoff
      rw [Nat.sub_eq_zero_of_le hcov, Nat.add_zero]⟩

/-- The last two clauses of `RowMatchesInc.ecn_sync` across a send (RFC 3168
section 6.1.2): SND.UNA, `reduced_until`, the last reduction and the data
acknowledged are kept, SND.MAX and the data end (`TcpLayerTier1.eceDataEnd`)
do not shrink, the new data sent is at most the octets the data end passes
the old SND.MAX by (none once a FIN is out), and new data goes out only while
the data acknowledged plus the octets in flight is at most the data sent
before. -/
theorem reductionWindow_send {M : Type} {una de max ru de' max' iss : Nat} {G G' : Prop}
    {a : Agreed} {tr tr' : List (Entry M)} {p p' : List Event}
    (h : ((una < ru ∨ de ≤ ru) →
      ∃ off, lastReductionOffset a tr = some off ∧
        (una < ru → sentNew a tr ≤ off ∨ ackedStreamOffset a p + (ru - una) ≤ off) ∧
        (de ≤ ru → sentNew a tr ≤ off)) ∧ ru ≤ max ∧ MarkerCovers G a tr de iss ru)
    (hmax : max ≤ max') (hde : de ≤ de')
    (hl : lastReductionOffset a tr' = lastReductionOffset a tr)
    (hk : ackedStreamOffset a p' = ackedStreamOffset a p)
    (hN : sentNew a tr' ≤ sentNew a tr + (de' - max))
    (hrel : sentNew a tr < sentNew a tr' →
      ackedStreamOffset a p + (max - una) ≤ sentNew a tr)
    (hG : G' → G) (hmono : sentNew a tr ≤ sentNew a tr')
    (hdN : Max.max de' (iss + 1) ≤ Max.max de (iss + 1) + (sentNew a tr' - sentNew a tr)) :
    ((una < ru ∨ de' ≤ ru) →
      ∃ off, lastReductionOffset a tr' = some off ∧
        (una < ru → sentNew a tr' ≤ off ∨ ackedStreamOffset a p' + (ru - una) ≤ off) ∧
        (de' ≤ ru → sentNew a tr' ≤ off)) ∧ ru ≤ max' ∧ MarkerCovers G' a tr' de' iss ru := by
  obtain ⟨h, hru, h11⟩ := h
  refine ⟨fun hg => ?_, Nat.le_trans hru hmax, fun g off hoff => ?_⟩
  rotate_left
  · rw [hl] at hoff
    have := h11 (hG g) off hoff
    generalize Max.max de (iss + 1) = X at this hdN
    generalize Max.max de' (iss + 1) = X' at hdN ⊢
    omega
  obtain ⟨off, hoff, h1, h2⟩ := h (hg.imp id (fun hm => Nat.le_trans hde hm))
  refine ⟨off, by rw [hl]; exact hoff, fun hu => ?_, fun hm => ?_⟩
  · rw [hk]
    by_cases hnew : sentNew a tr < sentNew a tr'
    · have hr := hrel hnew
      rcases h1 hu with hs | ha
      · exact Or.inr (Nat.le_trans (Nat.add_le_add_left (Nat.sub_le_sub_right hru una) _)
          (Nat.le_trans hr hs))
      · exact Or.inr ha
    · rcases h1 hu with hs | ha
      · exact Or.inl (Nat.le_trans (Nat.le_of_not_lt hnew) hs)
      · exact Or.inr ha
  · have hs := h2 (Nat.le_trans hde hm)
    have h0 : de' - max = 0 := Nat.sub_eq_zero_of_le (Nat.le_trans hm hru)
    rw [h0, Nat.add_zero] at hN
    exact Nat.le_trans hN hs

/-- **A reduced window is one the marker covers** (RFC 3168 section 6.1.2,
the converse of clause 7 of `RowMatchesInc.ecn_sync`): when the log's window
is reduced (`reducedThisWindow`), `MarkerCovers` holds under its guard and the
data sent is at most the data acknowledged plus the octets from SND.UNA to the
data end, SND.UNA is below `reduced_until` or the data end is at most
`reduced_until`, so `handle_ece` does not cut a second time. -/
theorem reduced_window_guard {M : Type} {una de ru iss : Nat} {G : Prop} {a : Agreed}
    {tr : List (Entry M)} {p : List Event}
    (hcov : MarkerCovers G a tr de iss ru) (g : G)
    (hsent : sentNew a tr ≤ ackedStreamOffset a p + (de - una))
    (hred : (match lastReductionOffset a tr with
      | some off => decide (ackedStreamOffset a p < off ∨ sentNew a tr ≤ off)
      | none => false) = true) :
    una < ru ∨ de ≤ ru := by
  by_cases hde : de ≤ ru
  · exact Or.inr hde
  · left
    cases hlro : lastReductionOffset a tr with
    | none => simp [hlro] at hred
    | some off =>
      simp only [hlro, decide_eq_true_eq] at hred
      have hc := hcov g off hlro
      have hm : de ≤ max de (iss + 1) := Nat.le_max_left _ _
      generalize max de (iss + 1) = X at hc hm
      rcases hred with h | h <;> omega

/-- `reduced_window_guard` for a matched row: with ECN agreed, a reduced
window (`reducedThisWindow`) has SND.UNA below `reduced_until` or the data
end (`TcpLayerTier1.eceDataEnd`) at most `reduced_until`, given the data
sent is at most the data acknowledged plus the octets from SND.UNA to the
data end. -/
theorem RowMatchesInc.reduced_window_guard {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hm : RowMatchesInc lwB lwE l nm row inc) (hft : HasFourTuple row.state)
    (hon : row.agreed.ecn = .On)
    (hsent : sentNew inc.agreed (entries inc.log) ≤ ackedStreamOffset inc.agreed inc.proto +
      ((TcpLayerTier1.eceDataEnd row.send).val - row.send.una.val))
    (hred : reducedThisWindow inc.agreed (entries inc.log) = true) :
    row.send.una.val < row.ecn.reduced_until.val ∨
      (TcpLayerTier1.eceDataEnd row.send).val ≤ row.ecn.reduced_until.val := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h11⟩ := hm.ecn_sync hft
  have hp : proj (entries inc.log) = inc.proto := rfl
  unfold reducedThisWindow at hred
  rw [hp] at hred
  exact TcpLayerTopInv.reduced_window_guard h11 (Or.inl hon) hsent hred

end TcpLayerTopInv

namespace TcpLayerTopTimersTickSlot

open TcpLayerTopInv

/-- Native fields that the TIME-WAIT restore copies from the saved incarnation. -/
structure SavedRestoreWf (sv : conn.Incarnation) (nowv : Nat) : Prop where
  rtt_config : sv.rtt_config =
    { granularity := 1#u64, initial_rto := 1000#u64,
      minimum := 1000#u64, maximum := some 60000#u64 }
  r2_syn_ms : sv.retrans.r2_syn_ms = 180000#u64
  tx_checksum_mtu :
    (∃ pc, fictionet_proto_tcp.segment.pseudo_const sv.ends.network = ok pc ∧
      sv.tx_base_sum.val = pc.val + sv.ends.local_port.val + sv.ends.remote_port.val) ∧
    fictionet_proto_tcp.segment.max_segment_len sv.ends.network = ok sv.tx_max_len
  una_since : sv.retrans.una_since.val ≤ nowv
  outstanding_since : sv.outstanding_since.val ≤ nowv
  probe_since : sv.retrans.probe_since = seq.FAR ∨ sv.retrans.probe_since.val ≤ nowv
  probe_clear : sv.keep_alive_owed = .No
  repair_sack_sync : sv.congestion.repair = .Sack → sv.agreed.sack = .On

/-- Facts of the saved TIME-WAIT incarnation against its prior trace. The
current row supplies the settings, receive storage length and clock. -/
def ReopenBody (config : memory.Config) (key : Std.Array U8 32#usize)
    (inc prev : Inc Msg) (sv : conn.Incarnation) (settings : conn.Settings)
    (prevMax : U64) (ends : conn.Ends) (storLen nowv : Nat) : Prop :=
  let pProto := prev.proto.dropLast
  let pTr := entries prev.log.dropLast
  prev.pair = inc.pair ∧
  TcpProtoSpec.timeWait prev.agreed pProto = true ∧
  TcpProtoSpec.ended pProto = false ∧
  TcpProtoSpec.awaitingRstClose pProto = false ∧
  TcpProtoSpec.pendingAbort prev.agreed pProto = false ∧
  pTr.any TcpProtoSpec.Entry.abortCall = false ∧
  TcpProtoSpec.owedReplies prev.agreed pProto = [] ∧
  TcpProtoSpec.NoPendingEndpointObligations tcpEndpointConfig prev.agreed
    pTr prev.start.isReopened ∧
  TcpProtoSpec.connectionLive prev.agreed pTr prev.start.isReopened = true ∧
  (∃ net, network prev.pair = some net ∧
    EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 tcpEndpointConfig
      prev.agreed pTr prev.start.isReopened) ∧
  TcpProtoSpec.closing prev.agreed pProto = false ∧
  TcpProtoSpec.lastAck prev.agreed pProto = false ∧
  TcpProtoSpec.ourFinAcked prev.agreed pProto = true ∧
  pTr.any TcpProtoSpec.Entry.closeCall = true ∧
  (∃ at' : U64, sv.send.fin = conn.Fin.Sent at' ∧
    ourFinSeq pProto = some (UInt32.ofNat at'.val) ∧
    at'.val < sv.send.max.val) ∧
  prevMax = sv.send.max ∧
  seq.CYCLE.val ≤ sv.send.iss.val ∧
  sv.send.iss.val < sv.send.max.val ∧
  sv.send.max.val + 3 + seq.CYCLE.val ≤ seq.LIMIT.val ∧
  sv.send.max_window.val ≤ 1073725440 ∧
  sv.send.window.val ≤ 1073741824 ∧
  (TcpProtoSpec.sndState prev.agreed pProto).iss = some (UInt32.ofNat sv.send.iss.val) ∧
  (TcpProtoSpec.sndState prev.agreed pProto).una = UInt32.ofNat sv.send.max.val ∧
  (TcpProtoSpec.sndState prev.agreed pProto).nxt = UInt32.ofNat sv.send.max.val ∧
  (TcpProtoSpec.sndState prev.agreed pProto).maxWnd = sv.send.max_window.val ∧
  seq.CYCLE.val ≤ sv.recv.irs.val ∧
  sv.recv.irs.val < sv.recv.next.val ∧
  sv.recv.next.val ≤ sv.recv.edge.val ∧
  sv.recv.edge.val - sv.recv.next.val ≤ 1073741824 ∧
  sv.recv.edge.val - sv.recv.next.val ≤ 65535 * 2 ^ sv.agreed.receive_shift.val ∧
  sv.recv.edge.val - sv.recv.next.val ≤ storLen ∧
  sv.recv.edge.val < seq.LIMIT.val - 1 ∧
  sv.recv.next.val - 1 = sv.recv.irs.val + 1 + rcvdData prev.agreed pProto ∧
  (receivedStream pTr).length = rcvdData prev.agreed pProto ∧
  (sendStream pTr).length = sv.send.max.val - (sv.send.iss.val + 1) - 1 ∧
  TcpProtoSpec.written pTr = TcpProtoSpec.sentNew prev.agreed pTr ∧
  (∃ rs, TcpProtoSpec.receiveState prev.agreed pProto = some rs ∧
    rs.next = UInt32.ofNat sv.recv.next.val ∧
    rs.finDone = true ∧
    rs.queued = [] ∧
    (peerFinSeq prev.agreed pProto).isSome = true ∧
    (∀ w ∈ sentAcks prev.agreed pProto, ∀ y,
      le32 (UInt32.ofNat sv.recv.next.val) y = true →
      inRange32 w.1 w.2 y = true →
      inRange32 (UInt32.ofNat sv.recv.next.val) (sv.recv.edge.val - sv.recv.next.val) y = true) ∧
    (∀ sa ∈ TcpProtoSpec.sentAcks prev.agreed pProto, ∀ w,
      TcpProtoSpec.remainingWindow (UInt32.ofNat sv.recv.next.val) sa = some w →
      w.1 = UInt32.ofNat sv.recv.next.val ∧ w.2 ≤ sv.recv.edge.val - sv.recv.next.val)) ∧
  (if sv.has_rx_ack_window then some (UInt16.ofNat sv.last_rx_ack_window.val) else none) =
    ((rxs pProto).filter (fun r => r.d.action == .process && r.seg.header.flags.ack)).getLast?.map
      (·.seg.header.window) ∧
  sv.timers.time_wait.val =
    min (TcpProtoSpec.twAnchor prev.agreed pProto + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
  sv.tw_at_far =
    decide (TcpProtoSpec.twAnchor prev.agreed pProto + 2 * TcpProtoSpec.mslMs = seq.FAR.val) ∧
  (sv.agreed.stamps = conn.Stamps.On →
    (TcpProtoSpec.tsState prev.agreed pProto).isSome = true ∧
    sv.send_cold.ts_bytes.val < 2147483648 ∧
    sv.send_cold.ts_bytes_at.val ≤ nowv ∧
    (∀ t, bytesSent pProto t - (if t = 0 then 0 else bytesSent pProto (t - 1)) < 2147483648) ∧
    (bytesSent pProto sv.send_cold.ts_bytes_at.val -
      (if sv.send_cold.ts_bytes_at.val = 0 then 0
        else bytesSent pProto (sv.send_cold.ts_bytes_at.val - 1)) ≤
      sv.send_cold.ts_bytes.val) ∧
    (∀ t, sv.send_cold.ts_bytes_at.val < t →
      bytesSent pProto t = (if t = 0 then 0 else bytesSent pProto (t - 1))) ∧
    (∀ tc, TcpProtoSpec.tsState prev.agreed pProto = some tc →
      tc.st.tsRecent = UInt32.ofNat sv.ts_recent.val ∧
      tc.st.lastAckSent = UInt32.ofNat sv.last_ack_sent.val ∧
      tc.lastRecordMs = sv.recv_cold.ts_recent_at.val ∧
      (tc.st.tsRecentValid = false →
        TcpProtoSpec.tsIdleLimitMs < nowv - sv.recv_cold.ts_recent_at.val) ∧
      sv.last_ack_sent.val ≤ sv.recv.next.val ∧
      sv.recv.edge.val - sv.last_ack_sent.val ≤ 1073741824)) ∧
  sv.agreed.send_mss.val ≤
    min prev.agreed.sendMss (match ends.network with | .V4 _ _ => 1460 | .V6 _ _ => 1220) -
      (match sv.agreed.stamps with | .On => 12 | .Off => 0) ∧
  prev.agreed.rcvShift = sv.agreed.receive_shift.val ∧
  prev.agreed.sndShift = sv.agreed.send_shift.val ∧
  prev.agreed.tsOk = (match sv.agreed.stamps with | .On => true | .Off => false) ∧
  prev.agreed.pawsEnabled = true ∧
  ((sv.agreed.scaling = conn.Scaling.On ↔
    TcpLayerTopInv.peerWsOffered (TcpProtoSpec.peerSyns pProto) = true) ∧
    (sv.agreed.scaling = conn.Scaling.On →
      ∃ ps ∈ TcpProtoSpec.peerSyns pProto, ∃ sc ∈ ps.wsValues,
        sv.agreed.send_shift.val = TcpProtoSpec.effectiveShift sc) ∧
    (sv.agreed.stamps = conn.Stamps.On →
      (TcpProtoSpec.peerSyns pProto).any (fun s => !s.tsValues.isEmpty) = true)) ∧
  (TcpProtoSpec.established prev.agreed pProto = true →
    TcpProtoSpec.crossingSyns pProto = true →
    TcpProtoSpec.crossingOptionsSettled pProto = true) ∧
  (∃ c, congestionNow pTr = some c ∧
    c.cwnd = sv.congestion.cwnd.val ∧
    c.ssthresh = sv.congestion.ssthresh.val ∧
    c.smss = sv.congestion.mss.val) ∧
  CongestionWf sv.congestion (congestion.Cubic.INITIAL) ∧
  sv.agreed.send_mss.val ≤ sv.congestion.mss.val ∧
  sv.congestion.mss.val ≤
    min prev.agreed.sendMss (match ends.network with | .V4 _ _ => 1460 | .V6 _ _ => 1220) -
      (match sv.agreed.stamps with | .On => 12 | .Off => 0) ∧
  (sv.congestion.duplicate_acks.val ≥ 3 ↔ dupAcks prev.agreed pTr ≥ 3) ∧
  (sv.congestion.duplicate_acks.val < 3 → sv.congestion.duplicate_acks.val = dupAcks prev.agreed pTr) ∧
  (sv.congestion.recovery = .Fast ↔
    (inRecovery prev.agreed pTr = true ∨ (lossEpisode prev.agreed pTr).1.isSome = true)) ∧
  (inRecovery prev.agreed pTr = true → (lossEpisode prev.agreed pTr).1.isSome = true) ∧
  (∀ ep, (lossEpisode prev.agreed pTr).1 = some ep →
    ep.recover = UInt32.ofNat (sv.congestion.recover.val + 1) ∧
    ep.flight = sv.send_cold.loss_flight.val ∧
    sv.send.max.val ≤ sv.congestion.recover.val + 1 ∧
    sv.congestion.recover.val + 1 ≤ sv.send.max.val ∧
    sv.send_cold.ep_seg_budget.val ≤ max (ep.segments / 2) 1 ∧
    (sv.send_cold.ep_seg_sent.val > 0 → sv.send_cold.ep_last_seq.val < sv.send.max.val ∧
      RoundLast prev.agreed pTr sv.send_cold.ep_last_seq.val) ∧
    RoundSync prev.agreed pTr ep sv.send.max.val sv.send.max.val
      sv.send_cold.ep_seg_sent.val sv.send_cold.ep_seg_budget.val) ∧
  ((rtoRecoveryPoint prev.agreed pTr ≠ none →
      sv.send.max.val ≤ sv.congestion.recover.val + 1) ∧
    (∀ rp, rtoRecoveryPoint prev.agreed pTr = some rp →
      rp = UInt32.ofNat (sv.congestion.recover.val + 1) ∧
      sv.congestion.recover.val + 1 ≤ sv.send.max.val)) ∧
  (sv.send_cold.prev_loss_end = 0#u64 ∧ (lossEpisode prev.agreed pTr).2 = none ∨
    ∃ w, (lossEpisode prev.agreed pTr).2 = some w ∧ sv.send_cold.prev_loss_end ≠ 0#u64 ∧
      UInt32.ofNat sv.send_cold.prev_loss_start.val = w.start ∧
      UInt32.ofNat sv.send_cold.prev_loss_end.val = w.windowEnd ∧
      sv.send_cold.prev_loss_start.val < sv.send_cold.prev_loss_end.val ∧
      ((lossEpisode prev.agreed pTr).1 = none →
        sv.send.max.val < sv.send_cold.prev_loss_end.val) ∧
      sv.send_cold.prev_loss_end.val - sv.send_cold.prev_loss_start.val < 2147483648 ∧
      sv.send_cold.prev_loss_start.val - sv.send.max.val < 2147483648 ∧
      sv.send_cold.prev_loss_end.val - sv.send.max.val < 2147483648) ∧
  (ectEver pProto = true → sv.agreed.ecn = .On) ∧
  (ecnMayMark pProto = true → sv.agreed.ecn = .On) ∧
  (ecnRequired pProto = true → (peerSyn pProto).isSome = true → sv.agreed.ecn = .On) ∧
  (eceOn pProto = true ↔ sv.ecn.ece_owed = true) ∧
  (cwrPending prev.agreed pProto = true → sv.ecn.cwr_owed = true) ∧
  (sv.ecn.cwr_owed = true → ectEver pProto = true → cwrPending prev.agreed pProto = true) ∧
  (((TcpLayerTier1.eceDataEnd sv.send).val ≤ sv.ecn.reduced_until.val →
      reducedThisWindow prev.agreed pTr = true ∧
    ∃ off, lastReductionOffset prev.agreed pTr = some off ∧ sentNew prev.agreed pTr ≤ off) ∧
    sv.ecn.reduced_until.val ≤ TcpLayerTier1.ecnReductionCeiling sv.send ∧
    MarkerCovers (sv.agreed.ecn = .On) prev.agreed pTr (TcpLayerTier1.eceDataEnd sv.send).val
      sv.send.iss.val sv.ecn.reduced_until.val) ∧
  (match urgentEndOffset pTr with
   | none => sv.send_cold.urgent_active = false
   | some off =>
       (sv.send_cold.urgent_active = true →
         sv.send_cold.urgent.val = sv.send.iss.val + 1 + off) ∧
       (sv.send_cold.urgent_active = true ↔ ackedStreamOffset prev.agreed pProto < off)) ∧
  (RttProofs.tcp sv.rtt).Bounded ∧
  1000 ≤ sv.rtt.rto.val ∧ sv.rtt.rto.val ≤ 60000 ∧
  (rtoAfter tcpEndpointConfig.rto prev.agreed pTr).rto ≤ (sv.rtt.rto.val : Rat) ∧
  sv.rtt.short_syn_timeout = (rtoAfter tcpEndpointConfig.rto prev.agreed pTr).shortSyn ∧
  TcpProtoSpec.nagleOn tcpEndpointConfig (entries inc.log) =
    (match settings.nagle with | .On => true | .Off => false) ∧
  TcpProtoSpec.cubicOn (entries inc.log) =
    (match settings.algorithm with | .Cubic => true | .Reno => false) ∧
  TcpProtoSpec.r2AboveR1 tcpEndpointConfig.r1 (TcpProtoSpec.r2Now tcpEndpointConfig (entries inc.log)) =
    (if settings.r2_ms = seq.FAR then none else some (.timeoutsAndElapsed 4 settings.r2_ms.val)) ∧
  TcpProtoSpec.userTimeoutNow (entries inc.log) =
    (if settings.user_timeout_ms = seq.FAR then none else some settings.user_timeout_ms.val) ∧
  (TcpProtoSpec.keepAliveNow tcpEndpointConfig (entries inc.log)).1 =
    (settings.keep_alive_ms != seq.FAR) ∧
  (settings.keep_alive_ms ≠ seq.FAR →
    (TcpProtoSpec.keepAliveNow tcpEndpointConfig (entries inc.log)).2 = settings.keep_alive_ms.val) ∧
  TcpProtoSpec.reportsOn tcpEndpointConfig (entries inc.log) =
    (match settings.reports with | .On => true | .Off => false) ∧
  TcpProtoSpec.diffservNow tcpEndpointConfig (entries inc.log) = settings.tos.val / 4 ∧
  TcpProtoSpec.ttlNow tcpEndpointConfig (entries inc.log) =
    (match settings.hop_limit with | none => tcpEndpointConfig.ttl | some v => v.val) ∧
  TcpProtoSpec.openedPassively pTr =
    (match sv.opened with | .Passive => true | .Active => false) ∧
  (let net := match ends.network with
    | .V4 l r => TcpProtoSpec.Network.ipv4 l.bv r.bv
    | .V6 l r => TcpProtoSpec.Network.ipv6 l.bv r.bv
   sv.send_cold.ts_offset.val =
    (tcpTsOffset key net (UInt16.ofNat ends.local_port.val)
      (UInt16.ofNat ends.remote_port.val)) % 4294967296) ∧
  sv.agreed.receive_shift.val =
    (match sv.agreed.scaling with
     | .On => tcpShiftFor config.receive_bytes.val
     | .Off => 0) ∧
  TcpProtoSpec.phase prev.agreed pProto = .synchronized ∧
  (TcpProtoSpec.sndState prev.agreed pProto).synAcked = true ∧
  (∀ idx rx, pProto[idx]? = some (.received rx) →
    TcpProtoSpec.needsAck prev.agreed (pProto.take idx) rx = true →
    ∃ k tx, idx < k ∧ pProto[k]? = some (.sent tx) ∧
      TcpProtoSpec.acksRx prev.agreed (pProto.take idx) rx tx = true) ∧
  (∀ t, nowv ≤ t → bytesSent pProto t = bytesSent pProto nowv) ∧
  sv.agreed.receive_mss.val + 20 ≤ 1480 ∧
  sv.agreed.send_shift.val ≤ 14 ∧
  sv.agreed.receive_shift.val ≤ 14 ∧
  (settings.keep_alive_ms = seq.FAR ∨
    (1 ≤ settings.keep_alive_ms.val ∧ settings.keep_alive_ms.val ≤ seq.FAR.val / 4)) ∧
  (settings.user_timeout_ms = seq.FAR ∨
    (1 ≤ settings.user_timeout_ms.val ∧ settings.user_timeout_ms.val ≤ seq.FAR.val / 4)) ∧
  (TcpProtoSpec.crossingSyns pProto = false →
    (∀ s1 ∈ TcpProtoSpec.ourSyns pProto, ∀ s2 ∈ TcpProtoSpec.ourSyns pProto,
      s1.wsValues.isEmpty = s2.wsValues.isEmpty) ∧
    (∀ s1 ∈ TcpProtoSpec.peerSyns pProto, ∀ s2 ∈ TcpProtoSpec.peerSyns pProto,
      s1.wsValues.isEmpty = s2.wsValues.isEmpty)) ∧
  (∀ e ∈ pProto, ∀ t n,
    (e = .pathMtuReduced t n ∨ e = .pathMtuConfirmed t n) →
      TcpProtoSpec.fixedHeaderLen + 12 ≤ n) ∧
  sv.state = .TimeWait ∧
  sv.send.una = sv.send.max ∧
  sv.send.next = sv.send.max ∧
  sv.recv.fin = true ∧
  sv.ack_owed = false ∧
  sv.recv.unacknowledged.val ≤ (ackAllowance prev.agreed pProto).1 ∧
  ((ackAllowance prev.agreed pProto).2 = true → sv.recv.unacknowledged = 0#u8) ∧
  sv.probes_unanswered.val ≤ keepAlivesUnanswered prev.agreed pProto ∧
  sv.karn.active = false ∧
  sv.ends = ends ∧
  SavedRestoreWf sv nowv ∧
  (∀ s, (TcpProtoSpec.ourSyns pProto).find? (·.isSynAck) = some s →
    (!s.tsValues.isEmpty) = prev.agreed.tsOk) ∧
  -- the TIME-WAIT log's congestion and CWR closures (`RowMatchesInc.stream_closed` of the
  -- TIME-WAIT row at the reopen)
  TcpLayerTopInv.StreamClosed (network prev.pair) prev.agreed pTr

end TcpLayerTopTimersTickSlot

namespace TcpLayerTopInv

/-- The ISS of a reopened incarnation (RFC 6191 section 2, RFC 9293 section
3.6.1 MAY-2 condition (1)): before its first SYN is planned the ISS is still
due and nothing is sent (`start_sending`, user.rs); once `plan_row` seats it
(`seat_syn_iss`, lib.rs) it lies above the saved SND.MAX - 1 in 32-bit serial
order, and it is kept across a deferred send (user.rs:267/309). -/
def ReopenSeatIss {Bf Rn : Type} (row : conn.Conn Bf Rn) : Prop :=
  (row.incarnation.isn = conn.Isn.Due ∧ row.send.max = row.send.iss) ∨
    TcpProtoSpec.lt32 (UInt32.ofNat ((row.reopen.prev_max.val - 1) % 4294967296))
      (UInt32.ofNat row.send.iss.val) = true

/-- Frame: `ReopenSeatIss` reads the ISS, the saved SND.MAX, and (while the ISS
is due) the ISN state and SND.MAX; a step keeping those keeps it. -/
theorem ReopenSeatIss.frame {Bf Rn : Type} {row row' : conn.Conn Bf Rn}
    (h : ReopenSeatIss row)
    (eiss : row'.send.iss = row.send.iss) (epm : row'.reopen.prev_max = row.reopen.prev_max)
    (edue : row.incarnation.isn = conn.Isn.Due →
      row'.incarnation.isn = conn.Isn.Due ∧ row'.send.max = row.send.max) :
    ReopenSeatIss row' := by
  unfold ReopenSeatIss at h ⊢
  rcases h with ⟨hd, hm⟩ | hlt
  · obtain ⟨hd', hm'⟩ := edue hd
    exact Or.inl ⟨hd', hm'.trans (hm.trans eiss.symm)⟩
  · exact Or.inr (by rw [eiss, epm]; exact hlt)

/-- `ReopenSeatIss` across a step that keeps the sending record, the reopen
record and the ISN state. -/
theorem ReopenSeatIss.of_eqs {Bf Rn : Type} {row row' : conn.Conn Bf Rn}
    (h : ReopenSeatIss row) (es : row'.send = row.send) (er : row'.reopen = row.reopen)
    (ei : row'.isn = row.isn) : ReopenSeatIss row' :=
  ReopenSeatIss.frame h (by rw [es]) (by rw [er]) (fun hd => ⟨ei.trans hd, by rw [es]⟩)

/-- Carry `ReopenSeatIss` from the old row `h` to the goal's row: by
definitional equality when the step leaves the ISS, the saved SND.MAX, the ISN
state and SND.MAX as they were, otherwise through `ReopenSeatIss.frame` with the
step's field equations from the context. -/
macro "reopen_seat " h:term : tactic => `(tactic| first
  | exact $h
  | exact TcpLayerTopInv.ReopenSeatIss.frame $h (by first | rfl | simp_all)
      (by first | rfl | simp_all)
      (fun hd => ⟨by first | exact hd | simp_all, by first | rfl | simp_all⟩))

/-- The facts every slot with a four-tuple carries, with `matched` the clause
that ties the row to its incarnation (`ConnectedRowWf` states it as "the slot's
last record is some `inc` the row matches"; `ProcRowOk` names `inc'`). -/
structure ConnectedRowWfWith {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} (laws : TcpStorageLaws mem)
    (matched : Prop) (row : conn.Conn Bf Rn) : Prop where
  iss_min : seq.CYCLE.val ≤ row.send.iss.val
  iss_le_una : row.send.iss.val ≤ row.send.una.val
  una_le_next : row.send.una.val ≤ row.send.next.val
  next_le_max : row.send.next.val ≤ row.send.max.val
  max_lt_limit : row.send.max.val < seq.LIMIT.val
  /-- Room for the outstanding octets, FIN and ISN within the sequence space. -/
  send_room : row.send.max.val - row.send.una.val + finRoom row.send.fin ≤ 1073741826 ∧
    sendEnd row + 3 + isnRoom row ≤ seq.LIMIT.val
  send_window_limit : row.send.window.val ≤ 1073741824
  max_window_limit : row.send.max_window.val ≤ 1073725440
  send_shift_le : row.agreed.send_shift.val ≤ 14
  receive_shift_le : row.agreed.receive_shift.val ≤ 14
  irs_min : seq.CYCLE.val ≤ row.recv.irs.val
  irs_le_next : row.recv.irs.val ≤ row.recv.next.val
  next_le_edge : row.recv.next.val ≤ row.recv.edge.val
  window_limit : row.recv.edge.val - row.recv.next.val ≤ 1073741824
  window_fits_shift : row.recv.edge.val - row.recv.next.val ≤ 65535 * 2 ^ row.agreed.receive_shift.val
  edge_lt_limit : row.recv.edge.val < seq.LIMIT.val - 1
  config_valid : (RttProofs.config row.rtt_config).Valid
  estimate_bounded : (RttProofs.tcp row.rtt).Bounded
  rto_min : 1000 ≤ row.rtt.rto.val
  rto_max : row.rtt.rto.val ≤ 60000
  keep_alive_from : row.keep_alive_from.val ≤ row.now.val
  una_since : row.retrans.una_since.val ≤ row.now.val
  outstanding_since : row.outstanding_since.val ≤ row.now.val
  last_heard : row.last_heard.val ≤ row.now.val
  tx_checksum_mtu : TxChecksumAndMtuOk row
  congestion_wf : CongestionWf row.congestion row.cc.cubic
  /-- A sent FIN sits right after the send buffer's text, or the buffer is empty once it is acknowledged. -/
  fin_sent : ∀ at' : U64, row.send.fin = conn.Fin.Sent at' →
    (row.send.una.val ≤ at'.val → at'.val = textStart row + row.send_buffer.len.val) ∧
    (at'.val < row.send.una.val → row.send_buffer.len.val = 0)
  window_storage : row.recv.edge.val - row.recv.next.val ≤
    ((bufLaw laws).view row.recv_buffer.storage).length - row.recv_buffer.len.val
  probe_since : row.retrans.probe_since = seq.FAR ∨ row.retrans.probe_since.val ≤ row.now.val
  matched : matched

/-- The well-formedness of one slot's row, with `matched` as in `ConnectedRowWfWith`. -/
structure RowSlotWfWith {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} (laws : TcpStorageLaws mem) (config : memory.Config)
    (matched : Prop) (row : conn.Conn Bf Rn) : Prop where
  recv_ring : RingWf (bufLaw laws) row.recv_buffer
  send_ring : RingWf (bufLaw laws) row.send_buffer
  recv_storage : config.receive_bytes.val ≤ ((bufLaw laws).view row.recv_buffer.storage).length
  send_storage : config.send_bytes.val ≤ ((bufLaw laws).view row.send_buffer.storage).length
  early_rows : config.runs.val ≤ ((runsLaw laws).view row.early.rows).length
  sacked_rows : config.runs.val ≤ ((runsLaw laws).view row.sacked.rows).length
  sack_board : TcpLayerSackInv.SackBoardInv (runsLaw laws) row
  early_runs : TcpLayerSackInv.RunsInv (runsLaw laws) row.early row.recv.next.val
    (min row.recv.edge.val
      (row.recv.next.val +
        (((bufLaw laws).view row.recv_buffer.storage).length - row.recv_buffer.len.val)))
  ack_delay_le : row.ack_delay_ms.val ≤ 200
  challenge_le : row.challenge.count.val ≤ row.settings.challenge_limit.val
  keep_alive_ms_ok : row.keep_alive_ms = seq.FAR ∨
    (1 ≤ row.keep_alive_ms.val ∧ row.keep_alive_ms.val ≤ seq.FAR.val / 4)
  user_timeout_ms_ok : row.user_timeout_ms = seq.FAR ∨
    (1 ≤ row.user_timeout_ms.val ∧ row.user_timeout_ms.val ≤ seq.FAR.val / 4)
  idle_off_iff : row.idle = conn.Idle.Off ↔
    (row.keep_alive_ms = seq.FAR ∧ row.user_timeout_ms = seq.FAR)
  closed : row.state = .Closed →
    row.owes = (match row.reset with | conn.Reset.None => false | conn.Reset.Owed .. => true) ∧
    row.timers.wake = seq.FAR ∧
    (row.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0
  listener : row.state = .Listen → row.timers.wake = seq.FAR ∧ matched
  connected : HasFourTuple row.state → ConnectedRowWfWith laws matched row

/-- Frame lemma: a step that keeps every part of a connected row the
invariant reads, except the RTT estimate, the congestion state, the clock and
the keep-alive origin, keeps `ConnectedRowWfWith`; the step states only those
four, and the incarnation clause for the new row. -/
theorem ConnectedRowWfWith.frame {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {matched matched' : Prop}
    {row row' : conn.Conn Bf Rn} (h : ConnectedRowWfWith laws matched row)
    (send : row'.send = row.send) (recv : row'.recv = row.recv) (agreed : row'.agreed = row.agreed)
    (send_buffer : row'.send_buffer = row.send_buffer)
    (recv_buffer : row'.recv_buffer = row.recv_buffer)
    (isn : row'.incarnation.isn = row.incarnation.isn) (ends : row'.ends = row.ends)
    (tx_base_sum : row'.tx_base_sum = row.tx_base_sum) (tx_max_len : row'.tx_max_len = row.tx_max_len)
    (rtt_config : row'.rtt_config = row.rtt_config)
    (una_since : row'.retrans.una_since = row.retrans.una_since)
    (probe_since : row'.retrans.probe_since = row.retrans.probe_since)
    (outstanding_since : row'.outstanding_since = row.outstanding_since)
    (last_heard : row'.last_heard = row.last_heard)
    (now : row.now.val ≤ row'.now.val)
    (estimate_bounded : (RttProofs.tcp row'.rtt).Bounded)
    (rto_min : 1000 ≤ row'.rtt.rto.val) (rto_max : row'.rtt.rto.val ≤ 60000)
    (keep_alive_from : row'.keep_alive_from.val ≤ row'.now.val)
    (congestion_wf : CongestionWf row'.congestion row'.cc.cubic)
    (hmatched : matched') :
    ConnectedRowWfWith laws matched' row' where
  iss_min := by rw [send]; exact h.iss_min
  iss_le_una := by rw [send]; exact h.iss_le_una
  una_le_next := by rw [send]; exact h.una_le_next
  next_le_max := by rw [send]; exact h.next_le_max
  max_lt_limit := by rw [send]; exact h.max_lt_limit
  send_room := slotSpan_of_eqs h.send_room send (by rw [send_buffer]) isn
  send_window_limit := by rw [send]; exact h.send_window_limit
  max_window_limit := by rw [send]; exact h.max_window_limit
  send_shift_le := by rw [agreed]; exact h.send_shift_le
  receive_shift_le := by rw [agreed]; exact h.receive_shift_le
  irs_min := by rw [recv]; exact h.irs_min
  irs_le_next := by rw [recv]; exact h.irs_le_next
  next_le_edge := by rw [recv]; exact h.next_le_edge
  window_limit := by rw [recv]; exact h.window_limit
  window_fits_shift := by rw [recv, agreed]; exact h.window_fits_shift
  edge_lt_limit := by rw [recv]; exact h.edge_lt_limit
  config_valid := by rw [rtt_config]; exact h.config_valid
  estimate_bounded := estimate_bounded
  rto_min := rto_min
  rto_max := rto_max
  keep_alive_from := keep_alive_from
  una_since := by rw [una_since]; exact h.una_since.trans now
  outstanding_since := by rw [outstanding_since]; exact h.outstanding_since.trans now
  last_heard := by rw [last_heard]; exact h.last_heard.trans now
  tx_checksum_mtu := by
    simpa only [TxChecksumAndMtuOk, ends, tx_base_sum, tx_max_len] using h.tx_checksum_mtu
  congestion_wf := congestion_wf
  fin_sent := by simpa only [textStart, send, send_buffer] using h.fin_sent
  window_storage := by rw [recv, recv_buffer]; exact h.window_storage
  probe_since := by rw [probe_since]; exact h.probe_since.imp id (fun le => le.trans now)
  matched := hmatched

/-- Frame lemma: a step that keeps the buffers, run tables, send and receive
records and the settings a slot's invariant reads keeps `RowSlotWfWith`; the
step states only the closed, listener and connected clauses of the new row. -/
theorem RowSlotWfWith.frame {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : memory.Config}
    {matched matched' : Prop} {row row' : conn.Conn Bf Rn} (h : RowSlotWfWith laws config matched row)
    (recv_buffer : row'.recv_buffer = row.recv_buffer)
    (send_buffer : row'.send_buffer = row.send_buffer)
    (early : row'.early = row.early) (sacked : row'.sacked = row.sacked)
    (recv : row'.recv = row.recv) (send : row'.send = row.send)
    (ack_delay_ms : row'.ack_delay_ms = row.ack_delay_ms)
    (settings : row'.settings = row.settings) (challenge : row'.challenge = row.challenge)
    (keep_alive_ms : row'.keep_alive_ms = row.keep_alive_ms)
    (user_timeout_ms : row'.user_timeout_ms = row.user_timeout_ms) (idle : row'.idle = row.idle)
    (closed : row'.state = .Closed →
      row'.owes = (match row'.reset with | conn.Reset.None => false | conn.Reset.Owed .. => true) ∧
      row'.timers.wake = seq.FAR ∧ (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0)
    (listener : row'.state = .Listen → row'.timers.wake = seq.FAR ∧ matched')
    (connected : HasFourTuple row'.state → ConnectedRowWfWith laws matched' row') :
    RowSlotWfWith laws config matched' row' where
  recv_ring := by rw [recv_buffer]; exact h.recv_ring
  send_ring := by rw [send_buffer]; exact h.send_ring
  recv_storage := by rw [recv_buffer]; exact h.recv_storage
  send_storage := by rw [send_buffer]; exact h.send_storage
  early_rows := by rw [early]; exact h.early_rows
  sacked_rows := by rw [sacked]; exact h.sacked_rows
  sack_board := by simpa only [TcpLayerSackInv.SackBoardInv, send, sacked] using h.sack_board
  early_runs := by rw [recv, recv_buffer, early]; exact h.early_runs
  ack_delay_le := by rw [ack_delay_ms]; exact h.ack_delay_le
  challenge_le := by rw [settings, challenge]; exact h.challenge_le
  keep_alive_ms_ok := by rw [keep_alive_ms]; exact h.keep_alive_ms_ok
  user_timeout_ms_ok := by rw [user_timeout_ms]; exact h.user_timeout_ms_ok
  idle_off_iff := by rw [idle, keep_alive_ms, user_timeout_ms]; exact h.idle_off_iff
  closed := closed
  listener := listener
  connected := connected

/-- `matched` for a slot whose last record is `last`: it is some `inc` the row
matches, and the row's generation is positive. -/
abbrev LastIncMatched {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} (laws : TcpStorageLaws mem)
    (last : Option (Inc Msg)) (l : List (CallsEv Msg)) (nm : Nat)
    (row : conn.Conn Bf Rn) : Prop :=
  ∃ inc, last = some inc ∧
    RowMatchesInc (bufLaw laws) (runsLaw laws) l nm row inc ∧
    row.generation.val > 0

abbrev ConnectedRowWf {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} (laws : TcpStorageLaws mem)
    (last : Option (Inc Msg)) (l : List (CallsEv Msg)) (nm : Nat)
    (row : conn.Conn Bf Rn) : Prop :=
  ConnectedRowWfWith laws (LastIncMatched laws last l nm row) row

abbrev RowSlotWf {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} (laws : TcpStorageLaws mem) (config : memory.Config)
    (last : Option (Inc Msg)) (l : List (CallsEv Msg)) (nm : Nat)
    (row : conn.Conn Bf Rn) : Prop :=
  RowSlotWfWith laws config (LastIncMatched laws last l nm row) row

/-- Group 1 (`rows`): Per-slot buffer/ring/run-table well-formedness, SACK
scoreboard `RunsInv` (`Apart` + `[una, max]`), sequence liftoff bounds
(`CYCLE..LIMIT`), cached `tx_base_sum`/`tx_max_len`, `TcpLayerSegmentFin` FIN
offset, RTT / idle / shift / window bounds, generation monotonicity, 1-to-1 link
to `HostReads` (`cs`), and 4-tuple / listener uniqueness (`MUST-41`/`MUST-42`). -/
structure RowsInv {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config)
    (key : Std.Array U8 32#usize)
    (s : Tcp M Bf Rn Rw Ow) (cs : Nat → List (Inc Msg))
    (l : List (CallsEv Msg)) : Prop where
  count_ok : ∃ n, mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok n ∧
    config.connections.val ≤ n.val
  gen_mono : ∀ i row g, SlotSome mem s i row →
    tcpNameId { row := i, generation := g } ∈ names (toHostLog l) →
    g.val ≤ row.generation.val
  cold_mask_sound : ∀ i row, SlotSome mem s i row → ColdMaskSound row
  live_no_reset : ∀ i row, SlotSome mem s i row → row.state ≠ .Closed → row.reset = conn.Reset.None
  live_no_close_report : ∀ i row, SlotSome mem s i row → row.state ≠ .Closed →
    row.reports.close = conn.CloseReport.None
  est_fin_none : ∀ i row, SlotSome mem s i row →
    row.state = .Established → row.send.fin = .None
  /-- An ESTABLISHED row has not taken the peer's FIN: `arrive_fin` (arrive.rs) is the
  only `recv.fin := true` and moves ESTABLISHED to CLOSE-WAIT in the same call. -/
  est_recv_fin : ∀ i row, SlotSome mem s i row →
    row.state = .Established → row.recv.fin = false
  rx_shift_eq : ∀ i row, SlotSome mem s i row →
    tcpShiftFor ((bufLaw laws).view row.recv_buffer.storage).length =
      tcpShiftFor config.receive_bytes.val
  retrans_limits_wf : ∀ i row, SlotSome mem s i row →
    row.retrans.r2_syn_ms = 180000#u64
  syn_una_iss_sync : ∀ i row, SlotSome mem s i row → HasFourTuple row.state →
    ((row.state = .SynSent ∨ row.state = .SynReceived) → row.send.una = row.send.iss) ∧
    (row.send.una = row.send.iss →
      row.state = .SynSent ∨ row.state = .SynReceived ∨ row.state = .FinWait1 ∨ row.state = .Closing)
  ts_offset_sync : ∀ i row, SlotSome mem s i row → HasFourTuple row.state →
    let net := match row.ends.network with
      | .V4 l r => TcpProtoSpec.Network.ipv4 l.bv r.bv
      | .V6 l r => TcpProtoSpec.Network.ipv6 l.bv r.bv
    row.send_cold.ts_offset.val =
      (tcpTsOffset key net (UInt16.ofNat row.ends.local_port.val)
        (UInt16.ofNat row.ends.remote_port.val)) % 4294967296
  receive_shift_sync : ∀ i row, SlotSome mem s i row → HasFourTuple row.state →
    row.agreed.receive_shift.val =
      (match row.state, row.agreed.scaling with
       | .SynSent, _ => tcpShiftFor config.receive_bytes.val
       | _, .On => tcpShiftFor config.receive_bytes.val
       | _, .Off => 0)
  pre_sync_clean : ∀ i row, SlotSome mem s i row →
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
  send_max_le_buf : ∀ i row, SlotSome mem s i row → HasFourTuple row.state →
    row.send.max.val ≤ textStart row + row.send_buffer.len.val +
      (match row.send.fin with | .Sent at' => if row.send.una.val ≤ at'.val then 1 else 0 | _ => 0)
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
      ended inc.proto = true ∧
      (∃ net, network inc.pair = some net ∧
        EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 tcpEndpointConfig
          inc.agreed (entries inc.log) inc.start.isReopened ∧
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
  unique_tcb : ∀ i j r1 r2, i ≠ j →
    SlotSome mem s i r1 → SlotSome mem s j r2 →
    HasFourTuple r1.state → HasFourTuple r2.state → r1.ends ≠ r2.ends
  unique_listen : ∀ i j r1 r2, i ≠ j →
    SlotSome mem s i r1 → SlotSome mem s j r2 →
    r1.state = .Listen → r2.state = .Listen →
    r1.ends.local_port = r2.ends.local_port →
    bounds_overlap r1.bound r2.bound = ok false
  /-- The saved incarnation retains the state needed to return to TIME-WAIT.
  Configuration is read from the current row and its latest call history. -/
  reopen_saved_sync : ∀ i row inc, ActiveRowInc mem laws s cs l i row inc →
    row.reopen.from_tw = true →
    row.state = .SynReceived ∧
    inc.start = .reopened ∧
    ∃ sv pre prev, row.reopen.saved = some sv ∧
      cs (slotRecordId i row) = pre ++ [prev, inc] ∧
      TcpLayerTopTimersTickSlot.ReopenBody config key inc prev sv row.settings row.reopen.prev_max row.ends
        ((bufLaw laws).view row.recv_buffer.storage).length row.now.val ∧
      ReopenSeatIss row

/-- The connected-row facts of slot `i`. -/
theorem RowsInv.connected {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (rows : RowsInv mem laws config key s cs l) {i : Usize} {row : conn.Conn Bf Rn}
    (slot : SlotSome mem s i row) (four : HasFourTuple row.state) :
    ConnectedRowWf laws (cs (slotRecordId i row)).getLast? l (slotRecordId i row) row :=
  (rows.slot_wf i row slot).connected four

/-! ## Group 2 (`NotBeforeInv`): Timer lower bounds & `timers.wake` exactness -/

/-- Exact keep-alive deadline computed by `layers/tcp/src/alive.rs::arm_idle`. -/
def keepAliveDeadline {Bf Rn : Type} (row : conn.Conn Bf Rn) : Nat :=
  let eligible : Bool := match row.state with
    | .Established | .CloseWait | .FinWait2 => true
    | _ => false
  let owed : Bool := match row.keep_alive_owed with
    | .Owed => true
    | .No => false
  if row.keep_alive_ms = seq.FAR ∨ eligible = false ∨ row.send.max ≠ row.send.una ∨ owed = true
  then seq.FAR.val
  else
    let byIdle := min (row.keep_alive_from.val + row.keep_alive_ms.val) seq.FAR.val
    let byProbe := if 0 < row.probes_unanswered.val then
      max byIdle
        (min (row.keep_alive_from.val + min row.rtt.rto.val seq.FAR.val) seq.FAR.val)
    else byIdle
    -- Never sooner than an RTO after the last keep-alive (`last_keep_alive`, `FAR` before any).
    if row.last_keep_alive = seq.FAR then byProbe
    else max byProbe (min (row.last_keep_alive.val + min row.rtt.rto.val seq.FAR.val) seq.FAR.val)

/-- An owed keep-alive is due (`alive.rs::keep_alive_due` sets `Owed` once `keep_alive_at`,
`keepAliveDeadline`, is reached, and only an arrival, the keep-alive going out or a SETTING
call clears it): its interval has passed since `keep_alive_from`, before `FAR`, and an RTO has
passed since the previous keep-alive (`last_keep_alive`, `FAR` before any). -/
def KaOwedDue {Bf Rn : Type} (row : conn.Conn Bf Rn) : Prop :=
  row.keep_alive_owed = conn.KeepAlive.Owed → row.send.max = row.send.una →
    row.keep_alive_from.val + row.keep_alive_ms.val ≤ row.now.val ∧
    row.keep_alive_from.val + row.keep_alive_ms.val < seq.FAR.val ∧
    (row.last_keep_alive ≠ seq.FAR → row.last_keep_alive.val + row.rtt.rto.val ≤ row.now.val)

/-- A keep-alive deadline reached before `FAR`: its interval and an RTO after the previous
keep-alive have passed. -/
theorem KaOwedDue.at_deadline {Bf Rn : Type} {row : conn.Conn Bf Rn} {t : Nat}
    (hle : keepAliveDeadline row ≤ t) (hlt : keepAliveDeadline row < seq.FAR.val) :
    row.keep_alive_from.val + row.keep_alive_ms.val ≤ t ∧
    row.keep_alive_from.val + row.keep_alive_ms.val < seq.FAR.val ∧
    (row.last_keep_alive ≠ seq.FAR → row.last_keep_alive.val + row.rtt.rto.val ≤ t) := by
  unfold keepAliveDeadline at hle hlt
  dsimp only at hle hlt
  split_ifs at hle hlt with h1 h2 h3 <;> refine ⟨by omega, by omega, fun hl => ?_⟩ <;>
    first
    | exact absurd ‹row.last_keep_alive = seq.FAR› hl
    | omega

/-- No keep-alive owed: nothing to be due. -/
theorem KaOwedDue.of_no {Bf Rn : Type} {row : conn.Conn Bf Rn}
    (h : row.keep_alive_owed = conn.KeepAlive.No) : KaOwedDue row := by
  intro ho; rw [h] at ho; cases ho

/-- A row keeping the keep-alive fields, SND.UNA, SND.MAX and the RTO, with a clock no earlier. -/
theorem KaOwedDue.frame {Bf Rn : Type} {row row' : conn.Conn Bf Rn} (h : KaOwedDue row)
    (owed : row'.keep_alive_owed = row.keep_alive_owed) (max : row'.send.max = row.send.max)
    (una : row'.send.una = row.send.una) (kaf : row'.keep_alive_from = row.keep_alive_from)
    (ms : row'.keep_alive_ms = row.keep_alive_ms) (lka : row'.last_keep_alive = row.last_keep_alive)
    (rto : row'.rtt.rto = row.rtt.rto) (now : row.now.val ≤ row'.now.val) : KaOwedDue row' := by
  intro ho hm
  rw [owed] at ho
  rw [max, una] at hm
  obtain ⟨k1, k2, k3⟩ := h ho hm
  rw [kaf, ms, lka, rto]
  exact ⟨by omega, k2, fun hl => by have := k3 hl; omega⟩

/-- A row keeping the keep-alive fields and the RTO, with a clock no earlier, whose SND.MAX =
SND.UNA was already so. -/
theorem KaOwedDue.frame_send {Bf Rn : Type} {row row' : conn.Conn Bf Rn} (h : KaOwedDue row)
    (owed : row'.keep_alive_owed = row.keep_alive_owed)
    (empty : row'.send.max = row'.send.una → row.send.max = row.send.una)
    (kaf : row'.keep_alive_from = row.keep_alive_from) (ms : row'.keep_alive_ms = row.keep_alive_ms)
    (lka : row'.last_keep_alive = row.last_keep_alive) (rto : row'.rtt.rto = row.rtt.rto)
    (now : row.now.val ≤ row'.now.val) : KaOwedDue row' := by
  intro ho hm
  rw [owed] at ho
  obtain ⟨k1, k2, k3⟩ := h ho (empty hm)
  rw [kaf, ms, lka, rto]
  exact ⟨by omega, k2, fun hl => by have := k3 hl; omega⟩

/-- Exact user-timeout deadline computed by `layers/tcp/src/alive.rs::user_timeout_deadline`. -/
def userTimeoutDeadline {Bf Rn : Type} (row : conn.Conn Bf Rn) : Nat :=
  let inactive : Bool := match row.state with
    | .Closed | .Listen | .TimeWait => true
    | _ => false
  let synState : Bool := row.send.una == row.send.iss
  let answered : Bool := match row.probe_answered with
    | .Yes => true
    | .No => false
  if row.user_timeout_ms = seq.FAR ∨ inactive = true
  then seq.FAR.val
  else if row.send.window = 0#u64 ∧ answered = true ∧ synState = false
  then seq.FAR.val
  else if row.send.una.val < row.send.max.val then
    min (row.outstanding_since.val + row.user_timeout_ms.val) seq.FAR.val
  else if row.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ row.probes_unanswered.val then
    max (min (row.last_heard.val + row.user_timeout_ms.val) seq.FAR.val)
        (min (row.keep_alive_from.val + min row.rtt.rto.val seq.FAR.val) seq.FAR.val)
  else seq.FAR.val

/-- Whether a row's idle timer (`keep_alive` or `user_timeout`) is validly armed,
matching `layers/tcp/src/alive.rs` (`arm_idle` / `user_timeout_deadline`). -/
def IdleEligibleOrUserTimeoutActive {Bf Rn : Type} (row : conn.Conn Bf Rn) : Prop :=
  row.idle = conn.Idle.On ∧
  ((row.keep_alive_at ≠ seq.FAR ∧
      row.keep_alive_ms ≠ seq.FAR ∧
      row.keep_alive_owed = conn.KeepAlive.No ∧
      (row.state = .Established ∨ row.state = .CloseWait ∨ row.state = .FinWait2) ∧
      row.send.max = row.send.una) ∨
   (row.user_timeout_at ≠ seq.FAR ∧
      row.user_timeout_ms ≠ seq.FAR ∧
      HasFourTuple row.state ∧
      ¬ (row.send.window = 0#u64 ∧ row.probe_answered = conn.Answered.Yes ∧
         row.send.una ≠ row.send.iss) ∧
      (row.send.una.val < row.send.max.val ∨
       (row.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ row.probes_unanswered.val))))

/-- The persist field can also hold a retry at the next host millisecond
when the negotiated timestamp byte budget holds back output. -/
def PersistWake {Bf Rn : Type} (clock : U64) (row : conn.Conn Bf Rn) : Prop :=
  row.timers.persist ≠ seq.FAR →
    row.send.next = row.send.una ∨
      (row.agreed.stamps = .On ∧ row.timers.persist.val ≤ clock.val + 1)

theorem PersistWake.clock_mono {Bf Rn : Type} {before after : U64} {row : conn.Conn Bf Rn}
    (wake : PersistWake before row) (clock : before.val ≤ after.val) : PersistWake after row :=
  fun finite => (wake finite).imp_right fun ⟨stamps, bound⟩ =>
    ⟨stamps, bound.trans (Nat.add_le_add_right clock 1)⟩

/-- The timer that serves queued output is armed: the persist timer, or,
while an ECN hold keeps new data back until the retransmission timer expires
(RFC 3168 section 6.1.2; `arm_persist` leaves an open-window persist timer
stopped under the hold, output.rs), the hold itself. `EcnHoldClock` keeps the
retransmission timer that ends the hold armed unless the clock is near its
limit (`QueuedTimerArmed.held_retransmit`). -/
abbrev QueuedTimerArmed {Bf Rn : Type} (row : conn.Conn Bf Rn) : Prop :=
  row.timers.persist ≠ seq.FAR ∨ row.ecn.timer_hold = true

/-- Frame: `QueuedTimerArmed` reads only the persist deadline and the ECN hold. -/
theorem QueuedTimerArmed.of_frame {Bf Rn : Type} {before after : conn.Conn Bf Rn}
    (prior : QueuedTimerArmed before)
    (persist : before.timers.persist ≠ seq.FAR → after.timers.persist ≠ seq.FAR)
    (hold : before.ecn.timer_hold = true → after.ecn.timer_hold = true) :
    QueuedTimerArmed after :=
  Or.imp persist hold prior

theorem QueuedTimerArmed.of_eqs {Bf Rn : Type} {before after : conn.Conn Bf Rn}
    (prior : QueuedTimerArmed before)
    (persist : after.timers.persist = before.timers.persist)
    (hold : after.ecn.timer_hold = before.ecn.timer_hold) : QueuedTimerArmed after :=
  prior.of_frame (fun h => by rw [persist]; exact h) (fun h => by rw [hold]; exact h)

/-- Under the hold, the retransmission timer that ends it is armed or the
clock is near its limit. -/
theorem QueuedTimerArmed.held_retransmit {Bf Rn : Type} {row : conn.Conn Bf Rn} {clock : U64}
    (armed : QueuedTimerArmed row) (holdClock : EcnHoldClock row clock)
    (four : HasFourTuple row.state) (live : row.state ≠ .TimeWait) :
    row.timers.persist ≠ seq.FAR ∨ row.timers.retransmit ≠ seq.FAR ∨ seq.FAR.val / 2 ≤ clock.val :=
  Or.imp_right (fun held => by
    by_cases far : row.timers.retransmit = seq.FAR
    · exact Or.inr (holdClock four live held far)
    · exact Or.inl far) armed

/-- The deadline for queued output, including saturation at the host clock limit. -/
abbrev QueuedOutputTimer {Bf Rn : Type} (row : conn.Conn Bf Rn) (clock : U64) : Prop :=
  QueuedTimerArmed row ∨ seq.FAR.val ≤ clock.val + max 1000 row.rtt.rto.val

theorem QueuedOutputTimer.of_frame {Bf Rn : Type} {before after : conn.Conn Bf Rn}
    {beforeClock afterClock : U64} (prior : QueuedOutputTimer before beforeClock)
    (persist : QueuedTimerArmed before → QueuedTimerArmed after)
    (rto : before.rtt.rto.val ≤ after.rtt.rto.val)
    (clock : beforeClock.val ≤ afterClock.val) : QueuedOutputTimer after afterClock :=
  prior.imp persist (fun saturated => by omega)

/-- An armed persist timer, or the clock limit, serves queued output. -/
theorem QueuedOutputTimer.of_persist {Bf Rn : Type} {row : conn.Conn Bf Rn} {clock : U64}
    (h : row.timers.persist ≠ seq.FAR ∨ seq.FAR.val ≤ clock.val + max 1000 row.rtt.rto.val) :
    QueuedOutputTimer row clock :=
  Or.imp Or.inl id h

theorem QueuedOutputTimer.clock_mono {Bf Rn : Type} {row : conn.Conn Bf Rn}
    {beforeClock afterClock : U64} (prior : QueuedOutputTimer row beforeClock)
    (clock : beforeClock.val ≤ afterClock.val) : QueuedOutputTimer row afterClock :=
  prior.of_frame id le_rfl clock

/-- Group 2 (`notBefore`): Lower bounds on armed timers (RTO floor, persist floor,
exact `TIME-WAIT = min (anchor + 2 * mslMs) FAR`, positive eligible idle timer,
and exact `timers.wake = min` across all 5 deadlines). -/
structure NotBeforeInv {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (s : Tcp M Bf Rn Rw Ow)
    (cs : Nat → List (Inc Msg)) (l : List (CallsEv Msg)) : Prop where
  rto_floor : ∀ i row inc, ActiveRowInc mem laws s cs l i row inc →
    row.timers.retransmit ≠ seq.FAR →
    ∃ t_arm, t_arm ≤ row.now.val ∧
      min (t_arm + max 1000 row.rtt.rto.val) seq.FAR.val ≤ row.timers.retransmit.val
  persist_floor : ∀ i row inc, ActiveRowInc mem laws s cs l i row inc →
    row.timers.persist ≠ seq.FAR →
    ∃ t_arm, t_arm ≤ row.now.val ∧
      min (t_arm + 1) seq.FAR.val ≤ row.timers.persist.val
  persist_at_una : ∀ i row inc, ActiveRowInc mem laws s cs l i row inc →
    PersistWake s.clock row
  time_wait_exact : ∀ i row inc, ActiveRowInc mem laws s cs l i row inc →
    row.state = .TimeWait →
    row.timers.time_wait.val =
      min (TcpProtoSpec.twAnchor inc.agreed inc.proto + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
    row.tw_at_far =
      decide (TcpProtoSpec.twAnchor inc.agreed inc.proto + 2 * TcpProtoSpec.mslMs = seq.FAR.val)
  time_wait_only : ∀ i row, SlotSome mem s i row →
    row.state ≠ .TimeWait →
    row.timers.time_wait = seq.FAR ∧ row.tw_at_far = false
  user_timeout_valid : ∀ i row, SlotSome mem s i row →
    row.user_timeout_at ≠ seq.FAR →
    row.user_timeout_ms ≠ seq.FAR ∧
    HasFourTuple row.state ∧
    (row.send.una.val < row.send.max.val ∨
     (row.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ row.probes_unanswered.val))
  idle_positive_and_eligible : ∀ i row, SlotSome mem s i row →
    row.timers.idle ≠ seq.FAR →
    IdleEligibleOrUserTimeoutActive row ∧
    ∃ t_arm, t_arm ≤ row.now.val ∧ t_arm < row.timers.idle.val
  idle_deadlines_exact : ∀ i row, SlotSome mem s i row →
    row.timers.idle.val = min row.keep_alive_at.val row.user_timeout_at.val ∧
    (row.keep_alive_ms = seq.FAR → row.keep_alive_owed = conn.KeepAlive.No) ∧
    (row.idle = conn.Idle.Off →
      row.keep_alive_at = seq.FAR ∧
      row.user_timeout_at = seq.FAR ∧
      row.keep_alive_owed = conn.KeepAlive.No) ∧
    (row.idle = conn.Idle.On →
      row.keep_alive_at.val = keepAliveDeadline row ∧
      row.user_timeout_at.val = userTimeoutDeadline row) ∧
    KaOwedDue row
  rtt_min_floor : ∀ i row, SlotSome mem s i row →
    1000 ≤ row.rtt_config.minimum.val ∧
    row.rtt_config =
      { granularity := 1#u64, initial_rto := 1000#u64,
        minimum := 1000#u64, maximum := some 60000#u64 }
  timers_wake_eq : ∀ i row, SlotSome mem s i row →
    row.timers.wake.val =
      min row.timers.retransmit.val
        (min row.timers.ack.val
          (min row.timers.time_wait.val
            (min row.timers.persist.val row.timers.idle.val)))

/-! ## Group 3 (`DueInv`): Liveness & obligation tracking -/

/-- Group 3 (`due`): Every pending RFC obligation (owed replies, active-open
initial `<SYN>`, delayed ACK deadline `< rx.t + 500` or `AckDeferredBelow`,
unacked RTO, gated ZWP persist/RTO, queued FIN, pending abort reset, pending
upward report) is armed or immediately ready to emit (`row.plan ≠ Nothing`). -/
structure DueInv {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (s : Tcp M Bf Rn Rw Ow)
    (cs : Nat → List (Inc Msg)) (l : List (CallsEv Msg)) : Prop where
  owed_conn_replies : ∀ i row inc, ActiveRowInc mem laws s cs l i row inc →
    TcpProtoSpec.owedReplies inc.agreed inc.proto ≠ [] →
    RowReadyOrDeferred row
  active_open_syn_due : ∀ i row inc, ActiveRowInc mem laws s cs l i row inc →
    row.state = .SynSent → row.send.next = row.send.iss →
    RowReadyOrDeferred row ∨
    (row.send.una.val < row.send.max.val ∧
      (row.timers.retransmit ≠ seq.FAR ∨ seq.FAR.val ≤ s.clock.val + max 1000 row.rtt.rto.val))
  ack_deadline_armed : ∀ i row inc idx rx, ActiveRowInc mem laws s cs l i row inc →
    inc.proto[idx]? = some (.received rx) →
    TcpProtoSpec.needsAck inc.agreed (inc.proto.take idx) rx = true →
    (∀ k tx, idx < k → inc.proto[k]? = some (.sent tx) →
      TcpProtoSpec.acksRx inc.agreed (inc.proto.take idx) rx tx = false) →
    row.state ≠ .Closed ∧ row.state ≠ .Listen ∧ row.state ≠ .SynSent ∧
    ((row.ack_owed = true ∧ row.owes = true) ∨
     (row.ack_owed = true ∧ (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 ∧
       (AckDeferredBelow l (slotRecordId i row) rx ∨ rx.t + TcpProtoSpec.ackDelayMs ≤ s.clock.val)) ∨
     (row.timers.ack ≠ seq.FAR ∧ row.timers.ack.val < rx.t + TcpProtoSpec.ackDelayMs))
  unacked_rto_armed : ∀ i row inc t0, ActiveRowInc mem laws s cs l i row inc →
    TcpProtoSpec.earliestOutstanding inc.agreed inc.proto = some t0 →
    row.send.una.val < row.send.max.val ∧
    (RowReadyOrDeferred row ∨ row.timers.retransmit ≠ seq.FAR ∨
      RtoProgressClock row s.clock)
  /-- While data is outstanding the retransmission timer runs (RFC 6298 5.1): a FAR
  deadline is the saturated one (`RtoProgressClock`, ECN hold included), or a FIN is queued
  on an owed row. A LISTEN row keeps the SND.UNA / SND.MAX of the connection it left
  (`listen_again`, arrive.rs:874) with its timers stopped. -/
  unacked_retransmit_armed : ∀ i row inc, ActiveRowInc mem laws s cs l i row inc →
    row.send.una.val < row.send.max.val →
    row.timers.retransmit ≠ seq.FAR ∨ RtoProgressClock row s.clock ∨
      row.state = .Listen
  zwp_armed : ∀ i row inc b, ActiveRowInc mem laws s cs l i row inc →
    TcpProtoSpec.peerAckWindow inc.agreed inc.proto = some (b, 0) →
    0 < row.send_buffer.len.val →
    (row.send.una = row.send.next →
      RowReadyOrDeferred row ∨ row.timers.persist ≠ seq.FAR ∨
        (row.send.una.val < row.send.max.val ∧ row.timers.retransmit ≠ seq.FAR) ∨
        RtoProgressClock row s.clock) ∧
    (row.send.una.val < row.send.next.val →
      RowReadyOrDeferred row ∨ row.timers.retransmit ≠ seq.FAR ∨
        RtoProgressClock row s.clock)
  fin_queued_progress : ∀ i row inc, ActiveRowInc mem laws s cs l i row inc →
    row.send.fin = conn.Fin.Queued →
    RowReadyOrDeferred row ∨
    row.send.una.val < row.send.max.val ∨
    QueuedOutputTimer row s.clock
  fin_queued_ready : ∀ i row inc, ActiveRowInc mem laws s cs l i row inc →
    row.send.fin = conn.Fin.Queued →
    row.send.una = row.send.max →
    row.send_buffer.len = 0#usize →
    row.ecn.timer_hold = false →
    RowReadyOrDeferred row
  unsent_progress : ∀ i row inc, ActiveRowInc mem laws s cs l i row inc →
    HasFourTuple row.state →
    row.state ≠ .SynSent →
    0 < row.send_buffer.len.val →
    row.send.una = row.send.max →
    RowReadyOrDeferred row ∨
    QueuedOutputTimer row s.clock
  pending_reset_tracked : ∀ i row, SlotSome mem s i row →
    row.reset ≠ conn.Reset.None → row.owes = true
  pending_report_pullable : ∀ i row inc, ActiveRowInc mem laws s cs l i row inc →
    ¬ TcpProtoSpec.NoPendingEndpointObligations tcpEndpointConfig inc.agreed
        (entries inc.log) inc.start.isReopened →
    row.reports.pending = true ∧ s.reports_owed = true

/-! ## Group 4 (`CleanAt`) & `HostWakeEq` -/

/-- Group 4 (`clean`): Holds after `prepare s now = ok (none, s')` and
`pull s' now = ok (.Nothing, _)`: the owed-reset ring is empty, no row has a
pending report, and every non-Closed non-deferred row has `owes = false`,
`reset = .None`, and `max s.clock now < timers.wake`. -/
def CleanAt {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (s : Tcp M Bf Rn Rw Ow) (now : U64) : Prop :=
  s.owed_len = 0#usize ∧
  (∀ i row, SlotSome mem s i row → row.reports.pending = false) ∧
  (∀ i row, SlotSome mem s i row → row.state ≠ .Closed →
    (row.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 →
    row.owes = false ∧ row.reset = conn.Reset.None ∧
    max s.clock.val (callTime now) < row.timers.wake.val)

/-- Exact wake characterization of `Tcp.earliest` (matching `Layer.wake` in
`layers/tcp/src/lib.rs`, including Form 2 `DEFERRED_OWED` / `COLD_DEFERRED`
clamping strictly past `deferred_at` and near-`U64.max` saturation guard). -/
def HostWakeEq {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (s : Tcp M Bf Rn Rw Ow) (w : U64) : Prop :=
  (tcpTakes mem).LayerInst.wake s = ok w ∧
  (w = seq.FAR →
    s.owed_len = 0#usize ∧
    (s.deferred_mask &&& DEFERRED_OWED) = 0#u8 ∧
    ∀ i row, SlotSome mem s i row →
      row.timers.wake = seq.FAR ∧
      (row.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0) ∧
  (s.deferred_mask ≠ 0#u8 →
    (∀ i row, SlotSome mem s i row →
      (row.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 →
      row.owes = false ∧ s.deferred_at.val < row.timers.wake.val) →
    s.deferred_at.val < seq.FAR.val - 1 →
    s.deferred_at.val < w.val)

/-! ## Top-level frozen relational invariant `TcpTopInv` / `TcpTopRel` -/

/-- CLOSE requests in the native history are stored as application calls. -/
def NoWireClose (log : List (HostEv Msg)) : Prop :=
  ∀ nm (tag : Tagged Msg) t, HostEv.conn nm tag ∈ log →
    tag.ev ≠ .entry (.wire (.closeRequested t))

theorem NoWireClose.nil : NoWireClose [] := by
  intro _ _ _ member
  cases member

theorem NoWireClose.append {l r : List (HostEv Msg)}
    (left : NoWireClose l) (right : NoWireClose r) : NoWireClose (l ++ r) := by
  intro nm tag t member
  rcases List.mem_append.mp member with inLeft | inRight
  · exact left nm tag t inLeft
  · exact right nm tag t inRight

theorem NoWireClose.conn {nm : Nat} {tag : Tagged Msg}
    (wellFormed : ∀ t, tag.ev ≠ .entry (.wire (.closeRequested t))) :
    NoWireClose [.conn nm tag] := by
  intro _ tag' t member
  have same := (HostEv.conn.inj (List.mem_singleton.mp member)).2
  rw [same]
  exact wellFormed t

theorem NoWireClose.nonConn {event : HostEv Msg}
    (other : ∀ nm tag, event ≠ .conn nm tag) : NoWireClose [event] := by
  intro nm tag _ member
  exact False.elim (other nm tag (List.mem_singleton.mp member).symm)

theorem NoWireClose.taggedList {nm : Nat} {tags : List (Tagged Msg)}
    (safe : ∀ tag ∈ tags, ∀ t, tag.ev ≠ .entry (.wire (.closeRequested t))) :
    NoWireClose (tags.map (HostEv.conn nm)) := by
  intro _ tag t member
  obtain ⟨event, present, equal⟩ := List.mem_map.mp member
  rw [← (HostEv.conn.inj equal).2]
  exact safe event present t

theorem NoWireClose.appendCalls {l es : List (CallsEv Msg)}
    (before : NoWireClose (toHostLog l)) (added : NoWireClose (toHostLog es)) :
    NoWireClose (toHostLog (l ++ es)) := by
  rw [toHostLog_append]
  exact before.append added

theorem NoWireClose.call {event : CallsEv Msg}
    (safe : ∀ nm (tag : Tagged Msg) t, event = .host (.conn nm tag) →
      tag.ev ≠ .entry (.wire (.closeRequested t))) : NoWireClose (toHostLog [event]) := by
  cases event
  case host native =>
    intro nm tag t member
    exact safe nm tag t (congrArg CallsEv.host (List.mem_singleton.mp member).symm)
  all_goals simp [NoWireClose, toHostLog]
  all_goals aesop

/-- No record event of the native history clears the RTT estimate: the layer never
logs `.rttCleared` (RFC 6298 section 5 leaves the clear a MAY; the native
estimator never forgets its estimate, and `layers/tcp` calls no `Estimator::clear`). -/
def NoRttClearLog (log : List (HostEv Msg)) : Prop :=
  ∀ nm (tag : Tagged Msg) t, HostEv.conn nm tag ∈ log → tag.ev ≠ .entry (.rttCleared t)

theorem NoRttClearLog.nil : NoRttClearLog [] := by
  intro _ _ _ member
  cases member

theorem NoRttClearLog.append {l r : List (HostEv Msg)}
    (left : NoRttClearLog l) (right : NoRttClearLog r) : NoRttClearLog (l ++ r) := by
  intro nm tag t member
  rcases List.mem_append.mp member with inLeft | inRight
  · exact left nm tag t inLeft
  · exact right nm tag t inRight

theorem NoRttClearLog.conn {nm : Nat} {tag : Tagged Msg}
    (wellFormed : ∀ t, tag.ev ≠ .entry (.rttCleared t)) :
    NoRttClearLog [.conn nm tag] := by
  intro _ tag' t member
  have same := (HostEv.conn.inj (List.mem_singleton.mp member)).2
  rw [same]
  exact wellFormed t

theorem NoRttClearLog.nonConn {event : HostEv Msg}
    (other : ∀ nm tag, event ≠ .conn nm tag) : NoRttClearLog [event] := by
  intro nm tag _ member
  exact False.elim (other nm tag (List.mem_singleton.mp member).symm)

theorem NoRttClearLog.taggedList {nm : Nat} {tags : List (Tagged Msg)}
    (safe : ∀ tag ∈ tags, ∀ t, tag.ev ≠ .entry (.rttCleared t)) :
    NoRttClearLog (tags.map (HostEv.conn nm)) := by
  intro _ tag t member
  obtain ⟨event, present, equal⟩ := List.mem_map.mp member
  rw [← (HostEv.conn.inj equal).2]
  exact safe event present t

theorem NoRttClearLog.appendCalls {l es : List (CallsEv Msg)}
    (before : NoRttClearLog (toHostLog l)) (added : NoRttClearLog (toHostLog es)) :
    NoRttClearLog (toHostLog (l ++ es)) := by
  rw [toHostLog_append]
  exact before.append added

theorem NoRttClearLog.call {event : CallsEv Msg}
    (safe : ∀ nm (tag : Tagged Msg) t, event = .host (.conn nm tag) →
      tag.ev ≠ .entry (.rttCleared t)) : NoRttClearLog (toHostLog [event]) := by
  cases event
  case host native =>
    intro nm tag t member
    exact safe nm tag t (congrArg CallsEv.host (List.mem_singleton.mp member).symm)
  all_goals simp [NoRttClearLog, toHostLog]
  all_goals aesop

/-- No record event of the log is an accepted active OPEN that names its
connection (an `opens` tag). -/
def NoActiveOpen (log : List (HostEv Msg)) : Prop :=
  ∀ nm (tag : Tagged Msg) t la b r op, HostEv.conn nm tag ∈ log →
    tag.ev = .entry (.user t (.openActive la b r)) → tag.opens = some op → False

theorem NoActiveOpen.nil : NoActiveOpen [] := by
  intro _ _ _ _ _ _ _ member
  cases member

theorem NoActiveOpen.append {l r : List (HostEv Msg)}
    (left : NoActiveOpen l) (right : NoActiveOpen r) : NoActiveOpen (l ++ r) := by
  intro nm tag t la b rc op member
  rcases List.mem_append.mp member with inLeft | inRight
  · exact left nm tag t la b rc op inLeft
  · exact right nm tag t la b rc op inRight

theorem NoActiveOpen.conn {nm : Nat} {tag : Tagged Msg}
    (other : ∀ t la b r, tag.ev ≠ .entry (.user t (.openActive la b r))) :
    NoActiveOpen [.conn nm tag] := by
  intro _ tag' t la b r _ member call _
  have same := (HostEv.conn.inj (List.mem_singleton.mp member)).2
  rw [same] at call
  exact other t la b r call

theorem NoActiveOpen.nonConn {event : HostEv Msg}
    (other : ∀ nm tag, event ≠ .conn nm tag) : NoActiveOpen [event] := by
  intro nm tag _ _ _ _ _ member
  exact False.elim (other nm tag (List.mem_singleton.mp member).symm)

theorem NoActiveOpen.taggedList {nm : Nat} {tags : List (Tagged Msg)}
    (safe : ∀ tag ∈ tags, ∀ t la b r, tag.ev ≠ .entry (.user t (.openActive la b r))) :
    NoActiveOpen (tags.map (HostEv.conn nm)) := by
  intro _ tag t la b r _ member call _
  obtain ⟨event, present, equal⟩ := List.mem_map.mp member
  rw [← (HostEv.conn.inj equal).2] at call
  exact safe event present t la b r call

theorem NoActiveOpen.appendCalls {l es : List (CallsEv Msg)}
    (before : NoActiveOpen (toHostLog l)) (added : NoActiveOpen (toHostLog es)) :
    NoActiveOpen (toHostLog (l ++ es)) := by
  rw [toHostLog_append]
  exact before.append added

theorem NoActiveOpen.call {event : CallsEv Msg}
    (safe : ∀ nm (tag : Tagged Msg) t la b r, event = .host (.conn nm tag) →
      tag.ev ≠ .entry (.user t (.openActive la b r))) : NoActiveOpen (toHostLog [event]) := by
  cases event
  case host native =>
    intro nm tag t la b r _ member call _
    exact safe nm tag t la b r (congrArg CallsEv.host (List.mem_singleton.mp member).symm) call
  all_goals simp [NoActiveOpen, toHostLog]
  all_goals aesop

theorem NoActiveOpen.notOpen {nm : Nat} {xs : List (Tagged Msg)}
    (notOpen : ∀ x ∈ xs, x.ev.isOpen = false) : NoActiveOpen (xs.map (HostEv.conn nm)) :=
  NoActiveOpen.taggedList fun tag member t la b r call => by
    have closed := notOpen tag member
    simp [call, Ev.isOpen] at closed

/-- Every accepted active OPEN that names its connection is the first event
of its record: a native active OPEN takes a fresh connection name (the
slot's generation is bumped). -/
def OpenFirstLog (log : List (HostEv Msg)) : Prop :=
  ∀ nm, Uniq.OpenFirst (subLog nm log)

theorem OpenFirstLog.nil : OpenFirstLog [] := by
  intro _ _ _ _ _ _ _ _ get
  simp [subLog] at get

theorem OpenFirstLog.append {l r : List (HostEv Msg)}
    (before : OpenFirstLog l) (added : NoActiveOpen r) : OpenFirstLog (l ++ r) := by
  intro nm k x t la b rc op get call opens
  rw [Uniq.subLog_append] at get
  rcases Nat.lt_or_ge k (subLog nm l).length with early | late
  · rw [List.getElem?_append_left early] at get
    exact before nm k x t la b rc op get call opens
  · rw [List.getElem?_append_right late] at get
    exact (added nm x t la b rc op (Uniq.mem_subLog (List.mem_of_getElem? get)) call opens).elim

theorem OpenFirstLog.appendCalls {l es : List (CallsEv Msg)}
    (before : OpenFirstLog (toHostLog l)) (added : NoActiveOpen (toHostLog es)) :
    OpenFirstLog (toHostLog (l ++ es)) := by
  rw [toHostLog_append]
  exact before.append added

private theorem subLog_nil_of_not_mem_names {nm : Nat} :
    ∀ {l : List (HostEv Msg)}, nm ∉ names l → subLog nm l = []
  | [], _ => rfl
  | .conn n _ :: rest, fresh => by
    have ne : n ≠ nm := fun same => fresh (by simp [names, same])
    have rest_fresh : nm ∉ names rest := fun inRest => fresh (by simp [names, inRest])
    simp [subLog, ne, subLog_nil_of_not_mem_names rest_fresh]
  | .closed .. :: rest, fresh | .listen .. :: rest, fresh | .ignored .. :: rest, fresh
  | .discarded .. :: rest, fresh | .refused .. :: rest, fresh => by
    simp only [names] at fresh
    simp [subLog, subLog_nil_of_not_mem_names fresh]

/-- A record event under a name the log has not used is its record's first
event, whatever it is. -/
theorem OpenFirstLog.fresh {l : List (HostEv Msg)} {nm : Nat} {tag : Tagged Msg}
    (before : OpenFirstLog l) (fresh : nm ∉ names l) : OpenFirstLog (l ++ [.conn nm tag]) := by
  intro n k x t la b rc op get call opens
  by_cases same : nm = n
  · subst same
    rw [Uniq.subLog_append, subLog_nil_of_not_mem_names fresh] at get
    simp only [subLog, ↓reduceIte, List.nil_append] at get
    cases k with
    | zero => rfl
    | succ k => simp at get
  · rw [Uniq.subLog_append] at get
    have none : subLog n [HostEv.conn nm tag] = [] := by simp [subLog, same]
    rw [none, List.append_nil] at get
    exact before n k x t la b rc op get call opens

/-- Frozen v2 4-group relational invariant for `Tcp` over `HostCalls.form`. -/
structure TcpTopInv {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config)
    (key : Std.Array U8 32#usize)
    (s : Tcp M Bf Rn Rw Ow) (l : List (CallsEv Msg)) (h : List LayerEv) : Prop where
  kept       : Kept (tcpHostForm config.receive_bytes key) tcpReading l h
  clock_inv  : ClockInv mem laws config.receive_bytes key s l
  host_queue : HostQueueInv mem laws s l
  witness    : ∃ cs,
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs ∧
    RowsInv mem laws config key s cs l ∧
    NotBeforeInv mem laws s cs l ∧
    DueInv mem laws s cs l
  no_wire_close : NoWireClose (toHostLog l)
  no_rtt_cleared : NoRttClearLog (toHostLog l)
  open_first : OpenFirstLog (toHostLog l)

/-- Relation alias passed to `MeetsRfc`. -/
abbrev TcpTopRel {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config)
    (key : Std.Array U8 32#usize) :
    Tcp M Bf Rn Rw Ow → List (CallsEv Msg) → List LayerEv → Prop :=
  TcpTopInv mem laws config key

/-! ## Convenience projections for Phases 1–4 -/

/-- An ESTABLISHED slot cannot have a sent FIN. -/
theorem RowsInv.est_fin_unsent {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (rows : RowsInv mem laws config key s cs l) (i : Usize) (row : conn.Conn Bf Rn)
    (slot : SlotSome mem s i row) (established : row.state = .Established)
    (at' : U64) : row.send.fin ≠ conn.Fin.Sent at' := by
  rw [rows.est_fin_none i row slot established]
  intro sent
  cases sent

/-- A row with no FIN marker has no application CLOSE in its matched log. -/
theorem RowMatchesInc.no_close_call_of_fin_none {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (matched : RowMatchesInc lwB lwE l nm row inc)
    (live : HasFourTuple row.state) (fin : row.send.fin = .None) :
    (entries inc.log).any Entry.closeCall = false := by
  cases closeCall : (entries inc.log).any Entry.closeCall with
  | false => rfl
  | true => exact False.elim (((matched.fin_called_iff live).mpr closeCall) fin)

/-- In a matched log that records CLOSE using the application entry, the
absence of a FIN marker excludes every protocol CLOSE request. -/
theorem RowMatchesInc.no_close_requested_of_fin_none {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (matched : RowMatchesInc lwB lwE l nm row inc)
    (live : HasFourTuple row.state) (fin : row.send.fin = .None)
    (wire : ∀ t, Entry.wire (.closeRequested t) ∉ entries inc.log) :
    ∀ t, Event.closeRequested t ∉ inc.proto := by
  intro t requested
  change Event.closeRequested t ∈ proj (entries inc.log) at requested
  obtain ⟨entry, member, project⟩ := List.mem_filterMap.mp requested
  cases entry <;> simp [Entry.event?] at project
  case wire event =>
    subst event
    exact wire t member
  case user time call =>
    cases call <;> simp [Entry.event?] at project
    have closed : (entries inc.log).any Entry.closeCall = true :=
      List.any_eq_true.mpr ⟨Entry.user time .close, member, rfl⟩
    rw [matched.no_close_call_of_fin_none live fin] at closed
    cases closed

/-- Extract `hlost` directly from `RowsInv` for any present slot `i`. -/
theorem hlost_of_rowsInv {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (hrows : RowsInv mem laws config key s cs l) {i : Usize} {row : conn.Conn Bf Rn}
    (hslot : SlotSome mem s i row) :
    row.resend = conn.Resend.Lost →
      ∃ lw : PoolProofs.Lawful
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst,
        TcpProtoSpec.SackRecovery.Apart (TcpLayerSackInv.boardOf (lw.view row.sacked.rows) row.sacked.len) ∧
        ∀ r ∈ TcpLayerSackInv.boardOf (lw.view row.sacked.rows) row.sacked.len,
          r.2 ≤ row.send.max.val :=
  TcpLayerSackInv.hlost_of_sack_inv (runsLaw laws) (hrows.slot_wf i row hslot).sack_board

/-- Extract `finAt` directly from `RowsInv` for any non-Closed, non-Listen slot `i`. -/
theorem finAt_of_rowsInv {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (hrows : RowsInv mem laws config key s cs l) {i : Usize} {row : conn.Conn Bf Rn}
    (hslot : SlotSome mem s i row) (hft : HasFourTuple row.state) :
    ∀ at' : U64, row.send.fin = conn.Fin.Sent at' →
      row.send.una.val ≤ at'.val →
      row.send.una.val + row.send_buffer.len.val ≤ at'.val := by
  intro at' hfin hle
  have heq := ((hrows.connected hslot hft).fin_sent at' hfin).1 hle
  unfold textStart at heq
  omega

/-- A row in SYN-SENT holds no out-of-order text (`pre_sync_clean`). -/
theorem synSent_early_empty_of_rowsInv {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (hrows : RowsInv mem laws config key s cs l) {i : Usize} {row : conn.Conn Bf Rn}
    (hslot : SlotSome mem s i row) (hst : row.state = .SynSent) :
    row.early.len = 0#usize :=
  ((hrows.pre_sync_clean i row hslot).2.2 hst).2.2.2.2

end TcpLayerTopInv

namespace TcpLayerTopFrame
open TcpLayerTopInv

section ProbeAt
variable {Bf Rn : Type}

/-- `probe_at_sync` read off a live row outside TIME-WAIT. -/
theorem probeAt_of_live {row : conn.Conn Bf Rn} {a : TcpProtoSpec.Agreed} {q : List TcpProtoSpec.Event}
    (h : ProbeAtSync row a q) (hft : HasFourTuple row.state)
    (hntw : row.state ≠ .TimeWait) :
    row.retrans.probe_at = seq.FAR ∨
    ((row.state ≠ .SynSent ∧ row.state ≠ .SynReceived) ∧ row.retrans.probe_at.val ≤ row.send.una.val ∧
      (row.retrans.probe_at = row.send.una →
        row.send.una.val < row.send.max.val ∧ probeLatched a q = true)) := by
  unfold ProbeAtSync at *
  rcases h (Or.inl hft) hntw with h0 | ⟨⟨-, s1, s2⟩, h1, h2⟩
  · exact Or.inl h0
  · exact Or.inr ⟨⟨s1, s2⟩, h1, h2⟩

/-- `probe_at_sync` for a live row outside TIME-WAIT from the probe position's facts. -/
theorem probeAt_holds {row : conn.Conn Bf Rn} {a : TcpProtoSpec.Agreed} {q : List TcpProtoSpec.Event}
    (h : HasFourTuple row.state → row.state ≠ .TimeWait →
      row.retrans.probe_at = seq.FAR ∨
      ((row.state ≠ .SynSent ∧ row.state ≠ .SynReceived) ∧ row.retrans.probe_at.val ≤ row.send.una.val ∧
        (row.retrans.probe_at = row.send.una →
          row.send.una.val < row.send.max.val ∧ probeLatched a q = true)))
    (hfar : row.state = .Listen → row.retrans.probe_at = seq.FAR) :
    ProbeAtSync row a q := by
  unfold ProbeAtSync at *
  intro hft hntw
  rcases hft with hft | hl
  · rcases h hft hntw with h0 | ⟨⟨s1, s2⟩, h1, h2⟩
    · exact Or.inl h0
    · exact Or.inr ⟨⟨hft, s1, s2⟩, h1, h2⟩
  · exact Or.inl (hfar hl)

/-- After SND.UNA moved up, a recorded probe no longer names it. -/
theorem probeAt_advance {row row' : conn.Conn Bf Rn} {a a' : TcpProtoSpec.Agreed} {q q' : List TcpProtoSpec.Event}
    (h : ProbeAtSync row a q) (hft : HasFourTuple row.state)
    (hntw : row.state ≠ .TimeWait)
    (hpa : row'.retrans.probe_at = row.retrans.probe_at)
    (hadv : row.send.una.val < row'.send.una.val)
    (hst : row'.state ≠ .Listen)
    (hpre : row'.state = .SynSent ∨ row'.state = .SynReceived →
      row.state = .SynSent ∨ row.state = .SynReceived) :
    ProbeAtSync row' a' q' := by
  refine probeAt_holds (fun _ _ => ?_) (fun hl => absurd hl hst)
  rw [hpa]
  rcases probeAt_of_live h hft hntw with h0 | ⟨⟨s1, s2⟩, h1, -⟩
  · exact Or.inl h0
  · refine Or.inr ⟨⟨fun e => ?_, fun e => ?_⟩, by omega, fun he => ?_⟩
    · rcases hpre (Or.inl e) with e' | e'
      · exact s1 e'
      · exact s2 e'
    · rcases hpre (Or.inr e) with e' | e'
      · exact s1 e'
      · exact s2 e'
    · have := congrArg UScalar.val he
      omega

/-- A row whose SND.UNA and SND.MAX are kept and whose recorded probe is kept, against a log
that keeps the latch. -/
theorem probeAt_same {row row' : conn.Conn Bf Rn} {a a' : TcpProtoSpec.Agreed} {q q' : List TcpProtoSpec.Event}
    (h : ProbeAtSync row a q) (hft : HasFourTuple row.state)
    (hntw : row.state ≠ .TimeWait)
    (hpa : row'.retrans.probe_at = row.retrans.probe_at)
    (huna : row'.send.una = row.send.una) (hmax : row.send.max.val ≤ row'.send.max.val)
    (hst : row'.state ≠ .Listen)
    (hpre : row'.state = .SynSent ∨ row'.state = .SynReceived →
      row.state = .SynSent ∨ row.state = .SynReceived)
    (hlatch : probeLatched a q = true → probeLatched a' q' = true) :
    ProbeAtSync row' a' q' := by
  refine probeAt_holds (fun _ _ => ?_) (fun hl => absurd hl hst)
  rw [hpa, huna]
  rcases probeAt_of_live h hft hntw with h0 | ⟨⟨s1, s2⟩, h1, h2⟩
  · exact Or.inl h0
  · refine Or.inr ⟨⟨fun e => ?_, fun e => ?_⟩, h1, fun he => ⟨by have := (h2 he).1; omega, hlatch (h2 he).2⟩⟩
    · rcases hpre (Or.inl e) with e' | e'
      · exact s1 e'
      · exact s2 e'
    · rcases hpre (Or.inr e) with e' | e'
      · exact s1 e'
      · exact s2 e'

/-- Nothing is recorded: `probe_at = FAR`. -/
theorem probeAt_far {row : conn.Conn Bf Rn} {a : TcpProtoSpec.Agreed} {q : List TcpProtoSpec.Event}
    (h : row.retrans.probe_at = seq.FAR) : ProbeAtSync row a q :=
  fun _ _ => Or.inl h

/-- A row in the same state whose SND.UNA and recorded probe are kept and whose SND.MAX does
not fall, against a log that keeps the latch. -/
theorem probeAt_keep {row row' : conn.Conn Bf Rn} {a a' : TcpProtoSpec.Agreed} {q q' : List TcpProtoSpec.Event}
    (h : ProbeAtSync row a q)
    (hst : row'.state = row.state)
    (hpa : row'.retrans.probe_at = row.retrans.probe_at)
    (huna : row'.send.una = row.send.una) (hmax : row.send.max.val ≤ row'.send.max.val)
    (hlatch : probeLatched a q = true → probeLatched a' q' = true) :
    ProbeAtSync row' a' q' := by
  unfold ProbeAtSync at *
  intro hft hntw
  rw [hst] at hft hntw
  rw [hpa, huna, hst]
  rcases h hft hntw with h0 | ⟨h1, h2, h3⟩
  · exact Or.inl h0
  · exact Or.inr ⟨h1, h2, fun he => ⟨by have := (h3 he).1; omega, hlatch (h3 he).2⟩⟩

/-- A LISTEN row records no persist probe. -/
theorem probeAt_listen_far {row : conn.Conn Bf Rn} {a : TcpProtoSpec.Agreed} {q : List TcpProtoSpec.Event}
    (h : ProbeAtSync row a q) (hl : row.state = .Listen) : row.retrans.probe_at = seq.FAR := by
  unfold ProbeAtSync at h
  rcases h (Or.inr hl) (by rw [hl]; exact fun h0 => nomatch h0) with h0 | ⟨⟨hf, -⟩, -⟩
  · exact h0
  · rw [hl] at hf; exact (show False from hf).elim

/-- A SYN-SENT or SYN-RECEIVED row records no persist probe. -/
theorem probeAt_presync_far {row : conn.Conn Bf Rn} {a : TcpProtoSpec.Agreed} {q : List TcpProtoSpec.Event}
    (h : ProbeAtSync row a q) (hs : row.state = .SynSent ∨ row.state = .SynReceived) :
    row.retrans.probe_at = seq.FAR := by
  unfold ProbeAtSync at h
  have hft : HasFourTuple row.state := by rcases hs with e | e <;> rw [e] <;> trivial
  have hntw : row.state ≠ .TimeWait := by rcases hs with e | e <;> rw [e] <;> exact fun h0 => nomatch h0
  rcases h (Or.inl hft) hntw with h0 | ⟨⟨-, s1, s2⟩, -⟩
  · exact h0
  · rcases hs with e | e
    · exact absurd e s1
    · exact absurd e s2
end ProbeAt

end TcpLayerTopFrame
