import TcpLayerTopCloseArriveFinTake
import TcpLayerTopCloseArriveClosingGo
import TcpLayerTopCloseArriveClosingGoStep
import TcpLayerTopCloseArriveTotal
import TcpLayerTopDataArriveRst
import TcpLayerTopTimersTickRelOut
import TcpLayerTopDataTick

/-! # Phase 3 (close): incoming peer `<FIN>` on an open data row (`peerFin`)

RFC 9293 §3.10.7.4 (ESTABLISHED, FIN-WAIT-1, FIN-WAIT-2, CLOSE-WAIT) for any
selected segment carrying `<FIN>` (`CloseArrivalInputs.peer_fin` /
`CloseArrivalLeaves.peer_fin`).

What this module proves from the actual translated Rust code, with zero edits
to `TcpLayerTopInv` or existing Phase 2/3 modules:

1. **Open-data take path (`TakePath`)**:
   * `take_general_closeWait_spec`: `TakeOut` for a CLOSE-WAIT row, completing
     the four-state quartet alongside `TcpLayerTopCloseArriveFinTake`'s
     `take_general_{established,finWait1,finWait2}_spec`.
   * `take_general_open_ticked` & `take_general_open_ticked_closed`: the unified
     selected-row `Tcp.take_general` writers for every `IsOpenDataState` row
     (`Established`, `FinWait1`, `FinWait2`, `CloseWait`) after the quiet tick,
     for non-closed/non-listen and closed outcomes respectively.

2. **Bumped host, native totality, and in-range ACK = `Go` (`Return`)**:
   * `bumped_rel_open`: clock step + selected row clock bump keeps `TcpTopRel`.
   * `peer_fin_returns`: `arrive_open_general_with` returns `ok (.None, final)`
     for every decoding of a selected `peerFin` arrival on any open data row.
   * `open_data_ack_always_go`: on `Established`, `FinWait1`, `FinWait2`, and
     `CloseWait`, an in-range ACK in `arrive_ack_with` **always** returns
     `arrive.Step.Go` (so no `nonGo` arm exists for `peerFin`).

3. **Processed-row interface (`GoInterface`)**:
   * `PeerFinGoStep`: the row-level Go interface for `IsOpenDataState` with
     `FIN = true` (mirroring `TcpLayerTopCloseArriveClosingGo.CloseGoStep`).
   * `PeerFinGoInputs` & `peerFinGoStep_of_inputs`: the factored producer
     through `TcpLayerTopDataGeneralGoAdvReact.go_slice_reads_open` and
     `procOut_of_adv`, supporting out-of-order queues `q` and urgent reports
     `optUrg`.

4. **Quiet & full `peerFin` selected branch (`PeerFin`)**:
   * `peerFin_arrival_quiet`: proves `ArriveObl` for every quiet `peerFin`
     arrival on `Established`, `FinWait1`, `FinWait2`, `CloseWait`:
     - group-address discard (`arrive_close_transport`);
     - `<FIN>` bypasses header prediction (`arrive_open_with_reduce_spec`);
     - `<RST>` at `RCV.NXT` closes the row and queues `Aborted`
       (`arrive_reset_sync_spec`, `take_general_open_ticked_closed`,
       `arrive_reset_step_rel`);
     - non-process drops write back the `owing` row
       (`take_general_open_ticked`, `arrive_nonProcess_step_rel`);
     - in-range ACKs always take `step = .Go`, discharging through
       `PeerFinGoStep`, `arrive_process_step_rel_of_out`, and
       `take_general_open_ticked`;
     - `CrossingOffers` is automatically discharged whenever `SND.UNA ≠ ISS`.
   * `open_data_due_tick`: executes `Tcp.tick_row_for_take` when a wake timer is
     due on an open data row (mirroring `TcpLayerTopCloseArriveClosingDue.close_due_tick`).
   * `peerFin_arrival`: top-level producer matching `CloseArrivalInputs.peer_fin`,
     splitting on whether the row's wake timer is due at the arrival clock.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseArriveClosingLastAck (arrivalClock DecodedArrival sackUsed step_now)
open TcpLayerTopCloseArriveClosingGo
  (below_of_dgArrival takeSeg_facts crossingSynAck_false_of_no_syn runSack runSackLen CloseRun)
open TcpLayerTopDataGeneralProcEvs (procEv)
open TcpLayerTopDataGeneralDefs
open TcpLayerTopHandshakeSynRecvTake (StampMarks ResetMarks)
open TcpLayerTopHandshakeTakeRow (TakeOut)
open TcpLayerTopTimersTickTake TcpLayerTopTimersTickRelOut

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArrivePeerFin

/-! ## Section 1: Open-data state & take path helpers -/

-- Names expected by `take_row_proof` (`TcpLayerTopHandshakeTakeRow`).
private theorem seg_stamps_none (sg : arrive.Seg) (h : sg.stamps = none) :
    ({ sg with stamps := none } : arrive.Seg) = sg :=
  TcpLayerTopCloseArriveFinTake.seg_stamps_none sg h

private theorem seg_stamps_some (sg : arrive.Seg) (p : U32 × U32) (h : sg.stamps = some p) :
    ({ sg with stamps := some p } : arrive.Seg) = sg :=
  TcpLayerTopCloseArriveFinTake.seg_stamps_some sg p h

private theorem with_state_self {B E : Type} (r : conn.Conn B E) (st : conn.State)
    (h : r.state = st) : ({ r with incarnation.state := st } : conn.Conn B E) = r :=
  TcpLayerTopCloseArriveFinTake.with_state_self r st h

/-- `Tcp.take_general` for a segment selecting a `CloseWait` row: the host after it
holds the row `arrive_row_with` leaves (or the queue-full `Untaken`). -/
theorem take_general_closeWait_spec {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (sy : Syns) (ce : Bool) (now now1 : U64)
    (decoded : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg)
    (at_ : Usize) (s2 : Tcp M Bf Rn Rw Ow) (row2 : conn.Conn Bf Rn)
    (back : Option (conn.Conn Bf Rn) → Rw) (ends : conn.Ends) (wr : Bool)
    (present : Bool) (ecr : U32)
    (hclk : Tcp.step_clock mem s now = ok (now1, { s with clock := now1 }))
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy net = ok false)
    (hmarks : StampMarks sg present ecr)
    (hfind : Tcp.find_for mem { s with clock := now1 } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_))
    (htick : Tcp.tick_row_for_take mem { s with clock := now1 } at_ now1 = ok (false, s2))
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s2.rows at_ = ok (some row2, back))
    (hst2 : row2.state = .CloseWait)
    (hends : ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ends)
    (hrw : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok wr) :
    TakeOut mem laws s net bytes sy ce now now1 decoded sg at_ s2 row2 back ends wr present ecr := by
  take_row_proof hst2

#print axioms take_general_closeWait_spec

/-- What an open data state (`Established`, `FinWait1`, `FinWait2`, `CloseWait`) is not. -/
theorem open_data_state_ne {st : conn.State} (h : IsOpenDataState st) :
    st ≠ .Closed ∧ st ≠ .TimeWait ∧ st ≠ .Listen ∧ st ≠ .SynReceived ∧ st ≠ .SynSent := by
  cases st <;> simp [IsOpenDataState] at h ⊢

/-- Every open data state has a four-tuple. -/
theorem open_data_has_four_tuple {st : conn.State} (h : IsOpenDataState st) :
    HasFourTuple st := by
  cases st <;> simp [IsOpenDataState, HasFourTuple] at h ⊢

/-- Every open data state is a synchronized state (`SyncState`). -/
theorem open_data_sync_state {st : conn.State} (h : IsOpenDataState st) :
    TcpLayerTopCloseArriveTotal.SyncState st := by
  cases st with
  | Established => exact Or.inl rfl
  | FinWait1 => exact Or.inr (Or.inl rfl)
  | FinWait2 => exact Or.inr (Or.inr (Or.inl rfl))
  | CloseWait => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | _ => simp [IsOpenDataState] at h

/-- Every open data state is an `OpenWithState`. -/
theorem open_data_open_with_state {st : conn.State} (h : IsOpenDataState st) :
    TcpLayerTopDataGeneralRowWith.OpenWithState st := by
  cases st with
  | Established => exact Or.inr (Or.inl rfl)
  | FinWait1 => exact Or.inr (Or.inr (Or.inl rfl))
  | FinWait2 => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | CloseWait => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  | _ => simp [IsOpenDataState] at h

/-- Every open data state has synchronized `rowPhase`. -/
theorem open_data_rowPhase {B E : Type} {c : conn.Conn B E} (h : IsOpenDataState c.state) :
    rowPhase c = .synchronized := by
  cases hst : c.state <;> simp [IsOpenDataState, rowPhase, hst] at h ⊢

/-- Every open data state is in the 6-state open-row disjunction. -/
theorem open_data_state6 {st : conn.State} (h : IsOpenDataState st) :
    st = .Established ∨ st = .FinWait1 ∨ st = .FinWait2 ∨
      st = .CloseWait ∨ st = .Closing ∨ st = .LastAck :=
  open_data_sync_state h

/-- Convert `TargetsRow`'s `Nat`-level FIN flag witness to the `U8` bitmask test. -/
theorem fin_bit_u8_of_nat (f : U8) (h : ((f.val &&& arrive.FIN.val) != 0) = true) :
    ((f &&& arrive.FIN) != 0#u8) = true := by
  simp only [bne_iff_ne, ne_eq] at h ⊢
  intro hzero
  have hv := congrArg UScalar.val hzero
  rw [UScalar.val_and] at hv
  exact h hv

/-- Convert the `U8` FIN bitmask test to `TcpProtoSpec.Flags.ofNat`. -/
theorem flags_fin_of_u8 (f : U8) (h : ((f &&& arrive.FIN) != 0#u8) = true) :
    (TcpProtoSpec.Flags.ofNat f.val).fin = true := by
  have h1 := TcpLayerArrive.has_fin f
  rw [TcpLayerTopCloseArriveSpec.arrive_has_spec, h] at h1
  exact (Result.ok_injective h1).symm

/-- Shared `TakeOut` dispatch over all four `IsOpenDataState` states after the quiet tick. -/
private theorem take_general_open_takeOut {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (sy : Syns) (ce : Bool) (now now1 : U64)
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    {i : Usize} {row : conn.Conn Bf Rn}
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy net = ok false)
    (hfind : Tcp.find_for mem { s with clock := now1 } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i))
    (hslot : SlotSome mem s i row)
    (hst : IsOpenDataState row.state)
    (hclk : Tcp.step_clock mem s now = ok (now1, { s with clock := now1 }))
    (hle : row.now.val ≤ now1.val)
    (hwake : ¬ (row.timers.wake ≤ now1 ∧ row.timers.wake < seq.FAR))
    (htw : ¬ (now1 = seq.FAR ∧ row.tw_at_far = true)) :
    ∃ (back : Option (conn.Conn Bf Rn) → Rw) (back2 : Option (conn.Conn Bf Rn) → Rw)
      (ends : conn.Ends) (present : Bool) (ecr : U32),
      let row0 : conn.Conn Bf Rn := { row with now := now1 }
      let s2 : Tcp M Bf Rn Rw Ow := { s with
        clock := now1
        rows := back (some row0)
        reports_owed := row.reports.pending || s.reports_owed
        advice_owed := row.retrans.negative_advice_owed || s.advice_owed }
      TakeOut mem laws s net bytes sy ce now now1 decoded sg i s2 row0 back2 ends false present ecr ∧
      (∀ final : conn.Conn Bf Rn,
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count (back2 (some final)) =
          mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows ∧
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back2 (some final)) i = ok (some final) ∧
        (∀ j, j ≠ i → mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back2 (some final)) j =
          mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)) := by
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
      (open_data_state_ne hst).1
    rw [hite] at e
    exact e
  have hrow2 : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s2.rows i = ok (some row0) := by
    change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some row0)) i = _
    rw [eread]; simp
  obtain ⟨o2, back2, erow2, emut2⟩ := laws.rows.1 s2.rows i
  rw [hrow2] at erow2
  obtain rfl := TcpLayerArrive.ok_inj erow2
  have hst0 : IsOpenDataState row0.state := hst
  have hreset := TcpLayerTopCloseArriveSpec.row_would_owe_reset_phase3_spec mem s2 i row0 sg
    hrow2 (Or.inr hst0)
  obtain ⟨ends, hends, -, -, -⟩ := TcpLayerTopHandshakeRowSpecs.ends_of_spec net
    decoded.fields.source_port decoded.fields.destination_port
  obtain ⟨present, ecr, hmarks⟩ := TcpLayerTopHandshakeSynRecvTake.stampMarks_exists sg
  have hout : TakeOut mem laws s net bytes sy ce now now1 decoded sg i s2 row0 back2 ends false present ecr := by
    cases hstEq : row0.state with
    | Established =>
      exact TcpLayerTopCloseArriveFinTake.take_general_established_spec mem laws s net bytes sy ce
        now now1 decoded sg i s2 row0 back2 ends false present ecr hclk hdec hseg hign hmarks
        hfind htick emut2 hstEq hends (fun _ => hreset)
    | FinWait1 =>
      exact TcpLayerTopCloseArriveFinTake.take_general_finWait1_spec mem laws s net bytes sy ce
        now now1 decoded sg i s2 row0 back2 ends false present ecr hclk hdec hseg hign hmarks
        hfind htick emut2 hstEq hends (fun _ => hreset)
    | FinWait2 =>
      exact TcpLayerTopCloseArriveFinTake.take_general_finWait2_spec mem laws s net bytes sy ce
        now now1 decoded sg i s2 row0 back2 ends false present ecr hclk hdec hseg hign hmarks
        hfind htick emut2 hstEq hends (fun _ => hreset)
    | CloseWait =>
      exact take_general_closeWait_spec mem laws s net bytes sy ce
        now now1 decoded sg i s2 row0 back2 ends false present ecr hclk hdec hseg hign hmarks
        hfind htick emut2 hstEq hends (fun _ => hreset)
    | _ => simp [IsOpenDataState, hstEq] at hst0
  refine ⟨back, back2, ends, present, ecr, hout, fun final => ?_⟩
  obtain ⟨ecount2, eread2⟩ := laws.rows.2.1 s2.rows i row0 back2 emut2 final
  refine ⟨ecount2.trans ecount, by rw [eread2]; simp, fun j hj => ?_⟩
  rw [eread2]; simp only [hj, ↓reduceIte]
  change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some row0)) j = _
  rw [eread]; simp only [hj, ↓reduceIte]

/-- The selected open data row (`Established`, `FinWait1`, `FinWait2`, or `CloseWait`),
its clock stepped to `now1` by the quiet tick, is written back by `Tcp.take_general`
when the decoded arrival leaves it neither `Closed` nor `Listen` with no reply. -/
theorem take_general_open_ticked {M Bf Rn Rw Ow : Type}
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
    (hst : IsOpenDataState row.state)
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
  obtain ⟨back, back2, ends, present, ecr, hout, hrows⟩ :=
    take_general_open_takeOut mem laws s net bytes sy ce now now1 hdec hseg hign hfind hslot hst
      hclk hle hwake htw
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
  obtain ⟨hcnt, hat, hother⟩ := hrows final
  exact ⟨back2 (some final), htake, hcnt, hat, hother⟩

#print axioms take_general_open_ticked

/-- The selected open data row (`Established`, `FinWait1`, `FinWait2`, or `CloseWait`),
its clock stepped to `now1` by the quiet tick, is written back by `Tcp.take_general`
when the decoded arrival closes it (`final.state = .Closed`, e.g., on `<RST>`). -/
theorem take_general_open_ticked_closed {M Bf Rn Rw Ow : Type}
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
    (hst : IsOpenDataState row.state)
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
    (hfinal : final.state = .Closed) :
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
  obtain ⟨back, back2, ends, present, ecr, hout, hrows⟩ :=
    take_general_open_takeOut mem laws s net bytes sy ce now now1 hdec hseg hign hfind hslot hst
      hclk hle hwake htw
  have hmarksF : ResetMarks mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst final 0#u8 none :=
    ⟨fun _ => ⟨rfl, rfl⟩, fun hn => False.elim (hn.1 hfinal)⟩
  have htake := (hout.2 (by rintro ⟨_, h⟩; cases h) .None final 0#u8 none harr hmarksF).1 rfl
  obtain ⟨hcnt, hat, hother⟩ := hrows final
  exact ⟨back2 (some final), htake, hcnt, hat, hother⟩

#print axioms take_general_open_ticked_closed

/-! ## Section 2: Bumped host, native totality, and in-range ACK = `Go` -/

/-- The arrival clock is `max now.val s.clock.val`. -/
theorem arrivalClock_val {M Bf Rn Rw Ow : Type} (s : Tcp M Bf Rn Rw Ow) (now : U64) :
    (arrivalClock s now).val = max now.val s.clock.val := by
  unfold arrivalClock
  by_cases hgt : now > s.clock
  · have : s.clock.val < now.val := hgt; simp only [hgt, ↓reduceIte]; omega
  · have : ¬ (s.clock.val < now.val) := hgt; simp only [hgt, ↓reduceIte]; omega

/-- Stepping the host clock to `arrivalClock s now` and moving slot `i`'s row clock to
`arrivalClock s now` preserves `TcpTopRel` and `SlotSome`. -/
theorem bumped_rel_open {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (rel : TcpTopRel mem laws config key s l h)
    {i : Usize} {row : conn.Conn Bf Rn} (hslot : SlotSome mem s i row) :
    ∃ (s1 : Tcp M Bf Rn Rw Ow) (L : List (CallsEv Msg)),
      TcpTopRel mem laws config key s1 L h ∧
      SlotSome mem s1 i { row with now := arrivalClock s now } := by
  obtain ⟨relC, -, -⟩ := TcpLayerTopDataArrivePrep.tcpTopRel_clock_step_core now []
    (by simp [tookBelow]) (by simp [tookAbove]) (by simp [ups]) (by simp [downs]) rel
  let sC : Tcp M Bf Rn Rw Ow := if now > s.clock then { s with clock := now } else s
  have relC' : TcpTopRel mem laws config key sC
      (l ++ [.clockTick ((tcpHostForm config.receive_bytes key).clock l now)]) h := by
    simpa only [List.append_nil] using relC
  have hrows : sC.rows = s.rows := by dsimp only [sC]; split <;> rfl
  have hclk : sC.clock = arrivalClock s now := by
    dsimp only [sC, arrivalClock]; split <;> rfl
  have hslotC : SlotSome mem sC i row := by
    obtain ⟨n, hcount, hi, hread⟩ := hslot
    exact ⟨n, by rw [hrows]; exact hcount, hi, by rw [hrows]; exact hread⟩
  let row0 : conn.Conn Bf Rn := { row with now := arrivalClock s now }
  obtain ⟨n1, hcount1, hi1, hread1⟩ := hslotC
  obtain ⟨o, back, erow, emut⟩ := laws.rows.1 sC.rows i
  rw [hread1] at erow
  obtain rfl := TcpLayerArrive.ok_inj erow
  obtain ⟨ecount, eread⟩ := laws.rows.2.1 sC.rows i row back emut row0
  let s1 : Tcp M Bf Rn Rw Ow := { sC with rows := back (some row0) }
  have hup : TcpLayerTopTimersTickFrame.SlotUpdate mem sC s1 i row0 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ecount,
      fun j hj => by
        change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some row0)) j = _
        rw [eread]; simp only [hj, ↓reduceIte],
      by
        change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some row0)) i = _
        rw [eread]; simp⟩
  have hle : row.now.val ≤ (arrivalClock s now).val := by
    rw [arrivalClock_val]
    exact Nat.le_trans (rel.clock_inv.row_now_le i row hslot) (Nat.le_max_right _ _)
  have rel1 := TcpLayerTopHandshakeSynRecvFrontNow.rel_row_now_bump relC'
    ⟨n1, hcount1, hi1, hread1⟩ hup rfl rfl hle (by rw [hclk])
  exact ⟨s1, _, rel1, ⟨n1, ecount.trans hcount1, hi1, hup.at_row⟩⟩

#print axioms bumped_rel_open

/-- On any selected `IsOpenDataState` row, the native open-row general arrival on the
ticked row always returns `ok (.None, final)`. -/
theorem peer_fin_returns {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl) (rel : TcpTopRel mem laws config key s l h)
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (selected : TcpLayerTopCloseArrivalRoute.SelectedCloseArrival mem laws config key s l b i row hasFin)
    (openRow : IsOpenDataState row.state) :
    ∀ dg src dst net bytes decoded sg, DecodedArrival b dg src dst net bytes decoded sg →
      ∃ (reply : arrive.Reply) (final : conn.Conn Bf Rn),
        CloseRun mem row decoded sg bytes (dgCeBit dg) (arrivalClock s now) reply final := by
  intro dg src dst net bytes decoded sg harr
  obtain ⟨-, -, -, -, hdec, hseg⟩ := harr
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hslot, _⟩ := selected.target
  obtain ⟨s1, L, rel1, hslot1⟩ := bumped_rel_open now rel hslot
  obtain ⟨cs, -, hRows, -, -⟩ := rel1.witness
  have wf := TcpLayerTopHandshakeSynRecvEndNextDefs.slotWf_of_rowsInv hRows hslot1
  have sound := hRows.cold_mask_sound _ _ hslot1
  have sync : TcpLayerTopCloseArriveTotal.SyncState
      ({ row with now := arrivalClock s now } : conn.Conn Bf Rn).state :=
    open_data_sync_state openRow
  obtain ⟨h20, hmax, -, h4do, -⟩ := decode_received_ok_hdr_facts hdec
  obtain ⟨sg', hseg', -, -, -, -, -, hat, htext, -⟩ := seg_of_spec decoded bytes h4do
  rw [hseg] at hseg'
  obtain rfl := Result.ok_injective hseg'
  obtain ⟨final, hrun⟩ := TcpLayerTopCloseArriveTotal.arrive_open_general_with_sync_total_spec
    (mem := mem) (laws := laws) { row with now := arrivalClock s now } sg bytes
    (runSack row decoded sg (dgCeBit dg)) (runSackLen row decoded sg (dgCeBit dg))
    (if sackUsed row decoded sg (dgCeBit dg) then dgCeBit dg else false)
    sync wf sound (by omega) (by omega)
  exact ⟨.None, final, hrun⟩

#print axioms peer_fin_returns

/-- Read the selected ACK stage before the text and peer FIN change the receiving state. -/
theorem open_data_ack_go_fields {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {last : Option (Inc Msg)} {l : List (CallsEv Msg)} {nm : Nat}
    {c c2 : conn.Conn Bf Rn} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {ack : U64} {step : arrive.Step}
    (openRow : IsOpenDataState c.state)
    (wf : TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf laws config last l nm c)
    (sound : ColdMaskSound c)
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (step, c2)) :
    step = .Go ∧
    (let finAcked := match c.send.fin with
      | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
      | _ => false
     c2.state = match c.state with
       | .FinWait1 => if finAcked then .FinWait2 else .FinWait1
       | state => state) ∧
    c2.recv = c.recv ∧ c2.send.fin = c.send.fin ∧
    c2.send.una = (if c.send.una.val < ack.val then ack else c.send.una) ∧
    c2.send.iss = c.send.iss ∧ c2.send.max = c.send.max ∧ c2.now = c.now ∧
    c2.reports = c.reports := by
  unfold TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf at wf
  obtain ⟨_, ring, _, _, _, _, board, _, _, _, _, _, _, _, _, bounds⟩ := wf
  obtain ⟨iss, issUna, unaNext, nextMax, maxLimit, span, _, _, shift, _, _, _, recvEdge,
    _, _, edgeLimit, rttConfig, rtt, _, _, _, _, _, _, _, congestion, _⟩ :=
    bounds (open_data_has_four_tuple openRow)
  have unaMax := unaNext.trans nextMax
  have flight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  have unaLim := unaMax.trans_lt maxLimit
  have issLim := issUna.trans_lt unaLim
  have recvLim : c.recv.next.val < seq.LIMIT.val := by omega
  obtain ⟨ack', step', c2', hrun', hlift', -, inside⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) (runsLaw laws) c sg sack sackLen (open_data_sync_state openRow)
      sound ring board iss issLim issUna unaMax (Nat.le_of_lt maxLimit) unaLim recvLim
      shift congestion rttConfig rtt flight
  rw [hgo] at hrun'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hrun')
  rw [hlift] at hlift'
  obtain rfl := Result.ok_injective hlift'
  obtain ⟨_, _, _, _, _, _, _, _, _, issRead, unaRead, maxRead, _, _, recvRead, clockRead,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, transition⟩ := inside hrange
  dsimp only at transition ⊢
  cases fin : (match c.send.fin with
    | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
    | _ => false)
  · obtain ⟨go, same, _, _, reports, localFin, _⟩ := transition.1 fin
    exact ⟨go, by cases state : c.state <;> simp [fin, same, state],
      recvRead, localFin, unaRead, issRead, maxRead, clockRead, reports⟩
  · obtain ⟨wait, _, _, other⟩ := transition.2 fin
    cases state : c.state with
    | FinWait1 =>
      obtain ⟨go, next, _, _, _, reports, localFin, _⟩ := wait state
      exact ⟨go, by simp [state, fin, next], recvRead, localFin, unaRead, issRead, maxRead, clockRead, reports⟩
    | Established | FinWait2 | CloseWait =>
      obtain ⟨go, same, _, _, reports, localFin, _⟩ :=
        other (by simp [state]) (by simp [state]) (by simp [state])
      exact ⟨go, by simp [state, fin, same], recvRead, localFin, unaRead, issRead, maxRead, clockRead, reports⟩
    | _ => simp [IsOpenDataState, state] at openRow

/-- On any `IsOpenDataState` row (`Established`, `FinWait1`, `FinWait2`, `CloseWait`),
an in-range ACK in `arrive_ack_with` **always** answers `arrive.Step.Go`. Unlike
`LastAck` (which returns `.Drop` on our FIN's ACK), open data states never take a
non-`Go` exit after an in-range ACK. -/
theorem open_data_ack_always_go {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {last : Option (Inc Msg)} {l : List (CallsEv Msg)} {nm : Nat}
    {c c2 : conn.Conn Bf Rn} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {ack : U64} {step : arrive.Step}
    (openRow : IsOpenDataState c.state)
    (wf : TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf laws config last l nm c)
    (sound : ColdMaskSound c)
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (step, c2)) :
    step = .Go :=
  (open_data_ack_go_fields openRow wf sound hlift hrange hgo).1

#print axioms open_data_ack_go_fields
#print axioms open_data_ack_always_go

/-- The received FIN's ACK advances the RFC send edge precisely when the
native lifted ACK advances SND.UNA. -/
theorem peer_fin_acks_new {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {c : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    {x : Rx} {sg : arrive.Seg} {ack : U64}
    (env : TcpLayerTopDataGeneralClassify.OpenEnv lwB lwE c a p rs)
    (sentSyn : (sndState a p).iss.isSome = true)
    (processed : x.d.action = .process) (ackFlag : x.seg.header.flags.ack = true)
    (wireAck : x.seg.header.ack = UInt32.ofNat sg.ack.val)
    (lift : seq.lift_seq c.send.una sg.ack = ok ack)
    (inRange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val) :
    acksNew a p x = decide (c.send.una.val < ack.val) := by
  have unaBound := env.una_le_max
  have maxBound := env.max_lim
  have limit : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
  have liftValue : ack.val = TcpLayerAcceptable.lifted c.send.una.val sg.ack.val := by
    have spec := TcpLayerAcceptable.lift_seq_spec c.send.una sg.ack (by omega)
    rw [lift] at spec
    simpa using spec
  have cycle : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; rfl
  have lower := env.iss_lo
  have le := env.iss_le_una
  have flight := env.flight_le
  have cmp := TcpLayerTopDataGeneralGoAckSeq.lifted_ack_cmp
    c.send.una.val c.send.max.val c.send.max_window.val sg.ack.val
    (by omega) unaBound (by omega) env.max_window_le sg.ack.hBounds
    (by rw [← liftValue]; exact inRange.1) (by rw [← liftValue]; exact inRange.2)
  rw [TcpLayerTopCloseArriveOpenFinRfc.acksNew_iff_process_ack a p x processed ackFlag sentSyn,
    env.snd_una, env.snd_nxt, wireAck, cmp.2.1, cmp.2.2.2.1, ← liftValue, Bool.and_true]

#print axioms peer_fin_acks_new

/-- The selected Go path sees the decoder's SACK prefix and the original CE mark whenever ECN is active. -/
theorem peer_fin_selected_wire_controls {B E : Type} (row : conn.Conn B E)
    (decoded : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg) (ce : Bool)
    (options : List TcpOption) (rep : TcpSegmentRfc.Rep decoded.options options) :
    let selectedCe := if sackUsed row decoded sg ce then ce else false
    let selectedSack := runSack row decoded sg ce
    let selectedLen := runSackLen row decoded sg ce
    (selectedCe && TcpLayerTopDataGeneralGoTextRecv.ecnOn row) =
      (ce && TcpLayerTopDataGeneralGoTextRecv.ecnOn row) ∧
    selectedLen.val ≤ 4 ∧
    (selectedSack.val.take selectedLen.val).map TcpSegmentRfc.blk =
      if sackUsed row decoded sg ce then (options.filterMap TcpSegmentRfc.sackOf).flatten else [] := by
  dsimp only [runSack, runSackLen]
  by_cases used : sackUsed row decoded sg ce = true
  · simp only [used, ↓reduceIte]
    exact ⟨True.intro, rep.len, rep.sack⟩
  · have inactive : sackUsed row decoded sg ce = false := Bool.eq_false_iff.mpr used
    have ecn : (ce && TcpLayerTopDataGeneralGoTextRecv.ecnOn row) = false :=
      (Bool.or_eq_false_iff.mp inactive).2
    simp only [inactive, Bool.false_eq_true, ↓reduceIte, ecn, Bool.false_and]
    exact ⟨True.intro, by decide, rfl⟩

#print axioms peer_fin_selected_wire_controls

/-- Read negotiation from the matched row when the incoming ACK first
settles a crossed handshake. The disabled send shift is the native
agreement readback for a peer that did not offer scaling. -/
theorem peer_fin_crossing_settlement_options {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (rows : RowsInv mem laws config key s cs l) (slot : SlotSome mem s i row)
    (openRow : IsOpenDataState row.state)
    (matched : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row inc)
    (offers : TcpLayerTopDataGeneralEnvTrace.CrossingOffers row inc.agreed inc.proto)
    (sendShiftOff : row.agreed.scaling = .Off → row.agreed.send_shift.val = 0)
    (crossed : crossingSyns inc.proto = true)
    (unsettled : crossingOptionsSettled inc.proto = false) :
    (windowScaleSeen inc.proto = false → inc.agreed.rcvShift = 0 ∧ inc.agreed.sndShift = 0) ∧
      ((!((peerSyns inc.proto).any (fun o => !o.tsValues.isEmpty) &&
          (ourSyns inc.proto).any (fun o => !o.tsValues.isEmpty))) = true →
        inc.agreed.tsOk = false) := by
  have four := open_data_has_four_tuple openRow
  have notSynSent := (open_data_state_ne openRow).2.2.2.2
  obtain ⟨_, recvShift, sendShift, stamps, _, settled⟩ := matched.agreed_sync four notSynSent
  have notEstablished : established inc.agreed inc.proto = false := by
    cases state : established inc.agreed inc.proto
    · rfl
    · have contradiction := settled state crossed
      rw [unsettled] at contradiction
      cases contradiction
  obtain ⟨ourScale, bothStamps⟩ := offers notEstablished crossed unsettled
  constructor
  · intro noScale
    have scalingOff : row.agreed.scaling = .Off := by
      cases scale : row.agreed.scaling with
      | Off => rfl
      | On =>
        have peerScale := (matched.agreed_scaling_sync four notSynSent).mp scale
        simp [windowScaleSeen, ourScale, peerScale] at noScale
    have recvZero := rows.receive_shift_sync i row slot four
    rw [scalingOff] at recvZero
    cases state : row.state <;> simp [IsOpenDataState, state] at openRow
    all_goals exact ⟨recvShift.trans (by simpa [state] using recvZero), sendShift.trans (sendShiftOff scalingOff)⟩
  · intro noStamps
    cases enabled : row.agreed.stamps with
    | Off => simpa [enabled] using stamps
    | On =>
      obtain ⟨peer, ours⟩ := bothStamps enabled
      simp [peer, ours] at noStamps

#print axioms peer_fin_crossing_settlement_options

/-- Append a processed non-SYN arrival through the exact negotiation facts
required if its ACK settles the crossing. -/
theorem validTraceUntimed_snoc_peer_fin {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    {a : Agreed} {p : List Event} {x : Rx}
    (valid : ValidTraceUntimed cfgOf secret net tolPpm a p)
    (endedBefore : ended p = false) (noReset : awaitingRstClose p = false)
    (noAbort : pendingAbort a p = false)
    (lastAckOpen : lastAck a p = true → ourFinAcked a p = false)
    (notTimeWait : timeWait a p = false)
    (ports : ConnectionPortsOk (p ++ [.received x]))
    (noCap : (cfgOf secret).maxSndWndCap = none)
    (time : ∀ last, p.getLast? = some last → last.time ≤ x.t)
    (nonSyn : x.seg.header.flags.syn = false)
    (settlement : crossingSyns p = true → crossingOptionsSettled p = false →
      crossingAckSeen (p ++ [.received x]) = true →
      (windowScaleSeen p = false → a.rcvShift = 0 ∧ a.sndShift = 0) ∧
        ((!((peerSyns p).any (fun o => !o.tsValues.isEmpty) &&
            (ourSyns p).any (fun o => !o.tsValues.isEmpty))) = true → a.tsOk = false))
    (recv : RecvOk net (cfgOf secret) a p x) :
    ValidTraceUntimed cfgOf secret net tolPpm a (p ++ [.received x]) := by
  have agreed := TcpLayerTopCloseArriveTwRfc.agreedOk_snoc_tw_nonSyn nonSyn
    (TcpLayerTopDataReclaimCore.agreedOk_of_validUntimed valid) settlement
  have event : EventOk net (cfgOf secret) a (p, .received x) :=
    ⟨agreed, endedBefore,
      (fun h => by rw [noReset] at h; cases h),
      (fun h => by rw [noAbort] at h; cases h),
      (fun h acked => by rw [lastAckOpen h] at acked; cases acked),
      (fun h => by rw [notTimeWait] at h; cases h),
      recv⟩
  exact TcpLayerTopDataRfcRx.validTraceUntimed_snoc_received valid ports
    (fun cap someCap => by rw [noCap] at someCap; cases someCap) time event

#print axioms validTraceUntimed_snoc_peer_fin

/-! ## Section 3: Processed-row interface (`PeerFinGoStep` & `PeerFinGoInputs`) -/

/-- The row-level half of a peer-`<FIN>` arrival on an open data row (`Established`,
`FinWait1`, `FinWait2`, `CloseWait`) that passed the ACK check (`arrive_ack_with`
answered `Go`): exact mirror of `TcpLayerTopCloseArriveClosingGo.CloseGoStep`
with `IsOpenDataState c.state` and `arv.segment.header.flags.fin = true`. -/
def PeerFinGoStep : Prop :=
  ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded},
    TcpTopRel mem laws config key s l h →
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
    RowsInv mem laws config key s cs l → NotBeforeInv mem laws s cs l → DueInv mem laws s cs l →
    SlotSome mem s at_ c →
    IsOpenDataState c.state →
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
    network inc.pair = some net →
    m.localAddress = inc.pair.localSocket.address →
    arv.segment.header.dstPort = inc.pair.localSocket.port →
    arv.segment.header.srcPort = inc.pair.remoteSocket.port →
    (arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood) →
    TcpLayerTopDataGeneralRx.rxVerd c arv.segment ≠ .rejectSendAck →
    TcpLayerTopDataGeneralRx.rxVerd c arv.segment ≠ .dropMissingTs →
    arv.segment.header.flags.rst = false → arv.segment.header.flags.syn = false →
    arv.segment.header.flags.ack = true → arv.segment.header.flags.fin = true →
    Lookup.discardsIngress arv = false →
    (∀ ceHon q samp, ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
      (TcpLayerTopDataGeneralRx.openRx c c.now.val bts arv .process ceHon q samp)) →
    arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg
      (runSack c decoded sg arv.ce) (runSackLen c decoded sg arv.ce) = ok (.Go, c2) →
    arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes
      (runSack c decoded sg arv.ce) (runSackLen c decoded sg arv.ce)
      (if sackUsed c decoded sg arv.ce then arv.ce else false) = ok (arrive.Reply.None, c') →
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

section GoProducer

open TcpLayerTopDataGeneralGo (ProcOut UrgentSet connectionPortsOk_snoc_rx)
open TcpLayerTopDataGeneralGoReact (Reaction ReactionStep)
open TcpLayerTopDataGeneralGoAdvReact (AdvReactionOk burstEs advRest go_slice_reads_open procOut_of_adv)
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)

/-- Factored Phase 2 Go inputs for `PeerFinGoStep` (mirroring
`TcpLayerTopCloseArriveClosingGoStep.CloseGoInputs`), supporting out-of-order
receive queues `q` and urgent reports `optUrg` on all four open data states. -/
def PeerFinGoInputs : Prop :=
  ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded},
    TcpTopRel mem laws config key s l h →
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
    RowsInv mem laws config key s cs l → NotBeforeInv mem laws s cs l → DueInv mem laws s cs l →
    SlotSome mem s at_ c →
    IsOpenDataState c.state →
    cs (slotRecordId at_ c) = init ++ [inc] →
    RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc →
    TcpLayerTopDataGeneralClassify.OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0 →
    c.now.val = (tcpHostForm config.receive_bytes key).clock l now →
    Received net bts (.accept arv.segment) →
    fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded) →
    arrive.seg_of decoded (Slice.len bytes) = ok sg →
    bts = tcpOcts bytes.val →
    TcpSegmentRfc.Rep decoded.options arv.segment.options →
    (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false →
    (∀ x : Rx, x.arrival = arv → crossingSynAck inc.proto x = false) →
    network inc.pair = some net →
    m.localAddress = inc.pair.localSocket.address →
    arv.segment.header.dstPort = inc.pair.localSocket.port →
    arv.segment.header.srcPort = inc.pair.remoteSocket.port →
    (arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood) →
    TcpLayerTopDataGeneralRx.rxVerd c arv.segment ≠ .rejectSendAck →
    TcpLayerTopDataGeneralRx.rxVerd c arv.segment ≠ .dropMissingTs →
    arv.segment.header.flags.rst = false → arv.segment.header.flags.syn = false →
    arv.segment.header.flags.ack = true → arv.segment.header.flags.fin = true →
    Lookup.discardsIngress arv = false →
    (∀ ceHon q samp, ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
      (TcpLayerTopDataGeneralRx.openRx c c.now.val bts arv .process ceHon q samp)) →
    arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg
      (runSack c decoded sg arv.ce) (runSackLen c decoded sg arv.ce) = ok (.Go, c2) →
    arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes
      (runSack c decoded sg arv.ce) (runSackLen c decoded sg arv.ce)
      (if sackUsed c decoded sg arv.ce then arv.ce else false) = ok (arrive.Reply.None, c') →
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
    ∃ (q : List UInt32) (samp : Option UInt32) (optRtt optUrg : Option Nat)
      (optCong : Option CongestionVars) (emitCwndRed : Bool) (rs : List (Entry Msg)),
      let x := TcpLayerTopDataGeneralRx.openRx c c.now.val bts arv .process (arv.ce && ecnOn c) q samp
      let es : List (Entry Msg) := burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs
      let rest : List (CallsEv Msg) :=
        advRest (slotRecordId at_ c) x.t optRtt optUrg optCong emitCwndRed rs
      let inc' := procInc inc (Entry.received x m :: es)
      let l' := l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest
      ReceiveQueueOk inc.agreed inc.proto x ∧
      (∀ sample, samp = some sample →
        tsOkNow inc.agreed inc.proto = true ∧ acksNew inc.agreed inc.proto x = true ∧
        ∃ v ∈ arv.segment.tsValues, TcpLayerTopDataGeneralRx.rxTsVal c arv.segment = some v.1 ∧
          sample = (tcpLocalConfigOf config.receive_bytes key).tsValue net
            arv.segment.header.dstPort arv.segment.header.srcPort c.now.val - v.2) ∧
      ((tcpHostForm config.receive_bytes key).Recoverable l
          ((tcpHostForm config.receive_bytes key).clock l now) →
        ∀ idx r, inc.proto[idx]? = some (.received r) →
          needsAck inc.agreed (inc.proto.take idx) r = true →
          r.t + ackDelayMs ≤ (tcpHostForm config.receive_bytes key).clock l now →
          (∃ k tx, idx < k ∧ k < inc.proto.length ∧ inc.proto[k]? = some (.sent tx) ∧
            tx.t < r.t + ackDelayMs ∧ acksRx inc.agreed (inc.proto.take idx) r tx = true) ∨
          AckDeferredBelow l (slotRecordId at_ c) r) ∧
      (c.send.una = c.send.iss →
        crossingSyns inc.proto = true → crossingOptionsSettled inc.proto = true) ∧
      (∀ n, optUrg = some n →
        established inc.agreed (inc.proto ++ [.received x]) = true ∧
        (peerFinSeq inc.agreed inc.proto).isNone = true ∧
        ∃ uOff, rxUrgentOffset inc.agreed inc.proto x = some uOff ∧
          (receivedStream (entries inc.log)).length < uOff ∧
          (match rcvUpOffset inc.agreed inc.proto with
           | none => true
           | some v => decide (v ≤ (receivedStream (entries inc.log)).length) ||
               decide (v < uOff)) = true ∧
          n = uOff - (receivedStream (entries inc.log)).length) ∧
      (established inc.agreed (inc.proto ++ [.received x]) = true →
        (peerFinSeq inc.agreed inc.proto).isNone = true →
        ∀ uOff, rxUrgentOffset inc.agreed inc.proto x = some uOff →
          (receivedStream (entries inc.log)).length < uOff →
          (match rcvUpOffset inc.agreed inc.proto with
           | none => true
           | some v => decide (v ≤ (receivedStream (entries inc.log)).length) ||
               decide (v < uOff)) = true →
          ∃ n, optUrg = some n ∧ n = uOff - (receivedStream (entries inc.log)).length) ∧
      AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log)
        x m optRtt optUrg optCong emitCwndRed ∧
      (∀ e ∈ rs, Reaction e ∧ e.time = c.now.val) ∧
      ReactionStep config.receive_bytes key net inc.agreed inc.start.isReopened
        (entries inc.log ++ Entry.received x m :: burstEs c.now.val optRtt optUrg optCong emitCwndRed)
        rs ∧
      c'.generation = c.generation ∧ c'.ends = c.ends ∧
      c'.state ≠ .Closed ∧ c'.state ≠ .Listen ∧ c'.now = c.now ∧
      (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
        (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      c'.retrans.negative_advice_owed = c.retrans.negative_advice_owed ∧
      (optUrg = none →
        c'.reports.pending = c.reports.pending ∧ rowPendingReports c' = rowPendingReports c) ∧
      (∀ n, optUrg = some n → UrgentSet c c' n) ∧
      TcpLayerTopDataGeneralProcRow.ProcRowOk mem laws config key s' l' at_ c' inc'

/-- Build `PeerFinGoStep` from `PeerFinGoInputs` through `go_slice_reads_open` and
`procOut_of_adv`. -/
theorem peerFinGoStep_of_inputs (inputs : PeerFinGoInputs) : PeerFinGoStep := by
  intro M Bf Rn Rw Ow mem laws config key s s' cs l h now at_ c c2 c' init inc rs0 net bts arv m sg
    bytes netR decoded
    hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0 env hnow hrecv hdec hsg hbts hrep hdisc hnc
    hnet hloc hdst hsrc hret hv1 hv2 hrst hsyn hack hfin hingress hact hgo hrun hclk howed hstart hlen
    hkey hturn hrepo hadvo hdm hda hcnt hother hat
  obtain ⟨q, samp, optRtt, optUrg, optCong, emitCwndRed, rs, hrq, hsamp, hfresh, hsettled,
    hurg_ok, hurg_new, hreact, hrs, hstep, gen, ends, hnc', hnl', clk, defbit, adv, hnone, hsome, hok⟩ :=
    inputs hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0 env hnow hrecv hdec hsg hbts hrep hdisc
      hnc hnet hloc hdst hsrc hret hv1 hv2 hrst hsyn hack hfin hingress hact hgo hrun hclk
      howed hstart hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat
  have hft : HasFourTuple c.state := open_data_has_four_tuple hst
  have hnss : c.state ≠ .SynSent := (open_data_state_ne hst).2.2.2.2
  have hmem : inc ∈ cs (slotRecordId at_ c) := by
    rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _)
  let x := TcpLayerTopDataGeneralRx.openRx c c.now.val bts arv .process (arv.ce && ecnOn c) q samp
  have hrecvx : RecvOk net (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x :=
    TcpLayerTopDataGeneralGoTextRecv.recvOk_go config.receive_bytes key net env c.now.val bts arv
      hrecv rfl hdisc hv2 hrst hsyn hack arv.ce (fun h0 => h0) (fun h0 _ => h0)
      (hmatch0.ecn_sync hft).2.2.1 q samp (hact _ _ _) hrq hsamp
  have hla : lastAck inc.agreed inc.proto = true → ourFinAcked inc.agreed inc.proto = false := by
    intro hla_true
    have h0 := (hmatch0.state_sync hft).2.2.1
    cases hstEq : c.state with
    | Established | FinWait1 | FinWait2 | CloseWait =>
      rw [hstEq] at h0; rw [hla_true] at h0; cases h0
    | _ => simp [IsOpenDataState, hstEq] at hst
  have hset : crossingSyns inc.proto = true → crossingOptionsSettled inc.proto = true := by
    rcases Nat.lt_or_ge c.send.iss.val c.send.una.val with hiu | hge
    · have hsynA : (sndState inc.agreed inc.proto).synAcked = true := by
        have hss := hmatch0.snd_sync hft (by have := env.una_le_max; omega)
        rw [hss.2.2.2.1]; exact decide_eq_true hiu
      have hestL : established inc.agreed inc.proto = true := by
        unfold established; rw [env.peer_syn, hsynA]; rfl
      exact (hmatch0.agreed_sync hft hnss).2.2.2.2.2 hestL
    · exact hsettled (UScalar.eq_of_val_eq (by have := env.iss_le_una; omega))
  have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ x.t := by
    intro ev hev te hte
    have h1 := hrel.clock_inv.host_time_le ev hev te hte
    have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes key).clock l now := by
      rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
    show te ≤ c.now.val
    rw [hnow]; omega
  have hchallenge : ChallengeArrivalOk (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig
      inc.agreed (entries inc.log) x := by
    constructor <;> intro impossible <;> cases impossible
  have hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair arv (.tcb inc.pair) :=
    ⟨hingress, rfl, (TcpLayerTopHandshakeArriveDispatch.mem_held_tcbs_iff hR hRows inc.pair).mpr
      ⟨at_, c, hslot, hft, hmatch0.pair_eq hft⟩⟩
  obtain ⟨hreads, -⟩ := go_slice_reads_open config.receive_bytes key net
    (bufLaw laws) (runsLaw laws) (optUrg := optUrg) (rs := rs) hR hcs_nm env hmatch0 hset hla
    hnet hrecvx rfl hsyn hchallenge hurg_ok hurg_new
    (connectionPortsOk_snoc_rx hR hmatch0.in_names hmem ⟨hdst, hsrc⟩) htimeH
    (hloc.trans (TcpLayerTopRecoverable.network_localAddress hnet).symm) hret ⟨hdst, hsrc, hloc⟩
    hdispatch hreact hrs hstep
  exact ⟨arv.ce && ecnOn c, q, samp, _, _, optUrg,
    procOut_of_adv (x := x) (m := m) (optRtt := optRtt) (optUrg := optUrg) (optCong := optCong)
      (emitCwndRed := emitCwndRed) (rs := rs) hrel hR hRows hcs_nm hmatch0 hnow rfl hsyn hfresh hrs
      hreads gen ends hnc' hnl' clk defbit adv hnone hsome hok⟩

#print axioms peerFinGoStep_of_inputs

end GoProducer

/-! ## Section 4: Quiet peer-`<FIN>` arrival on any open data row -/

/-- **A quiet peer-`<FIN>` arrival on an open data row** (`Established`, `FinWait1`,
`FinWait2`, `CloseWait`; RFC 9293 §3.10.7.4).

With no wake timer due at `arrivalClock s now`:
* group-addressed datagrams are discarded (`arrive_close_transport`);
* `<FIN>` bypasses header prediction (`arrive_open_with_reduce_spec`);
* the native run returns (`peer_fin_returns`) and is classified by
  `classify_general_with`:
  - `<RST>` at `RCV.NXT`: closes the row via `arrive.Conn.reset`, writes it back
    with `take_general_open_ticked_closed`, and queues `Aborted` via
    `arrive_reset_step_rel`;
  - dropped / challenge-ACK / PAWS / missing-TS / unacceptable segment: writes
    back the `owing` row via `take_general_open_ticked` and keeps `TcpTopRel`
    via `arrive_nonProcess_step_rel`;
  - ACK stage: `open_data_ack_always_go` proves `step = .Go`, then `PeerFinGoStep`
    + `arrive_process_step_rel_of_out` + `take_general_open_ticked` close the
    step.

Named inputs: `PeerFinGoStep`, `CrossingOffers` only when `SND.UNA = ISS` (when
`SND.UNA > ISS` the connection is already established), and the challenge-ACK
counter bound (`challenge`). -/
theorem peerFin_arrival_quiet {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl) (rel : TcpTopRel mem laws config key s l h)
    {i : Usize} {row : conn.Conn Bf Rn}
    (selected : TcpLayerTopCloseArrivalRoute.SelectedCloseArrival mem laws config key s l b i row true)
    (openRow : IsOpenDataState row.state)
    (quiet : ¬ (row.timers.wake ≤ arrivalClock s now ∧ row.timers.wake < seq.FAR))
    (go : PeerFinGoStep)
    (offers : row.send.una = row.send.iss → ∀ (L : List (CallsEv Msg)) nm (inc : Inc Msg),
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm { row with now := arrivalClock s now } inc →
      TcpLayerTopDataGeneralEnvTrace.CrossingOffers { row with now := arrivalClock s now }
        inc.agreed inc.proto)
    (challenge : ∀ (L : List (CallsEv Msg)) nm (inc : Inc Msg),
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm { row with now := arrivalClock s now } inc →
      row.settings.challenge_limit.val = challengeLimitNow tcpEndpointConfig (entries inc.log) ∧
      row.settings.challenge_interval_ms.val = challengeIntervalNow tcpEndpointConfig (entries inc.log) ∧
      row.incarnation.challenge.count.val ≤ TcpLayerTopDataRfcRx.challengeCountSince
        (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log)
        row.incarnation.challenge.window_ms.val) :
    ArriveObl mem laws config key s l h now b := by
  have hphase3 : IsPhase3Arrival mem s b :=
    ⟨i, row, true, selected.target, .inr ⟨openRow, rfl⟩⟩
  refine TcpLayerTopCloseArrivalRoute.arrive_close_transport now b rel hphase3 fun unicast => ?_
  let now1 : U64 := arrivalClock s now
  let t : Nat := (tcpHostForm config.receive_bytes key).clock l now
  have hnow1_eq : now1.val = max now.val s.clock.val := arrivalClock_val s now
  have hclk_le : s.clock.val ≤ now1.val := by omega
  have hnow1_t : now1.val = t := by
    show now1.val = (tcpHostForm config.receive_bytes key).clock l now
    unfold Machines.Rfc.clock; rw [← rel.clock_inv.clock_eq]; omega
  obtain ⟨proto, dg, src, dst, net, bytes, decoded, sy, hb_eq, haddr, hnet, hbytes, hdec, hsy,
    hign, hfind, hslot, hfin_eq⟩ := selected.target
  obtain ⟨_, _, -, -, hNb0, -, -⟩ := selected.active
  obtain ⟨_, hlen_max, _, h4do, _⟩ := decode_received_ok_hdr_facts hdec
  obtain ⟨sg, hseg, -, -, hseg_fl, -, -, -, hseg_text, -⟩ := seg_of_spec decoded bytes h4do
  have harrival : DecodedArrival b dg src dst net bytes decoded sg :=
    ⟨⟨proto, hb_eq⟩, haddr, hnet, hbytes, hdec, hseg⟩
  have hign_seg : syn_ignored sg.flags sy net = ok false := by rw [hseg_fl]; exact hign
  have hfin_u8 : ((sg.flags &&& arrive.FIN) != 0#u8) = true := by
    rw [hseg_fl]
    exact fin_bit_u8_of_nat decoded.fields.flags hfin_eq.symm
  have hfin_flag_sg : (TcpProtoSpec.Flags.ofNat sg.flags.val).fin = true :=
    flags_fin_of_u8 sg.flags hfin_u8
  have hce : ce_of net dg = ok (dgCeBit dg) := ce_of_eq_dgCeBit haddr hnet
  have h4t : HasFourTuple row.state := open_data_has_four_tuple openRow
  -- The take path (`take_with_ce` -> `take_general`)
  have hp3 : IsClosingState row.state ∨ (IsOpenDataState row.state ∧ true = true) :=
    Or.inr ⟨openRow, rfl⟩
  obtain ⟨rows', hsame, htwc⟩ := take_with_ce_phase3_to_general_received mem laws s net bytes sy
    (dgCeBit dg) now hdec hfind hslot hfin_eq hp3
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := now1, rows := rows' }
  -- The clock tick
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
  -- The ticked row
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
  -- The record of the ticked row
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
  have hst6 := open_data_state6 (st := row0.state) openRow
  have hco : TcpLayerTopDataGeneralEnvTrace.CrossingOffers row0 inc.agreed inc.proto := by
    by_cases hu : row.send.una = row.send.iss
    · exact offers hu L _ inc hmatch
    · obtain ⟨_, hiss_una, hun, hnm, _⟩ :=
        (hRows.slot_wf i row0 hslot1b).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h4t0
      have hiss_lt_una : row0.send.iss.val < row0.send.una.val := by
        rcases Nat.lt_or_eq_of_le hiss_una with hlt | heq
        · exact hlt
        · exact absurd (UScalar.eq_of_val_eq heq.symm) hu
      have hph : phase inc.agreed inc.proto = .synchronized := by
        rw [hmatch.phase_eq]; exact open_data_rowPhase (c := row0) openRow
      have hpeer := TcpLayerTopDataGeneralEnv.peerSyn_of_sync _ _ hph
      have hsynack := (hmatch.snd_sync h4t0 (by omega)).2.2.2.1
      have hest : established inc.agreed inc.proto = true := by
        unfold established; rw [hpeer, hsynack]; simp [hiss_lt_una]
      intro hne; rw [hest] at hne; cases hne
  obtain ⟨rs, env⟩ := TcpLayerTopDataGeneralEnv.openEnv_of_slot hRows hslot1b hst6 hmatch
    (TcpLayerTopDataGeneralEnvTrace.envTrace_of_slot_of_crossingOffers hRows hR hslot1b hst6
      hlast hmatch hco)
  -- Addresses and ports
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
  -- The segment the host form reads
  obtain ⟨hrecv, hrep, hsr, hsrcp, hdstp⟩ := takeSeg_facts hdec hseg
  let segSpec : Segment := TcpLayerTopDataGeneralGoHost.takeSeg hdec
  let arv : Arrival := dgArrival dg net segSpec
  let m : RecvMore := { localAddress := toAddr dst, ipOptions := [] }
  have hloc_port : arv.segment.header.dstPort = inc.pair.localSocket.port := by
    rw [← hpair_eq]; change segSpec.header.dstPort = _; rw [hdstp]; unfold endsToPair; rw [hdp_eq]
  have hrem_port : arv.segment.header.srcPort = inc.pair.remoteSocket.port := by
    rw [← hpair_eq]; change segSpec.header.srcPort = _; rw [hsrcp]; unfold endsToPair; rw [hsp_eq]
  -- Segment facts the classifier reads
  have hfl : segSpec.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val := hsr.flags
  have hfin_arv : arv.segment.header.flags.fin = true := by
    change segSpec.header.flags.fin = true
    rw [hfl]; exact hfin_flag_sg
  obtain ⟨hdis_f, hsyn_lg⟩ := syn_ignored_false_facts hsy hign_seg hfl
  have hdisc : (discardsSyn arv ||
      (arv.segment.header.flags.syn && (netSwap (TcpSegmentRfc.netOf net)).localGroup)) = false := by
    change (discardsSyn arv || (segSpec.header.flags.syn && _)) = false
    rw [hdis_f, hsyn_lg]; rfl
  have hnc : ∀ x : Rx, x.arrival = arv → crossingSynAck inc.proto x = false :=
    fun x _ => crossingSynAck_false_of_synchronized inc.agreed inc.proto x env.phase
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
  -- The actual run of the ticked row (`FIN = true` bypasses header prediction)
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
    (dgCeBit dg) now1 ends htick (open_data_open_with_state openRow) hends
  have hroute := TcpLayerTopCloseArriveSyncSpec.arrive_open_with_reduce_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row0 decoded sg bytes ends (dgCeBit dg) now1
    (TcpLayerTopCloseArriveSpec.reopenTwScope_false_of_state row0 sg
      (open_data_state_ne openRow).2.1)
    (Or.inr hfin_u8)
    (open_data_state_ne openRow).2.2.2.1
  dsimp only at hroute
  -- The take setup
  have hclk1 : Tcp.step_clock mem s1 now1 = ok (now1, { s1 with clock := now1 }) := by
    unfold Tcp.step_clock
    have hng : ¬ (now1 > s1.clock) := Nat.lt_irrefl _
    simp only [hng, ↓reduceIte]
    rfl
  have hfind1 : Tcp.find_for mem { s1 with clock := now1 } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i) :=
    TcpLayerTopDataTake.find_for_congr mem s { s1 with clock := now1 } net _ _ hsame.1 hsame.2 _ hfind
  have htw : ¬ (now1 = seq.FAR ∧ row.tw_at_far = true) := by
    rw [(hNb0.time_wait_only i row hslot (open_data_state_ne openRow).2.1).2]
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
  -- The run and its classification
  obtain ⟨reply, final, hrun⟩ := peer_fin_returns now b rel selected openRow dg src dst net bytes decoded sg harrival
  have harr : arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row0 s.key decoded sg bytes net
      decoded.fields.source_port decoded.fields.destination_port (dgCeBit dg) now1 =
        ok (reply, final) := by
    rw [hrow, hroute]; exact hrun
  have outcome := TcpLayerTopDataGeneralClassifyRun.classify_general_with config.receive_bytes key
    (netSwap (TcpSegmentRfc.netOf net)) (bufLaw laws) (runsLaw laws) env now1.val (tcpOcts bytes.val)
    arv hsr rfl hrecv hdisc hce' hrun
  have hnow0 : row0.now.val = (tcpHostForm config.receive_bytes key).clock L now1 := by
    rw [hL]; exact hnow1_t
  cases outcome with
  | reset hnone hrecvR hseq hrst =>
    subst hnone
    have hrst' : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = true := by rw [← hfl]; exact hrst
    obtain ⟨-, hres⟩ := TcpLayerTopDataGeneralOpenBranch.aogw_rst
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row0 sg bytes _ _ _ _ final hrun hrst'
    have hns : row0.incarnation.state ≠ conn.State.SynReceived := (open_data_state_ne openRow).2.2.2.1
    obtain ⟨pos, hpos, c', hres', hat, -, -⟩ := TcpLayerTopCloseArriveSyncSpec.arrive_reset_sync_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row0 sg.seq hns env.next_lim env.wnd_le
    rw [hres] at hres'
    obtain rfl := Result.ok_injective hres'
    have hsq : sg.seq.val < 4294967296 := by have := sg.seq.hBounds; simpa using this
    have hseq' : sg.seq.val = row0.recv.next.val % 4294967296 := by
      have e : segSpec.header.seq = TcpLayerTopDataGeneralRx.rxRcvNxt row0 := hseq
      rw [hsr.seq, TcpLayerTopDataGeneralRx.rxRcvNxt, TcpLayerArrive.ofNat32_eq,
        Nat.mod_eq_of_lt hsq] at e
      exact e
    have hpos_v : pos.val = row0.recv.next.val := by
      have hlimv : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
      obtain ⟨p, hp, hpv⟩ := TcpLayerAcceptable.ok_of_spec
        (TcpLayerAcceptable.lift_seq_spec row0.recv.next sg.seq (by have := env.next_lim; omega))
      rw [hpos] at hp
      obtain rfl := TcpLayerArrive.ok_inj hp
      rw [hpv]
      exact (TcpLayerAcceptable.at_next _ _ env.next_lo hsq).mpr hseq'
    obtain ⟨cm, hc', hdef0, hsound⟩ := hat (UScalar.eq_of_val_eq hpos_v)
    subst hc'
    obtain ⟨rows_final, htake, hcount, hrowF, hotherF⟩ := take_general_open_ticked_closed mem laws
      s1 net bytes sy (dgCeBit dg) now1 now1 hdec hseg hign_seg hfind1 ⟨n1, hcount1, hi1, hread1⟩
      openRow hclk1 hle quiet htw harr rfl
    let xR : Rx := TcpLayerTopDataGeneralRx.openRx row0 now1.val (tcpOcts bytes.val) arv .reset false
      rs.queued none
    have hb : tcpReading.below (downs h) (.record b) =
        .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (xR.input m)) := by
      rw [hb_eq]
      exact below_of_dgArrival h proto dg haddr hnet hbytes rfl rfl hrem_a.symm hloc_a.symm
    obtain ⟨hlim, hint, hcnt⟩ := challenge L _ inc hmatch
    have hchallenge := TcpLayerTopHandshakeSynRecvArmOtherRx.challengeArrivalOk_openRx
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row0 (tcpOcts bytes.val) arv .reset false rs.queued false
      (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig inc.agreed (entries inc.log)
      hlim hint hcnt (fun ht => absurd ht Bool.false_ne_true)
    have hwf := hRows.slot_wf i row0 hslot1b
    have hnr : row0.reset = conn.Reset.None := hRows.live_no_reset i row0 hslot1b (open_data_state_ne openRow).1
    let afterR : Tcp M Bf Rn Rw Ow := { s1 with
      clock := now1
      rows := rows_final
      reports_owed := true || (row.reports.pending || s1.reports_owed)
      advice_owed := row.retrans.negative_advice_owed || s1.advice_owed }
    have H := TcpLayerTopDataArriveRst.arrive_reset_step_rel (x := xR) (m := m) (s' := afterR)
      (now := now1) (b := b) (rep := .aborted) (crep := .Aborted)
      rel1b hR hRows hNb hDue hslot1b h4t0 (open_data_state_ne openRow).2.1
      (by rw [env.phase]; intro h0; cases h0) hcs_eq hmatch rfl hnow0 hb ⟨hloc_port, hrem_port, hloc_a.symm⟩
      (fun hr => absurd hr (by simp [xR, arv, dgArrival, TcpLayerTopDataGeneralRx.openRx]))
      ⟨hnd, rfl, (TcpLayerTopHandshakeArriveDispatch.mem_held_tcbs_iff hR hRows inc.pair).mpr
        ⟨i, row0, hslot1b, h4t0, hpair_eq⟩⟩
      hchallenge
      (fun net' hnet' => by rw [hnet_pair] at hnet'; obtain rfl := Option.some.inj hnet'; exact hrecvR)
      (by change now1.val = max now1.val now1.val; rw [Nat.max_self])
      rfl rfl rfl rfl rfl rfl hadvice rfl rfl (hcount.trans ecount.symm)
      (fun j hj => (hotherF j hj).trans (hup.other j hj).symm) hrowF
      rfl rfl (by show TcpLayerTopCloseSpec.resetOwes row0.reset = false; rw [hnr]; rfl) rfl
      (fun hadv => rel1b.host_queue.advice_owed_sound hadv i row0 hslot1b)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hwf.2.2.2.2.2.2.2.2.2.1 rfl (Or.inl ⟨rfl, rfl⟩)
      (by unfold resetReport; rw [env.phase]; rfl) rfl rfl rfl
      (TcpLayerTopCloseHelpers.ringWf_clear hwf.1) (TcpLayerTopCloseHelpers.ringWf_clear hwf.2.1)
      rfl rfl rfl rfl rfl rfl hdef0 hsound (le_refl _)
    obtain ⟨hR1, hAt, hOT⟩ := H
    rw [hL] at hR1 hAt hOT
    let ev1 : CallsEv Msg :=
      .host (.conn (slotRecordId i row0) ⟨some inc.pair, none, .entry (.received xR m)⟩)
    let ev2 : CallsEv Msg :=
      .queueReport (slotRecordId i row0) t .aborted
    refine ⟨.Done, afterR, harrive_of afterR htake, trivial, Or.inl ⟨[.clockTick t] ++ [ev1, ev2], ?_, ?_,
      ?_, (fun h => by cases h), (fun _ h => by cases h)⟩⟩
    · exact (by simpa only [L, List.append_assoc] using hR1 :
        TcpTopRel mem laws config key afterR (l ++ ([.clockTick t] ++ [ev1, ev2])) (h ++ [.below b]))
    · intro event member at' time
      rcases List.mem_append.mp member with inClock | inStep
      · exact atC event inClock at' time
      · exact hAt event inStep at' time
    · intro recover
      simpa only [L, List.append_assoc] using hOT (onC recover)
  | nonProc act ceHon throttled hnone hact hrecvN hrowN hece hreply hthrottle =>
    subst hnone
    have hne : act ≠ .process := by rcases hact with rfl | rfl <;> decide
    obtain ⟨ak, ow, ch, ece, cm, rfl⟩ : ∃ ak ow ch ece cm,
        final = TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm := ⟨_, _, _, _, _, hrowN.eq⟩
    obtain ⟨rows_final, htake, hcount, hrowF, hotherF⟩ := take_general_open_ticked mem laws s1 net
      bytes sy (dgCeBit dg) now1 now1 hdec hseg hign_seg hfind1 ⟨n1, hcount1, hi1, hread1⟩ openRow hclk1
      hle quiet htw harr ⟨(open_data_state_ne openRow).1, (open_data_state_ne openRow).2.2.1⟩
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
    have hnss : row0.state ≠ .SynSent := (open_data_state_ne openRow).2.2.2.2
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
      rel1b hR hRows hNb hDue hslot1b h4t0 (open_data_state_ne openRow).2.1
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
    obtain ⟨ack, step, c2, hgo, hlift, hlo, hhi, -, hgo_reply⟩ := hstep
    have hwf1b := TcpLayerTopHandshakeSynRecvEndNextDefs.slotWf_of_rowsInv hRows hslot1b
    have hstepGo : step = .Go :=
      open_data_ack_always_go (c := row0) openRow hwf1b (hRows.cold_mask_sound _ _ hslot1b)
        hlift ⟨hlo, hhi⟩ hgo
    subst hstepGo
    have hnone := hgo_reply rfl
    subst hnone
    -- The processed row written back, and the Go machinery's output for it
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
      openRow hcs_eq hmatch env hnow0 hrecv hdec hseg rfl hrep hdisc hnc hnet_pair hloc_a.symm
      hloc_port hrem_port (fun hr => absurd hr (by simp [arv, dgArrival]))
      hverd.1 hverd.2 hflags.1 hflags.2.1 hflags.2.2 hfin_arv hnd hact
      hgo hrun hclk' rfl rfl rfl rfl rfl hrep' hadv' rfl rfl hcnt' hother' hat'
    -- The host step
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
    -- The take writes the same row back
    obtain ⟨rows_final, htake, hcount, hrowF, hotherF⟩ := take_general_open_ticked mem laws s1
      net bytes sy (dgCeBit dg) now1 now1 hdec hseg hign_seg hfind1 ⟨n1, hcount1, hi1, hread1⟩
      openRow hclk1 hle quiet htw harr ⟨hout.not_closed, hout.not_listen⟩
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

#print axioms peerFin_arrival_quiet

/-! ## Section 5: Due-timer tick & top-level `peerFin` producer -/

/-- **The due tick of an open data row** (`Established`, `FinWait1`, `FinWait2`,
`CloseWait`), mirroring `TcpLayerTopCloseArriveClosingDue.close_due_tick`. On a
host `s1` at the arrival clock `now1`, when `row.timers.wake` is due,
`Tcp.tick_row_for_take` runs `TickRun`, preserves `TcpTopRel` via Phase 4's
`TickRowOut`, sets `row1.now = now1`, and leaves `row1` in `row.state` or `Closed`. -/
theorem open_data_due_tick {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s1 : Tcp M Bf Rn Rw Ow} {L : List (CallsEv Msg)} {h : List LayerEv}
    (rel : TcpTopRel mem laws config key s1 L h)
    {i : Usize} {row : conn.Conn Bf Rn} (hslot : SlotSome mem s1 i row)
    (openRow : IsOpenDataState row.state)
    (now1 : U64) (hclk : s1.clock = now1)
    (due : row.timers.wake.val ≤ now1.val ∧ row.timers.wake.val < seq.FAR.val)
    (tickRel : ∀ closed s', Tcp.tick_row_for_take mem s1 i now1 = ok (closed, s') →
      TickRowOut mem laws config key s1 L h i row now1 closed s') :
    ∃ (closed : Bool) (s2 : Tcp M Bf Rn Rw Ow) (row1 : conn.Conn Bf Rn) (es : List (CallsEv Msg))
      (back : Option (conn.Conn Bf Rn) → Rw),
      Tcp.tick_row_for_take mem s1 i now1 = ok (closed, s2) ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s1.rows i = ok (some row, back) ∧
      TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row now1 row1 ∧
      s2 = raiseFlags row1 { s1 with rows := back (some row1) } ∧
      row1.now = now1 ∧
      TcpTopRel mem laws config key s2 (L ++ es) h ∧
      (tcpHostForm config.receive_bytes key).At now1.val es ∧
      (∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e) ∧
      TickFrame mem s1 s2 i ∧
      SlotSome mem s2 i row1 ∧
      (closed = true ↔ row1.state = .Closed) ∧
      (row1.state = row.state ∨ row1.state = .Closed) := by
  obtain ⟨o, back, hrd, hmut⟩ := laws.rows.1 s1.rows i
  have hmut' : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s1.rows i =
      ok (some row, back) := by
    obtain ⟨_, _, _, hr⟩ := hslot
    rw [hrd] at hr
    rw [hmut, TcpLayerArrive.ok_inj hr]
  have hle : row.now.val ≤ now1.val := by
    rw [← hclk]; exact rel.clock_inv.row_now_le i row hslot
  let row0 : conn.Conn Bf Rn := { row with now := if now1 > row.now then now1 else row.now }
  have hrow0 : row0.now = now1 := step_now hle
  obtain ⟨cs, -, hRows, -, -⟩ := rel.witness
  have hwf := TcpLayerTopHandshakeSynRecvEndNextDefs.slotWf_of_rowsInv hRows hslot
  have h4t : HasFourTuple row.state := open_data_has_four_tuple openRow
  have hfr := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h4t
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, a17, a18, _, _, _, _, _, _,
    _, a26, _⟩ := hfr
  have hns : row0.incarnation.state ≠ .SynReceived := (open_data_state_ne openRow).2.2.2.1
  obtain ⟨row1, htick, -, -, -, -, -, -, -, -, -, -, hnow1, -⟩ :=
    TcpLayerTopDataTick.output_tick_spec (bufLaw laws) (runsLaw laws) row0 now1 hns
      hwf.2.1 hwf.1 a26.1 a17 a18
  have hrow1 : row1.now = now1 := by
    apply UScalar.eq_of_val_eq
    rw [hnow1, hrow0]; exact Nat.max_self _
  have hrun : TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row now1 row1 := by
    unfold TickRun
    simp only [show ((row.timers.wake.val ≤ now1.val ∧ row.timers.wake.val < seq.FAR.val) ∨
      (now1 = seq.FAR ∧ row.incarnation.tw_at_far = true)) from Or.inl due, ↓reduceIte]
    exact htick
  have hback : backToListen row.state row1.state = false := by
    cases hstEq : row.state <;> simp [IsOpenDataState, hstEq] at openRow ⊢ <;> rfl
  have htk := tick_row_for_take_spec mem s1 i now1 row row1 back hmut' hrun
  rw [hback] at htk
  simp only [Bool.false_eq_true, ↓reduceIte] at htk
  obtain ⟨es, relT, atT, ownT, frame, -, row', hslot', hclosed, hstate'⟩ := tickRel _ _ htk
  have hrow' : row' = row1 := by
    obtain ⟨ecount, eread⟩ := laws.rows.2.1 s1.rows i row back hmut' row1
    obtain ⟨_, _, _, hr⟩ := hslot'
    change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some row1)) i = _ at hr
    rw [eread] at hr
    simp only [↓reduceIte] at hr
    exact (Option.some.inj (TcpLayerArrive.ok_inj hr)).symm
  subst hrow'
  have hst : row'.state = row.state ∨ row'.state = .Closed := by
    rcases hstate' with h0 | h0 | ⟨h0, _⟩
    · exact Or.inl h0
    · exact Or.inr h0
    · exact absurd h0 (open_data_state_ne openRow).2.2.2.1
  exact ⟨_, _, row', es, back, htk, hmut', hrun, rfl, hrow1, relT, atT, ownT, frame, hslot',
    hclosed, hst⟩

#print axioms open_data_due_tick

/-- **Top-level producer for `CloseArrivalInputs.peer_fin` / `CloseArrivalLeaves.peer_fin`**:
splits on whether the selected open data row has a wake timer due at `arrivalClock s now`,
routing the quiet branch through `peerFin_arrival_quiet` and the due branch to `onDue`. -/
theorem peerFin_arrival {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl) (rel : TcpTopRel mem laws config key s l h)
    {i : Usize} {row : conn.Conn Bf Rn}
    (selected : TcpLayerTopCloseArrivalRoute.SelectedCloseArrival mem laws config key s l b i row true)
    (openRow : IsOpenDataState row.state)
    (go : PeerFinGoStep)
    (offers : row.send.una = row.send.iss → ∀ (L : List (CallsEv Msg)) nm (inc : Inc Msg),
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm { row with now := arrivalClock s now } inc →
      TcpLayerTopDataGeneralEnvTrace.CrossingOffers { row with now := arrivalClock s now }
        inc.agreed inc.proto)
    (challenge : ∀ (L : List (CallsEv Msg)) nm (inc : Inc Msg),
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm { row with now := arrivalClock s now } inc →
      row.settings.challenge_limit.val = challengeLimitNow tcpEndpointConfig (entries inc.log) ∧
      row.settings.challenge_interval_ms.val = challengeIntervalNow tcpEndpointConfig (entries inc.log) ∧
      row.incarnation.challenge.count.val ≤ TcpLayerTopDataRfcRx.challengeCountSince
        (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log)
        row.incarnation.challenge.window_ms.val)
    (onDue : row.timers.wake ≤ arrivalClock s now ∧ row.timers.wake < seq.FAR →
      ArriveObl mem laws config key s l h now b) :
    ArriveObl mem laws config key s l h now b := by
  by_cases quiet : ¬ (row.timers.wake ≤ arrivalClock s now ∧ row.timers.wake < seq.FAR)
  · exact peerFin_arrival_quiet now b rel selected openRow quiet go offers challenge
  · exact onDue (Classical.not_not.mp quiet)

#print axioms peerFin_arrival

end TcpLayerTopCloseArrivePeerFin
