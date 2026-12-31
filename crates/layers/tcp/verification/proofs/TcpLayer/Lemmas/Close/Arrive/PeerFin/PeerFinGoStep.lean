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
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Close.Arrive.Common.OwedRepliesHeadSynAckOfIssNone
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.CloseRun
import TcpLayer.Lemmas.Close.Arrive.Closing.LastAck.DecodeReceivedSegFacts
import TcpLayer.Lemmas.Close.Arrive.Common.CannotReopen
import TcpLayer.Lemmas.Close.Arrive.Fin.Take.ArriveFinOpenUnack
import TcpLayer.Lemmas.Close.Arrive.Open.FinRfc.StalledSinceSnocReceived
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.Total
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Close.Arrive.Untaken.TakeWithCePhase3ToGeneralReceived
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Arrive.Prep.TcpTopRelClockStepCore
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Env.Trace.Syn
import TcpLayer.Lemmas.Data.General.Go.Ack.Seq
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.RowWith
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Take.FindForCongr
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Defs
import TcpLayer.Lemmas.Handshake.SynRecv.Front.Now
import TcpLayer.Lemmas.Handshake.SynRecv.Take
import TcpLayer.Lemmas.Handshake.TakeRow
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Frame
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Lemmas.Cookie.NoKeyTactic
import TcpLayer.Lemmas.Cookie.Tag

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
open TcpLayerTopHandshakeSynRecvTake (StampMarks ResetMarks)
open TcpLayerTopHandshakeTakeRow (TakeOut)
open TcpLayerTickRowForTake

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArrivePeerFin

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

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
     through `TcpLayerTopDataGeneralGoAdvReact.go_slice_reads_open_compatible` and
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

variable {M Bf Rn Rw Ow : Type}

/-- `Tcp.take_general` for a segment selecting a `CloseWait` row: the host after it
holds the row `arrive_row_with` leaves (or the queue-full `Untaken`). -/
theorem take_general_closeWait_spec (mem : memory.Memory M Bf Rn Rw Ow)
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
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s2.rows at_ = ok (some row2, back))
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
  rw [TcpLayerHas.has_eq, h] at h1
  exact (Result.ok_injective h1).symm

/-- Shared `TakeOut` dispatch over all four `IsOpenDataState` states after the quiet tick. -/
private theorem take_general_open_takeOut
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
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count (back2 (some final)) =
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back2 (some final)) i = ok (some final) ∧
        (∀ j, j ≠ i → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back2 (some final)) j =
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)) := by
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
  have hrow2 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows i = ok (some row0) := by
    change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some row0)) i = _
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
  change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some row0)) j = _
  rw [eread]; simp only [hj, ↓reduceIte]

/-- The selected open data row (`Established`, `FinWait1`, `FinWait2`, or `CloseWait`),
its clock stepped to `now1` by the quiet tick, is written back by `Tcp.take_general`
when the decoded arrival leaves it neither `Closed` nor `Listen` with no reply. -/
theorem take_general_open_ticked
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
      { row with now := now1 } s.key s.micros decoded sg bytes net
      decoded.fields.source_port decoded.fields.destination_port ce
      (TcpEffect.rowSynOffer { row with now := now1 } sg) now1 =
        ok (arrive.Reply.None, final))
    (hfinal : final.state ≠ .Closed ∧ final.state ≠ .Listen) :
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
theorem take_general_open_ticked_closed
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
      { row with now := now1 } s.key s.micros decoded sg bytes net
      decoded.fields.source_port decoded.fields.destination_port ce
      (TcpEffect.rowSynOffer { row with now := now1 } sg) now1 =
        ok (arrive.Reply.None, final))
    (hfinal : final.state = .Closed) :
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

/-- The arrival clock is `max (callTime now) s.clock.val`. -/
theorem arrivalClock_val (s : Tcp M Bf Rn Rw Ow) (now : U64) :
    (arrivalClock s now).val = max (callTime now) s.clock.val :=
  TcpLayerStepClock.effNow_val s now

/-- Stepping the host clock to `arrivalClock s now` and moving slot `i`'s row clock to
`arrivalClock s now` preserves `TcpTopRel` and `SlotSome`. -/
theorem bumped_rel_open
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    {i : Usize} {row : conn.Conn Bf Rn} (hslot : SlotSome mem s i row) :
    ∃ (s1 : Tcp M Bf Rn Rw Ow) (L : List (CallsEv Msg)),
      TcpTopRel mem laws config key cookieKey deviceMtu s1 L h ∧
      SlotSome mem s1 i { row with now := arrivalClock s now } := by
  obtain ⟨relC, -, -⟩ := TcpLayerTopDataArrivePrep.tcpTopRel_clock_step_core now []
    (by simp [tookBelow]) (by simp [tookAbove]) (by simp [ups]) (by simp [downs]) rel
  let sC : Tcp M Bf Rn Rw Ow := TcpLayerStepClock.stepped s now
  have relC' : TcpTopRel mem laws config key cookieKey deviceMtu sC
      (l ++ [.clockTick ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)]) h := by
    simpa only [List.append_nil] using relC
  have hrows : sC.rows = s.rows := by dsimp only [sC, TcpLayerStepClock.stepped]; split <;> rfl
  have hclk : sC.clock = arrivalClock s now := by
    dsimp only [sC, arrivalClock, TcpLayerStepClock.stepped]; split <;> rfl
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
    { clock := rfl
      owed := rfl
      owed_start := rfl
      owed_len := rfl
      key_eq := rfl
      turn := rfl
      deferred_mask := rfl
      deferred_at := rfl
      count := ecount
      other := fun j hj => by
        change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some row0)) j = _
        rw [eread]; simp only [hj, ↓reduceIte]
      at_row := by
        change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some row0)) i = _
        rw [eread]; simp }
  have hle : row.now.val ≤ (arrivalClock s now).val := by
    rw [arrivalClock_val]
    exact Nat.le_trans (rel.clock_inv.row_now_le i row hslot) (Nat.le_max_right _ _)
  have rel1 := TcpLayerTopHandshakeSynRecvFrontNow.rel_row_now_bump relC'
    ⟨n1, hcount1, hi1, hread1⟩ hup rfl rfl hle (by rw [hclk])
  exact ⟨s1, _, rel1, ⟨n1, ecount.trans hcount1, hi1, hup.at_row⟩⟩

#print axioms bumped_rel_open

/-- On any selected `IsOpenDataState` row, the native open-row general arrival on the
ticked row always returns `ok (.None, final)`. -/
theorem peer_fin_returns
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl) (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (selected : TcpLayerTopCloseArrivalRoute.SelectedCloseArrival mem laws config key cookieKey deviceMtu s l b i row hasFin)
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

/-- The facts read from the ACK stage of an open data row. -/
structure OpenDataAckGoFacts {B E : Type} (c c2 : conn.Conn B E) (ack : U64)
    (step : arrive.Step) : Prop where
  step_go : step = .Go
  state_after :
    let finAcked := match c.send.fin with
      | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
      | _ => false
    c2.state = match c.state with
      | .FinWait1 => if finAcked then .FinWait2 else .FinWait1
      | state => state
  recv_kept : c2.recv = c.recv
  fin_kept : c2.send.fin = c.send.fin
  una_after : c2.send.una = (if c.send.una.val < ack.val then ack else c.send.una)
  iss_kept : c2.send.iss = c.send.iss
  max_kept : c2.send.max = c.send.max
  clock_kept : c2.now = c.now
  reports_kept : c2.reports = c.reports

/-- Read the selected ACK stage before the text and peer FIN change the receiving state,
for an ACK inside `[TcpEffect.ackLow, SND.MAX]` or a run that answered `.Go` (which
only such an ACK gets: `arrive_ack_with` drops the others). -/
theorem open_data_ack_facts
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : RowPlaces} {last : Option (Inc Msg)} {l : List (CallsEv Msg)} {nm : Nat}
    {c c2 : conn.Conn Bf Rn} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {ack : U64} {step : arrive.Step}
    (openRow : IsOpenDataState c.state)
    (wf : TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf deviceMtu laws config last l nm c)
    (sound : ColdMaskSound c)
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (hcase : TcpEffect.AckInside c ack ∨ step = .Go)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (step, c2)) :
    OpenDataAckGoFacts c c2 ack step := by
  have bounds := wf.connected
  let ring := wf.send_ring
  let board := wf.sack_board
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
  obtain ⟨ack', step', c2', hrun', hlift', outside, inside⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) (runsLaw laws) c sg sack sackLen (open_data_sync_state openRow)
      sound ring (TcpLayerTopInv.FlightSlotWf.planning (row := c) wf.flight) board iss issLim issUna
      unaMax (Nat.le_of_lt maxLimit) unaLim recvLim
      shift congestion rttConfig rtt flight
  rw [hgo] at hrun'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hrun')
  rw [hlift] at hlift'
  obtain rfl := Result.ok_injective hlift'
  have hin : TcpEffect.AckInside c ack := hcase.elim id (fun hs => by
    by_contra hout
    have hd := (outside hout).1
    rw [hs] at hd
    cases hd)
  have inRangeFacts := inside hin
  have issRead := inRangeFacts.iss_kept
  have unaRead := inRangeFacts.una_after
  have maxRead := inRangeFacts.max_kept
  have recvRead := inRangeFacts.recv_kept
  have clockRead := inRangeFacts.clock_kept
  have transition := inRangeFacts.fin_transition
  dsimp only at transition
  cases fin : (match c.send.fin with
    | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
    | _ => false)
  · obtain ⟨go, same, _, reports, localFin, _⟩ := transition.1 fin
    exact {
      step_go := go, state_after := by cases state : c.state <;> simp [fin, same, state]
      recv_kept := recvRead, fin_kept := localFin, una_after := unaRead
      iss_kept := issRead, max_kept := maxRead, clock_kept := clockRead, reports_kept := reports }
  · obtain ⟨wait, _, _, other⟩ := transition.2 fin
    cases state : c.state with
    | FinWait1 =>
      obtain ⟨go, next, _, _, reports, localFin, _⟩ := wait state
      exact {
        step_go := go, state_after := by simp [state, fin, next]
        recv_kept := recvRead, fin_kept := localFin, una_after := unaRead
        iss_kept := issRead, max_kept := maxRead, clock_kept := clockRead, reports_kept := reports }
    | Established | FinWait2 | CloseWait =>
      obtain ⟨go, same, _, reports, localFin, _⟩ :=
        other (by simp [state]) (by simp [state]) (by simp [state])
      exact {
        step_go := go, state_after := by simp [state, fin, same]
        recv_kept := recvRead, fin_kept := localFin, una_after := unaRead
        iss_kept := issRead, max_kept := maxRead, clock_kept := clockRead, reports_kept := reports }
    | _ => simp [IsOpenDataState, state] at openRow

/-- `open_data_ack_facts` for a run that answered `.Go`. -/
theorem open_data_ack_go_fields
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : RowPlaces} {last : Option (Inc Msg)} {l : List (CallsEv Msg)} {nm : Nat}
    {c c2 : conn.Conn Bf Rn} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {ack : U64}
    (openRow : IsOpenDataState c.state)
    (wf : TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf deviceMtu laws config last l nm c)
    (sound : ColdMaskSound c)
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2)) :
    OpenDataAckGoFacts c c2 ack .Go :=
  open_data_ack_facts openRow wf sound hlift (Or.inr rfl) hgo

/-- On any `IsOpenDataState` row (`Established`, `FinWait1`, `FinWait2`, `CloseWait`),
an ACK inside `[TcpEffect.ackLow, SND.MAX]` in `arrive_ack_with` **always** answers `arrive.Step.Go`. Unlike
`LastAck` (which returns `.Drop` on our FIN's ACK), open data states never take a
non-`Go` exit after an in-range ACK. -/
theorem open_data_ack_always_go
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : RowPlaces} {last : Option (Inc Msg)} {l : List (CallsEv Msg)} {nm : Nat}
    {c c2 : conn.Conn Bf Rn} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {ack : U64} {step : arrive.Step}
    (openRow : IsOpenDataState c.state)
    (wf : TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf deviceMtu laws config last l nm c)
    (sound : ColdMaskSound c)
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (hrange : TcpEffect.AckInside c ack)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (step, c2)) :
    step = .Go :=
  (open_data_ack_facts openRow wf sound hlift (Or.inl hrange) hgo).step_go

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
    (env : TcpLayerTopDataGeneralClassify.OpenEnv deviceMtu lwB lwE c a p rs)
    (sentSyn : (sndState a p).iss.isSome = true)
    (processed : x.d.action = .process) (ackFlag : x.seg.header.flags.ack = true)
    (wireAck : x.seg.header.ack = UInt32.ofNat sg.ack.val)
    (lift : seq.lift_seq c.send.una sg.ack = ok ack)
    (inRange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val) :
    acksNew a p x = decide (c.send.una.val < ack.val) := by
  have unaBound := env.una_le_max
  have maxBound := env.max_lim
  have limit : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
  have liftValue : ack.val = TcpLayerAcceptable.lifted c.send.una.val sg.ack.val := by
    have spec := TcpLayerAcceptable.lift_seq_spec c.send.una sg.ack (by omega)
    rw [lift] at spec
    simpa using spec
  have cycle : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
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

/-! ## Section 3: Processed-row interface (`PeerFinGoStep` & `PeerFinGoInputs`) -/

/-- The receive witnesses and processed output passed to the host step. -/
structure PeerFinProcessed {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : TcpHostConfig) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32)
    (s' : Tcp M Bf Rn Rw Ow) (cs : Nat → List (Inc Msg)) (l : List (CallsEv Msg))
    (t : Nat) (at_ : Usize) (c c' : conn.Conn Bf Rn) (init : List (Inc Msg))
    (inc : Inc Msg) (bts : Bytes) (arv : Arrival) (m : RecvMore) where
  honored_ecn : Bool
  receive_queue : List UInt32
  timestamp_sample : Option UInt32
  events : List (CallsEv Msg)
  record : Inc Msg
  urgent_offset : Option Nat
  output : TcpLayerTopDataGeneralGo.ProcOut mem laws config key cookieKey deviceMtu s' cs l t at_ c c' init inc
    (TcpLayerTopDataGeneralRx.openRx c c.now.val bts arv .process
      honored_ecn receive_queue timestamp_sample) m events record urgent_offset

/-- The row-level half of a peer-`<FIN>` arrival on an open data row (`Established`,
`FinWait1`, `FinWait2`, `CloseWait`) that passed the ACK check (`arrive_ack_with`
answered `Go`): exact mirror of `TcpLayerTopCloseArriveClosingGo.CloseGoStep`
with `IsOpenDataState c.state` and `arv.segment.header.flags.fin = true`. -/
def PeerFinGoStep (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32) : Prop :=
  ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded},
    TcpTopRel mem laws config key cookieKey deviceMtu s l h →
    HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey) →
    RowsInv mem laws config key cookieKey deviceMtu s cs l → NotBeforeInv deviceMtu mem laws s cs l → DueInv deviceMtu mem laws s cs l →
    SlotSome mem s at_ c →
    IsOpenDataState c.state →
    cs (slotRecordId at_ c) = init ++ [inc] →
    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc →
    TcpLayerTopDataGeneralClassify.OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs →
    TcpLayerTopDataGeneralEnvTrace.CrossingOffers c inc.agreed inc.proto →
    c.now.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now →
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
    TcpLayerTopDataGeneralOpenBranch.ChecksPass mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg →
    Lookup.discardsIngress arv = false →
    (∀ ceHon q samp, ActionOk net (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) inc.agreed inc.proto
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
    s'.clock.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now →
    s'.owed = s.owed → s'.owed_start = s.owed_start → s'.owed_len = s.owed_len →
    s'.key = s.key → s'.turn = s.turn →
    s'.reports_owed = (s.reports_owed || c.reports.pending || c'.reports.pending) →
    s'.advice_owed = s.advice_owed →
    s'.deferred_mask = s.deferred_mask → s'.deferred_at = s.deferred_at →
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows →
    (∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j) →
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ = ok (some (TcpEffect.waitedRow c')) →
    Nonempty (PeerFinProcessed mem laws config key cookieKey deviceMtu s' cs l
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) at_ c c' init inc bts arv m)

end TcpLayerTopCloseArrivePeerFin
