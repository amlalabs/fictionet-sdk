import TcpLayerTopDataArriveDueKeep
import TcpLayerTopDataGeneralPredictedStep
import TcpLayerTopCloseArrivePeerFinDue
import TcpLayerTopCloseArriveClosingDueClose
import TcpLayerTopCloseArriveClosingDueSurvive
import TcpLayerTopCloseArriveLastAckFinLog

/-! # Standalone discharges for the remaining due-arrival and LAST-ACK leaves

Discharges the three remaining open leaves left by top-level assembly wiring
without modifying `TcpLayerTopAssemblyDischarges.lean`, `TcpLayerTopInv.lean`,
or any existing Phase 2/3/4 module:

1. **`peerFinKept` (`TcpLayerTopCloseArrivePeerFinDue.PeerFinKeptArm`)**:
   `peerFinKept_of_inputs` discharges the kept-tick arm of a peer `<FIN>`
   arrival on any open data row (`Established`, `FinWait1`, `FinWait2`,
   `CloseWait`) directly from `challengeCountOk`, `peerFinGoInputs`, and
   `unaIssCrossingOffers` (all already parameters of
   `TcpLayerTopAssemblyDischarges.tcp_meets_rfc_discharged`). Because
   `tick_settles_open` + `tick_fixed_open` make the ticked row a fixed point of
   `Conn::tick` (`rowTick_of_tickRun_fixed`), this covers both quiet and
   still-due-persist ticked rows in one proof, and `peerFinDue_of_inputs`
   composes it with `peerFinDue_of_arms`.

2. **`lastAckFinAckedLog` (both due and quiet `LAST-ACK`)**:
   `lastAck_finAckedLog_of_run` proves `FinAckedLog` directly from `FinAckedRun`
   without requiring `¬ due`, using `lastAck_close_row_fin_acked` for
   `final.state = .Closed` and `finAckedLog_of_recvOk` for the endpoint log.
   `lastAck_fin_acked_due_closed` plugs it directly into `close_arrival_due`,
   yielding `lastAckDueSurvive_closed` and `lastAckDue_closed` with **zero**
   `lastAckFinAckedLog`, `deferredControl`, or `retry` hypotheses; and
   `lastAck_arrival_quiet_closed` uses `lastAck_fin_acked_closed` directly for
   quiet `LAST-ACK` arrivals with **zero** `lastAckFinAckedLog` hypothesis.

3. **`dataStillDue` (`TcpLayerTopDataArriveDueKeep` persist-still-due arm)**:
   `arrive_open_sync_total` proves totality of `Conn::arrive_open` (including
   its two header-predicted branches `PredData` and `PredAck`) on any open data
   row, so `arrive_open_with_sync_total_general` reduces `arrive_open_with` to
   `arrive_open_general_with` across all four open data states.
   `dataStillDue_of_open_go` then discharges the still-due-persist branch on a
   tick-fixed open data row directly from `challengeCountOk`,
   `openDataGoInputs`, and `unaIssCrossingOffers`, and
   `dataKeptArm_of_quiet_and_open_go` / `dataDue_of_quiet_and_open_go` compose
   it with unicast `dataQuietEst` / `dataQuietOther` at `effNow base effective`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopTimersChosen
open TcpLayerTopAssembly
open TcpLayerTopCloseArriveUntaken hiding netSwap
open TcpLayerTopTimersTickTake TcpLayerTopTimersTickSlot TcpLayerTopTimersTickRelOut
open TcpLayerTopCloseArriveCommon TcpLayerTopHandshakeArriveBase
open TcpLayerTopCloseArrivalRoute TcpLayerTopCloseArrivalInputs
open TcpLayerTopCloseArriveClosingLastAck
open TcpLayerTopCloseArriveClosingArms hiding arrivalClock_val
open TcpLayerTopCloseArriveClosingGo TcpLayerTopCloseArriveClosingDueClose
open TcpLayerTopCloseArriveClosingDueSurvive hiding ClosingTickCloses
open TcpLayerTopCloseArriveLastAckFinLog
open TcpLayerTopCloseArrivePeerFin TcpLayerTopCloseArrivePeerFinDue
open TcpLayerTopDataGeneralDefs TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge
open TcpLayerTopDataGeneralClassify TcpLayerTopDataGeneralProcEvs
open TcpLayerTopDataGeneralGo (segRel_of_take connectionPortsOk_snoc_rx)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataArriveDueKeep
open TcpLayerTopTimersTickReturnRun (R2Hit)
open TcpLayerTopTimersTickRtoOk (TickRecordInputs TickDeferredReceipt)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataCloseDueCompose

/-! ## Section 1: Shared fixed-tick helpers -/

section Helpers

/-- A row at `now1` with `tw_at_far = false` that is a fixed point of `TickRun`
is also a fixed point of `arrive_row_with`'s internal `rowTick` — even when
its persist timer is still reached (`wake ≤ now1`). -/
theorem rowTick_of_tickRun_fixed {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (now1 : U64)
    (hnow : row.now = now1)
    (_htw : row.incarnation.tw_at_far = false)
    (hfixed : TickRun bR bM eR eM row now1 row) :
    TcpLayerTopDataGeneralRowWith.rowTick bR bM eR eM row now1 = ok row := by
  have hng : ¬ (now1 > row.now) := by rw [hnow]; exact Nat.lt_irrefl _
  have hstep : ({ row with now := if now1 > row.now then now1 else row.now } : conn.Conn B E) = row := by
    simp only [hng, ↓reduceIte]
  unfold TcpLayerTopDataGeneralRowWith.rowTick
  dsimp only
  rw [hstep]
  by_cases hdue : row.timers.wake.val ≤ now1.val ∧ row.timers.wake.val < seq.FAR.val
  · have hcond : ((row.incarnation.timers.wake <= now1) &&
        (row.incarnation.timers.wake < seq.FAR)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hdue.1, hdue.2⟩
    rw [hcond]
    simp only [↓reduceIte]
    unfold TickRun at hfixed
    simp only [show ((row.timers.wake.val ≤ now1.val ∧ row.timers.wake.val < seq.FAR.val) ∨
      (now1 = seq.FAR ∧ row.incarnation.tw_at_far = true)) from Or.inl hdue, ↓reduceIte,
      hstep] at hfixed
    exact hfixed
  · have hcond : ((row.incarnation.timers.wake <= now1) &&
        (row.incarnation.timers.wake < seq.FAR)) = false := by
      apply Bool.eq_false_iff.mpr
      intro h0
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h0
      exact hdue ⟨h0.1, h0.2⟩
    rw [hcond]
    simp

/-- `R2RetryMatches` read directly from `TickRecordInputs`, since `R2Hit` and
`RtoR2Hit` are definitionally identical. -/
theorem r2RetryMatches_of_tickRecordInputs {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {cs : Nat → List (Inc Msg)} {now : U64} {i : Usize} {row : conn.Conn Bf Rn}
    (timerTickRecordInputs : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      {cs : Nat → List (Inc Msg)} (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      SlotSome mem s i row →
      TickRecordInputs laws config key cs i row (effNow s now))
    (rel : TcpTopRel mem laws config key s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (slot : SlotSome mem s i row) :
    R2Hit row (effNow s now) →
      TcpLayerTopTimersTickCloseR2.R2RetryMatches laws l i row (effNow s now) :=
  fun hr2 => ((timerTickRecordInputs now rel reads slot).2.1 hr2).2 l

/-- On an open data row that is a fixed point of `TickRun` at `effective`
(with `base.clock ≤ effective`), `Tcp.take_general` runs the tick in place and
writes back any non-closed, non-listen `arrive_row_with` result. -/
theorem take_general_open_fixed_row {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (base : Tcp M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (sy : Syns) (ce : Bool) (effective : U64)
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    {at_ : Usize} {row final : conn.Conn Bf Rn}
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy net = ok false)
    (hfind : Tcp.find_for mem base net decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_))
    (hslot : SlotSome mem base at_ row)
    (hopen : IsOpenDataState row.state)
    (hclk_le : base.clock.val ≤ effective.val)
    (hfixed : TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row effective row)
    (harr : arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row base.key decoded sg bytes net
      decoded.fields.source_port decoded.fields.destination_port ce effective =
        ok (arrive.Reply.None, final))
    (hfinal : final.state ≠ .Closed ∧ final.state ≠ .Listen) :
    ∃ rows_final, Tcp.take_general mem base net bytes sy ce effective =
        ok (.Row at_, { base with
          clock := effective
          rows := rows_final
          reports_owed := final.reports.pending || (row.reports.pending || base.reports_owed)
          advice_owed := row.retrans.negative_advice_owed || base.advice_owed }) ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count rows_final =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count base.rows ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows_final at_ = ok (some final) ∧
      (∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows_final j =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row base.rows j) := by
  have hclk : Tcp.step_clock mem base effective = ok (effective, { base with clock := effective }) := by
    unfold Tcp.step_clock
    by_cases hgt : effective > base.clock
    · simp only [hgt, ↓reduceIte]
    · have hnotlt : ¬ (base.clock.val < effective.val) := hgt
      have heq : base.clock = effective := UScalar.eq_of_val_eq (by omega)
      simp only [hgt, ↓reduceIte]
      rw [← heq]
  have hfind0 : Tcp.find_for mem { base with clock := effective } net
      decoded.fields.source_port decoded.fields.destination_port = ok (some at_) :=
    TcpLayerTopDataTake.find_for_congr mem base _ net _ _ rfl (fun _ => rfl) _ hfind
  obtain ⟨n0, hcnt0, hlt0, hr0⟩ := hslot
  obtain ⟨o0, back0, hrd0, hmut0⟩ := laws.rows.1 base.rows at_
  rw [hr0] at hrd0
  obtain rfl := TcpLayerArrive.ok_inj hrd0
  have hbl : backToListen row.state row.state = false := by
    rcases open_cases hopen with hs | hs | hs | hs <;> simp [backToListen, hs]
  have htick := tick_row_for_take_spec mem { base with clock := effective } at_ effective
    row row back0 hmut0 hfixed
  rw [hbl] at htick
  simp only [Bool.false_eq_true, ↓reduceIte] at htick
  have hnotcl : (row.state = .Closed) ↔ False := ⟨(open_ne hopen).1, False.elim⟩
  have htick' : Tcp.tick_row_for_take mem { base with clock := effective } at_ effective =
      ok (false, raiseFlags row { base with clock := effective, rows := back0 (some row) }) := by
    rcases open_cases hopen with hs | hs | hs | hs <;> simp only [hs] at htick ⊢ <;> exact htick
  let s2 : Tcp M Bf Rn Rw Ow := raiseFlags row { base with clock := effective, rows := back0 (some row) }
  obtain ⟨ecnt0, eread0⟩ := laws.rows.2.1 base.rows at_ row back0 hmut0 row
  have hslot2 : SlotSome mem s2 at_ row := by
    refine ⟨n0, ?_, hlt0, ?_⟩
    · exact ecnt0.trans hcnt0
    · show mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back0 (some row)) at_ = ok (some row)
      rw [eread0]; simp
  obtain ⟨rows_final, htake, hcntF, hatF, hotherF⟩ :=
    take_general_open_after_kept_tick_row mem laws base net bytes sy ce effective effective
      hdec hseg hign hfind0 hclk htick' hslot2 hopen harr hfinal
  refine ⟨rows_final, htake, hcntF.trans ecnt0, hatF, fun j hj => ?_⟩
  rw [hotherF j hj]
  show mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back0 (some row)) j = _
  rw [eread0]; simp only [hj, ↓reduceIte]

/-- Closed-row (`<RST>`) counterpart of `take_general_open_fixed_row`. -/
theorem take_general_open_fixed_closed {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (base : Tcp M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (sy : Syns) (ce : Bool) (effective : U64)
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    {at_ : Usize} {row final : conn.Conn Bf Rn}
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy net = ok false)
    (hfind : Tcp.find_for mem base net decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_))
    (hslot : SlotSome mem base at_ row)
    (hopen : IsOpenDataState row.state)
    (hclk_le : base.clock.val ≤ effective.val)
    (hfixed : TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row effective row)
    (harr : arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row base.key decoded sg bytes net
      decoded.fields.source_port decoded.fields.destination_port ce effective =
        ok (arrive.Reply.None, final))
    (hfinal : final.state = .Closed) :
    ∃ rows_final, Tcp.take_general mem base net bytes sy ce effective =
        ok (.Row at_, { base with
          clock := effective
          rows := rows_final
          reports_owed := final.reports.pending || (row.reports.pending || base.reports_owed)
          advice_owed := row.retrans.negative_advice_owed || base.advice_owed }) ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count rows_final =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count base.rows ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows_final at_ = ok (some final) ∧
      (∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows_final j =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row base.rows j) := by
  have hclk : Tcp.step_clock mem base effective = ok (effective, { base with clock := effective }) := by
    unfold Tcp.step_clock
    by_cases hgt : effective > base.clock
    · simp only [hgt, ↓reduceIte]
    · have hnotlt : ¬ (base.clock.val < effective.val) := hgt
      have heq : base.clock = effective := UScalar.eq_of_val_eq (by omega)
      simp only [hgt, ↓reduceIte]
      rw [← heq]
  have hfind0 : Tcp.find_for mem { base with clock := effective } net
      decoded.fields.source_port decoded.fields.destination_port = ok (some at_) :=
    TcpLayerTopDataTake.find_for_congr mem base _ net _ _ rfl (fun _ => rfl) _ hfind
  obtain ⟨n0, hcnt0, hlt0, hr0⟩ := hslot
  obtain ⟨o0, back0, hrd0, hmut0⟩ := laws.rows.1 base.rows at_
  rw [hr0] at hrd0
  obtain rfl := TcpLayerArrive.ok_inj hrd0
  have hbl : backToListen row.state row.state = false := by
    rcases open_cases hopen with hs | hs | hs | hs <;> simp [backToListen, hs]
  have htick := tick_row_for_take_spec mem { base with clock := effective } at_ effective
    row row back0 hmut0 hfixed
  rw [hbl] at htick
  simp only [Bool.false_eq_true, ↓reduceIte] at htick
  have htick' : Tcp.tick_row_for_take mem { base with clock := effective } at_ effective =
      ok (false, raiseFlags row { base with clock := effective, rows := back0 (some row) }) := by
    rcases open_cases hopen with hs | hs | hs | hs <;> simp only [hs] at htick ⊢ <;> exact htick
  let s2 : Tcp M Bf Rn Rw Ow := raiseFlags row { base with clock := effective, rows := back0 (some row) }
  obtain ⟨ecnt0, eread0⟩ := laws.rows.2.1 base.rows at_ row back0 hmut0 row
  have hslot2 : SlotSome mem s2 at_ row := by
    refine ⟨n0, ?_, hlt0, ?_⟩
    · exact ecnt0.trans hcnt0
    · show mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back0 (some row)) at_ = ok (some row)
      rw [eread0]; simp
  obtain ⟨rows_final, htake, hcntF, hatF, hotherF⟩ :=
    take_general_open_after_kept_tick_closed mem laws base net bytes sy ce effective effective
      hdec hseg hign hfind0 hclk htick' hslot2 hopen harr hfinal
  refine ⟨rows_final, htake, hcntF.trans ecnt0, hatF, fun j hj => ?_⟩
  rw [hotherF j hj]
  show mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back0 (some row)) j = _
  rw [eread0]; simp only [hj, ↓reduceIte]

end Helpers

/-! ## Section 2: `peerFinKept` discharge (`PeerFinKeptArm`) -/

section PeerFinKept

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **Complete discharge of `TcpLayerTopCloseArrivePeerFinDue.PeerFinKeptArm`**
from the existing parameters of `TcpLayerTopAssemblyDischarges.tcp_meets_rfc_discharged`
(`challengeCountOk`, `peerFinGoInputs`, `unaIssCrossingOffers`).

After the due tick keeps the selected open data row in its state, the ticked row
`current` is settled and a fixed point of `Conn::tick` (`tick_settles_open`,
`tick_fixed_open`, `rowTick_of_tickRun_fixed`), so `arrive_row_with` reduces to
`arrive_open_general_with` (even when `persist` is still reached). The three
classifier outcomes (`reset`, `nonProc`, `ackStage` → `Go`) then write back
directly through `take_general_open_after_kept_tick_{closed,row}` and
`publicRun`. -/
theorem peerFinKept_of_inputs
    (challengeCountOk : ∀ (L : List (CallsEv Msg)) (nm : Nat) (row : conn.Conn Bf Rn) (inc : Inc Msg),
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm row inc →
      row.incarnation.challenge.count.val ≤ TcpLayerTopDataRfcRx.challengeCountSince
        (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log)
        row.incarnation.challenge.window_ms.val)
    (peerFinGoInputs : TcpLayerTopCloseArrivePeerFin.PeerFinGoInputs)
    (unaIssCrossingOffers : ∀ {s : Tcp M Bf Rn Rw Ow} (now : U64) (row : conn.Conn Bf Rn)
      (L : List (CallsEv Msg)) (nm : Nat) (inc : Inc Msg),
      (row.state = .Closing ∨ row.state = .FinWait1) →
      row.send.una = row.send.iss →
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm
        { row with now := arrivalClock s now } inc →
      TcpLayerTopDataGeneralEnvTrace.CrossingOffers
        { row with now := arrivalClock s now } inc.agreed inc.proto) :
    TcpLayerTopCloseArrivePeerFinDue.PeerFinKeptArm mem laws config key := by
  intro s l h now b i row net bytes sy ce rows after1 cT0 events cs1
    rel selected openRow unicast relS observed targetS publicRun
    hstep htick frame curSlot curState rel1 reads1 rows1 nb1 due1 at1 on1
  obtain ⟨proto, dg, src, dst, decoded, hb_eq, haddr, hnet, hbytes, hdec, hsy, hign,
    hfind, hslot, hce⟩ := observed
  let start : Tcp M Bf Rn Rw Ow := { s with rows := rows }
  let now1 : U64 := effNow start now
  have hstepped : stepped start now = { start with clock := now1 } := by
    unfold stepped now1 effNow; split_ifs <;> rfl
  have hclk0 : Tcp.step_clock mem start now = ok (now1, { start with clock := now1 }) := by
    rw [hstep, hstepped]
  have htick0 : Tcp.tick_row_for_take mem { start with clock := now1 } i now1 = ok (false, after1) := by
    rw [← hstepped]; exact htick
  have hfind0 : Tcp.find_for mem { start with clock := now1 } net
      decoded.fields.source_port decoded.fields.destination_port = ok (some i) :=
    TcpLayerTopDataTake.find_for_congr mem start _ net _ _ rfl (fun _ => rfl) _ hfind
  have hclk1 : after1.clock = now1 := frame.clock.trans (by rw [hstepped])
  have hnow1_t : now1.val = (tcpHostForm config.receive_bytes key).clock l now := by
    show (effNow start now).val = (tcpHostForm config.receive_bytes key).clock l now
    rw [effNow_val]
    unfold Machines.Rfc.clock
    rw [← relS.clock_inv.clock_eq]
  have hce_eq : ce = dgCeBit dg :=
    Result.ok_injective (hce.symm.trans (ce_of_eq_dgCeBit haddr hnet))
  subst hce_eq
  -- Read `TickRun` + `tick_settles_open` + `tick_fixed_open` on the kept ticked row `cT0`
  have slotC : SlotSome mem (stepped start now) i row := by rw [hstepped]; exact hslot
  obtain ⟨oC, backC, hreadC, hmutC⟩ := laws.rows.1 (stepped start now).rows i
  obtain ⟨-, -, -, hrC⟩ := slotC
  rw [hrC] at hreadC
  obtain rfl := TcpLayerScoreboard.ok_inj hreadC
  obtain ⟨csA, -, hRowsA, hNbA, hDueA⟩ := relS.witness
  have h4tA : HasFourTuple row.state := open_four openRow
  have hwfA := TcpLayerTopHandshakeSynRecvEndNextDefs.slotWf_of_rowsInv hRowsA hslot
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, a17, a18, _, _, _, _, _, _,
    _, a26, _⟩ := hwfA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h4tA
  have hnsA : ({ row with now := if now1 > row.now then now1 else row.now } : conn.Conn Bf Rn).incarnation.state
      ≠ .SynReceived := (open_ne openRow).2.2.1
  have hwakeA := hNbA.timers_wake_eq i row hslot
  have hleA : row.now.val ≤ now1.val := by
    have h1 : row.now.val ≤ start.clock.val := relS.clock_inv.row_now_le i row hslot
    have h2 : now1.val = max now.val start.clock.val := effNow_val start now
    omega
  have hstepA : ({ row with now := if now1 > row.now then now1 else row.now } : conn.Conn Bf Rn).now.val
      ≤ now1.val := by
    show (if now1 > row.now then now1 else row.now).val ≤ now1.val
    by_cases hgt : now1 > row.now
    · simp only [hgt, ↓reduceIte]; exact Nat.le_refl _
    · simp only [hgt, ↓reduceIte]; exact hleA
  have htwA : row.incarnation.tw_at_far = false :=
    (hNbA.time_wait_only i row hslot (open_ne openRow).2.1).2
  obtain ⟨cT, htc, -, -, -, -, -, -, -, -, -, hendsT, -, -⟩ :=
    TcpLayerTopDataTick.output_tick_spec (bufLaw laws) (runsLaw laws)
      ({ row with now := if now1 > row.now then now1 else row.now } : conn.Conn Bf Rn)
      now1 hnsA hwfA.2.1 hwfA.1 a26.1 a17 a18
  have hbl_row : ∀ r' : conn.Conn Bf Rn, backToListen row.state r'.state = false := fun r' => by
    rcases open_cases openRow with hs | hs | hs | hs <;> simp [backToListen, hs]
  have hopen1 : IsOpenDataState cT0.state := by rw [curState]; exact openRow
  have h4t1 : HasFourTuple cT0.state := open_four hopen1
  have htw1 : cT0.incarnation.tw_at_far = false :=
    (nb1.time_wait_only i cT0 curSlot (open_ne hopen1).2.1).2
  have ⟨hnow1, hends1, hrowTick1⟩ :
      cT0.now = now1 ∧ cT0.ends = row.ends ∧
      TcpLayerTopDataGeneralRowWith.rowTick mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst cT0 now1 = ok cT0 := by
    by_cases hdue : row.timers.wake.val ≤ now1.val ∧ row.timers.wake.val < seq.FAR.val
    · have hrun : TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row now1 cT := by
        unfold TickRun
        simp only [show ((row.timers.wake.val ≤ now1.val ∧ row.timers.wake.val < seq.FAR.val) ∨
          (now1 = seq.FAR ∧ row.incarnation.tw_at_far = true)) from Or.inl hdue, ↓reduceIte]
        exact htc
      have htickC := tick_row_for_take_spec mem (stepped start now) i now1 row cT backC hmutC hrun
      rw [hbl_row cT] at htickC
      simp only [Bool.false_eq_true, ↓reduceIte] at htickC
      obtain ⟨-, hafter⟩ := Prod.mk.inj (TcpLayerScoreboard.ok_inj (htick.symm.trans htickC))
      obtain ⟨-, hrdC⟩ := laws.rows.2.1 (stepped start now).rows i row backC hmutC cT
      have hrow1 : mem.fictionet_corelayerRowsSelf_RowsConnInst.row after1.rows i = ok (some cT) := by
        rw [hafter]
        show mem.fictionet_corelayerRowsSelf_RowsConnInst.row (backC (some cT)) i = ok (some cT)
        rw [hrdC]; simp
      have hcurSlot := curSlot
      obtain ⟨-, -, -, hcur⟩ := hcurSlot
      rw [hrow1] at hcur
      obtain rfl := Option.some.inj (TcpLayerScoreboard.ok_inj hcur)
      have premA : TcpLayerTopCloseArriveClosingTick.TickPremises row :=
        TcpLayerTopTimersTickCloseRow.tick_premises
          (TcpLayerTopTimersTickSlot.slotInv_of_invs relS.clock_inv relS.host_queue hRowsA hNbA hDueA
            hslot) h4tA
      have prem1 : TcpLayerTopCloseArriveClosingTick.TickPremises cT :=
        TcpLayerTopTimersTickCloseRow.tick_premises
          (TcpLayerTopTimersTickSlot.slotInv_of_invs rel1.clock_inv rel1.host_queue rows1 nb1 due1
            curSlot) h4t1
      obtain ⟨hnow1', hset1, hka1⟩ := tick_settles_open mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst
        ({ row with now := if now1 > row.now then now1 else row.now } : conn.Conn Bf Rn)
        cT now1 premA openRow hstepA hwakeA hdue htc curState
      have hfixed := tick_fixed_open mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst cT now1 prem1 hopen1 hnow1' hset1 hka1
      exact ⟨hnow1', hendsT, rowTick_of_tickRun_fixed _ _ _ _ cT now1 hnow1' htw1 hfixed⟩
    · let rowNow : conn.Conn Bf Rn := { row with now := if now1 > row.now then now1 else row.now }
      have hrun : TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row now1 rowNow := by
        unfold TickRun
        have hnot : ¬ ((row.timers.wake.val ≤ now1.val ∧ row.timers.wake.val < seq.FAR.val) ∨
            (now1 = seq.FAR ∧ row.incarnation.tw_at_far = true)) := by
          rintro (h0 | ⟨-, h0⟩)
          · exact hdue h0
          · rw [htwA] at h0; cases h0
        simp only [hnot, ↓reduceIte]; rfl
      have htickC := tick_row_for_take_spec mem (stepped start now) i now1 row rowNow backC hmutC hrun
      rw [hbl_row rowNow] at htickC
      simp only [Bool.false_eq_true, ↓reduceIte] at htickC
      obtain ⟨-, hafter⟩ := Prod.mk.inj (TcpLayerScoreboard.ok_inj (htick.symm.trans htickC))
      obtain ⟨-, hrdC⟩ := laws.rows.2.1 (stepped start now).rows i row backC hmutC rowNow
      have hrow1 : mem.fictionet_corelayerRowsSelf_RowsConnInst.row after1.rows i = ok (some rowNow) := by
        rw [hafter]
        show mem.fictionet_corelayerRowsSelf_RowsConnInst.row (backC (some rowNow)) i = ok (some rowNow)
        rw [hrdC]; simp
      obtain ⟨-, -, -, hcur⟩ := curSlot
      rw [hrow1] at hcur
      obtain rfl := Option.some.inj (TcpLayerScoreboard.ok_inj hcur)
      have hnow_eq : rowNow.now = now1 := by
        show (if now1 > row.now then now1 else row.now) = now1
        by_cases hgt : now1 > row.now
        · simp only [hgt, ↓reduceIte]
        · have hnotlt : ¬ (row.now.val < now1.val) := hgt
          simp only [hgt, ↓reduceIte]
          exact UScalar.eq_of_val_eq (by omega)
      have hng : ¬ (now1 > rowNow.now) := by rw [hnow_eq]; exact Nat.lt_irrefl _
      have hcond : ((rowNow.incarnation.timers.wake <= now1) &&
          (rowNow.incarnation.timers.wake < seq.FAR)) = false := by
        apply Bool.eq_false_iff.mpr
        intro h0
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h0
        exact hdue ⟨h0.1, h0.2⟩
      refine ⟨hnow_eq, rfl, ?_⟩
      unfold TcpLayerTopDataGeneralRowWith.rowTick
      dsimp only
      rw [hcond]
      simp [hng]
  -- Extract segment and record facts on the ticked host `(after1, l ++ events, cT0)`
  let L1 : List (CallsEv Msg) := l ++ events
  have hL1 : (tcpHostForm config.receive_bytes key).clock L1 now1 = now1.val :=
    clock_of_rel rel1 hclk1
  have hnow0 : cT0.now.val = (tcpHostForm config.receive_bytes key).clock L1 now1 := by
    rw [hL1, hnow1]
  have hwf1 := TcpLayerTopHandshakeSynRecvEndNextDefs.slotWf_of_rowsInv rows1 curSlot
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    inc, hlast, hmatch, _⟩ := (rows1.slot_wf i cT0 curSlot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h4t1
  obtain ⟨init, hcs_eq⟩ : ∃ init, cs1 (slotRecordId i cT0) = init ++ [inc] := by
    cases h0 : cs1 (slotRecordId i cT0) with
    | nil => rw [h0] at hlast; simp at hlast
    | cons a rest =>
      rw [h0] at hlast
      have hne : (a :: rest) ≠ [] := List.cons_ne_nil _ _
      rw [List.getLast?_eq_some_getLast hne] at hlast
      obtain rfl := Option.some.inj hlast
      exact ⟨(a :: rest).dropLast, (List.dropLast_append_getLast hne).symm⟩
  have hst6 := open_data_state6 (st := cT0.state) hopen1
  have hco : TcpLayerTopDataGeneralEnvTrace.CrossingOffers cT0 inc.agreed inc.proto := by
    by_cases hu : cT0.send.una = cT0.send.iss
    · have hfw1 : cT0.state = .FinWait1 := by
        rcases (rows1.syn_una_iss_sync i cT0 curSlot h4t1).2 hu with h0 | h0 | h0 | h0
        · rw [h0] at hopen1; cases hopen1
        · rw [h0] at hopen1; cases hopen1
        · exact h0
        · rw [h0] at hopen1; cases hopen1
      have harr1 : arrivalClock after1 now1 = now1 := by
        unfold arrivalClock; rw [hclk1]; exact ite_eq_right (Nat.lt_irrefl _)
      have hrow_eq : ({ cT0 with now := arrivalClock after1 now1 } : conn.Conn Bf Rn) = cT0 := by
        rw [harr1, ← hnow1]
      simpa only [hrow_eq] using
        unaIssCrossingOffers (s := after1) now1 cT0 L1 (slotRecordId i cT0) inc (.inr hfw1) hu
          (by simpa only [hrow_eq] using hmatch)
    · obtain ⟨_, hiss_una, _, _, _⟩ :=
        (rows1.slot_wf i cT0 curSlot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h4t1
      have hiss_lt_una : cT0.send.iss.val < cT0.send.una.val := by
        rcases Nat.lt_or_eq_of_le hiss_una with hlt | heq
        · exact hlt
        · exact absurd (UScalar.eq_of_val_eq heq.symm) hu
      have hph : phase inc.agreed inc.proto = .synchronized := by
        rw [hmatch.phase_eq]; exact open_data_rowPhase (c := cT0) hopen1
      have hpeer := TcpLayerTopDataGeneralEnv.peerSyn_of_sync _ _ hph
      have hsynack := (hmatch.snd_sync h4t1 (by omega)).2.2.2.1
      have hest : established inc.agreed inc.proto = true := by
        unfold established; rw [hpeer, hsynack]; simp [hiss_lt_una]
      intro hne; rw [hest] at hne; cases hne
  obtain ⟨rs, env⟩ := TcpLayerTopDataGeneralEnv.openEnv_of_slot rows1 curSlot hst6 hmatch
    (TcpLayerTopDataGeneralEnvTrace.envTrace_of_slot_of_crossingOffers rows1 reads1 curSlot hst6
      hlast hmatch hco)
  obtain ⟨hdp_eq, hsp_eq, hnet_m⟩ := find_for_conn_ends mem start net decoded.fields.source_port
    decoded.fields.destination_port i row hfind hslot h4tA
  rw [← hends1] at hdp_eq hsp_eq hnet_m
  have hnet_m_sym : NetMatches net cT0.ends.network := by
    cases h1 : net <;> cases h2 : cT0.ends.network <;> rw [h1, h2] at hnet_m <;>
      unfold NetMatches at hnet_m ⊢ <;> first | exact False.elim hnet_m | exact ⟨hnet_m.2.symm, hnet_m.1.symm⟩
  obtain ⟨_, _, _, haddr0, hnet0, _, _, hfam⟩ := dg_addresses_ok dg
  rw [haddr] at haddr0; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective haddr0)
  rw [hnet] at hnet0; obtain rfl := Option.some.inj (Result.ok_injective hnet0)
  obtain ⟨hrem_a, hloc_a, hnet_pair⟩ := pair_addrs_and_network_of_match hfam hnet_m_sym
  have hpair_eq : endsToPair cT0.ends = inc.pair := hmatch.pair_eq h4t1
  rw [hpair_eq] at hrem_a hloc_a hnet_pair
  have hfin_eq : ((decoded.fields.flags.val &&& arrive.FIN.val) != 0) = true := by
    obtain ⟨p', d', a', z', n', bs', dec', sy', hb', ha', hn', hd', hdec', _, _, _, _, hf'⟩ := targetS
    rw [hb_eq] at hb'; cases hb'
    rw [haddr] at ha'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective ha')
    rw [hnet] at hn'; obtain rfl := Option.some.inj (Result.ok_injective hn')
    rw [hbytes] at hd'; obtain rfl := Result.ok_injective hd'
    rw [hdec] at hdec'
    have hdd := Result.ok_injective hdec'
    injection hdd with hdd; subst hdd
    exact hf'.symm
  obtain ⟨_, hlen_max, _, h4do, _⟩ := decode_received_ok_hdr_facts hdec
  obtain ⟨sg, hseg, -, -, hseg_fl, -, -, hseg_at, hseg_text, -⟩ := seg_of_spec decoded bytes h4do
  have hign_seg : syn_ignored sg.flags sy net = ok false := by rw [hseg_fl]; exact hign
  have hfin_u8 : ((sg.flags &&& arrive.FIN) != 0#u8) = true := by
    rw [hseg_fl]; exact fin_bit_u8_of_nat decoded.fields.flags hfin_eq
  have hfin_flag_sg : (TcpProtoSpec.Flags.ofNat sg.flags.val).fin = true :=
    flags_fin_of_u8 sg.flags hfin_u8
  obtain ⟨hrecv, hrep, hsr, hsrcp, hdstp⟩ := takeSeg_facts hdec hseg
  let segSpec : Segment := TcpLayerTopDataGeneralGoHost.takeSeg hdec
  let arv : Arrival := dgArrival dg net segSpec
  let m : RecvMore := { localAddress := toAddr dst, ipOptions := [] }
  have hloc_port : arv.segment.header.dstPort = inc.pair.localSocket.port := by
    rw [← hpair_eq]; change segSpec.header.dstPort = _; rw [hdstp]; unfold endsToPair; rw [hdp_eq]
  have hrem_port : arv.segment.header.srcPort = inc.pair.remoteSocket.port := by
    rw [← hpair_eq]; change segSpec.header.srcPort = _; rw [hsrcp]; unfold endsToPair; rw [hsp_eq]
  have hfl : segSpec.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val := hsr.flags
  have hfin_arv : arv.segment.header.flags.fin = true := by
    change segSpec.header.flags.fin = true; rw [hfl]; exact hfin_flag_sg
  obtain ⟨hdis_f, hsyn_lg⟩ := syn_ignored_false_facts hsy hign_seg hfl
  have hdisc : (discardsSyn arv ||
      (arv.segment.header.flags.syn && (netSwap (TcpSegmentRfc.netOf net)).localGroup)) = false := by
    change (discardsSyn arv ||
      (segSpec.header.flags.syn && (TcpLayerTopCloseArriveUntaken.netSwap (TcpSegmentRfc.netOf net)).localGroup)) = false
    rw [hdis_f, hsyn_lg]; rfl
  have hnc : ∀ x : Rx, x.arrival = arv → crossingSynAck inc.proto x = false :=
    fun x _ => crossingSynAck_false_of_synchronized inc.agreed inc.proto x env.phase
  have hnd : Lookup.discardsIngress arv = false := by
    change (_ || discardsSyn (dgArrival dg net segSpec)) = false
    exact Bool.or_eq_false_iff.mpr ⟨unicast _ _ _ _ _ hb_eq haddr hnet, hdis_f⟩
  have hce' : (if sackUsed cT0 decoded sg (dgCeBit dg) = true then dgCeBit dg else false) = true →
      arv.ce = true := by
    intro hc; change dgCeBit dg = true
    split at hc
    · exact hc
    · exact absurd hc Bool.false_ne_true
  obtain ⟨final, hrun⟩ := TcpLayerTopCloseArriveTotal.arrive_open_general_with_sync_total_spec
    (mem := mem) (laws := laws) cT0 sg bytes
    (runSack cT0 decoded sg (dgCeBit dg)) (runSackLen cT0 decoded sg (dgCeBit dg))
    (if sackUsed cT0 decoded sg (dgCeBit dg) then dgCeBit dg else false)
    (open_data_sync_state hopen1) hwf1 (rows1.cold_mask_sound _ _ curSlot) (by omega) (by omega)
  obtain ⟨ends, hends, -, -, -⟩ := TcpLayerTopHandshakeRowSpecs.ends_of_spec net
    decoded.fields.source_port decoded.fields.destination_port
  have hrow_arr := TcpLayerTopDataGeneralRowWith.arrive_row_with_open_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    cT0 cT0 after1.key decoded sg bytes net decoded.fields.source_port decoded.fields.destination_port
    (dgCeBit dg) now1 ends hrowTick1 (open_data_open_with_state hopen1) hends
  have hroute := TcpLayerTopCloseArriveSyncSpec.arrive_open_with_reduce_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    cT0 decoded sg bytes ends (dgCeBit dg) now1
    (TcpLayerTopCloseArriveSpec.reopenTwScope_false_of_state cT0 sg (open_data_state_ne hopen1).2.1)
    (Or.inr hfin_u8)
    (open_data_state_ne hopen1).2.2.2.1
  dsimp only at hroute
  have harr : arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst cT0 after1.key decoded sg bytes net
      decoded.fields.source_port decoded.fields.destination_port (dgCeBit dg) now1 =
        ok (arrive.Reply.None, final) := by
    rw [hrow_arr, hroute]; exact hrun
  have outcome := TcpLayerTopDataGeneralClassifyRun.classify_general_with config.receive_bytes key
    (netSwap (TcpSegmentRfc.netOf net)) (bufLaw laws) (runsLaw laws) env now1.val (tcpOcts bytes.val)
    arv hsr (congrArg UScalar.val hnow1).symm hrecv hdisc hce' hrun
  have finish : ∀ (afterF : Tcp M Bf Rn Rw Ow) (es' : List (CallsEv Msg)),
      Tcp.take_general mem start net bytes sy (dgCeBit dg) now = ok (.Row i, afterF) →
      TcpTopRel mem laws config key afterF (L1 ++ es') (h ++ [.below b]) →
      (tcpHostForm config.receive_bytes key).At now1.val es' →
      OnTime (tcpHostForm config.receive_bytes key) L1 es' now1.val now1.val →
      ArriveObl mem laws config key s l h now b := by
    intro afterF es' htake hrelF hatF honF
    refine ⟨.Done, afterF, publicRun _ _ htake, trivial,
      Or.inl ⟨events ++ es', ?_, ?_, ?_, (fun h => by cases h), (fun _ h => by cases h)⟩⟩
    · exact (by simpa only [L1, List.append_assoc] using hrelF :
        TcpTopRel mem laws config key afterF (l ++ (events ++ es')) (h ++ [.below b]))
    · intro ev hev te hte
      rcases List.mem_append.mp hev with hm | hm
      · exact (at1 ev hm te hte).trans hnow1_t
      · exact (hatF ev hm te hte).trans hnow1_t
    · intro hrec
      rw [← hnow1_t] at hrec ⊢
      simpa only [L1, List.append_assoc] using honF (on1 hrec)
  have hrep_after : (cT0.reports.pending || after1.reports_owed) = after1.reports_owed := by
    cases hro : after1.reports_owed with
    | true => exact Bool.or_true _
    | false => rw [rel1.host_queue.reports_owed_sound hro i cT0 curSlot]; rfl
  cases outcome with
  | reset hnone hrecvR hseq hrst =>
    have hrst' : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = true := by rw [← hfl]; exact hrst
    obtain ⟨-, hres⟩ := TcpLayerTopDataGeneralOpenBranch.aogw_rst
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      cT0 sg bytes _ _ _ _ final hrun hrst'
    have hns : cT0.incarnation.state ≠ conn.State.SynReceived := (open_data_state_ne hopen1).2.2.2.1
    obtain ⟨pos, hpos, c', hres', hat, -, -⟩ := TcpLayerTopCloseArriveSyncSpec.arrive_reset_sync_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      cT0 sg.seq hns env.next_lim env.wnd_le
    rw [hres] at hres'; obtain rfl := Result.ok_injective hres'
    have hsq : sg.seq.val < 4294967296 := by have := sg.seq.hBounds; simpa using this
    have hseq' : sg.seq.val = cT0.recv.next.val % 4294967296 := by
      have e : segSpec.header.seq = TcpLayerTopDataGeneralRx.rxRcvNxt cT0 := hseq
      rw [hsr.seq, TcpLayerTopDataGeneralRx.rxRcvNxt, TcpLayerArrive.ofNat32_eq,
        Nat.mod_eq_of_lt hsq] at e
      exact e
    have hpos_v : pos.val = cT0.recv.next.val := by
      have hlimv : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
      obtain ⟨p, hp, hpv⟩ := TcpLayerAcceptable.ok_of_spec
        (TcpLayerAcceptable.lift_seq_spec cT0.recv.next sg.seq (by have := env.next_lim; omega))
      rw [hpos] at hp; obtain rfl := TcpLayerArrive.ok_inj hp
      rw [hpv]; exact (TcpLayerAcceptable.at_next _ _ env.next_lo hsq).mpr hseq'
    obtain ⟨cm, hc', hdef0, hsound⟩ := hat (UScalar.eq_of_val_eq hpos_v)
    subst hc'
    obtain ⟨rows_final, htake, hcount, hrowF, hotherF⟩ :=
      take_general_open_after_kept_tick_closed mem laws start net bytes sy (dgCeBit dg) now now1
        hdec hseg hign_seg hfind0 hclk0 htick0 curSlot hopen1 harr rfl
    let xR : Rx := TcpLayerTopDataGeneralRx.openRx cT0 now1.val (tcpOcts bytes.val) arv .reset false
      rs.queued none
    have hb : tcpReading.below (downs h) (.record b) =
        .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (xR.input m)) := by
      rw [hb_eq]
      exact below_of_dgArrival h proto dg haddr hnet hbytes rfl rfl hrem_a.symm hloc_a.symm
    have hchallenge := TcpLayerTopHandshakeSynRecvArmOtherRx.challengeArrivalOk_openRx
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      cT0 (tcpOcts bytes.val) arv .reset false rs.queued false
      (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig inc.agreed (entries inc.log)
      hmatch.settings_reads.2.1 hmatch.settings_reads.2.2
      (challengeCountOk L1 _ cT0 inc hmatch) (fun ht => absurd ht Bool.false_ne_true)
    rw [hnow1] at hchallenge
    have hwf := rows1.slot_wf i cT0 curSlot
    have hnr : cT0.reset = conn.Reset.None := rows1.live_no_reset i cT0 curSlot (open_data_state_ne hopen1).1
    let afterR : Tcp M Bf Rn Rw Ow := { after1 with
      rows := rows_final
      reports_owed := true || after1.reports_owed }
    have H := TcpLayerTopDataArriveRst.arrive_reset_step_rel (x := xR) (m := m) (s' := afterR)
      (now := now1) (b := b) (rep := .aborted) (crep := .Aborted)
      rel1 reads1 rows1 nb1 due1 curSlot h4t1 (open_data_state_ne hopen1).2.1
      (by rw [env.phase]; intro h0; cases h0) hcs_eq hmatch rfl hL1.symm hb ⟨hloc_port, hrem_port, hloc_a.symm⟩
      (fun hr => absurd hr (by simp [xR, arv, dgArrival, TcpLayerTopDataGeneralRx.openRx]))
      ⟨hnd, rfl, (TcpLayerTopHandshakeArriveDispatch.mem_held_tcbs_iff reads1 rows1 inc.pair).mpr
        ⟨i, cT0, curSlot, h4t1, hpair_eq⟩⟩
      hchallenge
      (fun net' hnet' => by rw [hnet_pair] at hnet'; obtain rfl := Option.some.inj hnet'; exact hrecvR)
      (by rw [hclk1]; exact (Nat.max_self _).symm)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl hcount hotherF hrowF
      rfl rfl (by show TcpLayerTopCloseSpec.resetOwes cT0.reset = false; rw [hnr]; rfl) rfl
      (fun hadv => rel1.host_queue.advice_owed_sound hadv i cT0 curSlot)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hwf.2.2.2.2.2.2.2.2.2.1 rfl (Or.inl ⟨rfl, rfl⟩)
      (by unfold resetReport; rw [env.phase]; rfl) rfl rfl rfl
      (TcpLayerTopCloseHelpers.ringWf_clear hwf.1) (TcpLayerTopCloseHelpers.ringWf_clear hwf.2.1)
      rfl rfl rfl rfl rfl rfl hdef0 hsound
      (by change cT0.now.val ≤ after1.clock.val; rw [hnow1, hclk1])
    obtain ⟨hR1, hAt, hOT⟩ := H
    rw [hL1] at hR1 hAt hOT
    exact finish afterR _ htake hR1 hAt hOT
  | nonProc act ceHon throttled _ hact hrecvN hrowN hece hreply hthrottle =>
    have hne : act ≠ .process := by rcases hact with rfl | rfl <;> decide
    obtain ⟨ak, ow, ch, ece, cm, rfl⟩ : ∃ ak ow ch ece cm,
        final = TcpLayerTopDataGeneralClassify.owing cT0 ak ow ch ece cm := ⟨_, _, _, _, _, hrowN.eq⟩
    obtain ⟨rows_final, htake, hcount, hrowF, hotherF⟩ :=
      take_general_open_after_kept_tick_row mem laws start net bytes sy (dgCeBit dg) now now1
        hdec hseg hign_seg hfind0 hclk0 htick0 curSlot hopen1 harr
        ⟨(open_data_state_ne hopen1).1, (open_data_state_ne hopen1).2.2.1⟩
    let xN : Rx := TcpLayerTopDataGeneralRx.openRxWithThrottle cT0 now1.val (tcpOcts bytes.val) arv
      act ceHon rs.queued none throttled
    have hb : tcpReading.below (downs h) (.record b) =
        .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (xN.input m)) := by
      rw [hb_eq]
      exact below_of_dgArrival h proto dg haddr hnet hbytes rfl rfl hrem_a.symm hloc_a.symm
    have hchallenge := TcpLayerTopHandshakeSynRecvArmOtherRx.challengeArrivalOk_openRx
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      cT0 (tcpOcts bytes.val) arv act ceHon rs.queued throttled
      (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig inc.agreed (entries inc.log)
      hmatch.settings_reads.2.1 hmatch.settings_reads.2.2
      (challengeCountOk L1 _ cT0 inc hmatch) (fun ht => (hthrottle ht).2.2)
    rw [hnow1] at hchallenge
    have hon_of : cT0.agreed.stamps = conn.Stamps.On →
        TcpLayerTopDataGeneralRx.rxTsOn cT0 = true := by
      intro hst; show (match cT0.agreed.stamps with | .On => true | .Off => false) = true; rw [hst]
    have hnss : cT0.state ≠ .SynSent := (open_data_state_ne hopen1).2.2.2.2
    have hts' : (TcpLayerTopDataGeneralClassify.owing cT0 ak ow ch ece cm).agreed.stamps =
        conn.Stamps.On →
        ∀ tc, tsState inc.agreed (inc.proto ++ [.received xN]) = some tc →
          tc.st.tsRecent = UInt32.ofNat
            (TcpLayerTopDataGeneralClassify.owing cT0 ak ow ch ece cm).ts_recent.val ∧
          tc.st.lastAckSent = UInt32.ofNat
            (TcpLayerTopDataGeneralClassify.owing cT0 ak ow ch ece cm).last_ack_sent.val ∧
          tc.lastRecordMs =
            (TcpLayerTopDataGeneralClassify.owing cT0 ak ow ch ece cm).recv_cold.ts_recent_at.val ∧
          (tc.st.tsRecentValid = false →
            TcpProtoSpec.tsIdleLimitMs <
              (TcpLayerTopDataGeneralClassify.owing cT0 ak ow ch ece cm).now.val -
              (TcpLayerTopDataGeneralClassify.owing cT0 ak ow ch ece cm).recv_cold.ts_recent_at.val) ∧
          (TcpLayerTopDataGeneralClassify.owing cT0 ak ow ch ece cm).last_ack_sent.val ≤
            (TcpLayerTopDataGeneralClassify.owing cT0 ak ow ch ece cm).recv.next.val ∧
          (TcpLayerTopDataGeneralClassify.owing cT0 ak ow ch ece cm).recv.edge.val -
            (TcpLayerTopDataGeneralClassify.owing cT0 ak ow ch ece cm).last_ack_sent.val ≤ 1073741824 := by
      intro hst tc htc
      have hT := TcpLayerTopDataGeneralRx.tsState_snoc_open_stay inc.agreed inc.proto cT0
        (TcpLayerTopDataGeneralClassify.owing cT0 ak ow ch ece cm) _
        env.peer_syn env.paws env.ts_now env.ts_some env.ts_sync rfl hne rfl rfl rfl (Nat.le_refl _)
        (hon_of hst) tc htc
      have hts := hmatch.ts_sync h4t1 hst
      obtain ⟨tc0, htc0⟩ := Option.isSome_iff_exists.mp (hts.1 hnss)
      have h6 := hts.2.2.2.2.2.2 tc0 htc0
      exact ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2, h6.2.2.2.2.1, h6.2.2.2.2.2⟩
    have hece' : eceOn (inc.proto ++ [.received xN]) = true ↔
        (TcpLayerTopDataGeneralClassify.owing cT0 ak ow ch ece cm).ecn.ece_owed = true := by
      show eceOn (inc.proto ++ [.received _]) = true ↔ ece = true
      rw [TcpLayerTopCloseArriveOpenFinRfc.eceOn_snoc_received_open]
      simp only [xN, TcpLayerTopDataGeneralRx.openRxWithThrottle, TcpLayerTopDataGeneralRx.openRx]
      have hece2 : ece = (cT0.ecn.ece_owed || ceHon) := hece
      have hbeq : (act == .process) = false := by simpa using hne
      cases ceHon with
      | true => simp [hece2]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, hbeq, Bool.and_false]
        rw [hece2, Bool.or_false]
        exact (hmatch.ecn_sync h4t1).2.2.2.1
    let afterN : Tcp M Bf Rn Rw Ow := { after1 with
      rows := rows_final
      reports_owed := (TcpLayerTopDataGeneralClassify.owing cT0 ak ow ch ece cm).reports.pending ||
        after1.reports_owed }
    have H := TcpLayerTopDataArriveRfcCore.arrive_nonProcess_step_rel (x := xN) (m := m)
      (s' := afterN) (now := now1) (b := b)
      rel1 reads1 rows1 nb1 due1 curSlot h4t1 (open_data_state_ne hopen1).2.1
      (by rw [env.phase]; intro h0; cases h0) hcs_eq hmatch hact.symm (hnc xN rfl)
      (fun rs' hrs' => by rw [env.rcv] at hrs'; obtain rfl := Option.some.inj hrs'; rfl)
      hL1.symm hb ⟨hloc_port, hrem_port, hloc_a.symm⟩
      (fun hr => absurd hr (by simp [xN, arv, dgArrival, TcpLayerTopDataGeneralRx.openRxWithThrottle,
        TcpLayerTopDataGeneralRx.openRx]))
      ⟨hnd, rfl, (TcpLayerTopHandshakeArriveDispatch.mem_held_tcbs_iff reads1 rows1 inc.pair).mpr
        ⟨i, cT0, curSlot, h4t1, hpair_eq⟩⟩
      hchallenge
      (fun net' hnet' => by rw [hnet_pair] at hnet'; obtain rfl := Option.some.inj hnet'; exact hrecvN)
      (by rw [hclk1]; exact (Nat.max_self _).symm)
      rfl rfl rfl rfl rfl hrep_after rfl rfl rfl hcount hotherF hrowF
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl
      hrowN.challenge_le (by change cT0.now.val ≤ after1.clock.val; rw [hnow1, hclk1])
      (Nat.le_refl _) hrowN.deferred hrowN.cold hrowN.owes_mono
      hrowN.ack_mono (fun h0 => Or.inl (hreply h0).1) (fun h0 => (hreply h0).2) hts' hece'
    obtain ⟨hR1, hAt, hOT⟩ := H
    rw [hL1] at hAt hOT
    exact finish afterN _ htake hR1 hAt hOT
  | ackStage hverd hflags hact hstep _ hchecks =>
    obtain ⟨ack, step, c2, hgo, hlift, hlo, hhi, -, hgo_reply⟩ := hstep
    have hstepGo : step = .Go :=
      open_data_ack_always_go (c := cT0) hopen1 hwf1 (rows1.cold_mask_sound _ _ curSlot)
        hlift ⟨hlo, hhi⟩ hgo
    subst hstepGo
    obtain ⟨o', back', erow', emut'⟩ := laws.rows.1 after1.rows i
    have hcurSlot := curSlot
    obtain ⟨-, -, -, hr1⟩ := hcurSlot
    rw [hr1] at erow'; obtain rfl := TcpLayerArrive.ok_inj erow'
    obtain ⟨ecount', eread'⟩ := laws.rows.2.1 after1.rows i cT0 back' emut' final
    let s' : Tcp M Bf Rn Rw Ow := { after1 with
      rows := back' (some final)
      reports_owed := final.reports.pending || after1.reports_owed }
    have hrep' : s'.reports_owed = (after1.reports_owed || cT0.reports.pending || final.reports.pending) := by
      change (final.reports.pending || after1.reports_owed) =
        (after1.reports_owed || cT0.reports.pending || final.reports.pending)
      cases hp : cT0.reports.pending with
      | false =>
        cases final.reports.pending <;> cases after1.reports_owed <;> rfl
      | true =>
        cases hro : after1.reports_owed with
        | true => cases final.reports.pending <;> rfl
        | false =>
          have := rel1.host_queue.reports_owed_sound hro i cT0 curSlot
          rw [hp] at this; cases this
    have hclk' : s'.clock.val = (tcpHostForm config.receive_bytes key).clock L1 now1 := by
      rw [hL1]; exact congrArg UScalar.val hclk1
    have hother' : ∀ j, j ≠ i → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row after1.rows j := by
      intro j hj
      change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back' (some final)) j = _
      rw [eread']; simp only [hj, ↓reduceIte]
    have hat' : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows i = ok (some final) := by
      change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back' (some final)) i = _
      rw [eread']; simp
    let go : PeerFinGoStep := peerFinGoStep_of_inputs peerFinGoInputs
    obtain ⟨ceHon, q, samp, rest, inc', urg, hout⟩ :=
      go (m := m) rel1 reads1 rows1 nb1 due1 curSlot
        hopen1 hcs_eq hmatch env hco hnow0 hrecv hdec hseg rfl hrep hdisc hnc hnet_pair hloc_a.symm
        hloc_port hrem_port (fun hr => absurd hr (by simp [arv, dgArrival]))
        hverd.1 hverd.2 hflags.1 hflags.2.1 hflags.2.2 hfin_arv hchecks hnd hact
        hgo hrun hclk' rfl rfl rfl rfl rfl hrep' rfl rfl rfl ecount' hother' hat'
    have hb : tcpReading.below (downs h) (.record b) =
        .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address
          ((TcpLayerTopDataGeneralRx.openRx cT0 cT0.now.val (tcpOcts bytes.val) arv .process
            ceHon q samp).input m)) := by
      rw [hb_eq]
      exact below_of_dgArrival h proto dg haddr hnet hbytes rfl rfl hrem_a.symm hloc_a.symm
    obtain ⟨relS', atS', onS'⟩ := TcpLayerTopDataGeneralGo.arrive_process_step_rel_of_out rel1 reads1
      rows1 nb1 due1 curSlot h4t1 hcs_eq hmatch hb hout
      (by rw [hclk1]; exact (Nat.max_self _).symm) rfl rfl rfl rfl rfl hrep'
      rfl rfl rfl ecount' hother' hat'
    obtain ⟨rows_final, htake, hcount, hrowF, hotherF⟩ :=
      take_general_open_after_kept_tick_row mem laws start net bytes sy (dgCeBit dg) now now1
        hdec hseg hign_seg hfind0 hclk0 htick0 curSlot hopen1 harr ⟨hout.not_closed, hout.not_listen⟩
    let afterP : Tcp M Bf Rn Rw Ow := { after1 with
      rows := rows_final
      reports_owed := final.reports.pending || after1.reports_owed }
    have hobs' : TcpObsEq mem afterP s' := by
      refine ⟨rfl, hcount.trans ecount'.symm, fun j => ?_⟩
      by_cases hj : j = i
      · subst hj; rw [hrowF, hat']
      · rw [hotherF j hj, hother' j hj]
    let esP : List (CallsEv Msg) := procEv (slotRecordId i cT0) inc.pair
      (TcpLayerTopDataGeneralRx.openRx cT0 cT0.now.val (tcpOcts bytes.val) arv .process ceHon q samp) m ::
      rest
    have relA : TcpTopRel mem laws config key afterP (L1 ++ esP) (h ++ [.below b]) :=
      tcpTopRel_of_obsEq hobs' relS'
    rw [hL1] at atS' onS'
    exact finish afterP esP htake relA atS' onS'

/-- Direct discharge of `peerFinDue` (verbatim type of
`TcpLayerTopAssemblyDischarges.tcp_meets_rfc_discharged`'s `peerFinDue`) by
plugging `peerFinKept_of_inputs` into `peerFinDue_of_arms`. -/
theorem peerFinDue_of_inputs
    (total : PrepareTotal mem laws config key)
    (challengeCountOk : ∀ (L : List (CallsEv Msg)) (nm : Nat) (row : conn.Conn Bf Rn) (inc : Inc Msg),
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm row inc →
      row.incarnation.challenge.count.val ≤ TcpLayerTopDataRfcRx.challengeCountSince
        (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log)
        row.incarnation.challenge.window_ms.val)
    (peerFinGoInputs : TcpLayerTopCloseArrivePeerFin.PeerFinGoInputs)
    (unaIssCrossingOffers : ∀ {s : Tcp M Bf Rn Rw Ow} (now : U64) (row : conn.Conn Bf Rn)
      (L : List (CallsEv Msg)) (nm : Nat) (inc : Inc Msg),
      (row.state = .Closing ∨ row.state = .FinWait1) →
      row.send.una = row.send.iss →
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm
        { row with now := arrivalClock s now } inc →
      TcpLayerTopDataGeneralEnvTrace.CrossingOffers
        { row with now := arrivalClock s now } inc.agreed inc.proto)
    (timerTickRecordInputs : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      {cs : Nat → List (Inc Msg)} (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      SlotSome mem s i row →
      TickRecordInputs laws config key cs i row (effNow s now))
    (timerTickDeferredReceipt : TickDeferredReceipt laws config key)
    (deferredControl : PeerFinDeferredControl mem laws config key) :
    ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopRel mem laws config key s l h → IsPhase3Arrival mem s b →
      ∀ i row,
        SelectedCloseArrival mem laws config key s l b i row true →
        IsOpenDataState row.state →
        (row.timers.wake ≤ arrivalClock s now ∧ row.timers.wake < seq.FAR) →
        ArriveObl mem laws config key s l h now b :=
  TcpLayerTopCloseArrivePeerFinDue.peerFinDue_of_arms total timerTickRecordInputs
    timerTickDeferredReceipt deferredControl
    (peerFinKept_of_inputs challengeCountOk peerFinGoInputs unaIssCrossingOffers)

end PeerFinKept

/-! ## Section 3: `lastAckFinAckedLog` discharge (due and quiet `LAST-ACK`) -/

section LastAckClosed

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **Unconditional `FinAckedLog` from `FinAckedRun` (no `quiet` hypothesis)**:
proves the endpoint-log witness of a `LAST-ACK` arrival that acknowledges our
FIN without requiring `¬ (row.timers.wake ≤ arrivalClock s now ∧ ...)`, using
`lastAck_close_row_fin_acked` directly for `final.state = .Closed` and
`TcpLayerTopCloseArriveLastAckFinLog.finAckedLog_of_recvOk` for the log. -/
theorem lastAck_finAckedLog_of_run
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl) (i : Usize) (row : conn.Conn Bf Rn) (hasFin : Bool)
    (rel : TcpTopRel mem laws config key s l h)
    (selected : SelectedCloseArrival mem laws config key s l b i row hasFin)
    (state : row.state = .LastAck)
    (cs : Nat → List (Inc Msg)) (inc : Inc Msg)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hact : ActiveRowInc mem laws s cs l i row inc)
    (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8)
    (decoded : fictionet_proto_tcp.segment.Decoded)
    (sg : arrive.Seg)
    (segSpec : TcpProtoSpec.Segment)
    (harrival : DecodedArrival b dg src dst net bytes decoded sg)
    (hrecv : Received (netSwap (TcpSegmentRfc.netOf net)) (tcpOcts bytes.val) (.accept segSpec))
    (hrun_fin : FinAckedRun mem row decoded sg bytes (dgCeBit dg) (arrivalClock s now)) :
    ∃ (x : Rx) (rsE : List (Entry Msg)),
      x.t = (arrivalClock s now).val ∧
      x.bytes = tcpOcts bytes.val ∧
      x.arrival = dgArrival dg net segSpec ∧
      x.d.action = .process ∧
      FinAckedLog config.receive_bytes key net dst inc x rsE := by
  let now1 : U64 := arrivalClock s now
  have hnow1_eq : now1.val = max now.val s.clock.val := arrivalClock_val s now
  have hclk_le : s.clock.val ≤ now1.val := by omega
  obtain ⟨proto0, dg0, src0, dst0, net0, bytes0, decoded0, sy, hb_eq0, haddr0, hnet0, hbytes0,
    hdec0, hsy, hign, hfind, hslot, _⟩ := selected.target
  obtain ⟨_, _, _, h4do0, _⟩ := decode_received_ok_hdr_facts hdec0
  obtain ⟨sg0, hseg0, -, -, hseg_fl0, -, -, -, -, -⟩ := seg_of_spec decoded0 bytes0 h4do0
  have harrival0 : DecodedArrival b dg0 src0 dst0 net0 bytes0 decoded0 sg0 :=
    ⟨⟨proto0, hb_eq0⟩, haddr0, hnet0, hbytes0, hdec0, hseg0⟩
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ :=
    decodedArrival_unique harrival0 harrival
  obtain ⟨cs0, _, hRows0, _, _⟩ := rel.witness
  have h4t : HasFourTuple row.state := by rw [state]; trivial
  have hrmi := hact.2.2.2
  have hinc_last := hact.2.2.1
  have hinc_mem := List.mem_of_getLast? hinc_last
  have hle : row.now.val ≤ now1.val :=
    Nat.le_trans (rel.clock_inv.row_now_le i row hslot) hclk_le
  have hwf0 := hRows0.slot_wf i row hslot
  obtain ⟨hiss_lo, hiss_una, huna_nxt, hnxt_max, hmax_lim, hflight, -, hmaxw, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hfin_wf, -, -, -⟩ :=
    hwf0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h4t
  have hmax_buf := hRows0.send_max_le_buf i row hslot h4t
  have huna_iss := (hRows0.syn_una_iss_sync i row hslot h4t).2
  have hiss_lt_una : row.send.iss.val < row.send.una.val := by
    rcases Nat.lt_or_eq_of_le hiss_una with hlt | heq
    · exact hlt
    · exfalso
      rcases huna_iss (UScalar.eq_of_val_eq heq.symm) with h1 | h1 | h1 | h1 <;>
        rw [state] at h1 <;> cases h1
  have hiss_lt_max : row.send.iss.val < row.send.max.val := by omega
  obtain ⟨hdp_eq, hsp_eq, hnet_m⟩ := find_for_conn_ends mem s net0 decoded0.fields.source_port
    decoded0.fields.destination_port i row hfind hslot h4t
  have hnet_m_sym : NetMatches net0 row.ends.network := by
    cases h1 : net0 <;> cases h2 : row.ends.network <;> rw [h1, h2] at hnet_m <;>
      unfold NetMatches at hnet_m ⊢ <;> first | exact False.elim hnet_m | exact ⟨hnet_m.2.symm, hnet_m.1.symm⟩
  obtain ⟨_, _, _, haddr_dg, hnet_dg, _, _, hfam⟩ := dg_addresses_ok dg0
  rw [haddr0] at haddr_dg; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective haddr_dg)
  rw [hnet0] at hnet_dg; obtain rfl := Option.some.inj (Result.ok_injective hnet_dg)
  obtain ⟨hrem_a, hloc_a, hnet_pair⟩ := pair_addrs_and_network_of_match hfam hnet_m_sym
  have hpair_eq := hrmi.pair_eq h4t
  rw [hpair_eq] at hrem_a hloc_a hnet_pair
  have hrep : TcpSegmentRfc.Rep decoded0.options segSpec.options :=
    rep_of_decode_received hdec0 hrecv
  obtain ⟨hseg_rel, -, -, -⟩ := segRel_of_take hdec0 hseg0 hrecv hrep
  have hhdr_eq : segSpec.header = parseHeader (tcpOcts bytes0.val) := hrecv.2.2.2.2.2.1
  have hsrcp_s : segSpec.header.srcPort = UInt16.ofNat decoded0.fields.source_port.val := by
    have h0 := TcpLayerCalls.decode_received_rfc_with_options net0 bytes0 _ hdec0
    dsimp only at h0
    obtain ⟨sS, hrecS, hhdrS, _⟩ := h0
    have hsS_hdr : sS.header = parseHeader (tcpOcts bytes0.val) := by
      cases net0 <;> exact hrecS.2.2.2.2.2.1
    rw [hhdr_eq, ← hsS_hdr, hhdrS]
  have hdstp_s : segSpec.header.dstPort = UInt16.ofNat decoded0.fields.destination_port.val := by
    have h0 := TcpLayerCalls.decode_received_rfc_with_options net0 bytes0 _ hdec0
    dsimp only at h0
    obtain ⟨sS, hrecS, hhdrS, _⟩ := h0
    have hsS_hdr : sS.header = parseHeader (tcpOcts bytes0.val) := by
      cases net0 <;> exact hrecS.2.2.2.2.2.1
    rw [hhdr_eq, ← hsS_hdr, hhdrS]
  have hloc_port : segSpec.header.dstPort = inc.pair.localSocket.port := by
    rw [← hpair_eq, hdstp_s]; unfold endsToPair; rw [hdp_eq]
  have hrem_port : segSpec.header.srcPort = inc.pair.remoteSocket.port := by
    rw [← hpair_eq, hsrcp_s]; unfold endsToPair; rw [hsp_eq]
  obtain ⟨net_inc, hnet_inc, _, hev_inc⟩ :=
    (hR.1 (slotRecordId i row) hrmi.in_names).2.2.2.2.2.2.2.2 inc hinc_mem
  rw [hnet_pair] at hnet_inc; obtain rfl := Option.some.inj hnet_inc
  have hph : phase inc.agreed inc.proto = .synchronized := by
    rw [hrmi.phase_eq]; unfold rowPhase; rw [state]
  have hpeer_syn := TcpLayerTopDataGeneralEnv.peerSyn_of_sync _ _ hph
  have hsynack := (hrmi.snd_sync h4t hiss_lt_max).2.2.2.1
  have hest : established inc.agreed inc.proto = true := by
    unfold established; rw [hpeer_syn, hsynack]; simp [hiss_lt_una]
  have hst6 : row.state = .Established ∨ row.state = .FinWait1 ∨ row.state = .FinWait2 ∨
      row.state = .CloseWait ∨ row.state = .Closing ∨ row.state = .LastAck :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr state))))
  have hvu : ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes) key
      (netSwap (TcpSegmentRfc.netOf net0)) 0 inc.agreed inc.proto := hev_inc.2.2.2.2.1
  have hsyns_ne : ourSyns inc.proto ≠ [] :=
    TcpLayerTopDataGeneralEnvTraceSyn.ourSyns_ne_nil_of_synchronized hvu hrmi.not_ended hph
  have hhs_seen : handshakeSeen inc.proto = true := by
    unfold handshakeSeen; rw [hpeer_syn]
    cases h0 : ourSyns inc.proto with
    | nil => exact absurd h0 hsyns_ne
    | cons _ _ => rfl
  have hAg := TcpLayerTopDataGeneralEnvTraceSyn.agreedOk_of_valid hvu
    (by intro h0; rw [h0] at hpeer_syn; simp [peerSyn, rxs] at hpeer_syn)
  have hnss : row.state ≠ .SynSent := by rw [state]; exact conn.State.noConfusion
  obtain ⟨-, hag_rcv, -, hag_ts, -, hag_set⟩ := hrmi.agreed_sync h4t hnss
  have hsettled_ag := TcpLayerTopDataGeneralEnvTraceSyn.agreed_shifts_and_tsOk_of_settled
    hAg hhs_seen (hag_set hest)
  have henv_tr : TcpLayerTopDataGeneralEnv.EnvTrace (bufLaw laws) row inc.agreed inc.proto :=
    { ts_now := hsettled_ag.2.2.trans hag_ts
      lr_le := TcpLayerTopDataGeneralEnvTrace.lr_le_of_slot hR hst6 hinc_last hrmi
      in_window := TcpLayerTopDataGeneralEnvTrace.in_window_of_slot hst6 hrmi
      eff_wnd := TcpLayerTopDataGeneralEnvTrace.eff_wnd_of_slot hst6 hrmi
      rcv_shift := hsettled_ag.1.trans hag_rcv
      iss_lt_max := hiss_lt_max }
  obtain ⟨ackState, env⟩ := TcpLayerTopDataGeneralEnv.openEnv_of_slot hRows0 hslot hst6 hrmi henv_tr
  let row0 : conn.Conn Bf Rn := { row with now := now1 }
  have env0 : OpenEnv (bufLaw laws) (runsLaw laws) row0 inc.agreed inc.proto ackState :=
    openEnv_now env hle
  have hrmi0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row0 inc :=
    TcpLayerTopTimersTickRfc.rmi_now_bump hrmi hle
  -- Unpack `FinAckedRun` and get `final.state = .Closed` without requiring `quiet`
  obtain ⟨hrst, hmissing, hchecks, hsyn, hack_flag, ack, reply, final, hlift, hin, hfin, hrun⟩ :=
    hrun_fin
  have hreset := hRows0.live_no_reset i row hslot (by rw [state]; exact conn.State.noConfusion)
  have hwf_now : TcpLayerTopCloseFrame.SlotWf laws config cs0 l i row0 :=
    TcpLayerTopCloseFrame.slotWf_now laws config hwf0 rfl hle
  have inactive0 : row0.state ≠ .SynReceived := by rw [state]; exact conn.State.noConfusion
  have hunsent0 := TcpLayerArrive.syn_ack_unsent_false
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row0 (.inl inactive0)
  obtain ⟨step, ackRow, hack, hstop, -⟩ := TcpLayerTopDataGeneralOpenBranch.aogw_ack
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row0 sg0 bytes0 _ _ _ reply final row0 hrun hrst hunsent0 hmissing hchecks
    ⟨hsyn, rfl⟩ hack_flag
  obtain ⟨hdrop, -, -, hclose0⟩ := TcpLayerTopCloseArriveLastAckRow.lastAck_close_row_fin_acked
    laws config hwf_now env0 state hreset (now1 := now1) (le_refl _) hack hlift hin hfin
  have hnotgo : step ≠ .Go := by rw [hdrop]; exact arrive.Step.noConfusion
  obtain ⟨-, hframe⟩ := hstop hnotgo
  have hfinal_closed : final.state = .Closed := by
    rw [hframe]; exact hclose0.state
  let bts : Bytes := tcpOcts bytes0.val
  let arv : Arrival := dgArrival dg0 net0 segSpec
  have hfl_s : segSpec.header.flags = TcpProtoSpec.Flags.ofNat sg0.flags.val := hseg_rel.flags
  have hign_seg : syn_ignored sg0.flags sy net0 = ok false := by rw [hseg_fl0]; exact hign
  obtain ⟨hdis_f, hsyn_lg⟩ := syn_ignored_false_facts hsy hign_seg hfl_s
  have hdisc : (discardsSyn arv ||
      (arv.segment.header.flags.syn && (netSwap (TcpSegmentRfc.netOf net0)).localGroup)) = false := by
    change (discardsSyn arv ||
      (segSpec.header.flags.syn && (TcpLayerTopCloseArriveUntaken.netSwap (TcpSegmentRfc.netOf net0)).localGroup)) = false
    rw [hdis_f, hsyn_lg]; rfl
  have hce' : (if sackUsed row decoded0 sg0 (dgCeBit dg0) = true then dgCeBit dg0 else false) = true →
      arv.ce = true := by
    intro hc; change dgCeBit dg0 = true
    split at hc
    · exact hc
    · exact absurd hc Bool.false_ne_true
  obtain ⟨⟨_, hv2⟩, ⟨hrst_a, hsyn_a, hack_a⟩, hact_ok⟩ :=
    TcpLayerTopCloseArriveLastAckFinish.lastAck_closed_action
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      config.receive_bytes key (netSwap (TcpSegmentRfc.netOf net0))
      (bufLaw laws) (runsLaw laws) env0 bts arv hseg_rel hrecv hdisc hce'
      state hfinal_closed hrst hrun
  let x : Rx := openRx row0 row0.now.val bts arv .process (arv.ce && ecnOn row0) [] none
  have hrq : ReceiveQueueOk inc.agreed inc.proto x := by
    unfold ReceiveQueueOk; split
    · rfl
    · intro y hy; cases hy
  have hrecvx : RecvOk (netSwap (TcpSegmentRfc.netOf net0))
      (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x :=
    TcpLayerTopDataGeneralGoTextRecv.recvOk_go config.receive_bytes key
      (netSwap (TcpSegmentRfc.netOf net0)) env0 row0.now.val bts arv
      hrecv rfl hdisc hv2 hrst_a hsyn_a hack_a arv.ce (fun h0 => h0) (fun h0 _ => h0)
      (fun h0 => (hrmi0.ecn_sync h4t).2.2.1 h0 env0.peer_syn) [] none (hact_ok _ _ _) hrq (fun _ h0 => by cases h0)
  have hcyc : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; rfl
  have hlim : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
  obtain ⟨at', hsent, hle_at, hmax_at, hof⟩ :=
    TcpLayerTopCloseArriveFinAckRfc.lastAck_fin_position hrmi state hev_inc hiss_una (by omega)
      hfin_wf hmax_buf
  obtain ⟨at2, hsent2, hlt_at⟩ := hfin
  rw [hsent] at hsent2
  obtain rfl : at' = at2 := by cases hsent2; rfl
  have hadv_ack : row.send.una.val < ack.val := by
    split_ifs at hlt_at with hlt
    · exact hlt
    · omega
  obtain ⟨hst_iss, hst_una, hst_nxt, -⟩ := hrmi.snd_sync h4t hiss_lt_max
  have hiss_some : (sndState inc.agreed inc.proto).iss.isSome = true := by rw [hst_iss]; rfl
  have hlift_v : ack.val = TcpLayerAcceptable.lifted row.send.una.val sg0.ack.val := by
    have spec := TcpLayerAcceptable.lift_seq_spec row.send.una sg0.ack (by omega)
    rw [hlift] at spec
    simpa using spec
  have hx_ack : x.seg.header.ack = UInt32.ofNat sg0.ack.val := hseg_rel.ack
  have hcmp := TcpLayerTopDataGeneralGoAckSeq.lifted_ack_cmp row.send.una.val row.send.max.val
    row.send.max_window.val sg0.ack.val (by omega) (by omega) (by omega) hmaxw sg0.ack.hBounds
    (by rw [← hlift_v]; exact hin.1) (by rw [← hlift_v]; exact hin.2)
  have hnew : acksNew inc.agreed inc.proto x = true := by
    rw [TcpLayerTopCloseArriveOpenFinRfc.acksNew_iff_process_ack inc.agreed inc.proto x rfl hack_a
      hiss_some, hst_una, hst_nxt, hx_ack, hcmp.2.1, hcmp.2.2.2.1, ← hlift_v]
    simp [hadv_ack]
  have hports : ConnectionPortsOk (inc.proto ++ [.received x]) :=
    connectionPortsOk_snoc_rx hR hrmi.in_names hinc_mem ⟨hloc_port, hrem_port⟩
  have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ x.t := by
    intro ev hev te hte
    have h1 := rel.clock_inv.host_time_le ev hev te hte
    show te ≤ now1.val
    omega
  have htime : ∀ y ∈ entries inc.log, y.time ≤ x.t :=
    TcpLayerTopCloseHelpers.entries_time_le_of_host hR hrmi.in_names hinc_mem htimeH
  have hlocal : ({ localAddress := toAddr dst0, ipOptions := [] } : RecvMore).localAddress =
      (netSwap (TcpSegmentRfc.netOf net0)).localAddress :=
    hloc_a.symm.trans (TcpLayerTopRecoverable.network_localAddress hnet_pair).symm
  have hret : x.arrival.returnRoute.isSome → ([] : List (Nat × List UInt8)).any ipOptionUnderstood := by
    intro hrr
    change (dgArrival dg0 net0 segSpec).returnRoute.isSome = true at hrr
    unfold dgArrival at hrr
    cases hrr
  obtain ⟨rsE, hlog⟩ := finAckedLog_of_recvOk config.receive_bytes key net0 dst0
    env0 hrmi0 state hiss_lt_una (Nat.le_trans huna_nxt hnxt_max) hflight hev_inc hrecvx rfl
    hsyn_a hnew hports htime hlocal hret (by simp [ChallengeArrivalOk, x, openRx])
  exact ⟨x, rsE, rfl, rfl, rfl, rfl, hlog⟩

/-- **Due surviving `LAST-ACK` → `CLOSED` with `FinAckedLog` discharged
internally**: same proof as `lastAck_fin_acked_due` with `lastAck_finAckedLog_of_run`
called directly on `(rel1b, hR)` instead of taking an external `log` callback. -/
theorem lastAck_fin_acked_due_closed
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl) (rel : TcpTopRel mem laws config key s l h)
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (selected : SelectedCloseArrival mem laws config key s l b i row hasFin)
    (hlaR : row.state = .LastAck)
    (due : row.timers.wake.val ≤ (arrivalClock s now).val ∧ row.timers.wake.val < seq.FAR.val)
    (tickOut : ∀ (s1 : Tcp M Bf Rn Rw Ow) (L : List (CallsEv Msg)) (closed : Bool)
      (s' : Tcp M Bf Rn Rw Ow),
      TcpTopRel mem laws config key s1 L h → SlotSome mem s1 i row → s1.clock = arrivalClock s now →
      Tcp.tick_row_for_take mem s1 i (arrivalClock s now) = ok (closed, s') →
      TickRowOut mem laws config key s1 L h i row (arrivalClock s now) closed s' ∧
      TickTimed mem laws config key L h (arrivalClock s now) s')
    (kept : ∀ row1, TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row (arrivalClock s now) row1 →
      row1.state = row.state)
    (row1 : conn.Conn Bf Rn)
    (hrun1 : TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row (arrivalClock s now) row1)
    (acked0 : ∀ dg src dst net bytes decoded sg,
      DecodedArrival b dg src dst net bytes decoded sg →
      FinAckedRun mem row1 decoded sg bytes (dgCeBit dg) row1.now) :
    ArriveObl mem laws config key s l h now b := by
  have state : row.state = .Closing ∨ row.state = .LastAck := .inr hlaR
  have hphase3 : IsPhase3Arrival mem s b :=
    ⟨i, row, hasFin, selected.target, .inl (close_state_closing state)⟩
  refine arrive_close_transport now b rel hphase3 fun unicast => ?_
  let now1 : U64 := arrivalClock s now
  let t : Nat := (tcpHostForm config.receive_bytes key).clock l now
  have hnow1_eq : now1.val = max now.val s.clock.val := arrivalClock_val s now
  have hclk_le : s.clock.val ≤ now1.val := by omega
  have hnow1_t : now1.val = t := by
    show now1.val = (tcpHostForm config.receive_bytes key).clock l now
    unfold Machines.Rfc.clock; rw [← rel.clock_inv.clock_eq]; omega
  obtain ⟨proto, dg, src, dst, net, bytes, decoded, sy, hb_eq, haddr, hnet, hbytes, hdec, hsy,
    hign, hfind, hslot, hfin_eq⟩ := selected.target
  obtain ⟨_, _, _, h4do, _⟩ := decode_received_ok_hdr_facts hdec
  obtain ⟨sg, hseg, -, -, hseg_fl, -, -, -, -, -⟩ := seg_of_spec decoded bytes h4do
  have harrival : DecodedArrival b dg src dst net bytes decoded sg :=
    ⟨⟨proto, hb_eq⟩, haddr, hnet, hbytes, hdec, hseg⟩
  have hign_seg : syn_ignored sg.flags sy net = ok false := by rw [hseg_fl]; exact hign
  have hce : ce_of net dg = ok (dgCeBit dg) := ce_of_eq_dgCeBit haddr hnet
  have h4t : HasFourTuple row.state := by rw [hlaR]; trivial
  have hp3 : IsClosingState row.state ∨ (IsOpenDataState row.state ∧ hasFin = true) :=
    Or.inl (close_state_closing state)
  obtain ⟨rows', hsame, htwc⟩ := take_with_ce_phase3_to_general_received mem laws s net bytes sy
    (dgCeBit dg) now hdec hfind hslot hfin_eq hp3
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := now1, rows := rows' }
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
    unfold Machines.Rfc.clock; rw [latestClock]; omega
  have hslot1 : SlotSome mem s1 i row := by
    obtain ⟨n, hcount, hi, hread⟩ := hslot
    exact ⟨n, hsame.1.trans hcount, hi, (hsame.2 i).trans hread⟩
  obtain ⟨closed, s1b, row0, esR, backT, htk, -, hrun0, hs2, hrow0now, -, -, -, -, hslot1b,
      hclosed, -⟩ :=
    TcpLayerTopCloseArriveClosingDue.close_due_tick rel1 hslot1 state now1 rfl due
      (fun closed' s' htk' => (tickOut s1 L closed' s' rel1 hslot1 rfl htk').1)
  have hstate0 : row0.state = row.state := kept row0 hrun0
  have state0 : row0.state = .Closing ∨ row0.state = .LastAck := hstate0 ▸ state
  have hcl0 : closed = false := by
    cases closed with
    | false => rfl
    | true =>
      exfalso; have hc := hclosed.mp rfl; rw [hstate0] at hc; exact (close_state_ne state).1 hc
  subst hcl0
  have htk1 : Tcp.tick_row_for_take mem { s1 with clock := now1 } i now1 = ok (false, s1b) := htk
  obtain ⟨esT, rel1b, atT, ownT, onT⟩ := (tickOut s1 L false s1b rel1 hslot1 rfl htk).2
  let L1 : List (CallsEv Msg) := L ++ esT
  have onT' : OnTime (tcpHostForm config.receive_bytes key) L esT t t := by
    rw [← hnow1_t]; exact onT
  have hs1b_clk : s1b.clock = now1 := by rw [hs2]; rfl
  obtain ⟨csA, -, hRowsA, hNbA, hDueA⟩ := rel1.witness
  have premA : TcpLayerTopCloseArriveClosingTick.TickPremises row :=
    TcpLayerTopTimersTickCloseRow.tick_premises
      (TcpLayerTopTimersTickSlot.slotInv_of_invs rel1.clock_inv rel1.host_queue hRowsA hNbA hDueA
        hslot1) h4t
  have h4t0' : HasFourTuple row0.state := by rcases state0 with h0 | h0 <;> rw [h0] <;> trivial
  obtain ⟨csB, -, hRowsB, hNbB, hDueB⟩ := rel1b.witness
  have prem0 : TcpLayerTopCloseArriveClosingTick.TickPremises row0 :=
    TcpLayerTopTimersTickCloseRow.tick_premises
      (TcpLayerTopTimersTickSlot.slotInv_of_invs rel1b.clock_inv rel1b.host_queue hRowsB hNbB hDueB
        hslot1b) h4t0'
  have hwakeA := hNbA.timers_wake_eq i row hslot1
  have hleA : row.now.val ≤ now1.val :=
    Nat.le_trans (rel.clock_inv.row_now_le i row hslot) hclk_le
  have htickA : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := if now1 > row.now then now1 else row.now } now1 = ok row0 := by
    unfold TickRun at hrun0
    simp only [show ((row.timers.wake.val ≤ now1.val ∧ row.timers.wake.val < seq.FAR.val) ∨
      (now1 = seq.FAR ∧ row.incarnation.tw_at_far = true)) from Or.inl due, ↓reduceIte] at hrun0
    exact hrun0
  have hstepA : ({ row with now := if now1 > row.now then now1 else row.now } : conn.Conn Bf Rn).now.val
      ≤ now1.val := by
    show (if now1 > row.now then now1 else row.now).val ≤ now1.val
    by_cases hgt : now1 > row.now
    · simp only [hgt, ↓reduceIte]; exact Nat.le_refl _
    · simp only [hgt, ↓reduceIte]; exact hleA
  obtain ⟨-, htick⟩ := TcpLayerTopCloseArriveClosingTick.rowTick_after_tick
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    { row with now := if now1 > row.now then now1 else row.now } row0 now1 premA prem0 state hstepA
    hwakeA due htickA hstate0
  have hwfA := TcpLayerTopHandshakeSynRecvEndNextDefs.slotWf_of_rowsInv hRowsA hslot1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, a17, a18, _, _, _, _, _, _,
    _, a26, _⟩ := hwfA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h4t
  have hnsA : ({ row with now := if now1 > row.now then now1 else row.now } : conn.Conn Bf Rn).incarnation.state
      ≠ .SynReceived := by show row.state ≠ _; rw [hlaR]; exact conn.State.noConfusion
  obtain ⟨cT, htc, -, -, -, -, -, -, -, -, -, hendsT, -, -⟩ :=
    TcpLayerTopDataTick.output_tick_spec (bufLaw laws) (runsLaw laws)
      ({ row with now := if now1 > row.now then now1 else row.now } : conn.Conn Bf Rn) now1 hnsA
      hwfA.2.1 hwfA.1 a26.1 a17 a18
  have hcT : cT = row0 := TcpLayerArrive.ok_inj (htc.symm.trans htickA)
  subst cT
  have hends0 : row0.ends = row.ends := hendsT
  have hdet : row1 = row0 := TcpLayerTopCloseArriveClosingDueSurvive.tickRun_det hrun1 hrun0
  subst row1
  obtain ⟨cs, hR, hRows, hNb, hDue⟩ := rel1b.witness
  have h4t0 : HasFourTuple row0.state := h4t0'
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
  obtain ⟨hdp_eq, hsp_eq, hnet_m⟩ := find_for_conn_ends mem s net decoded.fields.source_port
    decoded.fields.destination_port i row hfind hslot h4t
  have hnet_m_sym : NetMatches net row.ends.network := by
    cases h1 : net <;> cases h2 : row.ends.network <;> rw [h1, h2] at hnet_m <;>
      unfold NetMatches at hnet_m ⊢ <;> first | exact False.elim hnet_m | exact ⟨hnet_m.2.symm, hnet_m.1.symm⟩
  obtain ⟨_, _, _, haddr0, hnet0, _, _, hfam⟩ := dg_addresses_ok dg
  rw [haddr] at haddr0; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective haddr0)
  rw [hnet] at hnet0; obtain rfl := Option.some.inj (Result.ok_injective hnet0)
  obtain ⟨hrem_a, hloc_a, hnet_pair⟩ := pair_addrs_and_network_of_match hfam hnet_m_sym
  have hpair_eq : endsToPair row.ends = inc.pair := by rw [← hends0]; exact hmatch.pair_eq h4t0
  rw [hpair_eq] at hrem_a hloc_a hnet_pair
  have hla0 : row0.state = .LastAck := hstate0.trans hlaR
  have hrun_fin : FinAckedRun mem row0 decoded sg bytes (dgCeBit dg) now1 := by
    rw [← hrow0now]; exact acked0 dg src dst net bytes decoded sg harrival
  have hrun_fin_copy := hrun_fin
  obtain ⟨hrst, hmissing, hchecks, hsyn, hack_flag, ack, reply, final, hlift, hin, hfin, hrun⟩ :=
    hrun_fin_copy
  obtain ⟨segSpec, hrec_net, hfl_s, hack_s, hsrcp_s, hdstp_s⟩ :=
    TcpLayerTopCloseArriveClosingLastAck.decode_received_seg_facts hdec hseg
  obtain ⟨hdis_f, -⟩ := syn_ignored_false_facts hsy hign_seg hfl_s
  have hloc_port : segSpec.header.dstPort = inc.pair.localSocket.port := by
    rw [← hpair_eq, hdstp_s]; unfold endsToPair; rw [hdp_eq]
  have hrem_port : segSpec.header.srcPort = inc.pair.remoteSocket.port := by
    rw [← hpair_eq, hsrcp_s]; unfold endsToPair; rw [hsp_eq]
  have hact : ActiveRowInc mem laws s1b cs L1 i row0 inc :=
    ⟨hslot1b, (close_state_ne state0).1, hlast, hmatch⟩
  have hinc_mem := List.mem_of_getLast? hlast
  have harr1b : arrivalClock s1b now1 = now1 := by
    unfold arrivalClock; rw [hs1b_clk]; exact ite_eq_right (Nat.lt_irrefl _)
  have hsel1b : SelectedCloseArrival mem laws config key s1b L1 b i row0 hasFin := by
    obtain ⟨out, -⟩ := tickOut s1 L false s1b rel1 hslot1 rfl htk
    obtain ⟨_, _, _, _, frame1b, _, _, _, _, _⟩ := out
    have hfind_s1 : Tcp.find_for mem s1 net decoded.fields.source_port
        decoded.fields.destination_port = ok (some i) :=
      TcpLayerTopDataTake.find_for_congr mem s s1 net _ _ hsame.1 hsame.2 _ hfind
    have hfind_s1b : Tcp.find_for mem s1b net decoded.fields.source_port
        decoded.fields.destination_port = ok (some i) := by
      refine find_for_congr_match mem net _ _ frame1b.count ?_ hfind_s1
      intro j
      by_cases hj : j = i
      · subst hj
        obtain ⟨-, -, -, hr1b⟩ := hslot1b
        obtain ⟨-, -, -, hr1⟩ := hslot1
        refine Or.inr ⟨row0, row, hr1b, hr1, ?_⟩
        unfold matches_peer
        rw [show row0.incarnation.state = row.incarnation.state from hstate0,
          show row0.incarnation.ends = row.incarnation.ends from hends0]
        cases h : row.incarnation.state <;> simp [h] at hlaR ⊢
      · exact Or.inl (frame1b.other j hj)
    exact ⟨⟨proto, dg, src, dst, net, bytes, decoded, sy, hb_eq, haddr, hnet, hbytes, hdec, hsy,
        hign, hfind_s1b, hslot1b, hfin_eq⟩,
      ⟨cs, inc, hR, hRows, hNb, hDue, hact⟩⟩
  obtain ⟨x, rsE, hxt0, hxb, hxarr, hact_proc, hrsE, htrk, hno1⟩ :=
    lastAck_finAckedLog_of_run now1 b i row0 hasFin rel1b hsel1b hla0 cs inc hR hact
      dg src dst net bytes decoded sg segSpec harrival hrec_net
      (by rw [harr1b]; exact hrun_fin)
  have hxt : x.t = now1.val := hxt0.trans (congrArg UScalar.val harr1b)
  have hxs : x.seg = segSpec := by unfold Rx.seg; rw [hxarr]; rfl
  have hnd : Lookup.discardsIngress x.arrival = false := by
    rw [hxarr]
    change (_ || discardsSyn (dgArrival dg net segSpec)) = false
    exact Bool.or_eq_false_iff.mpr ⟨unicast _ _ _ _ _ hb_eq haddr hnet, hdis_f⟩
  have hwf0 := hRows.slot_wf i row0 hslot1b
  obtain ⟨hiss_lo, hiss_una, huna_nxt, hnxt_max, hmax_lim, hflight, -, hmaxw, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hfin_wf, -, -, -⟩ :=
    hwf0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h4t0
  have hmax_buf := hRows.send_max_le_buf i row0 hslot1b h4t0
  have huna_iss := (hRows.syn_una_iss_sync i row0 hslot1b h4t0).2
  have hcyc : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; rfl
  have hlim : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
  have hiss_lt_una : row0.send.iss.val < row0.send.una.val := by
    rcases Nat.lt_or_eq_of_le hiss_una with hlt | heq
    · exact hlt
    · exfalso
      rcases huna_iss (UScalar.eq_of_val_eq heq.symm) with h1 | h1 | h1 | h1 <;>
        rw [hla0] at h1 <;> cases h1
  have hiss_lt_max : row0.send.iss.val < row0.send.max.val := by omega
  have hph : phase inc.agreed inc.proto = .synchronized := by
    rw [hmatch.phase_eq]; unfold rowPhase; rw [hla0]
  have hpeer := TcpLayerTopDataGeneralEnv.peerSyn_of_sync _ _ hph
  have hsynack := (hmatch.snd_sync h4t0 hiss_lt_max).2.2.2.1
  have hest : established inc.agreed inc.proto = true := by
    unfold established; rw [hpeer, hsynack]; simp [hiss_lt_una]
  have hss := hmatch.state_sync h4t0
  rw [hla0] at hss
  obtain ⟨-, -, hla_log, -⟩ := hss
  have hnss : row0.state ≠ .SynSent := by rw [hla0]; exact conn.State.noConfusion
  obtain ⟨rs, hrs, -, hfinDone, -, hpeerFin, -⟩ := hmatch.rcv_sync h4t0 hnss
  have hdone : rs.finDone = true := by
    rw [hfinDone, ← hpeerFin]
    have hla' := hla_log
    unfold lastAck at hla'
    simp only [Bool.and_eq_true] at hla'
    exact hla'.2
  have hst6 : row0.state = .Established ∨ row0.state = .FinWait1 ∨ row0.state = .FinWait2 ∨
      row0.state = .CloseWait ∨ row0.state = .Closing ∨ row0.state = .LastAck :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hla0))))
  have hco : TcpLayerTopDataGeneralEnvTrace.CrossingOffers row0 inc.agreed inc.proto := by
    intro hne; rw [hest] at hne; cases hne
  obtain ⟨ackState, env⟩ := TcpLayerTopDataGeneralEnv.openEnv_of_slot hRows hslot1b hst6 hmatch
    (TcpLayerTopDataGeneralEnvTrace.envTrace_of_slot_of_crossingOffers hRows hR hslot1b hst6
      hlast hmatch hco)
  obtain ⟨_net0, _hnet0, _hown, hev_inc⟩ :=
    (hR.1 (slotRecordId i row0) hmatch.in_names).2.2.2.2.2.2.2.2 inc hinc_mem
  have hack_x : x.seg.header.flags.ack = true := by rw [hxs, hfl_s]; exact hack_flag
  have hlift_v : ack.val = TcpLayerAcceptable.lifted row0.send.una.val sg.ack.val := by
    have spec := TcpLayerAcceptable.lift_seq_spec row0.send.una sg.ack (by omega)
    rw [hlift] at spec
    simpa using spec
  obtain ⟨hiss1, hend1, hnrst1, hpab1, hla1, hfa1, htw1⟩ :=
    TcpLayerTopCloseArriveFinAckRfc.lastAck_rfc_after hmatch hla0 hev_inc hiss_una (by omega) hflight
      hfin_wf hmax_buf huna_iss x sg.ack.val ack.val row0.send.max_window.val hact_proc hack_x
      (by rw [hxs, hack_s]) sg.ack.hBounds (by omega) hlift_v hin hmaxw hfin
  have hws1 := TcpLayerTopDataGeneralGoSyns.syns_agree_append_quiet inc.proto [.received x]
    (by
      intro e he; rw [List.mem_singleton] at he; subst he
      refine ⟨rfl, fun r hr => ?_⟩; cases hr; rw [hxs, hfl_s]; exact hsyn)
    (hRows.all_syns_ws (slotRecordId i row0) hmatch.in_names inc hinc_mem)
  have hreset0 := hRows.live_no_reset i row0 hslot1b (by rw [hla0]; exact conn.State.noConfusion)
  have inactive0 : row0.state ≠ .SynReceived := by rw [hla0]; exact conn.State.noConfusion
  have hunsent0 := TcpLayerArrive.syn_ack_unsent_false
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row0 (.inl inactive0)
  have hrow0_eta : ({ row0 with now := now1 } : conn.Conn Bf Rn) = row0 := by rw [← hrow0now]
  rw [hrow0_eta] at hrun hchecks
  obtain ⟨step, ackRow, hack, hstop, -⟩ := TcpLayerTopDataGeneralOpenBranch.aogw_ack
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row0 sg bytes _ _ _ reply final row0 hrun hrst hunsent0 hmissing hchecks
    ⟨hsyn, rfl⟩ hack_flag
  obtain ⟨hdrop, -, -, hclose0⟩ := TcpLayerTopCloseArriveLastAckRow.lastAck_close_row_fin_acked
    laws config hwf0 env hla0 hreset0 (now1 := now1) (by rw [hrow0now]) hack hlift hin hfin
  have hnotgo : step ≠ .Go := by rw [hdrop]; exact arrive.Step.noConfusion
  obtain ⟨hreply, hframe⟩ := hstop hnotgo
  have hnone : reply = .None := by
    simpa only [hdrop, TcpLayerTopDataGeneralOpenBranch.stepReply] using hreply
  subst hnone
  have hclose : TcpLayerTopCloseArriveLastAckBurst.LastAckCloseRel laws config i row0 final now1 := by
    rw [hframe]; exact hclose0
  obtain ⟨ends, hends, -, -, -⟩ := TcpLayerTopHandshakeRowSpecs.ends_of_spec net
    decoded.fields.source_port decoded.fields.destination_port
  have hrow := TcpLayerTopDataGeneralRowWith.arrive_row_with_open_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row0 row0 s.key decoded sg bytes net decoded.fields.source_port decoded.fields.destination_port
    (dgCeBit dg) now1 ends htick (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hla0)))))) hends
  have hroute := TcpLayerTopCloseArriveSyncSpec.arrive_open_with_reduce_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row0 decoded sg bytes ends (dgCeBit dg) now1
    (TcpLayerTopCloseArriveSpec.reopenTwScope_false_of_state row0 sg (close_state_ne state0).2.1)
    (Or.inl (close_state_ne state0).2.2.1)
    (by change row0.state ≠ .SynReceived; rw [hla0]; exact conn.State.noConfusion)
  dsimp only at hroute
  have harr : arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row0 s1b.key decoded sg bytes net
      decoded.fields.source_port decoded.fields.destination_port (dgCeBit dg) now1 =
        ok (.None, final) := by
    have hkey : s1b.key = s.key := by rw [hs2]; rfl
    rw [hkey, hrow, hroute]; exact hrun
  have hclk1 : Tcp.step_clock mem s1 now1 = ok (now1, { s1 with clock := now1 }) := by
    unfold Tcp.step_clock
    have hng : ¬ (now1 > s1.clock) := Nat.lt_irrefl _
    simp only [hng, ↓reduceIte]; rfl
  have hfind1 : Tcp.find_for mem { s1 with clock := now1 } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i) :=
    TcpLayerTopDataTake.find_for_congr mem s { s1 with clock := now1 } net _ _ hsame.1 hsame.2 _ hfind
  have harrive_of : ∀ (after : Tcp M Bf Rn Rw Ow),
      Tcp.take_general mem s1 net bytes sy (dgCeBit dg) now1 = ok (.Row i, after) →
      (tcpTakes mem).arrive s now b = ok (.Done, after) := by
    intro after htake
    rw [hb_eq]
    exact takes_arrive_of_take_with_ce mem s after now proto dg haddr hnet hbytes hsy hce
      (htwc.trans htake) (unicast _ _ _ _ _ hb_eq haddr hnet)
  obtain ⟨rows_final, htake, hcount, hrowF, hotherF⟩ := take_general_closing_after_tick mem laws
    s1 net bytes sy (dgCeBit dg) now1 now1 hdec hseg hign_seg hfind1 hclk1 htk1 hslot1b state0 harr
    (Or.inl hclose.state)
  have hcLnow : (tcpHostForm config.receive_bytes key).clock L now = t := by
    have latestClock : (tcpHostForm config.receive_bytes key).latest L = t :=
      TcpLayerTopDataKept.latest_snoc_at
        (TcpLayerTopDataKept.latest_le_clock (receiveBytes := config.receive_bytes) (key := key) l now) rfl
    have hle_t : now.val ≤ t := by
      show now.val ≤ (tcpHostForm config.receive_bytes key).clock l now
      unfold Machines.Rfc.clock; omega
    unfold Machines.Rfc.clock; rw [latestClock]; omega
  have hcL1now : (tcpHostForm config.receive_bytes key).clock L1 now = t := by
    have hat : (tcpHostForm config.receive_bytes key).At
        ((tcpHostForm config.receive_bytes key).clock L now) esT := by
      rw [hcLnow, ← hnow1_t]; exact atT
    show (tcpHostForm config.receive_bytes key).clock (L ++ esT) now = t
    rw [clock_append_at hat, hcLnow]
  obtain ⟨es, hrel', hat, htime⟩ := TcpLayerTopCloseArriveLastAckFinish.lastAck_close_step mem laws
    config key now b rel1b
    hR hRows hNb hDue hact hcs_eq hla0 (by rw [hs1b_clk]) (by rw [hcL1now]; exact hnow1_t)
    hb_eq haddr hnet hbytes
    hrem_a.symm hloc_a.symm hloc_port hrem_port hnet_pair hcount hrowF hotherF
    hxt hxb hxarr hact_proc hnd hrs hdone hiss1 hend1 hnrst1 hpab1 hla1 hfa1 htw1 hws1
    hrsE htrk hno1 hclose
  let afterT : Tcp M Bf Rn Rw Ow := { s1b with rows := rows_final, reports_owed := final.reports.pending || s1b.reports_owed }
  let afterS : Tcp M Bf Rn Rw Ow := { s1b with clock := now1, rows := rows_final, reports_owed := true }
  have heq : afterT = afterS := by
    show ({ s1b with rows := rows_final, reports_owed := final.reports.pending || s1b.reports_owed } : Tcp M Bf Rn Rw Ow) =
      ({ s1b with clock := now1, rows := rows_final, reports_owed := true } : Tcp M Bf Rn Rw Ow)
    simp only [hclose.reports, Bool.true_or]
    rw [← hs1b_clk]
  rw [hcL1now] at hat htime
  refine ⟨.Done, afterT, harrive_of afterT htake, trivial, Or.inl ⟨[.clockTick t] ++ esT ++ es, ?_, ?_, ?_,
    (fun h => by cases h), (fun _ h => by cases h)⟩⟩
  · rw [heq]
    exact (by simpa only [L1, L, List.append_assoc] using hrel' :
      TcpTopRel mem laws config key afterS (l ++ ([.clockTick t] ++ esT ++ es)) (h ++ [.below b]))
  · intro event member at' time
    rcases List.mem_append.mp member with inPre | inStep
    · rcases List.mem_append.mp inPre with inClock | inTick
      · exact atC event inClock at' time
      · exact (atT event inTick at' time).trans hnow1_t
    · exact hat event inStep at' time
  · intro recover
    simpa only [L1, L, List.append_assoc] using htime (onT' (onC recover))

/-- **Surviving due `LAST-ACK` arrival with `lastAckFinAckedLog` completely
eliminated**: plugs `lastAck_fin_acked_due_closed` directly into
`close_arrival_due`. -/
theorem lastAckDueSurvive_closed
    (challengeCountOk : ∀ (L : List (CallsEv Msg)) (nm : Nat) (row : conn.Conn Bf Rn) (inc : Inc Msg),
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm row inc →
      row.incarnation.challenge.count.val ≤ TcpLayerTopDataRfcRx.challengeCountSince
        (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log)
        row.incarnation.challenge.window_ms.val)
    (closeGoInputs : TcpLayerTopCloseArriveClosingGoStep.CloseGoInputs)
    (timerTickRecordInputs : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      {cs : Nat → List (Inc Msg)} (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      SlotSome mem s i row →
      TickRecordInputs laws config key cs i row (effNow s now))
    (timerTickDeferredReceipt : TickDeferredReceipt laws config key) :
    ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopRel mem laws config key s l h → IsPhase3Arrival mem s b →
      ∀ i row hasFin,
        SelectedCloseArrival mem laws config key s l b i row hasFin →
        row.state = .LastAck →
        (row.timers.wake ≤ arrivalClock s now ∧ row.timers.wake < seq.FAR) →
        ¬ ClosingTickCloses row (effNow s now) →
        ArriveObl mem laws config key s l h now b := by
  intro s l h now b rel _ i row hasFin sel hla due notCloses
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hslot, _⟩ := sel.target
  have hkept := closingDue_kept rel hslot (.inr hla) notCloses
  have htickOut := closingDue_tickOut (s := s) (h := h) (i := i)
    timerTickRecordInputs timerTickDeferredReceipt due
  exact close_arrival_due now b rel sel (.inr hla) due htickOut hkept
    (TcpLayerTopCloseArriveClosingGoStep.closeGoStep_of_inputs closeGoInputs)
    (fun hcl => absurd (hla.symm.trans hcl) conn.State.noConfusion)
    (fun row1 _ L nm inc hm1 => ⟨hm1.settings_reads.2.1, hm1.settings_reads.2.2,
      challengeCountOk L nm row1 inc hm1⟩)
    (fun _ row1 hrun1 hfinAcked =>
      lastAck_fin_acked_due_closed now b rel sel hla due htickOut hkept row1 hrun1 hfinAcked)

/-- **Complete discharge of `lastAckDue`** (verbatim type of
`TcpLayerTopAssemblyDischarges.tcp_meets_rfc_discharged`'s `lastAckDue`) with
**zero** `lastAckFinAckedLog`, `deferredControl`, or `retry` hypotheses! -/
theorem lastAckDue_closed
    (total : PrepareTotal mem laws config key)
    (challengeCountOk : ∀ (L : List (CallsEv Msg)) (nm : Nat) (row : conn.Conn Bf Rn) (inc : Inc Msg),
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm row inc →
      row.incarnation.challenge.count.val ≤ TcpLayerTopDataRfcRx.challengeCountSince
        (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log)
        row.incarnation.challenge.window_ms.val)
    (closeGoInputs : TcpLayerTopCloseArriveClosingGoStep.CloseGoInputs)
    (timerTickRecordInputs : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      {cs : Nat → List (Inc Msg)} (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      SlotSome mem s i row →
      TickRecordInputs laws config key cs i row (effNow s now))
    (timerTickDeferredReceipt : TickDeferredReceipt laws config key) :
    ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopRel mem laws config key s l h → IsPhase3Arrival mem s b →
      ∀ i row hasFin,
        SelectedCloseArrival mem laws config key s l b i row hasFin →
        row.state = .LastAck →
        (row.timers.wake ≤ arrivalClock s now ∧ row.timers.wake < seq.FAR) →
        ArriveObl mem laws config key s l h now b := by
  intro s l h now b rel phase i row hasFin sel hla due
  by_cases hcl : ClosingTickCloses row (effNow s now)
  · obtain ⟨cs, reads, _, _, _⟩ := rel.witness
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hslot, _⟩ := sel.target
    exact arrive_lastAck_due_closed rel total (fun _ _ _ _ hm => hm.settings_reads.1) sel hla hcl
      (r2RetryMatches_of_tickRecordInputs timerTickRecordInputs rel reads hslot)
  · exact lastAckDueSurvive_closed challengeCountOk closeGoInputs timerTickRecordInputs
      timerTickDeferredReceipt now b rel phase i row hasFin sel hla due hcl

/-- **Quiet `LAST-ACK` arrival with `lastAckFinAckedLog` completely eliminated**:
same arms as `TcpLayerTopCloseArriveClosingArms.close_arrival_quiet` specialized
to `row.state = .LastAck`, calling `lastAck_fin_acked_closed` directly at the
FIN-acked exit. -/
theorem lastAck_arrival_quiet_closed
    (challengeCountOk : ∀ (L : List (CallsEv Msg)) (nm : Nat) (row : conn.Conn Bf Rn) (inc : Inc Msg),
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm row inc →
      row.incarnation.challenge.count.val ≤ TcpLayerTopDataRfcRx.challengeCountSince
        (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log)
        row.incarnation.challenge.window_ms.val)
    (closeGoInputs : TcpLayerTopCloseArriveClosingGoStep.CloseGoInputs) :
    ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopRel mem laws config key s l h →
      ∀ {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool},
        SelectedCloseArrival mem laws config key s l b i row hasFin →
        row.state = .LastAck →
        ¬ (row.timers.wake ≤ arrivalClock s now ∧ row.timers.wake < seq.FAR) →
        ArriveObl mem laws config key s l h now b := by
  intro s l h now b rel i row hasFin selected hla quiet
  have state : row.state = .Closing ∨ row.state = .LastAck := .inr hla
  have hphase3 : IsPhase3Arrival mem s b :=
    ⟨i, row, hasFin, selected.target, .inl (close_state_closing state)⟩
  refine arrive_close_transport now b rel hphase3 fun unicast => ?_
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
  have htext : sg.text.val ≤ 65535 := by omega
  have harrival : DecodedArrival b dg src dst net bytes decoded sg :=
    ⟨⟨proto, hb_eq⟩, haddr, hnet, hbytes, hdec, hseg⟩
  have hign_seg : syn_ignored sg.flags sy net = ok false := by rw [hseg_fl]; exact hign
  have hce : ce_of net dg = ok (dgCeBit dg) := ce_of_eq_dgCeBit haddr hnet
  have h4t : HasFourTuple row.state := by rw [hla]; trivial
  have hp3 : IsClosingState row.state ∨ (IsOpenDataState row.state ∧ hasFin = true) :=
    Or.inl (close_state_closing state)
  obtain ⟨rows', hsame, htwc⟩ := take_with_ce_phase3_to_general_received mem laws s net bytes sy
    (dgCeBit dg) now hdec hfind hslot hfin_eq hp3
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := now1, rows := rows' }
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
    unfold Machines.Rfc.clock; rw [latestClock]; omega
  have hle : row.now.val ≤ now1.val :=
    Nat.le_trans (rel.clock_inv.row_now_le i row hslot) hclk_le
  let row0 : conn.Conn Bf Rn := { row with now := now1 }
  have hslot1 : SlotSome mem s1 i row := by
    obtain ⟨n, hcount, hi, hread⟩ := hslot
    exact ⟨n, hsame.1.trans hcount, hi, (hsame.2 i).trans hread⟩
  obtain ⟨n1, hcount1, hi1, hread1⟩ := hslot1
  obtain ⟨o, back, erow, emut⟩ := laws.rows.1 s1.rows i
  rw [hread1] at erow; obtain rfl := TcpLayerArrive.ok_inj erow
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
  have hslot1b : SlotSome mem s1b i row0 := ⟨n1, ecount.trans hcount1, hi1, hup.at_row⟩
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
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hla))))
  have hco : TcpLayerTopDataGeneralEnvTrace.CrossingOffers row0 inc.agreed inc.proto := by
    obtain ⟨_, hiss_una, _, _, _⟩ :=
      (hRows.slot_wf i row0 hslot1b).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h4t0
    have hu : row0.send.una ≠ row0.send.iss := fun heq => by
      rcases (hRows.syn_una_iss_sync i row0 hslot1b h4t0).2 heq with h0 | h0 | h0 | h0 <;>
        rw [show row0.state = .LastAck from hla] at h0 <;> cases h0
    have hiss_lt_una : row0.send.iss.val < row0.send.una.val := by
      rcases Nat.lt_or_eq_of_le hiss_una with hlt | heq
      · exact hlt
      · exact absurd (UScalar.eq_of_val_eq heq.symm) hu
    have hph : phase inc.agreed inc.proto = .synchronized := by
      rw [hmatch.phase_eq]; unfold rowPhase; rw [show row0.state = .LastAck from hla]
    have hpeer := TcpLayerTopDataGeneralEnv.peerSyn_of_sync _ _ hph
    have hsynack := (hmatch.snd_sync h4t0 (by omega)).2.2.2.1
    have hest : established inc.agreed inc.proto = true := by
      unfold established; rw [hpeer, hsynack]; simp [hiss_lt_una]
    intro hne; rw [hest] at hne; cases hne
  obtain ⟨rs, env⟩ := TcpLayerTopDataGeneralEnv.openEnv_of_slot hRows hslot1b hst6 hmatch
    (TcpLayerTopDataGeneralEnvTrace.envTrace_of_slot_of_crossingOffers hRows hR hslot1b hst6
      hlast hmatch hco)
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
  obtain ⟨hrecv, hrep, hsr, hsrcp, hdstp⟩ := takeSeg_facts hdec hseg
  let segSpec : Segment := TcpLayerTopDataGeneralGoHost.takeSeg hdec
  let arv : Arrival := dgArrival dg net segSpec
  let m : RecvMore := { localAddress := toAddr dst, ipOptions := [] }
  have hloc_port : arv.segment.header.dstPort = inc.pair.localSocket.port := by
    rw [← hpair_eq]; change segSpec.header.dstPort = _; rw [hdstp]; unfold endsToPair; rw [hdp_eq]
  have hrem_port : arv.segment.header.srcPort = inc.pair.remoteSocket.port := by
    rw [← hpair_eq]; change segSpec.header.srcPort = _; rw [hsrcp]; unfold endsToPair; rw [hsp_eq]
  have hfl : segSpec.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val := hsr.flags
  obtain ⟨hdis_f, hsyn_lg⟩ := syn_ignored_false_facts hsy hign_seg hfl
  have hdisc : (discardsSyn arv ||
      (arv.segment.header.flags.syn && (netSwap (TcpSegmentRfc.netOf net)).localGroup)) = false := by
    change (discardsSyn arv ||
      (segSpec.header.flags.syn && (TcpLayerTopCloseArriveUntaken.netSwap (TcpSegmentRfc.netOf net)).localGroup)) = false
    rw [hdis_f, hsyn_lg]; rfl
  have hnc : ∀ x : Rx, x.arrival = arv → crossingSynAck inc.proto x = false :=
    fun x _ => crossingSynAck_false_of_synchronized inc.agreed inc.proto x env.phase
  have hnd : Lookup.discardsIngress arv = false := by
    change (_ || discardsSyn (dgArrival dg net segSpec)) = false
    exact Bool.or_eq_false_iff.mpr ⟨unicast _ _ _ _ _ hb_eq haddr hnet, hdis_f⟩
  have hce' : (if sackUsed row decoded sg (dgCeBit dg) = true then dgCeBit dg else false) = true →
      arv.ce = true := by
    intro hc; change dgCeBit dg = true
    split at hc
    · exact hc
    · exact absurd hc Bool.false_ne_true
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
    (dgCeBit dg) now1 ends htick (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hla)))))) hends
  have hroute := TcpLayerTopCloseArriveSyncSpec.arrive_open_with_reduce_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row0 decoded sg bytes ends (dgCeBit dg) now1
    (TcpLayerTopCloseArriveSpec.reopenTwScope_false_of_state row0 sg (close_state_ne state).2.1)
    (Or.inl (close_state_ne state).2.2.1)
    (by change row.state ≠ .SynReceived; rw [hla]; exact conn.State.noConfusion)
  dsimp only at hroute
  have hclk1 : Tcp.step_clock mem s1 now1 = ok (now1, { s1 with clock := now1 }) := by
    unfold Tcp.step_clock
    have hng : ¬ (now1 > s1.clock) := Nat.lt_irrefl _
    simp only [hng, ↓reduceIte]; rfl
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
  obtain ⟨reply, final, hrun⟩ := close_returns now b rel selected state dg src dst net bytes decoded sg harrival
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
    have hns : row0.incarnation.state ≠ conn.State.SynReceived := by
      show row.state ≠ _; rw [hla]; exact conn.State.noConfusion
    obtain ⟨pos, hpos, c', hres', hat, -, -⟩ := TcpLayerTopCloseArriveSyncSpec.arrive_reset_sync_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row0 sg.seq hns env.next_lim env.wnd_le
    rw [hres] at hres'; obtain rfl := Result.ok_injective hres'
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
      rw [hpos] at hp; obtain rfl := TcpLayerArrive.ok_inj hp
      rw [hpv]; exact (TcpLayerAcceptable.at_next _ _ env.next_lo hsq).mpr hseq'
    obtain ⟨cm, hc', hdef0, hsound⟩ := hat (UScalar.eq_of_val_eq hpos_v)
    subst hc'
    obtain ⟨rows_final, htake, hcount, hrowF, hotherF⟩ := take_general_closing_ticked_closed mem laws
      s1 net bytes sy (dgCeBit dg) now1 now1 hdec hseg hign_seg hfind1 ⟨n1, hcount1, hi1, hread1⟩
      state hclk1 hle quiet htw harr rfl
    let xR : Rx := TcpLayerTopDataGeneralRx.openRx row0 now1.val (tcpOcts bytes.val) arv .reset false
      rs.queued none
    have hb : tcpReading.below (downs h) (.record b) =
        .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (xR.input m)) := by
      rw [hb_eq]
      exact below_of_dgArrival h proto dg haddr hnet hbytes rfl rfl hrem_a.symm hloc_a.symm
    have hchallenge := TcpLayerTopHandshakeSynRecvArmOtherRx.challengeArrivalOk_openRx
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row0 (tcpOcts bytes.val) arv .reset false rs.queued false
      (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig inc.agreed (entries inc.log)
      hmatch.settings_reads.2.1 hmatch.settings_reads.2.2
      (challengeCountOk L _ row0 inc hmatch) (fun ht => absurd ht Bool.false_ne_true)
    have hwf := hRows.slot_wf i row0 hslot1b
    have hnr : row0.reset = conn.Reset.None := hRows.live_no_reset i row0 hslot1b (close_state_ne state).1
    let afterR : Tcp M Bf Rn Rw Ow := { s1 with
      clock := now1
      rows := rows_final
      reports_owed := true || (row.reports.pending || s1.reports_owed)
      advice_owed := row.retrans.negative_advice_owed || s1.advice_owed }
    have H := TcpLayerTopDataArriveRst.arrive_reset_step_rel (x := xR) (m := m) (s' := afterR)
      (now := now1) (b := b) (rep := .aborted) (crep := .Aborted)
      rel1b hR hRows hNb hDue hslot1b h4t0 (close_state_ne state).2.1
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
    let ev2 : CallsEv Msg := .queueReport (slotRecordId i row0) t .aborted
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
    obtain ⟨rows_final, htake, hcount, hrowF, hotherF⟩ := take_general_closing_ticked mem laws s1 net
      bytes sy (dgCeBit dg) now1 now1 hdec hseg hign_seg hfind1 ⟨n1, hcount1, hi1, hread1⟩ state hclk1
      hle quiet htw harr ⟨(close_state_ne state).1, (close_state_ne state).2.2.2⟩
    let xN : Rx := TcpLayerTopDataGeneralRx.openRxWithThrottle row0 now1.val (tcpOcts bytes.val) arv
      act ceHon rs.queued none throttled
    have hb : tcpReading.below (downs h) (.record b) =
        .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (xN.input m)) := by
      rw [hb_eq]
      exact below_of_dgArrival h proto dg haddr hnet hbytes rfl rfl hrem_a.symm hloc_a.symm
    have hchallenge := TcpLayerTopHandshakeSynRecvArmOtherRx.challengeArrivalOk_openRx
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row0 (tcpOcts bytes.val) arv act ceHon rs.queued throttled
      (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig inc.agreed (entries inc.log)
      hmatch.settings_reads.2.1 hmatch.settings_reads.2.2
      (challengeCountOk L _ row0 inc hmatch) (fun ht => (hthrottle ht).2.2)
    have hon_of : row.agreed.stamps = conn.Stamps.On →
        TcpLayerTopDataGeneralRx.rxTsOn row0 = true := by
      intro hst; show (match row.agreed.stamps with | .On => true | .Off => false) = true; rw [hst]
    have hnss : row0.state ≠ .SynSent := by rw [show row0.state = .LastAck from hla]; exact conn.State.noConfusion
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
    let afterN : Tcp M Bf Rn Rw Ow := { s1 with
      clock := now1
      rows := rows_final
      reports_owed := (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).reports.pending ||
        (row.reports.pending || s1.reports_owed)
      advice_owed := row.retrans.negative_advice_owed || s1.advice_owed }
    have H := TcpLayerTopDataArriveRfcCore.arrive_nonProcess_step_rel (x := xN) (m := m)
      (s' := afterN) (now := now1) (b := b)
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
    refine ⟨.Done, afterN, harrive_of afterN htake, trivial, Or.inl ⟨[.clockTick t] ++ [evN], ?_, ?_, ?_,
      (fun h => by cases h), (fun _ h => by cases h)⟩⟩
    · exact (by simpa only [L, List.append_assoc] using hR1 :
        TcpTopRel mem laws config key afterN (l ++ ([.clockTick t] ++ [evN])) (h ++ [.below b]))
    · intro event member at' time
      rcases List.mem_append.mp member with inClock | inStep
      · exact atC event inClock at' time
      · rw [hL] at hAt; exact hAt event inStep at' time
    · intro recover
      rw [hL] at hOT
      simpa only [L, List.append_assoc] using hOT (onC recover)
  | ackStage hverd hflags hact hstep _ _ =>
    obtain ⟨ack, step, c2, hgo, hlift, hlo, hhi, hnotgo, hgo_reply⟩ := hstep
    by_cases hstepGo : step = .Go
    · subst hstepGo
      have hnone := hgo_reply rfl
      subst hnone
      obtain ⟨o', back', erow', emut'⟩ := laws.rows.1 s1b.rows i
      rw [hup.at_row] at erow'; obtain rfl := TcpLayerArrive.ok_inj erow'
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
      have hclk' : s'.clock.val = (tcpHostForm config.receive_bytes key).clock L now1 := by
        rw [hL]; exact hnow1_t
      have hother' : ∀ j, j ≠ i → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
          mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1b.rows j := by
        intro j hj
        change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back' (some final)) j = _
        rw [eread']; simp only [hj, ↓reduceIte]
      have hat' : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows i = ok (some final) := by
        change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back' (some final)) i = _
        rw [eread']; simp
      let go : CloseGoStep := TcpLayerTopCloseArriveClosingGoStep.closeGoStep_of_inputs closeGoInputs
      obtain ⟨ceHon, q, samp, rest, inc', urg, hout⟩ :=
        go (m := m) rel1b hR hRows hNb hDue hslot1b state hcs_eq hmatch env hnow0 hrecv hdec hseg
          rfl hrep hdisc hnc hce' hnet_pair hloc_a.symm hloc_port hrem_port
          (fun hr => absurd hr (by simp [arv, dgArrival]))
          hverd.1 hverd.2 hflags.1 hflags.2.1 hflags.2.2 hnd hact
          hgo hrun hclk' rfl rfl rfl rfl rfl hrep' hadvice rfl rfl ecount' hother' hat'
      have hb : tcpReading.below (downs h) (.record b) =
          .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address
            ((TcpLayerTopDataGeneralRx.openRx row0 row0.now.val (tcpOcts bytes.val) arv .process
              ceHon q samp).input m)) := by
        rw [hb_eq]
        exact below_of_dgArrival h proto dg haddr hnet hbytes rfl rfl hrem_a.symm hloc_a.symm
      obtain ⟨relS, atS, onS⟩ := TcpLayerTopDataGeneralGo.arrive_process_step_rel_of_out rel1b hR
        hRows hNb hDue hslot1b h4t0 hcs_eq hmatch hb hout
        (by change now1.val = max now1.val now1.val; rw [Nat.max_self]) rfl rfl rfl rfl rfl hrep'
        hadvice rfl rfl ecount' hother' hat'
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
        · rw [hcount, ecount', ecount]
        · intro j
          by_cases hj : j = i
          · subst hj; rw [hrowF, hat']
          · rw [hotherF j hj, hother' j hj, hup.other j hj]
      let es : List (CallsEv Msg) := procEv (slotRecordId i row0) inc.pair
        (TcpLayerTopDataGeneralRx.openRx row0 row0.now.val (tcpOcts bytes.val) arv .process ceHon q samp) m ::
        rest
      have relA : TcpTopRel mem laws config key after (L ++ es) (h ++ [.below b]) :=
        tcpTopRel_of_obsEq hobs' relS
      refine ⟨.Done, after, harrive_of after htake, trivial, Or.inl ⟨[.clockTick t] ++ es, ?_, ?_, ?_,
        (fun h => by cases h), (fun _ h => by cases h)⟩⟩
      · exact (by simpa only [L, List.append_assoc] using relA :
          TcpTopRel mem laws config key after (l ++ ([.clockTick t] ++ es)) (h ++ [.below b]))
      · intro event member at' time
        rcases List.mem_append.mp member with inClock | inStep
        · exact atC event inClock at' time
        · rw [hL] at atS; exact atS event inStep at' time
      · intro recover
        rw [hL] at onS
        simpa only [L, List.append_assoc] using onS (onC recover)
    · have hU2 : row0.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
      have flight : row0.send.max.val - row0.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
        rw [UScalarTy.Usize_numBits_eq]
        have := env.flight_le
        rcases System.Platform.numBits_eq with bits | bits <;> rw [bits] <;> omega
      obtain ⟨ack', step', c2', hgo', hlift', -, inside⟩ :=
        TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          (bufLaw laws) (runsLaw laws) row0 sg (runSack row decoded sg (dgCeBit dg))
          (runSackLen row decoded sg (dgCeBit dg)) env.state env.cold env.send_buf env.sacked env.iss_lo
          (Nat.lt_of_le_of_lt env.iss_le_una hU2) env.iss_le_una env.una_le_max (le_of_lt env.max_lim) hU2
          env.next_lim env.send_shift env.cong env.rtt_valid env.rtt_bounded flight
      rw [hgo] at hgo'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hgo')
      rw [hlift] at hlift'; obtain rfl := Result.ok_injective hlift'
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, after⟩ := inside ⟨hlo, hhi⟩
      by_cases finished : (match row0.send.fin with
        | .Sent at' => decide ((if row0.send.una.val < ack.val then ack.val else row0.send.una.val) > at'.val)
        | _ => false) = true
      · have hclosed := (after.2 finished).2.2.1 hla
        have hfinal : final = { c2 with owes := c2.ack_owed || c2.owes } := (hnotgo hstepGo).2
        have hfinal_st : final.state = .Closed := by rw [hfinal]; exact hclosed.2.1
        have hrst_f : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false := by rw [← hfl]; exact hflags.1
        have hsyn_f : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = false := by rw [← hfl]; exact hflags.2.1
        have hack_f : (TcpProtoSpec.Flags.ofNat sg.flags.val).ack = true := by rw [← hfl]; exact hflags.2.2
        obtain ⟨hmiss, hpass⟩ := lastAck_closed_run_checks
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          row0 sg bytes _ _ _ reply final hla hrun hrst_f hfinal_st env.next_lim htext
        have hfin_at : ∃ at' : U64, row.send.fin = conn.Fin.Sent at' ∧
            at'.val < (if row.send.una.val < ack.val then ack.val else row.send.una.val) := by
          have hfa : (match row.send.fin with
              | .Sent at' =>
                decide ((if row.send.una.val < ack.val then ack.val else row.send.una.val) > at'.val)
              | _ => false) = true := finished
          cases hf : row.send.fin with
          | Sent at' => rw [hf] at hfa; exact ⟨at', rfl, of_decide_eq_true hfa⟩
          | None => rw [hf] at hfa; simp at hfa
          | Queued => rw [hf] at hfa; simp at hfa
        refine TcpLayerTopCloseArriveLastAckFinLog.lastAck_fin_acked_closed now b rel selected hla quiet ?_
        intro dg' src' dst' net' bytes' decoded' sg' harr'
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := decodedArrival_unique harrival harr'
        exact ⟨hrst_f, hmiss, hpass, hsyn_f, hack_f, ack, reply, final, hlift, ⟨hlo, hhi⟩, hfin_at,
          hrun⟩
      · exact absurd (after.1 (Bool.eq_false_iff.mpr finished)).1 hstepGo

end LastAckClosed

/-! ## Section 4: `dataStillDue` discharge (all four open data states) -/

section DataStillDue

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

private theorem arrive_open_ts_step_total {B E : Type} (c : conn.Conn B E) (value : U32) :
    ∃ i15 rc1,
      (if c.incarnation.recv.next ≤ c.incarnation.last_ack_sent then do
          let b7 ← seq.le32 c.incarnation.ts_recent value
          let (i16, i17) ←
            if b7 = true then ok (value, c.now)
            else do
              let i18 ← seq.sub0 c.now c.incarnation.recv_cold.ts_recent_at
              let i19 ← arrive.TS_IDLE_LIMIT_MS
              if i18 > i19 then ok (value, c.now)
              else ok (c.incarnation.ts_recent, c.incarnation.recv_cold.ts_recent_at)
          ok (i16, { c.incarnation.recv_cold with ts_recent_at := i17 })
        else ok (c.incarnation.ts_recent, c.incarnation.recv_cold)) = ok (i15, rc1) := by
  by_cases hle : c.incarnation.recv.next ≤ c.incarnation.last_ack_sent
  · have hb7 := TcpLayerTopCloseArriveSyncSpec.seq_le32_spec c.incarnation.ts_recent value
    cases hlt : TcpProtoSpec.le32 (UInt32.ofNat c.incarnation.ts_recent.val) (UInt32.ofNat value.val) with
    | true =>
      rw [hlt] at hb7
      exact ⟨value, { c.incarnation.recv_cold with ts_recent_at := c.now },
        by simp [bind_ok, hle, hb7]⟩
    | false =>
      rw [hlt] at hb7
      obtain ⟨i18, hi18, -⟩ := TcpLayerAcceptable.ok_of_spec
        (TcpLayerAcceptable.sub0_spec c.now c.incarnation.recv_cold.ts_recent_at)
      have hi19 : arrive.TS_IDLE_LIMIT_MS = ok 2073600000#u64 :=
        TcpLayerArrive.ts_idle_limit_ms_eq
      by_cases hgt : (2073600000 : Nat) < i18.val
      · exact ⟨value, { c.incarnation.recv_cold with ts_recent_at := c.now },
          by simp [bind_ok, hle, hb7, hi18, hi19, hgt]⟩
      · exact ⟨c.incarnation.ts_recent,
          { c.incarnation.recv_cold with ts_recent_at := c.incarnation.recv_cold.ts_recent_at },
          by simp [bind_ok, hle, hb7, hi18, hi19, hgt]⟩
  · exact ⟨c.incarnation.ts_recent, c.incarnation.recv_cold, by simp [bind_ok, hle]⟩

private theorem exists_bind_none {α γ : Type} {m : Result α} {f : α → Result (arrive.Reply × γ)}
    (hm : ∃ a, m = ok a) (hf : ∀ a, ∃ final, f a = ok (arrive.Reply.None, final)) :
    ∃ final, Std.bind m f = ok (arrive.Reply.None, final) := by
  obtain ⟨a, ha⟩ := hm; obtain ⟨final, hb⟩ := hf a; exact ⟨final, by rw [ha, bind_ok, hb]⟩

private theorem exists_bind_none_spec {α γ : Type} {P : α → Prop} {m : Result α}
    {f : α → Result (arrive.Reply × γ)}
    (hm : ∃ a, m = ok a ∧ P a) (hf : ∀ a, P a → ∃ final, f a = ok (arrive.Reply.None, final)) :
    ∃ final, Std.bind m f = ok (arrive.Reply.None, final) := by
  obtain ⟨a, ha, hp⟩ := hm; obtain ⟨final, hb⟩ := hf a hp; exact ⟨final, by rw [ha, bind_ok, hb]⟩

private theorem arrive_open_sync_total_est_data
    (c : conn.Conn Bf Rn) (seg : arrive.Seg) (bytes : Slice U8)
    (hEst : c.state = .Established)
    (hf : c.incarnation.send.fin = .None)
    (hi : c.incarnation.idle = .Off)
    (htpos : seg.text > 0#usize)
    (wfRx : RingWf (bufLaw laws) c.recv_buffer)
    (wfTx : RingWf (bufLaw laws) c.send_buffer)
    (sendShift : c.agreed.send_shift.val ≤ 14)
    (hrecvLim : c.recv.next.val < seq.LIMIT.val)
    (fit : seg.at.val + seg.text.val ≤ bytes.length)
    (text : seg.text.val ≤ 65535)
    (hgen : ∃ final, arrive.Conn.arrive_open_general mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c seg bytes = ok (.None, final)) :
    ∃ final, arrive.Conn.arrive_open mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c seg bytes = ok (.None, final) := by
  have hlimv : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
  have sendShift' : c.incarnation.agreed.send_shift.val ≤ 14 := sendShift
  have h64 : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
    rw [UScalar.max_def]; simp [UScalarTy.numBits]
  unfold arrive.Conn.arrive_open
  obtain ⟨i7, hi7, -⟩ := TcpLayerArrive.wire_val c.incarnation.recv.next
  obtain ⟨b5, hb5, -⟩ := TcpLayerTopHandshakeSynRecvSpecs.paws_rejects_fields_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    c seg.flags seg.stamps
  have hce : ∀ (s : conn.State) (i8 : conn.Idle) (s1 : conn.Stamps) (f : conn.Fin),
      s = c.incarnation.state → i8 = c.incarnation.idle →
      s1 = c.incarnation.agreed.stamps → f = c.incarnation.send.fin →
      ({ c with incarnation := { c.incarnation with
          state := s, idle := i8,
          agreed := { c.incarnation.agreed with stamps := s1 },
          send := { c.incarnation.send with fin := f } } } : conn.Conn Bf Rn) = c := by
    intro s i8 s1 f hs' hi' hst' hf'; subst hs' hi' hst' hf'; rfl
  have hceW : ∀ (s : conn.State) (i8 : conn.Idle) (s1 : conn.Stamps) (f : conn.Fin) (mw : U64),
      s = c.incarnation.state → i8 = c.incarnation.idle →
      s1 = c.incarnation.agreed.stamps → f = c.incarnation.send.fin →
      ({ c with incarnation := { c.incarnation with
          state := s, idle := i8,
          has_rx_ack_window := true, last_rx_ack_window := seg.window,
          agreed := { c.incarnation.agreed with stamps := s1 },
          send := { c.incarnation.send with max_window := mw, fin := f } } } : conn.Conn Bf Rn) =
      { c with incarnation := { c.incarnation with
          has_rx_ack_window := true, last_rx_ack_window := seg.window,
          send := { c.incarnation.send with max_window := mw } } } := by
    intro s i8 s1 f mw hs' hi' hst' hf'; subst hs' hi' hst' hf'; rfl
  dsimp only at hce hceW
  cases hst : c.incarnation.agreed.stamps with
  | Off =>
    simp only [hEst, hf, hi, hst, lift, bind_ok, uncurry_apply_pair, hi7]
    rw [hce _ _ _ _ hEst.symm hi.symm hst.symm hf.symm, hb5, bind_ok]
    simp only [Bool.false_eq_true, not_false_eq_true, decide_true, Bool.or_true]
    split
    · obtain ⟨i9, hi9, -⟩ := TcpLayerArrive.wire_val c.incarnation.send.una
      obtain ⟨i10, hi10, -⟩ := TcpLayerTopDataUser.receive_window_spec
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c
      obtain ⟨i11, hi11, -⟩ := TcpLayerTopDataUser.conn_room_spec
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        (bufLaw laws) c wfRx
      simp only [lift, hi9, hi10, hi11, bind_ok]
      split
      · obtain ⟨offered, hoff, -, -⟩ := TcpLayerAcceptable.ok_of_spec
          (UScalar.ShiftLeft_spec (core.convert.num.FromU64U16.from seg.window)
            c.incarnation.agreed.send_shift (UScalar.size .U64)
            (by simp only [UScalarTy.numBits]; omega) rfl)
        simp only [lift, hoff, bind_ok]
        let i13 : U64 := if offered > c.incarnation.send.max_window then offered else c.incarnation.send.max_window
        have hi13 : (if offered > c.incarnation.send.max_window then ok offered
            else ok c.incarnation.send.max_window) = ok i13 := by
          dsimp only [i13]; split <;> rfl
        rw [hi13, bind_ok]
        let cW : conn.Conn Bf Rn := { c with
          incarnation := { c.incarnation with
            has_rx_ack_window := true
            last_rx_ack_window := seg.window
            send := { c.incarnation.send with max_window := i13 } } }
        obtain ⟨self1, hupd, hself1_eq, -, -⟩ := TcpLayerTopDataArriveCore.arrive_update_window_spec
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          cW c.incarnation.recv.next c.incarnation.send.una seg.window sendShift
        rw [hceW _ _ _ _ i13 hEst.symm hi.symm hst.symm hf.symm, hupd, bind_ok]
        have hlen_le : bytes.length ≤ Usize.max := Slice.length_ineq bytes
        obtain ⟨i15, hi15, hi15v⟩ := TcpLayerAcceptable.ok_of_spec
          (UScalar.add_spec (x := seg.at) (y := seg.text) (by rw [TcpLayerTopDataRing.usize_max_eq]; omega))
        obtain ⟨s3, hs3, -, hs3l⟩ := TcpLayerAcceptable.ok_of_spec
          (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
            { start := seg.at, «end» := i15 } bytes
            (by change seg.at.val ≤ i15.val; omega)
            (by change i15.val ≤ bytes.length; omega))
        have hlen_s3 : s3.length = i15.val - seg.at.val := hs3l
        have hEst1 : self1.state = .Established := by rw [hself1_eq]; exact hEst
        have hwf_rx1 : RingWf (bufLaw laws) self1.recv_buffer := by rw [hself1_eq]; exact wfRx
        have hwf_tx1 : RingWf (bufLaw laws) self1.send_buffer := by rw [hself1_eq]; exact wfTx
        obtain ⟨taken, r1, hwr, hwf_rx2, -, htkn_v, -⟩ := TcpLayerTopDataRing.ring_write_spec
          (bufLaw laws) self1.recv_buffer s3 hwf_rx1
        have hs1_next : self1.incarnation.recv.next = c.recv.next := by rw [hself1_eq]
        have hs1_st : self1.incarnation.agreed.stamps = .Off := by rw [hself1_eq]; exact hst
        have htkn_le : taken.val ≤ 65535 := by omega
        have hcast_tkn : (UScalar.cast .U64 taken).val = taken.val :=
          TcpLayerArrive.cast_usize_u64 taken
        obtain ⟨i17, hi17, -⟩ := TcpLayerAcceptable.ok_of_spec
          (UScalar.add_spec (x := self1.incarnation.recv.next) (y := UScalar.cast .U64 taken)
            (by rw [hs1_next]; omega))
        rw [hs1_st]
        simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice,
          hi15, hs3, hwr, lift, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, hi17]
        refine exists_bind_none_spec (P := fun self2 =>
            self2.state = .Established ∧ RingWf (bufLaw laws) self2.send_buffer ∧
            RingWf (bufLaw laws) self2.recv_buffer) (by
          obtain ⟨self2, htt, heq, -⟩ := TcpLayerTopDataArriveCore.arrive_text_taken_spec
            mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst _
          exact ⟨self2, htt, by rw [heq]; exact hEst1,
            by rw [heq]; exact hwf_tx1, by rw [heq]; exact hwf_rx2⟩)
          (fun self2 ⟨hs2_st, hs2_tx, hs2_rx⟩ => ?_)
        by_cases hlim2 : self2.incarnation.recv.next >= seq.LIMIT
        · simp only [hlim2, ↓reduceIte]
          obtain ⟨self3, hres3, -⟩ := TcpLayerTopDataArriveText.arrive_reset_sync_spec
            (bufLaw laws) (runsLaw laws) self2 (by rw [hs2_st]; exact conn.State.noConfusion)
            hs2_tx hs2_rx
          exact ⟨self3, by rw [hres3, bind_ok]⟩
        · simp only [hlim2, ↓reduceIte]
          refine exists_bind_none (by
            obtain ⟨i18, hi18, -⟩ := TcpLayerTopDataFast.conn_unsent_spec
              mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
              mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst self2
            exact ⟨i18, hi18⟩) (fun i18 => ?_)
          cases self2.incarnation.resend <;> cases self2.incarnation.keep_alive_owed <;>
            (simp only [bind_ok, uncurry_apply_pair]; split <;> exact ⟨_, rfl⟩)
      · exact hgen
    · exact hgen
  | On =>
    cases hss : seg.stamps with
    | none =>
      rw [hss] at hb5
      simp only [hEst, hf, hi, hst, hss, core.option.Option.is_some, Option.isSome_none, lift,
        bind_ok, uncurry_apply_pair, hi7]
      rw [hce _ _ _ _ hEst.symm hi.symm hst.symm hf.symm, hb5, bind_ok]
      simp only [not_true_eq_false, decide_false, Bool.or_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      exact hgen
    | some p =>
      rcases p with ⟨value, ecr⟩
      rw [hss] at hb5
      simp only [hEst, hf, hi, hst, hss, core.option.Option.is_some, Option.isSome_some, lift,
        bind_ok, uncurry_apply_pair, hi7]
      rw [hce _ _ _ _ hEst.symm hi.symm hst.symm hf.symm, hb5, bind_ok]
      simp only [Bool.true_or]
      split
      · obtain ⟨i9, hi9, -⟩ := TcpLayerArrive.wire_val c.incarnation.send.una
        obtain ⟨i10, hi10, -⟩ := TcpLayerTopDataUser.receive_window_spec
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c
        obtain ⟨i11, hi11, -⟩ := TcpLayerTopDataUser.conn_room_spec
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          (bufLaw laws) c wfRx
        simp only [lift, hi9, hi10, hi11, bind_ok]
        split
        · obtain ⟨offered, hoff, -, -⟩ := TcpLayerAcceptable.ok_of_spec
            (UScalar.ShiftLeft_spec (core.convert.num.FromU64U16.from seg.window)
              c.incarnation.agreed.send_shift (UScalar.size .U64)
              (by simp only [UScalarTy.numBits]; omega) rfl)
          simp only [lift, hoff, bind_ok]
          let i13 : U64 := if offered > c.incarnation.send.max_window then offered else c.incarnation.send.max_window
          have hi13 : (if offered > c.incarnation.send.max_window then ok offered
              else ok c.incarnation.send.max_window) = ok i13 := by
            dsimp only [i13]; split <;> rfl
          rw [hi13, bind_ok]
          let cW : conn.Conn Bf Rn := { c with
            incarnation := { c.incarnation with
              has_rx_ack_window := true
              last_rx_ack_window := seg.window
              send := { c.incarnation.send with max_window := i13 } } }
          obtain ⟨self1, hupd, hself1_eq, -, -⟩ := TcpLayerTopDataArriveCore.arrive_update_window_spec
            mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
            cW c.incarnation.recv.next c.incarnation.send.una seg.window sendShift
          rw [hceW _ _ _ _ i13 hEst.symm hi.symm hst.symm hf.symm, hupd, bind_ok]
          have hlen_le : bytes.length ≤ Usize.max := Slice.length_ineq bytes
          obtain ⟨i15, hi15, hi15v⟩ := TcpLayerAcceptable.ok_of_spec
            (UScalar.add_spec (x := seg.at) (y := seg.text) (by rw [TcpLayerTopDataRing.usize_max_eq]; omega))
          obtain ⟨s3, hs3, -, hs3l⟩ := TcpLayerAcceptable.ok_of_spec
            (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
              { start := seg.at, «end» := i15 } bytes
              (by change seg.at.val ≤ i15.val; omega)
              (by change i15.val ≤ bytes.length; omega))
          have hlen_s3 : s3.length = i15.val - seg.at.val := hs3l
          have hEst1 : self1.state = .Established := by rw [hself1_eq]; exact hEst
          have hwf_rx1 : RingWf (bufLaw laws) self1.recv_buffer := by rw [hself1_eq]; exact wfRx
          have hwf_tx1 : RingWf (bufLaw laws) self1.send_buffer := by rw [hself1_eq]; exact wfTx
          obtain ⟨taken, r1, hwr, hwf_rx2, -, htkn_v, -⟩ := TcpLayerTopDataRing.ring_write_spec
            (bufLaw laws) self1.recv_buffer s3 hwf_rx1
          have hs1_next : self1.incarnation.recv.next = c.recv.next := by rw [hself1_eq]
          have hs1_st : self1.incarnation.agreed.stamps = .On := by rw [hself1_eq]; exact hst
          have htkn_le : taken.val ≤ 65535 := by omega
          have hcast_tkn : (UScalar.cast .U64 taken).val = taken.val :=
            TcpLayerArrive.cast_usize_u64 taken
          obtain ⟨i17, hi17, -⟩ := TcpLayerAcceptable.ok_of_spec
            (UScalar.add_spec (x := self1.incarnation.recv.next) (y := UScalar.cast .U64 taken)
              (by rw [hs1_next]; omega))
          obtain ⟨ts', rc', hts_step⟩ := arrive_open_ts_step_total self1 value
          rw [hs1_st]
          simp only [hts_step, core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice,
            hi15, hs3, hwr, lift, bind_ok, uncurry_apply_pair, ↓reduceIte, hi17]
          refine exists_bind_none_spec (P := fun self2 =>
              self2.state = .Established ∧ RingWf (bufLaw laws) self2.send_buffer ∧
              RingWf (bufLaw laws) self2.recv_buffer) (by
            obtain ⟨self2, htt, heq, -⟩ := TcpLayerTopDataArriveCore.arrive_text_taken_spec
              mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
              mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst _
            exact ⟨self2, htt, by rw [heq]; exact hEst1,
              by rw [heq]; exact hwf_tx1, by rw [heq]; exact hwf_rx2⟩)
            (fun self2 ⟨hs2_st, hs2_tx, hs2_rx⟩ => ?_)
          by_cases hlim2 : self2.incarnation.recv.next >= seq.LIMIT
          · simp only [hlim2, ↓reduceIte]
            obtain ⟨self3, hres3, -⟩ := TcpLayerTopDataArriveText.arrive_reset_sync_spec
              (bufLaw laws) (runsLaw laws) self2 (by rw [hs2_st]; exact conn.State.noConfusion)
              hs2_tx hs2_rx
            exact ⟨self3, by rw [hres3, bind_ok]⟩
          · simp only [hlim2, ↓reduceIte]
            refine exists_bind_none (by
              obtain ⟨i18, hi18, -⟩ := TcpLayerTopDataFast.conn_unsent_spec
                mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
                mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst self2
              exact ⟨i18, hi18⟩) (fun i18 => ?_)
            cases self2.incarnation.resend <;> cases self2.incarnation.keep_alive_owed <;>
              (simp only [bind_ok, uncurry_apply_pair]; split <;> exact ⟨_, rfl⟩)
        · exact hgen
      · exact hgen

private theorem arrive_open_sync_total_est_ack
    (c : conn.Conn Bf Rn) (seg : arrive.Seg) (bytes : Slice U8)
    (hEst : c.state = .Established)
    (hf : c.incarnation.send.fin = .None)
    (hi : c.incarnation.idle = .Off)
    (htz : ¬ seg.text > 0#usize)
    (wfTx : RingWf (bufLaw laws) c.send_buffer)
    (hsacked : TcpLayerSackInv.SackBoardInv (runsLaw laws) c)
    (sound : ColdMaskSound c)
    (issLo : seq.CYCLE.val ≤ c.send.iss.val)
    (issUna : c.send.iss.val ≤ c.send.una.val)
    (unaMax : c.send.una.val ≤ c.send.max.val)
    (maxLim : c.send.max.val < seq.LIMIT.val)
    (span : c.send.max.val - c.send.una.val ≤ 1073741826)
    (sendShift : c.agreed.send_shift.val ≤ 14)
    (hrecvLim : c.recv.next.val < seq.LIMIT.val)
    (rttCfg : (RttProofs.config c.rtt_config).Valid)
    (rttB : (RttProofs.tcp c.rtt).Bounded)
    (congWf : CongestionWf c.congestion c.cc.cubic)
    (hgen : ∃ final, arrive.Conn.arrive_open_general mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c seg bytes = ok (.None, final)) :
    ∃ final, arrive.Conn.arrive_open mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c seg bytes = ok (.None, final) := by
  have hlimv : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
  have hunaLim : c.send.una.val < seq.LIMIT.val := unaMax.trans_lt maxLim
  have hissLim : c.send.iss.val < seq.LIMIT.val := issUna.trans_lt hunaLim
  have sendShift' : c.incarnation.agreed.send_shift.val ≤ 14 := sendShift
  unfold arrive.Conn.arrive_open
  obtain ⟨i7, hi7, -⟩ := TcpLayerArrive.wire_val c.incarnation.recv.next
  obtain ⟨b5, hb5, -⟩ := TcpLayerTopHandshakeSynRecvSpecs.paws_rejects_fields_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    c seg.flags seg.stamps
  have hce : ∀ (s : conn.State) (i8 : conn.Idle) (s1 : conn.Stamps) (f : conn.Fin),
      s = c.incarnation.state → i8 = c.incarnation.idle →
      s1 = c.incarnation.agreed.stamps → f = c.incarnation.send.fin →
      ({ c with incarnation := { c.incarnation with
          state := s, idle := i8,
          agreed := { c.incarnation.agreed with stamps := s1 },
          send := { c.incarnation.send with fin := f } } } : conn.Conn Bf Rn) = c := by
    intro s i8 s1 f hs' hi' hst' hf'; subst hs' hi' hst' hf'; rfl
  have hceW : ∀ (s : conn.State) (i8 : conn.Idle) (s1 : conn.Stamps) (f : conn.Fin) (mw : U64),
      s = c.incarnation.state → i8 = c.incarnation.idle →
      s1 = c.incarnation.agreed.stamps → f = c.incarnation.send.fin →
      ({ c with incarnation := { c.incarnation with
          state := s, idle := i8,
          has_rx_ack_window := true, last_rx_ack_window := seg.window,
          agreed := { c.incarnation.agreed with stamps := s1 },
          send := { c.incarnation.send with max_window := mw, fin := f } } } : conn.Conn Bf Rn) =
      { c with incarnation := { c.incarnation with
          has_rx_ack_window := true, last_rx_ack_window := seg.window,
          send := { c.incarnation.send with max_window := mw } } } := by
    intro s i8 s1 f mw hs' hi' hst' hf'; subst hs' hi' hst' hf'; rfl
  dsimp only at hce hceW
  cases hst : c.incarnation.agreed.stamps with
  | Off =>
    simp only [hEst, hf, hi, hst, lift, bind_ok, uncurry_apply_pair, hi7]
    rw [hce _ _ _ _ hEst.symm hi.symm hst.symm hf.symm, hb5, bind_ok]
    simp only [Bool.false_eq_true, not_false_eq_true, decide_true, Bool.or_true]
    split
    · obtain ⟨ack, hack, -⟩ := TcpLayerAcceptable.ok_of_spec
        (TcpLayerAcceptable.lift_seq_spec c.incarnation.send.una seg.ack
          (by change c.send.una.val < 2 ^ 62; omega))
      rw [hack, bind_ok]
      split
      · rename_i hpa
        have hpa' := hpa
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hpa'
        obtain ⟨offered, hoff, -, -⟩ := TcpLayerAcceptable.ok_of_spec
          (UScalar.ShiftLeft_spec (core.convert.num.FromU64U16.from seg.window)
            c.incarnation.agreed.send_shift (UScalar.size .U64)
            (by simp only [UScalarTy.numBits]; omega) rfl)
        simp only [lift, hoff, bind_ok]
        let i10 : U64 := if offered > c.incarnation.send.max_window then offered else c.incarnation.send.max_window
        have hi10 : (if offered > c.incarnation.send.max_window then ok offered
            else ok c.incarnation.send.max_window) = ok i10 := by
          dsimp only [i10]; split <;> rfl
        rw [hi10, bind_ok]
        let cW : conn.Conn Bf Rn := { c with
          incarnation := { c.incarnation with
            has_rx_ack_window := true
            last_rx_ack_window := seg.window
            send := { c.incarnation.send with max_window := i10 } } }
        have hcmsW : ColdMaskSound cW := sound
        have huna_lt : cW.incarnation.send.una.val < ack.val := hpa'.1
        have hack_le : ack.val ≤ cW.incarnation.send.max.val := hpa'.2
        have hacked_u : min ack.val (match cW.incarnation.send.fin with
              | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
            max cW.incarnation.send.una.val (cW.incarnation.send.iss.val + 1) <
            2 ^ UScalarTy.Usize.numBits := by
          rw [UScalarTy.Usize_numBits_eq]
          have hmin : min ack.val (match cW.incarnation.send.fin with
                | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) ≤ ack.val :=
            Nat.min_le_left _ _
          have hmax : cW.incarnation.send.una.val ≤ max cW.incarnation.send.una.val (cW.incarnation.send.iss.val + 1) :=
            Nat.le_max_left _ _
          have h1 : cW.incarnation.send.una.val = c.send.una.val := rfl
          have h2 : cW.incarnation.send.max.val = c.send.max.val := rfl
          rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
        obtain ⟨self1, hadv, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hs1_ag,
          -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hs1_recv, -⟩ :=
          TcpLayerTopCloseArriveUnaSpec.advance_una_inner_total_spec
            mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
            (bufLaw laws) (runsLaw laws) cW ack seg.stamps false hcmsW wfTx hsacked issLo hissLim
            issUna huna_lt hack_le (Nat.le_of_lt maxLim) congWf rttCfg rttB hacked_u
        have hadv' : arrive.Conn.advance_una mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst cW ack seg.stamps = ok self1 := hadv
        rw [hceW _ _ _ _ i10 hEst.symm hi.symm hst.symm hf.symm, hadv', bind_ok]
        obtain ⟨c1, hc1, -⟩ := TcpLayerTopCloseArriveAckSpec.update_window_scaled_spec
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          self1 self1.incarnation.recv.next ack offered
        have htw_spec := TcpLayerTopCloseArriveAckSpec.take_window_spec
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          self1 c1 self1.incarnation.recv.next c.incarnation.send.una ack offered
          (Nat.le_of_lt huna_lt) hc1
        obtain ⟨self2, htw_run, hs2_recv, hs2_ag⟩ : ∃ self2,
            arrive.Conn.take_window mem.coreconvertAsRefSelf_BufferSliceU8Inst
              mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
              mem.coreconvertAsMutSelf_RunsSliceRunInst self1 self1.incarnation.recv.next
              c.incarnation.send.una ack offered = ok self2 ∧
            self2.incarnation.recv = c.incarnation.recv ∧
            self2.incarnation.agreed = c.incarnation.agreed := by
          by_cases hwl : c1.incarnation.send.wl1 = self1.incarnation.recv.next ∧
              c1.incarnation.send.wl2 = ack
          · have h1 := htw_spec.1 hwl
            obtain ⟨c1', hc1', hc1_eq, -⟩ := TcpLayerTopDataArriveCore.arrive_update_window_scaled_spec
              mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
              mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
              self1 self1.incarnation.recv.next ack offered
            rw [hc1] at hc1'; obtain rfl := Result.ok_injective hc1'
            exact ⟨c1, h1, by rw [hc1_eq]; exact hs1_recv, by rw [hc1_eq]; exact hs1_ag⟩
          · obtain ⟨w, -, hnz, hz⟩ := htw_spec.2 hwl
            obtain ⟨c1', hc1', hc1_eq, -⟩ := TcpLayerTopDataArriveCore.arrive_update_window_scaled_spec
              mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
              mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
              self1 self1.incarnation.recv.next ack offered
            rw [hc1] at hc1'; obtain rfl := Result.ok_injective hc1'
            by_cases hw0 : w.val = 0
            · have htw0 := hz hw0
              obtain ⟨z, hz_run, hz_eq, -, -, -⟩ := TcpLayerTopDataArriveAck.alive_zwp_acked_spec
                mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
                mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
                { c1 with incarnation.send := { c1.incarnation.send with window := w } }
              exact ⟨z, htw0.trans hz_run,
                by rw [hz_eq]; show c1.incarnation.recv = _; rw [hc1_eq]; exact hs1_recv,
                by rw [hz_eq]; show c1.incarnation.agreed = _; rw [hc1_eq]; exact hs1_ag⟩
            · exact ⟨{ c1 with incarnation.send := { c1.incarnation.send with window := w } },
                hnz hw0,
                by show c1.incarnation.recv = _; rw [hc1_eq]; exact hs1_recv,
                by show c1.incarnation.agreed = _; rw [hc1_eq]; exact hs1_ag⟩
        rw [htw_run, bind_ok]
        have hr_lt : ¬ (self2.incarnation.recv.next >= seq.LIMIT) := by
          intro hge
          have hv : seq.LIMIT.val ≤ self2.incarnation.recv.next.val := hge
          rw [hs2_recv] at hv
          exact Nat.not_le_of_gt hrecvLim hv
        have hs2_st : self2.incarnation.agreed.stamps = .Off := by rw [hs2_ag]; exact hst
        rw [hs2_st]
        simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, hr_lt]
        refine exists_bind_none (by
          obtain ⟨i12, hi12, -⟩ := TcpLayerTopDataFast.conn_unsent_spec
            mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst _
          exact ⟨i12, hi12⟩) (fun i12 => ?_)
        cases self2.incarnation.resend <;> cases self2.incarnation.keep_alive_owed <;>
          (simp only [bind_ok, uncurry_apply_pair]; split <;> exact ⟨_, rfl⟩)
      · exact hgen
    · exact hgen
  | On =>
    cases hss : seg.stamps with
    | none =>
      rw [hss] at hb5
      simp only [hEst, hf, hi, hst, hss, core.option.Option.is_some, Option.isSome_none, lift,
        bind_ok, uncurry_apply_pair, hi7]
      rw [hce _ _ _ _ hEst.symm hi.symm hst.symm hf.symm, hb5, bind_ok]
      simp only [not_true_eq_false, decide_false, Bool.or_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      exact hgen
    | some p =>
      rcases p with ⟨value, ecr⟩
      rw [hss] at hb5
      simp only [hEst, hf, hi, hst, hss, core.option.Option.is_some, Option.isSome_some, lift,
        bind_ok, uncurry_apply_pair, hi7]
      rw [hce _ _ _ _ hEst.symm hi.symm hst.symm hf.symm, hb5, bind_ok]
      simp only [Bool.true_or]
      split
      · obtain ⟨ack, hack, -⟩ := TcpLayerAcceptable.ok_of_spec
          (TcpLayerAcceptable.lift_seq_spec c.incarnation.send.una seg.ack
            (by change c.send.una.val < 2 ^ 62; omega))
        rw [hack, bind_ok]
        split
        · rename_i hpa
          have hpa' := hpa
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hpa'
          obtain ⟨offered, hoff, -, -⟩ := TcpLayerAcceptable.ok_of_spec
            (UScalar.ShiftLeft_spec (core.convert.num.FromU64U16.from seg.window)
              c.incarnation.agreed.send_shift (UScalar.size .U64)
              (by simp only [UScalarTy.numBits]; omega) rfl)
          simp only [lift, hoff, bind_ok]
          let i10 : U64 := if offered > c.incarnation.send.max_window then offered else c.incarnation.send.max_window
          have hi10 : (if offered > c.incarnation.send.max_window then ok offered
              else ok c.incarnation.send.max_window) = ok i10 := by
            dsimp only [i10]; split <;> rfl
          rw [hi10, bind_ok]
          let cW : conn.Conn Bf Rn := { c with
            incarnation := { c.incarnation with
              has_rx_ack_window := true
              last_rx_ack_window := seg.window
              send := { c.incarnation.send with max_window := i10 } } }
          have hcmsW : ColdMaskSound cW := sound
          have huna_lt : cW.incarnation.send.una.val < ack.val := hpa'.1
          have hack_le : ack.val ≤ cW.incarnation.send.max.val := hpa'.2
          have hacked_u : min ack.val (match cW.incarnation.send.fin with
                | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
              max cW.incarnation.send.una.val (cW.incarnation.send.iss.val + 1) <
              2 ^ UScalarTy.Usize.numBits := by
            rw [UScalarTy.Usize_numBits_eq]
            have hmin : min ack.val (match cW.incarnation.send.fin with
                  | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) ≤ ack.val :=
              Nat.min_le_left _ _
            have hmax : cW.incarnation.send.una.val ≤ max cW.incarnation.send.una.val (cW.incarnation.send.iss.val + 1) :=
              Nat.le_max_left _ _
            have h1 : cW.incarnation.send.una.val = c.send.una.val := rfl
            have h2 : cW.incarnation.send.max.val = c.send.max.val := rfl
            rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
          obtain ⟨self1, hadv, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hs1_ag,
            -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hs1_recv, -⟩ :=
            TcpLayerTopCloseArriveUnaSpec.advance_una_inner_total_spec
              mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
              mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
              (bufLaw laws) (runsLaw laws) cW ack (some (value, ecr)) false hcmsW wfTx hsacked issLo hissLim
              issUna huna_lt hack_le (Nat.le_of_lt maxLim) congWf rttCfg rttB hacked_u
          have hadv' : arrive.Conn.advance_una mem.coreconvertAsRefSelf_BufferSliceU8Inst
              mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
              mem.coreconvertAsMutSelf_RunsSliceRunInst cW ack (some (value, ecr)) = ok self1 := hadv
          rw [hceW _ _ _ _ i10 hEst.symm hi.symm hst.symm hf.symm, hadv', bind_ok]
          obtain ⟨c1, hc1, -⟩ := TcpLayerTopCloseArriveAckSpec.update_window_scaled_spec
            mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
            self1 self1.incarnation.recv.next ack offered
          have htw_spec := TcpLayerTopCloseArriveAckSpec.take_window_spec
            mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
            self1 c1 self1.incarnation.recv.next c.incarnation.send.una ack offered
            (Nat.le_of_lt huna_lt) hc1
          obtain ⟨self2, htw_run, hs2_recv, hs2_ag⟩ : ∃ self2,
              arrive.Conn.take_window mem.coreconvertAsRefSelf_BufferSliceU8Inst
                mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
                mem.coreconvertAsMutSelf_RunsSliceRunInst self1 self1.incarnation.recv.next
                c.incarnation.send.una ack offered = ok self2 ∧
              self2.incarnation.recv = c.incarnation.recv ∧
              self2.incarnation.agreed = c.incarnation.agreed := by
            by_cases hwl : c1.incarnation.send.wl1 = self1.incarnation.recv.next ∧
                c1.incarnation.send.wl2 = ack
            · have h1 := htw_spec.1 hwl
              obtain ⟨c1', hc1', hc1_eq, -⟩ := TcpLayerTopDataArriveCore.arrive_update_window_scaled_spec
                mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
                mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
                self1 self1.incarnation.recv.next ack offered
              rw [hc1] at hc1'; obtain rfl := Result.ok_injective hc1'
              exact ⟨c1, h1, by rw [hc1_eq]; exact hs1_recv, by rw [hc1_eq]; exact hs1_ag⟩
            · obtain ⟨w, -, hnz, hz⟩ := htw_spec.2 hwl
              obtain ⟨c1', hc1', hc1_eq, -⟩ := TcpLayerTopDataArriveCore.arrive_update_window_scaled_spec
                mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
                mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
                self1 self1.incarnation.recv.next ack offered
              rw [hc1] at hc1'; obtain rfl := Result.ok_injective hc1'
              by_cases hw0 : w.val = 0
              · have htw0 := hz hw0
                obtain ⟨z, hz_run, hz_eq, -, -, -⟩ := TcpLayerTopDataArriveAck.alive_zwp_acked_spec
                  mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
                  mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
                  { c1 with incarnation.send := { c1.incarnation.send with window := w } }
                exact ⟨z, htw0.trans hz_run,
                  by rw [hz_eq]; show c1.incarnation.recv = _; rw [hc1_eq]; exact hs1_recv,
                  by rw [hz_eq]; show c1.incarnation.agreed = _; rw [hc1_eq]; exact hs1_ag⟩
              · exact ⟨{ c1 with incarnation.send := { c1.incarnation.send with window := w } },
                  hnz hw0,
                  by show c1.incarnation.recv = _; rw [hc1_eq]; exact hs1_recv,
                  by show c1.incarnation.agreed = _; rw [hc1_eq]; exact hs1_ag⟩
          rw [htw_run, bind_ok]
          have hr_lt : ¬ (self2.incarnation.recv.next >= seq.LIMIT) := by
            intro hge
            have hv : seq.LIMIT.val ≤ self2.incarnation.recv.next.val := hge
            rw [hs2_recv] at hv
            exact Nat.not_le_of_gt hrecvLim hv
          have hs2_st : self2.incarnation.agreed.stamps = .On := by rw [hs2_ag]; exact hst
          obtain ⟨ts', rc', hts_step⟩ := arrive_open_ts_step_total self2 value
          rw [hs2_st]
          simp only [hts_step, bind_ok, uncurry_apply_pair, hr_lt, ↓reduceIte]
          refine exists_bind_none (by
            obtain ⟨i12, hi12, -⟩ := TcpLayerTopDataFast.conn_unsent_spec
              mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
              mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst _
            exact ⟨i12, hi12⟩) (fun i12 => ?_)
          cases self2.incarnation.resend <;> cases self2.incarnation.keep_alive_owed <;>
            (simp only [bind_ok, uncurry_apply_pair]; split <;> exact ⟨_, rfl⟩)
        · exact hgen
      · exact hgen

private theorem arrive_open_sync_total_fallback
    (c : conn.Conn Bf Rn) (seg : arrive.Seg) (bytes : Slice U8)
    (hopen : IsOpenDataState c.state)
    (hnotfast : ¬ (c.state = .Established ∧ c.incarnation.send.fin = .None ∧ c.incarnation.idle = .Off))
    (hgen : ∃ final, arrive.Conn.arrive_open_general mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c seg bytes = ok (.None, final)) :
    ∃ final, arrive.Conn.arrive_open mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c seg bytes = ok (.None, final) := by
  unfold arrive.Conn.arrive_open
  obtain ⟨i7, hi7, -⟩ := TcpLayerArrive.wire_val c.incarnation.recv.next
  obtain ⟨b5, hb5, -⟩ := TcpLayerTopHandshakeSynRecvSpecs.paws_rejects_fields_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    c seg.flags seg.stamps
  have hce : ∀ (s : conn.State) (i8 : conn.Idle) (s1 : conn.Stamps) (f : conn.Fin),
      s = c.incarnation.state → i8 = c.incarnation.idle →
      s1 = c.incarnation.agreed.stamps → f = c.incarnation.send.fin →
      ({ c with incarnation := { c.incarnation with
          state := s, idle := i8,
          agreed := { c.incarnation.agreed with stamps := s1 },
          send := { c.incarnation.send with fin := f } } } : conn.Conn Bf Rn) = c := by
    intro s i8 s1 f hs' hi' hst' hf'; subst hs' hi' hst' hf'; rfl
  dsimp only at hce
  rcases open_cases hopen with hs | hs | hs | hs
  · cases hf : c.incarnation.send.fin with
    | None =>
      cases hi : c.incarnation.idle with
      | Off => exact absurd ⟨hs, hf, hi⟩ hnotfast
      | On =>
        cases hst : c.incarnation.agreed.stamps <;>
          (simp only [hs, hf, hi, hst, lift, bind_ok, uncurry_apply_pair, hi7];
           rw [hce _ _ _ _ hs.symm hi.symm hst.symm hf.symm, hb5, bind_ok];
           simp only [Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]; exact hgen)
    | Queued =>
      cases hi : c.incarnation.idle <;> cases hst : c.incarnation.agreed.stamps <;>
        (simp only [hs, hf, hi, hst, lift, bind_ok, uncurry_apply_pair, hi7];
         rw [hce _ _ _ _ hs.symm hi.symm hst.symm hf.symm, hb5, bind_ok];
         simp only [Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]; exact hgen)
    | Sent a =>
      cases hi : c.incarnation.idle <;> cases hst : c.incarnation.agreed.stamps <;>
        (simp only [hs, hf, hi, hst, lift, bind_ok, uncurry_apply_pair, hi7];
         rw [hce _ _ _ _ hs.symm hi.symm hst.symm hf.symm, hb5, bind_ok];
         simp only [Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]; exact hgen)
  · cases hf : c.incarnation.send.fin <;> cases hi : c.incarnation.idle <;>
      cases hst : c.incarnation.agreed.stamps <;>
      (simp only [hs, hf, hi, hst, lift, bind_ok, uncurry_apply_pair, hi7];
       rw [hce _ _ _ _ hs.symm hi.symm hst.symm hf.symm, hb5, bind_ok];
       simp only [Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]; exact hgen)
  · cases hf : c.incarnation.send.fin <;> cases hi : c.incarnation.idle <;>
      cases hst : c.incarnation.agreed.stamps <;>
      (simp only [hs, hf, hi, hst, lift, bind_ok, uncurry_apply_pair, hi7];
       rw [hce _ _ _ _ hs.symm hi.symm hst.symm hf.symm, hb5, bind_ok];
       simp only [Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]; exact hgen)
  · cases hf : c.incarnation.send.fin <;> cases hi : c.incarnation.idle <;>
      cases hst : c.incarnation.agreed.stamps <;>
      (simp only [hs, hf, hi, hst, lift, bind_ok, uncurry_apply_pair, hi7];
       rw [hce _ _ _ _ hs.symm hi.symm hst.symm hf.symm, hb5, bind_ok];
       simp only [Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]; exact hgen)

/-- **Totality of `arrive.Conn.arrive_open`** on any open data row
(`Established`, `FinWait1`, `FinWait2`, `CloseWait`), including both
header-predicted branches (`PredData` and `PredAck`). -/
theorem arrive_open_sync_total
    {last : Option (Inc Msg)} {l : List (CallsEv Msg)} {nm : Nat}
    (c : conn.Conn Bf Rn) (seg : arrive.Seg) (bytes : Slice U8)
    (hopen : IsOpenDataState c.state)
    (wf : TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf laws config last l nm c)
    (sound : ColdMaskSound c)
    (fit : seg.at.val + seg.text.val ≤ bytes.length)
    (text : seg.text.val ≤ 65535) :
    ∃ final, arrive.Conn.arrive_open mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c seg bytes = ok (.None, final) := by
  have h4t : HasFourTuple c.state := open_four hopen
  have hwf0 := wf
  unfold TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf at wf
  obtain ⟨wfRx, wfTx, -, -, -, -, hsacked, -, -, -, -, -, -, -, -, bounds⟩ := wf
  obtain ⟨issLo, issUna, unaNext, nextMax, maxLim, span, -, -, sendShift, -, -, -, recvEdge,
    -, -, edgeLim, rttCfg, rttB, -, -, -, -, -, -, -, congWf, -⟩ := bounds h4t
  have unaMax := unaNext.trans nextMax
  have hlimv : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
  have hrecvLim : c.recv.next.val < seq.LIMIT.val := by omega
  have hgen : ∃ final, arrive.Conn.arrive_open_general mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c seg bytes = ok (.None, final) := by
    rw [TcpLayerTopDataGeneralPredictedGeneral.arrive_open_general_eq]
    exact TcpLayerTopCloseArriveTotal.arrive_open_general_with_sync_total_spec
      (mem := mem) (laws := laws) c seg bytes
      (Array.repeat 4#usize { left := 0#u32, right := 0#u32 }) 0#u8 false
      (open_data_sync_state hopen) hwf0 sound fit text
  by_cases hfast : c.state = .Established ∧ c.incarnation.send.fin = .None ∧ c.incarnation.idle = .Off
  · obtain ⟨hEst, hf, hi⟩ := hfast
    by_cases htpos : seg.text > 0#usize
    · exact arrive_open_sync_total_est_data c seg bytes hEst hf hi htpos
        wfRx wfTx sendShift hrecvLim fit text hgen
    · exact arrive_open_sync_total_est_ack c seg bytes hEst hf hi htpos
        wfTx hsacked sound issLo issUna unaMax maxLim span sendShift hrecvLim rttCfg rttB congWf hgen
  · exact arrive_open_sync_total_fallback c seg bytes hopen hfast hgen

/-- On any open data row, `arrive_open_with` completes with `.None` and agrees
with `arrive_open_general_with` using `(runSack, runSackLen, if sackUsed then ce else false)`
— covering both SACK/CE and plain/header-predicted segments uniformly. -/
theorem arrive_open_with_sync_total_general
    {last : Option (Inc Msg)} {l : List (CallsEv Msg)} {nm : Nat}
    {a : Agreed} {p : List Event} {rs : ReceiveState}
    (c : conn.Conn Bf Rn) (decoded : fictionet_proto_tcp.segment.Decoded)
    (seg : arrive.Seg) (bytes : Slice U8) (ends : conn.Ends) (ce : Bool) (now : U64)
    (hopen : IsOpenDataState c.state)
    (wf : TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf laws config last l nm c)
    (sound : ColdMaskSound c)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c a p rs)
    (hsyn : c.state = .Established → c.send.una ≠ c.send.iss)
    (fit : seg.at.val + seg.text.val ≤ bytes.length)
    (text : seg.text.val ≤ 65535) :
    ∃ final,
      arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c decoded seg bytes ends ce now = ok (.None, final) ∧
      arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c seg bytes
        (runSack c decoded seg ce) (runSackLen c decoded seg ce)
        (if sackUsed c decoded seg ce then ce else false) = ok (.None, final) := by
  rw [TcpLayerTopDataGeneralRowWith.arrive_open_with_open_spec _ _ _ _ c decoded seg bytes ends
    ce now (open_data_state_ne hopen).2.1 (.inl (open_data_state_ne hopen).2.2.2.1)]
  by_cases hsel : (((match c.incarnation.agreed.sack with | .On => true | .Off => false) &&
        decide (decoded.options.sack_len > 0#u8) && ((seg.flags &&& arrive.ACK) != 0#u8)) ||
      (ce && (match c.incarnation.agreed.ecn with | .On => true | .Off => false))) = true
  · have hsu : sackUsed c decoded seg ce = true := hsel
    obtain ⟨final, hrun⟩ := TcpLayerTopCloseArriveTotal.arrive_open_general_with_sync_total_spec
      (mem := mem) (laws := laws) c seg bytes decoded.options.sack decoded.options.sack_len ce
      (open_data_sync_state hopen) wf sound fit text
    refine ⟨final, ?_, ?_⟩
    · split_ifs with hc
      · exact hrun
      · exact absurd hsel hc
    · simp only [runSack, runSackLen, hsu, ↓reduceIte]; exact hrun
  · have hselF : (((match c.incarnation.agreed.sack with | .On => true | .Off => false) &&
        decide (decoded.options.sack_len > 0#u8) && ((seg.flags &&& arrive.ACK) != 0#u8)) ||
      (ce && (match c.incarnation.agreed.ecn with | .On => true | .Off => false))) = false :=
      Bool.eq_false_iff.mpr hsel
    have hsu : sackUsed c decoded seg ce = false := hselF
    obtain ⟨final, hopen_run⟩ := arrive_open_sync_total c seg bytes hopen wf sound fit text
    have hgen_run := TcpLayerTopDataGeneralPredictedStep.arrive_open_general_of_env
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      c final .None seg bytes env hsyn text hopen_run
    refine ⟨final, ?_, ?_⟩
    · split_ifs with hc
      · exact absurd hc hsel
      · exact hopen_run
    · simp only [runSack, runSackLen, hsu, Bool.false_eq_true, ↓reduceIte]; exact hgen_run

/-- Row-level processed-segment interface for Phase 2 (`hasFin = false`) open
data rows (`Established`, `FinWait1`, `FinWait2`, `CloseWait`), mirroring
`TcpLayerTopCloseArrivePeerFin.PeerFinGoStep`. -/
def OpenDataGoStep : Prop :=
  ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg}
    {bytes : Slice U8} {netR : fictionet_proto_tcp.segment.Network}
    {decoded : fictionet_proto_tcp.segment.Decoded},
    TcpTopRel mem laws config key s l h →
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
    RowsInv mem laws config key s cs l → NotBeforeInv mem laws s cs l → DueInv mem laws s cs l →
    SlotSome mem s at_ c → IsOpenDataState c.state →
    cs (slotRecordId at_ c) = init ++ [inc] →
    RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc →
    OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs →
    TcpLayerTopDataGeneralEnvTrace.CrossingOffers c inc.agreed inc.proto →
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
    rxVerd c arv.segment ≠ .rejectSendAck → rxVerd c arv.segment ≠ .dropMissingTs →
    arv.segment.header.flags.rst = false → arv.segment.header.flags.syn = false →
    arv.segment.header.flags.ack = true →
    arv.segment.header.flags.fin = false →
    (TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false ∧
      TcpLayerTopDataGeneralOpenBranch.ChecksPass mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c sg) →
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
      let x := TcpLayerTopDataGeneralRx.openRx c c.now.val bts arv .process ceHon q samp
      TcpLayerTopDataGeneralGo.ProcOut mem laws config key s' cs l
        ((tcpHostForm config.receive_bytes key).clock l now) at_ c c' init inc x m rest inc' urg

/-- Factored `OpenDataGoInputs` for Phase 2 (`hasFin = false`) open data rows,
mirroring `TcpLayerTopCloseArrivePeerFin.PeerFinGoInputs`. -/
def OpenDataGoInputs : Prop :=
  ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg}
    {bytes : Slice U8} {netR : fictionet_proto_tcp.segment.Network}
    {decoded : fictionet_proto_tcp.segment.Decoded},
    TcpTopRel mem laws config key s l h →
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
    RowsInv mem laws config key s cs l → NotBeforeInv mem laws s cs l → DueInv mem laws s cs l →
    SlotSome mem s at_ c → IsOpenDataState c.state →
    cs (slotRecordId at_ c) = init ++ [inc] →
    RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc →
    OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0 →
    TcpLayerTopDataGeneralEnvTrace.CrossingOffers c inc.agreed inc.proto →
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
    rxVerd c arv.segment ≠ .rejectSendAck → rxVerd c arv.segment ≠ .dropMissingTs →
    arv.segment.header.flags.rst = false → arv.segment.header.flags.syn = false →
    arv.segment.header.flags.ack = true →
    arv.segment.header.flags.fin = false →
    (TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false ∧
      TcpLayerTopDataGeneralOpenBranch.ChecksPass mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c sg) →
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
      let es : List (Entry Msg) := TcpLayerTopDataGeneralGoAdvReact.burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs
      let rest : List (CallsEv Msg) :=
        TcpLayerTopDataGeneralGoAdvReact.advRest (slotRecordId at_ c) x.t optRtt optUrg optCong emitCwndRed rs
      let inc' := TcpLayerTopDataGeneralGoLog.procInc inc (Entry.received x m :: es)
      let l' := l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest
      ReceiveQueueOk inc.agreed inc.proto x ∧
      (∀ sample, samp = some sample →
        tsOkNow inc.agreed inc.proto = true ∧ acksNew inc.agreed inc.proto x = true ∧
        ∃ v ∈ arv.segment.tsValues, TcpLayerTopDataGeneralRx.rxTsVal c arv.segment = some v.1 ∧
          sample = (tcpLocalConfigOf config.receive_bytes key).tsValue net
            arv.segment.header.dstPort arv.segment.header.srcPort c.now.val - v.2) ∧
      TcpLayerTopDataGeneralGoAdvReact.CrossingAckCompatible inc.agreed inc.proto x ∧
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
      TcpLayerTopDataGeneralGoAdvReact.AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net
        inc.agreed (entries inc.log) x m optRtt optUrg optCong emitCwndRed ∧
      (∀ e ∈ rs, TcpLayerTopDataGeneralGoReact.Reaction e ∧ e.time = c.now.val) ∧
      TcpLayerTopDataGeneralGoReact.ReactionStep config.receive_bytes key net inc.agreed
        inc.start.isReopened
        (entries inc.log ++ Entry.received x m ::
          TcpLayerTopDataGeneralGoAdvReact.burstEs c.now.val optRtt optUrg optCong emitCwndRed)
        rs ∧
      c'.generation = c.generation ∧ c'.ends = c.ends ∧
      c'.state ≠ .Closed ∧ c'.state ≠ .Listen ∧ c'.now = c.now ∧
      (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
        (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      c'.retrans.negative_advice_owed = c.retrans.negative_advice_owed ∧
      (optUrg = none →
        c'.reports.pending = c.reports.pending ∧ rowPendingReports c' = rowPendingReports c) ∧
      (∀ n, optUrg = some n → TcpLayerTopDataGeneralGo.UrgentSet c c' n) ∧
      TcpLayerTopDataGeneralProcRow.ProcRowOk mem laws config key s' l' at_ c' inc'

/-- Build `OpenDataGoStep` from `OpenDataGoInputs` through
`go_slice_reads_open_compatible` and `procOut_of_adv`. -/
theorem openDataGoStep_of_inputs (inputs : OpenDataGoInputs) : OpenDataGoStep := by
  intro M Bf Rn Rw Ow mem laws config key s s' cs l h now at_ c c2 c' init inc rs0 net bts arv m sg
    bytes netR decoded
    hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0 env offers hnow hrecv hdec hsg hbts hrep hdisc hnc
    hnet hloc hdst hsrc hret hv1 hv2 hrst hsyn hack hfin hchecks hingress hact hgo hrun hclk howed hstart hlen
    hkey hturn hrepo hadvo hdm hda hcnt hother hat
  obtain ⟨q, samp, optRtt, optUrg, optCong, emitCwndRed, rs, hrq, hsamp, hcompat,
    hurg_ok, hurg_new, hreact, hrs, hstep, gen, ends, hnc', hnl', clk, defbit, adv, hnone, hsome, hok⟩ :=
    inputs hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0 env offers hnow hrecv hdec hsg hbts hrep hdisc
      hnc hnet hloc hdst hsrc hret hv1 hv2 hrst hsyn hack hfin hchecks hingress hact hgo hrun hclk
      howed hstart hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat
  have hfresh := TcpLayerTopDataGeneralGoAckInputs.old_ack_deadlines (now := now)
    hrel hR hRows hslot (open_data_state_ne hst).1 hcs_nm hmatch0
  have hft : HasFourTuple c.state := open_data_has_four_tuple hst
  have hmem : inc ∈ cs (slotRecordId at_ c) := by
    rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _)
  let x := TcpLayerTopDataGeneralRx.openRx c c.now.val bts arv .process (arv.ce && ecnOn c) q samp
  have hrecvx : RecvOk net (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x :=
    TcpLayerTopDataGeneralGoTextRecv.recvOk_go config.receive_bytes key net env c.now.val bts arv
      hrecv rfl hdisc hv2 hrst hsyn hack arv.ce (fun h0 => h0) (fun h0 _ => h0)
      (fun h0 => (hmatch0.ecn_sync hft).2.2.1 h0 env.peer_syn) q samp (hact _ _ _) hrq hsamp
  have hla : lastAck inc.agreed inc.proto = true → ourFinAcked inc.agreed inc.proto = false := by
    intro hla_true
    have h0 := (hmatch0.state_sync hft).2.2.1
    cases hstEq : c.state with
    | Established | FinWait1 | FinWait2 | CloseWait =>
      rw [hstEq] at h0; rw [hla_true] at h0; cases h0
    | _ => simp [IsOpenDataState, hstEq] at hst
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
  obtain ⟨hreads, -⟩ := TcpLayerTopDataGeneralGoAdvReact.go_slice_reads_open_compatible
    config.receive_bytes key net (bufLaw laws) (runsLaw laws) (optUrg := optUrg) (rs := rs)
    hR hcs_nm env hmatch0 hcompat hla hnet hrecvx rfl hsyn hchallenge hurg_ok hurg_new
    (connectionPortsOk_snoc_rx hR hmatch0.in_names hmem ⟨hdst, hsrc⟩) htimeH
    (hloc.trans (TcpLayerTopRecoverable.network_localAddress hnet).symm) hret ⟨hdst, hsrc, hloc⟩
    hdispatch hreact hrs hstep
  exact ⟨arv.ce && ecnOn c, q, samp, _, _, optUrg,
    TcpLayerTopDataGeneralGoAdvReact.procOut_of_adv (x := x) (m := m)
      (optRtt := optRtt) (optUrg := optUrg) (optCong := optCong)
      (emitCwndRed := emitCwndRed) (rs := rs) hrel hR hRows hcs_nm hmatch0 hnow rfl hsyn hfresh hrs
      hreads gen ends hnc' hnl' clk defbit adv hnone hsome hok⟩

/-- **Complete discharge of `dataStillDue`** on a tick-fixed open data row
(`hclk : base.clock.val ≤ effective.val`, `hfixed : TickRun ... row effective row`,
`hper : row.timers.persist ≤ effective ∧ row.timers.persist < seq.FAR`,
`DestinationUnicast b`) across all four open data states (`Established`,
`FinWait1`, `FinWait2`, `CloseWait`) from `challengeCountOk`,
`openDataGoInputs`, and `unaIssCrossingOffers`. -/
theorem dataStillDue_of_open_go
    (challengeCountOk : ∀ (L : List (CallsEv Msg)) (nm : Nat) (row : conn.Conn Bf Rn) (inc : Inc Msg),
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm row inc →
      row.incarnation.challenge.count.val ≤ TcpLayerTopDataRfcRx.challengeCountSince
        (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log)
        row.incarnation.challenge.window_ms.val)
    (openDataGoInputs : OpenDataGoInputs)
    (unaIssCrossingOffers : ∀ {s : Tcp M Bf Rn Rw Ow} (now : U64) (row : conn.Conn Bf Rn)
      (L : List (CallsEv Msg)) (nm : Nat) (inc : Inc Msg),
      (row.state = .Closing ∨ row.state = .FinWait1) →
      row.send.una = row.send.iss →
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm
        { row with now := arrivalClock s now } inc →
      TcpLayerTopDataGeneralEnvTrace.CrossingOffers
        { row with now := arrivalClock s now } inc.agreed inc.proto) :
    ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopRel mem laws config key s l h →
      ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
        src dst net bytes sy (ce : Bool) base effective at_ row,
        let r := tcpHostForm config.receive_bytes key
        let t := r.clock l now
        let prelude : List (CallsEv Msg) := if ce then [] else [.clockTick t]
        b = .Upward (.Transport proto dg) →
        fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
        network_of src dst = ok (some net) →
        fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
        syns_of dg = ok sy → ce_of net dg = ok ce →
        DestinationUnicast b →
        base.clock.val ≤ effective.val →
        TcpTopRel mem laws config key base (l ++ prelude) h →
        r.clock (l ++ prelude) effective = t →
        TargetsRow mem base b at_ row false → IsOpenDataState row.state →
        TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row effective row →
        (row.timers.persist.val ≤ effective.val ∧ row.timers.persist.val < seq.FAR.val) →
        ∃ i after es, Tcp.take_general mem base net bytes sy ce effective = ok (.Row i, after) ∧
          TcpTopRel mem laws config key after ((l ++ prelude) ++ es) (h ++ [.below b]) ∧
          r.At t es ∧ OnTime r (l ++ prelude) es t t := by
  intro s l h now b _ proto dg src dst net bytes sy ce base effective at_ row
    r t prelude hb_eq haddr hnet hbytes hsy hce unicast hclk_le relP clockP targets openRow hfixed hper
  let L1 : List (CallsEv Msg) := l ++ prelude
  have hce_eq : ce = dgCeBit dg :=
    Result.ok_injective (hce.symm.trans (ce_of_eq_dgCeBit haddr hnet))
  subst hce_eq
  obtain ⟨cs, hR, hRows, hNb, hDue⟩ := relP.witness
  have h4t : HasFourTuple row.state := open_four openRow
  -- Unpack `targets` and unify with `proto, dg, src, dst, net, bytes, sy`
  obtain ⟨p', d', a', z', n', bs', decoded, sy', hb', ha', hn', hd', hdec, hsy', hign, hfind, hslot,
    hfin_eq⟩ := targets
  rw [hb_eq] at hb'; injection hb' with hu; injection hu with _ hdg; subst hdg
  rw [haddr] at ha'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective ha')
  rw [hnet] at hn'; obtain rfl := Option.some.inj (Result.ok_injective hn')
  rw [hbytes] at hd'; obtain rfl := Result.ok_injective hd'
  rw [hsy] at hsy'; obtain rfl := Result.ok_injective hsy'
  -- Prove `row.now = effective` from `hper` + `hfixed` + `output_tick_spec`
  have hwake_eq := hNb.timers_wake_eq at_ row hslot
  have hdue : row.timers.wake.val ≤ effective.val ∧ row.timers.wake.val < seq.FAR.val := by
    have : row.timers.wake.val ≤ row.timers.persist.val := by rw [hwake_eq]; omega
    omega
  have hwf := TcpLayerTopHandshakeSynRecvEndNextDefs.slotWf_of_rowsInv hRows hslot
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, a17, a18, _, _, _, _, _, _,
    _, a26, _⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h4t
  have hns : ({ row with now := if effective > row.now then effective else row.now } : conn.Conn Bf Rn).incarnation.state
      ≠ .SynReceived := (open_ne openRow).2.2.1
  have htc : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      ({ row with now := if effective > row.now then effective else row.now } : conn.Conn Bf Rn)
      effective = ok row := by
    unfold TickRun at hfixed
    simp only [show ((row.timers.wake.val ≤ effective.val ∧ row.timers.wake.val < seq.FAR.val) ∨
      (effective = seq.FAR ∧ row.incarnation.tw_at_far = true)) from Or.inl hdue, ↓reduceIte] at hfixed
    exact hfixed
  obtain ⟨cT, htc', -, -, -, -, -, -, -, -, -, -, hnow_cT, -⟩ :=
    TcpLayerTopDataTick.output_tick_spec (bufLaw laws) (runsLaw laws)
      ({ row with now := if effective > row.now then effective else row.now } : conn.Conn Bf Rn)
      effective hns hwf.2.1 hwf.1 a26.1 a17 a18
  have hcT_eq : cT = row := TcpLayerArrive.ok_inj (htc'.symm.trans htc)
  subst cT
  have hrow_le_eff : row.now.val ≤ effective.val :=
    Nat.le_trans (relP.clock_inv.row_now_le at_ row hslot) hclk_le
  have hnow_eq : row.now = effective := by
    apply UScalar.eq_of_val_eq
    have hstep_v : ({ row with now := if effective > row.now then effective else row.now } : conn.Conn Bf Rn).now.val
        = effective.val := by
      show (if effective > row.now then effective else row.now).val = effective.val
      by_cases hgt : effective > row.now
      · simp only [hgt, ↓reduceIte]
      · have hnotlt : ¬ (row.now.val < effective.val) := hgt
        simp only [hgt, ↓reduceIte]; omega
    rw [hnow_cT, hstep_v]; exact Nat.max_self _
  have htw : row.incarnation.tw_at_far = false :=
    (hNb.time_wait_only at_ row hslot (open_ne openRow).2.1).2
  have hrowTick : TcpLayerTopDataGeneralRowWith.rowTick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row effective = ok row :=
    rowTick_of_tickRun_fixed _ _ _ _ row effective hnow_eq htw hfixed
  have heff_t : effective.val = t := by
    rw [← clockP]
    unfold Machines.Rfc.clock
    rw [← relP.clock_inv.clock_eq]
    omega
  have hnow0 : row.now.val = r.clock L1 effective := by rw [clockP, hnow_eq, heff_t]
  -- Extract record and `OpenEnv` on `(base, L1, row)`
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    inc, hlast, hmatch, _⟩ := (hRows.slot_wf at_ row hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h4t
  obtain ⟨init, hcs_eq⟩ : ∃ init, cs (slotRecordId at_ row) = init ++ [inc] := by
    cases h0 : cs (slotRecordId at_ row) with
    | nil => rw [h0] at hlast; simp at hlast
    | cons a rest =>
      rw [h0] at hlast
      have hne : (a :: rest) ≠ [] := List.cons_ne_nil _ _
      rw [List.getLast?_eq_some_getLast hne] at hlast
      obtain rfl := Option.some.inj hlast
      exact ⟨(a :: rest).dropLast, (List.dropLast_append_getLast hne).symm⟩
  have hst6 := open_data_state6 (st := row.state) openRow
  have hco : TcpLayerTopDataGeneralEnvTrace.CrossingOffers row inc.agreed inc.proto := by
    by_cases hu : row.send.una = row.send.iss
    · have hfw1 : row.state = .FinWait1 := by
        rcases (hRows.syn_una_iss_sync at_ row hslot h4t).2 hu with h0 | h0 | h0 | h0
        · rw [h0] at openRow; cases openRow
        · rw [h0] at openRow; cases openRow
        · exact h0
        · rw [h0] at openRow; cases openRow
      have harr1 : arrivalClock base effective = effective := by
        unfold arrivalClock
        by_cases hgt : effective > base.clock
        · simp only [hgt, ↓reduceIte]
        · have hnotlt : ¬ (base.clock.val < effective.val) := hgt
          simp only [hgt, ↓reduceIte]; exact UScalar.eq_of_val_eq (by omega)
      have hrow_eq : ({ row with now := arrivalClock base effective } : conn.Conn Bf Rn) = row := by
        rw [harr1, ← hnow_eq]
      simpa only [hrow_eq] using
        unaIssCrossingOffers (s := base) effective row L1 (slotRecordId at_ row) inc (.inr hfw1) hu
          (by simpa only [hrow_eq] using hmatch)
    · obtain ⟨_, hiss_una, _, _, _⟩ :=
        (hRows.slot_wf at_ row hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h4t
      have hiss_lt_una : row.send.iss.val < row.send.una.val := by
        rcases Nat.lt_or_eq_of_le hiss_una with hlt | heq
        · exact hlt
        · exact absurd (UScalar.eq_of_val_eq heq.symm) hu
      have hph : phase inc.agreed inc.proto = .synchronized := by
        rw [hmatch.phase_eq]; exact open_data_rowPhase (c := row) openRow
      have hpeer := TcpLayerTopDataGeneralEnv.peerSyn_of_sync _ _ hph
      have hsynack := (hmatch.snd_sync h4t (by omega)).2.2.2.1
      have hest : established inc.agreed inc.proto = true := by
        unfold established; rw [hpeer, hsynack]; simp [hiss_lt_una]
      intro hne; rw [hest] at hne; cases hne
  obtain ⟨rs, env⟩ := TcpLayerTopDataGeneralEnv.openEnv_of_slot hRows hslot hst6 hmatch
    (TcpLayerTopDataGeneralEnvTrace.envTrace_of_slot_of_crossingOffers hRows hR hslot hst6
      hlast hmatch hco)
  -- Addresses, ports, segment, and `FIN = false`
  obtain ⟨hdp_eq, hsp_eq, hnet_m⟩ := find_for_conn_ends mem base net decoded.fields.source_port
    decoded.fields.destination_port at_ row hfind hslot h4t
  have hnet_m_sym : NetMatches net row.ends.network := by
    cases h1 : net <;> cases h2 : row.ends.network <;> rw [h1, h2] at hnet_m <;>
      unfold NetMatches at hnet_m ⊢ <;> first | exact False.elim hnet_m | exact ⟨hnet_m.2.symm, hnet_m.1.symm⟩
  obtain ⟨_, _, _, haddr0, hnet0, _, _, hfam⟩ := dg_addresses_ok dg
  rw [haddr] at haddr0; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective haddr0)
  rw [hnet] at hnet0; obtain rfl := Option.some.inj (Result.ok_injective hnet0)
  obtain ⟨hrem_a, hloc_a, hnet_pair⟩ := pair_addrs_and_network_of_match hfam hnet_m_sym
  have hpair_eq : endsToPair row.ends = inc.pair := hmatch.pair_eq h4t
  rw [hpair_eq] at hrem_a hloc_a hnet_pair
  obtain ⟨_, hlen_max, _, h4do, _⟩ := decode_received_ok_hdr_facts hdec
  obtain ⟨sg, hseg, -, -, hseg_fl, -, -, hseg_at, hseg_text, -⟩ := seg_of_spec decoded bytes h4do
  have hign_seg : syn_ignored sg.flags sy net = ok false := by rw [hseg_fl]; exact hign
  obtain ⟨hrecv, hrep, hsr, hsrcp, hdstp⟩ := takeSeg_facts hdec hseg
  let segSpec : Segment := TcpLayerTopDataGeneralGoHost.takeSeg hdec
  let arv : Arrival := dgArrival dg net segSpec
  let m : RecvMore := { localAddress := toAddr dst, ipOptions := [] }
  have hloc_port : arv.segment.header.dstPort = inc.pair.localSocket.port := by
    rw [← hpair_eq]; change segSpec.header.dstPort = _; rw [hdstp]; unfold endsToPair; rw [hdp_eq]
  have hrem_port : arv.segment.header.srcPort = inc.pair.remoteSocket.port := by
    rw [← hpair_eq]; change segSpec.header.srcPort = _; rw [hsrcp]; unfold endsToPair; rw [hsp_eq]
  have hfl : segSpec.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val := hsr.flags
  have hfin_arv : arv.segment.header.flags.fin = false := by
    change segSpec.header.flags.fin = false
    rw [hfl, hseg_fl]
    have h1 := TcpLayerArrive.has_fin decoded.fields.flags
    rw [TcpLayerTopCloseArriveSpec.arrive_has_spec] at h1
    have h0 : ((decoded.fields.flags &&& arrive.FIN) != 0#u8) = false := by
      apply Bool.eq_false_iff.mpr
      intro ht
      have hne : (decoded.fields.flags &&& arrive.FIN) ≠ 0#u8 := bne_iff_ne.mp ht
      have hv : (decoded.fields.flags.val &&& arrive.FIN.val) = 0 := by
        have hf := hfin_eq.symm
        simp only [bne_eq_false_iff_eq] at hf
        exact hf
      apply hne; apply UScalar.eq_of_val_eq; rw [UScalar.val_and]; exact hv
    rw [h0] at h1
    exact (Result.ok_injective h1).symm
  obtain ⟨hdis_f, hsyn_lg⟩ := syn_ignored_false_facts hsy hign_seg hfl
  have hdisc : (discardsSyn arv ||
      (arv.segment.header.flags.syn && (netSwap (TcpSegmentRfc.netOf net)).localGroup)) = false := by
    change (discardsSyn arv ||
      (segSpec.header.flags.syn && (TcpLayerTopCloseArriveUntaken.netSwap (TcpSegmentRfc.netOf net)).localGroup)) = false
    rw [hdis_f, hsyn_lg]; rfl
  have hnc : ∀ x : Rx, x.arrival = arv → crossingSynAck inc.proto x = false :=
    fun x _ => crossingSynAck_false_of_synchronized inc.agreed inc.proto x env.phase
  have hnd : Lookup.discardsIngress arv = false := by
    change (_ || discardsSyn (dgArrival dg net segSpec)) = false
    exact Bool.or_eq_false_iff.mpr ⟨unicast _ _ _ _ _ hb_eq haddr hnet, hdis_f⟩
  have hce' : (if sackUsed row decoded sg (dgCeBit dg) = true then dgCeBit dg else false) = true →
      arv.ce = true := by
    intro hc; change dgCeBit dg = true
    split at hc
    · exact hc
    · exact absurd hc Bool.false_ne_true
  -- Native totality + reduction to `arrive_open_general_with` (including header-predicted!)
  obtain ⟨ends, hends, -, -, -⟩ := TcpLayerTopHandshakeRowSpecs.ends_of_spec net
    decoded.fields.source_port decoded.fields.destination_port
  obtain ⟨final, hopen_with, hrun⟩ := arrive_open_with_sync_total_general row decoded sg bytes
    ends (dgCeBit dg) effective openRow hwf (hRows.cold_mask_sound _ _ hslot) env
    (TcpLayerTopDataGeneralPredictedStep.syn_acked_of_rows hRows hslot) (by omega) (by omega)
  have hrow_arr := TcpLayerTopDataGeneralRowWith.arrive_row_with_open_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row row base.key decoded sg bytes net decoded.fields.source_port decoded.fields.destination_port
    (dgCeBit dg) effective ends hrowTick (open_data_open_with_state openRow) hends
  have harr : arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row base.key decoded sg bytes net
      decoded.fields.source_port decoded.fields.destination_port (dgCeBit dg) effective =
        ok (arrive.Reply.None, final) := by
    rw [hrow_arr]; exact hopen_with
  -- Classifier dispatch
  have outcome := TcpLayerTopDataGeneralClassifyRun.classify_general_with config.receive_bytes key
    (netSwap (TcpSegmentRfc.netOf net)) (bufLaw laws) (runsLaw laws) env effective.val
    (tcpOcts bytes.val) arv hsr (congrArg UScalar.val hnow_eq).symm hrecv hdisc hce' hrun
  have hadvice : (row.retrans.negative_advice_owed || base.advice_owed) = base.advice_owed := by
    cases he : base.advice_owed with
    | false => rw [relP.host_queue.advice_owed_sound he at_ row hslot]; rfl
    | true => exact Bool.or_true _
  have hrep_base : (row.reports.pending || base.reports_owed) = base.reports_owed := by
    cases hro : base.reports_owed with
    | true => exact Bool.or_true _
    | false => rw [relP.host_queue.reports_owed_sound hro at_ row hslot]; rfl
  cases outcome with
  | reset hnone hrecvR hseq hrst =>
    have hrst' : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = true := by rw [← hfl]; exact hrst
    obtain ⟨-, hres⟩ := TcpLayerTopDataGeneralOpenBranch.aogw_rst
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row sg bytes _ _ _ _ final hrun hrst'
    have hns' : row.incarnation.state ≠ conn.State.SynReceived := (open_data_state_ne openRow).2.2.2.1
    obtain ⟨pos, hpos, c', hres', hat, -, -⟩ := TcpLayerTopCloseArriveSyncSpec.arrive_reset_sync_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row sg.seq hns' env.next_lim env.wnd_le
    rw [hres] at hres'; obtain rfl := Result.ok_injective hres'
    have hsq : sg.seq.val < 4294967296 := by have := sg.seq.hBounds; simpa using this
    have hseq' : sg.seq.val = row.recv.next.val % 4294967296 := by
      have e : segSpec.header.seq = TcpLayerTopDataGeneralRx.rxRcvNxt row := hseq
      rw [hsr.seq, TcpLayerTopDataGeneralRx.rxRcvNxt, TcpLayerArrive.ofNat32_eq,
        Nat.mod_eq_of_lt hsq] at e
      exact e
    have hpos_v : pos.val = row.recv.next.val := by
      have hlimv : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
      obtain ⟨p, hp, hpv⟩ := TcpLayerAcceptable.ok_of_spec
        (TcpLayerAcceptable.lift_seq_spec row.recv.next sg.seq (by have := env.next_lim; omega))
      rw [hpos] at hp; obtain rfl := TcpLayerArrive.ok_inj hp
      rw [hpv]; exact (TcpLayerAcceptable.at_next _ _ env.next_lo hsq).mpr hseq'
    obtain ⟨cm, hc', hdef0, hsound⟩ := hat (UScalar.eq_of_val_eq hpos_v)
    subst hc'
    obtain ⟨rows_final, htake, hcount, hrowF, hotherF⟩ :=
      take_general_open_fixed_closed mem laws base net bytes sy (dgCeBit dg) effective
        hdec hseg hign_seg hfind hslot openRow hclk_le hfixed harr rfl
    let xR : Rx := TcpLayerTopDataGeneralRx.openRx row effective.val (tcpOcts bytes.val) arv .reset
      false rs.queued none
    have hb : tcpReading.below (downs h) (.record b) =
        .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (xR.input m)) := by
      rw [hb_eq]
      exact below_of_dgArrival h proto dg haddr hnet hbytes rfl rfl hrem_a.symm hloc_a.symm
    have hchallenge := TcpLayerTopHandshakeSynRecvArmOtherRx.challengeArrivalOk_openRx
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row (tcpOcts bytes.val) arv .reset false rs.queued false
      (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig inc.agreed (entries inc.log)
      hmatch.settings_reads.2.1 hmatch.settings_reads.2.2
      (challengeCountOk L1 _ row inc hmatch) (fun ht => absurd ht Bool.false_ne_true)
    rw [hnow_eq] at hchallenge
    have hwf' := hRows.slot_wf at_ row hslot
    have hnr : row.reset = conn.Reset.None := hRows.live_no_reset at_ row hslot (open_data_state_ne openRow).1
    let afterR : Tcp M Bf Rn Rw Ow := { base with
      clock := effective
      rows := rows_final
      reports_owed := true || (row.reports.pending || base.reports_owed)
      advice_owed := row.retrans.negative_advice_owed || base.advice_owed }
    have H := TcpLayerTopDataArriveRst.arrive_reset_step_rel (x := xR) (m := m) (s' := afterR)
      (now := effective) (b := b) (rep := .aborted) (crep := .Aborted)
      relP hR hRows hNb hDue hslot h4t (open_data_state_ne openRow).2.1
      (by rw [env.phase]; intro h0; cases h0) hcs_eq hmatch rfl
      (by show effective.val = r.clock L1 effective; exact (congrArg UScalar.val hnow_eq).symm.trans hnow0) hb ⟨hloc_port, hrem_port, hloc_a.symm⟩
      (fun hr => absurd hr (by simp [xR, arv, dgArrival, TcpLayerTopDataGeneralRx.openRx]))
      ⟨hnd, rfl, (TcpLayerTopHandshakeArriveDispatch.mem_held_tcbs_iff hR hRows inc.pair).mpr
        ⟨at_, row, hslot, h4t, hpair_eq⟩⟩
      hchallenge
      (fun net' hnet' => by rw [hnet_pair] at hnet'; obtain rfl := Option.some.inj hnet'; exact hrecvR)
      (by change effective.val = max effective.val base.clock.val; exact (Nat.max_eq_left hclk_le).symm)
      rfl rfl rfl rfl rfl rfl hadvice rfl rfl hcount hotherF hrowF
      rfl rfl (by show TcpLayerTopCloseSpec.resetOwes row.reset = false; rw [hnr]; rfl) rfl
      (fun hadv => relP.host_queue.advice_owed_sound hadv at_ row hslot)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hwf'.2.2.2.2.2.2.2.2.2.1 rfl (Or.inl ⟨rfl, rfl⟩)
      (by unfold resetReport; rw [env.phase]; rfl) rfl rfl rfl
      (TcpLayerTopCloseHelpers.ringWf_clear hwf'.1) (TcpLayerTopCloseHelpers.ringWf_clear hwf'.2.1)
      rfl rfl rfl rfl rfl rfl hdef0 hsound
      (by change row.now.val ≤ effective.val; rw [hnow_eq])
    obtain ⟨hR1, hAt, hOT⟩ := H
    rw [clockP] at hR1 hAt hOT
    exact ⟨at_, afterR, _, htake, hR1, hAt, hOT⟩
  | nonProc act ceHon throttled _ hact hrecvN hrowN hece hreply hthrottle =>
    have hne : act ≠ .process := by rcases hact with rfl | rfl <;> decide
    obtain ⟨ak, ow, ch, ece, cm, rfl⟩ : ∃ ak ow ch ece cm,
        final = TcpLayerTopDataGeneralClassify.owing row ak ow ch ece cm := ⟨_, _, _, _, _, hrowN.eq⟩
    obtain ⟨rows_final, htake, hcount, hrowF, hotherF⟩ :=
      take_general_open_fixed_row mem laws base net bytes sy (dgCeBit dg) effective
        hdec hseg hign_seg hfind hslot openRow hclk_le hfixed harr
        ⟨(open_data_state_ne openRow).1, (open_data_state_ne openRow).2.2.1⟩
    let xN : Rx := TcpLayerTopDataGeneralRx.openRxWithThrottle row effective.val (tcpOcts bytes.val) arv
      act ceHon rs.queued none throttled
    have hb : tcpReading.below (downs h) (.record b) =
        .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (xN.input m)) := by
      rw [hb_eq]
      exact below_of_dgArrival h proto dg haddr hnet hbytes rfl rfl hrem_a.symm hloc_a.symm
    have hchallenge := TcpLayerTopHandshakeSynRecvArmOtherRx.challengeArrivalOk_openRx
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row (tcpOcts bytes.val) arv act ceHon rs.queued throttled
      (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig inc.agreed (entries inc.log)
      hmatch.settings_reads.2.1 hmatch.settings_reads.2.2
      (challengeCountOk L1 _ row inc hmatch) (fun ht => (hthrottle ht).2.2)
    rw [hnow_eq] at hchallenge
    have hon_of : row.agreed.stamps = conn.Stamps.On →
        TcpLayerTopDataGeneralRx.rxTsOn row = true := by
      intro hst; show (match row.agreed.stamps with | .On => true | .Off => false) = true; rw [hst]
    have hnss : row.state ≠ .SynSent := (open_data_state_ne openRow).2.2.2.2
    have hts' : (TcpLayerTopDataGeneralClassify.owing row ak ow ch ece cm).agreed.stamps =
        conn.Stamps.On →
        ∀ tc, tsState inc.agreed (inc.proto ++ [.received xN]) = some tc →
          tc.st.tsRecent = UInt32.ofNat
            (TcpLayerTopDataGeneralClassify.owing row ak ow ch ece cm).ts_recent.val ∧
          tc.st.lastAckSent = UInt32.ofNat
            (TcpLayerTopDataGeneralClassify.owing row ak ow ch ece cm).last_ack_sent.val ∧
          tc.lastRecordMs =
            (TcpLayerTopDataGeneralClassify.owing row ak ow ch ece cm).recv_cold.ts_recent_at.val ∧
          (tc.st.tsRecentValid = false →
            TcpProtoSpec.tsIdleLimitMs <
              (TcpLayerTopDataGeneralClassify.owing row ak ow ch ece cm).now.val -
              (TcpLayerTopDataGeneralClassify.owing row ak ow ch ece cm).recv_cold.ts_recent_at.val) ∧
          (TcpLayerTopDataGeneralClassify.owing row ak ow ch ece cm).last_ack_sent.val ≤
            (TcpLayerTopDataGeneralClassify.owing row ak ow ch ece cm).recv.next.val ∧
          (TcpLayerTopDataGeneralClassify.owing row ak ow ch ece cm).recv.edge.val -
            (TcpLayerTopDataGeneralClassify.owing row ak ow ch ece cm).last_ack_sent.val ≤ 1073741824 := by
      intro hst tc htc
      have hT := TcpLayerTopDataGeneralRx.tsState_snoc_open_stay inc.agreed inc.proto row
        (TcpLayerTopDataGeneralClassify.owing row ak ow ch ece cm) _
        env.peer_syn env.paws env.ts_now env.ts_some env.ts_sync rfl hne rfl rfl rfl (Nat.le_refl _)
        (hon_of hst) tc htc
      have hts := hmatch.ts_sync h4t hst
      obtain ⟨tc0, htc0⟩ := Option.isSome_iff_exists.mp (hts.1 hnss)
      have h6 := hts.2.2.2.2.2.2 tc0 htc0
      exact ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2, h6.2.2.2.2.1, h6.2.2.2.2.2⟩
    have hece' : eceOn (inc.proto ++ [.received xN]) = true ↔
        (TcpLayerTopDataGeneralClassify.owing row ak ow ch ece cm).ecn.ece_owed = true := by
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
        exact (hmatch.ecn_sync h4t).2.2.2.1
    have hrepN : ((TcpLayerTopDataGeneralClassify.owing row ak ow ch ece cm).reports.pending ||
        (row.reports.pending || base.reports_owed)) = base.reports_owed := by
      show (row.reports.pending || (row.reports.pending || base.reports_owed)) = base.reports_owed
      rw [hrep_base, hrep_base]
    let afterN : Tcp M Bf Rn Rw Ow := { base with
      clock := effective
      rows := rows_final
      reports_owed := (TcpLayerTopDataGeneralClassify.owing row ak ow ch ece cm).reports.pending ||
        (row.reports.pending || base.reports_owed)
      advice_owed := row.retrans.negative_advice_owed || base.advice_owed }
    have H := TcpLayerTopDataArriveRfcCore.arrive_nonProcess_step_rel (x := xN) (m := m)
      (s' := afterN) (now := effective) (b := b)
      relP hR hRows hNb hDue hslot h4t (open_data_state_ne openRow).2.1
      (by rw [env.phase]; intro h0; cases h0) hcs_eq hmatch hact.symm (hnc xN rfl)
      (fun rs' hrs' => by rw [env.rcv] at hrs'; obtain rfl := Option.some.inj hrs'; rfl)
      (by show effective.val = r.clock L1 effective; exact (congrArg UScalar.val hnow_eq).symm.trans hnow0) hb ⟨hloc_port, hrem_port, hloc_a.symm⟩
      (fun hr => absurd hr (by simp [xN, arv, dgArrival, TcpLayerTopDataGeneralRx.openRxWithThrottle,
        TcpLayerTopDataGeneralRx.openRx]))
      ⟨hnd, rfl, (TcpLayerTopHandshakeArriveDispatch.mem_held_tcbs_iff hR hRows inc.pair).mpr
        ⟨at_, row, hslot, h4t, hpair_eq⟩⟩
      hchallenge
      (fun net' hnet' => by rw [hnet_pair] at hnet'; obtain rfl := Option.some.inj hnet'; exact hrecvN)
      (by change effective.val = max effective.val base.clock.val; exact (Nat.max_eq_left hclk_le).symm)
      rfl rfl rfl rfl rfl hrepN hadvice rfl rfl hcount hotherF hrowF
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl
      hrowN.challenge_le (by change row.now.val ≤ effective.val; rw [hnow_eq])
      (Nat.le_refl _) hrowN.deferred hrowN.cold hrowN.owes_mono
      hrowN.ack_mono (fun h0 => Or.inl (hreply h0).1) (fun h0 => (hreply h0).2) hts' hece'
    obtain ⟨hR1, hAt, hOT⟩ := H
    rw [clockP] at hAt hOT
    exact ⟨at_, afterN, _, htake, hR1, hAt, hOT⟩
  | ackStage hverd hflags hact hstep _ hchecks =>
    obtain ⟨ack, step, c2, hgo, hlift, hlo, hhi, -, -⟩ := hstep
    have hstepGo : step = .Go :=
      open_data_ack_always_go (c := row) openRow hwf (hRows.cold_mask_sound _ _ hslot)
        hlift ⟨hlo, hhi⟩ hgo
    subst hstepGo
    obtain ⟨o', back', erow', emut'⟩ := laws.rows.1 base.rows at_
    have hslot0 := hslot
    obtain ⟨-, -, -, hr0⟩ := hslot0
    rw [hr0] at erow'; obtain rfl := TcpLayerArrive.ok_inj erow'
    obtain ⟨ecount', eread'⟩ := laws.rows.2.1 base.rows at_ row back' emut' final
    let s' : Tcp M Bf Rn Rw Ow := { base with
      clock := effective
      rows := back' (some final)
      reports_owed := final.reports.pending || (row.reports.pending || base.reports_owed)
      advice_owed := row.retrans.negative_advice_owed || base.advice_owed }
    have hrep' : s'.reports_owed = (base.reports_owed || row.reports.pending || final.reports.pending) := by
      change (final.reports.pending || (row.reports.pending || base.reports_owed)) =
        (base.reports_owed || row.reports.pending || final.reports.pending)
      cases final.reports.pending <;> cases row.reports.pending <;> cases base.reports_owed <;> rfl
    have hclk' : s'.clock.val = r.clock L1 effective := by rw [clockP]; exact heff_t
    have hother' : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row base.rows j := by
      intro j hj
      change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back' (some final)) j = _
      rw [eread']; simp only [hj, ↓reduceIte]
    have hat' : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ = ok (some final) := by
      change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back' (some final)) at_ = _
      rw [eread']; simp
    let go : OpenDataGoStep := openDataGoStep_of_inputs openDataGoInputs
    obtain ⟨ceHon, q, samp, rest, inc', urg, hout⟩ :=
      go (m := m) relP hR hRows hNb hDue hslot
        openRow hcs_eq hmatch env hco hnow0 hrecv hdec hseg rfl hrep hdisc hnc hnet_pair hloc_a.symm
        hloc_port hrem_port (fun hr => absurd hr (by simp [arv, dgArrival]))
        hverd.1 hverd.2 hflags.1 hflags.2.1 hflags.2.2 hfin_arv hchecks hnd hact
        hgo hrun hclk' rfl rfl rfl rfl rfl hrep' hadvice rfl rfl ecount' hother' hat'
    have hb : tcpReading.below (downs h) (.record b) =
        .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address
          ((TcpLayerTopDataGeneralRx.openRx row row.now.val (tcpOcts bytes.val) arv .process
            ceHon q samp).input m)) := by
      rw [hb_eq]
      exact below_of_dgArrival h proto dg haddr hnet hbytes rfl rfl hrem_a.symm hloc_a.symm
    obtain ⟨relS', atS', onS'⟩ := TcpLayerTopDataGeneralGo.arrive_process_step_rel_of_out relP hR
      hRows hNb hDue hslot h4t hcs_eq hmatch hb hout
      (by change effective.val = max effective.val base.clock.val; exact (Nat.max_eq_left hclk_le).symm)
      rfl rfl rfl rfl rfl hrep' hadvice rfl rfl ecount' hother' hat'
    obtain ⟨rows_final, htake, hcount, hrowF, hotherF⟩ :=
      take_general_open_fixed_row mem laws base net bytes sy (dgCeBit dg) effective
        hdec hseg hign_seg hfind hslot openRow hclk_le hfixed harr ⟨hout.not_closed, hout.not_listen⟩
    let afterP : Tcp M Bf Rn Rw Ow := { base with
      clock := effective
      rows := rows_final
      reports_owed := final.reports.pending || (row.reports.pending || base.reports_owed)
      advice_owed := row.retrans.negative_advice_owed || base.advice_owed }
    have hobs' : TcpObsEq mem afterP s' := by
      refine ⟨rfl, hcount.trans ecount'.symm, fun j => ?_⟩
      by_cases hj : j = at_
      · subst hj; rw [hrowF, hat']
      · rw [hotherF j hj, hother' j hj]
    let esP : List (CallsEv Msg) := procEv (slotRecordId at_ row) inc.pair
      (TcpLayerTopDataGeneralRx.openRx row row.now.val (tcpOcts bytes.val) arv .process ceHon q samp) m ::
      rest
    have relA : TcpTopRel mem laws config key afterP (L1 ++ esP) (h ++ [.below b]) :=
      tcpTopRel_of_obsEq hobs' relS'
    rw [clockP] at atS' onS'
    exact ⟨at_, afterP, esP, htake, relA, atS', onS'⟩

/-- **Complete `DataKeptArm` eliminating `dataStillDue`**, taking unicast
`dataQuietEst` and `dataQuietOther` (at `effNow base effective`)
plus `challengeCountOk`, `openDataGoInputs`, and `unaIssCrossingOffers`. -/
theorem dataKeptArm_of_quiet_and_open_go
    (challengeCountOk : ∀ (L : List (CallsEv Msg)) (nm : Nat) (row : conn.Conn Bf Rn) (inc : Inc Msg),
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm row inc →
      row.incarnation.challenge.count.val ≤ TcpLayerTopDataRfcRx.challengeCountSince
        (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log)
        row.incarnation.challenge.window_ms.val)
    (openDataGoInputs : OpenDataGoInputs)
    (unaIssCrossingOffers : ∀ {s : Tcp M Bf Rn Rw Ow} (now : U64) (row : conn.Conn Bf Rn)
      (L : List (CallsEv Msg)) (nm : Nat) (inc : Inc Msg),
      (row.state = .Closing ∨ row.state = .FinWait1) →
      row.send.una = row.send.iss →
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm
        { row with now := arrivalClock s now } inc →
      TcpLayerTopDataGeneralEnvTrace.CrossingOffers
        { row with now := arrivalClock s now } inc.agreed inc.proto)
    (dataQuietEst : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopRel mem laws config key s l h →
      ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
        src dst net bytes sy (ce : Bool) base effective at_ row,
        let r := tcpHostForm config.receive_bytes key
        let t := r.clock l now
        let prelude : List (CallsEv Msg) := if ce then [] else [.clockTick t]
        b = .Upward (.Transport proto dg) →
        fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
        network_of src dst = ok (some net) →
        fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
        syns_of dg = ok sy → ce_of net dg = ok ce →
        DestinationUnicast b →
        (if ce then base = s ∧ effective = now
         else TcpObsEq mem base (if now > s.clock then { s with clock := now } else s) ∧
           effective = (if now > s.clock then now else s.clock)) →
        TcpTopRel mem laws config key base (l ++ prelude) h →
        r.clock (l ++ prelude) effective = t →
        TargetsRow mem base b at_ row false → row.state = .Established →
        ¬ (row.timers.wake.val ≤ (effNow base effective).val ∧ row.timers.wake.val < seq.FAR.val) →
        ∃ i after es, Tcp.take_general mem base net bytes sy ce effective = ok (.Row i, after) ∧
          TcpTopRel mem laws config key after ((l ++ prelude) ++ es) (h ++ [.below b]) ∧
          r.At t es ∧ OnTime r (l ++ prelude) es t t)
    (dataQuietOther : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopRel mem laws config key s l h →
      ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
        src dst net bytes sy (ce : Bool) base effective at_ row,
        let r := tcpHostForm config.receive_bytes key
        let t := r.clock l now
        let prelude : List (CallsEv Msg) := if ce then [] else [.clockTick t]
        b = .Upward (.Transport proto dg) →
        fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
        network_of src dst = ok (some net) →
        fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
        syns_of dg = ok sy → ce_of net dg = ok ce →
        DestinationUnicast b →
        (if ce then base = s ∧ effective = now
         else TcpObsEq mem base (if now > s.clock then { s with clock := now } else s) ∧
           effective = (if now > s.clock then now else s.clock)) →
        TcpTopRel mem laws config key base (l ++ prelude) h →
        r.clock (l ++ prelude) effective = t →
        TargetsRow mem base b at_ row false →
        (row.state = .FinWait1 ∨ row.state = .FinWait2 ∨ row.state = .CloseWait) →
        ¬ (row.timers.wake.val ≤ (effNow base effective).val ∧ row.timers.wake.val < seq.FAR.val) →
        ∃ i after es, Tcp.take_general mem base net bytes sy ce effective = ok (.Row i, after) ∧
          TcpTopRel mem laws config key after ((l ++ prelude) ++ es) (h ++ [.below b]) ∧
          r.At t es ∧ OnTime r (l ++ prelude) es t t) :
    TcpLayerTopDataArriveDueClose.DataKeptArm mem laws config key := by
  intro s l h now b at_ row net bytes sy ce rows after1 cT0 events cs' _ _ openRow due unicast relS
    hex targetS publicRun hstep htick frame curSlot curState rel1 _ rows1 nb1 due1 at1 on1
  obtain ⟨proto, dg, src, dst, decoded, hb, ha, hn, hd, hdecode, hsy, hign, hfind, hslot, hce⟩ := hex
  generalize hbase : ({ s with rows := rows } : Tcp M Bf Rn Rw Ow) = base at relS hstep htick frame hfind hslot targetS publicRun at1 on1
  have heffs : effNow base now = effNow s now := by rw [← hbase]; rfl
  have due' : row.timers.wake.val ≤ (effNow base now).val ∧ row.timers.wake.val < seq.FAR.val := by
    rw [heffs]; exact due
  have hstepped : stepped base now = { base with clock := effNow base now } := by
    unfold stepped effNow; split_ifs <;> rfl
  have heffT : (effNow base now).val = (tcpHostForm config.receive_bytes key).clock l now := by
    rw [effNow_val]; unfold Machines.Rfc.clock; rw [← relS.clock_inv.clock_eq]
  have slotC : SlotSome mem (stepped base now) at_ row := by rw [hstepped]; exact hslot
  obtain ⟨oC, backC, hreadC, hmutC⟩ := laws.rows.1 (stepped base now).rows at_
  obtain ⟨-, -, -, hrC⟩ := slotC
  rw [hrC] at hreadC; obtain rfl := TcpLayerScoreboard.ok_inj hreadC
  obtain ⟨csA, -, hRowsA, hNbA, hDueA⟩ := relS.witness
  have h4t : HasFourTuple row.state := open_four openRow
  have hwfA := TcpLayerTopHandshakeSynRecvEndNextDefs.slotWf_of_rowsInv hRowsA hslot
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, a17, a18, _, _, _, _, _, _,
    _, a26, _⟩ := hwfA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h4t
  have hnsA : ({ row with now := if effNow base now > row.now then effNow base now else row.now } : conn.Conn Bf Rn).incarnation.state
      ≠ .SynReceived := (open_ne openRow).2.2.1
  obtain ⟨cT, htc, -, -, -, -, -, -, -, -, -, hendsT, -, -⟩ :=
    TcpLayerTopDataTick.output_tick_spec (bufLaw laws) (runsLaw laws)
      ({ row with now := if effNow base now > row.now then effNow base now else row.now } : conn.Conn Bf Rn)
      (effNow base now) hnsA hwfA.2.1 hwfA.1 a26.1 a17 a18
  have hrun : TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row (effNow base now) cT := by
    unfold TickRun
    simp only [show ((row.timers.wake.val ≤ (effNow base now).val ∧ row.timers.wake.val < seq.FAR.val) ∨
      (effNow base now = seq.FAR ∧ row.incarnation.tw_at_far = true)) from Or.inl due', ↓reduceIte]
    exact htc
  have htickC := tick_row_for_take_spec mem (stepped base now) at_ (effNow base now) row cT backC hmutC hrun
  have hbl : backToListen row.state cT.state = false := by
    rcases open_cases openRow with hs | hs | hs | hs <;> simp [backToListen, hs]
  rw [hbl] at htickC; simp only [Bool.false_eq_true, ↓reduceIte] at htickC
  obtain ⟨-, hafter⟩ := Prod.mk.inj (TcpLayerScoreboard.ok_inj (htick.symm.trans htickC))
  have hclk1 : after1.clock = effNow base now := frame.clock.trans (by rw [hstepped])
  obtain ⟨-, hrdC⟩ := laws.rows.2.1 (stepped base now).rows at_ row backC hmutC cT
  have hrow1 : mem.fictionet_corelayerRowsSelf_RowsConnInst.row after1.rows at_ = ok (some cT) := by
    rw [hafter]
    show mem.fictionet_corelayerRowsSelf_RowsConnInst.row (backC (some cT)) at_ = ok (some cT)
    rw [hrdC]; simp
  obtain ⟨o1, back1, hread1, hmut1⟩ := laws.rows.1 after1.rows at_
  rw [hrow1] at hread1; obtain rfl := TcpLayerScoreboard.ok_inj hread1
  obtain ⟨n1, hn1, hlt1, hcur⟩ := curSlot
  rw [hrow1] at hcur; obtain rfl := Option.some.inj (TcpLayerScoreboard.ok_inj hcur)
  have cSlot1 : SlotSome mem after1 at_ cT := ⟨n1, hn1, hlt1, hrow1⟩
  have hkept : cT.state = row.state := curState
  have open1 : IsOpenDataState cT.state := by rw [hkept]; exact openRow
  have premA : TcpLayerTopCloseArriveClosingTick.TickPremises row :=
    TcpLayerTopTimersTickCloseRow.tick_premises
      (TcpLayerTopTimersTickSlot.slotInv_of_invs relS.clock_inv relS.host_queue hRowsA hNbA hDueA
        hslot) h4t
  have prem1 : TcpLayerTopCloseArriveClosingTick.TickPremises cT :=
    TcpLayerTopTimersTickCloseRow.tick_premises
      (TcpLayerTopTimersTickSlot.slotInv_of_invs rel1.clock_inv rel1.host_queue rows1 nb1 due1
        cSlot1) (open_four open1)
  have hwakeA := hNbA.timers_wake_eq at_ row hslot
  have hleA : row.now.val ≤ (effNow base now).val := by
    have h1 := relS.clock_inv.row_now_le at_ row hslot
    rw [effNow_val]; omega
  have hstepA : ({ row with now := if effNow base now > row.now then effNow base now else row.now } : conn.Conn Bf Rn).now.val
      ≤ (effNow base now).val := by
    show (if effNow base now > row.now then effNow base now else row.now).val ≤ _
    by_cases hgt : effNow base now > row.now
    · simp only [hgt, ↓reduceIte]; exact Nat.le_refl _
    · simp only [hgt, ↓reduceIte]; exact hleA
  obtain ⟨hnow1, hset1, hka1⟩ := tick_settles_open mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst
    ({ row with now := if effNow base now > row.now then effNow base now else row.now } : conn.Conn Bf Rn)
    cT (effNow base now) premA openRow hstepA hwakeA due' htc hkept
  have hfixed := tick_fixed_open mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst cT (effNow base now) prem1 open1 hnow1 hset1 hka1
  have hfindAfter : ∀ (net' : fictionet_proto_tcp.segment.Network) (sp dp : U16),
      Tcp.find_for mem base net' sp dp = ok (some at_) →
      Tcp.find_for mem after1 net' sp dp = ok (some at_) := by
    intro net' sp dp hf
    have hfC : Tcp.find_for mem (stepped base now) net' sp dp = ok (some at_) := by
      rw [hstepped]
      exact TcpLayerTopDataTake.find_for_congr mem base _ net' _ _ rfl (fun _ => rfl) _ hf
    refine find_for_congr_match mem net' _ _ frame.count ?_ hfC
    intro j
    by_cases hj : j = at_
    · subst hj
      exact Or.inr ⟨cT, row, hrow1, hrC, matches_peer_open_congr cT row net' _ _ hkept hendsT openRow⟩
    · exact Or.inl (frame.other j hj)
  have hfind1 := hfindAfter net _ _ hfind
  have targets1 : TargetsRow mem after1 b at_ cT false := by
    obtain ⟨p', d', a', z', n', bs', dec', sy'', hb', ha', hn', hd', hdec', hsy', hign', hfind',
      -, hfin'⟩ := targetS
    exact ⟨p', d', a', z', n', bs', dec', sy'', hb', ha', hn', hd', hdec', hsy', hign',
      hfindAfter n' _ _ hfind', cSlot1, hfin'⟩
  have heff_after : effNow after1 (effNow base now) = effNow base now := by
    show (if effNow base now > after1.clock then effNow base now else after1.clock) = effNow base now
    rw [hclk1]; split_ifs <;> rfl
  have hroute1 : (if ce then after1 = after1 ∧ effNow base now = effNow base now
      else TcpObsEq mem after1 (if effNow base now > after1.clock
          then { after1 with clock := effNow base now } else after1) ∧
        effNow base now = (if effNow base now > after1.clock then effNow base now else after1.clock)) := by
    split
    · exact ⟨rfl, rfl⟩
    · have hng : ¬ (effNow base now > after1.clock) := by
        rw [hclk1]; show ¬ (effNow base now).val < (effNow base now).val; exact Nat.lt_irrefl _
      simp only [hng, ↓reduceIte]
      exact ⟨TcpObsEq.refl mem after1, hclk1.symm⟩
  obtain ⟨relP, atP, onP, clockP⟩ := prelude_step rel1 hclk1 ce _ rfl
  have notdue : ¬ (cT.timers.persist.val ≤ (effNow base now).val ∧ cT.timers.persist.val < seq.FAR.val) →
      ¬ (cT.timers.wake.val ≤ (effNow after1 (effNow base now)).val ∧ cT.timers.wake.val < seq.FAR.val) := by
    rw [heff_after]
    intro hper hw
    obtain ⟨-, sUt, -, sRet, sAck, -, sWake⟩ := hset1
    obtain ⟨-, -, -, -, -, -, -, -, -, pIdle, -, -⟩ := prem1
    have hTW := (nb1.time_wait_only at_ cT cSlot1 (open_ne open1).2.1).1
    have hka' : ¬ (cT.keep_alive_at.val ≤ (effNow base now).val ∧ cT.keep_alive_at.val < seq.FAR.val) := hka1
    rw [hTW] at sWake
    omega
  obtain ⟨i', A', es', htake1, relA, atA, onA⟩ :=
    if hper : cT.timers.persist.val ≤ (effNow base now).val ∧ cT.timers.persist.val < seq.FAR.val then
      dataStillDue_of_open_go challengeCountOk openDataGoInputs unaIssCrossingOffers
        (effNow base now) b rel1 proto dg src dst net bytes sy ce after1 (effNow base now) at_ cT
        hb ha hn hd hsy hce unicast (le_of_eq (congrArg UScalar.val hclk1)) relP clockP targets1
        open1 hfixed hper
    else
      match open_cases open1 with
      | .inl hs =>
        dataQuietEst (effNow base now) b rel1 proto dg src dst net bytes sy ce after1 (effNow base now)
          at_ cT hb ha hn hd hsy hce unicast hroute1 relP clockP targets1 hs (notdue hper)
      | .inr hs =>
        dataQuietOther (effNow base now) b rel1 proto dg src dst net bytes sy ce after1 (effNow base now)
          at_ cT hb ha hn hd hsy hce unicast hroute1 relP clockP targets1 hs (notdue hper)
  have hclk0 : Tcp.step_clock mem base now = ok (effNow base now, { base with clock := effNow base now }) := by
    rw [hstep, hstepped]
  have hfind0 : Tcp.find_for mem { base with clock := effNow base now } net
      decoded.fields.source_port decoded.fields.destination_port = ok (some at_) :=
    TcpLayerTopDataTake.find_for_congr mem base _ net _ _ rfl (fun _ => rfl) _ hfind
  have htick0 : Tcp.tick_row_for_take mem { base with clock := effNow base now } at_ (effNow base now) =
      ok (false, after1) := by
    rw [← hstepped]; exact htick
  obtain ⟨_, _, _, h4do, _⟩ := decode_received_ok_hdr_facts hdecode
  obtain ⟨sg, hseg, -, -, hseg_fl, -⟩ := seg_of_spec decoded bytes h4do
  have hign_seg : syn_ignored sg.flags sy net = ok false := by rw [hseg_fl]; exact hign
  have hrep : cT.reports.pending = true → after1.reports_owed = true := by
    intro hp; rw [hafter]; simp [raiseFlags, hp]
  have hadv : cT.retrans.negative_advice_owed = true → after1.advice_owed = true := by
    intro hp; rw [hafter]; simp [raiseFlags, hp]
  obtain ⟨A, htake0, obs⟩ := take_general_retake mem laws base after1 net bytes sy ce now
    (effNow base now) hdecode hseg hign_seg hclk0 hfind0 htick0 hclk1
    hmut1 open1 hfixed hrep hadv rel1.clock_inv.owed_cap_pos rel1.clock_inv.owed_cap_ok
    rel1.clock_inv.owed_len_le rel1.clock_inv.owed_start_lt hfind1 htake1
  obtain ⟨i2, A2, es, htake2, relF, atF, onF⟩ := keep_finish (L0 := l) htake0 obs relA at1 on1 atP
    onP atA onA heffT ((clock_of_rel rel1 hclk1).trans heffT)
  exact ⟨.Done, A2, publicRun _ _ htake2, trivial,
    Or.inl ⟨es, relF, atF, onF, (fun h => by cases h), (fun _ h => by cases h)⟩⟩

/-- Direct discharge of `dataDue` (`ArriveObl`) plugging
`dataKeptArm_of_quiet_and_open_go` into `TcpLayerTopDataArriveDueClose.dataDue_of_arms`,
eliminating `dataStillDue` completely. -/
theorem dataDue_of_quiet_and_open_go
    (total : PrepareTotal mem laws config key)
    (challengeCountOk : ∀ (L : List (CallsEv Msg)) (nm : Nat) (row : conn.Conn Bf Rn) (inc : Inc Msg),
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm row inc →
      row.incarnation.challenge.count.val ≤ TcpLayerTopDataRfcRx.challengeCountSince
        (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log)
        row.incarnation.challenge.window_ms.val)
    (openDataGoInputs : OpenDataGoInputs)
    (unaIssCrossingOffers : ∀ {s : Tcp M Bf Rn Rw Ow} (now : U64) (row : conn.Conn Bf Rn)
      (L : List (CallsEv Msg)) (nm : Nat) (inc : Inc Msg),
      (row.state = .Closing ∨ row.state = .FinWait1) →
      row.send.una = row.send.iss →
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm
        { row with now := arrivalClock s now } inc →
      TcpLayerTopDataGeneralEnvTrace.CrossingOffers
        { row with now := arrivalClock s now } inc.agreed inc.proto)
    (timerTickRecordInputs : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      {cs : Nat → List (Inc Msg)} (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      SlotSome mem s i row →
      TickRecordInputs laws config key cs i row (effNow s now))
    (timerTickDeferredReceipt : TickDeferredReceipt laws config key)
    (deferredControl : TcpLayerTopDataArriveDueClose.DataDeferredControl mem laws config key)
    (dataQuietEst : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopRel mem laws config key s l h →
      ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
        src dst net bytes sy (ce : Bool) base effective at_ row,
        let r := tcpHostForm config.receive_bytes key
        let t := r.clock l now
        let prelude : List (CallsEv Msg) := if ce then [] else [.clockTick t]
        b = .Upward (.Transport proto dg) →
        fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
        network_of src dst = ok (some net) →
        fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
        syns_of dg = ok sy → ce_of net dg = ok ce →
        DestinationUnicast b →
        (if ce then base = s ∧ effective = now
         else TcpObsEq mem base (if now > s.clock then { s with clock := now } else s) ∧
           effective = (if now > s.clock then now else s.clock)) →
        TcpTopRel mem laws config key base (l ++ prelude) h →
        r.clock (l ++ prelude) effective = t →
        TargetsRow mem base b at_ row false → row.state = .Established →
        ¬ (row.timers.wake.val ≤ (effNow base effective).val ∧ row.timers.wake.val < seq.FAR.val) →
        ∃ i after es, Tcp.take_general mem base net bytes sy ce effective = ok (.Row i, after) ∧
          TcpTopRel mem laws config key after ((l ++ prelude) ++ es) (h ++ [.below b]) ∧
          r.At t es ∧ OnTime r (l ++ prelude) es t t)
    (dataQuietOther : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopRel mem laws config key s l h →
      ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
        src dst net bytes sy (ce : Bool) base effective at_ row,
        let r := tcpHostForm config.receive_bytes key
        let t := r.clock l now
        let prelude : List (CallsEv Msg) := if ce then [] else [.clockTick t]
        b = .Upward (.Transport proto dg) →
        fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
        network_of src dst = ok (some net) →
        fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
        syns_of dg = ok sy → ce_of net dg = ok ce →
        DestinationUnicast b →
        (if ce then base = s ∧ effective = now
         else TcpObsEq mem base (if now > s.clock then { s with clock := now } else s) ∧
           effective = (if now > s.clock then now else s.clock)) →
        TcpTopRel mem laws config key base (l ++ prelude) h →
        r.clock (l ++ prelude) effective = t →
        TargetsRow mem base b at_ row false →
        (row.state = .FinWait1 ∨ row.state = .FinWait2 ∨ row.state = .CloseWait) →
        ¬ (row.timers.wake.val ≤ (effNow base effective).val ∧ row.timers.wake.val < seq.FAR.val) →
        ∃ i after es, Tcp.take_general mem base net bytes sy ce effective = ok (.Row i, after) ∧
          TcpTopRel mem laws config key after ((l ++ prelude) ++ es) (h ++ [.below b]) ∧
          r.At t es ∧ OnTime r (l ++ prelude) es t t) :
    ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopRel mem laws config key s l h →
      ∀ at_ row, TargetsRow mem s b at_ row false → IsOpenDataState row.state →
      (row.timers.wake.val ≤ (effNow s now).val ∧ row.timers.wake.val < seq.FAR.val) →
      ArriveObl mem laws config key s l h now b :=
  TcpLayerTopDataArriveDueClose.dataDue_of_arms total timerTickRecordInputs
    timerTickDeferredReceipt deferredControl
    (dataKeptArm_of_quiet_and_open_go challengeCountOk openDataGoInputs unaIssCrossingOffers
      dataQuietEst dataQuietOther)

end DataStillDue

/-! ## Axiom checks -/

#print axioms rowTick_of_tickRun_fixed
#print axioms r2RetryMatches_of_tickRecordInputs
#print axioms take_general_open_fixed_row
#print axioms take_general_open_fixed_closed
#print axioms peerFinKept_of_inputs
#print axioms peerFinDue_of_inputs
#print axioms lastAck_finAckedLog_of_run
#print axioms lastAck_fin_acked_due_closed
#print axioms lastAckDueSurvive_closed
#print axioms lastAckDue_closed
#print axioms lastAck_arrival_quiet_closed
#print axioms arrive_open_sync_total
#print axioms arrive_open_with_sync_total_general
#print axioms openDataGoStep_of_inputs
#print axioms dataStillDue_of_open_go
#print axioms dataKeptArm_of_quiet_and_open_go
#print axioms dataDue_of_quiet_and_open_go

end TcpLayerTopDataCloseDueCompose
