import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Due.PeerFinKeptArm
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Data.Arrive.Core.ArriveNoteUrgentSpec
import TcpLayer.Lemmas.Data.Arrive.Due.Keep.TakeGeneralRetake
import TcpLayer.Lemmas.Data.Arrive.Text.ArriveResetSyncRttSpec
import TcpLayer.Lemmas.Data.Fast.ArriveSackRecoverySpec
import TcpLayer.Lemmas.Data.General.RowWith
import TcpLayer.Lemmas.Data.Ring.RingCopyIntoFreeSpec
import TcpLayer.Lemmas.Data.Ring.RingReadAtSpec
import TcpLayer.Lemmas.Data.Take.FindForCongr
import TcpLayer.Lemmas.Data.User.UserSendDataSpec
import TcpLayer.Lemmas.Handshake.SynRecv.Specs
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Take

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopTimersChosen
open TcpLayerStepClock
open TcpLayerTopAssembly
open TcpLayerTopCloseArriveUntaken hiding netSwap
open TcpLayerTopTimersTickTake TcpLayerTopTimersTickSlot TcpLayerTopTimersTickRelOut
open TcpLayerTopCloseArriveCommon TcpLayerTopHandshakeArriveBase
open TcpLayerTopCloseArrivalRoute
open TcpLayerTopCloseArriveClosingLastAck
open TcpLayerTopCloseArriveClosingGo TcpLayerTopCloseArriveClosingDueClose
open TcpLayerTopCloseArrivePeerFin TcpLayerTopCloseArrivePeerFinDue
open TcpLayerTopDataGeneralDefs TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge
open TcpLayerTopDataGeneralClassify TcpLayerTopDataGeneralProcEvs
open TcpLayerTopDataGeneralGo (segRel_of_take)
open TcpLayerTopDataArriveDueKeep
open TcpLayerTopTimersTickReturnRun (R2Hit)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataCloseDueCompose

section Helpers

/-! # Standalone discharges for the remaining due-arrival and LAST-ACK leaves

Discharges the three remaining open leaves left by top-level assembly wiring
without modifying `TcpLayer/Top/Assembly/Discharges/`, `TcpLayer/Inv/TopInv/`,
or any existing Phase 2/3/4 module:

1. **`peerFinKept` (`TcpLayerTopCloseArrivePeerFinDue.PeerFinKeptArm`)**:
   `peerFinKept_of_inputs` discharges the kept-tick arm of a peer `<FIN>`
   arrival on any open data row (`Established`, `FinWait1`, `FinWait2`,
   `CloseWait`) directly from `challengeCountOk`, `peerFinGoInputs`, and
   `unaIssCrossingOffers`. Because
   `tick_settles_open` + `tick_fixed_open` make the ticked row a fixed point of
   `Conn::tick` (`rowTick_of_tickRun_fixed`), this covers both quiet and
   still-due-persist ticked rows in one proof.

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
   `dataKeptArm_of_quiet_and_open_go` composes it with unicast `dataQuietEst` / `dataQuietOther` at `effNow base effective`.
-/

/-! ## Section 1: Shared fixed-tick helpers -/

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

variable {M Bf Rn Rw Ow : Type}

/-- On an open data row that is a fixed point of `TickRun` at `effective`
(with `base.clock ≤ effective`), `Tcp.take_general` runs the tick in place and
writes back any non-closed, non-listen `arrive_row_with` result. -/
theorem take_general_open_fixed_row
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
    (hfar : effective.val < seq.FAR.val)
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
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count rows_final =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count base.rows ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows_final at_ = ok (some final) ∧
      (∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows_final j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row base.rows j) := by
  have hclk : Tcp.step_clock mem base effective = ok (effective, { base with clock := effective }) := by
    rw [TcpLayerStepClock.step_clock_ite, TcpLayerStepClock.clockAt_of_lt effective (by
      have hmax : U64.max = 18446744073709551615 := U64.max_eq
      have hf : seq.FAR.val = 18446744073709551615 := by unfold seq.FAR; rfl
      omega)]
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
    · show mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back0 (some row)) at_ = ok (some row)
      rw [eread0]; simp
  obtain ⟨rows_final, htake, hcntF, hatF, hotherF⟩ :=
    take_general_open_after_kept_tick_row mem laws base net bytes sy ce effective effective
      hdec hseg hign hfind0 hclk htick' hslot2 hopen harr hfinal
  refine ⟨rows_final, htake, hcntF.trans ecnt0, hatF, fun j hj => ?_⟩
  rw [hotherF j hj]
  show mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back0 (some row)) j = _
  rw [eread0]; simp only [hj, ↓reduceIte]

/-- Closed-row (`<RST>`) counterpart of `take_general_open_fixed_row`. -/
theorem take_general_open_fixed_closed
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
    (hfar : effective.val < seq.FAR.val)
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
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count rows_final =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count base.rows ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows_final at_ = ok (some final) ∧
      (∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows_final j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row base.rows j) := by
  have hclk : Tcp.step_clock mem base effective = ok (effective, { base with clock := effective }) := by
    rw [TcpLayerStepClock.step_clock_ite, TcpLayerStepClock.clockAt_of_lt effective (by
      have hmax : U64.max = 18446744073709551615 := U64.max_eq
      have hf : seq.FAR.val = 18446744073709551615 := by unfold seq.FAR; rfl
      omega)]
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
    · show mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back0 (some row)) at_ = ok (some row)
      rw [eread0]; simp
  obtain ⟨rows_final, htake, hcntF, hatF, hotherF⟩ :=
    take_general_open_after_kept_tick_closed mem laws base net bytes sy ce effective effective
      hdec hseg hign hfind0 hclk htick' hslot2 hopen harr hfinal
  refine ⟨rows_final, htake, hcntF.trans ecnt0, hatF, fun j hj => ?_⟩
  rw [hotherF j hj]
  show mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back0 (some row)) j = _
  rw [eread0]; simp only [hj, ↓reduceIte]

end Helpers

section DataStillDue

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-! ## Section 4: `dataStillDue` discharge (all four open data states) -/

theorem arrive_open_ts_step_total {B E : Type} (c : conn.Conn B E) (value : U32) :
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

theorem exists_bind_none {α γ : Type} {m : Result α} {f : α → Result (arrive.Reply × γ)}
    (hm : ∃ a, m = ok a) (hf : ∀ a, ∃ final, f a = ok (arrive.Reply.None, final)) :
    ∃ final, Std.bind m f = ok (arrive.Reply.None, final) := by
  obtain ⟨a, ha⟩ := hm; obtain ⟨final, hb⟩ := hf a; exact ⟨final, by rw [ha, bind_ok, hb]⟩

private theorem exists_bind_none_spec {α γ : Type} {P : α → Prop} {m : Result α}
    {f : α → Result (arrive.Reply × γ)}
    (hm : ∃ a, m = ok a ∧ P a) (hf : ∀ a, P a → ∃ final, f a = ok (arrive.Reply.None, final)) :
    ∃ final, Std.bind m f = ok (arrive.Reply.None, final) := by
  obtain ⟨a, ha, hp⟩ := hm; obtain ⟨final, hb⟩ := hf a hp; exact ⟨final, by rw [ha, bind_ok, hb]⟩

theorem arrive_open_sync_total_est_data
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
          send := { c.incarnation.send with max_window := mw, fin := f } }, recovery_exit := none } : conn.Conn Bf Rn) =
      { c with incarnation := { c.incarnation with
          has_rx_ack_window := true, last_rx_ack_window := seg.window,
          send := { c.incarnation.send with max_window := mw } }, recovery_exit := none } := by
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
            send := { c.incarnation.send with max_window := i13 } },
          recovery_exit := none }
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
              send := { c.incarnation.send with max_window := i13 } },
            recovery_exit := none }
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

theorem arrive_open_sync_total_fallback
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

end DataStillDue

/-! ## Axiom checks -/

#print axioms rowTick_of_tickRun_fixed
#print axioms take_general_open_fixed_row
#print axioms take_general_open_fixed_closed
end TcpLayerTopDataCloseDueCompose
