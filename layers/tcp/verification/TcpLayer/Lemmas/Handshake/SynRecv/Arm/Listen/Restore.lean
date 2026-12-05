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
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Close.Arrive.Common.TimeWaitSendClean
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Handshake.SynRecv.Arm.Listen.Base
import TcpLayer.Lemmas.Handshake.SynRecv.Arm.Listen.Times
import TcpLayer.Lemmas.Handshake.SynRecv.Arm.Other.Rx
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Cases
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Defs
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Resumed
import TcpLayer.Lemmas.Handshake.SynRecv.Front
import TcpLayer.Lemmas.Handshake.SynRecv.Take
import TcpLayer.Lemmas.Recoverable.Tags
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.RowsInvPlus.Returns.RowRecordsReturnTwOfRun
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Rto.Specs
import TcpLayer.Lemmas.Timers.Tick.Calm.Mask
import TcpLayer.Lemmas.Timers.Tick.Close.Log
import TcpLayer.Lemmas.Timers.Tick.Close.Rel.TickCloseRelWithTiming
import TcpLayer.Lemmas.Timers.Tick.Close.Tw.TickRowTwRelWithTiming
import TcpLayer.Lemmas.Timers.Tick.Frame
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Lemmas.Timers.Tick.Take

/-! # A SYN-RECEIVED row reopened from TIME-WAIT back to TIME-WAIT: the arrival's obligation

RFC 6191 and RFC 9293 §3.10.7.4 (second and fourth checks): a SYN-RECEIVED
row reopened from TIME-WAIT that takes an <RST> at RCV.NXT, or a SYN at or
past it, returns to the saved TIME-WAIT state (`arrive.Conn.restore_time_wait`).

`arm_toListen_restore` proves `ArriveObl` for such an arrival from the front
(`SynRecvFront`), the classifier's `toListenRestore` outcome on the row after
its clock step (its decision `x` with `RecvOk`, and the row `c'` that
`restore_time_wait` returns), and the reset ring's answer that the row would
not owe a reset when the ring is full (`hwr`). The host step is
`arrive_toListen_restore_step_rel`. The TIME-WAIT log's times are no later
than the host clock (`ClockInv.host_time_le`, read through the record's
`HostReads`), so no later than the row's stepped clock `eff`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSynRecvFront TcpLayerTopHandshakeSynRecvArmListenBase
open TcpLayerTopHandshakeSynRecvArmListenTimes
open TcpLayerTopHandshakeSynRecvEndNextResumed
open TcpLayerTopTimersTickFrame (SlotUpdate rel_of_slot_update_with_records slotInv_host)
open TcpLayerTopTimersTickTake (raiseFlags)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvArmListenRestore

open TcpLayerArrive (ok_inj)

variable {M Bf Rn Rw Ow : Type}

/-- The restored row with `COLD_DEFERRED` and `COLD_IW` cleared keeps `ColdMaskSound`. -/
private theorem restoredRow_clear_cold {B E : Type} (row : conn.Conn B E) (sv : conn.Incarnation)
    (mask : U8) (h : ColdMaskSound (restoredRow row sv mask)) :
    ColdMaskSound (restoredRow row sv (mask &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW))) := by
  obtain ⟨_, htx, hrx⟩ := TcpLayerTopInv.clear_deferred_iw_bits mask
  refine ⟨fun ht => ?_, fun hr => ?_⟩
  · change ((mask &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW)).val &&& conn.COLD_TX.val) ≠ 0
    rw [htx]; exact h.1 ht
  · change ((mask &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW)).val &&& conn.COLD_RX.val) ≠ 0
    rw [hrx]; exact h.2 hr

/-- `close_row` of a row reads its cold mask only through `cold_mask &&& ~~~(COLD_DEFERRED |||
COLD_IW)`. -/
private theorem closedRow_restored_mask {B E : Type} (row : conn.Conn B E) (sv : conn.Incarnation)
    (m1 m2 : U8) (rep : conn.Reports)
    (h : (m1 &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW)) =
      (m2 &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW))) :
    TcpLayerTopCloseSpec.closedRow { restoredRow row sv m1 with reports := rep } =
      TcpLayerTopCloseSpec.closedRow { restoredRow row sv m2 with reports := rep } := by
  simp only [TcpLayerTopCloseSpec.closedRow, restoredRow, h]

/-- A TIME-WAIT row not due at `now` is live at any `at_ ≤ now`. -/
private theorem deferredTwLive_of_not_due {B E : Type} {at_ now : U64} {c : conn.Conn B E}
    (hdue : TcpLayerTopCloseSpec.isTimeWaitDue c now = false) (hle : at_.val ≤ now.val) :
    TcpLayerTopInv.DeferredTwLive at_ c := by
  intro htw
  have hnd : ¬ ((c.timers.time_wait.val < seq.FAR.val ∧ c.timers.time_wait.val ≤ now.val) ∨
      (now = seq.FAR ∧ c.tw_at_far = true)) := fun h => by
    have hd := (TcpLayerTopCloseSpec.isTimeWaitDue_eq_true_iff c now).mpr ⟨htw, h⟩
    rw [hdue] at hd; cases hd
  have hfar : seq.FAR.val = 18446744073709551615 := by unfold seq.FAR; rfl
  have htwle : c.timers.time_wait.val ≤ 18446744073709551615 := by scalar_tac
  by_cases hlt : c.timers.time_wait.val < seq.FAR.val
  · left
    have hgt : ¬ c.timers.time_wait.val ≤ now.val := fun hle' => hnd (Or.inl ⟨hlt, hle'⟩)
    omega
  · have heq : c.timers.time_wait = seq.FAR := UScalar.eq_of_val_eq (by omega)
    cases hf : c.tw_at_far
    · exact Or.inr ⟨heq, rfl⟩
    · left
      rw [heq]
      have hne : now ≠ seq.FAR := fun e => hnd (Or.inr ⟨e, hf⟩)
      have hne' : now.val ≠ seq.FAR.val := fun e => hne (UScalar.eq_of_val_eq e)
      have hnowle : now.val ≤ 18446744073709551615 := by scalar_tac
      omega

/-- A SYN-RECEIVED row reopened from TIME-WAIT whose `toListen` arrival
returns it to TIME-WAIT meets the arrival's obligation, naming its witness
(`TimeWaitTakenRecords`). -/
theorem arm_toListen_restore_records {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl}
    {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {segIn : TcpProtoSpec.SegmentIn} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {at_ : Usize} {row : conn.Conn Bf Rn}
    {eff : U64} {s0 s2 : Tcp M Bf Rn Rw Ow} {back2 : Option (conn.Conn Bf Rn) → Rw}
    {sg : arrive.Seg} {ends : conn.Ends}
    (F : SynRecvFront mem laws config key s l now srcA dstA net bytes syns ce segIn decoded seg at_ row
      eff s0 s2 back2 sg ends)
    (hrel : TcpTopRel mem laws config key s l h)
    {cs : Nat → List (Inc Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hsr : row.state = .SynReceived)
    (hftw : row.reopen.from_tw = true)
    {init : List (Inc Msg)} {inc : Inc Msg}
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    -- The layer's record of the arrival.
    (hbelow_eq : tcpReading.below (downs h) (.record b) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (hloc_eq : segIn.ip.localAddress = tcpToAddr dstA)
    (hretRoute : segIn.facts.returnRoute.isSome → segIn.ip.ipOptions.any ipOptionUnderstood)
    (htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s') →
      (tcpTakes mem).arrive s now b = ok (.Done, s'))
    -- The reset ring: when it is full, the row would owe no reset.
    (hwr : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok false)
    -- The row's step and the classifier's `toListenRestore` outcome on it.
    {c' : conn.Conn Bf Rn}
    (hopen : arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } decoded sg bytes ends ce eff =
        ok (.None, c'))
    {x : Rx} (hx_arr : x.arrival = (arrOf srcA dstA segIn seg).arrival)
    (hx_bytes : x.bytes = segIn.bytes) (hx_t : x.t = eff.val) (hx_act : x.d.action = .toListen)
    (hchallenge : ChallengeArrivalOk (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig
      inc.agreed (entries inc.log) x)
    (hrecv : ∀ net, network inc.pair = some net →
      RecvOk net (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x)
    (hrow : arrive.Conn.restore_time_wait_at mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } eff = ok c') :
    TcpLayerTopCloseArriveCommon.TimeWaitTakenRecords mem laws config key s cs l h now b := by
  have hft : HasFourTuple row.state := by rw [hsr]; trivial
  obtain ⟨hb, hfits, hret, hdisp, hxt⟩ := arm_inputs F hR hRows hft hm hbelow_eq hloc_eq hretRoute
    hx_arr hx_bytes hx_t
  have hneClosed : row.state ≠ .Closed := by rw [hsr]; intro impossible; cases impossible
  have active : ActiveRowInc mem laws s cs l at_ row inc :=
    ⟨hslot, hneClosed, by rw [hcs_nm]; simp, hm⟩
  obtain ⟨_, _, sv, _, _, present, _, saved⟩ := savedTw_of_rowsInv hRows active hftw
  -- The saved TIME-WAIT incarnation owes no keep-alive (`SavedRestoreWf.probe_clear`).
  have restoreWf : TcpLayerTopTimersTickSlot.SavedRestoreWf sv row.now.val := by
    have body := saved
    unfold SavedTw TcpLayerTopTimersTickSlot.ReopenBody at body
    dsimp only at body
    repeat (first | exact body.1 | replace body := body.2)
  have noProbe : sv.keep_alive_owed = .No := restoreWf.probe_clear
  let timed := { row with now := eff }
  obtain ⟨mask, restore, hmask, refresh⟩ :=
    TcpLayerTopTimersTickRto.restore_time_wait_refresh_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst timed sv present
  let restoredM := restoredRow timed sv mask
  have hcoldM : ColdMaskSound restoredM :=
    (TcpLayerTopTimersTickCalmMask.refresh_cold_mask_sound
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst _ _ refresh).2
  -- A restored row past its deadline is closed at once (`restore_time_wait_at`); the host step
  -- goes through it with `COLD_DEFERRED` and `COLD_IW` already clear, as `close_row` leaves them.
  let mask0 : U8 := if TcpLayerTopCloseSpec.isTimeWaitDue restoredM eff = true then
    mask &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW) else mask
  let restored := restoredRow timed sv mask0
  have hdueEq : TcpLayerTopCloseSpec.isTimeWaitDue restored eff =
      TcpLayerTopCloseSpec.isTimeWaitDue restoredM eff := rfl
  have hcold : ColdMaskSound restored := by
    by_cases hd : TcpLayerTopCloseSpec.isTimeWaitDue restoredM eff = true
    · have hm0 : mask0 = mask &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW) := ite_eq_left hd
      show ColdMaskSound (restoredRow timed sv mask0)
      rw [hm0]; exact restoredRow_clear_cold timed sv mask hcoldM
    · have hm0 : mask0 = mask := ite_eq_right hd
      show ColdMaskSound (restoredRow timed sv mask0)
      rw [hm0]; exact hcoldM
  have hmaskLim0 : (mask0.val &&& conn.COLD_LIMITED.val) = (sv.cold_mask.val &&& conn.COLD_LIMITED.val) := by
    have h1 := TcpLayerTopTimersTickRto.timeWaitRestoreRow_lim
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      timed sv mask refresh
    by_cases hd : TcpLayerTopCloseSpec.isTimeWaitDue restoredM eff = true
    · have hm0 : mask0 = mask &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW) := ite_eq_left hd
      rw [hm0, TcpLayerTopInv.clear_deferred_iw_limited]; exact h1
    · have hm0 : mask0 = mask := ite_eq_right hd
      rw [hm0]; exact h1
  have hmask0 : (mask0.val &&& conn.COLD_DEFERRED.val) ≠ 0 →
      (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 := by
    by_cases hd : TcpLayerTopCloseSpec.isTimeWaitDue restoredM eff = true
    · have hm0 : mask0 = mask &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW) := ite_eq_left hd
      rw [hm0, (TcpLayerTopInv.clear_deferred_iw_bits mask).1]; intro h0; exact absurd rfl h0
    · have hm0 : mask0 = mask := ite_eq_right hd
      rw [hm0]; intro h0; rw [hmask] at h0; exact h0
  have hneClosed0 : row.state ≠ .Closed := by rw [hsr]; intro impossible; cases impossible
  have hlive0 : (mask0.val &&& conn.COLD_DEFERRED.val) ≠ 0 →
      TcpLayerTopInv.DeferredTwLive s.deferred_at restored := by
    by_cases hd : TcpLayerTopCloseSpec.isTimeWaitDue restoredM eff = true
    · have hm0 : mask0 = mask &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW) := ite_eq_left hd
      rw [hm0, (TcpLayerTopInv.clear_deferred_iw_bits mask).1]; intro h0; exact absurd rfl h0
    · intro hbit
      have hrowbit := hmask0 hbit
      have hdm : s.deferred_mask ≠ 0#u8 := fun h0 => by
        apply hrel.host_queue.deferred_rows_sync ⟨at_, row, hslot, hneClosed0, hrowbit⟩
        rw [h0]; apply UScalar.eq_of_val_eq; rw [UScalar.val_and]; simp
      have hda : s.deferred_at.val ≤ eff.val :=
        Nat.le_trans (hrel.clock_inv.deferred_clock hdm) (by rw [F.eff_eq]; exact Nat.le_max_right _ _)
      refine deferredTwLive_of_not_due ?_ hda
      rw [hdueEq]
      simpa using hd
  have restoredState : c'.incarnation.state = TcpLayerTier1.restoredTimeWaitState sv eff :=
    TcpLayerTier1.restore_time_wait_at_state _ _ _ _ timed c' eff sv present hrow
  have notListening : c'.incarnation.state ≠ .Listen := by
    rw [restoredState]
    unfold TcpLayerTier1.restoredTimeWaitState
    split <;> exact nofun
  obtain ⟨presentStamp, ecr, hmarks⟩ := TcpLayerTopHandshakeSynRecvTake.stampMarks_exists sg
  have hspec := (F.take_spec hsr false presentStamp ecr hmarks hwr).2 (fun h0 => by cases h0.2)
  -- The restored row can close at once (expired deadline), so the reset marks follow its state.
  obtain ⟨tos, hop, hrm⟩ := TcpLayerTopHandshakeSynRecvArmOtherRx.resetMarks_exists
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c'
  have htk := (hspec .None c' tos hop _ hopen hrm
    ⟨(fun h0 => (notListening h0.2).elim), fun _ => rfl⟩).1 rfl
  have hn : row.now.val ≤ eff.val :=
    Nat.le_trans (hrel.clock_inv.row_now_le at_ row hslot) (by rw [F.eff_eq]; exact Nat.le_max_right _ _)
  have hclk2 : s2.clock.val = max (callTime now) s.clock.val := by rw [F.clock2]; exact F.eff_eq
  have hrep : (row.reports.pending || s2.reports_owed) = s.reports_owed :=
    reports_back hrel.host_queue hslot _ F.reports_owed
  -- The TIME-WAIT log's times are no later than the host clock, so than `eff`.
  have htimes : ∀ pre prev, cs (slotRecordId at_ row) = pre ++ [prev, inc] →
      ∀ ev ∈ prev.proto, ev.time ≤ eff.val := by
    intro pre prev hcs ev hev
    have hprev : prev ∈ cs (slotRecordId at_ row) := by rw [hcs]; simp
    have hent := TcpLayerTopRecoverable.entries_time_le_of_hostReads hR
      hrel.clock_inv.host_time_le hm.in_names prev hprev
    have hle := proj_time_le hent ev hev
    rw [F.eff_eq]
    exact Nat.le_trans hle (Nat.le_max_right _ _)
  let event := TcpLayerTopHandshakeSynRecvEndNextDefs.endEv (slotRecordId at_ row) inc.pair x segIn.ip
  let middle : Tcp M Bf Rn Rw Ow :=
    { s2 with rows := back2 (some restored), reports_owed := row.reports.pending || s2.reports_owed }
  obtain ⟨related, atRestore, onRestore, recs⟩ :=
    TcpLayerTopHandshakeSynRecvEndNextCases.arrive_toListen_restore_step_rel (b := b) (s' := middle) (hs'_gen := F.generation) sv mask0 present
      hrel hR hRows hNB hDue hslot hsr hftw hcs_nm hm hx_act hxt hb hfits
      hret hdisp hchallenge hrecv hclk2 F.owed F.owed_start F.owed_len F.key_eq F.turn hrep F.advice_owed
      F.deferred_mask F.deferred_at (F.back_count _) (F.back_other _) eff hn
      (Nat.le_of_eq (congrArg UScalar.val F.clock2).symm) (F.back_at _) noProbe hmask0
      (fun pre prev hcs => ⟨rxs_dropLast_time_le (htimes pre prev hcs),
        lastKeepAliveTime_dropLast_le (htimes pre prev hcs)⟩) hcold hlive0
      (fun _ _ hL old => TcpLayerTopRowsInvPlusReturns.rowRecords_restored_of_rows hRows hslot hsr
        hftw present hL old.saved hn rfl hmaskLim0)
  change TcpTopRel mem laws config key middle (l ++ [event]) (h ++ [.below b]) at related
  have run := hrow
  unfold arrive.Conn.restore_time_wait_at at run
  rw [restore, bind_ok, TcpLayerTopCloseSpec.time_wait_due_spec] at run
  change (do
    let elapsed ← ok (TcpLayerTopCloseSpec.isTimeWaitDue restoredM eff)
    if elapsed then
        arrive.Conn.close_row _ _ _ _
          { restoredM with reports := { restoredM.reports with close := .Normal, pending := true } }
      else ok restoredM) = ok c' at run
  cases expired : TcpLayerTopCloseSpec.isTimeWaitDue restoredM eff
  · rw [expired, bind_ok] at run
    have hm0 : mask0 = mask := ite_eq_right (by rw [expired]; exact Bool.false_ne_true)
    have hrr : restoredM = restored := by
      show restoredRow timed sv mask = restoredRow timed sv mask0
      rw [hm0]
    have same : c' = restored := (ok_inj run).symm.trans hrr
    subst c'
    exact ⟨middle, [event], htake_arr _ _ htk, related, recs, atRestore, onRestore⟩
  · rw [expired, bind_ok] at run
    have shapeM : c' = TcpLayerTopCloseSpec.closedRow
        { restoredM with reports := { restoredM.reports with close := .Normal, pending := true } } :=
      ok_inj (run.symm.trans (TcpLayerTopCloseSpec.close_row_spec
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst _))
    have hm0 : mask0 = mask &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW) := ite_eq_left expired
    have shape : c' = TcpLayerTopCloseSpec.closedRow
        { restored with reports := { restored.reports with close := .Normal, pending := true } } := by
      rw [shapeM]
      exact closedRow_restored_mask timed sv mask mask0 _
        (by rw [hm0, TcpLayerTopInv.clear_deferred_iw_idem])
    have shapeAtClock : c' = TcpLayerTopCloseSpec.closedRow
        { restored with
          now := if restored.now.val < eff.val then eff else restored.now,
          reports := { restored.reports with close := .Normal, pending := true } } := by
      have time : restored.now = eff := rfl
      simp only [time, Nat.lt_irrefl, ↓reduceIte]
      exact shape
    have due := (TcpLayerTopCloseSpec.isTimeWaitDue_eq_true_iff restored eff).mp (hdueEq.trans expired)
    obtain ⟨cs1, reads1, rows1, nb1, due1, rec1⟩ := recs
    have slotRead : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row middle.rows at_ =
        ok (some restored) := F.back_at restored
    have slot1 : SlotSome mem middle at_ restored := by
      obtain ⟨n, cnt, inside, _⟩ := hslot
      refine ⟨n, ?_, inside, slotRead⟩
      rw [show middle.rows = back2 (some restored) from rfl, F.back_count]; exact cnt
    obtain ⟨stored, writeClose, readClose, mutateClose⟩ := laws.rows.1 middle.rows at_
    obtain rfl : stored = some restored := ok_inj (readClose.symm.trans slotRead)
    obtain ⟨suffix, afterClose, atClose, _, _, _, closed1, _, cs2, reads2, rows2, nb2, due2, off2,
      onClose⟩ :=
      TcpLayerTopTimersTickCloseTw.close_expired_time_wait_frame related reads1 rows1 nb1 due1
        F.clock2 slot1 mutateClose shapeAtClock
        ⟨due.1, due.2.imp (fun finite => ⟨finite.2, finite.1⟩) id⟩
    let virtual : Tcp M Bf Rn Rw Ow := raiseFlags c' { middle with rows := writeClose (some c') }
    let final : Tcp M Bf Rn Rw Ow :=
      { s2 with rows := back2 (some c'), reports_owed := c'.reports.pending || s2.reports_owed }
    have pending : c'.reports.pending = true := congrArg (·.reports.pending) shape
    have advice : c'.retrans.negative_advice_owed = row.retrans.negative_advice_owed :=
      congrArg (·.retrans.negative_advice_owed) shape
    have advKept : (c'.retrans.negative_advice_owed || s2.advice_owed) = s2.advice_owed := by
      cases flag : s2.advice_owed
      · have clear := hrel.host_queue.advice_owed_sound (F.advice_owed.symm.trans flag) at_ row hslot
        rw [advice, clear]
        rfl
      · simp [flag]
    obtain ⟨count, read⟩ := laws.rows.2.1 middle.rows at_ restored writeClose mutateClose c'
    have updated : SlotUpdate mem virtual final at_ c' :=
      { clock := rfl, owed := rfl, owed_start := rfl, owed_len := rfl, key_eq := rfl, turn := rfl,
        deferred_mask := rfl, deferred_at := rfl
        count := by
          change _ = mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count (writeClose (some c'))
          rw [count, F.back_count, show middle.rows = back2 (some restored) from rfl, F.back_count]
        other := fun j different => by
          change _ = mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (writeClose (some c')) j
          rw [read j, ite_eq_right different, F.back_other _ j different]
          exact (F.back_other _ j different).symm
        at_row := F.back_at _ }
    have vslot : SlotSome mem virtual at_ c' := by
      obtain ⟨n, cnt, inside, _⟩ := hslot
      refine ⟨n, ?_, inside, ?_⟩
      · change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count (writeClose (some c')) = ok n
        rw [count, show middle.rows = back2 (some restored) from rfl, F.back_count]; exact cnt
      · change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (writeClose (some c')) at_ = ok (some c')
        rw [read at_, ite_eq_left rfl]
    have reports : final.reports_owed = true := by
      change c'.reports.pending || s2.reports_owed = true
      rw [pending]; rfl
    have keepAdvice : virtual.advice_owed = final.advice_owed := advKept
    obtain ⟨framed, rowsF, nbF, dueF⟩ := rel_of_slot_update_with_records afterClose reads2 rows2
      nb2 due2 vslot updated (fun _ => reports)
      (fun owes => keepAdvice.symm.trans owes) rfl rfl rfl rfl rfl rfl rfl rfl
      (fun _ old => old)
      (fun prior => slotInv_host prior rfl (fun _ => reports) (fun owes => keepAdvice.symm.trans owes))
    refine ⟨final, [event] ++ suffix, htake_arr _ _ htk, ?_, ?_, ?_, ?_⟩
    · simpa only [List.append_assoc] using framed
    · -- The slot is CLOSED after the close: the other rows keep their records.
      rw [← List.append_assoc]
      exact ⟨cs2, reads2, rowsF, nbF, dueF, fun hold =>
        TcpLayerTopRowsInvPlus.recordsInv_gone (rec1 hold)
          ((F.back_count c').trans (F.back_count restored).symm)
          (fun j hj => (F.back_other c' j hj).trans (F.back_other restored j hj).symm)
          slot1 (F.back_at c') (by rw [closed1]; exact id) off2⟩
    · intro e member t time
      rcases List.mem_append.mp member with arrived | closed
      · exact atRestore e arrived t time
      · rw [← hxt, hx_t]
        exact atClose e closed t time
    · intro recoverable
      rw [← hxt, hx_t] at onRestore recoverable
      simpa only [List.append_assoc, ← hxt, hx_t] using onClose (onRestore recoverable)

/-- `arm_toListen_restore_records` without the witness. -/
theorem arm_toListen_restore_taken {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl}
    {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {segIn : TcpProtoSpec.SegmentIn} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {at_ : Usize} {row : conn.Conn Bf Rn}
    {eff : U64} {s0 s2 : Tcp M Bf Rn Rw Ow} {back2 : Option (conn.Conn Bf Rn) → Rw}
    {sg : arrive.Seg} {ends : conn.Ends}
    (F : SynRecvFront mem laws config key s l now srcA dstA net bytes syns ce segIn decoded seg at_ row
      eff s0 s2 back2 sg ends)
    (hrel : TcpTopRel mem laws config key s l h)
    {cs : Nat → List (Inc Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hsr : row.state = .SynReceived)
    (hftw : row.reopen.from_tw = true)
    {init : List (Inc Msg)} {inc : Inc Msg}
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    -- The layer's record of the arrival.
    (hbelow_eq : tcpReading.below (downs h) (.record b) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (hloc_eq : segIn.ip.localAddress = tcpToAddr dstA)
    (hretRoute : segIn.facts.returnRoute.isSome → segIn.ip.ipOptions.any ipOptionUnderstood)
    (htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s') →
      (tcpTakes mem).arrive s now b = ok (.Done, s'))
    -- The reset ring: when it is full, the row would owe no reset.
    (hwr : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok false)
    -- The row's step and the classifier's `toListenRestore` outcome on it.
    {c' : conn.Conn Bf Rn}
    (hopen : arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } decoded sg bytes ends ce eff =
        ok (.None, c'))
    {x : Rx} (hx_arr : x.arrival = (arrOf srcA dstA segIn seg).arrival)
    (hx_bytes : x.bytes = segIn.bytes) (hx_t : x.t = eff.val) (hx_act : x.d.action = .toListen)
    (hchallenge : ChallengeArrivalOk (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig
      inc.agreed (entries inc.log) x)
    (hrecv : ∀ net, network inc.pair = some net →
      RecvOk net (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x)
    (hrow : arrive.Conn.restore_time_wait_at mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } eff = ok c') :
    TcpLayerTopCloseArriveCommon.TimeWaitTaken mem laws config key s l h now b :=
  (arm_toListen_restore_records F hrel hR hRows hNB hDue hslot hsr hftw hcs_nm hm hbelow_eq hloc_eq
    hretRoute htake_arr hwr hopen hx_arr hx_bytes hx_t hx_act hchallenge hrecv hrow).toTaken

/-- The taken step supplies the public arrival obligation. -/
theorem arm_toListen_restore {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl}
    {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {segIn : TcpProtoSpec.SegmentIn} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {at_ : Usize} {row : conn.Conn Bf Rn}
    {eff : U64} {s0 s2 : Tcp M Bf Rn Rw Ow} {back2 : Option (conn.Conn Bf Rn) → Rw}
    {sg : arrive.Seg} {ends : conn.Ends}
    (F : SynRecvFront mem laws config key s l now srcA dstA net bytes syns ce segIn decoded seg at_ row
      eff s0 s2 back2 sg ends)
    (hrel : TcpTopRel mem laws config key s l h)
    {cs : Nat → List (Inc Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hsr : row.state = .SynReceived)
    (hftw : row.reopen.from_tw = true)
    {init : List (Inc Msg)} {inc : Inc Msg}
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    -- The layer's record of the arrival.
    (hbelow_eq : tcpReading.below (downs h) (.record b) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (hloc_eq : segIn.ip.localAddress = tcpToAddr dstA)
    (hretRoute : segIn.facts.returnRoute.isSome → segIn.ip.ipOptions.any ipOptionUnderstood)
    (htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s') →
      (tcpTakes mem).arrive s now b = ok (.Done, s'))
    -- The reset ring: when it is full, the row would owe no reset.
    (hwr : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok false)
    -- The row's step and the classifier's `toListenRestore` outcome on it.
    {c' : conn.Conn Bf Rn}
    (hopen : arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } decoded sg bytes ends ce eff =
        ok (.None, c'))
    {x : Rx} (hx_arr : x.arrival = (arrOf srcA dstA segIn seg).arrival)
    (hx_bytes : x.bytes = segIn.bytes) (hx_t : x.t = eff.val) (hx_act : x.d.action = .toListen)
    (hchallenge : ChallengeArrivalOk (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig
      inc.agreed (entries inc.log) x)
    (hrecv : ∀ net, network inc.pair = some net →
      RecvOk net (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x)
    (hrow : arrive.Conn.restore_time_wait_at mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } eff = ok c') :
    ArriveObl mem laws config key s l h now b :=
    (@arm_toListen_restore_taken M Bf Rn Rw Ow mem laws config key s l h now b srcA dstA net bytes syns ce segIn
    decoded seg at_ row eff s0 s2 back2 sg ends F hrel cs hR hRows hNB hDue hslot hsr
    hftw init inc hcs_nm hm hbelow_eq hloc_eq hretRoute htake_arr hwr c' hopen x hx_arr
    hx_bytes hx_t hx_act hchallenge hrecv hrow).toArriveObl

#print axioms arm_toListen_restore_records
#print axioms arm_toListen_restore

end TcpLayerTopHandshakeSynRecvArmListenRestore
