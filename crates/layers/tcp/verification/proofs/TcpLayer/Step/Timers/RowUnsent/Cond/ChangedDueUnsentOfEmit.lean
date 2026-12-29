import TcpLayer.Lemmas.NothingLeft.RowAcked
import TcpLayer.Lemmas.Timers.Tick.Close.Row
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Host
import TcpLayer.Lemmas.Frame.Host.Due
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.Frame.Frame
import TcpLayer.Lemmas.Row.Reads.Frame.OfStates
import TcpLayer.Lemmas.Row.Reads.Log
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Recovery.FastGate
import TcpLayer.Lemmas.Row.Recovery.Frame
import TcpLayer.Lemmas.Row.Recovery.R1
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Burst.Lex6Le
import TcpLayer.Lemmas.Timers.Burst.TakeOwedBurstLt
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs.RowSackCongAfterEmit
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Data.Send.SendRoomSpec
import TcpLayer.Lemmas.Timers.RowUnsent.Cond.SentCorePreservedUnsentAfterSent
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskEval
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Inv.TopInv.SynAckHeldReads
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopFrame (Part Fld Obs rowMatchesInc_row_step Inc.appendOwn appendOwn_entries
  appendOwn_proto)
open TcpLayerTopFrameHost (SlotStep ChangedPairs active_after active_before slot_after slot_before
  recordId_eq other_id_ne names_after)
open TcpLayerTopFrameHostRows (ChangedRows rowsInv_after)
open TcpLayerTopFrameHostDue (ChangedNotBefore ChangedDue notBefore_after due_after)
open TcpLayerTopRowsInvPlus (RowRecords RecordsInv TcpTopInvPlus recordsInv_after)
open TcpLayerTopRowRecovery (RowRecovery)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowPath (RowPathCong)
open TcpLayerTopRowSack (RowSackCong)
open TcpLayerStepClock (stepped effNow step_clock_eq effNow_val)
open TcpLayerTopTimersBurst (unsentAfterSent planOccupies refusedRow refusalPhase unsentAfterSent_persist unsentAfterSent_finite_persist
  unsentAfterSent_persistWake unsentAfterSent_timersWake)
open TcpLayerTopTimersBurstHost (PreparedRowReady build_header_and_len)
open TcpLayerTopTimersRowEmit (rowNet SentCorePreserved emitChangedParts rowSendMore
  emitSentTag emitCallsEvs prepare_row_origin_spec emit_row_exec_spec emit_row_wire_spec
  changedPairs_of_fourTuple)
open TcpLayerTopTimersRowEmitInputs (emitAuxNil emitBaseKeptObs rowPathCong_after_emit
  rowSackCong_after_emit)
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersRowUnsentCond

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section UnsentEmitEquiv

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-- `RowMatchesInc` depends on the call log `l` only through `toHostLog l`. -/
theorem rowMatchesInc_of_toHostLog_eq {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l₁ l₂ : List (CallsEv Msg)} {nm : Nat} {r : conn.Conn Bf Rn} {inc : Inc Msg}
    (hlog : toHostLog l₂ = toHostLog l₁)
    (hm : RowMatchesInc deviceMtu lwB lwE l₁ nm r inc) :
    RowMatchesInc deviceMtu lwB lwE l₂ nm r inc :=
  { hm with
    in_names := by rw [hlog]; exact hm.in_names
    listen_sync := fun hlis => by rw [hlog]; exact hm.listen_sync hlis
    passive_binding_sync := by rw [hlog]; exact hm.passive_binding_sync
    syn_recv_listen_carried := fun a b => by
      rw [hlog]; exact hm.syn_recv_listen_carried a b }

/-- A refusal moves SND.NXT only within what is outstanding, so the row probes as before. -/
private theorem probing_unsentAfterSent {B E : Type} {occ : Bool} {after : conn.Conn B E}
    (bounds : after.send.una.val ≤ after.send.next.val ∧ after.send.next.val ≤ after.send.max.val) :
    TcpEffect.probing (unsentAfterSent occ after) = TcpEffect.probing after := by
  by_cases flat : after.send.max = after.send.una
  · have moved := unsentAfterSent_next_bounds (occ := occ) after bounds.2
    have same := congrArg UScalar.val flat
    have next : (unsentAfterSent occ after).send.next = after.send.next := UScalar.eq_of_val_eq (by omega)
    exact TcpEffect.probing_congr rfl rfl rfl rfl next rfl rfl
  · exact (TcpEffect.probing_of_max_ne (row := unsentAfterSent occ after) flat).trans (TcpEffect.probing_of_max_ne flat).symm

/-- Transfer `RowMatchesInc` from `Layer.emit`'s `(after, emitCallsEvs .. emitAuxNil)`
to `Layer.unsent`'s `(row', [CallsEv.unsentSeg ..])`. -/
theorem rowMatchesInc_unsent_of_emit {Bf Rn : Type} {occ : Bool}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l' : List (CallsEv Msg)} {nm : Nat} {after : conn.Conn Bf Rn}
    {pair : Pair Address} {t : Nat} {tx : Tx} {more : SendMore}
    {refusal : IpRefusal} {inc2 : Inc Msg}
    (hm : RowMatchesInc deviceMtu lwB lwE (l' ++ emitCallsEvs nm pair t tx more emitAuxNil) nm after inc2)
    (bounds : after.send.una.val ≤ after.send.next.val ∧ after.send.next.val ≤ after.send.max.val)
    -- a refused segment that occupied sequence space left SND.NXT past ISS; an
    -- acknowledgment alone leaves the row as `sent` made it, a held SYN,ACK still owed
    (cursor : occ = true → after.state ≠ .TimeWait → after.send.next ≠ after.send.iss) :
    RowMatchesInc deviceMtu lwB lwE (l' ++ [CallsEv.unsentSeg nm pair tx more refusal true]) nm
      (unsentAfterSent occ after) inc2 := by
  have hlog : toHostLog (l' ++ [CallsEv.unsentSeg nm pair tx more refusal true]) =
      toHostLog (l' ++ emitCallsEvs nm pair t tx more emitAuxNil) := by
    rw [toHostLog_append, toHostLog_append, toHostLog_unsentSeg_eq_emitCallsEvs]
  have hm1 := rowMatchesInc_of_toHostLog_eq hlog hm
  refine rowMatchesInc_row_step hm1 [.sendNext]
    (fun p away => part_same_unsentAfterSent after p (fun next => away (next ▸ List.mem_singleton_self _)))
    ?_
  intro f hit
  have readsNext : f = Fld.owed_sync ∨ f = Fld.window_probe_sync := by
    cases f <;> first | exact .inl rfl | exact .inr rfl | cases hit
  rcases readsNext with rfl | rfl
  swap
  · exact hm.window_probe_sync.row_frame (fun four up => ⟨four, up⟩) rfl (probing_unsentAfterSent bounds)
  intro four r member
  rcases hm.owed_sync four r member with ack | ⟨rfl, owed, nextMax, rest⟩ | ⟨rfl, nextIss⟩
  · exact Or.inl ack
  · refine Or.inr (Or.inl ⟨rfl, owed, ?_, rest⟩)
    change (unsentAfterSent occ after).incarnation.send.next = after.incarnation.send.max
    cases recovery : refusalPhase occ after <;>
      simp only [unsentAfterSent, recovery] <;> exact nextMax
  · by_cases timeWait : after.state = .TimeWait
    · refine Or.inr (Or.inr ⟨rfl, ?_⟩)
      have unaMax := congrArg UScalar.val (hm.tw_una_max timeWait)
      obtain ⟨lower, upper⟩ := bounds
      have nextMax : after.send.next = after.send.max := by
        apply UScalar.eq_of_val_eq
        omega
      change (unsentAfterSent occ after).incarnation.send.next = after.incarnation.send.iss
      cases recovery : refusalPhase occ after <;>
        simp only [unsentAfterSent, recovery] <;> first | exact nextIss | exact nextMax.symm.trans nextIss
    · cases hocc : occ with
      | true => exact (cursor hocc timeWait nextIss).elim
      | false =>
        refine Or.inr (Or.inr ⟨rfl, ?_⟩)
        change (unsentAfterSent false after).incarnation.send.next = after.incarnation.send.iss
        exact nextIss

variable {M Bf Rn Rw Ow : Type}

/-- Transfer `ChangedRows` from `Layer.emit`'s post-state `(s_emit, after, evs_emit)` to
`Layer.unsent`'s post-state `(s'', row', [ev_unsent])`. -/
theorem changedRows_unsent_of_emit {occ : Bool}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s_emit s'' : Tcp M Bf Rn Rw Ow} {cs' : Nat → List (Inc Msg)}
    {l' : List (CallsEv Msg)} {at_ : Usize} {_old after : conn.Conn Bf Rn}
    {pair : Pair Address} {t : Nat} {tx : Tx} {more : SendMore}
    {refusal : IpRefusal} {inc2 : Inc Msg}
    (hslot_emit : SlotSome mem s_emit at_ after)
    (hslot'' : SlotSome mem s'' at_
      (unsentAfterSent occ after))
    (hft : HasFourTuple after.state)
    (hgl : (cs' (slotRecordId at_ after)).getLast? = some inc2)
    (hrm_emit : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws)
      (l' ++ emitCallsEvs (slotRecordId at_ after) pair t tx more emitAuxNil)
      (slotRecordId at_ after) after inc2)
    (hrm_unsent : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws)
      (l' ++ [CallsEv.unsentSeg (slotRecordId at_ after) pair tx more refusal true])
      (slotRecordId at_ after)
      (unsentAfterSent occ after) inc2)
    (hCR : ChangedRows mem laws config key cookieKey deviceMtu s_emit cs'
      (l' ++ emitCallsEvs (slotRecordId at_ after) pair t tx more emitAuxNil)
      at_ after inc2) :
    let row' : conn.Conn Bf Rn :=
      (unsentAfterSent occ after)
    ChangedRows mem laws config key cookieKey deviceMtu s'' cs'
      (l' ++ [CallsEv.unsentSeg (slotRecordId at_ after) pair tx more refusal true])
      at_ row' inc2 := by
  let row' : conn.Conn Bf Rn :=
    (unsentAfterSent occ after)
  have hft' : HasFourTuple row'.state := hft
  have hne_cl : after.state ≠ .Closed := fun hc => by rw [hc] at hft; exact hft
  have hne_cl' : row'.state ≠ .Closed := hne_cl
  have hne_li' : row'.state ≠ .Listen := fun hl => by rw [hl] at hft'; exact hft'
  have hact_emit : ActiveRowInc deviceMtu mem laws s_emit cs'
      (l' ++ emitCallsEvs (slotRecordId at_ after) pair t tx more emitAuxNil)
      at_ after inc2 :=
    ⟨hslot_emit, hne_cl, hgl, hrm_emit⟩
  have w16 := hCR.slot_wf.connected
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18,
    f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29, _, _, _, hgen_pos⟩ := w16 hft
  have nextBounds := unsentAfterSent_next_bounds (occ := occ) after f4
  refine
    { cold_mask_sound := hCR.cold_mask_sound
      live_no_reset := hCR.live_no_reset
      live_no_close_report := hCR.live_no_close_report
      est_fin_none := hCR.est_fin_none
      est_recv_fin := hCR.est_recv_fin
      closed_fin_none := hCR.closed_fin_none
      iss_lt := hCR.iss_lt
      rx_shift_eq := hCR.rx_shift_eq
      retrans_limits_wf := hCR.retrans_limits_wf
      next_rtt_default := hCR.next_rtt_default
      syn_una_iss_sync := hCR.syn_una_iss_sync
      ts_offset_sync := hCR.ts_offset_sync
      receive_shift_sync := hCR.receive_shift_sync
      pre_sync_clean := hCR.pre_sync_clean
      send_max_le_buf := hCR.send_max_le_buf
      reopen_no_syn_data := hCR.reopen_no_syn_data
      listen_start_clean := hCR.listen_start_clean
      all_syns_ws := hCR.all_syns_ws
      slot_wf := { hCR.slot_wf with
          closed := fun hc => absurd hc hne_cl'
          listener := fun hl => absurd hl hne_li'
          connected := fun _ => ⟨f1, f2, f3.trans nextBounds.1, nextBounds.2, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16,
              f17, f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29,
              inc2, hgl, hrm_unsent, hgen_pos⟩ }
      closed_inc_ended := fun hno =>
        False.elim (hno ⟨at_, row', hslot'', hne_cl', rfl, hrm_unsent⟩)
      reopen_saved_sync := fun _ => hCR.reopen_saved_sync hact_emit }

/-- A refusal leaves the user timeout deadline: a refused segment that occupied sequence
space was a transmission, so SND.NXT is past SND.UNA before and after it. -/
theorem userTimeoutDeadline_unsent {B E : Type} {occ : Bool} (after : conn.Conn B E)
    (bounds : after.send.una.val ≤ after.send.next.val ∧ after.send.next.val ≤ after.send.max.val)
    (past : TcpEffect.halfOpenPassive after = true → occ = true → after.send.una.val < after.send.next.val) :
    userTimeoutDeadline (unsentAfterSent occ after) = userTimeoutDeadline after := by
  have passive : TcpEffect.halfOpenPassive (unsentAfterSent occ after) =
      TcpEffect.halfOpenPassive after := rfl
  have until_ : TcpEffect.resendUntil (unsentAfterSent occ after) = TcpEffect.resendUntil after :=
    TcpEffect.resendUntil_congr rfl rfl
  have answered : TcpEffect.resendAnswered (unsentAfterSent occ after) = TcpEffect.resendAnswered after :=
    TcpEffect.resendAnswered_congr rfl rfl rfl
  have held : TcpEffect.undelivered (unsentAfterSent occ after) = TcpEffect.undelivered after :=
    TcpEffect.undelivered_congr rfl rfl rfl rfl
  unfold userTimeoutDeadline
  rw [passive, until_, answered, held, probing_unsentAfterSent bounds]
  by_cases half : TcpEffect.halfOpenPassive after = true
  · have left : TcpEffect.resendLeft (unsentAfterSent occ after) = TcpEffect.resendLeft after := by
      cases occupied : occ with
      | false => exact TcpEffect.resendLeft_congr rfl rfl rfl
      | true =>
        have before : after.incarnation.send.next > after.incarnation.send.una := past half occupied
        have later : (unsentAfterSent true after).incarnation.send.next >
            (unsentAfterSent true after).incarnation.send.una :=
          (past half occupied).trans_le (unsentAfterSent_next_bounds (occ := true) after bounds.2).1
        unfold TcpEffect.resendLeft
        rw [decide_eq_true before, decide_eq_true later, Bool.true_or, Bool.true_or]
    rw [left]
    rfl
  · simp only [half, Bool.false_eq_true, ↓reduceIte]
    rfl

/-- A refusal leaves the keep-alive deadline. -/
private theorem keepAliveDeadline_unsent {B E : Type} {occ : Bool} {after : conn.Conn B E}
    (bounds : after.send.una.val ≤ after.send.next.val ∧ after.send.next.val ≤ after.send.max.val) :
    keepAliveDeadline (unsentAfterSent occ after) = keepAliveDeadline after := by
  unfold keepAliveDeadline
  rw [probing_unsentAfterSent bounds]
  rfl

/-- Transfer `ChangedNotBefore` from `(s_emit, after, evs_emit)` to `(s'', row', [ev_unsent])`. -/
theorem changedNotBefore_unsent_of_emit {occ : Bool}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s_emit s'' : Tcp M Bf Rn Rw Ow} {cs' : Nat → List (Inc Msg)}
    {l' : List (CallsEv Msg)} {at_ : Usize} {_old after : conn.Conn Bf Rn}
    {pair : Pair Address} {t : Nat} {tx : Tx} {more : SendMore}
    {refusal : IpRefusal} {inc2 : Inc Msg}
    (hslot_emit : SlotSome mem s_emit at_ after)
    (hclk_eq : s''.clock = s_emit.clock)
    (hft : HasFourTuple after.state)
    (hgl : (cs' (slotRecordId at_ after)).getLast? = some inc2)
    (hrm_emit : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws)
      (l' ++ emitCallsEvs (slotRecordId at_ after) pair t tx more emitAuxNil)
      (slotRecordId at_ after) after inc2)
    (hCR : ChangedRows mem laws config key cookieKey deviceMtu s_emit cs'
      (l' ++ emitCallsEvs (slotRecordId at_ after) pair t tx more emitAuxNil)
      at_ after inc2)
    (hCNB : ChangedNotBefore deviceMtu mem laws s_emit cs'
      (l' ++ emitCallsEvs (slotRecordId at_ after) pair t tx more emitAuxNil)
      at_ after inc2)
    (cursor : occ = true → after.state ≠ .TimeWait → after.send.next ≠ after.send.iss) :
    let row' : conn.Conn Bf Rn :=
      (unsentAfterSent occ after)
    ChangedNotBefore deviceMtu mem laws s'' cs'
      (l' ++ [CallsEv.unsentSeg (slotRecordId at_ after) pair tx more refusal true])
      at_ row' inc2 := by
  have hne_cl : after.state ≠ .Closed := fun hc => by rw [hc] at hft; exact hft
  have wf := hCR.slot_wf.connected hft
  have hact_emit : ActiveRowInc deviceMtu mem laws s_emit cs'
      (l' ++ emitCallsEvs (slotRecordId at_ after) pair t tx more emitAuxNil)
      at_ after inc2 :=
    ⟨hslot_emit, hne_cl, hgl, hrm_emit⟩
  exact
    { rto_floor := fun _ => hCNB.rto_floor hact_emit
      persist_floor := fun _ armed => by
        have kept := unsentAfterSent_finite_persist (sent := after) armed
        have persisted : (unsentAfterSent occ after).timers.persist = after.timers.persist := kept
        rw [persisted] at armed ⊢
        exact hCNB.persist_floor hact_emit armed
      persist_at_una := fun _ => by
        rw [hclk_eq]
        exact unsentAfterSent_persistWake wf.una_le_next (hCNB.persist_at_una hact_emit)
      time_wait_exact := fun _ => hCNB.time_wait_exact hact_emit
      time_wait_only := hCNB.time_wait_only
      user_timeout_valid := hCNB.user_timeout_valid
      idle_positive_and_eligible := hCNB.idle_positive_and_eligible
      idle_deadlines_exact := by
        obtain ⟨e1, e2, e3, e4, e5⟩ := hCNB.idle_deadlines_exact
        have bounds := And.intro wf.una_le_next wf.next_le_max
        refine ⟨e1, e2, e3, fun on => ⟨(e4 on).1.trans (keepAliveDeadline_unsent bounds).symm, (e4 on).2.trans ?_⟩,
          e5.frame rfl rfl rfl rfl rfl rfl rfl le_rfl
            (ready := fun kept ⟨eligible, idle, off⟩ => kept ⟨eligible, idle, (probing_unsentAfterSent bounds).symm.trans off⟩)⟩
        refine (userTimeoutDeadline_unsent after bounds fun half occupied => ?_).symm
        have state : after.state = .SynReceived := ((TcpEffect.halfOpenPassive_iff after).mp half).1
        have unaIss := (hCR.syn_una_iss_sync hft).1 (.inr state)
        refine Nat.lt_of_le_of_ne wf.una_le_next fun same => ?_
        exact cursor occupied (by rw [state]; nofun) ((UScalar.eq_of_val_eq same).symm.trans unaIss)
      rtt_min_floor := hCNB.rtt_min_floor
      timers_wake_eq := unsentAfterSent_timersWake hCNB.timers_wake_eq }

/-- Transfer `ChangedDue` from `(s_emit, after, evs_emit)` to `(s'', row', [ev_unsent])`. -/
theorem changedDue_unsent_of_emit {occ : Bool}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s_emit s'' : Tcp M Bf Rn Rw Ow} {cs' : Nat → List (Inc Msg)}
    {l' : List (CallsEv Msg)} {at_ : Usize} {_old after : conn.Conn Bf Rn}
    {pair : Pair Address} {t : Nat} {tx : Tx} {more : SendMore}
    {refusal : IpRefusal} {inc2 : Inc Msg}
    (hslot_emit : SlotSome mem s_emit at_ after)
    (hclk_eq : s''.clock = s_emit.clock)
    (hft : HasFourTuple after.state)
    (hgl : (cs' (slotRecordId at_ after)).getLast? = some inc2)
    (hrm_emit : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws)
      (l' ++ emitCallsEvs (slotRecordId at_ after) pair t tx more emitAuxNil)
      (slotRecordId at_ after) after inc2)
    (hCR : ChangedRows mem laws config key cookieKey deviceMtu s_emit cs'
      (l' ++ emitCallsEvs (slotRecordId at_ after) pair t tx more emitAuxNil)
      at_ after inc2)
    (hCDue : ChangedDue deviceMtu mem laws s_emit cs'
      (l' ++ emitCallsEvs (slotRecordId at_ after) pair t tx more emitAuxNil)
      at_ after inc2)
    (moved : occ = true → after.send.una.val < after.send.next.val) :
    let row' : conn.Conn Bf Rn :=
      (unsentAfterSent occ after)
    ChangedDue deviceMtu mem laws s'' cs'
      (l' ++ [CallsEv.unsentSeg (slotRecordId at_ after) pair tx more refusal true])
      at_ row' inc2 := by
  have hne_cl : after.state ≠ .Closed := fun hc => by rw [hc] at hft; exact hft
  have hact_emit : ActiveRowInc deviceMtu mem laws s_emit cs'
      (l' ++ emitCallsEvs (slotRecordId at_ after) pair t tx more emitAuxNil)
      at_ after inc2 :=
    ⟨hslot_emit, hne_cl, hgl, hrm_emit⟩
  have issUna := (hCR.slot_wf.connected hft).iss_le_una
  have unaNext := (hCR.slot_wf.connected hft).una_le_next
  have nextMax := (hCR.slot_wf.connected hft).next_le_max
  have flight := (hCR.slot_wf.connected hft).send_room
  have nextBounds := unsentAfterSent_next_bounds (occ := occ) after nextMax
  have persist := unsentAfterSent_persist (occ := occ) nextMax
  have persist_of_no_progress (hle : (unsentAfterSent occ after).send.next.val ≤ after.send.una.val) :
      (unsentAfterSent occ after).timers.persist = after.timers.persist := by
    rcases persist with kept | ⟨_, advanced⟩
    · exact kept
    · exact (Nat.not_lt_of_ge hle advanced).elim
  refine
    { owed_conn_replies := fun _ owed => by
        rcases hCDue.owed_conn_replies hact_emit owed with ready | held
        · exact Or.inl ready
        · cases occupied : occ with
          | false =>
            rw [hclk_eq]
            exact Or.inr held
          | true =>
            exact absurd (congrArg UScalar.val held.2.2.2.1) (issUna.trans_lt (moved occupied)).ne'
      active_open_syn_due := fun _ syn nextIss => by
        rw [hclk_eq]
        apply hCDue.active_open_syn_due hact_emit syn
        apply UScalar.eq_of_val_eq
        have lower := nextBounds.1
        have newEq : (unsentAfterSent occ after).send.next.val = after.send.iss.val :=
          congrArg UScalar.val nextIss
        exact Nat.le_antisymm (lower.trans_eq newEq) (issUna.trans unaNext)
      ack_deadline_armed := fun idx rx _ hidx hna hno => by
        rw [hclk_eq]
        obtain ⟨hs1, hs2, hs3, hdisj⟩ := hCDue.ack_deadline_armed idx rx hact_emit hidx hna hno
        refine ⟨hs1, hs2, hs3, ?_⟩
        rcases hdisj with h1 | ⟨ha, hb, hc⟩ | h3
        · exact Or.inl h1
        · refine Or.inr (Or.inl ⟨ha, hb, ?_⟩)
          rcases hc with hdef | hle
          · exact Or.inl (ackDeferredBelow_snoc_unsentSeg_iff.mpr
              (ackDeferredBelow_snoc_emitCallsEvs_iff.mp hdef))
          · exact Or.inr hle
        · exact Or.inr (Or.inr h3)
      unacked_rto_armed := fun t0 _ => by rw [hclk_eq]; exact hCDue.unacked_rto_armed t0 hact_emit
      unacked_retransmit_armed := fun _ hlt => by
        rw [hclk_eq]; exact hCDue.unacked_retransmit_armed hact_emit hlt
      window_waits := fun _ => by
        rcases persist with kept | ⟨off, advanced⟩
        · exact (hCDue.window_waits hact_emit).of_frame id (persist := .inl kept) (opening := fun opens => ⟨opens, .inl kept⟩)
        · exact .of_flight hrm_emit hft (hCR.slot_wf.connected hft) (advanced.trans_le nextBounds.2) fun _ => off
      fin_queued_progress := fun _ queued => by
        rw [hclk_eq]
        rcases persist with kept | ⟨_, advanced⟩
        · simp only [TcpLayerTopInv.QueuedOutputTimer, TcpLayerTopInv.QueuedTimerArmed]
          have persisted : (unsentAfterSent occ after).timers.persist = after.timers.persist := kept
          rw [persisted]
          exact hCDue.fin_queued_progress hact_emit queued
        · exact Or.inr (Or.inl (advanced.trans_le nextBounds.2))
      fin_queued_ready := fun _ => hCDue.fin_queued_ready hact_emit
      text_kept := fun _ => by
        rcases persist with kept | ⟨_, advanced⟩
        · exact (hCDue.text_kept hact_emit).of_frame id (persist := (congrArg UScalar.val kept).le)
        · exact .of_flight fun same =>
            Nat.ne_of_lt (advanced.trans_le nextBounds.2) (congrArg UScalar.val same)
      resend_kept := fun _ => by
        rw [hclk_eq]
        have kept := hCDue.resend_kept hact_emit
        by_cases occupied : occ = true
        · have answered := kept.back.resolve_right fun back =>
            (moved occupied).ne' (congrArg UScalar.val back.next)
          exact
            { synAck := fun _ same back _ =>
                absurd (congrArg UScalar.val (back.trans same.symm)) ((moved occupied).trans_le nextBounds.1).ne'
              back := .inl answered, expiry := (absurd answered ·), stamps := ⟨kept.stamps.come, kept.stamps.over⟩ }
        · obtain rfl := Bool.eq_false_iff.mpr occupied
          exact kept.of_frame id
      unsent_progress := fun _ connected notSyn queued allAcked => by
        simp only [TcpLayerTopInv.QueuedOutputTimer, TcpLayerTopInv.QueuedTimerArmed]
        rw [hclk_eq, persist_of_no_progress (nextBounds.2.trans_eq (congrArg UScalar.val allAcked).symm)]
        exact hCDue.unsent_progress hact_emit connected notSyn queued allAcked
      pending_reset_tracked := hCDue.pending_reset_tracked }

/-- `RowRecords` (`RowRecovery`, `RowReads`, `RowPathCong`, `RowSackCong`) is invariant
under the refusal cursor update (a refused send keeps its timer-resend frontier,
`lib.rs` `unsent_chosen`). -/
private theorem rowRecords_refusedRow {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    (after : conn.Conn Bf Rn) (inc : Inc Msg)
    (h : RowRecords deviceMtu lwE after inc)
    (hto : after.congestion.recovery = .Timeout → after.resend = .First →
      after.send.max.val ≤ after.send.una.val)
    (nextMax : after.send.next.val ≤ after.send.max.val) :
    RowRecords deviceMtu lwE (refusedRow after) inc :=
  ⟨TcpLayerTopRowRecovery.rowRecovery_frame h.1 [.sendNext]
    (by rr_parts_by [refusedRow, conn.Conn.send, conn.Conn.state, conn.Conn.congestion])
    TcpLayerTopRowRecovery.RFld.all (fun f _ => TcpLayerTopRowRecovery.RFld.logKept_same rfl f)
    (by
    rr_fields
    case r1 =>
      have old := h.1.r1
      refine ⟨fun f run pos => old.guard f run pos, fun f nx cnt pa nsa => ?_,
        fun f => old.report f, fun f run adv on => old.advised f run adv on,
        fun f run a z st => old.clock f run a z st⟩
      refine old.advice f (nx.imp_left fun atUna => ?_) cnt pa nsa
      change (match after.incarnation.congestion.recovery with
          | .Timeout => after.incarnation.send.max
          | _ => after.incarnation.send.next) = after.incarnation.send.una at atUna
      cases hrec : after.incarnation.congestion.recovery with
      | Timeout =>
        rw [hrec] at atUna
        have lt := (h.1.resent_sync f).2.2.2.2 hrec
        exact absurd (congrArg UScalar.val atUna) (Nat.ne_of_gt lt)
      | None | Fast => rwa [hrec] at atUna
    case fast_gate =>
      intro hf
      obtain ⟨n, s, lm, fa⟩ := h.1.fast_gate hf
      refine ⟨fun hn => ?_, s, lm, fun hfa => ?_⟩
      · change (match after.incarnation.congestion.recovery with
          | .Timeout => after.incarnation.send.max
          | _ => after.incarnation.send.next) ≠ after.incarnation.send.max at hn
        change after.incarnation.congestion.recover.val + 1 = after.incarnation.send.max.val
        cases hr : after.incarnation.congestion.recovery <;> rw [hr] at hn
        all_goals first | exact absurd rfl hn | exact n hn
      · change after.incarnation.congestion.recovery = .Fast at hfa
        obtain ⟨f1, f2, f3, f4, f5, f6⟩ := fa hfa
        refine ⟨?_, f2, f3, f4, f5, f6⟩
        change (match after.incarnation.congestion.recovery with
          | .Timeout => after.incarnation.send.max
          | _ => after.incarnation.send.next) = after.incarnation.send.max
        rw [hfa]
        exact f1
    case go_back =>
      cases hrec : after.incarnation.congestion.recovery with
      | Timeout =>
        exact TcpLayerTopRowRecovery.GoBackCover.of_full (by
          simp only [refusedRow, conn.Conn.send, hrec]; exact Nat.le_refl _)
      | None | Fast =>
        exact h.1.go_back.of_same id (by simp only [refusedRow, conn.Conn.send, hrec]) rfl []
          (by simp) (by simp)
    case go_back_pending =>
      cases hrec : after.incarnation.congestion.recovery with
      | Timeout =>
        exact TcpLayerTopRowRecovery.GoBackPending.of_full (by
          simp only [refusedRow, conn.Conn.send, hrec]; exact Nat.le_refl _)
      | None | Fast =>
        exact h.1.go_back_pending.of_same id (by simp only [refusedRow, conn.Conn.send, hrec])
          rfl [] (by simp) (by simp) rfl (.of_eq rfl rfl)),
   -- `unsentAfterSent` moves only SND.NXT (and the persist timer) of the row.
   TcpLayerTopRowReads.RowReads.frame h.2.1 [.sendNext] (by parts_same) [.persist] (by xparts_same)
     TcpLayerTopRowReads.RObs.all (TcpLayerTopRowReads.RObs.kept_of_eq rfl _)
     TcpLayerTopRowReads.allStates (TcpLayerTopRowReads.mem_allStates _) (by
       reads_rest
       case syn_timers_quiet =>
         intro st
         obtain ⟨a0, p0, q0⟩ := h.2.1.syn_timers_quiet st
         refine ⟨a0, ?_, q0⟩
         dsimp only [refusedRow, conn.Conn.timers]
         split
         · rfl
         · exact p0
       case syn_sent =>
         intro st
         have fresh := h.2.1.syn_sent st
         exact { fresh with
           rewound_timeout := fun hlt hnxt => by
             dsimp only [refusedRow, conn.Conn.send] at hnxt
             show after.incarnation.congestion.recovery = .Timeout
             cases hrec : after.incarnation.congestion.recovery with
             | Timeout => rfl
             | None | Fast =>
               rw [hrec] at hnxt
               have hto := fresh.rewound_timeout hlt hnxt
               change after.incarnation.congestion.recovery = .Timeout at hto
               rw [hrec] at hto
               exact hto }
       case timer_resend_cursor =>
         intro four t
         obtain ⟨owed, rxt⟩ := h.2.1.timer_resend_cursor four t
         have t' : after.incarnation.congestion.recovery = .Timeout := t
         have atMax : (refusedRow after).send.next = after.send.max := by
           simp only [refusedRow, conn.Conn.send, t']
         refine ⟨.inl (owed.resolve_right fun first =>
             Nat.not_lt.mpr (hto t first.1) ((h.1.resent_sync four).2.2.2.2 t)), fun acked => ?_⟩
         rw [atMax]
         exact (rxt acked).trans nextMax),
   h.2.2.1.of_same (fun f t => ⟨f, t⟩) rfl rfl rfl rfl (fun _ => rfl),
   { h.2.2.2 with
    cursor := fun four => by
      have old := h.2.2.2.cursor four
      cases hr : after.incarnation.congestion.recovery with
      | Timeout =>
        have atMax : (refusedRow after).send.next = after.send.max := by simp only [refusedRow, conn.Conn.send, hr]
        exact .of_max (by rw [atMax]; exact Nat.le_refl _)
          (old.toSendMark.of_same id rfl (by rw [atMax]; exact nextMax) id rfl)
      | None | Fast =>
        exact old.of_positions id rfl (by simp only [refusedRow, conn.Conn.send, hr]) rfl rfl rfl
    first_owed := fun four hf hmax => by
      cases hr : after.incarnation.congestion.recovery with
      | Timeout =>
        exact absurd hmax (Nat.not_lt.mpr (hto hr hf))
      | None =>
        have e : (refusedRow after).send.next = after.send.next := by
          show (match after.incarnation.congestion.recovery with
            | .Timeout => after.incarnation.send.max | _ => after.incarnation.send.next) = _
          rw [hr]
        rcases h.2.2.2.first_owed four hf hmax with h1 | ⟨n1, n2⟩
        · exact Or.inl h1
        · exact Or.inr ⟨n1, by rw [e]; exact n2⟩
      | Fast =>
        rcases h.2.2.2.first_owed four hf hmax with h1 | ⟨n1, -⟩
        · exact Or.inl h1
        · exact absurd hr n1 }⟩

theorem rowRecords_unsentAfterSent {Bf Rn : Type} {occ : Bool}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    (after : conn.Conn Bf Rn) (inc : Inc Msg)
    (h : RowRecords deviceMtu lwE after inc)
    (hto : occ = true → after.congestion.recovery = .Timeout → after.resend = .First →
      after.send.max.val ≤ after.send.una.val)
    (nextMax : after.send.next.val ≤ after.send.max.val) :
    RowRecords deviceMtu lwE (unsentAfterSent occ after) inc := by
  cases occ
  · exact h
  · exact rowRecords_refusedRow after inc h (hto rfl) nextMax

/-- Full `RecordsInv` preservation across a single-slot `Layer.unsent` `SlotStep`
`row' = unsentAfterSent occ after`,
discharging `RowPathCong` and `RowSackCong` unconditionally and reducing `RowRecovery`,
`RowReads`, and `ReopenKept` on `row'` to `after`. -/
theorem recordsInv_after_unsent {occ : Bool}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {s' s'' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {l evs : List (CallsEv Msg)} {tq : Nat} {at_ : Usize}
    {row after row' : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    {tx : Tx} {more : SendMore}
    (hrow' : row' = unsentAfterSent occ after)
    (H : SlotStep deviceMtu mem laws s' s'' cs cs' l evs tq at_ row row' init inc
      (Inc.appendOwn inc [.entry (.sent tx more)]))
    (matched : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ evs) (slotRecordId at_ row) row'
      (Inc.appendOwn inc [.entry (.sent tx more)]))
    (hold : RecordsInv deviceMtu laws s' cs) (four : HasFourTuple row.state)
    (hcore : SentCorePreserved row after)
    (hpm : after.send_cold.path_mss = row.send_cold.path_mss)
    (hcm : after.congestion.mss = row.congestion.mss)
    (hrec_new : RowRecovery row inc →
      RowRecovery after (Inc.appendOwn inc [.entry (.sent tx more)]))
    (hrd_new : RowReads deviceMtu row inc →
      RowReads deviceMtu after (Inc.appendOwn inc [.entry (.sent tx more)]))
    (hmax : row.send.max.val ≤ after.send.max.val)
    (hfirst : after.resend = .First →
      row.resend = .First ∧ after.send_cold.rxt = row.send_cold.rxt ∧
      after.congestion.recovery = row.congestion.recovery ∧
      after.congestion.mss = row.congestion.mss ∧
      after.send.next = row.send.next ∧ after.send.max = row.send.max ∧
      tx.seg.isSyn = false ∧ ∀ y, retransmits inc.agreed (proj (entries inc.log)) tx.seg y = false)
    (cursor : TcpLayerSackInv.SendCursor (runsLaw laws) row → TcpLayerSackInv.SendCursor (runsLaw laws) after)
    (hto : occ = true → after.congestion.recovery = .Timeout → after.resend = .First →
      after.send.max.val ≤ after.send.una.val)
    (nextMax : after.send.next.val ≤ after.send.max.val)
    (hretry : TcpLayerPathRetry.RowRetry (runsLaw laws) row (init ++ [inc]) →
      TcpLayerPathRetry.RowRetry (runsLaw laws) after (init ++ [Inc.appendOwn inc [.entry (.sent tx more)]]))
    (expiry : TcpLayerSynExpiry.Row row inc →
      TcpLayerSynExpiry.Row after (Inc.appendOwn inc [.entry (.sent tx more)])) :
    RecordsInv deviceMtu laws s'' cs' := by
  subst hrow'
  have hlast : (cs (slotRecordId at_ row)).getLast? = some inc := by
    rw [H.cs_nm]; simp
  obtain ⟨hrec0, hrd0, hp0, hs0⟩ := (hold.records at_ row H.slot).last inc hlast
  have hrec_after : RowRecords deviceMtu (runsLaw laws) after (Inc.appendOwn inc [.entry (.sent tx more)]) :=
    ⟨hrec_new hrec0, hrd_new hrd0,
      rowPathCong_after_emit hp0 hcore hpm hcm,
      rowSackCong_after_emit hs0 hcore hmax hfirst cursor⟩
  exact recordsInv_after H hold
    (rowRecords_unsentAfterSent after _ hrec_after hto nextMax)
    (TcpLayerTopTimersTickCloseRow.orphanDeadlineStep_snoc_match matched (TcpLayerTopFrame.appendOwn_entries inc _)
      rfl rfl hcore.closing_state.1.mp
      hcore.orphaned_eq hcore.time_wait_eq hcore.tw_at_far_eq)
    (fun retry => (hretry retry).of_kept rfl rfl rfl rfl rfl id)
    (fun _ => .of_four (show HasFourTuple after.state from hcore.hasFourTuple_iff.mpr four)) expiry

end UnsentEmitEquiv

#print axioms rowMatchesInc_of_toHostLog_eq
#print axioms rowMatchesInc_unsent_of_emit
#print axioms changedRows_unsent_of_emit
#print axioms changedNotBefore_unsent_of_emit
#print axioms changedDue_unsent_of_emit
#print axioms rowRecords_unsentAfterSent
#print axioms recordsInv_after_unsent
end TcpLayerTopTimersRowUnsentCond
