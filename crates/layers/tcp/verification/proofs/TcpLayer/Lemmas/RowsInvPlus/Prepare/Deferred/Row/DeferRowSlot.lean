import TcpLayer.Lemmas.Frame.Host
import TcpLayer.Lemmas.Frame.Host.Due
import TcpLayer.Lemmas.Frame.Rows.Parts
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Deferred.Row.DeferRowColdMaskSoundLocal
import TcpLayer.Lemmas.Timers.DeferRow

/-! # The slot whose row is put off

What `RowsInv` and `NotBeforeInv` ask of the slot that `Layer::deferred` writes, from the row before the call and the
match of the row after it. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopFrameHost
open TcpLayerTopTimersChosen

set_option autoImplicit false

namespace TcpLayerTopRowsInvPlusPrepare

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)} {l evs : List (CallsEv Msg)} {tq : Nat} {at_ : Usize}
  {row armed : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc inc2 : Inc Msg} {plan : output.Plan} {now : U64}
  {iR : core.convert.AsRef Bf (Slice U8)} {iM : core.convert.AsMut Bf (Slice U8)}
  {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

private theorem armed_cold (arm : output.Conn.arm_deferred_first iR iM eR eM row plan now = ok armed)
    (old : ColdMaskSound row) : ColdMaskSound armed := by
  rcases TcpEffect.arm_deferred_first_shape _ _ _ _ arm with rfl | ⟨_, rfl⟩
  · exact old
  · refine ⟨old.1, fun active => old.2 ?_⟩
    simp only [coldRx, Bool.or_eq_true] at active ⊢
    clear * - active
    tauto

private theorem deferRow_slotWf (step : SlotStep deviceMtu mem laws s s' cs cs' l evs tq at_ row (deferRow armed) init inc inc2)
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (live : row.state ≠ .Closed)
    (arm : output.Conn.arm_deferred_first iR iM eR eM row plan now = ok armed) (prepared : now.val ≤ row.now.val)
    (matched : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ evs) (slotRecordId at_ row) (deferRow armed) inc2) :
    RowSlotWf deviceMtu laws (config.places (slotRecordId at_ row)) (cs' (slotRecordId at_ row)).getLast? (l ++ evs) (slotRecordId at_ row)
      (deferRow armed) := by
  have wf := rows.slot_wf at_ row step.slot
  have last : (cs' (slotRecordId at_ row)).getLast? = some inc2 := by rw [step.cs'_nm]; simp
  have idle := deferRow_listen rows step.slot arm
  rcases TcpEffect.arm_deferred_first_shape _ _ _ _ arm with rfl | ⟨why, rfl⟩
  · exact { wf with
      closed := (absurd · live)
      listener := fun listens =>
        have ⟨wake, _, _, _, named⟩ := wf.listener listens
        ⟨(congrArg conn.Timers.wake (idle listens)).trans wake, inc2, last, matched, named⟩
      connected := fun four =>
        have old := wf.connected four
        have ⟨_, _, _, named⟩ := old.matched
        { old with matched := ⟨inc2, last, matched, named⟩ } }
  · exact { wf with
      closed := (absurd · live)
      listener := (absurd · why.live.2.1)
      unconnected_empty := absurd (four_of_live why.live.1 why.live.2.1)
      deferred_first := fun _ => why.empty.symm
      connected := fun four =>
        have old := wf.connected four
        have ⟨_, _, _, named⟩ := old.matched
        { old with
          retry_since := TcpEffect.armDeferredRetrans_since_le prepared old.retry_since
          probe_since := by
            change (if _ then now else row.retrans.probe_since) = seq.FAR ∨ (if _ then now else row.retrans.probe_since).val ≤ _
            split
            · exact .inr prepared
            · exact old.probe_since
          matched := ⟨inc2, last, matched, named⟩ } }

/-- What `RowsInv` asks of the slot. -/
theorem changedRows_deferRow (step : SlotStep deviceMtu mem laws s s' cs cs' l evs tq at_ row (deferRow armed) init inc inc2)
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (live : row.state ≠ .Closed)
    (arm : output.Conn.arm_deferred_first iR iM eR eM row plan now = ok armed) (prepared : now.val ≤ row.now.val)
    (matched : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ evs) (slotRecordId at_ row) (deferRow armed) inc2)
    (proto : inc2.proto = inc.proto) :
    TcpLayerTopFrameHostRows.ChangedRows mem laws config key cookieKey deviceMtu s' cs' (l ++ evs) at_ (deferRow armed)
      inc2 := by
  have same := recordId_eq step
  have wf := deferRow_slotWf step rows live arm prepared matched
  rw [← same] at wf matched
  have clauses : RowClauses laws (config.places (slotRecordId at_ (deferRow armed))) key (deferRow armed) := same ▸
    (rows.rows at_ row step.slot).of_cold
      (deferRow_cold_mask_sound_local (armed_cold arm (rows.cold_mask_sound at_ row step.slot))) (by
        rcases TcpEffect.arm_deferred_first_shape _ _ _ _ arm with rfl | ⟨_, rfl⟩ <;> rfl)
  have live' : (deferRow armed).state ≠ .Closed := by
    rcases TcpEffect.arm_deferred_first_shape _ _ _ _ arm with rfl | ⟨_, rfl⟩ <;> exact live
  exact { clauses with
    reopen_no_syn_data := fun y m carried =>
      rows.reopen_no_syn_data _ step.match0.in_names inc (inc_mem step) y m
        (by rw [← step.start_eq, ← step.carried_eq]; exact carried)
    listen_start_clean := fun next => (TcpLayerTopFrameHostRows.nextStart_ne_listen _ matched.not_ended next).elim
    all_syns_ws := by rw [proto]; exact rows.all_syns_ws _ step.match0.in_names inc (inc_mem step)
    slot_wf := wf
    closed_inc_ended := fun gone => (gone ⟨at_, _, slot_at step, live', rfl, matched⟩).elim
    reopen_saved_sync := fun _ => by
      have old := rows.reopen_saved_sync at_ row inc (active_before step live)
      rcases TcpEffect.arm_deferred_first_shape _ _ _ _ arm with rfl | ⟨_, rfl⟩ <;> exact old }

/-- What `NotBeforeInv` asks of the slot. -/
theorem changedNotBefore_deferRow
    (step : SlotStep deviceMtu mem laws s s' cs cs' l evs tq at_ row (deferRow armed) init inc inc2)
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (timers : NotBeforeInv deviceMtu mem laws s cs l)
    (live : row.state ≠ .Closed) (arm : output.Conn.arm_deferred_first iR iM eR eM row plan now = ok armed)
    (prepared : now.val ≤ row.now.val) (proto : inc2.proto = inc.proto) (agreed : inc2.agreed = inc.agreed) :
    TcpLayerTopFrameHostDue.ChangedNotBefore deviceMtu mem laws s' cs' (l ++ evs) at_ (deferRow armed) inc2 := by
  have was := active_before step live
  have kept := deferRow_timers arm prepared (.of_inv timers step.slot) (.of_slot rows step.slot)
  have waits := timers.time_wait_exact at_ row inc was
  have unique := timers.time_wait_only at_ row step.slot
  have least := timers.rtt_min_floor at_ row step.slot
  rw [← agreed, ← proto] at waits
  exact
    { rto_floor := fun _ => deferRow_rtoFloor rows step.slot arm prepared (timers.rto_floor at_ row inc was)
      persist_floor := fun _ => deferRow_floor rows step.slot live arm (timers.persist_floor at_ row inc was)
      persist_at_una := fun _ => deferRow_wake arm ((timers.persist_at_una at_ row inc was).clock_mono step.clk_le)
      time_wait_exact := fun _ => by
        rcases TcpEffect.arm_deferred_first_shape _ _ _ _ arm with rfl | ⟨_, rfl⟩ <;> exact waits
      time_wait_only := by
        rcases TcpEffect.arm_deferred_first_shape _ _ _ _ arm with rfl | ⟨_, rfl⟩ <;> exact unique
      user_timeout_valid := kept.user_timeout_valid
      idle_positive_and_eligible := kept.idle_positive_and_eligible
      idle_deadlines_exact := kept.idle_deadlines_exact
      rtt_min_floor := by
        rcases TcpEffect.arm_deferred_first_shape _ _ _ _ arm with rfl | ⟨_, rfl⟩ <;> exact least
      timers_wake_eq := kept.timers_wake_eq }

end TcpLayerTopRowsInvPlusPrepare
