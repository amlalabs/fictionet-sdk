import TcpLayer.Lemmas.Frame.Host.Due
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Lost.MatchLog

/-! # One slot's clauses against another calls log with the same host log

A lost size refusal is proved as two steps, IP's refusal with the reduction
(`pathLimited … false`) and then the segment as sent (`unsentSeg`), and is
logged as one call (`pathLimited … true`). The two calls logs have one host
log and the same `deferred` calls. The clauses of `RowsInv`, `NotBeforeInv`
and `DueInv` for the changed slot read the calls log only through its host
log (`RowMatchesInc`, `RowMatchesInc.of_hostLog`), through `deferred` calls
(`AckDeferredBelow`), and, for a record no live row owns, through
`ClosedIncOk`; the changed slot's record is owned, so that clause is not read.

* `changedRows_of_log`, `changedNotBefore_of_log`, `changedDue_of_log`: the
  changed slot's clauses against `l'`, from the whole invariants against `l`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopFrameHostRows (ChangedRows)
open TcpLayerTopFrameHostDue (ChangedNotBefore ChangedDue)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerSizeRefusal

variable {cookieKey : Option TcpCookieKey}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
  {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l l' : List (CallsEv Msg)}
  {at_ : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}

/-- An active row against `l'` is one against `l` with the same host log. -/
theorem ActiveRowInc.of_hostLog {i : Usize} {r : conn.Conn Bf Rn} {c : Inc Msg}
    (same : toHostLog l = toHostLog l') (h : ActiveRowInc deviceMtu mem laws s cs l' i r c) :
    ActiveRowInc deviceMtu mem laws s cs l i r c :=
  ⟨h.1, h.2.1, h.2.2.1, RowMatchesInc.of_hostLog h.2.2.2 same⟩

/-- `RowSlotWfWith` for a weaker `matched`. -/
theorem RowSlotWfWith.mono {m m' : Prop} (h : RowSlotWfWith laws config m row) (f : m → m') :
    RowSlotWfWith laws config m' row :=
  RowSlotWfWith.frame h rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl h.closed
    (fun listen => ⟨(h.listener listen).1, f (h.listener listen).2⟩)
    (fun four => { h.connected four with matched := f (h.connected four).matched })

/-- The changed slot's `RowsInv` clauses against `l'`, from `RowsInv` against `l`
with the same host log, for a slot whose record the row owns. -/
theorem changedRows_of_log {init : List (Inc Msg)}
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (same : toHostLog l = toHostLog l')
    (slot : SlotSome mem s at_ row)
    (cs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (owns : ActiveRowOwns deviceMtu mem laws s l' (slotRecordId at_ row) inc) :
    ChangedRows mem laws config key cookieKey deviceMtu s cs l' at_ row inc := by
  have ⟨_, _, _, _, _, matched'⟩ := owns
  have named : slotRecordId at_ row ∈ names (toHostLog l) := by
    rw [same]; exact matched'.in_names
  have recorded : inc ∈ cs (slotRecordId at_ row) := by rw [cs_nm]; simp
  exact
    { toRowClauses := rows.rows at_ row slot
      reopen_no_syn_data := rows.reopen_no_syn_data _ named inc recorded
      listen_start_clean := rows.listen_start_clean _ named inc recorded
      all_syns_ws := rows.all_syns_ws _ named inc recorded
      slot_wf := RowSlotWfWith.mono (rows.slot_wf at_ row slot)
        (fun ⟨c, last, m, g⟩ => ⟨c, last, RowMatchesInc.of_hostLog m same.symm, g⟩)
      closed_inc_ended := fun notOwned => absurd owns notOwned
      reopen_saved_sync := fun active => rows.reopen_saved_sync at_ row inc
        (ActiveRowInc.of_hostLog same active) }

/-- The changed slot's `NotBeforeInv` clauses against `l'`, from `NotBeforeInv`
against `l` with the same host log. -/
theorem changedNotBefore_of_log
    (nb : NotBeforeInv deviceMtu mem laws s cs l)
    (same : toHostLog l = toHostLog l')
    (slot : SlotSome mem s at_ row) :
    ChangedNotBefore deviceMtu mem laws s cs l' at_ row inc where
  rto_floor := fun active => nb.rto_floor at_ row inc (ActiveRowInc.of_hostLog same active)
  persist_floor := fun active => nb.persist_floor at_ row inc (ActiveRowInc.of_hostLog same active)
  persist_at_una := fun active => nb.persist_at_una at_ row inc (ActiveRowInc.of_hostLog same active)
  time_wait_exact := fun active => nb.time_wait_exact at_ row inc (ActiveRowInc.of_hostLog same active)
  time_wait_only := nb.time_wait_only at_ row slot
  user_timeout_valid := nb.user_timeout_valid at_ row slot
  idle_positive_and_eligible := nb.idle_positive_and_eligible at_ row slot
  idle_deadlines_exact := nb.idle_deadlines_exact at_ row slot
  rtt_min_floor := nb.rtt_min_floor at_ row slot
  timers_wake_eq := nb.timers_wake_eq at_ row slot

/-- The changed slot's `DueInv` clauses against `l'`, from `DueInv` against `l`
with the same host log, when every `deferred` call of `l` is one of `l'`. -/
theorem changedDue_of_log
    (due : DueInv deviceMtu mem laws s cs l)
    (same : toHostLog l = toHostLog l')
    (deferred : ∀ time n, CallsEv.deferred time n ∈ l → CallsEv.deferred time n ∈ l')
    (slot : SlotSome mem s at_ row) :
    ChangedDue deviceMtu mem laws s cs l' at_ row inc where
  owed_conn_replies := fun active =>
    due.owed_conn_replies at_ row inc (ActiveRowInc.of_hostLog same active)
  active_open_syn_due := fun active =>
    due.active_open_syn_due at_ row inc (ActiveRowInc.of_hostLog same active)
  ack_deadline_armed := by
    intro idx rx active received needs unanswered
    obtain ⟨a, b, c, d⟩ := due.ack_deadline_armed at_ row inc idx rx
      (ActiveRowInc.of_hostLog same active) received needs unanswered
    refine ⟨a, b, c, ?_⟩
    rcases d with owed | ⟨owed, bit, below | late⟩ | armed
    · exact Or.inl owed
    · obtain ⟨time, member, lower, upper⟩ := below
      exact Or.inr (Or.inl ⟨owed, bit, Or.inl ⟨time, deferred _ _ member, lower, upper⟩⟩)
    · exact Or.inr (Or.inl ⟨owed, bit, Or.inr late⟩)
    · exact Or.inr (Or.inr armed)
  unacked_rto_armed := fun t0 active =>
    due.unacked_rto_armed at_ row inc t0 (ActiveRowInc.of_hostLog same active)
  unacked_retransmit_armed := fun active =>
    due.unacked_retransmit_armed at_ row inc (ActiveRowInc.of_hostLog same active)
  zwp_armed := fun b active => due.zwp_armed at_ row inc b (ActiveRowInc.of_hostLog same active)
  window_waits := fun active =>
    due.window_waits at_ row inc (ActiveRowInc.of_hostLog same active)
  fin_queued_progress := fun active =>
    due.fin_queued_progress at_ row inc (ActiveRowInc.of_hostLog same active)
  fin_queued_ready := fun active =>
    due.fin_queued_ready at_ row inc (ActiveRowInc.of_hostLog same active)
  text_kept := fun active =>
    due.text_kept at_ row inc (ActiveRowInc.of_hostLog same active)
  resend_kept := fun active =>
    due.resend_kept at_ row inc (ActiveRowInc.of_hostLog same active)
  unsent_progress := fun active =>
    due.unsent_progress at_ row inc (ActiveRowInc.of_hostLog same active)
  pending_reset_tracked := due.pending_reset_tracked at_ row slot

end TcpLayerSizeRefusal
