import TcpLayer.Inv.TopInv.RowsInvKeep
import TcpLayer.Lemmas.ClockFrame
import TcpLayer.Lemmas.Flight.GrownSlots
import TcpLayer.Lemmas.Frame.Host.Due

/-! # A host whose tables grew keeps its invariant

`Grown.keeps` and `Grown.keeps_plus`: the relation of the host to its log, which stays as it was. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus

set_option autoImplicit false

namespace TcpLayerFlight

variable {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {M Bf Rn Rw Ow : Type}
  {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : TcpHostConfig}
  {key : Std.Array U8 32#usize} {s after : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {h : List LayerEv}

section

variable (grown : Grown mem (Moved (runsLaw laws)) s after) (tables : TablesWf laws s)
include grown tables

theorem Grown.clock (clock : ClockInv mem laws config key cookieKey deviceMtu s l) :
    ClockInv mem laws config key cookieKey deviceMtu after l := by
  rw [grown.rest]
  refine clock.frame [.rows] ?_ ?_
  · clock_same
    exact grown.count
  · clock_rest
    case row_now_le | row_ecn_hold_clock | row_fresh_isn =>
      intro i new slot
      rw [← grown.rest] at slot
      obtain ⟨row, flight, old, _, rfl⟩ := grown.back tables slot
      first
      | exact clock.row_now_le i row old
      | exact clock.row_ecn_hold_clock i row old
      | exact clock.row_fresh_isn i row old

theorem Grown.queue (queue : HostQueueInv mem laws s l) : HostQueueInv mem laws after l := by
  have back := fun {i new} => grown.back tables (i := i) (new := new)
  obtain ⟨ost, owed1, owed2, owed3, owed4, owed5, owed6⟩ := queue.owed_match
  obtain ⟨prs, reports1, reports2, reports3, reports4⟩ := queue.pending_reports_match
  rw [grown.rest] at back ⊢
  have forth := fun {i row} => grown.forth (i := i) (row := row)
  rw [grown.rest] at forth
  exact
    { queue with
      owed_match := ⟨ost, owed1, owed2, owed3, owed4,
        fun nm entry member => by
          obtain ⟨i, row, ends, seqNo, tos, hop, tsP, tsV, tsE, slot, rest⟩ := owed5 nm entry member
          obtain ⟨flight, now⟩ := forth slot
          exact ⟨i, _, ends, seqNo, tos, hop, tsP, tsV, tsE, now, rest⟩,
        fun i new ends seqNo tos hop tsP tsV tsE slot => by
          obtain ⟨row, flight, old, _, rfl⟩ := back slot
          exact owed6 i row ends seqNo tos hop tsP tsV tsE old⟩
      deferred_rows_sync := by
        rintro ⟨i, new, slot, rest⟩
        obtain ⟨row, flight, old, _, rfl⟩ := back slot
        exact queue.deferred_rows_sync ⟨i, row, old, rest⟩
      deferred_row_logged := fun i new slot => by
        obtain ⟨row, flight, old, _, rfl⟩ := back slot
        exact queue.deferred_row_logged i row old
      deferred_timers := fun i new slot => by
        obtain ⟨row, flight, old, _, rfl⟩ := back slot
        exact fun live put => { queue.deferred_timers i row old live put with }
      reports_owed_sound := fun none i new slot => by
        obtain ⟨row, flight, old, _, rfl⟩ := back slot
        exact queue.reports_owed_sound none i row old
      advice_owed_sound := fun none i new slot => by
        obtain ⟨row, flight, old, _, rfl⟩ := back slot
        exact queue.advice_owed_sound none i row old
      pending_reports_match := ⟨prs, reports1, reports2,
        fun i new slot => by
          obtain ⟨row, flight, old, _, rfl⟩ := back slot
          exact reports3 i row old,
        fun nm r => (reports4 nm r).trans ⟨
          fun ⟨i, row, slot, rest⟩ => by
            obtain ⟨flight, now⟩ := forth slot
            exact ⟨i, _, now, rest⟩,
          fun ⟨i, new, slot, rest⟩ => by
            obtain ⟨row, flight, old, _, rfl⟩ := back slot
            exact ⟨i, row, old, rest⟩⟩⟩ }

theorem Grown.rows_inv (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l) :
    RowsInv mem laws config key cookieKey deviceMtu after cs l := by
  have gen : after.generation = s.generation := by rw [grown.rest]
  obtain ⟨n, count, le⟩ := rows.count_ok
  refine rows.keep_same_history
    { count_ok := ⟨n, grown.count.trans count, le⟩
      rows := fun i new slot => ?_
      reopen_no_syn_data := rows.reopen_no_syn_data
      listen_start_clean := rows.listen_start_clean
      all_syns_ws := rows.all_syns_ws
      slot_wf := fun i new slot => ?_
      closed_inc_ended := fun nm named inc held free =>
        rows.closed_inc_ended nm named inc held fun owns => free (grown.owns owns)
      ungiven_places := rows.ungiven_places.of_slots fun i new slot => ?_
      unique_tcb := fun i j new new' other slot slot' => ?_
      reopen_saved_sync := fun i new inc active => ?_ } (fun i new inc active => ?_) gen
  · obtain ⟨row, flight, old, _, rfl⟩ := grown.back tables slot
    exact (rows.rows i row old).of_reads rfl
  · obtain ⟨row, flight, old, moved, rfl⟩ := grown.back tables slot
    exact moved.slot (rows.slot_wf i row old)
  · obtain ⟨row, flight, old, _, rfl⟩ := grown.back tables slot
    exact ⟨row, old, .inl rfl⟩
  · obtain ⟨row, flight, old, _, rfl⟩ := grown.back tables slot
    obtain ⟨row', flight', old', _, rfl⟩ := grown.back tables slot'
    exact rows.unique_tcb i j row row' other old old'
  · obtain ⟨row, flight, old, rfl⟩ := grown.active_back tables active
    exact rows.reopen_saved_sync i row inc old
  · obtain ⟨row, flight, old, rfl⟩ := grown.active_back tables active
    exact ⟨row, old, rfl, rfl⟩

theorem Grown.records (records : RecordsInv deviceMtu laws s cs) : RecordsInv deviceMtu laws after cs := by
  intro i new slot
  obtain ⟨row, flight, old, moved, rfl⟩ := grown.back tables slot
  exact ⟨moved.records (records.records i row old), (records.ends i row old).of_kept rfl rfl rfl rfl id rfl⟩

theorem Grown.not_before (floors : NotBeforeInv deviceMtu mem laws s cs l) :
    NotBeforeInv deviceMtu mem laws after cs l := by
  have clock : after.clock = s.clock := by rw [grown.rest]
  constructor
  case persist_at_una =>
    intro i new inc active
    obtain ⟨row, flight, old, rfl⟩ := grown.active_back tables active
    rw [clock]
    exact floors.persist_at_una i row inc old
  case rto_floor | persist_floor | time_wait_exact =>
    intro i new inc active
    obtain ⟨row, flight, old, rfl⟩ := grown.active_back tables active
    first
    | exact floors.rto_floor i row inc old
    | exact floors.persist_floor i row inc old
    | exact floors.time_wait_exact i row inc old
  all_goals
    intro i new slot
    obtain ⟨row, flight, old, _, rfl⟩ := grown.back tables slot
    first
    | exact floors.time_wait_only i row old
    | exact floors.user_timeout_valid i row old
    | exact floors.idle_positive_and_eligible i row old
    | exact floors.idle_deadlines_exact i row old
    | exact floors.rtt_min_floor i row old
    | exact floors.timers_wake_eq i row old

theorem Grown.due (due : DueInv deviceMtu mem laws s cs l) : DueInv deviceMtu mem laws after cs l := by
  have clock : after.clock = s.clock := by rw [grown.rest]
  refine TcpLayerTopFrameHostDue.due_after_rows (by rw [clock]) (fun _ _ => id) due
    (fun i new inc active => .inl ?_) fun i new slot => ?_
  · obtain ⟨row, flight, old, rfl⟩ := grown.active_back tables active
    exact TcpLayerTopFrameHostDue.changedDue_of_frame due old.1 (fun _ => old) (by rw [clock])
      (fun _ _ => id) (fun _ => (due.window_waits i row inc old).of_frame id)
      (fun _ => (due.resend_kept i row inc old).of_frame id (by rw [clock]))
  · obtain ⟨row, flight, old, _, rfl⟩ := grown.back tables slot
    exact due.pending_reset_tracked i row old

end

/-- The tables of a host that meets its invariant are well formed. -/
theorem tablesWf_of_rows (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l) :
    TablesWf laws s := by
  intro i row read
  obtain ⟨n, count, _⟩ := rows.count_ok
  by_cases inside : i.val < n.val
  · exact (rows.slot_wf i row ⟨n, count, inside, read⟩).flight.bounds.cap
  · have vacant := laws.rows.2.2.1 s.rows n i count (Nat.le_of_not_lt inside)
    exact nomatch Library.ok_inj (read.symm.trans vacant)

theorem Grown.keeps (grown : Grown mem (Moved (runsLaw laws)) s after)
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) :
    TcpTopRel mem laws config key cookieKey deviceMtu after l h := by
  obtain ⟨cs, reads, rows, floors, due⟩ := rel.witness
  have tables := tablesWf_of_rows rows
  exact ⟨rel.kept, grown.clock tables rel.clock_inv, grown.queue tables rel.host_queue,
    ⟨cs, reads, grown.rows_inv tables rows, grown.not_before tables floors, grown.due tables due⟩,
    rel.only_logged, rel.opened⟩

theorem Grown.keeps_plus (grown : Grown mem (Moved (runsLaw laws)) s after)
    (inv : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) :
    TcpTopInvPlus mem laws config key cookieKey deviceMtu after l h := by
  obtain ⟨cs, reads, rows, floors, due, records⟩ := inv.witness_records
  have tables := tablesWf_of_rows rows
  exact .of_step (grown.keeps inv.toRel) ⟨cs, reads, grown.rows_inv tables rows,
    grown.not_before tables floors, grown.due tables due, grown.records tables⟩ records

end TcpLayerFlight
