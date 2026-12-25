import TcpLayer.Lemmas.Timers.Quiet.ProgressClause4Quiet
import TcpLayer.Lemmas.Late.PutOff

/-! # What a host with no segment left still owes, the layer below put off

`prepare` had no segment. A connection that owes one (`RowReadyOrDeferred`) was then put off by the layer
below at this very time (`owing_row_put_off`), and so was the first reset the host owes
(`first_reset_put_off`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersWakeStep (isDefRow)

set_option autoImplicit false

namespace TcpLayerNothingLeft

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s s' : Tcp M Bf Rn Rw Ow} {l l' : List (CallsEv Msg)} {h : List LayerEv} {now : U64}

/-- With no segment to give, `prepare` leaves no owed reset, or the layer below put the first one off. -/
theorem no_reset_or_put_off (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (run : (tcpTakes mem).LayerInst.prepare s now = ok (none, s')) :
    s'.owed_len = 0#usize ∨ (s'.deferred_mask &&& DEFERRED_OWED) ≠ 0#u8 := by
  obtain ⟨_, -, rows, -⟩ := rel.witness
  obtain ⟨count, counted, -⟩ := rows.count_ok
  have far := rel.clock_inv.clock_lt_far
  obtain ⟨-, -, -, quiet⟩ := TcpLayerTopTimersProgress.choose_len_facts mem laws.rows s s' now none count
    counted far (TcpLayerTopTimersProgress.prepare_none_inv mem laws.rows s s' now count counted far run)
  exact (quiet rfl).2.1.imp_right fun held => held.2.1

/-- A connection that still owes a segment was put off at this time. -/
theorem owing_row_put_off (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (run : (tcpTakes mem).LayerInst.prepare s now = ok (none, s')) (queue : HostQueueInv mem laws s' l')
    {i : Usize} {row : conn.Conn Bf Rn} (present : SlotSome mem s' i row) (open_ : row.state ≠ .Closed)
    (owes : RowReadyOrDeferred row) :
    Tcp.waits_below mem s' = ok true ∧
      CallsEv.deferred (max s.clock.val (callTime now)) (slotRecordId i row) ∈ l' := by
  have put : (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 := by
    rcases owes with ready | put
    · by_contra not_
      obtain ⟨idle | ⟨-, closed, -⟩, -⟩ := TcpLayerTopTimersQuiet.prepare_none_quiet mem now rel run i row
        present fun deferred => deferred.2 not_
      · rw [ready] at idle; cases idle
      · exact open_ closed
    · exact put
  exact (TcpLayerLetGo.put_off_now rel run queue present open_ put).2

/-- With no segment to give, `prepare` leaves every timer of a connection ahead, or the layer below put the connection
off at this time. -/
theorem put_off_or_ahead (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (run : (tcpTakes mem).LayerInst.prepare s now = ok (none, s')) (queue : HostQueueInv mem laws s' l')
    {i : Usize} {row : conn.Conn Bf Rn} (present : SlotSome mem s' i row) (open_ : row.state ≠ .Closed) :
    (Tcp.waits_below mem s' = ok true ∧
      CallsEv.deferred (max s.clock.val (callTime now)) (slotRecordId i row) ∈ l') ∨
      max s.clock.val (callTime now) < row.timers.wake.val := by
  by_cases put : (row.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0
  · obtain ⟨-, later, -⟩ := TcpLayerTopTimersQuiet.prepare_none_quiet mem now rel run i row present
      fun deferred => deferred.2 put
    have far := rel.clock_inv.clock_lt_far
    have call := TcpLayerStepClock.callTime_lt_far now
    exact .inr (later (by omega))
  · exact .inl (owing_row_put_off rel run queue present open_ (.inr put))

/-- While the host owes a reset, the layer below put the first one off. -/
theorem first_reset_put_off (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (run : (tcpTakes mem).LayerInst.prepare s now = ok (none, s'))
    {h' : List LayerEv} (after : TcpTopRel mem laws config key cookieKey deviceMtu s' l' h') {st : OwedState}
    (state : owedState l' = some st) {q : QueuedReply} {rest : List QueuedReply}
    (first : st.replies ++ st.aborts.map Prod.snd = q :: rest) :
    (s'.deferred_mask &&& DEFERRED_OWED) ≠ 0#u8 := by
  obtain ⟨_, same, length, -, -, aborts, -⟩ := after.host_queue.owed_match
  obtain rfl := Option.some.inj (state.symm.trans same)
  refine (no_reset_or_put_off rel run).resolve_left fun empty => ?_
  have noReply : st.replies = [] := List.eq_nil_of_length_eq_zero (by rw [length, empty]; rfl)
  -- An abort reset stands on a CLOSED row, which the layer below never puts off.
  cases waiting : st.aborts with
  | nil => rw [noReply, waiting] at first; cases first
  | cons p _ =>
    obtain ⟨i, row, _, _, _, _, _, _, _, present, -, reset, -⟩ :=
      aborts p.1 p.2 (by rw [waiting]; exact List.mem_cons_self)
    have reset : row.reset ≠ conn.Reset.None := by rw [reset]; exact nofun
    obtain ⟨_, -, rows, -, due⟩ := after.witness
    have closed : row.incarnation.state = .Closed := by
      by_contra open_; exact reset (rows.live_no_reset i row present open_)
    have free := ((rows.slot_wf i row present).closed closed).2.2
    obtain ⟨idle | ⟨-, -, some_, -⟩, -⟩ := TcpLayerTopTimersQuiet.prepare_none_quiet mem now rel run i row
      present fun deferred => deferred.2 free
    · rw [due.pending_reset_tracked i row present reset] at idle; cases idle
    · rw [empty] at some_; exact absurd some_ (by decide)

end TcpLayerNothingLeft
