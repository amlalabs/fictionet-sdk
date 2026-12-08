import TcpLayer.Lemmas.Close.Arrive.Reopen.TakeGeneralAcceptedHandoff
import TcpLayer.Lemmas.Frame.Host.Due

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopFrameHostDue

set_option autoImplicit false

namespace TcpLayerTopCloseArriveReopen

variable {M B E R O : Type} {mem : memory.Memory M B E R O} {laws : TcpStorageLaws mem}
  {host final : Tcp M B E R O} {donor listener : Usize}
  {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
  {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg}
  {ce : Bool} {clock : U64} {previous next closed prepared accepted : conn.Conn B E}
  {cs afterDonor after : Nat → List (Inc Msg)} {l ld lf : List (CallsEv Msg)}

private theorem changedTiming_end_time_wait {inc : Inc Msg}
    (run : AcceptedHandoff mem host final donor listener net bytes decoded seg ce clock
      previous next closed prepared accepted)
    (before : NotBeforeInv mem laws host cs l) (oldSlot : SlotSome mem host donor previous) :
    ChangedNotBefore mem laws final after lf donor closed inc ∧
      ChangedDue mem laws final after lf donor closed inc := by
  have ended := run.donor_end
  rw [TcpEffect.end_time_wait_eq, TcpEffect.close_row_eq] at ended
  obtain rfl := Result.ok_injective ended
  have inactive {row : conn.Conn B E} (state : row.state = .Closed) :
      ¬ ActiveRowInc mem laws final after lf donor row inc := by
    rintro ⟨_, live, _, _⟩
    exact live state
  refine ⟨{
    rto_floor := fun active => (inactive rfl active).elim
    persist_floor := fun active => (inactive rfl active).elim
    persist_at_una := fun active => (inactive rfl active).elim
    time_wait_exact := fun active => (inactive rfl active).elim
    time_wait_only := fun _ => ⟨by simp [conn.Timers.NONE_eq], rfl⟩
    user_timeout_valid := fun finite => (finite rfl).elim
    idle_positive_and_eligible := fun finite => ?_
    idle_deadlines_exact := ?_
    rtt_min_floor := before.rtt_min_floor donor previous oldSlot
    timers_wake_eq := by simp [conn.Timers.NONE_eq] }, {
    owed_conn_replies := fun active => (inactive rfl active).elim
    active_open_syn_due := fun active => (inactive rfl active).elim
    ack_deadline_armed := fun _ _ active => (inactive rfl active).elim
    unacked_rto_armed := fun _ active => (inactive rfl active).elim
    unacked_retransmit_armed := fun active => (inactive rfl active).elim
    zwp_armed := fun _ active => (inactive rfl active).elim
    fin_queued_progress := fun active => (inactive rfl active).elim
    fin_queued_ready := fun active => (inactive rfl active).elim
    unsent_progress := fun active => (inactive rfl active).elim
    pending_reset_tracked := ?_ }⟩
  · exact (finite (by simp [conn.Timers.NONE_eq])).elim
  · exact ⟨by simp [conn.Timers.NONE_eq], fun _ => rfl,
      fun _ => ⟨rfl, rfl, rfl⟩,
      fun _ => ⟨by simp [keepAliveDeadline], by simp [userTimeoutDeadline]⟩,
      KaOwedDue.of_no rfl⟩
  · intro pending
    change previous.reset ≠ .None at pending
    change TcpEffect.closeRowOwes previous.reset = true
    cases reset : previous.reset with
    | None => exact (pending reset).elim
    | Owed => rfl

/-- The paired handoff preserves timer and output obligations. The donor is
closed, the recipient contributes the accepted-SYN clauses, and other slots
retain their original active reads across both appends. -/
theorem AcceptedHandoff.timing_after
    (run : AcceptedHandoff mem host final donor listener net bytes decoded seg ce clock
      previous next closed prepared accepted)
    (before : NotBeforeInv mem laws host cs l) (due : DueInv mem laws host cs l)
    (oldDonor : SlotSome mem host donor previous)
    {donorCalls listenerCalls : List (CallsEv Msg)} {close receive : Tagged Msg}
    (donorAppend : ld = l ++ donorCalls) (listenerAppend : lf = ld ++ listenerCalls)
    (donorLog : toHostLog ld = toHostLog l ++ [.conn (slotRecordId donor previous) close])
    (listenerLog : toHostLog lf = toHostLog ld ++ [.conn (slotRecordId listener next) receive])
    (donorRecords : ∀ n, n ≠ slotRecordId donor previous → afterDonor n = cs n)
    (listenerRecords : ∀ n, n ≠ slotRecordId listener next → after n = afterDonor n)
    {inc : Inc Msg} (last : (after (slotRecordId listener next)).getLast? = some inc)
    (recipient : ChangedNotBefore mem laws final after lf listener accepted inc ∧
      ChangedDue mem laws final after lf listener accepted inc) :
    NotBeforeInv mem laws final after lf ∧ DueInv mem laws final after lf := by
  obtain ⟨recipientNB, recipientDue⟩ := recipient
  obtain ⟨donorNB, donorDue⟩ := changedTiming_end_time_wait
    (after := after) (lf := lf) (inc := inc) run before oldDonor
  have clockLe : host.clock.val ≤ final.clock.val := by
    rw [run.host_frame]
  have logSubset : ∀ e, e ∈ l → e ∈ lf := by
    intro e member
    rw [listenerAppend, donorAppend]
    exact List.mem_append_left _ (List.mem_append_left _ member)
  have active : ∀ i row record, ActiveRowInc mem laws final after lf i row record →
      (i = listener ∧ row = accepted ∧ record = inc) ∨
        ActiveRowInc mem laws host cs l i row record := by
    intro i row record active
    have ⟨slot, live, latest, _⟩ := active
    rcases AcceptedHandoff.slot_cases mem run slot with ⟨_, rowEq⟩ | ⟨isListener, rowEq⟩ | ⟨isOtherDonor, isOtherListener, _⟩
    · subst row
      exact (live run.donor_closed).elim
    · subst i
      subst row
      rw [AcceptedHandoff.listener_record_id mem run] at latest
      exact Or.inl ⟨rfl, rfl, Option.some.inj (latest.symm.trans last)⟩
    · exact Or.inr (AcceptedHandoff.active_other_before mem run donorLog listenerLog donorRecords
        listenerRecords isOtherDonor isOtherListener active)
  constructor
  · refine notBefore_after_slots clockLe before ?_ ?_
    · intro i row record hit
      rcases active i row record hit with ⟨rfl, rfl, rfl⟩ | old
      · exact Or.inl recipientNB
      · exact Or.inr old
    · intro i row hit
      rcases AcceptedHandoff.slot_cases mem run hit with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨_, _, old⟩
      · exact Or.inl ⟨inc, donorNB⟩
      · exact Or.inl ⟨inc, recipientNB⟩
      · exact Or.inr old
  · refine due_after_slots clockLe logSubset due ?_ ?_
    · intro i row record hit
      rcases active i row record hit with ⟨rfl, rfl, rfl⟩ | old
      · exact Or.inl recipientDue
      · exact Or.inr old
    · intro i row hit
      rcases AcceptedHandoff.slot_cases mem run hit with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨_, _, old⟩
      · exact Or.inl ⟨inc, donorDue⟩
      · exact Or.inl ⟨inc, recipientDue⟩
      · exact Or.inr old

#print axioms AcceptedHandoff.timing_after

end TcpLayerTopCloseArriveReopen
