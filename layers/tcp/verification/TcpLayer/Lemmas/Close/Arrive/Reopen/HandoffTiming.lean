import TcpLayer.Lemmas.Close.Arrive.Reopen.TakeGeneralAcceptedHandoff
import TcpLayer.Lemmas.Frame.Host.Due
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopFrameHostDue

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopCloseArriveReopen

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M B E R O : Type} {mem : memory.Memory M B E R O} {laws : TcpStorageLaws mem}
  {host final : Tcp M B E R O} {donor listener : Usize}
  {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
  {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg}
  {ce : Bool} {clock : U64} {previous next closed prepared accepted : conn.Conn B E}
  {cs after : Nat → List (Inc Msg)} {l lf : List (CallsEv Msg)}

private theorem changedTiming_closed_slot
    {config : memory.Config} {key : Array U8 32#usize} {inc : Inc Msg}
    (slot : TcpLayerTopTimersTickSlot.SlotInv laws config key cookieKey deviceMtu after lf
      final.clock final.reports_owed final.advice_owed donor closed) :
    ChangedNotBefore deviceMtu mem laws final after lf donor closed inc ∧
      ChangedDue deviceMtu mem laws final after lf donor closed inc :=
  ⟨{ rto_floor := fun active => slot.rto_floor inc active.2
     persist_floor := fun active => slot.persist_floor inc active.2
     persist_at_una := fun active => slot.persist_at_una inc active.2
     time_wait_exact := fun active => slot.time_wait_exact inc active.2
     time_wait_only := slot.time_wait_only
     user_timeout_valid := slot.user_timeout_valid
     idle_positive_and_eligible := slot.idle_positive_and_eligible
     idle_deadlines_exact := slot.idle_deadlines_exact
     rtt_min_floor := slot.rtt_min_floor
     timers_wake_eq := slot.timers_wake_eq },
   { owed_conn_replies := fun active => slot.owed_conn_replies inc active.2
     active_open_syn_due := fun active => slot.active_open_syn_due inc active.2
     ack_deadline_armed := fun i rx active => slot.ack_deadline_armed inc i rx active.2
     unacked_rto_armed := fun t active => slot.unacked_rto_armed inc t active.2
     unacked_retransmit_armed := fun active => slot.unacked_retransmit_armed inc active.2
     zwp_armed := fun b active => slot.zwp_armed inc b active.2
     window_waits := fun active => slot.window_waits inc active.2
     fin_queued_progress := fun active => slot.fin_queued_progress inc active.2
     fin_queued_ready := fun active => slot.fin_queued_ready inc active.2
     text_kept := fun active => slot.text_kept inc active.2
     resend_kept := fun active => slot.resend_kept inc active.2
     unsent_progress := fun active => slot.unsent_progress inc active.2
     pending_reset_tracked := slot.pending_reset_tracked }⟩

/-- The active incarnation after a handoff is the accepted listener or an
unchanged active incarnation from a different slot. -/
theorem AcceptedHandoff.active_source
    (run : AcceptedHandoff mem host final donor listener net bytes decoded seg ce clock
      previous next closed prepared accepted)
    {close receive report : Tagged Msg}
    (frame : HandoffSlotFrame (slotRecordId donor previous) (slotRecordId listener next)
      cs after l lf close receive report)
    {inc : Inc Msg} (last : (after (slotRecordId listener next)).getLast? = some inc)
    (i : Usize) (row : conn.Conn B E) (record : Inc Msg)
    (active : ActiveRowInc deviceMtu mem laws final after lf i row record) :
    (i = listener ∧ row = accepted ∧ record = inc) ∨
      (ActiveRowInc deviceMtu mem laws host cs l i row record ∧
        after (slotRecordId i row) = cs (slotRecordId i row)) := by
  have ⟨slot, live, latest, _⟩ := active
  rcases AcceptedHandoff.slot_cases mem run slot with ⟨_, rowEq⟩ | ⟨isListener, rowEq⟩ | ⟨isOtherDonor, isOtherListener, _⟩
  · subst row
    exact (live run.donor_closed).elim
  · subst i
    subst row
    rw [AcceptedHandoff.listener_record_id mem run] at latest
    exact Or.inl ⟨rfl, rfl, Option.some.inj (latest.symm.trans last)⟩
  · exact Or.inr ⟨AcceptedHandoff.active_other_before mem run frame isOtherDonor isOtherListener active,
      frame.other_records (TcpLayerTopFrameHost.other_id_ne (row := previous) i row isOtherDonor)
        (TcpLayerTopFrameHost.other_id_ne (row := next) i row isOtherListener)⟩

/-- The paired handoff preserves timer and output obligations. The donor is
closed, the recipient contributes the accepted-SYN clauses, and other slots
retain their original active reads across both appends. -/
theorem AcceptedHandoff.timing_after
    (run : AcceptedHandoff mem host final donor listener net bytes decoded seg ce clock
      previous next closed prepared accepted)
    (before : NotBeforeInv deviceMtu mem laws host cs l) (due : DueInv deviceMtu mem laws host cs l)
    {config : memory.Config} {key : Array U8 32#usize}
    (closedSlot : TcpLayerTopTimersTickSlot.SlotInv laws config key cookieKey deviceMtu after lf
      final.clock final.reports_owed final.advice_owed donor closed)
    {events : List (CallsEv Msg)} {close receive report : Tagged Msg}
    (append : lf = l ++ events)
    (frame : HandoffSlotFrame (slotRecordId donor previous) (slotRecordId listener next)
      cs after l lf close receive report)
    {inc : Inc Msg} (last : (after (slotRecordId listener next)).getLast? = some inc)
    (recipient : ChangedNotBefore deviceMtu mem laws final after lf listener accepted inc ∧
      ChangedDue deviceMtu mem laws final after lf listener accepted inc) :
    NotBeforeInv deviceMtu mem laws final after lf ∧ DueInv deviceMtu mem laws final after lf := by
  obtain ⟨recipientNB, recipientDue⟩ := recipient
  obtain ⟨donorNB, donorDue⟩ := changedTiming_closed_slot (inc := inc) closedSlot
  have clockLe : host.clock.val ≤ final.clock.val := by
    rw [run.host_frame]
  have logSubset : ∀ e, e ∈ l → e ∈ lf := by
    intro e member
    rw [append]
    exact List.mem_append_left _ member
  constructor
  · refine notBefore_after_slots clockLe before ?_ ?_
    · intro i row record hit
      rcases AcceptedHandoff.active_source run frame last i row record hit with ⟨rfl, rfl, rfl⟩ | ⟨old, _⟩
      · exact Or.inl recipientNB
      · exact Or.inr old
    · intro i row hit
      rcases AcceptedHandoff.slot_cases mem run hit with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨_, _, old⟩
      · exact Or.inl ⟨inc, donorNB⟩
      · exact Or.inl ⟨inc, recipientNB⟩
      · exact Or.inr old
  · refine due_after_slots clockLe logSubset due ?_ ?_
    · intro i row record hit
      rcases AcceptedHandoff.active_source run frame last i row record hit with ⟨rfl, rfl, rfl⟩ | ⟨old, _⟩
      · exact Or.inl recipientDue
      · exact Or.inr old
    · intro i row hit
      rcases AcceptedHandoff.slot_cases mem run hit with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨_, _, old⟩
      · exact Or.inl ⟨inc, donorDue⟩
      · exact Or.inl ⟨inc, recipientDue⟩
      · exact Or.inr old

#print axioms AcceptedHandoff.timing_after

end TcpLayerTopCloseArriveReopen
