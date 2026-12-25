import TcpLayer.Inv.TopInv.RtoFloor
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Data.Arrive.RfcCore.NonProcess
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Frame.Host
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Cookie.Tag

/-! # `NotBeforeInv` and `DueInv` across a host step that changes one row slot

`ChangedNotBefore` and `ChangedDue` are the clauses of `NotBeforeInv` and
`DueInv` for slot `at_` holding `row'` on host `s'`, logs `cs'` and call log
`l'`, with the record's last log `inc2`.

* `notBefore_after` / `due_after`: across a `SlotStep`, the invariant holds
  after the step given the changed slot's clauses. Every other slot keeps its
  clauses: the clock does not go back, the call log only grows and
  `reports_owed` is not cleared. `pending_report_pullable` holds of every
  active row, which matches a log with no pending endpoint obligation.
* `changedNotBefore_now`: `ChangedNotBefore` for a row that changes only its
  clock `now` (forward) and `owes`, from `NotBeforeInv` before the step.
* `changedDue_now_owes`: `ChangedDue` for such a row whose `owes` only grows,
  when the record's owed replies and send state are unchanged and the new log
  adds no ACK obligation (`NoNewAck`); `noNewAck_snoc_unprocessed` gives the
  last for an arrival not processed followed by a sent segment.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopDataKept TcpLayerTopFrameHost

set_option warningAsError false -- WIP
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopFrameHostDue

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- The clauses of `NotBeforeInv` for slot `at_` holding `row'` on host `s'`, logs
`cs'`, call log `l'`, with the record's last log `inc2`. -/
structure ChangedNotBefore (deviceMtu : Aeneas.Std.U32) (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (s' : Tcp M Bf Rn Rw Ow) (cs' : Nat → List (Inc Msg))
    (l' : List (CallsEv Msg)) (at_ : Usize) (row' : conn.Conn Bf Rn) (inc2 : Inc Msg) : Prop where
  rto_floor : ActiveRowInc deviceMtu mem laws s' cs' l' at_ row' inc2 →
    row'.timers.retransmit ≠ seq.FAR →
    ∃ t_arm, t_arm ≤ row'.now.val ∧
      min (t_arm + rtoFloorOf row') seq.FAR.val ≤ row'.timers.retransmit.val
  persist_floor : ActiveRowInc deviceMtu mem laws s' cs' l' at_ row' inc2 →
    row'.timers.persist ≠ seq.FAR →
    ∃ t_arm, t_arm ≤ row'.now.val ∧
      min (t_arm + 1) seq.FAR.val ≤ row'.timers.persist.val
  persist_at_una : ActiveRowInc deviceMtu mem laws s' cs' l' at_ row' inc2 →
    PersistWake s'.clock row'
  time_wait_exact : ActiveRowInc deviceMtu mem laws s' cs' l' at_ row' inc2 →
    row'.state = .TimeWait →
    row'.timers.time_wait.val =
      min (TcpProtoSpec.twAnchor inc2.agreed inc2.proto + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
    row'.tw_at_far =
      decide (TcpProtoSpec.twAnchor inc2.agreed inc2.proto + 2 * TcpProtoSpec.mslMs = seq.FAR.val)
  time_wait_only :
    ClosingTimerInactive row' →
    row'.timers.time_wait = seq.FAR ∧ row'.tw_at_far = false
  user_timeout_valid :
    row'.user_timeout_at ≠ seq.FAR →
    row'.user_timeout_ms ≠ seq.FAR ∧
    HasFourTuple row'.state ∧
    (row'.send.una.val < row'.send.max.val ∨
     (row'.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ row'.probes_unanswered.val))
  idle_positive_and_eligible :
    row'.timers.idle ≠ seq.FAR →
    IdleEligibleOrUserTimeoutActive row' ∧
    ∃ t_arm, t_arm ≤ row'.now.val ∧ t_arm < row'.timers.idle.val
  idle_deadlines_exact :
    row'.timers.idle.val = min row'.keep_alive_at.val row'.user_timeout_at.val ∧
    (row'.keep_alive_ms = seq.FAR → row'.keep_alive_owed = conn.KeepAlive.No) ∧
    (row'.idle = conn.Idle.Off →
      row'.keep_alive_at = seq.FAR ∧
      row'.user_timeout_at = seq.FAR ∧
      row'.keep_alive_owed = conn.KeepAlive.No) ∧
    (row'.idle = conn.Idle.On →
      row'.keep_alive_at.val = keepAliveDeadline row' ∧
      row'.user_timeout_at.val = userTimeoutDeadline row') ∧
    KaOwedDue row'
  rtt_min_floor :
    1000 ≤ row'.rtt_config.minimum.val ∧
    row'.rtt_config =
      { granularity := 1#u64, initial_rto := 1000#u64,
        minimum := 1000#u64, maximum := some 60000#u64 }
  timers_wake_eq :
    row'.timers.wake.val =
      min row'.timers.retransmit.val
        (min row'.timers.ack.val
          (min row'.timers.time_wait.val
            (min row'.timers.persist.val row'.timers.idle.val)))

/-- The clauses of `DueInv` for slot `at_` holding `row'` on host `s'`, logs `cs'`,
call log `l'`, with the record's last log `inc2` (`pending_report_pullable` holds of
every active row). -/
structure ChangedDue (deviceMtu : Aeneas.Std.U32) (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (s' : Tcp M Bf Rn Rw Ow) (cs' : Nat → List (Inc Msg))
    (l' : List (CallsEv Msg)) (at_ : Usize) (row' : conn.Conn Bf Rn) (inc2 : Inc Msg) : Prop where
  owed_conn_replies : ActiveRowInc deviceMtu mem laws s' cs' l' at_ row' inc2 →
    TcpProtoSpec.owedReplies inc2.agreed inc2.proto ≠ [] →
    RowReadyOrDeferred row' ∨ SynAckHeld row' inc2 s'.clock
  active_open_syn_due : ActiveRowInc deviceMtu mem laws s' cs' l' at_ row' inc2 →
    row'.state = .SynSent → row'.send.next = row'.send.iss →
    RowReadyOrDeferred row' ∨
    (row'.send.una.val < row'.send.max.val ∧
      (row'.timers.retransmit ≠ seq.FAR ∨ seq.FAR.val ≤ s'.clock.val + max 1000 row'.rtt.rto.val))
  ack_deadline_armed : ∀ idx rx, ActiveRowInc deviceMtu mem laws s' cs' l' at_ row' inc2 →
    inc2.proto[idx]? = some (.received rx) →
    TcpProtoSpec.needsAck inc2.agreed (inc2.proto.take idx) rx = true →
    (∀ k tx, idx < k → inc2.proto[k]? = some (.sent tx) →
      TcpProtoSpec.acksRx inc2.agreed (inc2.proto.take idx) rx tx = false) →
    row'.state ≠ .Closed ∧ row'.state ≠ .Listen ∧ row'.state ≠ .SynSent ∧
    ((row'.ack_owed = true ∧ row'.owes = true) ∨
     (row'.ack_owed = true ∧ (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 ∧
       (AckDeferredBelow l' (slotRecordId at_ row') rx ∨
        rx.t + TcpProtoSpec.ackDelayMs ≤ s'.clock.val)) ∨
     (row'.timers.ack ≠ seq.FAR ∧ row'.timers.ack.val < rx.t + TcpProtoSpec.ackDelayMs))
  unacked_rto_armed : ∀ t0, ActiveRowInc deviceMtu mem laws s' cs' l' at_ row' inc2 →
    TcpProtoSpec.earliestOutstanding inc2.agreed inc2.proto = some t0 →
    row'.send.una.val < row'.send.max.val ∧
    (RowReadyOrDeferred row' ∨ row'.timers.retransmit ≠ seq.FAR ∨
      RtoProgressClock row' s'.clock)
  unacked_retransmit_armed : ActiveRowInc deviceMtu mem laws s' cs' l' at_ row' inc2 →
    row'.send.una.val < row'.send.max.val →
    row'.timers.retransmit ≠ seq.FAR ∨ RtoProgressClock row' s'.clock ∨
      row'.state = .Listen
  zwp_armed : ∀ b, ActiveRowInc deviceMtu mem laws s' cs' l' at_ row' inc2 →
    TcpProtoSpec.peerAckWindow inc2.agreed inc2.proto = some (b, 0) →
    0 < row'.send_buffer.len.val →
    (row'.send.una = row'.send.next →
      RowReadyOrDeferred row' ∨ row'.timers.persist ≠ seq.FAR ∨
        (row'.send.una.val < row'.send.max.val ∧ row'.timers.retransmit ≠ seq.FAR) ∨
        RtoProgressClock row' s'.clock) ∧
    (row'.send.una.val < row'.send.next.val →
      RowReadyOrDeferred row' ∨ row'.timers.retransmit ≠ seq.FAR ∨
        RtoProgressClock row' s'.clock)
  window_waits : ActiveRowInc deviceMtu mem laws s' cs' l' at_ row' inc2 →
    WindowWaits row' inc2.agreed (entries inc2.log)
  fin_queued_progress : ActiveRowInc deviceMtu mem laws s' cs' l' at_ row' inc2 →
    row'.send.fin = conn.Fin.Queued →
    RowReadyOrDeferred row' ∨
    row'.send.una.val < row'.send.max.val ∨
    QueuedOutputTimer row' s'.clock
  fin_queued_ready : ActiveRowInc deviceMtu mem laws s' cs' l' at_ row' inc2 →
    row'.send.fin = conn.Fin.Queued →
    row'.send.una = row'.send.max →
    row'.send_buffer.len = 0#usize →
    row'.ecn.timer_hold = false →
    RowReadyOrDeferred row' ∨ WindowShut row'.send
  text_kept : ActiveRowInc deviceMtu mem laws s' cs' l' at_ row' inc2 → TextKept row'
  resend_kept : ActiveRowInc deviceMtu mem laws s' cs' l' at_ row' inc2 → ResendKept row' s'.clock
  unsent_progress : ActiveRowInc deviceMtu mem laws s' cs' l' at_ row' inc2 →
    HasFourTuple row'.state →
    row'.state ≠ .SynSent →
    0 < row'.send_buffer.len.val →
    row'.send.una = row'.send.max →
    RowReadyOrDeferred row' ∨
    QueuedOutputTimer row' s'.clock
  pending_reset_tracked :
    row'.reset ≠ conn.Reset.None → row'.owes = true

/-- Every ACK obligation of `inc2`'s log not yet answered is one of `inc`'s log, not
yet answered there either. -/
def NoNewAck (inc inc2 : Inc Msg) : Prop :=
  ∀ idx rx, inc2.proto[idx]? = some (.received rx) →
    TcpProtoSpec.needsAck inc2.agreed (inc2.proto.take idx) rx = true →
    (∀ k tx, idx < k → inc2.proto[k]? = some (.sent tx) →
      TcpProtoSpec.acksRx inc2.agreed (inc2.proto.take idx) rx tx = false) →
    inc.proto[idx]? = some (.received rx) ∧
    TcpProtoSpec.needsAck inc.agreed (inc.proto.take idx) rx = true ∧
    (∀ k tx, idx < k → inc.proto[k]? = some (.sent tx) →
      TcpProtoSpec.acksRx inc.agreed (inc.proto.take idx) rx tx = false)

/-- An arrival not processed and a sent segment add no ACK obligation. -/
theorem noNewAck_snoc_unprocessed {inc inc2 : Inc Msg} {x : Rx} {tx : Tx}
    (hag : inc2.agreed = inc.agreed) (hp : inc2.proto = inc.proto ++ [.received x, .sent tx])
    (hne : x.d.action ≠ .process) : NoNewAck inc inc2 := by
  intro idx rx hidx hneeds hno_ack
  rw [hp] at hidx
  rw [hp, hag] at hneeds hno_ack
  have hlen : idx < inc.proto.length + 2 := by
    have := (List.getElem?_eq_some_iff.mp hidx).1; simpa using this
  by_cases hlt : idx < inc.proto.length
  · rw [List.getElem?_append_left hlt] at hidx
    rw [List.take_append_of_le_length (Nat.le_of_lt hlt)] at hneeds hno_ack
    refine ⟨hidx, hneeds, fun k t hik hk => ?_⟩
    have hkl : k < inc.proto.length := (List.getElem?_eq_some_iff.mp hk).1
    exact hno_ack k t hik (by rw [List.getElem?_append_left hkl]; exact hk)
  · exfalso
    rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hidx
    have hk : idx - inc.proto.length = 0 ∨ idx - inc.proto.length = 1 := by omega
    rcases hk with hk | hk
    · rw [hk] at hidx
      simp only [List.getElem?_cons_zero, Option.some.injEq, Event.received.injEq] at hidx
      subst hidx
      unfold needsAck at hneeds
      rw [TcpLayerTopDataArriveRfcCore.rx_taken_false_of_ne_process hne] at hneeds
      cases hneeds
    · rw [hk] at hidx
      simp at hidx

theorem earliestOutstanding_congr {a b : Agreed} {p q : List Event}
    (h : sndState a p = sndState b q) : earliestOutstanding a p = earliestOutstanding b q := by
  simp only [earliestOutstanding, h]

theorem peerAckWindow_congr {a b : Agreed} {p q : List Event}
    (h : sndState a p = sndState b q) : peerAckWindow a p = peerAckWindow b q := by
  simp only [peerAckWindow, h]

/-- A row ready or deferred stays so when `owes` only grows. -/
theorem ready_mono {Bf Rn : Type} {row : conn.Conn Bf Rn} {n' : U64} {ow : Bool}
    (how : row.owes = true → ow = true) (h : RowReadyOrDeferred row) :
    RowReadyOrDeferred { row with now := n', owes := ow } := by
  rcases h with ho | hd
  · exact Or.inl (how ho)
  · exact Or.inr hd

section

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)} {l evs : List (CallsEv Msg)}
  {tq : Nat} {at_ : Usize} {row row' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc inc2 : Inc Msg}

/-- Assemble the host invariant from the clauses of changed slots and the
original reads for unchanged slots. -/
theorem notBefore_after_slots {l' : List (CallsEv Msg)}
    (clock : s.clock.val ≤ s'.clock.val)
    (before : NotBeforeInv deviceMtu mem laws s cs l)
    (active : ∀ i row inc, ActiveRowInc deviceMtu mem laws s' cs' l' i row inc →
      ChangedNotBefore deviceMtu mem laws s' cs' l' i row inc ∨ ActiveRowInc deviceMtu mem laws s cs l i row inc)
    (slot : ∀ i row, SlotSome mem s' i row →
      (∃ inc, ChangedNotBefore deviceMtu mem laws s' cs' l' i row inc) ∨ SlotSome mem s i row) :
    NotBeforeInv deviceMtu mem laws s' cs' l' := by
  refine
    { rto_floor := ?_, persist_floor := ?_, persist_at_una := ?_, time_wait_exact := ?_,
      time_wait_only := ?_, user_timeout_valid := ?_, idle_positive_and_eligible := ?_,
      idle_deadlines_exact := ?_, rtt_min_floor := ?_, timers_wake_eq := ?_ }
  · intro i r0 inc0 hact_i
    rcases active i r0 inc0 hact_i with C | hact1
    · exact C.rto_floor hact_i
    · exact before.rto_floor i r0 inc0 hact1
  · intro i r0 inc0 hact_i
    rcases active i r0 inc0 hact_i with C | hact1
    · exact C.persist_floor hact_i
    · exact before.persist_floor i r0 inc0 hact1
  · intro i r0 inc0 hact_i
    rcases active i r0 inc0 hact_i with C | hact1
    · exact C.persist_at_una hact_i
    · exact (before.persist_at_una i r0 inc0 hact1).clock_mono clock
  · intro i r0 inc0 hact_i
    rcases active i r0 inc0 hact_i with C | hact1
    · exact C.time_wait_exact hact_i
    · exact before.time_wait_exact i r0 inc0 hact1
  · intro i r0 hs0
    rcases slot i r0 hs0 with ⟨_, C⟩ | hs
    · exact C.time_wait_only
    · exact before.time_wait_only i r0 hs
  · intro i r0 hs0
    rcases slot i r0 hs0 with ⟨_, C⟩ | hs
    · exact C.user_timeout_valid
    · exact before.user_timeout_valid i r0 hs
  · intro i r0 hs0
    rcases slot i r0 hs0 with ⟨_, C⟩ | hs
    · exact C.idle_positive_and_eligible
    · exact before.idle_positive_and_eligible i r0 hs
  · intro i r0 hs0
    rcases slot i r0 hs0 with ⟨_, C⟩ | hs
    · exact C.idle_deadlines_exact
    · exact before.idle_deadlines_exact i r0 hs
  · intro i r0 hs0
    rcases slot i r0 hs0 with ⟨_, C⟩ | hs
    · exact C.rtt_min_floor
    · exact before.rtt_min_floor i r0 hs
  · intro i r0 hs0
    rcases slot i r0 hs0 with ⟨_, C⟩ | hs
    · exact C.timers_wake_eq
    · exact before.timers_wake_eq i r0 hs

/-- Assemble the host invariant from the clauses of changed slots and the
original reads for unchanged slots. -/
theorem due_after_slots {l' : List (CallsEv Msg)}
    (clock : s.clock.val ≤ s'.clock.val)
    (logSubset : ∀ e, e ∈ l → e ∈ l')
    (before : DueInv deviceMtu mem laws s cs l)
    (active : ∀ i row inc, ActiveRowInc deviceMtu mem laws s' cs' l' i row inc →
      ChangedDue deviceMtu mem laws s' cs' l' i row inc ∨ ActiveRowInc deviceMtu mem laws s cs l i row inc)
    (slot : ∀ i row, SlotSome mem s' i row →
      (∃ inc, ChangedDue deviceMtu mem laws s' cs' l' i row inc) ∨ SlotSome mem s i row) :
    DueInv deviceMtu mem laws s' cs' l' := by
  refine
    { owed_conn_replies := ?_, active_open_syn_due := ?_, ack_deadline_armed := ?_,
      unacked_rto_armed := ?_, unacked_retransmit_armed := ?_, zwp_armed := ?_, window_waits := ?_,
      fin_queued_progress := ?_,
      fin_queued_ready := ?_, text_kept := ?_, resend_kept := ?_, unsent_progress := ?_, pending_reset_tracked := ?_,
      pending_report_pullable := ?_ }
  · intro i r0 inc0 hact_i
    rcases active i r0 inc0 hact_i with C | hact1
    · exact C.owed_conn_replies hact_i
    · intro hne
      exact owedHeld_mono (before.owed_conn_replies i r0 inc0 hact1 hne) clock
  · intro i r0 inc0 hact_i
    rcases active i r0 inc0 hact_i with C | hact1
    · exact C.active_open_syn_due hact_i
    · exact fun hss hnx => (before.active_open_syn_due i r0 inc0 hact1 hss hnx).imp id
        (fun h2 => ⟨h2.1, h2.2.imp id (fun h3 => Nat.le_trans h3 (Nat.add_le_add_right clock _))⟩)
  · intro i r0 inc0 idx rx hact_i hidx hneeds hno_ack
    rcases active i r0 inc0 hact_i with C | hact1
    · exact C.ack_deadline_armed idx rx hact_i hidx hneeds hno_ack
    · obtain ⟨h1, h2, h3, hdisj⟩ := before.ack_deadline_armed i r0 inc0 idx rx hact1 hidx hneeds hno_ack
      refine ⟨h1, h2, h3, ?_⟩
      rcases hdisj with h1' | ⟨ha, hdef, hsub⟩ | h3'
      · exact Or.inl h1'
      · refine Or.inr (Or.inl ⟨ha, hdef, ?_⟩)
        rcases hsub with hdb | hle_c
        · exact Or.inl (ackDeferredBelow_mono logSubset hdb)
        · exact Or.inr (Nat.le_trans hle_c clock)
      · exact Or.inr (Or.inr h3')
  · intro i r0 inc0 t0 hact_i heo
    rcases active i r0 inc0 hact_i with C | hact1
    · exact C.unacked_rto_armed t0 hact_i heo
    · obtain ⟨hlt, hdisj⟩ := before.unacked_rto_armed i r0 inc0 t0 hact1 heo
      refine ⟨hlt, ?_⟩
      rcases hdisj with hrd | hrt | hsat
      · exact Or.inl hrd
      · exact Or.inr (Or.inl hrt)
      · exact Or.inr (Or.inr (hsat.clock_mono clock))
  · intro i r0 inc0 hact_i hlt
    rcases active i r0 inc0 hact_i with C | hact1
    · exact C.unacked_retransmit_armed hact_i hlt
    · exact (before.unacked_retransmit_armed i r0 inc0 hact1 hlt).imp_right
        (fun h => h.imp_left (fun hsat => hsat.clock_mono clock))
  · intro i r0 inc0 b0 hact_i hpw hbuf
    rcases active i r0 inc0 hact_i with C | hact1
    · exact C.zwp_armed b0 hact_i hpw hbuf
    · obtain ⟨hz1, hz2⟩ := before.zwp_armed i r0 inc0 b0 hact1 hpw hbuf
      refine ⟨fun heq => ?_, fun hlt => ?_⟩
      · rcases hz1 heq with hrd | hp | hrt | hsat
        · exact Or.inl hrd
        · exact Or.inr (Or.inl hp)
        · exact Or.inr (Or.inr (Or.inl hrt))
        · exact Or.inr (Or.inr (Or.inr (hsat.clock_mono clock)))
      · rcases hz2 hlt with hrd | hrt | hsat
        · exact Or.inl hrd
        · exact Or.inr (Or.inl hrt)
        · exact Or.inr (Or.inr (hsat.clock_mono clock))
  · intro i r0 inc0 hact_i
    rcases active i r0 inc0 hact_i with C | hact1
    · exact C.window_waits hact_i
    · exact before.window_waits i r0 inc0 hact1
  · intro i r0 inc0 hact_i hfin
    rcases active i r0 inc0 hact_i with C | hact1
    · exact C.fin_queued_progress hact_i hfin
    · exact (before.fin_queued_progress i r0 inc0 hact1 hfin).imp_right (fun rest =>
        rest.imp_right (fun progress => progress.clock_mono clock))
  · intro i r0 inc0 hact_i
    rcases active i r0 inc0 hact_i with C | hact1
    · exact C.fin_queued_ready hact_i
    · exact before.fin_queued_ready i r0 inc0 hact1
  · intro i r0 inc0 hact_i
    rcases active i r0 inc0 hact_i with C | hact1
    · exact C.text_kept hact_i
    · exact before.text_kept i r0 inc0 hact1
  · intro i r0 inc0 hact_i
    rcases active i r0 inc0 hact_i with C | hact1
    · exact C.resend_kept hact_i
    · exact (before.resend_kept i r0 inc0 hact1).mono clock
  · intro i r0 inc0 hact_i hft0 hnss hbuf heq
    rcases active i r0 inc0 hact_i with C | hact1
    · exact C.unsent_progress hact_i hft0 hnss hbuf heq
    · exact (before.unsent_progress i r0 inc0 hact1 hft0 hnss hbuf heq).imp_right
        (fun progress => progress.clock_mono clock)
  · intro i r0 hs0
    rcases slot i r0 hs0 with ⟨_, C⟩ | hs
    · exact C.pending_reset_tracked
    · exact before.pending_reset_tracked i r0 hs
  · intro i r0 inc0 hact_i hnot_np
    obtain ⟨_, _, _, matched⟩ := hact_i
    exact absurd matched.no_pending_obl hnot_np

theorem notBefore_after {config : memory.Config} {key : Std.Array U8 32#usize}
    (H : SlotStep deviceMtu mem laws s s' cs cs' l evs tq at_ row row' init inc inc2)
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hNB : NotBeforeInv deviceMtu mem laws s cs l)
    (C : ChangedNotBefore deviceMtu mem laws s' cs' (l ++ evs) at_ row' inc2) :
    NotBeforeInv deviceMtu mem laws s' cs' (l ++ evs) := by
  refine notBefore_after_slots H.clk_le hNB ?_ ?_
  · intro i r0 inc0 hit
    rcases active_after H hRows i r0 inc0 hit with ⟨rfl, rfl, rfl⟩ | ⟨_, same⟩
    · exact Or.inl C
    · exact Or.inr same
  · intro i r0 hit
    rcases slot_after H i r0 hit with ⟨rfl, rfl⟩ | ⟨_, same⟩
    · exact Or.inl ⟨_, C⟩
    · exact Or.inr same

theorem due_after {config : memory.Config} {key : Std.Array U8 32#usize}
    (H : SlotStep deviceMtu mem laws s s' cs cs' l evs tq at_ row row' init inc inc2)
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hDue : DueInv deviceMtu mem laws s cs l)
    (C : ChangedDue deviceMtu mem laws s' cs' (l ++ evs) at_ row' inc2) :
    DueInv deviceMtu mem laws s' cs' (l ++ evs) := by
  refine due_after_slots H.clk_le (fun _ h => List.mem_append_left _ h) hDue ?_ ?_
  · intro i r0 inc0 hit
    rcases active_after H hRows i r0 inc0 hit with ⟨rfl, rfl, rfl⟩ | ⟨_, same⟩
    · exact Or.inl C
    · exact Or.inr same
  · intro i r0 hit
    rcases slot_after H i r0 hit with ⟨rfl, rfl⟩ | ⟨_, same⟩
    · exact Or.inl ⟨_, C⟩
    · exact Or.inr same

/-- `ChangedNotBefore` for a row that changes only its clock `now` (forward) and
`owes`, when a TIME-WAIT row's record keeps its TIME-WAIT anchor. -/
theorem changedNotBefore_now {n' : U64} {ow : Bool}
    (H : SlotStep deviceMtu mem laws s s' cs cs' l evs tq at_ row { row with now := n', owes := ow }
      init inc inc2)
    (hNB : NotBeforeInv deviceMtu mem laws s cs l)
    (hnow : row.now.val ≤ n'.val)
    (how : row.owes = true → ow = true)
    (htw : row.state = .TimeWait →
      TcpProtoSpec.twAnchor inc2.agreed inc2.proto = TcpProtoSpec.twAnchor inc.agreed inc.proto) :
    ChangedNotBefore deviceMtu mem laws s' cs' (l ++ evs) at_ { row with now := n', owes := ow } inc2 where
  rto_floor := fun hact hne0 => by
    obtain ⟨t0, ht0, hm0⟩ := hNB.rto_floor at_ row inc (active_before H hact.2.1) hne0
    exact ⟨t0, le_trans ht0 hnow, hm0⟩
  persist_floor := fun hact hne0 => by
    obtain ⟨t0, ht0, hm0⟩ := hNB.persist_floor at_ row inc (active_before H hact.2.1) hne0
    exact ⟨t0, le_trans ht0 hnow, hm0⟩
  persist_at_una := fun hact =>
    (hNB.persist_at_una at_ row inc (active_before H hact.2.1)).clock_mono H.clk_le
  time_wait_exact := fun hact htw0 => by
    have h0 := hNB.time_wait_exact at_ row inc (active_before H hact.2.1) htw0
    rw [htw htw0]
    exact h0
  time_wait_only := hNB.time_wait_only at_ row H.slot
  user_timeout_valid := hNB.user_timeout_valid at_ row H.slot
  idle_positive_and_eligible := fun hid => by
    obtain ⟨he, t0, ht0, hm0⟩ := hNB.idle_positive_and_eligible at_ row H.slot hid
    exact ⟨he, t0, le_trans ht0 hnow, hm0⟩
  idle_deadlines_exact := by
    obtain ⟨d1, d2, d3, d4, d5⟩ := hNB.idle_deadlines_exact at_ row H.slot
    exact ⟨d1, d2, d3, d4, KaOwedDue.frame d5 rfl rfl rfl rfl rfl rfl rfl hnow
      (ready := fun kept eligible => ready_mono how (kept eligible))⟩
  rtt_min_floor := hNB.rtt_min_floor at_ row H.slot
  timers_wake_eq := hNB.timers_wake_eq at_ row H.slot

/-- `ChangedDue` for a row that changes only its clock `now` and `owes`, with `owes`
only growing, when the record's owed replies and send state are unchanged and the
new log adds no ACK obligation. -/
theorem changedDue_now_owes {n' : U64} {ow : Bool}
    (H : SlotStep deviceMtu mem laws s s' cs cs' l evs tq at_ row { row with now := n', owes := ow }
      init inc inc2)
    (hDue : DueInv deviceMtu mem laws s cs l)
    (how : row.owes = true → ow = true)
    (howed : owedReplies inc2.agreed inc2.proto = owedReplies inc.agreed inc.proto)
    (hsnd : sndState inc2.agreed inc2.proto = sndState inc.agreed inc.proto)
    (hack : NoNewAck inc inc2)
    (waits : WindowWaits { row with now := n', owes := ow } inc2.agreed (entries inc2.log)) :
    ChangedDue deviceMtu mem laws s' cs' (l ++ evs) at_ { row with now := n', owes := ow } inc2 where
  owed_conn_replies := fun hact how_ne => by
    rw [howed] at how_ne
    exact owedHeld_frame (hDue.owed_conn_replies at_ row inc (active_before H hact.2.1) how_ne)
      (ready_mono how) H.clk_le howed rfl rfl rfl rfl rfl rfl rfl rfl
  active_open_syn_due := fun hact hss hnx =>
    (hDue.active_open_syn_due at_ row inc (active_before H hact.2.1) hss hnx).imp
      (ready_mono how) (fun h2 => ⟨h2.1, h2.2.imp id (fun h3 => Nat.le_trans h3 (Nat.add_le_add_right H.clk_le _))⟩)
  ack_deadline_armed := fun idx rx hact hidx hneeds hno_ack => by
    obtain ⟨hidx0, hneeds0, hno0⟩ := hack idx rx hidx hneeds hno_ack
    obtain ⟨h1, h2, h3, hdisj⟩ :=
      hDue.ack_deadline_armed at_ row inc idx rx (active_before H hact.2.1) hidx0 hneeds0 hno0
    refine ⟨h1, h2, h3, ?_⟩
    rcases hdisj with ⟨ha, ho⟩ | ⟨ha, hdef, hsub⟩ | h3'
    · exact Or.inl ⟨ha, how ho⟩
    · refine Or.inr (Or.inl ⟨ha, hdef, ?_⟩)
      rcases hsub with hdb | hle_c
      · exact Or.inl (ackDeferredBelow_mono (fun _ h0 => List.mem_append_left _ h0) hdb)
      · exact Or.inr (Nat.le_trans hle_c H.clk_le)
    · exact Or.inr (Or.inr h3')
  unacked_rto_armed := fun t0 hact heo => by
    rw [earliestOutstanding_congr hsnd] at heo
    obtain ⟨hlt, hdisj⟩ := hDue.unacked_rto_armed at_ row inc t0 (active_before H hact.2.1) heo
    refine ⟨hlt, ?_⟩
    rcases hdisj with hrd | hrt | hsat
    · exact Or.inl (ready_mono how hrd)
    · exact Or.inr (Or.inl hrt)
    · exact Or.inr (Or.inr (hsat.clock_mono H.clk_le))
  unacked_retransmit_armed := fun hact hlt => by
    rcases hDue.unacked_retransmit_armed at_ row inc (active_before H hact.2.1) hlt with
      h1 | h2 | h4
    · exact Or.inl h1
    · exact Or.inr (Or.inl (h2.clock_mono H.clk_le))
    · exact Or.inr (Or.inr h4)
  zwp_armed := fun b0 hact hpw hbuf => by
    rw [peerAckWindow_congr hsnd] at hpw
    obtain ⟨hz1, hz2⟩ := hDue.zwp_armed at_ row inc b0 (active_before H hact.2.1) hpw hbuf
    refine ⟨fun heq => ?_, fun hlt => ?_⟩
    · rcases hz1 heq with hrd | hp | hrt | hsat
      · exact Or.inl (ready_mono how hrd)
      · exact Or.inr (Or.inl hp)
      · exact Or.inr (Or.inr (Or.inl hrt))
      · exact Or.inr (Or.inr (Or.inr (hsat.clock_mono H.clk_le)))
    · rcases hz2 hlt with hrd | hrt | hsat
      · exact Or.inl (ready_mono how hrd)
      · exact Or.inr (Or.inl hrt)
      · exact Or.inr (Or.inr (hsat.clock_mono H.clk_le))
  window_waits := fun _ => waits
  fin_queued_progress := fun hact hfin => by
    rcases hDue.fin_queued_progress at_ row inc (active_before H hact.2.1) hfin with
      hrd | hlt | hp | hsat
    · exact Or.inl (ready_mono how hrd)
    · exact Or.inr (Or.inl hlt)
    · exact Or.inr (Or.inr (Or.inl hp))
    · exact Or.inr (Or.inr (Or.inr (Nat.le_trans hsat (Nat.add_le_add_right H.clk_le _))))
  fin_queued_ready := fun hact hfin huna hbuf hfree =>
    (hDue.fin_queued_ready at_ row inc (active_before H hact.2.1) hfin huna hbuf hfree).imp_left
      (ready_mono how)
  text_kept := fun hact =>
    (hDue.text_kept at_ row inc (active_before H hact.2.1)).of_frame (ready_mono how)
  resend_kept := fun hact =>
    (hDue.resend_kept at_ row inc (active_before H hact.2.1)).of_frame (ready_mono how) H.clk_le
  unsent_progress := fun hact hft0 hnss hbuf heq => by
    rcases hDue.unsent_progress at_ row inc (active_before H hact.2.1) hft0 hnss hbuf heq with
      hrd | hp | hsat
    · exact Or.inl (ready_mono how hrd)
    · exact Or.inr (Or.inl hp)
    · exact Or.inr (Or.inr (Nat.le_trans hsat (Nat.add_le_add_right H.clk_le _)))
  pending_reset_tracked := fun hrst => how (hDue.pending_reset_tracked at_ row H.slot hrst)

end

end TcpLayerTopFrameHostDue
