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
import TcpLayer.Lemmas.Late.AnsweredKept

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
  resend_kept : ActiveRowInc deviceMtu mem laws s' cs' l' at_ row' inc2 → ResendKept row' inc2 s'.clock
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

/-- The same record adds no ACK obligation. -/
theorem NoNewAck.of_same {inc inc2 : Inc Msg} (agreed : inc2.agreed = inc.agreed) (proto : inc2.proto = inc.proto) :
    NoNewAck inc inc2 := by
  intro idx rx
  rw [agreed, proto]
  exact fun arrived needs unanswered => ⟨arrived, needs, unanswered⟩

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

/-- The clauses of `DueInv` at a slot whose row and record keep what the clauses read: the row may move its clock,
come to owe a segment, and lose its deferral when it then owes; the record adds no reply and no ACK obligation. -/
theorem changedDue_of_frame {l' : List (CallsEv Msg)} (due : DueInv deviceMtu mem laws s cs l)
    (slot : SlotSome mem s at_ row)
    (was : ActiveRowInc deviceMtu mem laws s' cs' l' at_ row' inc2 → ActiveRowInc deviceMtu mem laws s cs l at_ row inc)
    (clock : s.clock.val ≤ s'.clock.val) (calls : ∀ t nm, CallsEv.deferred t nm ∈ l → CallsEv.deferred t nm ∈ l')
    (waits : ActiveRowInc deviceMtu mem laws s' cs' l' at_ row' inc2 →
      WindowWaits row' inc2.agreed (entries inc2.log))
    (resends : ActiveRowInc deviceMtu mem laws s' cs' l' at_ row' inc2 → ResendKept row' inc2 s'.clock)
    (replies : owedReplies inc2.agreed inc2.proto = owedReplies inc.agreed inc.proto := by rfl)
    (sent : sndState inc2.agreed inc2.proto = sndState inc.agreed inc.proto := by rfl)
    (acks : NoNewAck inc inc2 := by exact .of_same rfl rfl)
    (owes : row.owes = true → row'.owes = true := by exact id)
    (deferred : (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 →
      row'.owes = true ∨ (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 := by exact .inr)
    (record : slotRecordId at_ row' = slotRecordId at_ row := by rfl)
    (state : row'.state = row.state := by rfl) (send : row'.send = row.send := by rfl)
    (buffer : row'.send_buffer.len = row.send_buffer.len := by rfl)
    (mss : row.agreed.send_mss.val ≤ row'.agreed.send_mss.val ∨ row'.owes = true := by exact .inl le_rfl)
    (stamps : row'.agreed.stamps = row.agreed.stamps := by rfl)
    (ackOwed : row'.ack_owed = row.ack_owed := by rfl) (reset : row'.reset = row.reset := by rfl)
    (rto : row'.rtt.rto = row.rtt.rto := by rfl) (hold : row'.ecn.timer_hold = row.ecn.timer_hold := by rfl)
    (retransmit : row'.timers.retransmit = row.timers.retransmit := by rfl)
    (persist : row'.timers.persist = row.timers.persist := by rfl)
    (ack : row'.timers.ack = row.timers.ack := by rfl)
    (first : row'.send_cold.first_syn_ack = row.send_cold.first_syn_ack := by rfl)
    (octets : row'.send_cold.ts_bytes = row.send_cold.ts_bytes := by rfl)
    (counted : row'.send_cold.ts_bytes_at = row.send_cold.ts_bytes_at := by rfl)
    (since : row'.incarnation.retrans.retry_since = row.incarnation.retrans.retry_since := by rfl)
    (r2 : row'.incarnation.retrans.r2_syn_ms = row.incarnation.retrans.r2_syn_ms := by rfl)
    (count : row'.incarnation.retrans.retransmissions = row.incarnation.retrans.retransmissions := by rfl) :
    ChangedDue deviceMtu mem laws s' cs' l' at_ row' inc2 := by
  have ready : RowReadyOrDeferred row → RowReadyOrDeferred row' := fun old => old.elim (.inl ∘ owes) deferred
  have progress : RtoProgressClock row s.clock → RtoProgressClock row' s'.clock := fun old =>
    old.of_frame (congrArg UScalar.val rto).ge (hold.trans ·) clock
  have queued : QueuedOutputTimer row s.clock → QueuedOutputTimer row' s'.clock := fun old =>
    old.of_frame (·.of_eqs persist hold) (congrArg UScalar.val rto).ge clock
  exact
    { owed_conn_replies := fun active some_ => owedHeld_frame_reads
        (due.owed_conn_replies at_ row inc (was active) (replies ▸ some_)) ready clock replies state (congrArg (·.iss) send)
        (congrArg (·.una) send) (congrArg (·.next) send) (congrArg (·.max) send) first ackOwed since r2 count
        retransmit rto (hold.trans ·)
      active_open_syn_due := fun active opening unsent => by
        rw [state] at opening
        rw [send] at unsent ⊢
        rw [retransmit, rto]
        exact (due.active_open_syn_due at_ row inc (was active) opening unsent).imp ready
          (.imp_right (.imp_right (·.trans (Nat.add_le_add_right clock _))))
      ack_deadline_armed := fun idx rx active arrived needs unanswered => by
        obtain ⟨arrived, needs, unanswered⟩ := acks idx rx arrived needs unanswered
        obtain ⟨open_, noListen, noSyn, armed⟩ := due.ack_deadline_armed at_ row inc idx rx (was active) arrived needs unanswered
        rw [state, ackOwed, ack, record]
        refine ⟨open_, noListen, noSyn, ?_⟩
        rcases armed with ⟨owed, now⟩ | ⟨owed, put, below⟩ | timer
        · exact .inl ⟨owed, owes now⟩
        · exact (deferred put).imp (⟨owed, ·⟩) fun mark =>
            .inl ⟨owed, mark, below.imp (fun ⟨t, put, late⟩ => ⟨t, calls _ _ put, late⟩) (·.trans clock)⟩
        · exact .inr (.inr timer)
      unacked_rto_armed := fun t0 active outstanding => by
        rw [earliestOutstanding_congr sent] at outstanding
        rw [send, retransmit]
        exact (due.unacked_rto_armed at_ row inc t0 (was active) outstanding).imp_right (.imp ready (.imp_right progress))
      unacked_retransmit_armed := fun active flight => by
        rw [send] at flight
        rw [retransmit, state]
        exact (due.unacked_retransmit_armed at_ row inc (was active) flight).imp_right (.imp_left progress)
      zwp_armed := fun edge active shut text => by
        rw [peerAckWindow_congr sent] at shut
        rw [buffer] at text
        rw [send, persist, retransmit]
        exact (due.zwp_armed at_ row inc edge (was active) shut text).imp
          (fun idle same => (idle same).imp ready (.imp_right (.imp_right progress)))
          (fun flight past => (flight past).imp ready (.imp_right progress))
      window_waits := waits
      fin_queued_progress := fun active fin => by
        rw [send] at fin ⊢
        exact (due.fin_queued_progress at_ row inc (was active) fin).imp ready (.imp_right queued)
      fin_queued_ready := fun active fin acked empty free => by
        rw [send] at fin acked ⊢
        exact (due.fin_queued_ready at_ row inc (was active) fin acked (buffer ▸ empty) (hold ▸ free)).imp_left ready
      text_kept := fun active => mss.elim
        (fun more => (due.text_kept at_ row inc (was active)).of_frame ready (congrArg (·.iss) send)
          (congrArg (·.una) send) (congrArg (·.max) send) (congrArg (·.taken) send) (congrArg (·.edge) send)
          (by rw [send]) buffer more stamps octets counted (hold.trans ·) (by rw [persist]) (state ▸ ·))
        fun now => .of_ready (.inl now)
      resend_kept := resends
      unsent_progress := fun active four opened text same => by
        rw [state] at four opened
        rw [buffer] at text
        rw [send] at same
        exact (due.unsent_progress at_ row inc (was active) four opened text same).imp ready queued
      pending_reset_tracked := fun pending => owes (due.pending_reset_tracked at_ row slot (reset ▸ pending)) }

/-- The clauses of `DueInv` at a row that owes a segment or was put off below. -/
theorem changedDue_of_ready {l' : List (CallsEv Msg)} (ready : RowReadyOrDeferred row)
    (acks : ∀ idx rx, ActiveRowInc deviceMtu mem laws s' cs' l' at_ row inc → inc.proto[idx]? = some (.received rx) →
      needsAck inc.agreed (inc.proto.take idx) rx = true →
      (∀ k tx, idx < k → inc.proto[k]? = some (.sent tx) → acksRx inc.agreed (inc.proto.take idx) rx tx = false) →
      row.state ≠ .Closed ∧ row.state ≠ .Listen ∧ row.state ≠ .SynSent ∧
        ((row.ack_owed = true ∧ row.owes = true) ∨
          (row.ack_owed = true ∧ (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 ∧
            (AckDeferredBelow l' (slotRecordId at_ row) rx ∨ rx.t + ackDelayMs ≤ s'.clock.val)) ∨
          (row.timers.ack ≠ seq.FAR ∧ row.timers.ack.val < rx.t + ackDelayMs)))
    (sent : ∀ t0, ActiveRowInc deviceMtu mem laws s' cs' l' at_ row inc →
      earliestOutstanding inc.agreed inc.proto = some t0 → row.send.una.val < row.send.max.val)
    (flight : ActiveRowInc deviceMtu mem laws s' cs' l' at_ row inc → row.send.una.val < row.send.max.val →
      row.timers.retransmit ≠ seq.FAR ∨ RtoProgressClock row s'.clock ∨ row.state = .Listen)
    (waits : ActiveRowInc deviceMtu mem laws s' cs' l' at_ row inc → WindowWaits row inc.agreed (entries inc.log))
    (resends : ActiveRowInc deviceMtu mem laws s' cs' l' at_ row inc → ResendKept row inc s'.clock)
    (reset : row.reset ≠ .None → row.owes = true) : ChangedDue deviceMtu mem laws s' cs' l' at_ row inc where
  owed_conn_replies := fun _ _ => .inl ready
  active_open_syn_due := fun _ _ _ => .inl ready
  ack_deadline_armed := acks
  unacked_rto_armed := fun t0 active outstanding => ⟨sent t0 active outstanding, .inl ready⟩
  unacked_retransmit_armed := flight
  zwp_armed := fun _ _ _ _ => ⟨fun _ => .inl ready, fun _ => .inl ready⟩
  window_waits := waits
  fin_queued_progress := fun _ _ => .inl ready
  fin_queued_ready := fun _ _ _ _ _ => .inl ready
  text_kept := fun _ => .of_ready ready
  resend_kept := resends
  unsent_progress := fun _ _ _ _ _ => .inl ready
  pending_reset_tracked := reset

/-- The clauses of `DueInv` at a slot whose record another log of the same host keeps. -/
theorem changedDue_of_due {l' : List (CallsEv Msg)} (due : DueInv deviceMtu mem laws s' cs l')
    (slot : SlotSome mem s' at_ row)
    (same : ActiveRowInc deviceMtu mem laws s' cs' l' at_ row inc → ActiveRowInc deviceMtu mem laws s' cs l' at_ row inc) :
    ChangedDue deviceMtu mem laws s' cs' l' at_ row inc where
  owed_conn_replies := fun active => due.owed_conn_replies at_ row inc (same active)
  active_open_syn_due := fun active => due.active_open_syn_due at_ row inc (same active)
  ack_deadline_armed := fun idx rx active => due.ack_deadline_armed at_ row inc idx rx (same active)
  unacked_rto_armed := fun t0 active => due.unacked_rto_armed at_ row inc t0 (same active)
  unacked_retransmit_armed := fun active => due.unacked_retransmit_armed at_ row inc (same active)
  zwp_armed := fun edge active => due.zwp_armed at_ row inc edge (same active)
  window_waits := fun active => due.window_waits at_ row inc (same active)
  fin_queued_progress := fun active => due.fin_queued_progress at_ row inc (same active)
  fin_queued_ready := fun active => due.fin_queued_ready at_ row inc (same active)
  text_kept := fun active => due.text_kept at_ row inc (same active)
  resend_kept := fun active => due.resend_kept at_ row inc (same active)
  unsent_progress := fun active => due.unsent_progress at_ row inc (same active)
  pending_reset_tracked := due.pending_reset_tracked at_ row slot

/-- `DueInv` from its clauses at every active row; a pending reset is asked of every slot. -/
theorem due_of_changed {l' : List (CallsEv Msg)}
    (active : ∀ i row inc, ActiveRowInc deviceMtu mem laws s' cs' l' i row inc →
      ChangedDue deviceMtu mem laws s' cs' l' i row inc)
    (reset : ∀ i row, SlotSome mem s' i row → row.reset ≠ .None → row.owes = true) :
    DueInv deviceMtu mem laws s' cs' l' where
  owed_conn_replies := fun i row inc here => (active i row inc here).owed_conn_replies here
  active_open_syn_due := fun i row inc here => (active i row inc here).active_open_syn_due here
  ack_deadline_armed := fun i row inc idx rx here => (active i row inc here).ack_deadline_armed idx rx here
  unacked_rto_armed := fun i row inc t0 here => (active i row inc here).unacked_rto_armed t0 here
  unacked_retransmit_armed := fun i row inc here => (active i row inc here).unacked_retransmit_armed here
  zwp_armed := fun i row inc edge here => (active i row inc here).zwp_armed edge here
  window_waits := fun i row inc here => (active i row inc here).window_waits here
  fin_queued_progress := fun i row inc here => (active i row inc here).fin_queued_progress here
  fin_queued_ready := fun i row inc here => (active i row inc here).fin_queued_ready here
  text_kept := fun i row inc here => (active i row inc here).text_kept here
  resend_kept := fun i row inc here => (active i row inc here).resend_kept here
  unsent_progress := fun i row inc here => (active i row inc here).unsent_progress here
  pending_reset_tracked := reset
  pending_report_pullable := fun _ _ _ here pending => absurd here.2.2.2.no_pending_obl pending

/-- `DueInv` after a step, from the clauses of the active rows that changed; a pending reset is asked of every slot. -/
theorem due_after_rows {l' : List (CallsEv Msg)} (clock : s.clock.val ≤ s'.clock.val) (calls : ∀ t nm, CallsEv.deferred t nm ∈ l → CallsEv.deferred t nm ∈ l')
    (before : DueInv deviceMtu mem laws s cs l)
    (active : ∀ i row inc, ActiveRowInc deviceMtu mem laws s' cs' l' i row inc →
      ChangedDue deviceMtu mem laws s' cs' l' i row inc ∨ ActiveRowInc deviceMtu mem laws s cs l i row inc)
    (reset : ∀ i row, SlotSome mem s' i row → row.reset ≠ .None → row.owes = true) :
    DueInv deviceMtu mem laws s' cs' l' :=
  due_of_changed (fun i row inc here => (active i row inc here).elim id fun was =>
    changedDue_of_frame before was.1 (fun _ => was) clock calls (fun _ => before.window_waits i row inc was)
      fun _ => (before.resend_kept i row inc was).mono clock) reset

/-- `DueInv` after a step, from the clauses of the slots that changed. -/
theorem due_after_slots {l' : List (CallsEv Msg)}
    (clock : s.clock.val ≤ s'.clock.val)
    (logSubset : ∀ e, e ∈ l → e ∈ l')
    (before : DueInv deviceMtu mem laws s cs l)
    (active : ∀ i row inc, ActiveRowInc deviceMtu mem laws s' cs' l' i row inc →
      ChangedDue deviceMtu mem laws s' cs' l' i row inc ∨ ActiveRowInc deviceMtu mem laws s cs l i row inc)
    (slot : ∀ i row, SlotSome mem s' i row →
      (∃ inc, ChangedDue deviceMtu mem laws s' cs' l' i row inc) ∨ SlotSome mem s i row) :
    DueInv deviceMtu mem laws s' cs' l' :=
  due_after_rows clock (fun _ _ => logSubset _) before active fun i row here =>
    (slot i row here).elim (fun ⟨_, changed⟩ => changed.pending_reset_tracked) (before.pending_reset_tracked i row)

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
only growing, when the record's owed replies and send state are unchanged, the
new log adds no ACK obligation and no expiry. -/
theorem changedDue_now_owes {n' : U64} {ow : Bool}
    (H : SlotStep deviceMtu mem laws s s' cs cs' l evs tq at_ row { row with now := n', owes := ow }
      init inc inc2)
    (hDue : DueInv deviceMtu mem laws s cs l)
    (how : row.owes = true → ow = true)
    (howed : owedReplies inc2.agreed inc2.proto = owedReplies inc.agreed inc.proto)
    (hsnd : sndState inc2.agreed inc2.proto = sndState inc.agreed inc.proto)
    (hack : NoNewAck inc inc2) (hnow : row.now.val ≤ n'.val) {es : List (Entry Msg)}
    (log : entries inc2.log = entries inc.log ++ es) (quiet : ∀ t, .timerExpired t ∉ es)
    (waits : WindowWaits { row with now := n', owes := ow } inc2.agreed (entries inc2.log)) :
    ChangedDue deviceMtu mem laws s' cs' (l ++ evs) at_ { row with now := n', owes := ow } inc2 :=
  changedDue_of_frame hDue H.slot (fun here => active_before H here.2.1) H.clk_le (fun _ _ => List.mem_append_left _) (fun _ => waits)
    (fun here => (hDue.resend_kept at_ row inc (active_before H here.2.1)).of_frame (ready_mono how) H.clk_le
      (answered := TcpLayerLetGo.answered_kept log quiet fun _ out => hsnd ▸ out))
    howed hsnd hack how

end

end TcpLayerTopFrameHostDue
