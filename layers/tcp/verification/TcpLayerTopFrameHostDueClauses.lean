import TcpLayerTopFrameHostDue
import TcpLayerTopFrameReads

/-! # Clause frames for the changed slot of `NotBeforeInv` and `DueInv`

`ChangedNotBefore` and `ChangedDue` (`TcpLayerTopFrameHostDue`) are the clauses of
`NotBeforeInv` and `DueInv` for the slot a host step changes. This module states
each clause on its own (`NBClause`, `DClause`), lists what it reads of the row
(`Part`s and `TPart`s) and of the log, and proves the frame theorems in the style
of `rowMatchesInc_frame`: a step that keeps what a clause reads keeps the clause,
so the step proves only the clauses that read what it changes.

* `NBClause.holds` / `DClause.holds`: each clause, word for word as in
  `ChangedNotBefore` / `ChangedDue`, over the slot's activity `act`, the host
  clock, the call log, the record id `nm`, the row and the record's last log.
* `changedNotBefore_iff`, `changedDue_iff`: the structures are the clauses.
* `NotBeforeInv.slotClauses`, `DueInv.slotClauses`: the clauses of a slot before
  the step.
* `NBClause.frame`, `DClause.frame`: one clause kept when its reads are kept.
* `notBefore_frame`, `due_frame` (tactics `nb_rest`, `due_rest`): the frame
  theorems. The step's activity implies the old one, the clock does not go back,
  the call log only grows, and the record id is the same.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataKept
open TcpLayerTopFrame (Part)

set_option autoImplicit false

namespace TcpLayerTopFrameHostDue

/-! ## Row fields read by the slot clauses and not a `Part` -/

/-- A row field read by a slot clause of `NotBeforeInv` or `DueInv` and by no
field of `RowMatchesInc`. `owes` and the ECN hold are read only as flags that
the clauses need set, so a step keeps them when it does not clear them. -/
inductive TPart where
  | persist | timeWait | idleTimer | wake | keepAliveAt | userTimeoutAt | rttConfig
  | owes | coldDeferred | ecnHold | reset
  deriving DecidableEq, Repr

/-- `row'` keeps part `p` of `row`. -/
def TPart.Same {Bf Rn : Type} : TPart → conn.Conn Bf Rn → conn.Conn Bf Rn → Prop
  | .persist, r, r' => r'.timers.persist = r.timers.persist
  | .timeWait, r, r' => r'.timers.time_wait = r.timers.time_wait ∧ r'.tw_at_far = r.tw_at_far
  | .idleTimer, r, r' => r'.timers.idle = r.timers.idle
  | .wake, r, r' => r'.timers.wake = r.timers.wake
  | .keepAliveAt, r, r' => r'.keep_alive_at = r.keep_alive_at
  | .userTimeoutAt, r, r' => r'.user_timeout_at = r.user_timeout_at
  | .rttConfig, r, r' => r'.rtt_config = r.rtt_config
  | .owes, r, r' => r.owes = true → r'.owes = true
  | .coldDeferred, r, r' =>
    (r'.cold_mask.val &&& conn.COLD_DEFERRED.val) = (r.cold_mask.val &&& conn.COLD_DEFERRED.val)
  | .ecnHold, r, r' => r.ecn.timer_hold = true → r'.ecn.timer_hold = true
  | .reset, r, r' => r'.reset = r.reset

/-- `RowReadyOrDeferred` reads `owes` and the deferred bit. -/
theorem ready_frame {Bf Rn : Type} {row row' : conn.Conn Bf Rn}
    (ho : TPart.owes.Same row row') (hd : TPart.coldDeferred.Same row row')
    (h : RowReadyOrDeferred row) : RowReadyOrDeferred row' :=
  Or.imp ho (fun hc => by
    have e : (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
        (row.cold_mask.val &&& conn.COLD_DEFERRED.val) := hd
    rw [e]
    exact hc) h

/-! ## `NotBeforeInv` -/

/-- A clause of `ChangedNotBefore`. -/
inductive NBClause where
  | rto_floor | persist_floor | persist_at_una | time_wait_exact | time_wait_only
  | user_timeout_valid | idle_positive_and_eligible | idle_deadlines_exact | rtt_min_floor
  | timers_wake_eq
  deriving DecidableEq, Repr

section
variable {Bf Rn : Type}

/-- Each clause, word for word as in `ChangedNotBefore`, with `act` for the
slot's `ActiveRowInc`. -/
def NBClause.holds (act : Prop) (clock : U64) (row : conn.Conn Bf Rn) (inc : Inc Msg) :
    NBClause → Prop
  | .rto_floor => act →
    row.timers.retransmit ≠ seq.FAR →
    ∃ t_arm, t_arm ≤ row.now.val ∧
      min (t_arm + max 1000 row.rtt.rto.val) seq.FAR.val ≤ row.timers.retransmit.val
  | .persist_floor => act →
    row.timers.persist ≠ seq.FAR →
    ∃ t_arm, t_arm ≤ row.now.val ∧
      min (t_arm + 1) seq.FAR.val ≤ row.timers.persist.val
  | .persist_at_una => act → PersistWake clock row
  | .time_wait_exact => act →
    row.state = .TimeWait →
    row.timers.time_wait.val =
      min (TcpProtoSpec.twAnchor inc.agreed inc.proto + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
    row.tw_at_far =
      decide (TcpProtoSpec.twAnchor inc.agreed inc.proto + 2 * TcpProtoSpec.mslMs = seq.FAR.val)
  | .time_wait_only =>
    row.state ≠ .TimeWait →
    row.timers.time_wait = seq.FAR ∧ row.tw_at_far = false
  | .user_timeout_valid =>
    row.user_timeout_at ≠ seq.FAR →
    row.user_timeout_ms ≠ seq.FAR ∧
    HasFourTuple row.state ∧
    (row.send.una.val < row.send.max.val ∨
     (row.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ row.probes_unanswered.val))
  | .idle_positive_and_eligible =>
    row.timers.idle ≠ seq.FAR →
    IdleEligibleOrUserTimeoutActive row ∧
    ∃ t_arm, t_arm ≤ row.now.val ∧ t_arm < row.timers.idle.val
  | .idle_deadlines_exact =>
    row.timers.idle.val = min row.keep_alive_at.val row.user_timeout_at.val ∧
    (row.keep_alive_ms = seq.FAR → row.keep_alive_owed = conn.KeepAlive.No) ∧
    (row.idle = conn.Idle.Off →
      row.keep_alive_at = seq.FAR ∧
      row.user_timeout_at = seq.FAR ∧
      row.keep_alive_owed = conn.KeepAlive.No) ∧
    (row.idle = conn.Idle.On →
      row.keep_alive_at.val = keepAliveDeadline row ∧
      row.user_timeout_at.val = userTimeoutDeadline row) ∧
    KaOwedDue row
  | .rtt_min_floor =>
    1000 ≤ row.rtt_config.minimum.val ∧
    row.rtt_config =
      { granularity := 1#u64, initial_rto := 1000#u64,
        minimum := 1000#u64, maximum := some 60000#u64 }
  | .timers_wake_eq =>
    row.timers.wake.val =
      min row.timers.retransmit.val
        (min row.timers.ack.val
          (min row.timers.time_wait.val
            (min row.timers.persist.val row.timers.idle.val)))

/-- The `Part`s clause `c` reads. -/
def NBClause.reads : NBClause → List Part
  | .rto_floor => [.timersRetransmit, .rtt, .now]
  | .persist_floor => [.now]
  | .persist_at_una => [.sendNext, .sendUna, .agreed]
  | .time_wait_exact | .time_wait_only => [.state]
  | .user_timeout_valid =>
    [.userTimeoutMs, .state, .sendUna, .sendMax, .keepAliveMs, .probesUnanswered]
  | .idle_positive_and_eligible =>
    [.idle, .keepAliveMs, .keepAliveOwed, .state, .sendMax, .sendUna, .userTimeoutMs,
      .sendWindow, .probeAnswered, .sendIss, .probesUnanswered, .now]
  | .idle_deadlines_exact =>
    [.keepAliveMs, .keepAliveOwed, .idle, .state, .sendMax, .sendUna, .sendIss, .keepAliveFrom,
      .probesUnanswered, .rtt, .probeAnswered, .userTimeoutMs, .sendWindow, .outstandingSince,
      .lastHeard, .now]
  | .rtt_min_floor => []
  | .timers_wake_eq => [.timersRetransmit, .timersAck]

/-- The `TPart`s clause `c` reads. -/
def NBClause.treads : NBClause → List TPart
  | .rto_floor => []
  | .persist_floor | .persist_at_una => [.persist]
  | .time_wait_exact | .time_wait_only => [.timeWait]
  | .user_timeout_valid => [.userTimeoutAt]
  | .idle_positive_and_eligible | .idle_deadlines_exact => [.idleTimer, .keepAliveAt, .userTimeoutAt]
  | .rtt_min_floor => [.rttConfig]
  | .timers_wake_eq => [.wake, .timeWait, .persist, .idleTimer]

/-- Whether clause `c` reads the log (the TIME-WAIT anchor). -/
def NBClause.readsLog : NBClause → Bool
  | .time_wait_exact => true
  | _ => false

/-- One clause kept by a step that keeps what it reads. -/
theorem NBClause.frame (c : NBClause) {act act' : Prop} {clock clock' : U64}
    {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (hr : ∀ p ∈ c.reads, p.Same row row') (ht : ∀ p ∈ c.treads, p.Same row row')
    (hl : c.readsLog = true →
      TcpProtoSpec.twAnchor inc'.agreed inc'.proto = TcpProtoSpec.twAnchor inc.agreed inc.proto)
    (ha : act' → act) (hc : clock.val ≤ clock'.val)
    (h : c.holds act clock row inc) : c.holds act' clock' row' inc' := by
  cases c
  all_goals dsimp only [NBClause.holds] at h ⊢
  case rto_floor =>
    have e1 : row'.timers.retransmit = row.timers.retransmit := hr .timersRetransmit (by decide)
    have e2 : row'.rtt = row.rtt := hr .rtt (by decide)
    have e3 : row.now.val ≤ row'.now.val := hr .now (by decide)
    intro a hne
    rw [e1] at hne
    obtain ⟨t, ht0, hm⟩ := h (ha a) hne
    exact ⟨t, le_trans ht0 e3, by rw [e1, e2]; exact hm⟩
  case persist_floor =>
    have e1 : row'.timers.persist = row.timers.persist := ht .persist (by decide)
    have e3 : row.now.val ≤ row'.now.val := hr .now (by decide)
    intro a hne
    rw [e1] at hne
    obtain ⟨t, ht0, hm⟩ := h (ha a) hne
    exact ⟨t, le_trans ht0 e3, by rw [e1]; exact hm⟩
  case persist_at_una =>
    have e1 : row'.timers.persist = row.timers.persist := ht .persist (by decide)
    have e2 : row'.send.next = row.send.next := hr .sendNext (by decide)
    have e3 : row'.send.una = row.send.una := hr .sendUna (by decide)
    have e4 : row'.agreed = row.agreed := hr .agreed (by decide)
    intro a
    have hw : PersistWake clock row' := by
      unfold PersistWake
      rw [e1, e2, e3, e4]
      exact h (ha a)
    exact hw.clock_mono hc
  case time_wait_exact =>
    have e1 : row'.state = row.state := hr .state (by decide)
    obtain ⟨e2, e3⟩ : row'.timers.time_wait = row.timers.time_wait ∧ row'.tw_at_far = row.tw_at_far :=
      ht .timeWait (by decide)
    have e4 := hl rfl
    intro a hs
    rw [e1] at hs
    rw [e2, e3, e4]
    exact h (ha a) hs
  case time_wait_only =>
    have e1 : row'.state = row.state := hr .state (by decide)
    obtain ⟨e2, e3⟩ : row'.timers.time_wait = row.timers.time_wait ∧ row'.tw_at_far = row.tw_at_far :=
      ht .timeWait (by decide)
    intro hs
    rw [e1] at hs
    rw [e2, e3]
    exact h hs
  case user_timeout_valid =>
    have e0 : row'.user_timeout_at = row.user_timeout_at := ht .userTimeoutAt (by decide)
    have e1 : row'.user_timeout_ms = row.user_timeout_ms := hr .userTimeoutMs (by decide)
    have e2 : row'.state = row.state := hr .state (by decide)
    have e3 : row'.send.una = row.send.una := hr .sendUna (by decide)
    have e4 : row'.send.max = row.send.max := hr .sendMax (by decide)
    have e5 : row'.keep_alive_ms = row.keep_alive_ms := hr .keepAliveMs (by decide)
    have e6 : row'.probes_unanswered = row.probes_unanswered := hr .probesUnanswered (by decide)
    intro hne
    rw [e0] at hne
    rw [e1, e2, e3, e4, e5, e6]
    exact h hne
  case idle_positive_and_eligible =>
    have e0 : row'.timers.idle = row.timers.idle := ht .idleTimer (by decide)
    have e0a : row'.keep_alive_at = row.keep_alive_at := ht .keepAliveAt (by decide)
    have e0b : row'.user_timeout_at = row.user_timeout_at := ht .userTimeoutAt (by decide)
    have e1 : row'.idle = row.idle := hr .idle (by decide)
    have e2 : row'.keep_alive_ms = row.keep_alive_ms := hr .keepAliveMs (by decide)
    have e3 : row'.keep_alive_owed = row.keep_alive_owed := hr .keepAliveOwed (by decide)
    have e4 : row'.state = row.state := hr .state (by decide)
    have e5 : row'.send.max = row.send.max := hr .sendMax (by decide)
    have e6 : row'.send.una = row.send.una := hr .sendUna (by decide)
    have e7 : row'.user_timeout_ms = row.user_timeout_ms := hr .userTimeoutMs (by decide)
    have e8 : row'.send.window = row.send.window := hr .sendWindow (by decide)
    have e9 : row'.probe_answered = row.probe_answered := hr .probeAnswered (by decide)
    have e10 : row'.send.iss = row.send.iss := hr .sendIss (by decide)
    have e11 : row'.probes_unanswered = row.probes_unanswered := hr .probesUnanswered (by decide)
    have e12 : row.now.val ≤ row'.now.val := hr .now (by decide)
    intro hne
    rw [e0] at hne
    obtain ⟨hel, t, ht0, hm⟩ := h hne
    refine ⟨?_, t, le_trans ht0 e12, by rw [e0]; exact hm⟩
    unfold IdleEligibleOrUserTimeoutActive at hel ⊢
    rw [e0a, e0b, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11]
    exact hel
  case idle_deadlines_exact =>
    have e0 : row'.timers.idle = row.timers.idle := ht .idleTimer (by decide)
    have e0a : row'.keep_alive_at = row.keep_alive_at := ht .keepAliveAt (by decide)
    have e0b : row'.user_timeout_at = row.user_timeout_at := ht .userTimeoutAt (by decide)
    have e1 : row'.keep_alive_ms = row.keep_alive_ms := hr .keepAliveMs (by decide)
    have e2 : row'.keep_alive_owed = row.keep_alive_owed := hr .keepAliveOwed (by decide)
    have e3 : row'.idle = row.idle := hr .idle (by decide)
    have e4 : row'.state = row.state := hr .state (by decide)
    have e5 : row'.send.max = row.send.max := hr .sendMax (by decide)
    have e6 : row'.send.una = row.send.una := hr .sendUna (by decide)
    have e7 : row'.keep_alive_from = row.keep_alive_from := (hr .keepAliveFrom (by decide)).1
    have e8 : row'.probes_unanswered = row.probes_unanswered := hr .probesUnanswered (by decide)
    have e9 : row'.rtt = row.rtt := hr .rtt (by decide)
    have e10 : row'.send.iss = row.send.iss := hr .sendIss (by decide)
    have e11 : row'.probe_answered = row.probe_answered := hr .probeAnswered (by decide)
    have e12 : row'.user_timeout_ms = row.user_timeout_ms := hr .userTimeoutMs (by decide)
    have e13 : row'.send.window = row.send.window := hr .sendWindow (by decide)
    have e14 : row'.outstanding_since = row.outstanding_since := hr .outstandingSince (by decide)
    have e15 : row'.last_heard = row.last_heard := hr .lastHeard (by decide)
    have e16 : row'.last_keep_alive = row.last_keep_alive := (hr .keepAliveFrom (by decide)).2
    have hk : keepAliveDeadline row' = keepAliveDeadline row := by
      unfold keepAliveDeadline
      rw [e1, e2, e4, e5, e6, e7, e8, e9, e16]
    have hu : userTimeoutDeadline row' = userTimeoutDeadline row := by
      unfold userTimeoutDeadline
      rw [e4, e6, e10, e11, e12, e13, e5, e14, e1, e8, e15, e7, e9]
    have e17 : row.now.val ≤ row'.now.val := hr .now (by decide)
    have hka : KaOwedDue row' := by
      intro ho hm
      rw [e2] at ho
      rw [e5, e6] at hm
      obtain ⟨k1, k2, k3⟩ := h.2.2.2.2 ho hm
      rw [e7, e1, e16, e9]
      exact ⟨by omega, k2, fun hl => by have := k3 hl; omega⟩
    rw [e0, e0a, e0b, e1, e2, e3, hk, hu]
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, hka⟩
  case rtt_min_floor =>
    have e0 : row'.rtt_config = row.rtt_config := ht .rttConfig (by decide)
    rw [e0]
    exact h
  case timers_wake_eq =>
    have e0 : row'.timers.wake = row.timers.wake := ht .wake (by decide)
    have e1 : row'.timers.retransmit = row.timers.retransmit := hr .timersRetransmit (by decide)
    have e2 : row'.timers.ack = row.timers.ack := hr .timersAck (by decide)
    have e3 : row'.timers.time_wait = row.timers.time_wait := (ht .timeWait (by decide)).1
    have e4 : row'.timers.persist = row.timers.persist := ht .persist (by decide)
    have e5 : row'.timers.idle = row.timers.idle := ht .idleTimer (by decide)
    show row'.timers.wake.val = _
    rw [e0, e1, e2, e3, e4, e5]
    exact h

/-- Clause `c` reads a part in `changed` or `changedT`, or the log when the step
does not keep the TIME-WAIT anchor. -/
def NBClause.Touched (changed : List Part) (changedT : List TPart) (logKept : Bool)
    (c : NBClause) : Bool :=
  c.reads.any (fun p => decide (p ∈ changed)) || c.treads.any (fun p => decide (p ∈ changedT)) ||
    (c.readsLog && !logKept)

/-- The frame theorem for a slot of `NotBeforeInv`: a step that changes only the
row parts in `changed` and `changedT` (and the TIME-WAIT anchor unless
`logKept`), whose activity implies the old one and whose clock does not go
back, keeps every clause that reads none of them; the step proves the touched
ones. -/
theorem notBefore_frame {act act' : Prop} {clock clock' : U64}
    {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (h : ∀ c : NBClause, c.holds act clock row inc)
    (changed : List Part) (hrow : ∀ p, p ∉ changed → p.Same row row')
    (changedT : List TPart) (hrowT : ∀ p, p ∉ changedT → p.Same row row')
    (logKept : Bool) (hlog : logKept = true →
      TcpProtoSpec.twAnchor inc'.agreed inc'.proto = TcpProtoSpec.twAnchor inc.agreed inc.proto)
    (ha : act' → act) (hc : clock.val ≤ clock'.val)
    (hrest : ∀ c : NBClause, c.Touched changed changedT logKept = true →
      c.holds act' clock' row' inc') :
    ∀ c : NBClause, c.holds act' clock' row' inc' := by
  intro c
  cases ht : c.Touched changed changedT logKept with
  | true => exact hrest c ht
  | false =>
    have h1 : ∀ p ∈ c.reads, p ∉ changed := fun p hp hpc => by
      have hy : c.reads.any (fun p => decide (p ∈ changed)) = true :=
        List.any_eq_true.mpr ⟨p, hp, decide_eq_true hpc⟩
      simp [NBClause.Touched, hy] at ht
    have h2 : ∀ p ∈ c.treads, p ∉ changedT := fun p hp hpc => by
      have hy : c.treads.any (fun p => decide (p ∈ changedT)) = true :=
        List.any_eq_true.mpr ⟨p, hp, decide_eq_true hpc⟩
      simp [NBClause.Touched, hy] at ht
    have h3 : c.readsLog = true → logKept = true := fun hrl => by
      cases hk : logKept
      · simp [NBClause.Touched, hrl, hk] at ht
      · rfl
    exact c.frame (fun p hp => hrow p (h1 p hp)) (fun p hp => hrowT p (h2 p hp))
      (fun hrl => hlog (h3 hrl)) ha hc (h c)

end

section
variable {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls} {laws : TcpStorageLaws mem}

/-- `ChangedNotBefore` is its clauses. -/
theorem changedNotBefore_iff {s' : Tcp M Bf Rn Rw Ow Ls} {cs' : Nat → List (Inc Msg)}
    {l' : List (CallsEv Msg)} {at_ : Usize} {row' : conn.Conn Bf Rn} {inc2 : Inc Msg} :
    ChangedNotBefore mem laws s' cs' l' at_ row' inc2 ↔
      ∀ c : NBClause, c.holds (ActiveRowInc mem laws s' cs' l' at_ row' inc2) s'.clock row' inc2 := by
  constructor
  · intro h c
    cases c
    case rto_floor => exact h.rto_floor
    case persist_floor => exact h.persist_floor
    case persist_at_una => exact h.persist_at_una
    case time_wait_exact => exact h.time_wait_exact
    case time_wait_only => exact h.time_wait_only
    case user_timeout_valid => exact h.user_timeout_valid
    case idle_positive_and_eligible => exact h.idle_positive_and_eligible
    case idle_deadlines_exact => exact h.idle_deadlines_exact
    case rtt_min_floor => exact h.rtt_min_floor
    case timers_wake_eq => exact h.timers_wake_eq
  · intro h
    exact
      { rto_floor := h .rto_floor, persist_floor := h .persist_floor,
        persist_at_una := h .persist_at_una, time_wait_exact := h .time_wait_exact,
        time_wait_only := h .time_wait_only, user_timeout_valid := h .user_timeout_valid,
        idle_positive_and_eligible := h .idle_positive_and_eligible,
        idle_deadlines_exact := h .idle_deadlines_exact, rtt_min_floor := h .rtt_min_floor,
        timers_wake_eq := h .timers_wake_eq }

/-- The clauses of `NotBeforeInv` for one slot before a step. -/
theorem NotBeforeInv.slotClauses {s : Tcp M Bf Rn Rw Ow Ls} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hNB : NotBeforeInv mem laws s cs l) (hslot : SlotSome mem s at_ row) :
    ∀ c : NBClause, c.holds (ActiveRowInc mem laws s cs l at_ row inc) s.clock row inc := by
  intro c
  cases c
  case rto_floor => exact hNB.rto_floor at_ row inc
  case persist_floor => exact hNB.persist_floor at_ row inc
  case persist_at_una => exact hNB.persist_at_una at_ row inc
  case time_wait_exact => exact hNB.time_wait_exact at_ row inc
  case time_wait_only => exact hNB.time_wait_only at_ row hslot
  case user_timeout_valid => exact hNB.user_timeout_valid at_ row hslot
  case idle_positive_and_eligible => exact hNB.idle_positive_and_eligible at_ row hslot
  case idle_deadlines_exact => exact hNB.idle_deadlines_exact at_ row hslot
  case rtt_min_floor => exact hNB.rtt_min_floor at_ row hslot
  case timers_wake_eq => exact hNB.timers_wake_eq at_ row hslot

end

/-! ## `DueInv` -/

/-- A clause of `ChangedDue`. -/
inductive DClause where
  | owed_conn_replies | active_open_syn_due | ack_deadline_armed | unacked_rto_armed
  | unacked_retransmit_armed | zwp_armed | fin_queued_progress | fin_queued_ready
  | unsent_progress | pending_reset_tracked
  deriving DecidableEq, Repr

/-- A group of log observers read by clauses of `ChangedDue`. -/
inductive DObs where
  | owed | snd | ack
  deriving DecidableEq, Repr

/-- The step from the log `inc` to the log `inc'` keeps group `o`: the owed
replies, the send state, or (for the ACK obligations) every ACK owed in `inc'`
was owed in `inc`. -/
def DObs.Kept (inc inc' : Inc Msg) : DObs → Prop
  | .owed => TcpProtoSpec.owedReplies inc'.agreed inc'.proto =
    TcpProtoSpec.owedReplies inc.agreed inc.proto
  | .snd => sndState inc'.agreed inc'.proto = sndState inc.agreed inc.proto
  | .ack => NoNewAck inc inc'

section
variable {Bf Rn : Type}

/-- Each clause, word for word as in `ChangedDue`, with `act` for the slot's
`ActiveRowInc`, `l` for the call log and `nm` for the record id. -/
def DClause.holds (act : Prop) (clock : U64) (l : List (CallsEv Msg)) (nm : Nat)
    (row : conn.Conn Bf Rn) (inc : Inc Msg) : DClause → Prop
  | .owed_conn_replies => act →
    TcpProtoSpec.owedReplies inc.agreed inc.proto ≠ [] →
    RowReadyOrDeferred row
  | .active_open_syn_due => act →
    row.state = .SynSent → row.send.next = row.send.iss →
    RowReadyOrDeferred row ∨
    (row.send.una.val < row.send.max.val ∧
      (row.timers.retransmit ≠ seq.FAR ∨ seq.FAR.val ≤ clock.val + max 1000 row.rtt.rto.val))
  | .ack_deadline_armed => ∀ idx rx, act →
    inc.proto[idx]? = some (.received rx) →
    TcpProtoSpec.needsAck inc.agreed (inc.proto.take idx) rx = true →
    (∀ k tx, idx < k → inc.proto[k]? = some (.sent tx) →
      TcpProtoSpec.acksRx inc.agreed (inc.proto.take idx) rx tx = false) →
    row.state ≠ .Closed ∧ row.state ≠ .Listen ∧ row.state ≠ .SynSent ∧
    ((row.ack_owed = true ∧ row.owes = true) ∨
     (row.ack_owed = true ∧ (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 ∧
       (AckDeferredBelow l nm rx ∨
        rx.t + TcpProtoSpec.ackDelayMs ≤ clock.val)) ∨
     (row.timers.ack ≠ seq.FAR ∧ row.timers.ack.val < rx.t + TcpProtoSpec.ackDelayMs))
  | .unacked_rto_armed => ∀ t0, act →
    TcpProtoSpec.earliestOutstanding inc.agreed inc.proto = some t0 →
    row.send.una.val < row.send.max.val ∧
    (RowReadyOrDeferred row ∨ row.timers.retransmit ≠ seq.FAR ∨
      RtoProgressClock row clock)
  | .unacked_retransmit_armed => act →
    row.send.una.val < row.send.max.val →
    row.timers.retransmit ≠ seq.FAR ∨ RtoProgressClock row clock ∨
      row.state = .Listen
  | .zwp_armed => ∀ b, act →
    TcpProtoSpec.peerAckWindow inc.agreed inc.proto = some (b, 0) →
    0 < row.send_buffer.len.val →
    (row.send.una = row.send.next →
      RowReadyOrDeferred row ∨ row.timers.persist ≠ seq.FAR ∨
        (row.send.una.val < row.send.max.val ∧ row.timers.retransmit ≠ seq.FAR) ∨
        RtoProgressClock row clock) ∧
    (row.send.una.val < row.send.next.val →
      RowReadyOrDeferred row ∨ row.timers.retransmit ≠ seq.FAR ∨
        RtoProgressClock row clock)
  | .fin_queued_progress => act →
    row.send.fin = conn.Fin.Queued →
    RowReadyOrDeferred row ∨
    row.send.una.val < row.send.max.val ∨
    QueuedOutputTimer row clock
  | .fin_queued_ready => act →
    row.send.fin = conn.Fin.Queued →
    row.send.una = row.send.max →
    row.send_buffer.len = 0#usize →
    row.ecn.timer_hold = false →
    RowReadyOrDeferred row
  | .unsent_progress => act →
    HasFourTuple row.state →
    row.state ≠ .SynSent →
    0 < row.send_buffer.len.val →
    row.send.una = row.send.max →
    RowReadyOrDeferred row ∨
    QueuedOutputTimer row clock
  | .pending_reset_tracked =>
    row.reset ≠ conn.Reset.None → row.owes = true

/-- The `Part`s clause `c` reads. -/
def DClause.reads : DClause → List Part
  | .owed_conn_replies => []
  | .active_open_syn_due => [.state, .sendNext, .sendIss, .sendUna, .sendMax, .timersRetransmit, .rtt]
  | .ack_deadline_armed => [.state, .ackOwed, .timersAck]
  | .unacked_rto_armed => [.sendUna, .sendMax, .timersRetransmit, .rtt]
  | .unacked_retransmit_armed => [.sendUna, .sendMax, .timersRetransmit, .rtt, .state]
  | .zwp_armed => [.sendBuffer, .sendUna, .sendNext, .sendMax, .timersRetransmit, .rtt]
  | .fin_queued_progress => [.sendFin, .sendUna, .sendMax, .rtt]
  | .fin_queued_ready => [.sendFin, .sendUna, .sendMax, .sendBuffer]
  | .unsent_progress => [.state, .sendBuffer, .sendUna, .sendMax, .rtt]
  | .pending_reset_tracked => []

/-- The `TPart`s clause `c` reads. -/
def DClause.treads : DClause → List TPart
  | .owed_conn_replies | .active_open_syn_due | .ack_deadline_armed =>
    [.owes, .coldDeferred]
  | .unacked_rto_armed | .fin_queued_ready =>
    [.owes, .coldDeferred, .ecnHold]
  | .unacked_retransmit_armed => [.ecnHold]
  | .zwp_armed | .fin_queued_progress | .unsent_progress =>
    [.persist, .owes, .coldDeferred, .ecnHold]
  | .pending_reset_tracked => [.reset, .owes]

/-- The log groups clause `c` reads. -/
def DClause.logReads : DClause → List DObs
  | .owed_conn_replies => [.owed]
  | .ack_deadline_armed => [.ack]
  | .unacked_rto_armed | .zwp_armed => [.snd]
  | _ => []

/-- `RtoProgressClock` reads the RTO and the ECN hold. -/
private theorem rtoProgress_frame {row row' : conn.Conn Bf Rn} {clock clock' : U64}
    (e : row'.rtt = row.rtt) (hh : TPart.ecnHold.Same row row') (hc : clock.val ≤ clock'.val)
    (h : RtoProgressClock row clock) : RtoProgressClock row' clock' :=
  h.of_frame (by rw [e]) hh hc

/-- `QueuedOutputTimer` reads the persist deadline, the ECN hold and the RTO. -/
private theorem queued_frame {row row' : conn.Conn Bf Rn} {clock clock' : U64}
    (ep : row'.timers.persist = row.timers.persist) (hh : TPart.ecnHold.Same row row')
    (e : row'.rtt = row.rtt) (hc : clock.val ≤ clock'.val)
    (h : QueuedOutputTimer row clock) : QueuedOutputTimer row' clock' :=
  h.of_frame (fun q => q.of_frame (fun hp => by rw [ep]; exact hp) hh)
    (by rw [e]) hc

/-- One clause kept by a step that keeps what it reads. -/
theorem DClause.frame (c : DClause) {act act' : Prop} {clock clock' : U64}
    {l l' : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (hr : ∀ p ∈ c.reads, p.Same row row') (ht : ∀ p ∈ c.treads, p.Same row row')
    (hl : ∀ o ∈ c.logReads, o.Kept inc inc')
    (ha : act' → act) (hc : clock.val ≤ clock'.val) (hsub : ∀ e ∈ l, e ∈ l')
    (h : c.holds act clock l nm row inc) : c.holds act' clock' l' nm row' inc' := by
  cases c
  all_goals dsimp only [DClause.holds] at h ⊢
  case owed_conn_replies =>
    have ho : TcpProtoSpec.owedReplies inc'.agreed inc'.proto =
        TcpProtoSpec.owedReplies inc.agreed inc.proto := hl .owed (by decide)
    intro a hne
    rw [ho] at hne
    exact ready_frame (ht .owes (by decide)) (ht .coldDeferred (by decide)) (h (ha a) hne)
  case active_open_syn_due =>
    have e1 : row'.state = row.state := hr .state (by decide)
    have e2 : row'.send.next = row.send.next := hr .sendNext (by decide)
    have e3 : row'.send.iss = row.send.iss := hr .sendIss (by decide)
    have e4 : row'.send.una = row.send.una := hr .sendUna (by decide)
    have e5 : row'.send.max = row.send.max := hr .sendMax (by decide)
    have e6 : row'.timers.retransmit = row.timers.retransmit := hr .timersRetransmit (by decide)
    have e7 : row'.rtt = row.rtt := hr .rtt (by decide)
    intro a hss hnx
    rw [e1] at hss
    rw [e2, e3] at hnx
    rcases h (ha a) hss hnx with hrd | ⟨hlt, hrt⟩
    · exact Or.inl (ready_frame (ht .owes (by decide)) (ht .coldDeferred (by decide)) hrd)
    · refine Or.inr ⟨by rw [e4, e5]; exact hlt, ?_⟩
      rw [e6, e7]
      exact hrt.imp id (fun h3 => Nat.le_trans h3 (Nat.add_le_add_right hc _))
  case ack_deadline_armed =>
    have e1 : row'.state = row.state := hr .state (by decide)
    have e2 : row'.ack_owed = row.ack_owed := hr .ackOwed (by decide)
    have e3 : row'.timers.ack = row.timers.ack := hr .timersAck (by decide)
    have hk : NoNewAck inc inc' := hl .ack (by decide)
    have ho : TPart.owes.Same row row' := ht .owes (by decide)
    have hd : (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
        (row.cold_mask.val &&& conn.COLD_DEFERRED.val) := ht .coldDeferred (by decide)
    intro idx rx a hidx hneeds hno
    obtain ⟨hidx0, hneeds0, hno0⟩ := hk idx rx hidx hneeds hno
    obtain ⟨h1, h2, h3, hdisj⟩ := h idx rx (ha a) hidx0 hneeds0 hno0
    refine ⟨by rw [e1]; exact h1, by rw [e1]; exact h2, by rw [e1]; exact h3, ?_⟩
    rw [e2, e3, hd]
    rcases hdisj with ⟨hao, how⟩ | ⟨hao, hdef, hsubd⟩ | h3'
    · exact Or.inl ⟨hao, ho how⟩
    · refine Or.inr (Or.inl ⟨hao, hdef, ?_⟩)
      rcases hsubd with hdb | hle_c
      · exact Or.inl (ackDeferredBelow_mono hsub hdb)
      · exact Or.inr (Nat.le_trans hle_c hc)
    · exact Or.inr (Or.inr h3')
  case unacked_rto_armed =>
    have e4 : row'.send.una = row.send.una := hr .sendUna (by decide)
    have e5 : row'.send.max = row.send.max := hr .sendMax (by decide)
    have e6 : row'.timers.retransmit = row.timers.retransmit := hr .timersRetransmit (by decide)
    have e7 : row'.rtt = row.rtt := hr .rtt (by decide)
    have hs : sndState inc'.agreed inc'.proto = sndState inc.agreed inc.proto := hl .snd (by decide)
    intro t0 a heo
    rw [earliestOutstanding_congr hs] at heo
    obtain ⟨hlt, hdisj⟩ := h t0 (ha a) heo
    refine ⟨by rw [e4, e5]; exact hlt, ?_⟩
    rcases hdisj with hrd | hrt | hsat
    · exact Or.inl (ready_frame (ht .owes (by decide)) (ht .coldDeferred (by decide)) hrd)
    · exact Or.inr (Or.inl (by rw [e6]; exact hrt))
    · exact Or.inr (Or.inr (rtoProgress_frame e7 (ht .ecnHold (by decide)) hc hsat))
  case unacked_retransmit_armed =>
    have e4 : row'.send.una = row.send.una := hr .sendUna (by decide)
    have e5 : row'.send.max = row.send.max := hr .sendMax (by decide)
    have e6 : row'.timers.retransmit = row.timers.retransmit := hr .timersRetransmit (by decide)
    have e7 : row'.rtt = row.rtt := hr .rtt (by decide)
    have e1 : row'.state = row.state := hr .state (by decide)
    intro a hlt
    rw [e4, e5] at hlt
    rcases h (ha a) hlt with h1 | h2 | h4
    · exact Or.inl (by rw [e6]; exact h1)
    · exact Or.inr (Or.inl (rtoProgress_frame e7 (ht .ecnHold (by decide)) hc h2))
    · exact Or.inr (Or.inr (by rw [e1]; exact h4))
  case zwp_armed =>
    have e0 : row'.send_buffer = row.send_buffer := hr .sendBuffer (by decide)
    have e4 : row'.send.una = row.send.una := hr .sendUna (by decide)
    have e2 : row'.send.next = row.send.next := hr .sendNext (by decide)
    have e5 : row'.send.max = row.send.max := hr .sendMax (by decide)
    have e6 : row'.timers.retransmit = row.timers.retransmit := hr .timersRetransmit (by decide)
    have e7 : row'.rtt = row.rtt := hr .rtt (by decide)
    have ep : row'.timers.persist = row.timers.persist := ht .persist (by decide)
    have hs : sndState inc'.agreed inc'.proto = sndState inc.agreed inc.proto := hl .snd (by decide)
    have hrdf := ready_frame (ht .owes (by decide)) (ht .coldDeferred (by decide))
    have hhold : TPart.ecnHold.Same row row' := ht .ecnHold (by decide)
    intro b a hpw hbuf
    rw [peerAckWindow_congr hs] at hpw
    rw [e0] at hbuf
    obtain ⟨hz1, hz2⟩ := h b (ha a) hpw hbuf
    refine ⟨fun heq => ?_, fun hlt => ?_⟩
    · rw [e4, e2] at heq
      rcases hz1 heq with hrd | hp | ⟨hlt, hrt⟩ | hsat
      · exact Or.inl (hrdf hrd)
      · exact Or.inr (Or.inl (by rw [ep]; exact hp))
      · exact Or.inr (Or.inr (Or.inl ⟨by rw [e4, e5]; exact hlt, by rw [e6]; exact hrt⟩))
      · exact Or.inr (Or.inr (Or.inr (rtoProgress_frame e7 hhold hc hsat)))
    · rw [e4, e2] at hlt
      rcases hz2 hlt with hrd | hrt | hsat
      · exact Or.inl (hrdf hrd)
      · exact Or.inr (Or.inl (by rw [e6]; exact hrt))
      · exact Or.inr (Or.inr (rtoProgress_frame e7 hhold hc hsat))
  case fin_queued_progress =>
    have e8 : row'.send.fin = row.send.fin := hr .sendFin (by decide)
    have e4 : row'.send.una = row.send.una := hr .sendUna (by decide)
    have e5 : row'.send.max = row.send.max := hr .sendMax (by decide)
    have e7 : row'.rtt = row.rtt := hr .rtt (by decide)
    have ep : row'.timers.persist = row.timers.persist := ht .persist (by decide)
    intro a hfin
    rw [e8] at hfin
    rcases h (ha a) hfin with hrd | hlt | hq
    · exact Or.inl (ready_frame (ht .owes (by decide)) (ht .coldDeferred (by decide)) hrd)
    · exact Or.inr (Or.inl (by rw [e4, e5]; exact hlt))
    · exact Or.inr (Or.inr (queued_frame ep (ht .ecnHold (by decide)) e7 hc hq))
  case fin_queued_ready =>
    have e8 : row'.send.fin = row.send.fin := hr .sendFin (by decide)
    have e4 : row'.send.una = row.send.una := hr .sendUna (by decide)
    have e5 : row'.send.max = row.send.max := hr .sendMax (by decide)
    have e0 : row'.send_buffer = row.send_buffer := hr .sendBuffer (by decide)
    have hhold : TPart.ecnHold.Same row row' := ht .ecnHold (by decide)
    intro a hfin huna hbuf hfree
    rw [e8] at hfin
    rw [e4, e5] at huna
    rw [e0] at hbuf
    have hfree0 : row.ecn.timer_hold = false := by
      cases hb : row.ecn.timer_hold
      · rfl
      · have := hhold hb; rw [hfree] at this; cases this
    exact ready_frame (ht .owes (by decide)) (ht .coldDeferred (by decide)) (h (ha a) hfin huna hbuf hfree0)
  case unsent_progress =>
    have e1 : row'.state = row.state := hr .state (by decide)
    have e0 : row'.send_buffer = row.send_buffer := hr .sendBuffer (by decide)
    have e4 : row'.send.una = row.send.una := hr .sendUna (by decide)
    have e5 : row'.send.max = row.send.max := hr .sendMax (by decide)
    have e7 : row'.rtt = row.rtt := hr .rtt (by decide)
    have ep : row'.timers.persist = row.timers.persist := ht .persist (by decide)
    intro a hft hnss hbuf heq
    rw [e1] at hft hnss
    rw [e0] at hbuf
    rw [e4, e5] at heq
    rcases h (ha a) hft hnss hbuf heq with hrd | hq
    · exact Or.inl (ready_frame (ht .owes (by decide)) (ht .coldDeferred (by decide)) hrd)
    · exact Or.inr (queued_frame ep (ht .ecnHold (by decide)) e7 hc hq)
  case pending_reset_tracked =>
    have e0 : row'.reset = row.reset := ht .reset (by decide)
    intro hrst
    rw [e0] at hrst
    exact ht .owes (by decide) (h hrst)

/-- Clause `c` reads a part in `changed` or `changedT`, or a log group not in `kept`. -/
def DClause.Touched (changed : List Part) (changedT : List TPart) (kept : List DObs)
    (c : DClause) : Bool :=
  c.reads.any (fun p => decide (p ∈ changed)) || c.treads.any (fun p => decide (p ∈ changedT)) ||
    c.logReads.any (fun o => decide (o ∉ kept))

/-- The frame theorem for a slot of `DueInv`: a step that changes only the row
parts in `changed` and `changedT` and keeps the log groups in `kept`, whose
activity implies the old one, whose clock does not go back and whose call log
only grows, keeps every clause that reads none of them; the step proves the
touched ones. -/
theorem due_frame {act act' : Prop} {clock clock' : U64} {l l' : List (CallsEv Msg)} {nm : Nat}
    {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (h : ∀ c : DClause, c.holds act clock l nm row inc)
    (changed : List Part) (hrow : ∀ p, p ∉ changed → p.Same row row')
    (changedT : List TPart) (hrowT : ∀ p, p ∉ changedT → p.Same row row')
    (kept : List DObs) (hlog : ∀ o ∈ kept, o.Kept inc inc')
    (ha : act' → act) (hc : clock.val ≤ clock'.val) (hsub : ∀ e ∈ l, e ∈ l')
    (hrest : ∀ c : DClause, c.Touched changed changedT kept = true →
      c.holds act' clock' l' nm row' inc') :
    ∀ c : DClause, c.holds act' clock' l' nm row' inc' := by
  intro c
  cases ht : c.Touched changed changedT kept with
  | true => exact hrest c ht
  | false =>
    have h1 : ∀ p ∈ c.reads, p ∉ changed := fun p hp hpc => by
      have hy : c.reads.any (fun p => decide (p ∈ changed)) = true :=
        List.any_eq_true.mpr ⟨p, hp, decide_eq_true hpc⟩
      simp [DClause.Touched, hy] at ht
    have h2 : ∀ p ∈ c.treads, p ∉ changedT := fun p hp hpc => by
      have hy : c.treads.any (fun p => decide (p ∈ changedT)) = true :=
        List.any_eq_true.mpr ⟨p, hp, decide_eq_true hpc⟩
      simp [DClause.Touched, hy] at ht
    have h3 : ∀ o ∈ c.logReads, o ∈ kept := fun o ho => Classical.byContradiction fun hn => by
      have hy : c.logReads.any (fun o => decide (o ∉ kept)) = true :=
        List.any_eq_true.mpr ⟨o, ho, decide_eq_true hn⟩
      unfold DClause.Touched at ht
      rw [hy, Bool.or_true] at ht
      exact Bool.noConfusion ht
    exact c.frame (fun p hp => hrow p (h1 p hp)) (fun p hp => hrowT p (h2 p hp))
      (fun o ho => hlog o (h3 o ho)) ha hc hsub (h c)

end

section
variable {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls} {laws : TcpStorageLaws mem}

/-- `ChangedDue` is its clauses. -/
theorem changedDue_iff {s' : Tcp M Bf Rn Rw Ow Ls} {cs' : Nat → List (Inc Msg)}
    {l' : List (CallsEv Msg)} {at_ : Usize} {row' : conn.Conn Bf Rn} {inc2 : Inc Msg} :
    ChangedDue mem laws s' cs' l' at_ row' inc2 ↔
      ∀ c : DClause, c.holds (ActiveRowInc mem laws s' cs' l' at_ row' inc2) s'.clock l'
        (slotRecordId at_ row') row' inc2 := by
  constructor
  · intro h c
    cases c
    case owed_conn_replies => exact h.owed_conn_replies
    case active_open_syn_due => exact h.active_open_syn_due
    case ack_deadline_armed => exact h.ack_deadline_armed
    case unacked_rto_armed => exact h.unacked_rto_armed
    case unacked_retransmit_armed => exact h.unacked_retransmit_armed
    case zwp_armed => exact h.zwp_armed
    case fin_queued_progress => exact h.fin_queued_progress
    case fin_queued_ready => exact h.fin_queued_ready
    case unsent_progress => exact h.unsent_progress
    case pending_reset_tracked => exact h.pending_reset_tracked
  · intro h
    exact
      { owed_conn_replies := h .owed_conn_replies, active_open_syn_due := h .active_open_syn_due,
        ack_deadline_armed := h .ack_deadline_armed, unacked_rto_armed := h .unacked_rto_armed,
        unacked_retransmit_armed := h .unacked_retransmit_armed, zwp_armed := h .zwp_armed,
        fin_queued_progress := h .fin_queued_progress, fin_queued_ready := h .fin_queued_ready,
        unsent_progress := h .unsent_progress, pending_reset_tracked := h .pending_reset_tracked }

/-- The clauses of `DueInv` for one slot before a step. -/
theorem DueInv.slotClauses {s : Tcp M Bf Rn Rw Ow Ls} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hDue : DueInv mem laws s cs l) (hslot : SlotSome mem s at_ row) :
    ∀ c : DClause, c.holds (ActiveRowInc mem laws s cs l at_ row inc) s.clock l
      (slotRecordId at_ row) row inc := by
  intro c
  cases c
  case owed_conn_replies => exact hDue.owed_conn_replies at_ row inc
  case active_open_syn_due => exact hDue.active_open_syn_due at_ row inc
  case ack_deadline_armed => exact fun idx rx => hDue.ack_deadline_armed at_ row inc idx rx
  case unacked_rto_armed => exact fun t0 => hDue.unacked_rto_armed at_ row inc t0
  case unacked_retransmit_armed => exact hDue.unacked_retransmit_armed at_ row inc
  case zwp_armed => exact fun b => hDue.zwp_armed at_ row inc b
  case fin_queued_progress => exact hDue.fin_queued_progress at_ row inc
  case fin_queued_ready => exact hDue.fin_queued_ready at_ row inc
  case unsent_progress => exact hDue.unsent_progress at_ row inc
  case pending_reset_tracked => exact hDue.pending_reset_tracked at_ row hslot

end

end TcpLayerTopFrameHostDue

/-- After `refine notBefore_frame ... ?_`: one goal per touched clause, the
others closed by evaluation. -/
macro "nb_rest" : tactic =>
  `(tactic| (intro c hc; cases c <;>
    first
    | exact absurd hc (by decide)
    | (clear hc; dsimp only [TcpLayerTopFrameHostDue.NBClause.holds])))

/-- After `refine due_frame ... ?_`: one goal per touched clause, the others
closed by evaluation. -/
macro "due_rest" : tactic =>
  `(tactic| (intro c hc; cases c <;>
    first
    | exact absurd hc (by decide)
    | (clear hc; dsimp only [TcpLayerTopFrameHostDue.DClause.holds])))

#print axioms TcpLayerTopFrameHostDue.NBClause.frame
#print axioms TcpLayerTopFrameHostDue.notBefore_frame
#print axioms TcpLayerTopFrameHostDue.changedNotBefore_iff
#print axioms TcpLayerTopFrameHostDue.NotBeforeInv.slotClauses
#print axioms TcpLayerTopFrameHostDue.DClause.frame
#print axioms TcpLayerTopFrameHostDue.due_frame
#print axioms TcpLayerTopFrameHostDue.changedDue_iff
#print axioms TcpLayerTopFrameHostDue.DueInv.slotClauses
