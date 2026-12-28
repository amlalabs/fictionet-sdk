import TcpLayer.Lemmas.Timers.Tick.Row.IdleDueTrueRfc.Spec
import TcpLayer.Lemmas.Timers.Tick.Row.PutOffEnd
import TcpLayer.Lemmas.Timers.Tick.Row.TimeoutAhead
import TcpLayer.Lemmas.Timers.Tick.Row.TimeoutPassed

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersCloseRfc (TimerCloseKind TimerCloseCond)
open TcpLayerTopTimersUserTimeout (userTimeoutExpiredAt_eq_false_of_none_timeout
  userTimeoutExpiredAt_eq_false_of_none_waiting userTimeoutExpiredAt_eq_false_of_probes_answered
  userTimeoutExpiredAt_eq_false_of_half_open_zero userTimeoutExpiredAt_eq_false_of_lt)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersTickRow

/-- While the row's user timeout is ahead the log's has not run out. -/
theorem userTimeoutExpiredAt_eq_false_of_not_reached {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg} {now : U64}
    (matched : RowMatchesInc deviceMtu lwB lwE l nm row inc) (four : HasFourTuple row.state)
    (open_ : row.state ≠ .TimeWait) (timeout : TimeoutAhead row now) (waits : WaitsAgree row inc)
    (relistens_ : TcpEffect.halfOpenPassive row = true → relistens inc.agreed inc.proto = true)
    (until_ : TcpEffect.halfOpenPassive row = true → row.retrans.retransmissions ≠ 0#u8 →
      TcpEffect.resendLeft row = false →
      now.val < (TcpEffect.undeliveredSince row).val + row.user_timeout_ms.val ∨
        (TcpEffect.resendUntil row).val ≤ now.val ∧ (TcpEffect.resendUntil row).val < seq.FAR.val) :
    userTimeoutExpiredAt inc.agreed (entries inc.log) now.val = false := by
  have probes := timeout.probes matched four open_
  have settings := matched.settings_sync.2.2.2.1
  by_cases set_ : row.user_timeout_ms = seq.FAR
  · exact userTimeoutExpiredAt_eq_false_of_none_timeout _ _ _ (settings.trans (ite_eq_left set_))
  by_cases segment : SegmentWaits row
  swap
  · exact userTimeoutExpiredAt_eq_false_of_none_waiting _ _ _ (waits.idle segment) probes
  obtain ⟨position, since, -⟩ := waits.waiting segment
  by_cases answered : probesAnswered inc.agreed inc.proto = true
  · exact userTimeoutExpiredAt_eq_false_of_probes_answered _ _ _ answered probes
  by_cases first : TcpEffect.halfOpenPassive row = true ∧ row.retrans.retransmissions = 0#u8
  · exact userTimeoutExpiredAt_eq_false_of_half_open_zero _ _ _ _ position (relistens_ first.1)
      ((waits.counted segment).mp first.2) probes
  have ahead := timeout.since four open_ set_
    (fun zero => answered (((matched.alive_sync four).2.2.1 open_).mp ⟨zero.1, (TcpEffect.resendAnswered_iff.mp zero.2).1⟩))
    (undelivered_iff_waits.mpr (.inl segment)) first fun half => until_ half fun none_ => first ⟨half, none_⟩
  refine userTimeoutExpiredAt_eq_false_of_lt _ _ _ _ _ (settings.trans (ite_eq_right set_)) position (fun f runs => ?_) probes
  rcases since with some_ | ⟨-, none_⟩
  · cases some_.symm.trans runs
    exact ahead
  · cases none_.symm.trans runs

/-- When `idle_due` closes a row at its user timeout, `CloseOk` and `TimerCloseCond` hold: `.idleUserTimeout` while the
row waits for the peer, else `.idleKeepAlive`. -/
theorem idle_due_true_rfc {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg} {now : U64}
    (matched : RowMatchesInc deviceMtu lwB lwE l nm row inc) (on : row.idle = .On)
    (reached : row.user_timeout_at.val ≤ now.val) (finite : row.user_timeout_at.val < seq.FAR.val)
    (exact_ : row.user_timeout_at.val = userTimeoutDeadline row)
    (set_ : row.user_timeout_ms ≠ seq.FAR) (positive : 1 ≤ row.user_timeout_ms.val)
    (four : HasFourTuple row.state) (open_ : row.state ≠ .TimeWait)
    (synUnanswered : row.send.una = row.send.iss → probesAnswered inc.agreed inc.proto = false)
    (syn : TcpEffect.halfOpenPassive row = true → row.send.una = row.send.iss)
    (relistens_ : relistens inc.agreed inc.proto = true → TcpEffect.halfOpenPassive row = true)
    (waits : WaitsAgree row inc) (issUna : row.send.iss.val ≤ row.send.una.val) :
    CloseOk inc.agreed inc.proto now.val .timeout ∧
    TimerCloseCond tcpEndpointConfig inc.agreed (entries inc.log) now.val
      (if TcpEffect.undelivered row = true then TimerCloseKind.idleUserTimeout else TimerCloseKind.idleKeepAlive) := by
  have notTw : timeWait inc.agreed inc.proto = false := by
    rw [(matched.state_sync four).1]
    cases state : row.state <;> simp_all
  refine ⟨notTw, ?_⟩
  have unanswered : ¬ (row.send.window = 0#u64 ∧ TcpEffect.resendAnswered row = true ∧ row.send.una ≠ row.send.iss) := by
    rintro ⟨closed, answered, past⟩
    rw [exact_, userTimeoutDeadline_of_hasFourTuple row four open_, ite_eq_right set_,
      ite_eq_left ⟨closed, answered, by simpa using past⟩] at finite
    exact Nat.lt_irrefl _ finite
  by_cases waiting : TcpEffect.undelivered row = true
  · rw [ite_eq_left waiting]
    have deadline := exact_.trans (userTimeoutDeadline_of_undelivered four open_ set_ unanswered syn waiting)
    have resent : ¬ (TcpEffect.halfOpenPassive row = true ∧ row.retrans.retransmissions = 0#u8) := by
      rintro ⟨half, none_⟩
      rw [ite_eq_left half, ite_eq_left none_] at deadline
      exact finite.ne deadline
    refine userTimeout_passed matched four open_ waits issUna set_ positive unanswered synUnanswered relistens_ resent
      waiting ?_
    split_ifs at deadline <;> omega
  · rw [ite_eq_right waiting]
    have deadline := exact_.trans (userTimeoutDeadline_of_hasFourTuple row four open_)
    rw [ite_eq_right set_, ite_eq_right (fun answered => unanswered ⟨answered.1, answered.2.1, by simpa using answered.2.2⟩),
      ite_eq_right waiting] at deadline
    split at deadline
    swap
    · exact absurd deadline finite.ne
    next keeps =>
    obtain ⟨keepAlive, two, unprobing⟩ := keeps
    have alive := matched.alive_sync four
    refine ⟨waits.idle fun segment => waiting (undelivered_iff_waits.mpr (.inl segment)),
      (waits.window open_).trans unprobing, ?_, le_trans two alive.1, fun last sent => ?_⟩
    · rw [matched.settings_sync.2.2.2.2.1]
      exact bne_iff_ne.mpr keepAlive
    · have from_ := (alive.2.1 on).2.2 last sent
      have rto := (matched.rto_sync four).1
      have over : min (row.incarnation.keep_alive_from.val +
          TcpEffect.fullMs (min row.incarnation.rtt.rto.val seq.FAR.val)) seq.FAR.val ≤ row.user_timeout_at.val :=
        (le_max_right _ _).trans deadline.ge
      have passed := fullMs_reached (over.trans reached) (over.trans_lt finite)
      change last ≤ row.incarnation.keep_alive_from.val at from_
      have now_ : last + row.incarnation.rtt.rto.val ≤ now.val := by omega
      have : ((last : Rat) + (row.incarnation.rtt.rto.val : Rat)) ≤ (now.val : Rat) := by exact_mod_cast now_
      change _ ≤ (row.incarnation.rtt.rto.val : Rat) at rto
      linarith

/-- When `KeepAliveAbortDue row now` closes the row, the RFC predicates needed by
`AbortCloseOk` (7th disjunct), `ValidTraceUntimed`, and `UserTimeoutOk` hold on
`entries inc.log`. -/
theorem keep_alive_abort_due_true_rfc {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (now : U64)
    (hrm : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (hka_due : KeepAliveAbortDue row now)
    (hidle_on : row.incarnation.idle = conn.Idle.On)
    (hka_eq : row.incarnation.keep_alive_at.val = keepAliveDeadline row)
    (helig : TcpEffect.KeepAliveEligible row.incarnation.state)
    (hft : HasFourTuple row.incarnation.state)
    (hntw : row.incarnation.state ≠ conn.State.TimeWait)
    (hms : row.settings.keep_alive_ms ≠ seq.FAR)
    (hmax : row.incarnation.send.max = row.incarnation.send.una)
    (howed : row.incarnation.keep_alive_owed = conn.KeepAlive.No)
    (hiss : row.incarnation.send.iss.val ≤ row.incarnation.send.una.val)
    (huna : row.incarnation.send.una.val ≤ row.incarnation.send.max.val)
    (hdiff : row.incarnation.send.max.val - row.incarnation.send.una.val ≤ 1073741826)
    (hprobes_min : 2 ≤ row.settings.keep_alive_probes.val)
    (hrto_far : row.incarnation.rtt.rto.val ≤ seq.FAR.val) :
    let q := entries inc.log
    earliestOutstanding inc.agreed (proj q) = none ∧
    (keepAliveNow tcpEndpointConfig q).1 = true ∧
    userTimeoutNow q = none ∧
    2 ≤ keepAlivesUnanswered inc.agreed q ∧
    (∀ tk, lastKeepAliveTime inc.agreed q = some tk →
      (tk : Rat) + (rtoAfter tcpEndpointConfig.rto inc.agreed q).rto ≤ (now.val : Rat)) ∧
    abortMayRst inc.agreed (proj q) = true ∧
    lastAck inc.agreed (proj q) = false ∧
    timeWait inc.agreed (proj q) = false ∧
    userTimeoutExpiredAt inc.agreed q now.val = false := by
  intro q
  have heo : earliestOutstanding inc.agreed (proj q) = none := by
    have h0 := earliestOutstanding_of_row hrm hft hiss huna hdiff
    have hnlt : ¬ row.incarnation.send.una.val < row.incarnation.send.max.val := by rw [hmax]; exact Nat.lt_irrefl _
    simp only [hnlt, ↓reduceIte] at h0
    exact h0
  have hka_on : (keepAliveNow tcpEndpointConfig q).1 = true := by
    rw [hrm.settings_sync.2.2.2.2.1]
    exact bne_iff_ne.mpr hms
  have hut_none : userTimeoutNow q = none := by
    rw [hrm.settings_sync.2.2.2.1]
    simp [conn.Conn.user_timeout_ms, hka_due.2.2.1]
  have hprobes : 2 ≤ keepAlivesUnanswered inc.agreed q := by
    have h1 := (hrm.alive_sync hft).1
    have h2 := hka_due.2.2.2
    change row.settings.keep_alive_probes.val ≤ row.incarnation.probes_unanswered.val at h2
    change row.incarnation.probes_unanswered.val ≤ keepAlivesUnanswered inc.agreed q at h1
    omega
  have hrto_elapsed : ∀ tk, lastKeepAliveTime inc.agreed q = some tk →
      (tk : Rat) + (rtoAfter tcpEndpointConfig.rto inc.agreed q).rto ≤ (now.val : Rat) := by
    intro tk htk
    have htk_eq := ((hrm.alive_sync hft).2.2.2.1 hntw) tk htk
    have htk_le : tk ≤ row.incarnation.keep_alive_from.val :=
      ((hrm.alive_sync hft).2.1 hidle_on).2.2 tk htk
    have hrto_le : (rtoAfter tcpEndpointConfig.rto inc.agreed q).rto ≤
        (row.incarnation.rtt.rto.val : Rat) := (hrm.rto_sync hft).1
    have hpu_pos : 0 < row.incarnation.probes_unanswered.val := by
      have h2 := hka_due.2.2.2; omega
    have hdl_eq := keepAliveDeadline_of_eligible row
      (by rcases helig with h | h | h <;> simp [h]) hms hmax howed
      (Bool.eq_false_iff.mpr fun probing =>
        hka_due.2.1.ne (hka_eq.trans (keepAliveDeadline_of_probing probing)))
    have hlka_ne : row.incarnation.last_keep_alive ≠ seq.FAR := by
      intro heq
      have hfar_le : seq.FAR.val ≤ row.incarnation.keep_alive_from.val := by
        rw [← heq, htk_eq]; exact htk_le
      simp only [hdl_eq, heq, ↓reduceIte, hpu_pos] at hka_eq
      have hlt := hka_due.2.1
      rw [hka_eq] at hlt
      exact absurd ((Nat.le_add_right _ _).trans_lt (fullMs_reached le_rfl (max_lt_iff.mp hlt).2).2)
        (Nat.not_lt.mpr hfar_le)
    have hby_rto : min (row.incarnation.last_keep_alive.val + TcpEffect.fullMs (min row.incarnation.rtt.rto.val seq.FAR.val))
        seq.FAR.val ≤ row.incarnation.keep_alive_at.val := by
      simp only [hdl_eq, hlka_ne, ↓reduceIte] at hka_eq
      rw [hka_eq]
      exact le_max_right _ _
    rw [Nat.min_eq_left hrto_far] at hby_rto
    have hlt := hka_due.2.1
    have hle := hka_due.1
    have hsum_le : tk + row.incarnation.rtt.rto.val ≤ now.val := by
      rw [← htk_eq]
      exact (fullMs_reached (hby_rto.trans hle) (hby_rto.trans_lt hlt)).1
    have hnat_rat : ((tk : Rat) + (row.incarnation.rtt.rto.val : Rat)) ≤ (now.val : Rat) := by
      exact_mod_cast hsum_le
    linarith
  have hcl : closing inc.agreed inc.proto = false := by
    have h1 := (hrm.state_sync hft).2.1
    rcases helig with h | h | h <;> simpa [conn.Conn.state, h] using h1.symm
  have hla0 : lastAck inc.agreed inc.proto = false := by
    have h1 := (hrm.state_sync hft).2.2.1
    rcases helig with h | h | h <;> simpa [conn.Conn.state, h] using h1.symm
  have htw0 : timeWait inc.agreed inc.proto = false := by
    have h1 := (hrm.state_sync hft).1
    rcases helig with h | h | h <;> simpa [conn.Conn.state, h] using h1.symm
  have hsync0 : synced inc.agreed inc.proto = true := by
    have hph := hrm.phase_eq
    have hrp : rowPhase row = .synchronized := by
      rcases helig with h | h | h <;> simp [rowPhase, h]
    unfold synced
    rw [hph, hrp]
  have habMay : abortMayRst inc.agreed (proj q) = true := by
    unfold abortMayRst
    change (synced inc.agreed inc.proto && !closing inc.agreed inc.proto && !lastAck inc.agreed inc.proto &&
      !timeWait inc.agreed inc.proto) = true
    simp [hsync0, hcl, hla0, htw0]
  have hut_false : userTimeoutExpiredAt inc.agreed q now.val = false := by
    exact userTimeoutExpiredAt_eq_false_of_none_timeout inc.agreed q now.val hut_none
  exact ⟨heo, hka_on, hut_none, hprobes, hrto_elapsed, habMay, hla0, htw0, hut_false⟩

theorem not_keepAliveAbortDue_of_ut_ne_far {B E : Type} {row : conn.Conn B E} {now : U64}
    (hne : row.settings.user_timeout_ms ≠ seq.FAR) : ¬ KeepAliveAbortDue row now :=
  fun h => hne h.2.2.1

theorem not_keepAliveAbortDue_of_not_eligible {B E : Type} {row : conn.Conn B E} {now : U64}
    (hnot : ¬ TcpEffect.KeepAliveEligible row.incarnation.state)
    (hidle_exact :
      row.incarnation.timers.idle.val = min row.incarnation.keep_alive_at.val row.incarnation.user_timeout_at.val ∧
      (row.incarnation.idle = conn.Idle.Off →
        row.incarnation.keep_alive_at = seq.FAR ∧ row.incarnation.user_timeout_at = seq.FAR) ∧
      (row.incarnation.idle = conn.Idle.On →
        row.incarnation.keep_alive_at.val = keepAliveDeadline row ∧
        row.incarnation.user_timeout_at.val = userTimeoutDeadline row)) :
    ¬ KeepAliveAbortDue row now :=
  fun h => hnot (keepAliveAbortRow_info row now h hidle_exact).2.2.1

theorem not_keepAliveAbortDue_of_slot_not_eligible
    {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {slot : Usize} {row : conn.Conn Bf Rn} {now : U64}
    (hNB : NotBeforeInv deviceMtu mem laws s cs l) (hslot : SlotSome mem s slot row)
    (hnot : ¬ TcpEffect.KeepAliveEligible row.incarnation.state) :
    ¬ KeepAliveAbortDue row now := by
  obtain ⟨hmin, _, hoff, hon, _⟩ := hNB.idle_deadlines_exact slot row hslot
  exact not_keepAliveAbortDue_of_not_eligible hnot
    ⟨hmin, fun h => ⟨(hoff h).1, (hoff h).2.1⟩, hon⟩

theorem not_keepAliveAbortDue_of_una_lt_max {B E : Type} {row : conn.Conn B E} {now : U64}
    (hlt : row.incarnation.send.una.val < row.incarnation.send.max.val)
    (hidle_exact :
      row.incarnation.timers.idle.val = min row.incarnation.keep_alive_at.val row.incarnation.user_timeout_at.val ∧
      (row.incarnation.idle = conn.Idle.Off →
        row.incarnation.keep_alive_at = seq.FAR ∧ row.incarnation.user_timeout_at = seq.FAR) ∧
      (row.incarnation.idle = conn.Idle.On →
        row.incarnation.keep_alive_at.val = keepAliveDeadline row ∧
        row.incarnation.user_timeout_at.val = userTimeoutDeadline row)) :
    ¬ KeepAliveAbortDue row now := by
  intro h
  have hmax := (keepAliveAbortRow_info row now h hidle_exact).2.2.2.2.2.2.1
  rw [hmax] at hlt
  exact absurd hlt (lt_irrefl _)

#print axioms keep_alive_abort_due_true_rfc
end TcpLayerTopTimersTickRow
