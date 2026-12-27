import RfcFormTcpHeldSettings
import TcpLayer.Lemmas.Late.Resend
import TcpLayer.Lemmas.Row.SynUnacked.FirstSynAckOwed
import TcpLayer.Lemmas.Close.NoWireCloseEntries
import TcpLayer.Lemmas.Late.RowReading
import TcpLayer.Lemmas.Late.UserTimeoutAhead
import TcpLayer.Lemmas.NothingLeft.OpenRow
import TcpLayer.Lemmas.Frame.SendsCovered
import TcpLayer.Lemmas.Handshake.SynRecv.Relistens
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Timers.Tick.RecordInputs
import TcpLayer.Lemmas.Timers.Tick.Row.IdleDueTrueRfc
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Effect.Alive.EndHalfOpen
import TcpLayer.Effect.Alive.ResendUntil

/-! # After a `prepare` that has no segment, no open connection is past its user timeout

`user_timeout_row`: of a row, in the invariant's own reading, at any time before the row's deadline. The timeout of a listener's half-open connection
waits for a resend of its SYN,ACK, and one that is due goes, or the layer below put it off, or the limit R2 has
passed (`DueInv.resend_kept`); or the host ended it (`TcpEffect.halfOpenOver`). `unexpired_in_readings` carries it to
every reading of the log, and `user_timeout_not_over` is the case of a `prepare`. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpLayerTopRowsInvPlus

set_option autoImplicit false

namespace TcpLayerLetGo

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s s' : Tcp M Bf Rn Rw Ow} {l l' : List (CallsEv Msg)} {h h' : List LayerEv}
  {own cs : Nat → List (Inc Msg)}

/-- A user timeout that has not run out by a time has not run out before it. -/
theorem unexpired_before {a : Agreed} {log : List (Entry Msg)} {t u : Nat}
    (runs : userTimeoutExpiredAt a log u = false) (le : t ≤ u) : userTimeoutExpiredAt a log t = false := by
  by_contra over
  rw [Bool.not_eq_false] at over
  refine absurd runs (Bool.not_eq_false _ ▸ ?_)
  unfold userTimeoutExpiredAt at over ⊢
  grind

/-- The user timeout of a row has not run out by `t` in the reading that matches the row, when the row's own
deadline is later and a resend that is due waits for nothing but R2, or the half-open connection is not over. -/
theorem user_timeout_row (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) {t : U64}
    (clock : s.clock.val ≤ t.val) (near : t.val < seq.FAR.val)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) own (tcpCookieTags cookieKey))
    (rows : RowsInvPlus mem laws config key cookieKey deviceMtu s own l)
    (notBefore : NotBeforeInv deviceMtu mem laws s own l) (due : DueInv deviceMtu mem laws s own l)
    {at_ : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (active : ActiveRowInc deviceMtu mem laws s own l at_ row inc) (four : HasFourTuple row.state)
    (ahead : row.incarnation.user_timeout_at.val < seq.FAR.val → t.val < row.incarnation.user_timeout_at.val)
    (goes : TcpEffect.halfOpenOver row t = true → row.state = .SynReceived → row.send.next = row.send.iss → row.owes = true →
      (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 → False) :
    userTimeoutExpiredAt inc.agreed (entries inc.log) t.val = false := by
  have matched := active.2.2.2
  have wf := (rows.1.slot_wf at_ row active.1).connected four
  have recovery := rows.recovery active.1 active.2.2.1
  have slot := TcpLayerTopTimersTickSlot.slotInv_of_invs rel.clock_inv rel.host_queue rows.1 notBefore due active.1
  have waits := TcpLayerTopTimersTickRecordInputs.waitsAgree_of_rowsInvPlus reads rows active.1 four active.2.2.1
  by_cases waiting : TcpEffect.undelivered row = true
  case neg =>
    exact TcpLayerTopTimersUserTimeout.userTimeoutExpiredAt_eq_false_of_none_waiting _ _ _
      (waits.idle (Bool.eq_false_iff.mpr waiting))
  refine TcpLayerTopTimersTickRow.userTimeoutExpiredAt_eq_false_of_not_reached t
    matched four (fun closing => ?_) slot.slot_wf.idle_off_iff
    (fun on => (slot.idle_deadlines_exact.2.2.2.1 on).2)
    (fun reached => Nat.not_le_of_lt (ahead reached.2) reached.1)
    (fun atFar => absurd (congrArg UScalar.val atFar) near.ne) (fun half => ?_) (fun half => ?_) waits
    fun half some_ gone => ?_
  · rcases TcpEffect.undelivered_iff.mp waiting with sent | put
    · exact Nat.ne_of_lt sent (congrArg UScalar.val (matched.tw_una_max closing))
    · exact nomatch ((recovery.deferred_origin four).non_live_no_handoff (.inr (.inr closing))).symm.trans put
  · exact (rows.1.syn_una_iss_sync at_ row active.1 four).1 (.inr ((TcpEffect.halfOpenPassive_iff row).mp half).1)
  · obtain ⟨state, back⟩ := (TcpEffect.halfOpenPassive_iff row).mp half
    exact relistens_of_passive_row matched state
      (rel.no_wire_close_entries reads matched (List.mem_of_getLast? active.2.2.1)) back
  · refine or_iff_not_imp_left.mpr fun passed => ?_
    obtain ⟨state, -⟩ := (TcpEffect.halfOpenPassive_iff row).mp half
    have una : row.send.una = row.send.iss := (rows.1.syn_una_iss_sync at_ row active.1 four).1 (.inr state)
    rw [TcpEffect.undeliveredSince_of_syn una] at passed
    have over := (TcpEffect.halfOpenOver_iff row t).mpr ⟨half, fun never => passed (by rw [never]; omega), some_, waiting, by omega⟩
    obtain ⟨late, stays⟩ := TcpEffect.resendLeft_eq_false_iff.mp gone
    have next : row.send.next = row.send.iss := by
      have := wf.una_le_next
      change row.incarnation.send.una.val ≤ row.incarnation.send.next.val at this
      rw [← una]
      exact UScalar.eq_of_val_eq (by change row.incarnation.send.next.val = row.incarnation.send.una.val; omega)
    have owed : RowReadyOrDeferred row ∨ TcpLayerTopStreamResendGate.R2Blocked row s.clock := by
      by_cases out : row.send.iss.val < row.send.max.val
      · exact (due.resend_kept at_ row inc active).synAck state una next out
      have unsent : row.send.iss.val = row.send.max.val :=
        Nat.le_antisymm (wf.iss_le_una.trans (wf.una_le_next.trans wf.next_le_max)) (Nat.le_of_not_lt out)
      obtain ⟨_, _, _, trace⟩ := (reads.1 _ matched.in_names).2.2.2.2.2.2.2.2 inc (List.mem_of_getLast? active.2.2.1)
      have debt := TcpLayerTopRowSynUnacked.first_synAck_owed trace.events_ok matched.not_ended
        matched.not_awaiting_rst matched.not_pending_abort
        (matched.phase_eq.trans (by simp [rowPhase, state])) (List.any_eq_false.mpr fun _ sent => nomatch
          (matched.unsent_syn_no_syns four unsent.symm).1 ▸ sent)
      exact .inl ((due.owed_conn_replies at_ row inc active (List.ne_nil_of_mem debt)).resolve_right
        fun held => out held.2.2.2.2.1)
    rcases owed with (owes | deferred) | blocked
    · exact (goes over state next owes stays).elim
    · exact absurd stays deferred
    · obtain ⟨-, -, -, elapsed, past⟩ := blocked
      have until_ := TcpEffect.resendUntil_le_r2 past
      have r2 : row.incarnation.retrans.r2_syn_ms = conn.r2SynMs := rows.1.retrans_limits_wf at_ row active.1
      have same : row.incarnation.send.una = row.incarnation.send.iss := una
      simp only [same, decide_true, Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false, ite_true, r2]
        at elapsed until_
      change conn.r2SynMs.val ≤ _ at elapsed
      change _ ≤ _ + conn.r2SynMs.val at until_
      have := conn.r2SynMs_val
      omega

/-- What holds of the user timeout of every row in the invariant's own reading holds in every reading of the
log that has the window scale the host took from the peer's SYN, the first where the option is there twice. -/
theorem unexpired_in_readings (after : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey))
    {nm : Nat} (named : nm ∈ names (toHostLog l)) {inc : Inc Msg} (member : inc ∈ cs nm)
    (live : ended inc.proto = false) {option : List Nat → Nat} (first : ∀ v vs, option (v :: vs) = v)
    (took : TookScale option inc.agreed inc.proto) {t : Nat}
    (every : ∀ own, HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
        (toHostLog l) own (tcpCookieTags cookieKey) →
      RowsInvPlus mem laws config key cookieKey deviceMtu s own l →
      NotBeforeInv deviceMtu mem laws s own l → DueInv deviceMtu mem laws s own l →
      ∀ at_ row inc₀, ActiveRowInc deviceMtu mem laws s own l at_ row inc₀ → HasFourTuple row.state →
        slotRecordId at_ row = nm → userTimeoutExpiredAt inc₀.agreed (entries inc₀.log) t = false) :
    userTimeoutExpiredAt inc.agreed (entries inc.log) t = false := by
  by_contra expired
  have rel := after.toRel
  obtain ⟨own, reads₀, rows, notBefore, due⟩ := after.witness
  obtain ⟨y, waits⟩ := Option.ne_none_iff_exists'.mp fun none_ => expired
    (TcpLayerTopTimersUserTimeout.userTimeoutExpiredAt_eq_false_of_none_waiting _ _ t none_)
  have holds := TcpLayerLate.holds_of_waits rel reads₀ rows.1 reads named member live waits
  have last := TcpLayerTopTimersFinished.getLast?_of_not_ended (reads.1 nm named).2.1 member live
  obtain ⟨at_, row, inc₀, active, rfl, four, holds₀, front₁, front₂, tail, log₁, log₂, -, -, along⟩ :=
    TcpLayerLate.row_log_alike rel reads₀ rows.1 reads named member live holds first took
  have whole := along tail.length
  rw [List.take_length, ← log₁, ← log₂] at whole
  have settings : userTimeoutNow (entries inc₀.log) = userTimeoutNow (entries inc.log) := by
    unfold userTimeoutNow
    rw [← Uniq.read_settings _ inc₀.log, ← Uniq.read_settings _ inc.log,
      Uniq.settings_of_held (reads₀.1 _ named) (rel.opened.first _) (Uniq.passiveFirst_of_hostRules reads₀.2 _)
        active.2.2.1 (.inl holds₀),
      Uniq.settings_of_held (reads.1 _ named) (rel.opened.first _) (Uniq.passiveFirst_of_hostRules reads.2 _)
        last (.inl holds)]
  rw [← whole.2.userTimeout whole.1 settings] at expired
  exact expired (every own reads₀ rows notBefore due at_ row inc₀ active four rfl)

/-- After a `prepare` that has no segment no open connection is past its user timeout. -/
theorem user_timeout_not_over (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) {now : U64}
    (run : (tcpTakes mem).LayerInst.prepare s now = ok (none, s'))
    (after : TcpTopInvPlus mem laws config key cookieKey deviceMtu s' l' h')
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l') cs (tcpCookieTags cookieKey))
    {nm : Nat} (named : nm ∈ names (toHostLog l')) {inc : Inc Msg} (member : inc ∈ cs nm)
    (live : ended inc.proto = false) {option : List Nat → Nat} (first : ∀ v vs, option (v :: vs) = v)
    (took : TookScale option inc.agreed inc.proto) :
    userTimeoutExpiredAt inc.agreed (entries inc.log) (max s.clock.val (callTime now)) = false := by
  have clock : (TcpLayerStepClock.effNow s now).val = max s.clock.val (callTime now) := by
    rw [TcpLayerStepClock.effNow_val, max_comm]
  have near : (TcpLayerStepClock.effNow s now).val < seq.FAR.val := by
    have := rel.clock_inv.clock_lt_far
    have := seq.FAR_val
    have := U64.max_eq
    rw [clock]
    unfold callTime
    omega
  obtain ⟨_, -, before, -⟩ := rel.witness
  obtain ⟨count, counted, -⟩ := before.count_ok
  obtain ⟨-, -, -, none_⟩ := TcpLayerTopTimersProgress.choose_len_facts mem laws.rows s s' now none count
    counted rel.clock_inv.clock_lt_far (TcpLayerTopTimersProgress.prepare_none_inv mem laws.rows s s' now
      count counted rel.clock_inv.clock_lt_far run)
  have upTo := (none_ rfl).1
  rw [← clock]
  refine unexpired_in_readings after reads named member live first took
    fun own reads₀ rows notBefore due at_ row inc₀ active four _ =>
      user_timeout_row after.toRel (by omega) near reads₀ rows notBefore due active four
        (fun armed => by have := user_timeout_ahead rel run after.toRel active.1 armed; omega)
        fun _ _ _ owes stays => ?_
  obtain ⟨quiet, -⟩ := TcpLayerTopTimersQuiet.prepare_none_quiet mem now rel run at_ row active.1
    fun deferred => deferred.2 stays
  rcases quiet with idle | ⟨-, closed, -⟩
  · rw [idle] at owes; cases owes
  · exact absurd closed active.2.1

end TcpLayerLetGo
