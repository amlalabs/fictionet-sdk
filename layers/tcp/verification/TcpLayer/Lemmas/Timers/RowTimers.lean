import TcpLayer.Effect.Alive.PutOff
import TcpLayer.Effect.Conn.Unblocked
import TcpLayer.Effect.Output.StartWait
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Row.IdleDueTrueRfc.Spec

/-! # What the invariant says of one row's idle timers, and what keeps it

`RowTimers` is the part of `NotBeforeInv` about one row's keep-alive and
user timeout deadlines, idle timer and wake time.

* `RowTimers.putOff`: marking the row's segment as put off by the layer
  below, or taking the mark off, with `owes` set beside it, keeps it (`TcpEffect.putOff`).
* `RowTimers.firstArm`: arming the retransmission timer of a row with nothing
  outstanding keeps it.
* `RowTimers.waited`: starting the persist timer keeps it.
* `putOff_idle_marked`, `putOff_idle_clear`: marking a row again, and taking
  the mark off, bring no idle timer forward. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickRow

set_option autoImplicit false

namespace TcpLayerRowTimers

variable {B E : Type}

/-- The clauses of `NotBeforeInv` about one row's idle timers. -/
structure RowTimers (row : conn.Conn B E) : Prop where
  user_timeout_valid : row.user_timeout_at ≠ seq.FAR →
    row.user_timeout_ms ≠ seq.FAR ∧
    HasFourTuple row.state ∧
    (TcpEffect.undelivered row = true ∨
     (row.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ row.probes_unanswered.val))
  idle_positive_and_eligible : row.timers.idle ≠ seq.FAR →
    IdleEligibleOrUserTimeoutActive row ∧
    ∃ t_arm, t_arm ≤ row.now.val ∧ t_arm < row.timers.idle.val
  idle_deadlines_exact :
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
  timers_wake_eq : row.timers.wake.val =
    min row.timers.retransmit.val
      (min row.timers.ack.val
        (min row.timers.time_wait.val
          (min row.timers.persist.val row.timers.idle.val)))

/-- What `slot_wf` says of the settings and clocks the deadlines read. -/
structure TimerInputs (row : conn.Conn B E) : Prop where
  keep_alive_ms : row.settings.keep_alive_ms = seq.FAR ∨
    (1 ≤ row.settings.keep_alive_ms.val ∧ row.settings.keep_alive_ms.val ≤ seq.FAR.val / 4)
  user_timeout_ms : row.settings.user_timeout_ms = seq.FAR ∨
    (1 ≤ row.settings.user_timeout_ms.val ∧ row.settings.user_timeout_ms.val ≤ seq.FAR.val / 4)
  clocks : HasFourTuple row.incarnation.state →
    row.incarnation.send.iss.val ≤ row.incarnation.send.una.val ∧
    row.incarnation.keep_alive_from.val ≤ row.now.val ∧
    row.incarnation.retrans.retry_since.val ≤ row.now.val ∧
    row.incarnation.last_heard.val ≤ row.now.val ∧
    1000 ≤ row.incarnation.rtt.rto.val

/-- `slot_wf` gives them. -/
theorem TimerInputs.of_slot {deviceMtu : Aeneas.Std.U32} {M Rw Ow : Type} {mem : memory.Memory M B E Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {s : Tcp M B E Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)}
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l) {i : Usize} {row : conn.Conn B E}
    (slot : SlotSome mem s i row) : TimerInputs row := by
  have wf := rows.slot_wf i row slot
  exact ⟨wf.keep_alive_ms_ok, wf.user_timeout_ms_ok, fun four =>
    let c := wf.connected four
    ⟨c.iss_le_una, c.keep_alive_from, c.retrans.retry_since, c.last_heard, c.rto_min⟩⟩

/-- The invariant gives `RowTimers` of every row held. -/
theorem RowTimers.of_inv {deviceMtu : Aeneas.Std.U32} {M Rw Ow : Type} {mem : memory.Memory M B E Rw Ow}
    {laws : TcpStorageLaws mem} {s : Tcp M B E Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)}
    (inv : NotBeforeInv deviceMtu mem laws s cs l) {i : Usize} {row : conn.Conn B E}
    (slot : SlotSome mem s i row) : RowTimers row :=
  ⟨inv.user_timeout_valid i row slot, inv.idle_positive_and_eligible i row slot,
    inv.idle_deadlines_exact i row slot, inv.timers_wake_eq i row slot⟩

/-- The idle timer of a row that watches for idling is the earlier of its two deadlines. -/
theorem RowTimers.idle_eq {row : conn.Conn B E} (h : RowTimers row) (on : row.incarnation.idle = .On) :
    row.incarnation.timers.idle.val = min (keepAliveDeadline row) (userTimeoutDeadline row) := by
  have exact_ := h.idle_deadlines_exact.2.2.2.1 on
  exact h.idle_deadlines_exact.1.trans (congrArg₂ min exact_.1 exact_.2)

/-- The mark is read by a listener's half-open connection alone. -/
theorem userTimeoutDeadline_marked (waits : Bool) {row : conn.Conn B E}
    (h : TcpEffect.halfOpenPassive row = false) :
    userTimeoutDeadline (TcpEffect.marked waits row) = userTimeoutDeadline row := by
  have h' : TcpEffect.halfOpenPassive (TcpEffect.marked waits row) = false := h
  unfold userTimeoutDeadline
  rw [h, h']
  rfl

/-- The deadlines a row's timers hold, exact and settled, stay so under `put_off`. -/
theorem putOff_exact (waits : Bool) {row : conn.Conn B E}
    (iss : HasFourTuple row.incarnation.state → row.incarnation.send.iss.val ≤ row.incarnation.send.una.val)
    (h : row.incarnation.timers.idle.val = min row.incarnation.keep_alive_at.val row.incarnation.user_timeout_at.val ∧
      (row.incarnation.idle = .Off →
        row.incarnation.keep_alive_at = seq.FAR ∧ row.incarnation.user_timeout_at = seq.FAR) ∧
      (row.incarnation.idle = .On →
        row.incarnation.keep_alive_at.val = keepAliveDeadline row ∧
        row.incarnation.user_timeout_at.val = userTimeoutDeadline row)) :
    let after := TcpEffect.putOff waits row
    after.incarnation.timers.idle.val =
        min after.incarnation.keep_alive_at.val after.incarnation.user_timeout_at.val ∧
      (after.incarnation.idle = .Off →
        after.incarnation.keep_alive_at = seq.FAR ∧ after.incarnation.user_timeout_at = seq.FAR) ∧
      (after.incarnation.idle = .On →
        after.incarnation.keep_alive_at.val = keepAliveDeadline after ∧
        after.incarnation.user_timeout_at.val = userTimeoutDeadline after) := by
  dsimp only
  by_cases rearmed : TcpEffect.rearms row = true
  · rw [TcpEffect.putOff_armed waits rearmed]
    refine ⟨TcpEffect.lesser_val _ _, fun off => ?_, fun _ =>
      ⟨keepAliveAt_val_eq (TcpEffect.marked waits row), userTimeoutAt_val_eq (TcpEffect.marked waits row) iss⟩⟩
    have off' : row.incarnation.idle = .Off := off
    simp only [TcpEffect.rearms, TcpLayerIdleOn.idleOn, off', Bool.and_false, Bool.false_eq_true] at rearmed
  · have kept : TcpEffect.rearms row = false := Bool.eq_false_iff.mpr rearmed
    rw [TcpEffect.putOff_marked waits kept]
    refine ⟨h.1, h.2.1, fun on => ?_⟩
    have on' : row.incarnation.idle = .On := on
    have closed : TcpEffect.halfOpenPassive row = false := by
      simpa only [TcpEffect.rearms, TcpLayerIdleOn.idleOn, on', Bool.and_true] using kept
    refine ⟨(h.2.2 on').1, ?_⟩
    rw [userTimeoutDeadline_marked waits closed]
    exact (h.2.2 on').2

theorem putOff_wake (waits : Bool) {row : conn.Conn B E}
    (h : row.incarnation.timers.wake.val =
      min row.incarnation.timers.retransmit.val
        (min row.incarnation.timers.ack.val
          (min row.incarnation.timers.time_wait.val
            (min row.incarnation.timers.persist.val row.incarnation.timers.idle.val)))) :
    (TcpEffect.putOff waits row).incarnation.timers.wake.val =
      min (TcpEffect.putOff waits row).incarnation.timers.retransmit.val
        (min (TcpEffect.putOff waits row).incarnation.timers.ack.val
          (min (TcpEffect.putOff waits row).incarnation.timers.time_wait.val
            (min (TcpEffect.putOff waits row).incarnation.timers.persist.val
              (TcpEffect.putOff waits row).incarnation.timers.idle.val))) := by
  by_cases rearmed : TcpEffect.rearms row = true
  · rw [TcpEffect.putOff_armed waits rearmed]
    exact TcpEffect.wakeOf_val _
  · rw [TcpEffect.putOff_marked waits (Bool.eq_false_iff.mpr rearmed)]
    exact h

/-- A row that was just put off waits below, and one whose mark was just taken off is ready. -/
theorem putOff_ready (waits : Bool) (row : conn.Conn B E) :
    RowReadyOrDeferred { TcpEffect.putOff waits row with owes := !waits } := by
  cases waits with
  | false => exact .inl rfl
  | true => exact .inr (TcpEffect.cold_mark row.incarnation.cold_mask)

/-- `put_off`, with `owes` as every caller sets it beside the mark, keeps what the invariant says of the row's idle
timers. -/
theorem RowTimers.putOff (waits : Bool) {row : conn.Conn B E} (h : RowTimers row)
    (inputs : TimerInputs row) : RowTimers { TcpEffect.putOff waits row with owes := !waits } := by
  obtain ⟨idle, noKeepAlive, off, on, due⟩ := h.idle_deadlines_exact
  have exact_ := putOff_exact waits (fun four => (inputs.clocks four).1)
    ⟨idle, fun o => ⟨(off o).1, (off o).2.1⟩, on⟩
  have wake := putOff_wake waits h.timers_wake_eq
  have same : (TcpEffect.putOff waits row).settings = row.settings ∧
      (TcpEffect.putOff waits row).incarnation.keep_alive_owed = row.incarnation.keep_alive_owed ∧
      (TcpEffect.putOff waits row).incarnation.idle = row.incarnation.idle ∧
      KaOwedDue { TcpEffect.putOff waits row with owes := !waits } :=
    ⟨rfl, rfl, rfl, due.frame rfl rfl rfl rfl rfl rfl rfl (Nat.le_refl _)
      (ready := fun _ _ => putOff_ready waits row)⟩
  have deadlines : (TcpEffect.putOff waits row).timers.idle.val =
        min (TcpEffect.putOff waits row).keep_alive_at.val (TcpEffect.putOff waits row).user_timeout_at.val ∧
      ((TcpEffect.putOff waits row).keep_alive_ms = seq.FAR →
        (TcpEffect.putOff waits row).keep_alive_owed = conn.KeepAlive.No) ∧
      ((TcpEffect.putOff waits row).idle = conn.Idle.Off →
        (TcpEffect.putOff waits row).keep_alive_at = seq.FAR ∧
        (TcpEffect.putOff waits row).user_timeout_at = seq.FAR ∧
        (TcpEffect.putOff waits row).keep_alive_owed = conn.KeepAlive.No) ∧
      ((TcpEffect.putOff waits row).idle = conn.Idle.On →
        (TcpEffect.putOff waits row).keep_alive_at.val = keepAliveDeadline (TcpEffect.putOff waits row) ∧
        (TcpEffect.putOff waits row).user_timeout_at.val = userTimeoutDeadline (TcpEffect.putOff waits row)) ∧
      KaOwedDue { TcpEffect.putOff waits row with owes := !waits } := by
    refine ⟨exact_.1, fun far => ?_, fun o => ?_, exact_.2.2, same.2.2.2⟩
    · exact same.2.1.trans (noKeepAlive ((congrArg conn.Settings.keep_alive_ms same.1).symm.trans far))
    · exact ⟨(exact_.2.1 o).1, (exact_.2.1 o).2, same.2.1.trans (off (same.2.2.1.symm.trans o)).2.2⟩
  suffices rest : _ ∧ _ from ⟨rest.1, rest.2, deadlines, wake⟩
  by_cases rearmed : TcpEffect.rearms row = true
  · have on' : row.incarnation.idle = .On := by
      cases i : row.incarnation.idle with
      | On => rfl
      | Off => simp only [TcpEffect.rearms, TcpLayerIdleOn.idleOn, i, Bool.and_false, Bool.false_eq_true] at rearmed
    rw [TcpEffect.putOff_armed waits rearmed]
    exact arm_idle_notBefore { TcpEffect.marked waits row with owes := !waits } _ _ _ _ _ rfl on'
      (keepAliveAt_val_eq (TcpEffect.marked waits row))
      (userTimeoutAt_val_eq (TcpEffect.marked waits row) (fun four => (inputs.clocks four).1))
      (TcpEffect.lesser_val _ _) inputs.keep_alive_ms inputs.user_timeout_ms inputs.clocks
  · rw [TcpEffect.putOff_marked waits (Bool.eq_false_iff.mpr rearmed)]
    exact ⟨h.user_timeout_valid, h.idle_positive_and_eligible⟩

/-- Nothing outstanding: the user timeout deadline reads neither the
retransmission timer nor the count of retransmissions. -/
theorem userTimeoutDeadline_firstArm {row : conn.Conn B E} (retrans : conn.RetransLimits) (timers : conn.Timers)
    (empty : row.incarnation.send.una = row.incarnation.send.max) :
    userTimeoutDeadline { row with incarnation.retrans := retrans, incarnation.timers := timers } =
      userTimeoutDeadline row := by
  have none : ¬ row.incarnation.send.una.val < row.incarnation.send.max.val := by
    rw [empty]; exact Nat.lt_irrefl _
  unfold userTimeoutDeadline
  simp only [conn.Conn.send, none, ↓reduceIte]

/-- Arming the retransmission timer with nothing outstanding keeps the idle timers, also when the persist timer
stops. -/
theorem RowTimers.firstArm {row : conn.Conn B E} (h : RowTimers row) (retrans : conn.RetransLimits)
    (persist deadline wake : U64) (empty : row.incarnation.send.una = row.incarnation.send.max)
    (settled : wake.val = min deadline.val
      (min row.incarnation.timers.ack.val (min row.incarnation.timers.time_wait.val
        (min persist.val row.incarnation.timers.idle.val)))) :
    RowTimers { row with
      incarnation.retrans := retrans
      incarnation.timers := { row.incarnation.timers with persist := persist, retransmit := deadline, wake := wake } } where
  user_timeout_valid := h.user_timeout_valid
  idle_positive_and_eligible := h.idle_positive_and_eligible
  idle_deadlines_exact := by
    obtain ⟨idle, noKeepAlive, off, on, due⟩ := h.idle_deadlines_exact
    refine ⟨idle, noKeepAlive, off, fun o => ⟨(on o).1, ?_⟩, due⟩
    rw [userTimeoutDeadline_firstArm retrans _ empty]
    exact (on o).2
  timers_wake_eq := settled

/-- `start_wait` moves the persist timer and settles the wake time. -/
theorem RowTimers.waited {row : conn.Conn B E} (h : RowTimers row) : RowTimers (TcpEffect.waitedRow row) := by
  unfold TcpEffect.waitedRow
  rcases TcpEffect.waitTimers_cases row with same | ⟨-, -, -, moved⟩
  · rw [same]; exact h
  · rw [moved]
    exact ⟨h.user_timeout_valid, h.idle_positive_and_eligible, h.idle_deadlines_exact, TcpEffect.wakeOf_val _⟩

private theorem ite_le_ite {p : Prop} [Decidable p] {a b a' b' : Nat} (yes : a ≤ a') (no : b ≤ b') :
    (if p then a else b) ≤ (if p then a' else b') := by
  split
  · exact yes
  · exact no

/-- The user timeout only moves later when the mark that let it run is taken off. -/
theorem userTimeoutDeadline_marked_le (waits : Bool) (row : conn.Conn B E)
    (left : TcpEffect.resendLeft (TcpEffect.marked waits row) = true → TcpEffect.resendLeft row = true) :
    userTimeoutDeadline row ≤ userTimeoutDeadline (TcpEffect.marked waits row) := by
  unfold userTimeoutDeadline
  refine ite_le_ite (le_refl _) (ite_le_ite (le_refl _)
    (ite_le_ite (ite_le_ite (ite_le_ite (le_refl _) ?_) (le_refl _)) (le_refl _)))
  by_cases before : TcpEffect.resendLeft row = true
  · rw [ite_eq_left before]
    split
    · exact le_refl _
    · exact le_max_left _ _
  · rw [ite_eq_right before, ite_eq_right (fun after => before (left after))]
    exact le_refl _

private theorem putOff_idle_le (waits : Bool) {row : conn.Conn B E}
    (iss : HasFourTuple row.incarnation.state → row.incarnation.send.iss.val ≤ row.incarnation.send.una.val)
    (cached : row.incarnation.idle = .On →
      row.incarnation.timers.idle.val = min (keepAliveDeadline row) (userTimeoutDeadline row))
    (left : TcpEffect.resendLeft (TcpEffect.marked waits row) = true → TcpEffect.resendLeft row = true) :
    row.incarnation.timers.idle.val ≤ (TcpEffect.putOff waits row).incarnation.timers.idle.val := by
  by_cases rearmed : TcpEffect.rearms row = true
  · have on : row.incarnation.idle = .On := by
      cases i : row.incarnation.idle with
      | On => rfl
      | Off => simp only [TcpEffect.rearms, TcpLayerIdleOn.idleOn, i, Bool.and_false, Bool.false_eq_true] at rearmed
    rw [TcpEffect.putOff_armed waits rearmed]
    change _ ≤ (TcpEffect.lesser (TcpEffect.keepAliveAt (TcpEffect.marked waits row))
      (TcpEffect.userTimeoutAt (TcpEffect.marked waits row))).val
    rw [TcpEffect.lesser_val, keepAliveAt_val_eq (TcpEffect.marked waits row),
      userTimeoutAt_val_eq (TcpEffect.marked waits row) iss]
    exact (cached on).le.trans (min_le_min (le_refl _) (userTimeoutDeadline_marked_le waits row left))
  · rw [TcpEffect.putOff_marked waits (Bool.eq_false_iff.mpr rearmed)]
    exact le_refl _

/-- With the segment gone or put off already, marking the row brings no idle
timer forward. -/
theorem putOff_idle_left {row : conn.Conn B E}
    (iss : HasFourTuple row.incarnation.state → row.incarnation.send.iss.val ≤ row.incarnation.send.una.val)
    (cached : row.incarnation.idle = .On →
      row.incarnation.timers.idle.val = min (keepAliveDeadline row) (userTimeoutDeadline row))
    (left : TcpEffect.resendLeft row = true) :
    row.incarnation.timers.idle.val ≤ (TcpEffect.putOff true row).incarnation.timers.idle.val :=
  putOff_idle_le true iss cached fun _ => left

/-- Marking a marked row again brings no idle timer forward. -/
theorem putOff_idle_marked {row : conn.Conn B E}
    (iss : HasFourTuple row.incarnation.state → row.incarnation.send.iss.val ≤ row.incarnation.send.una.val)
    (cached : row.incarnation.idle = .On →
      row.incarnation.timers.idle.val = min (keepAliveDeadline row) (userTimeoutDeadline row))
    (before : (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0) :
    row.incarnation.timers.idle.val ≤ (TcpEffect.putOff true row).incarnation.timers.idle.val := by
  refine putOff_idle_left iss cached ?_
  by_contra gone
  exact before (TcpEffect.resendLeft_eq_false_iff.mp (Bool.eq_false_iff.mpr gone)).2

/-- Taking the mark off brings no idle timer forward. -/
theorem putOff_idle_clear {row : conn.Conn B E}
    (iss : HasFourTuple row.incarnation.state → row.incarnation.send.iss.val ≤ row.incarnation.send.una.val)
    (cached : row.incarnation.idle = .On →
      row.incarnation.timers.idle.val = min (keepAliveDeadline row) (userTimeoutDeadline row)) :
    row.incarnation.timers.idle.val ≤ (TcpEffect.putOff false row).incarnation.timers.idle.val := by
  refine putOff_idle_le false iss cached fun left => ?_
  have none : (row.incarnation.cold_mask &&& ~~~conn.COLD_DEFERRED) &&& conn.COLD_DEFERRED = 0#u8 := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.val_and]
    exact TcpEffect.cold_clear _
  unfold TcpEffect.resendLeft at left ⊢
  change ((row.incarnation.send.next > row.incarnation.send.una) ||
    (((row.incarnation.cold_mask &&& ~~~conn.COLD_DEFERRED) &&& conn.COLD_DEFERRED) != 0#u8)) = true at left
  rw [none, bne_self_eq_false, Bool.or_false] at left
  rw [left, Bool.true_or]

/-- Outside SYN-RECEIVED the mark leaves every timer as it was. -/
theorem putOff_timers (waits : Bool) {row : conn.Conn B E} (h : row.incarnation.state ≠ .SynReceived) :
    (TcpEffect.putOff waits row).incarnation.timers = row.incarnation.timers := by
  rw [TcpEffect.putOff_of_not_half_open waits
    (Bool.eq_false_iff.mpr fun half => h ((TcpEffect.halfOpenPassive_iff row).mp half).1)]
  rfl

/-- `unblocked` keeps what the invariant says of the row's idle timers. -/
theorem RowTimers.unblocked {row : conn.Conn B E} (h : RowTimers row) (inputs : TimerInputs row) :
    RowTimers (TcpEffect.clearDeferredRow row) := by
  unfold TcpEffect.clearDeferredRow
  split
  · exact h.putOff false inputs
  · exact h

/-- Outside SYN-RECEIVED `unblocked` leaves every timer as it was. -/
theorem unblocked_timers {row : conn.Conn B E} (h : row.incarnation.state ≠ .SynReceived) :
    (TcpEffect.clearDeferredRow row).incarnation.timers = row.incarnation.timers := by
  unfold TcpEffect.clearDeferredRow
  split
  · exact putOff_timers false h
  · rfl

end TcpLayerRowTimers
