import TcpLayer.Effect.Alive.PutOff
import TcpLayer.Lemmas.Timers.Chosen
import TcpLayer.Lemmas.Timers.RowTimers
import TcpLayer.Lemmas.Timers.Waited
import TcpLayer.Effect.Output.FinUnsent

/-! # The timers of a row that `deferred` put off

`deferred` arms the retransmission timer for a segment put off anew (`arm_deferred_first`), or else starts the persist
timer when something waits (`start_wait`), and marks the row (`put_off`). These theorems say what the invariant's
clauses on the timers become from the row before the call to the row after it (`deferRow`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerRowTimers

set_option autoImplicit false

namespace TcpLayerTopTimersChosen

variable {M B E Rw Ow : Type} {mem : memory.Memory M B E Rw Ow} {row armed : conn.Conn B E}
  {plan : output.Plan} {now : U64}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

theorem deferRow_timers (arm : output.Conn.arm_deferred_first iR iM eR eM row plan now = ok armed)
    (prepared : now.val ≤ row.now.val) (held : RowTimers row) (inputs : TimerInputs row) :
    RowTimers (deferRow armed) := by
  rw [deferRow_eq]
  rcases TcpEffect.arm_deferred_first_shape _ _ _ _ arm with rfl | ⟨_, rfl⟩
  · exact held.waited.putOff true ⟨inputs.keep_alive_ms, inputs.user_timeout_ms, inputs.clocks⟩
  · refine (held.firstArm (TcpEffect.armDeferredRetrans row now) (TcpEffect.armDeferredPersist row now)
      (TcpEffect.armDeferredDeadline row now) _ inputs (TcpEffect.wakeOf_val _)).waited.putOff true
      ⟨inputs.keep_alive_ms, inputs.user_timeout_ms, fun four => ?_⟩
    obtain ⟨una, keepAlive, retry, heard, rto⟩ := inputs.clocks four
    exact ⟨una, keepAlive, TcpEffect.armDeferredRetrans_since_le prepared retry, heard, rto⟩

private theorem deferRow_kept (arm : output.Conn.arm_deferred_first iR iM eR eM row plan now = ok armed) :
    (deferRow armed).now = row.now ∧ (deferRow armed).send = row.send ∧
      (deferRow armed).agreed = row.agreed ∧ (deferRow armed).rtt = row.rtt := by
  rcases TcpEffect.arm_deferred_first_shape _ _ _ _ arm with rfl | ⟨_, rfl⟩ <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- The persist timer is stopped, or moved as `start_wait` moves it. -/
theorem deferRow_waited (arm : output.Conn.arm_deferred_first iR iM eR eM row plan now = ok armed) :
    (deferRow armed).timers.persist = seq.FAR ∨ PersistWaited row (deferRow armed) := by
  rcases TcpEffect.arm_deferred_first_shape _ _ _ _ arm with rfl | ⟨_, rfl⟩
  · exact .inr (PersistWaited.of_waited _)
  · exact (TcpEffect.armDeferredPersist_or row now).symm.imp_right .of_eq

/-- Before our SYN is acknowledged the persist timer stays as it is. -/
theorem deferRow_syn {row : conn.Conn B E} (syn : row.send.una = row.send.iss) :
    (deferRow row).timers.persist = row.timers.persist :=
  (TcpEffect.waitTimers_cases row).elim (congrArg conn.Timers.persist) fun waits => absurd syn waits.2.1.ne'

variable {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {s : Tcp M B E Rw Ow}
  {cs : Nat → List (TcpProtoSpec.HostForm.Inc Msg)} {l : List (CallsEv Msg)} {i : Usize}

/-- A listener has nothing to send, so its timers stay. -/
theorem deferRow_listen (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (slot : SlotSome mem s i row)
    (arm : output.Conn.arm_deferred_first iR iM eR eM row plan now = ok armed) (listen : row.state = .Listen) :
    (deferRow armed).timers = row.timers := by
  have never : ¬ TcpEffect.armDeferredEligible row plan = true := fun ready =>
    (TcpEffect.armDeferredEligible_iff.mp ready).live.2.1 listen
  rw [TcpEffect.arm_deferred_first_eq, ite_eq_right never] at arm
  obtain rfl := Library.ok_inj arm
  rw [deferRow_eq, TcpEffect.waitedRow_idle ((rows.slot_wf i row slot).unconnected_empty.listen listen)
    (TcpEffect.finUnsent_none row ((rows.pre_sync_clean i row slot).2.1 listen).1)]
  exact putOff_timers true fun syn => nomatch syn.symm.trans listen

/-- What starts to wait as the row is put off waits from then. -/
private theorem deferRow_probePast (arm : output.Conn.arm_deferred_first iR iM eR eM row plan now = ok armed)
    (past : ProbePast now row) (rto : HasFourTuple row.state → 1 ≤ row.rtt.rto.val) (at_ : now.val ≤ row.now.val)
    (runs : now.val < seq.FAR.val) : ProbePast now (deferRow armed) := by
  rcases TcpEffect.arm_deferred_first_shape _ _ _ _ arm with rfl | ⟨_, rfl⟩
  · exact fun four => past.frame (next := deferRow armed) rfl id rfl rfl rfl
      ((PersistWaited.of_waited armed).past at_ runs (rto four)) four
  · exact fun four open_ on =>
      ProbePast.of_far (TcpEffect.armDeferredPersist_shut now (TcpEffect.zeroWindow_of_probing on)) four open_ on

/-- The timers run out after the time the row is put off: the timer of a segment put off anew starts there for one RTO,
and under an ECN-Echo's hold it stays stopped. -/
theorem deferRow_timersPast (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (slot : SlotSome mem s i row)
    (arm : output.Conn.arm_deferred_first iR iM eR eM row plan now = ok armed) (past : TimersPast now row)
    (at_ : now.val ≤ row.now.val) (runs : now.val < seq.FAR.val) : TimersPast now (deferRow armed) := by
  have least : HasFourTuple row.state → 1000 ≤ row.rtt.rto.val := fun four => ((rows.slot_wf i row slot).connected four).rto_min
  have probe : ProbePast now (deferRow armed) :=
    deferRow_probePast arm past.probe (fun four => by have := least four; omega) at_ runs
  rcases TcpEffect.arm_deferred_first_shape _ _ _ _ arm with rfl | ⟨why, rfl⟩
  · exact past.frame rfl rfl rfl (probe := fun _ => probe)
  refine ⟨fun _ => show now.val < (TcpEffect.armDeferredDeadline row now).val from ?_, past.closing, probe⟩
  cases handoff : row.incarnation.retrans.first_handoff with
  | None =>
    rw [armDeferredDeadline_first now handoff, (why.first handoff).1]
    have : 1000 ≤ row.incarnation.rtt.rto.val := least (four_of_live why.live.1 why.live.2.1)
    split <;> omega
  | Deferred =>
    unfold TcpEffect.armDeferredDeadline
    rw [handoff]
    exact past.retransmit (.inr handoff)

/-- A row put off owes its segment again; with a first segment put off nothing is in flight. -/
theorem deferRow_resendKept {inc inc' : TcpProtoSpec.HostForm.Inc Msg} {clock later : U64}
    (arm : output.Conn.arm_deferred_first iR iM eR eM row plan now = ok armed) (kept : ResendKept row inc clock)
    (le : clock.val ≤ later.val) (answered : TcpProtoSpec.RetransmittedOnExpiry inc.agreed (TcpProtoSpec.entries inc.log) →
      TcpProtoSpec.RetransmittedOnExpiry inc'.agreed (TcpProtoSpec.entries inc'.log)) :
    ResendKept (deferRow armed) inc' later := by
  rcases TcpEffect.arm_deferred_first_shape _ _ _ _ arm with rfl | ⟨why, rfl⟩
  · exact kept.of_frame (fun _ => .inr (TcpEffect.cold_mark _)) (answered := answered)
  · exact .of_idle why.empty.symm (answered (kept.answered why.empty.symm)) kept.stamps.come

/-- The floor of the retransmission timer (`NotBeforeInv.rto_floor`). -/
theorem deferRow_rtoFloor (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (slot : SlotSome mem s i row)
    (arm : output.Conn.arm_deferred_first iR iM eR eM row plan now = ok armed) (at_ : now.val ≤ row.now.val)
    (floor : row.timers.retransmit ≠ seq.FAR →
      ∃ t_arm, t_arm ≤ row.now.val ∧ min (t_arm + rtoFloorOf row) seq.FAR.val ≤ row.timers.retransmit.val)
    (running : (deferRow armed).timers.retransmit ≠ seq.FAR) :
    ∃ t_arm, t_arm ≤ (deferRow armed).now.val ∧
      min (t_arm + rtoFloorOf (deferRow armed)) seq.FAR.val ≤ (deferRow armed).timers.retransmit.val := by
  rcases TcpEffect.arm_deferred_first_shape _ _ _ _ arm with rfl | ⟨why, rfl⟩
  · exact floor running
  change TcpEffect.armDeferredDeadline row now ≠ seq.FAR at running
  change ∃ t_arm, t_arm ≤ row.now.val ∧
    min (t_arm + rtoFloorOf row) seq.FAR.val ≤ (TcpEffect.armDeferredDeadline row now).val
  cases handoff : row.incarnation.retrans.first_handoff with
  | None =>
    have := ((rows.slot_wf i row slot).connected (four_of_live why.live.1 why.live.2.1)).rto_min
    have := rtoFloorOf_le row
    refine ⟨now.val, at_, ?_⟩
    rw [armDeferredDeadline_first now handoff, (why.first handoff).1]
    simp only [conn.Conn.rtt] at *
    split <;> omega
  | Deferred =>
    have still : TcpEffect.armDeferredDeadline row now = row.timers.retransmit := by
      unfold TcpEffect.armDeferredDeadline
      rw [handoff]
    rw [still] at running ⊢
    exact floor running

/-- The floor of the persist timer (`NotBeforeInv.persist_floor`). -/
theorem deferRow_floor (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (slot : SlotSome mem s i row)
    (live : row.state ≠ .Closed) (arm : output.Conn.arm_deferred_first iR iM eR eM row plan now = ok armed)
    (floor : row.timers.persist ≠ seq.FAR →
      ∃ t_arm, t_arm ≤ row.now.val ∧ min (t_arm + 1) seq.FAR.val ≤ row.timers.persist.val)
    (running : (deferRow armed).timers.persist ≠ seq.FAR) :
    ∃ t_arm, t_arm ≤ (deferRow armed).now.val ∧
      min (t_arm + 1) seq.FAR.val ≤ (deferRow armed).timers.persist.val := by
  obtain ⟨now_, -, -, rto⟩ := deferRow_kept arm
  by_cases listen : row.state = .Listen
  · rw [deferRow_listen rows slot arm listen] at running ⊢
    rw [now_]
    exact floor running
  · have least := ((rows.slot_wf i row slot).connected (four_of_live live listen)).rto_min
    exact ((deferRow_waited arm).resolve_left running).floor (Nat.le_of_eq (congrArg UScalar.val now_.symm))
      (by rw [rto]; omega) floor running

/-- The persist timer runs for what waits with nothing in flight (`NotBeforeInv.persist_at_una`). -/
theorem deferRow_wake (arm : output.Conn.arm_deferred_first iR iM eR eM row plan now = ok armed) {clock : U64}
    (wake : PersistWake clock row) : PersistWake clock (deferRow armed) := by
  rcases TcpEffect.arm_deferred_first_shape _ _ _ _ arm with rfl | ⟨_, rfl⟩
  · exact wake.waited
  · exact (TcpEffect.armDeferredPersist_or row now).elim (fun kept => wake.of_frame kept) fun far finite => absurd far finite

end TcpLayerTopTimersChosen
