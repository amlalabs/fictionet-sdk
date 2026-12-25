import TcpLayer.Lemmas.Timers.Chosen
import TcpLayer.Lemmas.Timers.RowTimers
import TcpLayer.Lemmas.Timers.Waited
import TcpLayer.Effect.Output.FinUnsent

/-! # The timers of a row that `deferred` put off

`deferred` arms the retransmission timer for a first segment (`arm_deferred_first`), or else starts the persist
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
    (held : RowTimers row) (inputs : TimerInputs row) : RowTimers (deferRow armed) := by
  obtain ⟨_, run, shape⟩ := arm_deferred_first_fields iR iM eR eM row plan now
  obtain rfl := Library.ok_inj (run.symm.trans arm)
  rw [deferRow_eq]
  have inputs' := And.intro inputs.keep_alive_ms (And.intro inputs.user_timeout_ms inputs.clocks)
  rcases shape with rfl | ⟨empty, _, _, _, rfl, _, settled⟩
  · exact held.waited.putOff true ⟨inputs'.1, inputs'.2.1, inputs'.2.2⟩
  · exact (held.firstArm _ _ _ _ empty settled).waited.putOff true ⟨inputs'.1, inputs'.2.1, inputs'.2.2⟩

private theorem deferRow_kept (arm : output.Conn.arm_deferred_first iR iM eR eM row plan now = ok armed) :
    (deferRow armed).now = row.now ∧ (deferRow armed).send = row.send ∧
      (deferRow armed).agreed = row.agreed ∧ (deferRow armed).rtt = row.rtt := by
  obtain ⟨_, run, shape⟩ := arm_deferred_first_fields iR iM eR eM row plan now
  obtain rfl := Library.ok_inj (run.symm.trans arm)
  rcases shape with rfl | ⟨_, _, _, _, rfl, _, _⟩ <;> exact ⟨rfl, rfl, rfl, rfl⟩

private theorem four_of_live (live : row.state ≠ .Closed) (listen : row.state ≠ .Listen) :
    HasFourTuple row.state := by
  cases state : row.state <;> simp [HasFourTuple, state] at live listen ⊢

/-- The persist timer is stopped, or moved as `start_wait` moves it. -/
theorem deferRow_waited (arm : output.Conn.arm_deferred_first iR iM eR eM row plan now = ok armed) :
    (deferRow armed).timers.persist = seq.FAR ∨ PersistWaited row (deferRow armed) := by
  obtain ⟨_, run, shape⟩ := arm_deferred_first_fields iR iM eR eM row plan now
  obtain rfl := Library.ok_inj (run.symm.trans arm)
  rcases shape with rfl | ⟨_, _, _, _, rfl, _, _⟩
  · exact .inr (PersistWaited.of_waited _)
  · exact (armDeferredPersist_or row now).symm.imp_right .of_eq

/-- Before our SYN is acknowledged a stopped persist timer stays stopped. -/
theorem deferRow_syn (arm : output.Conn.arm_deferred_first iR iM eR eM row plan now = ok armed)
    (syn : row.send.una = row.send.iss) (far : row.timers.persist = seq.FAR) :
    (deferRow armed).timers.persist = seq.FAR :=
  (deferRow_waited arm).elim id fun waited =>
    (waited.of_syn (by rw [(deferRow_kept arm).2.1]; exact syn)).trans far

variable {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {s : Tcp M B E Rw Ow}
  {cs : Nat → List (TcpProtoSpec.HostForm.Inc Msg)} {l : List (CallsEv Msg)} {i : Usize}

/-- A listener has nothing to send, so its timers stay. -/
theorem deferRow_listen (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (slot : SlotSome mem s i row)
    (arm : output.Conn.arm_deferred_first iR iM eR eM row plan now = ok armed) (listen : row.state = .Listen) :
    (deferRow armed).timers = row.timers := by
  have never : canArmDeferredFirst row plan = false := by
    simp only [canArmDeferredFirst, listen, Bool.and_false, Bool.false_and]
  rw [arm_deferred_first_spec, never, ite_eq_right Bool.false_ne_true] at arm
  obtain rfl := Library.ok_inj arm
  rw [deferRow_eq, TcpEffect.waitedRow_idle ((rows.slot_wf i row slot).listener_empty listen)
    (TcpEffect.finUnsent_none row ((rows.pre_sync_clean i row slot).2.1 listen).1)]
  exact putOff_timers true fun syn => nomatch syn.symm.trans listen

/-- The timers run out after the time the row is put off: the timer of a first segment starts there for one RTO, and
under an ECN-Echo's hold it stays stopped. -/
theorem deferRow_timersPast (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (slot : SlotSome mem s i row)
    (arm : output.Conn.arm_deferred_first iR iM eR eM row plan now = ok armed) (past : TimersPast now row)
    (runs : now.val < seq.FAR.val) : TimersPast now (deferRow armed) := by
  by_cases ready : canArmDeferredFirst row plan = true
  · have live : row.state ≠ .Closed ∧ row.state ≠ .Listen := by
      constructor <;> intro state <;>
        simp only [canArmDeferredFirst, state, Bool.and_false, Bool.false_and, Bool.false_eq_true] at ready
    have rto := ((rows.slot_wf i row slot).connected (four_of_live live.1 live.2)).rto_min
    obtain ⟨_, run, shape⟩ := arm_deferred_first_fields iR iM eR eM row plan now
    obtain rfl := Library.ok_inj (run.symm.trans arm)
    obtain rfl | ⟨_, stopped, deadline, _, rfl, due, _⟩ := shape
    · exact past.frame rfl rfl rfl
    · refine ⟨fun _ => show now.val < deadline.val from ?_, past.closing⟩
      rw [due, stopped]
      have : 1000 ≤ row.incarnation.rtt.rto.val := rto
      split <;> omega
  · rw [arm_deferred_first_spec, ite_eq_right ready] at arm
    obtain rfl := Library.ok_inj arm
    exact past.frame rfl rfl rfl

/-- A row put off owes its segment again; with a first segment put off nothing is in flight. -/
theorem deferRow_resendKept {inc : TcpProtoSpec.HostForm.Inc Msg} {clock later : U64}
    (arm : output.Conn.arm_deferred_first iR iM eR eM row plan now = ok armed) (kept : ResendKept row inc clock)
    (ready : RowReadyOrDeferred (deferRow armed)) (le : clock.val ≤ later.val) :
    ResendKept (deferRow armed) inc later := by
  obtain ⟨_, run, shape⟩ := arm_deferred_first_fields iR iM eR eM row plan now
  obtain rfl := Library.ok_inj (run.symm.trans arm)
  obtain rfl | ⟨empty, _, _, _, rfl, _, _⟩ := shape
  · exact kept.of_frame (fun _ => ready)
  · exact .of_idle empty (kept.answered empty) kept.stamps.come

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

/-- The persist timer runs from SND.UNA (`NotBeforeInv.persist_at_una`). -/
theorem deferRow_wake (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (slot : SlotSome mem s i row)
    (live : row.state ≠ .Closed) (arm : output.Conn.arm_deferred_first iR iM eR eM row plan now = ok armed)
    {clock : U64} (wake : PersistWake clock row) : PersistWake clock (deferRow armed) := by
  obtain ⟨-, send, agreed, -⟩ := deferRow_kept arm
  have kept (same : (deferRow armed).timers.persist = row.timers.persist) : PersistWake clock (deferRow armed) := by
    unfold PersistWake
    rw [same, send, agreed]
    exact wake
  by_cases listen : row.state = .Listen
  · exact kept (congrArg (·.persist) (deferRow_listen rows slot arm listen))
  · intro running
    have wf := (rows.slot_wf i row slot).connected (four_of_live live listen)
    exact ((deferRow_waited arm).resolve_left running).wake (by rw [send]; exact wf.una_le_next)
      (by rw [send]; exact wf.next_le_max) kept running

end TcpLayerTopTimersChosen
