import TcpLayer.Effect.Output.ProbeTimeout
import TcpLayer.Effect.Arrive.ReturnsToListen
import TcpLayer.Effect.Alive.ArmIdle
import TcpLayer.Effect.Alive.IdleDue
import TcpLayer.Effect.Alive.KeepAliveDue
import TcpLayer.Effect.Alive.OweKeepAlive
import TcpLayer.Effect.Arrive.CloseRow
import TcpLayer.Effect.Arrive.ListenAgain
import TcpLayer.Effect.Arrive.PassiveBackToListen
import TcpLayer.Effect.Conn.ClearLimitedTransmit
import TcpLayer.Effect.Conn.RefreshColdMask
import TcpLayer.Effect.Conn.SendShut
import TcpLayer.Effect.Output.BackoffWaitingFirst
import TcpLayer.Effect.Output.Tick
import TcpLayer.Effect.User.QueueActiveReset
import TcpLayer.Effect.Output.RetransmitTimeout

/-! A timer tick keeps the row's generation and release.
A tick that ends the incarnation clears its resolution marker. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- A timer step keeps the state, marker and ends, or leaves the row without a connection. -/
private def TimerWaiter (out row : conn.Conn B E) : Prop :=
  Keeps out row ∧
    ((out.incarnation.state = row.incarnation.state ∧ out.incarnation.wait_v6 = row.incarnation.wait_v6 ∧
        out.incarnation.ends = row.incarnation.ends) ∨
      out.incarnation.state = .Closed ∨
      (row.incarnation.state = .SynReceived ∧ out.incarnation.state = .Listen))

private theorem TimerWaiter.trans {a b c : conn.Conn B E}
    (late : TimerWaiter c b) (early : TimerWaiter b a) : TimerWaiter c a := by
  refine ⟨late.1.trans early.1, ?_⟩
  rcases late.2 with ⟨state, mark, ends⟩ | closed | ⟨opening, listens⟩
  · rcases early.2 with ⟨oldState, oldMark, oldEnds⟩ | closed | ⟨opening, listens⟩
    · exact .inl ⟨state.trans oldState, mark.trans oldMark, ends.trans oldEnds⟩
    · exact .inr (.inl (state.trans closed))
    · exact .inr (.inr ⟨opening, state.trans listens⟩)
  · exact .inr (.inl closed)
  · rcases early.2 with ⟨oldState, -⟩ | closed | ⟨_, returned⟩
    · exact .inr (.inr ⟨oldState.symm.trans opening, listens⟩)
    · cases closed.symm.trans opening
    · cases returned.symm.trans opening

local macro "timer_waiter" : tactic =>
  `(tactic| exact ⟨by keeps_row, .inl ⟨rfl, rfl, rfl⟩⟩)

/-- Closing `mid`, which has the name and the receive ring of `row`, whatever it has to send. -/
theorem close_row_of {row mid out : conn.Conn B E}
    (run : arrive.Conn.close_row iR iM eR eM mid = ok out) (generation : mid.generation = row.generation)
    (orphaned : mid.orphaned = row.orphaned) (received : mid.recv_buffer = row.recv_buffer)
    (reset : ∀ ends, resetEnds mid.reset = some ends → resetEnds row.reset = some ends ∨
      Paired row.incarnation.state ∧ ends = row.incarnation.ends := by keeps_last_reset)
    (numbered : numbering mid = numbering row := by rfl) :
    Keeps out row := by
  rw [close_row_eq] at run
  obtain rfl := Library.ok_inj run
  exact .of_closed (congrArg UScalar.val generation) orphaned rfl rfl (congrArg (·.len) received).trans
    (congrArg (·.start.val) received).le reset (.of_quiet (congrArg (·.1) numbered) nofun fun _ => numbered)

private theorem close_row_timer {row mid out : conn.Conn B E}
    (run : arrive.Conn.close_row iR iM eR eM mid = ok out) (held : Keeps out row) : TimerWaiter out row := by
  refine ⟨held, .inr (.inl ?_)⟩
  rw [close_row_eq] at run
  obtain rfl := Library.ok_inj run
  rfl

theorem close_row_waiter {row out : conn.Conn B E}
    (run : arrive.Conn.close_row iR iM eR eM row = ok out) : Keeps out row :=
  close_row_of run rfl rfl rfl

private theorem activeResetStamps_same {stamps next : conn.Stamps} {present : Bool}
    (run : activeResetStamps stamps = ok (next, present)) : stamps = next := by
  cases stamps <;> exact (Prod.mk.inj (Library.ok_inj run)).1

private theorem KeepAliveEligible.paired {state : conn.State} (may : KeepAliveEligible state) :
    Paired state := by
  rcases may with rfl | rfl | rfl <;> exact ⟨nofun, nofun⟩

/-- An abort leaves the row owing a reset of its own connection, and else as it was. -/
theorem queue_active_reset_frame {row out : conn.Conn B E}
    (run : user.Conn.queue_active_reset iR iM eR eM row = ok out) :
    out = { row with reset := out.reset } ∧ resetEnds out.reset = some row.incarnation.ends := by
  rw [queue_active_reset_eq] at run
  simp only [lift, bind_ok] at run
  obtain ⟨⟨_, _⟩, same, run⟩ := Library.bind_ok_inv run
  obtain rfl := activeResetStamps_same same
  simp only [uncurry_apply_pair] at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  split at run
  · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain rfl := Library.ok_inj run
    exact ⟨rfl, rfl⟩
  · obtain rfl := Library.ok_inj run
    exact ⟨rfl, rfl⟩

private theorem arm_idle_timer {row out : conn.Conn B E}
    (run : alive.Conn.arm_idle iR iM eR eM row = ok out) : TimerWaiter out row := by
  rw [arm_idle_eq] at run
  obtain rfl := Library.ok_inj run
  timer_waiter

theorem arm_idle_waiter {row out : conn.Conn B E}
    (run : alive.Conn.arm_idle iR iM eR eM row = ok out) : Keeps out row :=
  (arm_idle_timer run).1

private theorem keep_alive_due_waiter {row : conn.Conn B E} {now : U64} {out : Bool × conn.Conn B E}
    (run : alive.Conn.keep_alive_due iR iM eR eM row now = ok out) :
    TimerWaiter out.2 row := by
  cases (keep_alive_due_effect iR iM eR eM row now out).mp run with
  | abort ready _ queue delete =>
    obtain ⟨_, _, _, _, _, _, close⟩ := (delete_timed_out_effect iR iM eR eM _ _ _).mp delete
    obtain ⟨frame, owes⟩ := queue_active_reset_frame queue
    rw [frame] at close
    exact close_row_timer close (close_row_of close rfl rfl rfl fun _ owed =>
      .inr ⟨ready.1.paired, Option.some.inj (owed.symm.trans owes)⟩)
  | owed | owedAck | restart => timer_waiter

private theorem IdleDueRearm.waiter_eq {row : conn.Conn B E} {now : U64} {out : Bool × conn.Conn B E}
    (run : IdleDueRearm iR iM eR eM row now out) : TimerWaiter out.2 row := by
  cases run with
  | keepAlive _ keep arm => exact (arm_idle_timer arm).trans (keep_alive_due_waiter keep)
  | keepAliveClosed _ keep => exact keep_alive_due_waiter keep
  | noKeepAlive _ arm => exact arm_idle_timer arm

private theorem idle_due_waiter {row : conn.Conn B E} {now : U64} {out : Bool × conn.Conn B E}
    (run : alive.Conn.idle_due iR iM eR eM row now = ok out) : TimerWaiter out.2 row := by
  cases (idle_due_effect iR iM eR eM row now out).mp run with
  | quiet => timer_waiter
  | rearm _ _ _ _ arm | answered _ _ _ _ arm => exact arm.waiter_eq
  | close _ _ _ _ _ _ _ _ close => exact close_row_timer close (close_row_of close rfl rfl rfl)

theorem refresh_cold_mask_named {row out : conn.Conn B E}
    (run : conn.Conn.refresh_cold_mask iR iM eR eM row = ok out) : named out = named row := by
  obtain ⟨_, shaped⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM row
  obtain rfl := Library.ok_inj (run.symm.trans shaped)
  rfl

theorem refresh_cold_mask_waiter {row out : conn.Conn B E}
    (run : conn.Conn.refresh_cold_mask iR iM eR eM row = ok out) : Keeps out row := by
  obtain ⟨_, shaped⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM row
  obtain rfl := Library.ok_inj (run.symm.trans shaped)
  keeps_row

private theorem clear_limited_transmit_waiter {row out : conn.Conn B E}
    (run : conn.Conn.clear_limited_transmit iR iM eR eM row = ok out) : TimerWaiter out row := by
  rw [conn.Conn.clear_limited_transmit_eq] at run
  obtain rfl := Library.ok_inj run
  timer_waiter

private theorem passive_back_to_listen_frame {row out : conn.Conn B E}
    (run : arrive.Conn.passive_back_to_listen iR iM eR eM row = ok out)
    (back : arrive.Conn.returns_to_listen iR iM eR eM row = ok true)
    (opening : row.incarnation.state = .SynSent ∨ row.incarnation.state = .SynReceived) :
    Keeps out row ∧ out.incarnation.state = .Listen := by
  have ⟨passive, noFin⟩ : row.incarnation.opened = .Passive ∧ row.incarnation.send.fin = .None := by
    rw [TcpLayerReturnsToListen.returns_to_listen_eq] at back
    exact (TcpLayerReturnsToListen.returnsToListen_iff row).mp (Library.ok_inj back)
  have live : row.incarnation.state ≠ .Closed := by
    rcases opening with state | state <;> simp [state]
  cases (TcpLayerPassiveBackToListen.passive_back_to_listen_effect iR iM eR eM row out).mp run with
  | mk listen =>
    rw [listen_again_eq] at listen
    obtain rfl := Library.ok_inj listen
    unfold TcpLayerPassiveBackToListen.abandon
    split <;> refine ⟨{
      generation := rfl
      orphaned := rfl
      marker := .inl rfl
      active_waits := fun active _ => (opening.elim active.2.2.1 active.2.2.2).elim
      shut := fun over => ((over.resolve_left live).2 noFin).elim
      closed := fun closed => (live closed).elim
      drained := fun closed => (live closed).elim
      listening := fun _ _ => rfl
      forward := fun past => (opening.elim past.2.2.1 past.2.2.2).elim
      front := Nat.zero_le _
      pair := ⟨fun now => (now.2 rfl).elim, fun _ => .inl⟩
      dial := .of_passive rfl passive
    }, rfl⟩

theorem passive_back_to_listen_waiter {row out : conn.Conn B E}
    (run : arrive.Conn.passive_back_to_listen iR iM eR eM row = ok out)
    (back : arrive.Conn.returns_to_listen iR iM eR eM row = ok true)
    (opening : row.incarnation.state = .SynSent ∨ row.incarnation.state = .SynReceived) : Keeps out row :=
  (passive_back_to_listen_frame run back opening).1

private theorem refresh_cold_mask_timer {row out : conn.Conn B E}
    (run : conn.Conn.refresh_cold_mask iR iM eR eM row = ok out) : TimerWaiter out row := by
  obtain ⟨_, shaped⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM row
  obtain rfl := Library.ok_inj (run.symm.trans shaped)
  timer_waiter

private theorem owe_keep_alive_waiter {row out : conn.Conn B E} {now : U64}
    (run : alive.Conn.owe_keep_alive iR iM eR eM row now = ok out) :
    TimerWaiter out row := by
  cases (owe_keep_alive_effect iR iM eR eM row now out).mp run <;> timer_waiter

private theorem backoff_waiting_first_waiter {row out : conn.Conn B E} {now : U64} {syn : Bool}
    (run : output.Conn.backoff_waiting_first iR iM eR eM row now syn = ok out) :
    TimerWaiter out row := by
  cases (backoff_waiting_first_effect iR iM eR eM row now syn out).mp run with
  | idle_off => timer_waiter
  | idle_quiet _ _ _ arm _ =>
    have kept := arm_idle_timer arm
    exact kept
  | idle_keep_alive _ _ _ firstArm _ owe secondArm =>
    have armed := arm_idle_timer firstArm
    exact (arm_idle_timer secondArm).trans ((owe_keep_alive_waiter owe).trans armed)

private theorem retransmit_timeout_waiter {row out : conn.Conn B E} {now : U64}
    (run : output.Conn.retransmit_timeout iR iM eR eM row now = ok out) :
    TimerWaiter out row := by
  cases (TcpLayerRetransmitTimeout.retransmit_timeout_effect iR iM eR eM row now out).mp run with
  | listen clear _ _ state back listen =>
    have prior := clear_limited_transmit_waiter clear
    obtain ⟨held, listens⟩ := passive_back_to_listen_frame listen back (.inr state)
    exact (show TimerWaiter _ _ from ⟨held, .inr (.inr ⟨state, listens⟩)⟩).trans prior
  | close clear _ _ _ _ _ _ _ close =>
    have prior := clear_limited_transmit_waiter clear
    refine close_row_timer close ?_
    refine HolderKept.trans ?_ prior.1
    exact close_row_of close rfl rfl rfl
  | waitingFirst clear _ _ _ backoff =>
    have prior := clear_limited_transmit_waiter clear
    exact (backoff_waiting_first_waiter backoff).trans prior
  | retransmit clear _ _ _ _ _ _ refresh _ _ _ rearm =>
    have prior := clear_limited_transmit_waiter clear
    have mid := (refresh_cold_mask_timer refresh).trans prior
    cases rearm with
    | keep _ => exact mid
    | arm _ arm => exact (arm_idle_timer arm).trans mid

private theorem TickRetransRun.waiter_eq {row out : conn.Conn B E} {now : U64}
    (run : TickRetransRun iR iM eR eM row now out) : TimerWaiter out row := by
  cases run with
  | not_due => timer_waiter
  | timeout _ _ timeout => exact retransmit_timeout_waiter timeout
  | ecn_hold_none _ _ _ _ refresh | ecn_hold_deferred_wait _ _ _ _ _ refresh =>
    have kept := refresh_cold_mask_timer refresh
    exact kept
  | ecn_hold_deferred_due _ _ _ _ _ _ refresh timeout =>
    have kept := refresh_cold_mask_timer refresh
    exact (retransmit_timeout_waiter timeout).trans kept

private theorem probe_timeout_waiter {row out : conn.Conn B E} {now : U64} {ended : Bool}
    (probes : probing row = true)
    (run : output.Conn.probe_timeout iR iM eR eM row now = ok (ended, out)) : TimerWaiter out row := by
  obtain ⟨counted, count, rfl⟩ := (probe_timeout_effect iR iM eR eM probes now ended out).mp run
  rcases count with _ | ⟨_, count⟩
  · timer_waiter
  cases count with
  | listen _ _ state back listen =>
    obtain ⟨held, listens⟩ := passive_back_to_listen_frame listen back (.inr state)
    exact ⟨held, .inr (.inr ⟨state, listens⟩)⟩
  | close _ _ _ _ _ _ _ close => exact close_row_timer close (close_row_of close rfl rfl rfl)
  | goOn => timer_waiter

private theorem tick_waiter_step {row out : conn.Conn B E} {now : U64}
    (run : output.Conn.tick iR iM eR eM row now = ok out) :
    TimerWaiter out row := by
  cases tick_to_run iR iM eR eM run with
  | quiet => timer_waiter
  | time_wait_close _ _ close => exact close_row_timer close (close_row_of close rfl rfl rfl)
  | fin_wait_2_deleted _ _ _ delete =>
    rw [flush_and_close_eq] at delete
    exact close_row_timer delete (close_row_of delete rfl rfl rfl)
  | idle_closed _ _ _ idle => exact idle_due_waiter idle
  | timers _ _ _ idle retrans tail =>
    have prior := retrans.waiter_eq.trans (idle_due_waiter idle)
    cases tail with
    | not_due | persist_due => exact prior
    | probing _ _ probes tail =>
      cases tail with
      | early => exact prior
      | ended _ timeout | owed _ timeout =>
        have probed := probe_timeout_waiter probes timeout
        exact probed.trans prior

theorem tick_waiter {row out : conn.Conn B E} {now : U64}
    (run : output.Conn.tick iR iM eR eM row now = ok out) :
    Keeps out row :=
  (tick_waiter_step run).1

/-- A tick preserves the resolution marker unless it closes the connection or returns it to LISTEN. -/
theorem tick_marker {row out : conn.Conn B E} {now : U64}
    (run : output.Conn.tick iR iM eR eM row now = ok out) :
    out.incarnation.wait_v6 = row.incarnation.wait_v6 ∨
      out.incarnation.state = .Closed ∨ out.incarnation.state = .Listen :=
  (tick_waiter_step run).2.imp (·.2.1) (fun ended => ended.imp_right And.right)

/-- A tick keeps the state and the ends unless it closes the connection or returns it to LISTEN. -/
theorem tick_ends {row out : conn.Conn B E} {now : U64}
    (run : output.Conn.tick iR iM eR eM row now = ok out) :
    (out.incarnation.state = row.incarnation.state ∧ out.incarnation.ends = row.incarnation.ends) ∨
      out.incarnation.state = .Closed ∨ out.incarnation.state = .Listen :=
  (tick_waiter_step run).2.imp (fun same => ⟨same.1, same.2.2⟩) (·.imp_right And.right)

/-- A tick of an active opening closes it or keeps its state and address lookup. -/
theorem tick_syn_sent_marker {row out : conn.Conn B E} {now : U64}
    (run : output.Conn.tick iR iM eR eM row now = ok out) (opening : row.incarnation.state = .SynSent) :
    out.incarnation.state = .Closed ∨
      (out.incarnation.state = .SynSent ∧ out.incarnation.wait_v6 = row.incarnation.wait_v6) := by
  rcases (tick_waiter_step run).2 with ⟨same, marker, _⟩ | closed | ⟨prior, _⟩
  · exact .inr ⟨same.trans opening, marker⟩
  · exact .inl closed
  · cases prior.symm.trans opening

#print axioms tick_waiter

end TcpEffect
