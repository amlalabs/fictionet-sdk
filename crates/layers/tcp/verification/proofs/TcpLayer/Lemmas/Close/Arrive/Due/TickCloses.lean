import TcpLayer.Effect.Alive.UndeliveredSince
import TcpLayer.Lemmas.Close.Arrive.Fin.LastAckUnacked
import TcpLayer.Lemmas.Timers.Tick.Calm.Main
import TcpLayer.Lemmas.Timers.Tick.Ecn.Main
import TcpLayer.Lemmas.Timers.Tick.HeldFuture.Main
import TcpLayer.Lemmas.Timers.Tick.Probe.Host
import TcpLayer.Lemmas.Timers.Tick.Rel.Calm
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.RetransmitsOfPlan

/-! # Why the tick of an arrival closes its row

`TickCloses`: what is true of a row outside TIME-WAIT whose tick closes it, when it is not a
released FIN-WAIT-2 row at its deadline. `tick_closes` reads it off the closing tick: the idle
close, octets outstanding, a deferred first segment whose retry is due, or, when the main step
closes nothing, unanswered probes of the closed window (`probeKept_of_*` carry what the probe
step reads back to the row before the tick).

`idle_close_control_guard` and `lastAck_una_lt_max` are the facts of two causes. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTickRowForTake TcpLayerTopTimersTickSlot
open TcpLayerTopTimersTickRow (idleUtAtFar IdleCloseDue)
open TcpLayerTopTimersTickRtoOk (TickDeferredDue TickHeldDeferred DeferredDeadlineDue)
open TcpLayerTopTimersTickCalmIdle (IdleNoClose idleKept_fields)
open TcpLayerTopTimersTickCalm (PlainMain tick_plain_main)
open TcpLayerTopTimersTickEcnMain (EcnReleased tick_ecn_main)
open TcpLayerTopTimersTickEcnShape (TickEcnRelease)
open TcpLayerTopTimersTickHeldFuture (HeldReleased tick_held_future_main)
open TcpLayerTopTimersTickProbe (ProbeStep)
open TcpLayerTopTimersTickRelOut (stateClosed_iff)
open TcpLayerRetransmitTimeout (since zeroWindow r2Due)
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

namespace TcpLayerTopCloseArriveClosingDueClose

section
variable {Bf Rn : Type}

/-- The waiting-deferred-first-send conditions under which `output.Conn.tick`
enters `output.Conn.retransmit_timeout` with `SND.UNA = SND.MAX`: either the
retransmission timer fires with no ECN hold (`TickDeferredDue`), or an ECN
timer hold releases a retained first handoff whose restored deadline is already
reached (`TickHeldDeferred ∧ DeferredDeadlineDue`). -/
def ClosingDeferredDue (row : conn.Conn Bf Rn) (eff : U64) : Prop :=
  TickDeferredDue row eff ∨ (TickHeldDeferred row eff ∧ DeferredDeadlineDue row eff)

/-- The row probes the peer's closed window, and its probes go unanswered. -/
def ProbesUnanswered (row : conn.Conn Bf Rn) : Prop :=
  TcpEffect.probing row = true ∧ TcpEffect.undeliveredSince row ≠ seq.FAR

/-- The causes of a closing tick outside TIME-WAIT, but for a released FIN-WAIT-2 row's
deadline. -/
def TickCloses (row : conn.Conn Bf Rn) (eff : U64) : Prop :=
  IdleCloseDue row eff ∨ row.send.una.val < row.send.max.val ∨ ClosingDeferredDue row eff ∨ ProbesUnanswered row

/-- What the probe step reads of the row that the main step kept. -/
structure ProbeKept (row main : conn.Conn Bf Rn) : Prop where
  state : main.state = row.state
  send : main.incarnation.send = row.incarnation.send
  buffer : main.send_buffer.len = row.send_buffer.len
  retrans : main.retrans = row.retrans

variable {iR : core.convert.AsRef Bf (Slice U8)} {iM : core.convert.AsMut Bf (Slice U8)}
  {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
  {row main : conn.Conn Bf Rn} {now : U64}

theorem probeKept_of_plain (plain : PlainMain row main now) : ProbeKept row main := by
  rcases plain with rfl | ⟨idle, _, _, _, _, kept, _, _, _, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · have fields := idleKept_fields kept
    exact ⟨fields.state, fields.send, congrArg (·.len) fields.send_buffer, fields.retrans⟩

theorem probeKept_of_ecn (released : EcnReleased iR iM eR eM row main now) : ProbeKept row main := by
  obtain ⟨idle, ready, _, _, _, _, kept, refreshed, _, _, _, rfl⟩ := released
  have fields := idleKept_fields kept
  obtain ⟨mask, masked, _⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec iR iM eR eM
    { idle with
      incarnation.timers := { idle.timers with retransmit := seq.FAR },
      incarnation.ecn := TcpLayerTier1.releasedEcn idle }
  obtain rfl := ok_inj (refreshed.symm.trans masked)
  exact ⟨fields.state, fields.send, congrArg (·.len) fields.send_buffer, fields.retrans⟩

theorem probeKept_of_held (released : HeldReleased iR iM eR eM row main now) :
    ProbeKept row main := by
  obtain ⟨idle, ready, deadline, _, _, _, _, kept, _, refreshed, _, _, _, rfl⟩ := released
  have fields := idleKept_fields kept
  obtain ⟨mask, masked, _⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec iR iM eR eM
    { idle with
      incarnation.ecn.timer_hold := false,
      incarnation.timers.retransmit := deadline }
  obtain rfl := ok_inj (refreshed.symm.trans masked)
  exact ⟨fields.state, fields.send, congrArg (·.len) fields.send_buffer, fields.retrans⟩

/-- A probe step that closes the row found its probes unanswered. -/
theorem probesUnanswered_of_closes {due : Prop} {after : conn.Conn Bf Rn}
    (kept : ProbeKept row main) (step : ProbeStep iR iM eR eM due main now after)
    (live : row.state ≠ .Closed) (closed : after.state = .Closed) :
    ProbesUnanswered row := by
  cases step with
  | none | early | owed => exact absurd (kept.state.symm.trans closed) live
  | closed _ probing _ _ _ ends =>
    have probes := (TcpEffect.probing_frame kept.send kept.buffer).symm.trans probing
    refine ⟨probes, fun far => ?_⟩
    obtain ⟨window, -, past, -⟩ := TcpEffect.probing_iff.mp probes
    have began : since main = seq.FAR := by
      unfold since zeroWindow
      unfold TcpEffect.undeliveredSince at far
      rw [ite_eq_left ⟨window, past⟩] at far
      rw [kept.send, congrArg (·.probe_since) kept.retrans, far, window,
        decide_eq_true (p := ¬ _) fun same => past.ne (congrArg UScalar.val same).symm]
      rfl
    unfold r2Due at ends
    simp [began] at ends

end

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type}

/-- On any related `LAST-ACK` slot, our FIN has been emitted and is not yet
acknowledged (`lastAck_fin_position`), so `SND.UNA < SND.MAX` holds. -/
theorem lastAck_una_lt_max
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (slot : SlotSome mem s i row) (state : row.state = .LastAck) :
    row.send.una.val < row.send.max.val := by
  obtain ⟨_, reads, rows, _⟩ := rel.witness
  exact TcpLayerTopCloseArriveFinAckRfc.lastAck_unacked reads rows slot state

/-- A row whose user timeout is reached knows since when it waits. -/
theorem began_of_userTimeoutDeadline {row : conn.Conn Bf Rn} (four : HasFourTuple row.state)
    (notTw : row.state ≠ .TimeWait) (syn : TcpEffect.halfOpenPassive row = true → row.send.una = row.send.iss)
    (waiting : TcpEffect.undelivered row = true) (finite : userTimeoutDeadline row < seq.FAR.val) :
    TcpEffect.undeliveredSince row ≠ seq.FAR := by
  intro far
  have retry (half : TcpEffect.halfOpenPassive row = true) : row.incarnation.retrans.retry_since = seq.FAR :=
    (TcpEffect.undeliveredSince_of_syn (syn half)).symm.trans far
  rw [userTimeoutDeadline_of_hasFourTuple row four notTw, ite_eq_left waiting, far] at finite
  split_ifs at finite with _ _ half
  all_goals first | omega | (rw [retry half] at finite; omega)

/-- What waits when the user timeout or the keep-alive probes close a related row: octets outstanding, a first
segment that the layer below put off, a peer that the keep-alive asks, or unanswered probes of the closed window. -/
theorem idle_close_control_guard
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn} {eff : U64}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (slot : SlotSome mem s i row) (four : HasFourTuple row.state) (notTw : row.state ≠ .TimeWait)
    (idle : IdleCloseDue row eff) :
    row.send.una.val < row.send.max.val ∨ row.retrans.first_handoff = .Deferred ∨
      ((row.user_timeout_ms ≠ seq.FAR ∨ 2 ≤ row.probes_unanswered.val) ∧ row.keep_alive_ms ≠ seq.FAR) ∨
      ProbesUnanswered row := by
  obtain ⟨_, _, rows, notBefore, dueBefore⟩ := rel.witness
  have inv := slotInv_of_invs rel.clock_inv rel.host_queue rows notBefore dueBefore slot
  obtain ⟨_, _, matched, _⟩ := (inv.slot_wf.connected four).matched
  have waits (waiting : TcpEffect.undelivered row = true) (began : TcpEffect.undeliveredSince row ≠ seq.FAR) :
      row.send.una.val < row.send.max.val ∨ row.retrans.first_handoff = .Deferred ∨
        ((row.user_timeout_ms ≠ seq.FAR ∨ 2 ≤ row.probes_unanswered.val) ∧ row.keep_alive_ms ≠ seq.FAR) ∨
        ProbesUnanswered row :=
    (TcpEffect.undelivered_iff.mp waiting).imp_right (Or.imp_right fun probed =>
      .inr ⟨(matched.window_probe_sync.asks four notTw).probing (.inl probed), began⟩)
  obtain ⟨least, _, off, on, _⟩ := inv.idle_deadlines_exact
  rcases idle with (⟨_, finite⟩ | far) | abort
  · have armed : row.user_timeout_at ≠ seq.FAR := fun off => by
      rw [off] at finite
      exact Nat.lt_irrefl _ finite
    obtain ⟨set_, _, waiting | ⟨keepAlive, _⟩⟩ := inv.user_timeout_valid armed
    · have idleOn : row.idle = .On := by
        cases idle : row.idle with
        | On => rfl
        | Off => exact absurd (off idle).2.1 armed
      exact waits waiting (began_of_userTimeoutDeadline four notTw
        (fun half => (inv.syn_una_iss_sync four).1 (.inr ((TcpEffect.halfOpenPassive_iff row).mp half).1))
        waiting ((on idleOn).2 ▸ finite))
    · exact .inr (.inr (.inl ⟨.inl set_, keepAlive⟩))
  · obtain ⟨rfl, set_, _, _, _, _, waiting, passed⟩ := far
    have positive := (inv.slot_wf.user_timeout_ms_ok.resolve_left fun off =>
      set_.ne (congrArg UScalar.val off)).1
    refine waits waiting fun since => ?_
    change 1 ≤ row.settings.user_timeout_ms.val at positive
    rw [since] at passed
    omega
  · have interval := (TcpLayerTopTimersTickRow.keepAliveAbortRow_info row eff abort
      ⟨least, fun idle => ⟨(off idle).1, (off idle).2.1⟩, on⟩).2.2.2.2.2.1
    exact .inr (.inr (.inl ⟨.inr (inv.slot_wf.keep_alive_probes_ok.1.trans abort.2.2.2), interval⟩))

/-- **The causes of a closing tick.** -/
theorem tick_closes
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Array U8 32#usize}
    {s after : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn} {eff : U64}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) (clock : s.clock = eff)
    (slot : SlotSome mem s i row)
    (four : HasFourTuple row.state) (notTw : row.state ≠ .TimeWait)
    (tick : Tcp.tick_row_for_take mem s i eff = ok (true, after)) :
    TcpEffect.isFinWait2Due row eff = true ∨
      TickCloses row eff := by
  subst clock
  obtain ⟨_, _, rows, notBefore, dueBefore⟩ := rel.witness
  have inv := slotInv_of_invs rel.clock_inv rel.host_queue rows notBefore dueBefore slot
  have live : row.state ≠ .Closed := fun closed => by rw [closed] at four; exact four
  by_cases due : TcpLayerTopTimersTickEarly.TickDue row s.clock
  swap
  · obtain ⟨_, back, read, readMut⟩ := laws.rows.1 s.rows i
    obtain ⟨_, _, _, slotRead⟩ := slot
    rw [slotRead] at read
    obtain rfl := ok_inj read
    have run : TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row s.clock
        { row with now := if s.clock > row.now then s.clock else row.now } := by
      unfold TickRun
      rw [ite_eq_right fun woken => due (woken.imp id Or.inr)]
    have spec := tick_row_for_take_spec mem s i s.clock row _ back readMut run
    exact absurd ((stateClosed_iff _).mp
      (Prod.mk.inj (ok_inj (tick.symm.trans spec))).1.symm) live
  obtain ⟨row1, _, _, _, run, _, ticked, closes, _⟩ :=
    TcpLayerTopTimersTickRelCalm.tick_row_for_take_due_exists s s.clock inv slot due
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj (tick.symm.trans ticked))
  have closed : row1.state = .Closed := (stateClosed_iff _).mp closes.symm
  have noTimeWait : ¬ TcpLayerTopTimersTickReturnRun.TwDue row s.clock := fun tw => notTw tw.1
  by_cases orphan : TcpEffect.isFinWait2Due row s.clock = true
  · exact .inl orphan
  right
  by_cases idle : IdleCloseDue row s.clock
  · exact .inl idle
  by_cases outstanding : row.send.una.val < row.send.max.val
  · exact .inr (.inl outstanding)
  by_cases deferred : ClosingDeferredDue row s.clock
  · exact .inr (.inr (.inl deferred))
  have wake := TcpLayerTopTimersTickRelCalm.finite_wake_before_close inv due noTimeWait orphan
  have open_ : IdleNoClose row s.clock := IdleNoClose.of_not_due idle
  refine .inr (.inr (.inr ?_))
  by_cases retransmit : row.timers.retransmit.val ≤ s.clock.val ∧
      row.timers.retransmit.val < seq.FAR.val
  · have held : row.ecn.timer_hold = true := by
      by_contra unheld
      exact deferred (.inl
        { time_wait_not_due := noTimeWait, wake_due := wake, idle_kept := open_,
          retransmit_due := retransmit, no_outstanding := outstanding,
          timer_unheld := Bool.eq_false_iff.mpr unheld, orphan_not_due := orphan })
    have release : TickEcnRelease row s.clock :=
      { time_wait_not_due := noTimeWait, wake_due := wake, idle_kept := open_,
        retransmit_due := retransmit, no_outstanding := outstanding, timer_held := held,
        orphan_not_due := orphan }
    cases handoff : row.retrans.first_handoff with
    | None =>
      obtain ⟨main, released, step, _⟩ := tick_ecn_main _ _ _ _ inv rfl release handoff run
      exact probesUnanswered_of_closes (probeKept_of_ecn released) step live closed
    | Deferred =>
      obtain ⟨main, released, step, _⟩ := tick_held_future_main inv rfl release handoff
        (fun reached => deferred (.inr ⟨⟨release, handoff⟩, reached⟩)) notTw run
      exact probesUnanswered_of_closes (probeKept_of_held released) step live closed
  · obtain ⟨main, plain, step, _⟩ := tick_plain_main inv four rfl
      ⟨noTimeWait, fun _ => ⟨open_.1, open_.2.1, open_.2.2, retransmit⟩, orphan⟩ run
    exact probesUnanswered_of_closes (probeKept_of_plain plain) step live closed

#print axioms lastAck_una_lt_max
#print axioms idle_close_control_guard
#print axioms tick_closes

end TcpLayerTopCloseArriveClosingDueClose
