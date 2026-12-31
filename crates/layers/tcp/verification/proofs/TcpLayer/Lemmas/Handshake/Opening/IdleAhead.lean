import TcpLayer.Effect.Alive.UserTimeoutAfterExpiry
import TcpLayer.Lemmas.Timers.Tick.Calm.Idle
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Handshake.SynRecv.Due.RowsEquivSteps
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple

/-! # The idle timer of a connection that is opening

No keep-alive runs before ESTABLISHED, so the idle timer of a SYN-SENT or
SYN-RECEIVED row is its user timeout (`opening_idle_eq`), which runs while the
SYN is out or waits to go (`opening_undelivered`). A tick that leaves the
row open leaves that timer ahead, and with it every timer (`opening_quiet_after`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopRowsInvPlus
open TcpLayerTopHandshakeSynRecvDuePlus (far_or_gt_of_not_due synRecv_stay_not_due_of_timers)

set_option autoImplicit false

namespace TcpLayerTopHandshakeOpening

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}

/-- The idle test that does not close the row changes nothing its user timeout reads. -/
theorem idleKept_timeoutReads {B E : Type} {row idleRow : conn.Conn B E} {now : U64} {at_ : Nat}
    (kept : TcpLayerTopTimersTickCalmIdle.IdleKept
      ({ row with now := now, owes := true } : conn.Conn B E) idleRow now) :
    TcpEffect.TimeoutReadsKept row idleRow at_ := by
  rcases kept with rfl | ⟨_, _, rfl, rearmed⟩
  · exact ⟨rfl, rfl, fun _ _ => .inl rfl⟩
  · rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> exact ⟨rfl, rfl, fun _ _ => .inl rfl⟩

/-- The idle test that does not close the row leaves its user timeout while a segment waits for delivery. -/
theorem idleKept_user_timeout_at {B E : Type} {row idleRow : conn.Conn B E} {now : U64}
    (waits : TcpEffect.undelivered row = true)
    (exact_ : row.idle = conn.Idle.On → row.user_timeout_at.val = userTimeoutDeadline row)
    (kept : TcpLayerTopTimersTickCalmIdle.IdleKept
      ({ row with now := now, owes := true } : conn.Conn B E) idleRow now) :
    idleRow.user_timeout_at = row.user_timeout_at := by
  rcases kept with rfl | ⟨_, _, rfl, rearmed⟩
  · rfl
  refine UScalar.eq_of_val_eq (rearmed.user_timeout_val.trans (Eq.trans ?_ (exact_ rearmed.idle_on).symm))
  have still (next : conn.Conn B E) (send : next.incarnation.send = row.incarnation.send)
      (retrans : next.incarnation.retrans = row.incarnation.retrans) : TcpEffect.undelivered next = true := by
    rw [← waits]; unfold TcpEffect.undelivered; rw [send, retrans]
  rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩
  · rfl
  all_goals
    unfold userTimeoutDeadline
    simp only [TcpEffect.owedAckRow, waits, still, ↓reduceIte]
    rfl

theorem opening_idle_eq {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {slot : Usize} {row : conn.Conn Bf Rn}
    (nb : NotBeforeInv deviceMtu mem laws s cs l) (selected : SlotSome mem s slot row)
    (opening : row.state = .SynSent ∨ row.state = .SynReceived) :
    row.timers.idle = row.user_timeout_at := by
  obtain ⟨idle, _, off, on, _⟩ := nb.idle_deadlines_exact slot row selected
  have noKeepAlive : row.keep_alive_at.val = seq.FAR.val := by
    cases status : row.idle with
    | Off => rw [(off status).1]
    | On => rw [(on status).1]; rcases opening with is | is <;> simp [keepAliveDeadline, is]
  exact UScalar.eq_of_val_eq
    (by rw [idle, noKeepAlive, Nat.min_eq_right (TcpLayerTopTimersTickRow.u64_val_le_far _)])

theorem opening_idle_ahead {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {slot : Usize} {row current : conn.Conn Bf Rn} {now : U64}
    (nb : NotBeforeInv deviceMtu mem laws s cs l) (selected : SlotSome mem s slot current)
    (opening : current.state = .SynSent ∨ current.state = .SynReceived)
    (open_ : TcpLayerTopTimersTickCalmIdle.IdleNoClose row now)
    (same : current.user_timeout_at = row.user_timeout_at) :
    current.timers.idle = seq.FAR ∨ now.val < current.timers.idle.val := by
  rw [opening_idle_eq nb selected opening, same]
  exact far_or_gt_of_not_due open_.1

/-- An armed user timeout means a segment that went or waits to go: no probe is
unanswered before ESTABLISHED. -/
theorem opening_undelivered {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {slot : Usize} {row : conn.Conn Bf Rn}
    (rows : RowsInvPlus mem laws config key cookieKey deviceMtu s cs l)
    (nb : NotBeforeInv deviceMtu mem laws s cs l) (selected : SlotSome mem s slot row)
    (opening : row.state = .SynSent ∨ row.state = .SynReceived)
    (armed : row.user_timeout_at ≠ seq.FAR) : TcpEffect.undelivered row = true := by
  obtain ⟨_, four, waiting⟩ := nb.user_timeout_valid slot row selected armed
  obtain ⟨_, last, _, _⟩ := TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc rows.1 selected four
  refine waiting.resolve_right fun probes => ?_
  rw [((rows.reads selected last).syn_timers_quiet opening).2.2] at probes
  exact absurd probes.2 (by decide)

theorem opening_quiet_after {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s after : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)} {l l' : List (CallsEv Msg)}
    {slot : Usize} {row current : conn.Conn Bf Rn} {now : U64}
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (nb : NotBeforeInv deviceMtu mem laws s cs l) (selected : SlotSome mem s slot row)
    (rows' : RowsInvPlus mem laws config key cookieKey deviceMtu after cs' l')
    (nb' : NotBeforeInv deviceMtu mem laws after cs' l') (selected' : SlotSome mem after slot current)
    (opening : row.state = .SynSent ∨ row.state = .SynReceived)
    (notDue : ¬ (row.user_timeout_at.val ≤ now.val ∧ row.user_timeout_at.val < seq.FAR.val))
    (kept : TcpEffect.TimeoutReadsKept row current now.val)
    (timer : ¬ (current.timers.retransmit.val ≤ now.val ∧ current.timers.retransmit.val < seq.FAR.val)) :
    ¬ (current.timers.wake.val ≤ now.val ∧ current.timers.wake < seq.FAR) ∧
      current.incarnation.tw_at_far = false := by
  have opening' : current.state = .SynSent ∨ current.state = .SynReceived := by
    rwa [show current.state = row.state from congrArg Prod.fst kept.reads]
  have issUna {host : Tcp M Bf Rn Rw Ow} {cs l} {r : conn.Conn Bf Rn}
      (held : RowsInv mem laws config key cookieKey deviceMtu host cs l) (at_ : SlotSome mem host slot r)
      (early : r.state = .SynSent ∨ r.state = .SynReceived) (four : HasFourTuple r.state) :
      r.send.iss.val ≤ r.send.una.val :=
    (congrArg UScalar.val ((held.syn_una_iss_sync slot r at_ four).1 early)).ge
  have four' : HasFourTuple current.state := by rcases opening' with is | is <;> rw [is] <;> trivial
  obtain ⟨_, last, _, _⟩ := TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc rows'.1 selected' four'
  obtain ⟨ack, persist, _⟩ := (rows'.reads selected' last).syn_timers_quiet opening'
  obtain ⟨timeWait, far⟩ := nb'.time_wait_only slot current selected'
    (by unfold ClosingTimerInactive; rcases opening' with is | is <;> simp [is])
  refine ⟨synRecv_stay_not_due_of_timers (nb'.timers_wake_eq slot current selected')
    (far_or_gt_of_not_due timer) (.inl ack) timeWait (.inl persist) ?_, far⟩
  rw [opening_idle_eq nb' selected' opening']
  by_cases armed : current.user_timeout_at = seq.FAR
  · exact .inl armed
  have waits := opening_undelivered rows' nb' selected' opening' armed
  have on : current.incarnation.idle = .On := by
    cases status : current.incarnation.idle with
    | On => rfl
    | Off => exact absurd ((nb'.idle_deadlines_exact slot current selected').2.2.1 status).2.1 armed
  have four : HasFourTuple row.state := by rcases opening with is | is <;> rw [is] <;> trivial
  have exactly := ((nb.idle_deadlines_exact slot row selected).2.2.2.1 (kept.idle.symm.trans on)).2
  have exactly' := ((nb'.idle_deadlines_exact slot current selected').2.2.2.1 on).2
  rw [← TcpLayerTopTimersTickRow.userTimeoutAt_val_eq row (issUna rows selected opening)] at exactly
  rw [← TcpLayerTopTimersTickRow.userTimeoutAt_val_eq current (issUna rows'.1 selected' opening')] at exactly'
  have later := TcpEffect.userTimeoutAt_after_tick kept on waits (by rw [← exactly]; omega)
    fun finite => Nat.lt_of_not_le fun come => timer ⟨come, finite⟩
  rw [← exactly'] at later
  exact far_or_gt_of_not_due (by omega)

end TcpLayerTopHandshakeOpening
