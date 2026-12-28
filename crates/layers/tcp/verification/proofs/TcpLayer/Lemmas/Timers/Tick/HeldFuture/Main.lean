import TcpLayer.Lemmas.Timers.Tick.Calm.ProbePast
import TcpLayer.Lemmas.Timers.Tick.HeldFuture.TickEcnDeferredNotDueStep
import TcpLayer.Lemmas.Timers.Tick.Probe.Step

/-! # The two steps of a tick that releases an ECN timer hold before the first segment went

`HeldReleased row main now`: `main` is the row the release and the tail leave, before the
probe step, when a first segment still waits and its restored deadline is not reached.
`tick_held_future_main`: the tick is that step and then the probe step. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickSlot
open TcpLayerTopTimersTickCalmIdle
open TcpLayerTopTimersTickEcnShape (TickEcnRelease)
open TcpLayerTopTimersTickProbe (ProbeStep ProbeReady probeStep_of_tail)

set_option autoImplicit false

namespace TcpLayerTopTimersTickHeldFuture

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- `main` is `row` with its idle deadlines set again (`idle`), the hold released and the
waiting segment's deadline restored (`ready`), and the tail's timers. -/
def HeldReleased (iR : core.convert.AsRef Bf (Slice U8)) (iM : core.convert.AsMut Bf (Slice U8))
    (eR : core.convert.AsRef Rn (Slice assemble.Run))
    (eM : core.convert.AsMut Rn (Slice assemble.Run)) (row main : conn.Conn Bf Rn) (now : U64) :
    Prop :=
  ∃ (idle ready : conn.Conn Bf Rn) (deadline : U64) (ack : Bool) (ackAt persist wake : U64),
    IdleKept ({ row with now := now, owes := true } : conn.Conn Bf Rn) idle now ∧
    deadline.val = min (row.retrans.retry_since.val + row.rtt.rto.val) seq.FAR.val ∧
    conn.Conn.refresh_cold_mask iR iM eR eM
      { idle with
        incarnation.ecn.timer_hold := false,
        incarnation.timers.retransmit := deadline } = ok ready ∧
    (if ready.timers.ack.val ≤ now.val ∧ ready.timers.ack.val < seq.FAR.val
      then ack = true ∧ ackAt = seq.FAR
      else ack = ready.ack_owed ∧ ackAt = ready.timers.ack) ∧
    (persist = seq.FAR ∧ TcpLayerNothingLeft.Stopped ready ∨ persist = ready.timers.persist) ∧
    wake.val = min ready.timers.retransmit.val
      (min ackAt.val (min ready.timers.time_wait.val (min persist.val ready.timers.idle.val))) ∧
    main = { ready with
      incarnation.ack_owed := ack,
      incarnation.timers := { ready.timers with ack := ackAt, persist := persist, wake := wake } }

/-- The release keeps the time of a probe. -/
theorem HeldReleased.probePast {iR : core.convert.AsRef Bf (Slice U8)} {iM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {row main : conn.Conn Bf Rn} {now at_ : U64} (released : HeldReleased iR iM eR eM row main now)
    (past : ProbePast at_ row) : ProbePast at_ main := by
  obtain ⟨_, _, _, _, _, _, _, kept, _, refreshed, _, persists, _, rfl⟩ := released
  obtain ⟨_, masked, _⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec iR iM eR eM _
  obtain rfl := TcpLayerScoreboard.ok_inj (refreshed.symm.trans masked)
  exact past.idle_kept kept (persists.imp_left And.left)

/-- The tick that releases a hold before the restored deadline is the release and then the
probe step. -/
theorem tick_held_future_main {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {row after : conn.Conn Bf Rn} {now : U64}
    (inv : SlotInv laws config key cookieKey deviceMtu cs l clk ro ao i row)
    (clock : now = clk) (release : TickEcnRelease row now)
    (pending : row.retrans.first_handoff = .Deferred)
    (notDue : ¬ (row.retrans.retry_since.val + row.rtt.rto.val ≤ now.val ∧
      row.retrans.retry_since.val + row.rtt.rto.val < seq.FAR.val))
    (notTw : row.state ≠ .TimeWait)
    (run : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row now = ok after) :
    ∃ main, HeldReleased mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row main now ∧
      ProbeStep mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst
        (row.timers.persist.val ≤ now.val ∧ row.timers.persist.val < seq.FAR.val)
        main now after ∧
      (TcpEffect.probing main = true →
        TcpLayerTopRowReads.FinPastIss row → ProbeReady main now) := by
  obtain ⟨four, idle, ready, deadline, ack, ackAt, persist, wake, kept, deadlineAt, refreshed, acks,
    persists, wakes, plain, probes⟩ :=
    tick_ecn_deferred_not_due_step _ _ _ _ inv clock release pending notDue run
  have fields := idleKept_fields kept
  obtain ⟨mask, masked, _⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    { idle with
      incarnation.ecn.timer_hold := false,
      incarnation.timers.retransmit := deadline }
  have readyEq := TcpLayerScoreboard.ok_inj (refreshed.symm.trans masked)
  have dueSame : (ready.timers.persist.val ≤ now.val ∧ ready.timers.persist.val < seq.FAR.val) ↔
      (row.timers.persist.val ≤ now.val ∧ row.timers.persist.val < seq.FAR.val) := by
    have same : ready.timers.persist = row.timers.persist := by
      rw [readyEq]; exact fields.timers_persist
    rw [same]
  have state : ready.incarnation.state = row.state := by rw [readyEq]; exact fields.state
  have send : ready.incarnation.send = row.send := by rw [readyEq]; exact fields.send
  refine ⟨_, ⟨idle, ready, deadline, ack, ackAt, persist, wake, kept, deadlineAt, refreshed, acks,
      persists, wakes, rfl⟩,
    probeStep_of_tail (acked := { ready with
        incarnation.ack_owed := ack, incarnation.timers := { ready.timers with ack := ackAt } })
      (fun _ opening => ?_) dueSame.2 persists (fun quiet => plain fun due => quiet (dueSame.1 due))
      (fun due => probes (dueSame.2 due)), fun _ finPast => ?_⟩
  · change ready.incarnation.send.una.val ≤ ready.incarnation.send.iss.val
    rw [send]
    exact Nat.le_of_eq (congrArg UScalar.val
      ((inv.syn_una_iss_sync four).1 (state ▸ opening)))
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change ready.now = now
      rw [readyEq]; exact fields.now
    · change HasFourTuple ready.incarnation.state
      rw [state]; exact four
    · change ready.incarnation.state ≠ .TimeWait
      rw [state]; exact notTw
    · change ready.owes = true
      rw [readyEq]; exact fields.owes
    · intro _
      change ∀ at' : U64, ready.incarnation.send.fin = conn.Fin.Sent at' →
        ready.incarnation.send.iss.val < at'.val ∧ at'.val < ready.incarnation.send.max.val
      rw [send]; exact finPast four

#print axioms tick_held_future_main

end TcpLayerTopTimersTickHeldFuture
