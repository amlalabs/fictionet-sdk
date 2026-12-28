import TcpLayer.Lemmas.Handshake.Opening.IdleAhead
import TcpLayer.Lemmas.Timers.Tick.DeferredReceipt.R2.Abort

/-! # The tick of a connection whose SYN waits to go

A due tick that leaves a SYN-SENT or SYN-RECEIVED row open leaves no timer due
at its time (`opening_after_tick`), and a retry of the put-off segment below R2
is such a tick (`opening_after_deferred_retry`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopRowsInvPlus
open TcpLayerTopTimersTickRtoOk
open TcpLayerArrive (ok_inj)

set_option autoImplicit false

namespace TcpLayerTopHandshakeOpening

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}
  {s after : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
  {l events : List (CallsEv Msg)} {h : List LayerEv}
  {slot : Usize} {row : conn.Conn Bf Rn} {closed : Bool}

theorem opening_after_tick {extra : conn.Conn Bf Rn → Prop}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (nb : NotBeforeInv deviceMtu mem laws s cs l) (due : DueInv deviceMtu mem laws s cs l)
    (selected : SlotSome mem s slot row)
    (opening : row.state = .SynSent ∨ row.state = .SynReceived)
    (wake : row.timers.wake.val ≤ s.clock.val ∧ row.timers.wake.val < seq.FAR.val)
    (notDue : ¬ (row.user_timeout_at.val ≤ s.clock.val ∧ row.user_timeout_at.val < seq.FAR.val))
    (fields : ∀ {current : conn.Conn Bf Rn},
      output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row s.clock = ok current →
      current.now = s.clock ∧ current.send = row.send ∧ current.ends = row.ends ∧ extra current ∧
      TcpEffect.TimeoutReadsKept row current s.clock.val ∧
      ¬ (current.timers.retransmit.val ≤ s.clock.val ∧ current.timers.retransmit.val < seq.FAR.val))
    (tick : Tcp.tick_row_for_take mem s slot s.clock = ok (closed, after))
    (out : TcpLayerTopTimersTickRelOut.TickRowOut mem laws config key cookieKey deviceMtu s l h slot row
      s.clock closed after)
    (rows' : RowsInvPlus mem laws config key cookieKey deviceMtu after cs' (l ++ events))
    (nb' : NotBeforeInv deviceMtu mem laws after cs' (l ++ events)) :
    closed = false ∧ after.clock = s.clock ∧
      ∃ current, SlotSome mem after slot current ∧
        current.state = row.state ∧ current.now = s.clock ∧
        current.send = row.send ∧ current.ends = row.ends ∧ extra current ∧
        ¬ (current.timers.wake.val ≤ s.clock.val ∧ current.timers.wake < seq.FAR) ∧
        current.incarnation.tw_at_far = false := by
  have inv := TcpLayerTopTimersTickSlot.slotInv_of_invs rel.clock_inv rel.host_queue rows nb due selected
  obtain ⟨ticked, back, _, _, run, read, tick', answer, installed⟩ :=
    TcpLayerTopTimersTickRelCalm.tick_row_for_take_due_exists s s.clock inv selected (.inl wake)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj (tick.symm.trans tick'))
  obtain ⟨now', send', ends', extra', kept, timer⟩ := fields run
  have state' : ticked.state = row.state := congrArg Prod.fst kept.reads
  obtain ⟨_, _, _, _, frame, _, current, occupied, _, _⟩ := out
  obtain rfl : current = ticked := by
    obtain ⟨_, observed⟩ := laws.rows.2.1 s.rows slot row back read ticked
    obtain ⟨_, _, _, readCurrent⟩ := occupied
    rw [installed] at readCurrent
    change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some ticked)) slot =
      ok (some current) at readCurrent
    rw [observed slot, ite_eq_left rfl] at readCurrent
    exact (Option.some.inj (ok_inj readCurrent)).symm
  have opening' := state'.symm ▸ opening
  exact ⟨by rw [answer]; rcases opening' with is | is <;> rw [is] <;> rfl, frame.clock, current, occupied,
    state', now', send', ends', extra',
    opening_quiet_after rows nb selected rows' nb' occupied opening notDue kept timer⟩

theorem opening_after_deferred_retry
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (nb : NotBeforeInv deviceMtu mem laws s cs l) (due : DueInv deviceMtu mem laws s cs l)
    (selected : SlotSome mem s slot row)
    (opening : row.state = .SynSent ∨ row.state = .SynReceived)
    (retry : TickDeferredDue row s.clock ∨
      (TickHeldDeferred row s.clock ∧ DeferredDeadlineDue row s.clock))
    (notR2 : ¬ TcpLayerTopTimersTickRtoShape.RtoR2Hit row s.clock)
    (tick : Tcp.tick_row_for_take mem s slot s.clock = ok (closed, after))
    (out : TcpLayerTopTimersTickRelOut.TickRowOut mem laws config key cookieKey deviceMtu s l h slot row
      s.clock closed after)
    (rows' : RowsInvPlus mem laws config key cookieKey deviceMtu after cs' (l ++ events))
    (nb' : NotBeforeInv deviceMtu mem laws after cs' (l ++ events)) :
    closed = false ∧ after.clock = s.clock ∧
      ∃ current, SlotSome mem after slot current ∧
        current.state = row.state ∧ current.now = s.clock ∧
        current.send = row.send ∧ current.ends = row.ends ∧
        ¬ (current.timers.wake.val ≤ s.clock.val ∧ current.timers.wake < seq.FAR) ∧
        current.incarnation.tw_at_far = false := by
  have inv := TcpLayerTopTimersTickSlot.slotInv_of_invs rel.clock_inv rel.host_queue rows nb due selected
  obtain ⟨kept, clock, current, occupied, state, now, send, ends, _, quiet, far⟩ :=
    opening_after_tick (extra := fun _ => True) rel rows nb due selected opening
      (retry.elim (·.wake_due) (·.1.1.wake_due)) (retry.elim (·.idle_kept) (·.1.1.idle_kept)).1
      (fun run => by
        obtain ⟨now, send, ends, reads, timer⟩ :=
          TcpLayerTopTimersTickDeferredReceipt.deferred_retry_waiting_fields inv rfl opening retry notR2 run
        exact ⟨now, send, ends, trivial, reads, timer⟩)
      tick out rows' nb'
  exact ⟨kept, clock, current, occupied, state, now, send, ends, quiet, far⟩

end TcpLayerTopHandshakeOpening
