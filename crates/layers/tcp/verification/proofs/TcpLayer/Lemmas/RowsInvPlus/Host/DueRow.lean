import TcpLayer.Lemmas.Close.Arrive.Common.RecordOwes
import TcpLayer.Lemmas.Row.Recovery.TimerRuns
import TcpLayer.Lemmas.RowsInvPlus.FinPast
import TcpLayer.Lemmas.Timers.Tick.Calm
import TcpLayer.Lemmas.Timers.Tick.Ecn.Shape.TickEcnShape
import TcpLayer.Lemmas.Timers.Tick.Rel.Calm
import TcpLayer.Lemmas.Timers.Tick.Residual.DeferredHostInputsOfRowsInvPlus

/-! # What the due timer of a row does to its record

Its main step logs nothing, or it ends a hold after an echo, or the record is one that a timer may end. The record of a
row that a tick closes is always one. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus TcpLayerTopCloseArriveCommon
open TcpLayerTopCloseArriveClosingDueClose (ProbesUnanswered idle_close_control_guard tick_closes)

set_option autoImplicit false

namespace TcpLayerTopRowsInvPlusHost

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s t : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {h : List LayerEv}
  {i : Usize} {row : conn.Conn Bf Rn}

/-- The last record of the row is one that a timer may end. -/
def RowMayEnd (laws : TcpStorageLaws mem) (deviceMtu : U32) (cs : Nat → List (Inc Msg)) (l : List (CallsEv Msg))
    (i : Usize) (row : conn.Conn Bf Rn) : Prop :=
  ∀ inc, (cs (slotRecordId i row)).getLast? = some inc →
    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row inc → MayEnd inc

/-- What a row waits for when a timer may end it. -/
private theorem rowMayEnd_of_waits (rows : RowsInvPlus mem laws config key cookieKey deviceMtu s cs l)
    (slot : SlotSome mem s i row) (four : HasFourTuple row.state) (open_ : row.state ≠ .TimeWait)
    (waits : row.send.una.val < row.send.max.val ∨ row.retrans.first_handoff = .Deferred ∨
      ((row.user_timeout_ms ≠ seq.FAR ∨ 2 ≤ row.probes_unanswered.val) ∧ row.keep_alive_ms ≠ seq.FAR) ∨
      ProbesUnanswered row) : RowMayEnd laws deviceMtu cs l i row := by
  intro inc last matched
  have connected := (rows.1.slot_wf i row slot).connected four
  have runs := fun waits => (rows.recovery slot last).timer_runs four
    (connected.una_le_next.trans connected.next_le_max) waits
  rcases waits with flight | put | alive | probes
  · exact .inr (.inl (runs (.inl flight)))
  · exact .inr (.inl (runs (.inr put)))
  · exact mayEnd_of_row four connected matched (.inl (.inr alive))
  · exact mayEnd_of_row four connected matched (.inr (.inr ⟨probes, open_, rows.finPast slot⟩))

/-- A row in TIME-WAIT may end. -/
theorem rowMayEnd_of_timeWait (four : HasFourTuple row.state) (waits : row.state = .TimeWait) :
    RowMayEnd laws deviceMtu cs l i row := fun _ _ matched =>
  .inl (by have := (matched.state_sync four).1; rwa [waits] at this)

/-- A row that a user let go in FIN-WAIT-2 may end. -/
private theorem rowMayEnd_of_orphan (rows : RowsInvPlus mem laws config key cookieKey deviceMtu s cs l)
    (slot : SlotSome mem s i row) (four : HasFourTuple row.state)
    (orphan : TcpEffect.isFinWait2Due row s.clock = true) : RowMayEnd laws deviceMtu cs l i row := by
  obtain ⟨released, state, _⟩ := TcpEffect.isFinWait2Due_iff.mp orphan
  exact fun _ _ matched => mayEnd_of_row four ((rows.1.slot_wf i row slot).connected four) matched
    (.inr (.inl ⟨released, state⟩))

/-- With nothing outstanding the retransmission timer runs for a first segment that was put off, or for a hold. -/
private theorem put_off_of_retransmit
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs
      (tcpCookieTags cookieKey))
    (rows : RowsInvPlus mem laws config key cookieKey deviceMtu s cs l) (slot : SlotSome mem s i row)
    (four : HasFourTuple row.state) (acked : ¬ row.send.una.val < row.send.max.val)
    (due : row.timers.retransmit.val < seq.FAR.val) (free : row.ecn.timer_hold = false) :
    row.retrans.first_handoff = .Deferred := by
  have connected := (rows.1.slot_wf i row slot).connected four
  have ordered := connected.una_le_next.trans connected.next_le_max
  obtain ⟨_, last, _⟩ := connected.matched
  exact (TcpLayerTopTimersTickResidual.deferredOriginFacts_of_rowsInvPlus reads rows slot last).unheld_deferred four
    (UScalar.eq_of_val_eq (by omega)) (fun far => Nat.lt_irrefl _ (far ▸ due)) free

/-- The record of a row that a tick closes is one that a timer may end. -/
theorem rowMayEnd_of_closed (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs
      (tcpCookieTags cookieKey))
    (rows : RowsInvPlus mem laws config key cookieKey deviceMtu s cs l) (slot : SlotSome mem s i row)
    (four : HasFourTuple row.state) (tick : Tcp.tick_row_for_take mem s i s.clock = ok (true, t)) :
    RowMayEnd laws deviceMtu cs l i row := by
  by_cases tw : row.state = .TimeWait
  · exact rowMayEnd_of_timeWait four tw
  have waits := rowMayEnd_of_waits rows slot four tw
  rcases tick_closes rel rfl slot four tw tick with orphan | idle | flight | (due | ⟨held, -⟩) | probes
  · exact rowMayEnd_of_orphan rows slot four orphan
  · exact waits (idle_close_control_guard rel slot four tw idle)
  · exact waits (.inl flight)
  · exact waits (.inr (.inl (put_off_of_retransmit reads rows slot four due.no_outstanding due.retransmit_due.2
      due.timer_unheld)))
  · exact waits (.inr (.inl held.2))
  · exact waits (.inr (.inr (.inr probes)))

/-- The main step of a row's due timer logs nothing, or ends its hold after an echo, or its record is one that a timer
may end. -/
theorem due_row_cases (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs
      (tcpCookieTags cookieKey))
    (rows : RowsInvPlus mem laws config key cookieKey deviceMtu s cs l)
    (notBefore : NotBeforeInv deviceMtu mem laws s cs l) (dueBefore : DueInv deviceMtu mem laws s cs l)
    (slot : SlotSome mem s i row) (due : TcpLayerTopTimersTickEarly.TickDue row s.clock) :
    TcpLayerTopTimersTickCalm.TickPlain row s.clock ∨
    (TcpLayerTopTimersTickEcnShape.TickEcnRelease row s.clock ∧ row.retrans.first_handoff = .None) ∨
    RowMayEnd laws deviceMtu cs l i row := by
  have inv := TcpLayerTopTimersTickSlot.slotInv_of_invs rel.clock_inv rel.host_queue rows.1 notBefore dueBefore slot
  have four := TcpLayerTopTimersTickRelCalm.hasFourTuple_of_due inv due
  by_cases waiting : row.state = .TimeWait
  · exact .inr (.inr (rowMayEnd_of_timeWait four waiting))
  have tw : ¬ TcpLayerTopTimersTickReturnRun.TwDue row s.clock := fun due => waiting due.1
  have waits := rowMayEnd_of_waits rows slot four waiting
  by_cases orphan : TcpEffect.isFinWait2Due row s.clock = true
  · exact .inr (.inr (rowMayEnd_of_orphan rows slot four orphan))
  by_cases idle : TcpLayerTopTimersTickRow.IdleCloseDue row s.clock
  · exact .inr (.inr (waits (idle_close_control_guard rel slot four waiting idle)))
  have quiet := TcpLayerTopTimersTickCalmIdle.IdleNoClose.of_not_due idle
  by_cases retransmit : row.timers.retransmit.val ≤ s.clock.val ∧ row.timers.retransmit.val < seq.FAR.val
  swap
  · exact .inl ⟨tw, fun _ => ⟨quiet.1, quiet.2.1, quiet.2.2, retransmit⟩, orphan⟩
  by_cases flight : row.send.una.val < row.send.max.val
  · exact .inr (.inr (waits (.inl flight)))
  cases first : row.retrans.first_handoff with
  | Deferred => exact .inr (.inr (waits (.inr (.inl first))))
  | None =>
    refine .inr (.inl ⟨⟨tw, TcpLayerTopTimersTickRelCalm.finite_wake_before_close inv due tw orphan, quiet, retransmit,
      flight, ?_, orphan⟩, rfl⟩)
    by_contra free
    cases first.symm.trans (put_off_of_retransmit reads rows slot four flight retransmit.2 (Bool.eq_false_iff.mpr free))

end TcpLayerTopRowsInvPlusHost
