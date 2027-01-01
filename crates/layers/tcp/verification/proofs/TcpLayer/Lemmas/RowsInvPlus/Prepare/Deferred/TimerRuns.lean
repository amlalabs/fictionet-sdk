import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.NothingLeft.FinSent
import TcpLayer.Lemmas.Row.Recovery.TimerRuns
import TcpLayer.Lemmas.Timers.Chosen
import TcpLayer.Lemmas.Timers.Row.Emit.ChosenRow
import TcpLayer.Lemmas.Timers.Tick.Row.WindowWaitsOfProbing

/-! # A segment put off has the retransmission timer running

`timerRuns_put_off`: `prepare` chose a segment that occupies sequence space and `Layer::deferred` put it off. Then
the row has octets in flight, its first segment is marked put off, or it probes a closed window, and the timer runs in
the reading the invariant has. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus
open TcpLayerTopTimersBurst (planOccupies)
open TcpLayerTopTimersChosen (deferRow deferred_chosen_row)
open TcpLayerTopTimersRowEmit (ChosenRow)
open TcpLayerStepClock (effNow stepped_clock)
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

namespace TcpLayerTopRowsInvPlusPrepare

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
variable {s next : Tcp M Bf Rn Rw Ow} {l after : List (CallsEv Msg)} {h crossed : List LayerEv} {now : U64}
  {at_ : Usize} {row armed : conn.Conn Bf Rn}

/-- The clock and the row that `Layer::deferred` leaves: the row's identity, its state and its wait stay. -/
theorem deferred_slot (laws : TcpStorageLaws mem) (selected : s.prepared = .Row at_) (slot : SlotSome mem s at_ row)
    (run : (tcpTakes mem).LayerInst.deferred s now = ok next) :
    next.clock = effNow s now ∧ ∃ armed, output.Conn.arm_deferred_first mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s.built.plan (effNow s now) = ok armed ∧
      SlotSome mem next at_ (deferRow armed) ∧ (deferRow armed).state = row.state ∧
      slotRecordId at_ (deferRow armed) = slotRecordId at_ row ∧
      (deferRow armed).incarnation.wait_v6 = row.incarnation.wait_v6 := by
  obtain ⟨count, counted, below, read⟩ := slot
  obtain ⟨armed, arm, shape⟩ := TcpEffect.arm_deferred_first_cases mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst row s.built.plan (effNow s now)
  obtain ⟨rows, turn, does, count', -, reads⟩ :=
    deferred_chosen_row mem laws.rows s now at_ row armed count selected counted below read arm
  obtain rfl := ok_inj (does.symm.trans run)
  refine ⟨stepped_clock s now, armed, arm, ⟨count, count', below, (reads at_).trans (ite_eq_left rfl)⟩, ?_⟩
  rcases shape with rfl | ⟨-, rfl⟩ <;> exact ⟨rfl, rfl, rfl⟩

/-- Put off, a row whose chosen segment occupies sequence space has octets in flight, is marked, or waits for the next
probe of the closed window. -/
theorem armed_waits {cs : Nat → List (Inc Msg)} {inc : Inc Msg}
    {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
    (chosen : ChosenRow mem s at_ hd row) (rows : RowsInvPlus mem laws config key cookieKey deviceMtu s cs l)
    (last : (cs (slotRecordId at_ row)).getLast? = some inc) (occupies : planOccupies s.built.plan = true)
    (arm : output.Conn.arm_deferred_first mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s.built.plan (effNow s now) = ok armed) :
    armed.send.una.val < armed.send.max.val ∨ armed.retrans.first_handoff = .Deferred ∨
      armed.retrans.probe_ms ≠ 0#u64 := by
  rw [TcpEffect.arm_deferred_first_eq] at arm
  split at arm
  · obtain rfl := ok_inj arm
    exact .inr (.inl rfl)
  next ready =>
  obtain rfl := ok_inj arm
  by_contra! neither
  obtain ⟨idle, unmarked, unprobed⟩ := neither
  have slot := chosen.slot
  have four : HasFourTuple row.state := chosen.ready.live
  have bounds := (rows.1.slot_wf at_ row slot).connected four
  have unaNext := bounds.una_le_next
  have una : row.send.una = row.send.max := UScalar.eq_of_val_eq (Nat.le_antisymm chosen.ready.una_max idle)
  obtain ⟨recovery, reads, -⟩ := (rows.2.records at_ row slot).last inc last
  have occupied : 0 < s.built.plan.text.val ∨
      (s.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8 := by
    simpa [planOccupies] using occupies
  have notTimeWait := chosen.ready.occupied_not_time_wait occupied
  have low := chosen.plan.held.2.1 (runsLaw laws) bounds.iss_le_una unaNext bounds.next_le_max occupied
  have high := chosen.ready.plan_facts.seq_le_max
  have sync := rows.1.syn_una_iss_sync at_ row slot four
  have unheld : row.ecn.timer_hold = false := by
    by_contra held
    have held := Bool.not_eq_false _ ▸ held
    have below := chosen.plan.held.1 held (chosen.ready.cold_tx_sound (by simp [coldTx, held]))
      (fun start => (reads.iss_guard (sync.2 start) start).1) sync.1
      (fun position sent => (reads.fin_past_iss four position sent).2)
      bounds.iss_le_una unaNext (hlost_of_rowsInv rows.1 slot) occupied
    exact absurd (una ▸ low) (Nat.not_le_of_lt below)
  have stopped : row.timers.retransmit = seq.FAR := by
    by_contra armed
    exact unmarked ((recovery.deferred_origin four).unheld_deferred (by rintro is; rw [is] at four; exact four)
      (by rintro is; rw [is] at four; exact four) notTimeWait una armed unheld)
  refine ready ?_
  have seq : s.built.plan.seq = row.send.una := UScalar.eq_of_val_eq (Nat.le_antisymm (una ▸ high) low)
  refine TcpEffect.armDeferredEligible_iff.mpr
    ⟨una.symm, ⟨fun is : row.state = _ => by rw [is] at four; exact four,
      fun is : row.state = _ => by rw [is] at four; exact four, notTimeWait⟩, ?_,
      fun _ => ⟨stopped, .inl unprobed⟩, (absurd · unmarked)⟩
  rw [TcpEffect.armDeferredFirstWaits, ite_eq_left seq, Bool.or_eq_true]
  exact occupied.imp (fun text => bne_iff_ne.mpr fun none_ => text.ne' (congrArg UScalar.val none_)) bne_iff_ne.mpr

/-- The log names the row's connection and the timer runs, once a segment that occupies sequence space is put off. -/
theorem timerRuns_put_off {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
    (kept : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) (chosen : ChosenRow mem s at_ hd row)
    (run : (tcpTakes mem).LayerInst.deferred s now = ok next) {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog after) cs
      (tcpCookieTags cookieKey))
    (rows : RowsInvPlus mem laws config key cookieKey deviceMtu next cs after) :
    slotRecordId at_ row ∈ names (toHostLog after) ∧
      (planOccupies s.built.plan = true → timerRuns cs (toHostLog after) (slotRecordId at_ row) = true) := by
  obtain ⟨_, -, before, -, -⟩ := kept.witness
  obtain ⟨_, last, -⟩ := ((before.1.slot_wf at_ row chosen.slot).connected chosen.ready.live).matched
  obtain ⟨-, armed, arm, slot, state, sameId, -⟩ := deferred_slot laws chosen.selected chosen.slot run
  have four : HasFourTuple (deferRow armed).state := state ▸ chosen.ready.live
  have bounds := (rows.1.slot_wf at_ _ slot).connected four
  obtain ⟨inc, last', matched, -⟩ := bounds.matched
  rw [← sameId]
  refine ⟨matched.in_names, fun occupies => ?_⟩
  unfold timerRuns
  rw [TcpLayerTopRecoverable.current_of_recReads_last (reads.1 _ matched.in_names) last']
  refine Bool.or_eq_true_iff.mpr ((or_assoc.mpr (armed_waits chosen before last occupies arm)).imp
    ((rows.recovery slot last').timer_runs four (bounds.una_le_next.trans bounds.next_le_max)) fun probed => ?_)
  have live : (deferRow armed).state ≠ .TimeWait :=
    state ▸ chosen.ready.occupied_not_time_wait (by simpa [planOccupies] using occupies)
  have probing := (matched.window_probe_sync.asks four live).probing (.inl probed)
  exact Bool.and_eq_true_iff.mpr ⟨TcpLayerTopTimersTickRow.windowWaits_true_of_probing matched four live
    ⟨bounds.una_le_next, bounds.next_le_max⟩ probing (TcpEffect.fin_not_sent_of_probing probing
      (TcpLayerNothingLeft.fin_sent_lt_max reads rows.1 slot four) (fun at' sent => (bounds.fin_sent at' sent).2)
      bounds.una_le_next), matched.window_probe_sync.asked four live probed⟩

end TcpLayerTopRowsInvPlusPrepare
