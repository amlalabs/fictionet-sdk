import TcpLayer.Lemmas.Late.TimerRuns
import TcpLayer.Lemmas.Row.Recovery.TimerRuns
import TcpLayer.Lemmas.Timers.Chosen
import TcpLayer.Lemmas.Timers.Row.Emit.ChosenRow

/-! # A segment put off has the retransmission timer running

`timerRuns_put_off`: `prepare` chose a segment that occupies sequence space and `Layer::deferred` put it off. Then
the row has octets in flight or its first segment is marked put off, and the timer runs in every reading of the
log. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus
open TcpLayerTopTimersBurst (planOccupies)
open TcpLayerTopTimersChosen (canArmDeferredFirst deferRow deferred_chosen_row arm_deferred_first_fields
  arm_deferred_first_spec arm_deferred_first_storage_frame arm_deferred_first_count_readback)
open TcpLayerTopTimersRowEmit (ChosenRow)
open TcpLayerStepClock (effNow stepped_clock)
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

namespace TcpLayerTopRowsInvPlusPrepare

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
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
  obtain ⟨armed, arm, shape⟩ := arm_deferred_first_fields mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst row s.built.plan (effNow s now)
  obtain ⟨rows, turn, does, count', -, reads⟩ :=
    deferred_chosen_row mem laws.rows s now at_ row armed count selected counted below read arm
  obtain rfl := ok_inj (does.symm.trans run)
  refine ⟨stepped_clock s now, armed, arm, ⟨count, count', below, (reads at_).trans (ite_eq_left rfl)⟩, ?_⟩
  rcases shape with rfl | ⟨-, -, _, _, rfl, -⟩ <;> exact ⟨rfl, rfl, rfl⟩

/-- Put off, a row whose chosen segment occupies sequence space has octets in flight or is marked. -/
theorem armed_waits {cs : Nat → List (Inc Msg)} {inc : Inc Msg}
    {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    (chosen : ChosenRow mem s at_ hd row) (rows : RowsInvPlus mem laws config key cookieKey deviceMtu s cs l)
    (last : (cs (slotRecordId at_ row)).getLast? = some inc) (occupies : planOccupies s.built.plan = true)
    (arm : output.Conn.arm_deferred_first mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s.built.plan (effNow s now) = ok armed) :
    armed.send.una.val < armed.send.max.val ∨ armed.retrans.first_handoff = .Deferred := by
  by_cases ready : canArmDeferredFirst row s.built.plan = true
  · exact .inr (arm_deferred_first_count_readback _ _ _ _ _ _ _ _ ready arm).2.2.2.2.2
  rw [arm_deferred_first_spec, ite_eq_right ready] at arm
  obtain rfl := ok_inj arm
  by_contra! neither
  obtain ⟨idle, unmarked⟩ := neither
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
  cases state : row.state <;> cases mark : row.retrans.first_handoff <;>
    simp_all [canArmDeferredFirst, HasFourTuple]

/-- The timer runs in every reading of the log that ends with the put-off of a segment that occupies sequence
space. -/
theorem timerRuns_put_off {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    (kept : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) (chosen : ChosenRow mem s at_ hd row)
    (occupies : planOccupies s.built.plan = true) (run : (tcpTakes mem).LayerInst.deferred s now = ok next)
    (keptAfter : TcpTopInvPlus mem laws config key cookieKey deviceMtu next after crossed)
    {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog after) cs
      (tcpCookieTags cookieKey)) :
    timerRuns cs (toHostLog after) (slotRecordId at_ row) = true := by
  obtain ⟨own, -, rows, -, -⟩ := kept.witness
  obtain ⟨inc, last, -⟩ := ((rows.1.slot_wf at_ row chosen.slot).connected chosen.ready.live).matched
  obtain ⟨-, armed, arm, slot, state, sameId, -⟩ := deferred_slot laws chosen.selected chosen.slot run
  have waits := armed_waits chosen rows last occupies arm
  obtain ⟨own', reads', rows', -, -⟩ := keptAfter.witness
  have four : HasFourTuple (deferRow armed).state := state ▸ chosen.ready.live
  have bounds := (rows'.1.slot_wf at_ _ slot).connected four
  obtain ⟨inc', last', matched, -⟩ := bounds.matched
  rw [← sameId]
  exact TcpLayerLate.timerRuns_in_readings keptAfter.toRel reads' rows'.1
    ⟨slot, (by rintro is; rw [is] at four; exact four), last', matched⟩
    ((rows'.recovery slot last').timer_runs four (bounds.una_le_next.trans bounds.next_le_max) waits) reads

end TcpLayerTopRowsInvPlusPrepare
