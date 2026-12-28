import TcpLayer.Lemmas.Late.Rest.Resting
import TcpLayer.Lemmas.Timers.Row.Emit.ChosenRow
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Changed.WindowWaits

/-! # Text that still waits after the chosen segment went keeps the time it waits from -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerLate

set_option autoImplicit false

namespace TcpLayerTopTimersRowEmit

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {at_ : Usize}
  {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)} {row after : conn.Conn Bf Rn}

/-- SND.UNA, SND.NXT and SND.MAX stay in order. -/
theorem ChosenRow.ordered (chosen : ChosenRow mem s at_ hd row)
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (sent : output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s.built s.clock = ok after) :
    after.send.una.val ≤ after.send.next.val ∧ after.send.next.val ≤ after.send.max.val := by
  obtain ⟨_, _, rows, _⟩ := rel.witness
  have wf := (rows.slot_wf at_ row chosen.slot).connected chosen.ready.live
  obtain ⟨_, cursor⟩ := TcpLayerTopTimersBurstSent.sent_cursor _ _ _ _ s.clock row after s.built sent
  refine ⟨?_, TcpLayerTopTimersBurstSent.sent_next_le_max _ _ _ _ s.clock row after s.built wf.next_le_max sent⟩
  simp only [conn.Conn.send]
  rw [cursor.una, cursor.next_val]
  split
  · exact wf.una_le_next
  · exact wf.una_le_next.trans (Nat.le_max_right _ _)

/-- Text that rests after the segment went rested before it. -/
private theorem ChosenRow.rested (chosen : ChosenRow mem s at_ hd row)
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) {plan : output.Plan} {last : U64}
    (core : SentCorePreserved row after) (cursor : TcpLayerTopTimersBurstSent.SentCursor row plan after last)
    (rests : TextRests after) : TextRests row := by
  obtain ⟨_, _, rows, _⟩ := rel.witness
  have slot := rows.slot_wf at_ row chosen.slot
  have wf := slot.connected chosen.ready.live
  have una_next : row.incarnation.send.una.val ≤ row.incarnation.send.next.val := wf.una_le_next
  have next_max : row.incarnation.send.next.val ≤ row.incarnation.send.max.val := wf.next_le_max
  have idle := congrArg UScalar.val rests.una
  rw [cursor.una, cursor.max_val] at idle
  have acked := rests.acked
  rw [cursor.una, core.send_iss_eq] at acked
  have opened : TcpEffect.Opened row.incarnation.state := by
    have opened := rests.opened
    rcases core.state_step with same | ⟨syn, -⟩ | ⟨is, -⟩ | ⟨is, -⟩
    · exact same ▸ opened
    · have syn_una := ((rows.syn_una_iss_sync at_ row chosen.slot) chosen.ready.live).1 (.inr syn)
      exact absurd (congrArg UScalar.val syn_una) acked.ne'
    all_goals simp [TcpEffect.Opened, is]
  exact ⟨opened, acked, UScalar.eq_of_val_eq (by omega), UScalar.eq_of_val_eq (by omega),
    core.send_buffer_eq ▸ rests.text, cursor.window ▸ rests.window⟩

/-- Text that rests after the segment went waits from the same time as before it. -/
theorem ChosenRow.resting (chosen : ChosenRow mem s at_ hd row)
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (sent : output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s.built s.clock = ok after) : Resting row after := fun rests => by
  obtain ⟨una_next, next_max⟩ := chosen.ordered rel sent
  obtain ⟨_, _, rows, notBefore, _⟩ := rel.witness
  have slot := rows.slot_wf at_ row chosen.slot
  have wf := slot.connected chosen.ready.live
  obtain ⟨_, again, core, _⟩ :=
    prepared_sent_total_of_slot rel chosen.slot chosen.ready chosen.span (rows.flight_wf at_ row chosen.slot)
  obtain rfl := Library.ok_inj (again.symm.trans sent)
  obtain ⟨_, cursor, post⟩ := TcpLayerTopTimersRowEmitResidual.sent_post_spec (bufLaw laws) (runsLaw laws) row _ s.built
    hd.len s.clock chosen.ready (rows.cold_mask_sound at_ row chosen.slot) slot.recv_ring wf.receive_shift_le
    wf.window_storage wf.window_limit wf.window_fits_shift wf.next_le_edge wf.edge_lt_limit
    (notBefore.idle_deadlines_exact at_ row chosen.slot).2.1 chosen.span sent
  have rested := chosen.rested rel core cursor rests
  refine ⟨rested, fun since from_ => ?_⟩
  obtain ⟨una_since, waits⟩ := TcpLayerTopTimersRowEmitResidual.textWaitsFrom_after_emit from_.waits chosen.ready sent
    core cursor post chosen.plan.owes (chosen.plan.held.2.1 (runsLaw laws) wf.iss_le_una wf.una_le_next wf.next_le_max)
    una_next next_max rests.una.symm rests.waits ⟨rested.waits, rested.una.symm⟩ rested.window
  exact ⟨una_since ▸ from_.una_since, waits⟩

end TcpLayerTopTimersRowEmit
