import TcpLayer.Effect.Tcp.ResolutionFailure
import TcpLayer.Lemmas.Timers.Chosen
import TcpLayer.Top.Join.NamesKept
import TcpLayer.Top.Join.ResolutionFailed
import TcpLayer.Top.Join.RowsKeptHost

/-! # A lookup that fails, and an output that waits for one, keep who holds each row -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerStepClock (effNow)
open TcpLayerTopInv TcpLayerTopTimersChosen

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {origin before after : Tcp M Bf Rn Rw Ow}

/-- A failed lookup leaves each row with whoever held it, and ends the waits for it alone. -/
theorem RowsRel.of_failed (laws : TcpStorageLaws mem) {count : Usize} {now token : U64}
    (countRead : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count before.rows = ok count)
    (run : (tcpTakes mem).LayerInst.failed_v6 before now token = ok after) :
    RowsRel mem (fun _ old row => HeldAs old row ∧ row.incarnation.wait_v6 =
      if old.incarnation.wait_v6 = token then 0#u64 else old.incarnation.wait_v6) before after := by
  by_cases zero : token = 0#u64
  · subst zero
    obtain rfl := Library.ok_inj ((TcpEffect.failed_v6_zero mem before now).symm.trans run)
    have same : ∀ row : conn.Conn Bf Rn, HeldAs row row ∧ row.incarnation.wait_v6 =
        if row.incarnation.wait_v6 = 0#u64 then 0#u64 else row.incarnation.wait_v6 := fun row =>
      ⟨.refl row, by split <;> simp only [*]⟩
    exact ⟨fun _ row slot => ⟨row, slot, same row⟩, fun _ row slot => ⟨row, slot, same row⟩⟩
  obtain ⟨next, native, _, counted, _, reads⟩ :=
    TcpEffect.failed_v6_effect mem laws.rows before now zero countRead
  obtain rfl := Library.ok_inj (native.symm.trans run)
  have slots := failed_slots (token := token) laws.rows (counted.trans countRead.symm) reads
  have same : ∀ row : conn.Conn Bf Rn, HeldAs row (TcpEffect.failIfWaiting token row) ∧
      (TcpEffect.failIfWaiting token row).incarnation.wait_v6 =
        if row.incarnation.wait_v6 = token then 0#u64 else row.incarnation.wait_v6 := by
    intro row
    unfold TcpEffect.failIfWaiting
    split <;> exact ⟨⟨rfl, rfl, id, id, fun _ => id, id⟩, rfl⟩
  refine ⟨fun i row slot => ?_, fun i old slot => ⟨_, (slots i _).mpr ⟨old, slot, rfl⟩, same old⟩⟩
  obtain ⟨old, prior, rfl⟩ := (slots i row).mp slot
  exact ⟨old, prior, same old⟩

/-- A deferral of the prepared output. -/
theorem RowsKept.of_deferred_chosen (laws : TcpStorageLaws mem) {now : U64}
    (held : RowsKept mem origin before)
    (chosen : before.prepared = .Reset ∨ ∃ i row, before.prepared = .Row i ∧ SlotSome mem before i row)
    (run : Tcp.deferred_chosen mem before now = ok after) : RowsKept mem origin after := by
  rcases chosen with reset | ⟨i, row, selected, count, counted, inside, observed⟩
  · exact held.of_same_rows (deferred_chosen_reset_frame mem before now reset run).1
  · obtain ⟨armed, arm, shaped⟩ := arm_deferred_first_fields
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row before.built.plan (effNow before now)
    obtain ⟨table, _, native, countAfter, _, readBack⟩ :=
      deferred_chosen_row mem laws.rows before now i row armed count
        selected counted inside observed arm
    have tableEq : after.rows = table :=
      congrArg (fun t : Tcp M Bf Rn Rw Ow => t.rows) (Library.ok_inj (run.symm.trans native))
    have kept : TcpEffect.Keeps (deferRow armed) row := by
      rcases shaped with shape | ⟨_, _, _, _, shape, _, _⟩ <;> (rw [shape]; keeps_row)
    refine held.trans (.of_reads (by rw [tableEq, countAfter, counted]) fun j => ?_)
    rw [tableEq, readBack j]
    by_cases here : j = i
    · subst here
      exact .inr ⟨row, deferRow armed, observed, ite_eq_left rfl, .of_waiter kept⟩
    · exact .inl (ite_eq_right here)

/-- The output that waits for a lookup: its row gets the marker and is deferred. -/
theorem HoldersKept.of_waiting (laws : TcpStorageLaws mem) {marked : Tcp M Bf Rn Rw Ow} {now token : U64}
    (chosen : before.prepared = .Reset ∨ ∃ i row, before.prepared = .Row i ∧ SlotSome mem before i row)
    (wait : (tcpTakes mem).LayerInst.waiting_for_v6 before token = ok marked)
    (defer : (tcpTakes mem).LayerInst.deferred marked now = ok after) : HoldersKept mem before after := by
  change Tcp.deferred_chosen mem marked now = ok after at defer
  rcases chosen with reset | ⟨i, row, selected, present⟩
  · have same : marked = before := by
      change Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.waiting_for_v6 mem before token = _ at wait
      unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.waiting_for_v6 at wait
      rw [reset] at wait
      exact (Library.ok_inj wait).symm
    subst same
    exact ((RowsKept.refl _).of_deferred_chosen laws (.inl reset) defer).holders
  · have found := present
    obtain ⟨count, counted, inside, observed⟩ := found
    obtain ⟨next, native, shape, sameCount, reads⟩ := TcpEffect.waiting_v6_row mem laws.rows before token selected observed
    obtain rfl := Library.ok_inj (native.symm.trans wait)
    have first : HoldersKept mem before next := by
      refine ⟨fun j found slot => ?_, fun j found slot => ?_⟩ <;>
        obtain ⟨n, countedAt, below, read⟩ := slot <;> by_cases here : j = i
      · subst here
        rw [reads, ite_eq_left rfl] at read
        obtain rfl := Option.some.inj (Library.ok_inj read)
        exact ⟨row, present, rfl, rfl, id, id, fun _ => id, id⟩
      · rw [reads, ite_eq_right here] at read
        exact ⟨found, ⟨n, sameCount.symm.trans countedAt, below, read⟩, rfl, rfl, id, id, fun _ => id, id⟩
      · subst here
        obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans observed))
        exact ⟨_, ⟨n, sameCount.trans countedAt, below, (reads _).trans (ite_eq_left rfl)⟩,
          rfl, rfl, id, id, fun _ => id, id⟩
      · exact ⟨found, ⟨n, sameCount.trans countedAt, below, ((reads j).trans (ite_eq_right here)).trans read⟩,
          rfl, rfl, id, id, fun _ => id, id⟩
    have still : next.prepared = .Row i := by rw [shape]; exact selected
    exact first.trans ((RowsKept.refl _).of_deferred_chosen laws
      (.inr ⟨i, _, still, count, sameCount.trans counted, inside, (reads i).trans (ite_eq_left rfl)⟩) defer).holders

#print axioms HoldersKept.of_waiting

end TcpLayerTopJoin
