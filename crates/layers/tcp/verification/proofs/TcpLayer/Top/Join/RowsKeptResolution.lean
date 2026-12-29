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

/-- A failed lookup writes the rows that waited for it, and no other. -/
theorem RowsRel.of_failed_rows {R : conn.Conn Bf Rn → conn.Conn Bf Rn → Prop} (laws : TcpStorageLaws mem)
    {count : Usize} {now : U64} {token : U128} (written : ∀ row, R row
      (if token ≠ 0#u128 ∧ row.incarnation.wait_v6 = token then TcpEffect.failedResolutionRow row else row))
    (countRead : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count before.rows = ok count)
    (run : (tcpTakes mem).LayerInst.failed_v6 before now token = ok after) : RowsRel mem (fun _ => R) before after := by
  by_cases zero : token = 0#u128
  · subst zero
    obtain rfl := Library.ok_inj ((TcpEffect.failed_v6_zero mem before now).symm.trans run)
    exact .of_rows (fun _ row => by simpa using written row) rfl
  obtain ⟨next, native, _, counted, _, reads⟩ :=
    TcpEffect.failed_v6_effect mem laws.rows before now zero countRead
  obtain rfl := Library.ok_inj (native.symm.trans run)
  have slots := failed_slots (token := token) laws.rows (counted.trans countRead.symm) reads
  have written (row : conn.Conn Bf Rn) : R row (TcpEffect.failIfWaiting token row) := by
    simpa only [TcpEffect.failIfWaiting, ne_eq, zero, not_false_eq_true, true_and] using written row
  refine ⟨fun i row slot => ?_, fun i old slot => ⟨_, (slots i _).mpr ⟨old, slot, rfl⟩, written old⟩,
    counted.trans countRead.symm⟩
  obtain ⟨old, prior, rfl⟩ := (slots i row).mp slot
  exact ⟨old, prior, written old⟩

/-- A failed lookup leaves each row with whoever held it, and ends the waits for it alone. -/
theorem RowsRel.of_failed (laws : TcpStorageLaws mem) {count : Usize} {now : U64} {token : U128}
    (countRead : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count before.rows = ok count)
    (run : (tcpTakes mem).LayerInst.failed_v6 before now token = ok after) :
    RowsRel mem (fun _ old row => HeldFront old row ∧ row.incarnation.wait_v6 =
      if old.incarnation.wait_v6 = token then 0#u128 else old.incarnation.wait_v6) before after :=
  .of_failed_rows laws (fun row => by
    split
    · rename_i waited
      exact ⟨⟨.of_eq rfl, le_rfl⟩, (ite_eq_left waited.2).symm⟩
    · rename_i other
      refine ⟨.refl row, ?_⟩
      split
      · rename_i same
        exact same.trans (by_contra fun some_ => other ⟨some_, same⟩)
      · rfl) countRead run

/-- The mark of a lookup is written on the row that `prepare` chose, and on no other. -/
theorem RowsRel.of_marked {R : conn.Conn Bf Rn → conn.Conn Bf Rn → Prop} (laws : TcpStorageLaws mem) {token : U128}
    (refl : ∀ row, R row row) (marked : ∀ row, R row { row with incarnation.wait_v6 := token })
    (run : (tcpTakes mem).LayerInst.waiting_for_v6 before token = ok after) : RowsRel mem (fun _ => R) before after := by
  rcases TcpEffect.waiting_v6_effect mem run with rfl | ⟨_, row, _, select, rfl⟩
  · exact .of_rows (fun _ => refl) rfl
  cases row with
  | none => exact .of_rows (fun _ => refl) (laws.rows.2.2.2 _ _ _ select)
  | some row => exact .of_write laws select rfl (fun _ => refl) (marked row)

/-- A deferral of the prepared output. -/
theorem RowsRel.of_deferred_chosen (laws : TcpStorageLaws mem) {now : U64}
    (chosen : before.prepared = .Reset ∨ ∃ i row, before.prepared = .Row i ∧ SlotSome mem before i row)
    (run : Tcp.deferred_chosen mem before now = ok after) :
    RowsRel mem (fun _ old row => SameHolder old row ∧ row.incarnation.wait_v6 = old.incarnation.wait_v6)
      before after := by
  have refl := fun (_ : Usize) (row : conn.Conn Bf Rn) => And.intro (SameHolder.refl row)
    (rfl : row.incarnation.wait_v6 = row.incarnation.wait_v6)
  rcases chosen with reset | ⟨i, row, selected, count, counted, inside, observed⟩
  · exact .of_rows refl (deferred_chosen_reset_frame mem before now reset run).1
  · obtain ⟨armed, arm, shaped⟩ := TcpEffect.arm_deferred_first_cases
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row before.built.plan (effNow before now)
    obtain ⟨table, _, native, countAfter, _, readBack⟩ :=
      deferred_chosen_row mem laws.rows before now i row armed count
        selected counted inside observed arm
    have tableEq : after.rows = table :=
      congrArg (fun t : Tcp M Bf Rn Rw Ow => t.rows) (Library.ok_inj (run.symm.trans native))
    have kept : SameHolder row (deferRow armed) ∧ (deferRow armed).incarnation.wait_v6 = row.incarnation.wait_v6 := by
      rcases shaped with shape | ⟨_, shape⟩ <;>
        (rw [shape]; exact ⟨.of_waiter (by keeps_row), rfl⟩)
    refine .of_reads refl (by rw [tableEq, countAfter, counted]) fun j => ?_
    rw [tableEq, readBack j]
    by_cases here : j = i
    · subst here
      exact .inr ⟨row, deferRow armed, observed, ite_eq_left rfl, kept⟩
    · exact .inl (ite_eq_right here)

theorem RowsKept.of_deferred_chosen (laws : TcpStorageLaws mem) {now : U64}
    (held : RowsKept mem origin before)
    (chosen : before.prepared = .Reset ∨ ∃ i row, before.prepared = .Row i ∧ SlotSome mem before i row)
    (run : Tcp.deferred_chosen mem before now = ok after) : RowsKept mem origin after :=
  held.trans ((RowsRel.of_deferred_chosen laws chosen run).mono fun _ _ _ step => step.1)

/-- The output that waits for a lookup: its row gets the marker and is deferred. -/
theorem HoldersKept.of_waiting (laws : TcpStorageLaws mem) {marked : Tcp M Bf Rn Rw Ow} {now : U64} {token : U128}
    (chosen : before.prepared = .Reset ∨ ∃ i row, before.prepared = .Row i ∧ SlotSome mem before i row)
    (wait : (tcpTakes mem).LayerInst.waiting_for_v6 before token = ok marked)
    (defer : (tcpTakes mem).LayerInst.deferred marked now = ok after) : HoldersKept mem before after := by
  change Tcp.deferred_chosen mem marked now = ok after at defer
  rcases chosen with reset | ⟨i, row, selected, present⟩
  · obtain rfl : marked = before :=
      (Library.ok_inj ((TcpEffect.waiting_v6_reset mem reset token).symm.trans wait)).symm
    exact ((RowsKept.refl _).of_deferred_chosen laws (.inl reset) defer).holders
  · have found := present
    obtain ⟨count, counted, inside, observed⟩ := found
    obtain ⟨next, native, shape, sameCount, reads⟩ := TcpEffect.waiting_v6_row mem laws.rows before token selected observed
    obtain rfl := Library.ok_inj (native.symm.trans wait)
    have first : HoldersKept mem before next := by
      refine ⟨fun j found slot => ?_, fun j found slot => ?_, sameCount⟩ <;>
        obtain ⟨n, countedAt, below, read⟩ := slot <;> by_cases here : j = i
      · subst here
        rw [reads, ite_eq_left rfl] at read
        obtain rfl := Option.some.inj (Library.ok_inj read)
        exact ⟨row, present, .of_eq rfl⟩
      · rw [reads, ite_eq_right here] at read
        exact ⟨found, ⟨n, sameCount.symm.trans countedAt, below, read⟩, .of_eq rfl⟩
      · subst here
        obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans observed))
        exact ⟨_, ⟨n, sameCount.trans countedAt, below, (reads _).trans (ite_eq_left rfl)⟩,
          .of_eq rfl⟩
      · exact ⟨found, ⟨n, sameCount.trans countedAt, below, ((reads j).trans (ite_eq_right here)).trans read⟩,
          .of_eq rfl⟩
    have still : next.prepared = .Row i := by rw [shape]; exact selected
    exact first.trans ((RowsKept.refl _).of_deferred_chosen laws
      (.inr ⟨i, _, still, count, sameCount.trans counted, inside, (reads i).trans (ite_eq_left rfl)⟩) defer).holders

end TcpLayerTopJoin
