import TcpLayer.Effect.Tcp.DeferredChosen
import TcpLayer.Lemmas.Queue.TakeOwedRows
import TcpLayer.Lemmas.Timers.Chosen
import TcpLayer.Top.Join.RowsKept

/-! # What `deferred` makes of each row

The row of the segment chosen last is put off, and every other row stays. This is of a run that returned, on lawful
storage: it asks no invariant of the host. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerStepClock (effNow stepped)
open TcpLayerTopInv TcpLayerTopTimersChosen

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {before after : Tcp M Bf Rn Rw Ow}

theorem RowsRel.of_deferred (laws : TcpStorageLaws mem) {now : U64}
    (run : (tcpTakes mem).LayerInst.deferred before now = ok after) :
    RowsRel mem (fun i old row => row = old ∨ before.prepared = .Row i ∧ ∃ armed,
      output.Conn.arm_deferred_first mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst old before.built.plan (effNow before now) = ok armed ∧ row = deferRow armed)
      before after := by
  change Tcp.deferred_chosen mem before now = ok after at run
  have clocked : (stepped before now).rows = before.rows := by unfold stepped; split <;> rfl
  have chosen : (stepped before now).prepared = before.prepared ∧ (stepped before now).built = before.built := by
    unfold stepped; split <;> exact ⟨rfl, rfl⟩
  rw [TcpEffect.Tcp.deferred_chosen_eq, TcpLayerStepClock.step_clock_eq, bind_ok] at run
  simp only [uncurry_apply_pair] at run
  split at run
  · obtain rfl := Library.ok_inj run
    exact .of_rows (fun _ _ => .inl rfl) clocked
  · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    split at run
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain rfl := Library.ok_inj run
      exact .of_rows (fun _ _ => .inl rfl) clocked
    · obtain ⟨⟨_, _⟩, taken, run⟩ := Library.bind_ok_inv run
      obtain rfl := Library.ok_inj run
      have rows := TcpLayerTopTimersBurst.take_owed_rows mem _ taken
      exact .of_rows (fun _ _ => .inl rfl) (rows.trans clocked)
  · next selected =>
    obtain ⟨⟨slot, back⟩, select, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain ⟨⟨table, _⟩, write, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    have rows : after.rows = table := by split at run <;> (obtain rfl := Library.ok_inj run; rfl)
    rw [clocked] at select
    cases slot with
    | none =>
      obtain ⟨rfl, _⟩ := Library.ok_pair_inj write
      exact .of_rows (fun _ _ => .inl rfl) (rows.trans (laws.rows.2.2.2 _ _ _ select))
    | some row =>
      obtain ⟨armed, arm, write⟩ := Library.bind_ok_inv write
      obtain ⟨_, wait, write⟩ := Library.bind_ok_inv write
      obtain rfl := (TcpEffect.start_wait_effect _ _ _ _ _ _).mp wait
      obtain ⟨_, put, write⟩ := Library.bind_ok_inv write
      rw [TcpEffect.put_off_eq] at put
      obtain rfl := Library.ok_inj put
      obtain ⟨rfl, _⟩ := Library.ok_pair_inj write
      exact .of_write laws select rows (fun _ _ => .inl rfl)
        (.inr ⟨chosen.1.symm.trans selected, armed, chosen.2 ▸ arm, (deferRow_eq armed).symm⟩)

end TcpLayerTopJoin
