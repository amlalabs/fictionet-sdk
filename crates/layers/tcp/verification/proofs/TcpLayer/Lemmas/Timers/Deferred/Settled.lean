import TcpLayer.Effect.Tcp.ChooseLen
import TcpLayer.Effect.Tcp.MaybeClearDeferred
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Lemmas.Timers.Deferred.WalkRowColdMaskSound

/-! # Deferrals of an earlier time are cleared before `choose_len` chooses -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerStepClock (effNow stepped stepped_eq)

set_option autoImplicit false

namespace TcpLayerTopTimersDeferred

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

/-- The host `choose_len` chooses from: at the clock of `now`, with the deferrals of that time
alone. -/
def Settled (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (now : U64)
    (s' : Tcp M Bf Rn Rw Ow) : Prop :=
  (s' = { s with clock := effNow s now } ∧
      (s.deferred_mask ≠ 0#u8 → s.deferred_at = effNow s now)) ∨
    (Tcp.clear_deferred mem (stepped s now) = ok s' ∧
      ∃ rows, s' = { s with clock := effNow s now, rows := rows, deferred_mask := 0#u8,
                            deferred_at := seq.FAR })

/-- The host with its clock at `now` keeps deferrals of that time and clears older ones. -/
theorem deferrals_settled (lawful : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {s : Tcp M Bf Rn Rw Ow} (now : U64) {count : Usize}
    (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count) :
    ∃ s', (if (stepped s now).deferred_mask != 0#u8 then
        Tcp.maybe_clear_deferred mem (stepped s now) (effNow s now) else ok (stepped s now)) = ok s' ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows = ok count ∧
      Settled mem s now s' := by
  rw [stepped_eq]
  split
  · rw [TcpEffect.Tcp.maybe_clear_deferred_eq]
    split
    · obtain ⟨rows, clear, same, -⟩ := clear_deferred_spec mem lawful
        { s with clock := effNow s now } (fun _ => ⟨count, counted⟩)
      exact ⟨_, clear, same.trans counted, .inr ⟨by rwa [stepped_eq], rows, rfl⟩⟩
    · rename_i same
      exact ⟨_, rfl, counted, .inl ⟨rfl, fun _ => UScalar.eq_of_val_eq (by simpa using same)⟩⟩
  · rename_i none_
    exact ⟨_, rfl, counted, .inl ⟨rfl, fun some_ => absurd some_ (by simpa using none_)⟩⟩

/-- With a reply owed, `choose_len` asks the queue, then the rows, then the queue again. -/
theorem choose_len_owing (lawful : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {s : Tcp M Bf Rn Rw Ow} (now : U64) (owing : 0 < s.owed_len.val) {count : Usize}
    (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count) :
    ∃ s', mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows = ok count ∧
      Settled mem s now s' ∧
      Tcp.choose_len mem s now = TcpEffect.Tcp.chooseOwing mem s' (effNow s now) := by
  obtain ⟨s', settled, counted', shape⟩ := deferrals_settled lawful now counted
  have owing' : s'.owed_len > 0#usize := by
    rcases shape with ⟨rfl, -⟩ | ⟨-, _, rfl⟩ <;> exact owing
  refine ⟨s', counted', shape, ?_⟩
  rw [TcpEffect.Tcp.choose_len_eq, TcpLayerStepClock.clock_at_eq, bind_ok,
    ite_eq_left (by simp [show s.owed_len > 0#usize from owing]),
    TcpLayerStepClock.step_clock_clockAt, bind_ok]
  simp only [uncurry_apply_pair]
  rw [settled, bind_ok, ite_eq_left owing']

end TcpLayerTopTimersDeferred
