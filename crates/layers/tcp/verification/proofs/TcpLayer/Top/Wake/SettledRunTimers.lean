import TcpLayer.Effect.Tcp.PutOffFirsts
import TcpLayer.Lemmas.Timers.Settled.RowTimers
import TcpLayer.Top.Calls.UnblockedKept
import TcpLayer.Top.Calls.WithTurn
import TcpLayer.Top.Wake.SettledPutOff

/-! # `run_timers` settles every connection

It puts off the first segment of each connection that has no timer yet. What it does to the rows then keeps them
settled. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines (callTime)
open TcpLayerSettled TcpLayerStepClock TcpLayerTopInv TcpLayerTopJoin

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpProtoSpec.HostCalls.TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s fresh after : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle} {now at_ : U64} {places : Usize}

/-- Once the first segments are put off, every connection is settled. -/
private theorem TcpRel.put_off_firsts_settles (rel : TcpRel mem laws config key cookieKey deviceMtu fresh l h)
    (free : fresh.deferred_mask = 0#u8)
    (count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count fresh.rows = ok places)
    (run : Tcp.put_off_firsts mem fresh now = ok after) :
    SettledUpTo mem now (effNow fresh now) places places.val after := by
  have ⟨_, _, inv, _⟩ := rel
  refine (TcpEffect.put_off_firsts_passed mem (P := fun passed host =>
      (∃ l h, TcpRel mem laws config key cookieKey deviceMtu host l h) ∧
        SettledUpTo mem now (effNow fresh now) places passed host) run count
    ⟨⟨_, _, rel⟩, .of_unmarked inv.toRel free rfl count⟩ ?_ ?_ ?_ ?_).2
  · intro _ _ _ place ⟨⟨_, _, there⟩, held⟩
    exact ⟨⟨_, _, rel.with_turn there (held.count.trans count.symm) (place.imp_right fun inside => ⟨places, count, inside⟩)⟩,
      { held with }⟩
  · intro _ _ _ _ _ ⟨⟨_, _, there⟩, held⟩ offered put
    exact ⟨⟨_, _, (there.prepare_deferred_steps offered put).choose_spec.2.1⟩, held.put_off there offered put⟩
  · intro _ _ _ ⟨⟨_, _, there⟩, held⟩ offered
    exact ⟨⟨_, _, (there.prepare_steps offered).choose_spec.1⟩, held.idle there offered _⟩
  · intro _ _ ⟨⟨_, _, there⟩, held⟩ none_
    have ⟨_, _, inv, _⟩ := there
    refine ⟨⟨_, _, there⟩, held.over inv.toRel ?_ none_⟩
    change _ ≤ (offerTime fresh now).val
    rw [offerTime_val, effNow_val]
    unfold callTime
    omega

/-- **After `run_timers` every connection is settled.** -/
theorem TcpRel.run_timers_settles (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (run : Tcp.run_timers mem s now = ok after) : ∃ at_ places, SettledUpTo mem now at_ places places.val after := by
  obtain ⟨_, _, ready, _, _, _, letGo, putOff, told, clock, -, walk⟩ := TcpEffect.run_timers_ran mem run
  have free := rel.unblocked letGo
  have ⟨_, _, inv, _⟩ := free
  obtain ⟨_, _, rows, _⟩ := inv.toRel.witness
  obtain ⟨places, count, -⟩ := rows.count_ok
  have drained := free.put_off_firsts_settles (TcpEffect.Tcp.layer_unblocked_free letGo) count putOff
  have below := effNow_lt_far _ now inv.toRel.clock_inv.clock_lt_far
  obtain ⟨rfl, rfl⟩ := step_clock_ok mem clock
  have time : effNow ready now = _ := (by rw [TcpEffect.Tcp.layer_unblocked_frame told]; rfl : _ = _).trans drained.time
  rw [← time] at drained below
  have start := drained.of_settled rfl (.of_unblocked laws (fun _ => id) (fun marks _ => .walked marks) told)
  refine ⟨_, places, walk (SettledUpTo mem now _ places places.val)
    ⟨UScalar.eq_of_val_eq (by rw [effNow_val]; dsimp only; rw [effNow_val]; omega), start.count, start.rows⟩
    fun _ _ _ _ step held => ?_⟩
  unfold TcpEffect.timersAt at step
  obtain ⟨⟨slot, _⟩, read, step⟩ := Library.bind_ok_inv step
  simp only [uncurry_apply_pair] at step
  cases slot with
  | none =>
    cases Library.ok_inj step
    exact held.of_settled held.time (.of_rows (fun _ _ => id) (laws.rows.2.2.2 _ _ _ read))
  | some =>
    obtain ⟨_, row, step⟩ := Library.bind_ok_inv step
    cases Library.ok_inj step
    exact held.of_settled held.time (.of_write laws read rfl (fun _ _ => id) (.of_row_timers below row))

end TcpTop
