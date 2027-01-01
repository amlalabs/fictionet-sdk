import TcpLayer.Effect.SliceUpdate
import TcpLayer.Effect.Tcp.LessonWalk
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Generation.Keep
import TcpLayer.Lemmas.Close.Pull
import TcpLayer.Top.Join.HostCallOthers

/-! # A call about one row takes no reset out of the queue

The resets that the host owes leave the queue when a segment is made. A call about one row (`rowOfCall`), a settlement
and the pull of a report make none, so the queue is no shorter after them (`OwedGrows`). Its places stay, and a name that
the host gave is given. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpProtoSpec.HostCalls (RowPlaces)
open TcpLayerTopInv TcpLayerTopJoin TcpLayerStepClock
open fictionet_interface_streams.tcp (TcpHostAnswer TcpHostCall)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {before after : Tcp M Bf Rn Rw Ow} {at_ : Usize}
  {memoryOf : RowPlaces → Option (memory.RowMemory Bf Rn)} {sizes : Option RowPlaces} {now : U64}

/-- The queue of resets is no shorter and has the places it had, and the host took no name back. -/
structure OwedGrows (laws : TcpStorageLaws mem) (before after : Tcp M Bf Rn Rw Ow) : Prop where
  owed : before.owed_len.val ≤ after.owed_len.val
  places : ((owedLaw laws).view after.owed).length = ((owedLaw laws).view before.owed).length
  names : before.generation.val ≤ after.generation.val

variable {laws : TcpStorageLaws mem}

theorem OwedGrows.trans {last : Tcp M Bf Rn Rw Ow} (first : OwedGrows laws before after) (then_ : OwedGrows laws after last) :
    OwedGrows laws before last :=
  ⟨first.owed.trans then_.owed, then_.places.trans first.places, first.names.trans then_.names⟩

theorem OwedGrows.of_same
    (same : (after.owed, after.owed_len, after.generation) = (before.owed, before.owed_len, before.generation)) :
    OwedGrows laws before after := by
  obtain ⟨owed, length, names⟩ : _ ∧ _ ∧ _ := by simpa only [Prod.mk.injEq] using same
  exact ⟨length ▸ le_rfl, owed ▸ rfl, names ▸ le_rfl⟩

private theorem owe_grows {ends reply tos hop_limit ts_present ts_val ts_ecr}
    (run : Tcp.owe_with_ts mem before ends reply tos hop_limit ts_present ts_val ts_ecr = ok after) :
    OwedGrows laws before after := by
  rcases (TcpEffect.owe_with_ts_effect ..).mp run with _ | _ | ⟨_, queue⟩ | ⟨_, queue⟩
  · exact .of_same rfl
  · exact .of_same rfl
  all_goals
    obtain ⟨_, lent, back⟩ := (owedLaw laws).as_mut before.owed
    cases queue with
    | full lent' =>
      cases Library.ok_inj (lent.symm.trans lent')
      exact ⟨le_rfl, congrArg Slice.length (back _ rfl), le_rfl⟩
    | queued lent' _ _ _ write grow =>
      cases Library.ok_inj (lent.symm.trans lent')
      have length := TcpLayerQueue.update_len write
      exact ⟨(Nat.le_succ _).trans_eq (TcpLayerArrive.add_ok _ _ _ grow).symm,
        (congrArg Slice.length (back _ length)).trans length, le_rfl⟩

private theorem flush_grows (run : Tcp.flush_row_reset mem before at_ = ok after) : OwedGrows laws before after := by
  cases (TcpLayerFlushRowReset.flush_row_reset_effect mem before at_ after).mp run with
  | vacant | quiet => exact .of_same rfl
  | owed _ _ owe => have grows := owe_grows (laws := laws) owe; exact ⟨grows.owed, grows.places, grows.names⟩

private theorem open_passive_grows {port bound answer}
    (run : Tcp.host_open_passive mem before at_ port bound = ok (answer, after)) : OwedGrows laws before after := by
  cases (TcpLayerHostOpenPassive.host_open_passive_effect mem before at_ port bound answer after).mp run with
  | unfilled | refused | busy => exact .of_same rfl
  | gone _ _ _ _ flush | failed _ _ _ _ flush => exact (flush_grows flush).trans (.of_same rfl)
  | opened _ _ _ _ flush next =>
    have grows := flush_grows (laws := laws) flush
    exact ⟨grows.owed, grows.places, grows.names.trans ((Nat.le_succ _).trans_eq (TcpLayerArrive.add_ok _ _ _ next).symm)⟩

private theorem release_same {who answer} (run : Tcp.host_release mem before now who = ok (answer, after)) :
    (after.owed, after.owed_len, after.generation) = (before.owed, before.owed_len, before.generation) := by
  rw [TcpEffect.Tcp.host_release_eq] at run
  obtain ⟨⟨found, back⟩, named, run⟩ := Library.bind_ok_inv run
  have same (row) : ((back row).owed, (back row).owed_len, (back row).generation) =
      (before.owed, before.owed_len, before.generation) := by
    cases (TcpEffect.named_mut_effect mem before who found back).mp named <;> rfl
  cases found with
  | none => obtain ⟨-, rfl⟩ := Library.ok_pair_inj run; exact same _
  | some =>
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    exact same _

theorem host_call_owed_grows {call : TcpHostCall} {answer : TcpHostAnswer} (row : rowOfCall call = some at_)
    (run : Tcp.host_call mem before now call = ok (answer, after)) : OwedGrows laws before after := by
  rw [TcpEffect.Tcp.host_call_eq, step_clock_eq, bind_ok, uncurry_apply_pair, stepped_eq] at run
  suffices grows : OwedGrows laws { before with clock := effNow before now } after from
    ⟨grows.owed, grows.places, grows.names⟩
  cases call <;> cases row
  case OpenPassive => exact open_passive_grows run
  case Abort => obtain ⟨_, _, rfl⟩ := TcpLayerGeneration.host_abort_only run; exact .of_same rfl
  case Release => exact .of_same (release_same run)
  case Status =>
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    exact .of_same rfl
  all_goals
    dsimp only at run
    first
      | rw [TcpEffect.Tcp.host_send_eq] at run
      | rw [TcpEffect.Tcp.host_receive_eq] at run
      | rw [TcpEffect.Tcp.host_close_eq] at run
      | rw [TcpEffect.Tcp.host_set_eq] at run
    refine .of_same ?_
    walk_lesson with_reducible lesson_return

theorem abort_at_owed_grows {said : Option Bool} (run : stream.Tcp.abort_at mem before now at_ = ok (said, after)) :
    OwedGrows laws before after := by
  unfold stream.Tcp.abort_at at run
  rw [step_clock_eq, bind_ok, uncurry_apply_pair, stepped_eq] at run
  refine .of_same ?_
  walk_lesson with_reducible lesson_return

private theorem settle_alone_grows {did : Bool} (run : Tcp.settle mem before at_ = ok (did, after)) :
    OwedGrows laws before after := by
  rw [TcpEffect.Tcp.settle_eq] at run
  walk_lesson with_reducible (first
    | (obtain ⟨-, rfl⟩ := Library.ok_pair_inj run; exact .of_same rfl)
    | (obtain ⟨_, flush, run⟩ := Library.bind_ok_inv run; refine (flush_grows flush).trans ?_))

variable (laws)

theorem settle_owed_grows {did : Bool} (run : settleWith mem memoryOf before at_ sizes = ok (did, after)) :
    OwedGrows laws before after := by
  rcases settleWith_cases laws run with ⟨-, rfl, -⟩ | ⟨_, settle, rfl | ⟨-, ⟨_, rfl⟩, -⟩⟩ | ⟨-, -, -, ⟨_, rfl⟩, -⟩
  · exact .of_same rfl
  · exact settle_alone_grows settle
  · exact (settle_alone_grows settle).trans (.of_same rfl)
  · exact .of_same rfl

/-- `Tcp::refit` alone, whatever memory it brings. -/
theorem refit_owed_grows {replacement : memory.RowMemory Bf Rn} {did : Bool}
    (run : Tcp.refit mem before at_ replacement = ok (did, after)) : OwedGrows laws before after :=
  settle_owed_grows (memoryOf := fun _ => some replacement) (sizes := some ⟨0#usize, 0#usize, 0#usize, 0#usize⟩) laws run

theorem pull_owed_grows {up} (run : (tcpTakes mem).pull before now = ok (up, after)) : OwedGrows laws before after := by
  replace run := (TcpLayerTopClosePull.takes_pull_spec mem before now).symm.trans run
  refine .of_same ?_
  split at run
  · split at run <;>
    · rw [TcpEffect.Tcp.pull_report_eq] at run
      walk_lesson with_reducible lesson_return
  · obtain ⟨-, rfl⟩ := Library.ok_pair_inj run; rfl

end TcpTop
