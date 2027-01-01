import TcpLayer.Effect.Tcp.LessonWalk
import TcpLayer.Effect.Tcp.PullReportLoop
import TcpLayer.Effect.Tcp.Refit
import TcpLayer.Lemmas.Close.Pull
import TcpLayer.Top.Join.HostCallOthers

/-! # What every write of a row leaves, a call about one row leaves

The host changes its rows by `row_mut` alone. So a property of the memory behind the rows that each such write keeps
(`WritesKeep`), as what a heap was asked for, is kept by a call about one row (`rowOfCall`), a settlement and the pull of
a report. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopJoin TcpLayerStepClock
open fictionet_interface_streams.tcp (TcpHostAnswer TcpHostCall)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {before after : Tcp M Bf Rn Rw Ow} {at_ : Usize}
  {now : U64} {I : Rw → Prop}

/-- Each write of one row keeps `I`. -/
abbrev WritesKeep (mem : memory.Memory M Bf Rn Rw Ow) (I : Rw → Prop) : Prop :=
  ∀ {rows i old back}, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut rows i = ok (old, back) → I rows →
    ∀ new, I (back new)

variable (writes : WritesKeep mem I) (held : I before.rows)
include writes held

private theorem flush_rows (run : Tcp.flush_row_reset mem before at_ = ok after) : I after.rows := by
  cases (TcpLayerFlushRowReset.flush_row_reset_effect mem before at_ after).mp run with
  | vacant slot | quiet slot => exact writes slot held _
  | owed slot _ owe =>
    have wrote := writes slot held
    rcases (TcpEffect.owe_with_ts_effect ..).mp owe with _ | _ | ⟨_, queue⟩ | ⟨_, queue⟩
    · exact wrote _
    · exact wrote _
    all_goals cases queue <;> exact wrote _

private theorem open_passive_rows {port bound answer}
    (run : Tcp.host_open_passive mem before at_ port bound = ok (answer, after)) : I after.rows := by
  cases (TcpLayerHostOpenPassive.host_open_passive_effect mem before at_ port bound answer after).mp run with
  | unfilled | refused | busy => exact held
  | gone _ _ _ _ flush _ slot | failed _ _ _ _ flush _ slot | opened _ _ _ _ flush _ slot =>
    exact writes slot (flush_rows writes held flush) _

private theorem named_rows {who found back} (named : stream.Tcp.named_mut mem before who = ok (found, back)) (new) :
    I (back new).rows := by
  cases (TcpEffect.named_mut_effect mem before who found back).mp named with
  | missing slot | stale slot | live slot => exact writes slot held _

theorem host_call_rows {call : TcpHostCall} {answer : TcpHostAnswer} (row : rowOfCall call = some at_)
    (run : Tcp.host_call mem before now call = ok (answer, after)) : I after.rows := by
  rw [TcpEffect.Tcp.host_call_eq, step_clock_eq, bind_ok, uncurry_apply_pair, stepped_eq] at run
  generalize stepped : ({ before with clock := effNow before now } : Tcp M Bf Rn Rw Ow) = start at run
  have held : I start.rows := stepped ▸ held
  cases call <;> cases row
  case OpenPassive => exact open_passive_rows writes held run
  case Status => obtain ⟨_, -, run⟩ := Library.bind_ok_inv run; obtain ⟨-, rfl⟩ := Library.ok_pair_inj run; exact held
  case Release =>
    dsimp only at run
    rw [TcpEffect.Tcp.host_release_eq] at run
    obtain ⟨⟨_, _⟩, named, run⟩ := Library.bind_ok_inv run
    have wrote := named_rows writes held named
    walk_lesson with_reducible (obtain ⟨-, rfl⟩ := Library.ok_pair_inj run; exact wrote _)
  all_goals
    dsimp only at run
    first
      | rw [TcpEffect.Tcp.host_send_eq] at run
      | rw [TcpEffect.Tcp.host_receive_eq] at run
      | rw [TcpEffect.Tcp.host_close_eq] at run
      | rw [TcpEffect.Tcp.host_abort_eq] at run
      | rw [TcpEffect.Tcp.host_set_eq] at run
    obtain ⟨⟨_, _⟩, slot, run⟩ := Library.bind_ok_inv run
    have wrote := writes slot held
    walk_lesson with_reducible (obtain ⟨-, rfl⟩ := Library.ok_pair_inj run; exact wrote _)

theorem abort_at_rows {said : Option Bool} (run : stream.Tcp.abort_at mem before now at_ = ok (said, after)) : I after.rows := by
  unfold stream.Tcp.abort_at at run
  rw [step_clock_eq, bind_ok, uncurry_apply_pair, stepped_eq] at run
  obtain ⟨⟨_, _⟩, slot, run⟩ := Library.bind_ok_inv run
  have wrote := writes slot held
  walk_lesson with_reducible (obtain ⟨-, rfl⟩ := Library.ok_pair_inj run; exact wrote _)

theorem settle_rows {did : Bool} (run : Tcp.settle mem before at_ = ok (did, after)) : I after.rows := by
  rw [TcpEffect.Tcp.settle_eq] at run
  walk_lesson with_reducible (first
    | (obtain ⟨-, rfl⟩ := Library.ok_pair_inj run; first | exact held | exact writes (by assumption) (by assumption) _)
    | (obtain ⟨_, flush, run⟩ := Library.bind_ok_inv run; have flushed := flush_rows writes held flush))

theorem refit_rows (laws : TcpStorageLaws mem) {replacement : memory.RowMemory Bf Rn} {did : Bool}
    (run : Tcp.refit mem before at_ replacement = ok (did, after)) : I after.rows := by
  have placed {mid receive send} (held : I mid.rows) (step : TcpEffect.Tcp.Placed mem at_ replacement receive send mid after) :
      I after.rows := by
    cases step with
    | fitted slot | empty slot => exact writes slot held _
  cases TcpEffect.Tcp.refit_cases ((bufLaw laws).as_ref _) ((bufLaw laws).as_ref _) run with
  | long => exact held
  | kept settle => exact settle_rows writes held settle
  | settled _ settle step => exact placed (settle_rows writes held settle) step
  | rested _ _ _ step => exact placed held step

omit held in
private theorem pull_loop_rows (left : Nat) {rows rows' : Rw} {owed owed' : Bool} {count from_ : Usize} {report}
    (held : I rows) (enough : count.val - from_.val ≤ left)
    (run : Tcp.pull_report_loop mem rows owed count from_ = ok (report, rows', owed')) : I rows' := by
  induction left generalizing rows from_ with
  | zero =>
    rw [TcpEffect.Tcp.pull_report_loop_eq, ite_eq_right (by scalar_tac)] at run
    cases Library.ok_inj run; exact held
  | succ left next =>
    rw [TcpEffect.Tcp.pull_report_loop_eq] at run
    split at run
    · obtain ⟨⟨_, _⟩, slot, run⟩ := Library.bind_ok_inv run
      have wrote := writes slot held
      walk_lesson with_reducible (first
        | (cases Library.ok_inj run; exact wrote _)
        | (obtain ⟨_, step, run⟩ := Library.bind_ok_inv run
           exact next (wrote _) (by have := TcpLayerArrive.add_ok _ _ _ step; scalar_tac) run))
    · cases Library.ok_inj run; exact held

theorem pull_rows {up} (run : (tcpTakes mem).pull before now = ok (up, after)) : I after.rows := by
  replace run := (TcpLayerTopClosePull.takes_pull_spec mem before now).symm.trans run
  split at run
  · rw [TcpEffect.Tcp.pull_report_eq] at run
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, _, _⟩, loop, run⟩ := Library.bind_ok_inv run
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    exact pull_loop_rows writes _ (by split <;> exact held) le_rfl loop
  · obtain ⟨-, rfl⟩ := Library.ok_pair_inj run; exact held

end TcpTop
