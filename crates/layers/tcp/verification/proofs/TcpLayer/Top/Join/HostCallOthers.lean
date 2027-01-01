import TcpLayer.Effect.Tcp.LessonWalk
import TcpLayer.Lemmas.Tier1.RowsAfterFlush
import TcpLayer.Top.Join.ResolutionHost
import TcpLayer.Top.Join.SettleOthers

/-! # A call about one row leaves every other row as it was

Whatever the call answers, by name or by place. An active OPEN is not one of them: the resets that other rows owe to the
same pair of sockets go out before its SYN (`open_active_same`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopJoin TcpLayerStepClock
open fictionet_interface_streams.tcp (TcpHostAnswer TcpHostCall)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {before after : Tcp M Bf Rn Rw Ow} {at_ : Usize}

/-- The row that the call is about. An active OPEN is about more than one: it takes the resets that other rows owe. -/
def rowOfCall : TcpHostCall → Option Usize
  | .OpenActive .. => none
  | .OpenPassive row _ _ => some row
  | .SendWritten who _ _ | .ReceiveRead who _ | .Close who | .Abort who | .Status who | .Set who _ | .Release who =>
    some who.row

private theorem open_passive_others (laws : TcpStorageLaws mem) {port bound answer}
    (run : Tcp.host_open_passive mem before at_ port bound = ok (answer, after)) : OthersSame mem at_ before after := by
  cases (TcpLayerHostOpenPassive.host_open_passive_effect mem before at_ port bound answer after).mp run with
  | unfilled | refused | busy => exact same_rows rfl
  | @gone row _ _ _ _ _ _ _ flush _ select => exact (flush_others laws flush).trans (written_back laws select (row := row) rfl)
  | opened _ _ _ _ flush _ select => exact (flush_others laws flush).trans (written_back laws select rfl)
  | failed _ _ _ _ flush _ select => exact (flush_others laws flush).trans (written_back laws select rfl)

/-- A passive OPEN leaves every other place as it is read. -/
theorem open_passive_elsewhere (laws : TcpStorageLaws mem) {port bound answer}
    (run : Tcp.host_open_passive mem before at_ port bound = ok (answer, after)) {slot : Usize} (other : slot ≠ at_) :
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row after.rows slot =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row before.rows slot := by
  cases (TcpLayerHostOpenPassive.host_open_passive_effect mem before at_ port bound answer after).mp run with
  | unfilled | refused | busy => rfl
  | gone _ _ _ _ flush _ select =>
    rw [laws.rows.2.2.2 _ _ _ select]; exact TcpLayerTier1.row_of_flush laws flush other
  | opened _ _ _ _ flush _ select | failed _ _ _ _ flush _ select =>
    rw [(laws.rows.2.1 _ _ _ _ select _).2, ite_eq_right other]; exact TcpLayerTier1.row_of_flush laws flush other

private theorem release_others (laws : TcpStorageLaws mem) {now who answer}
    (run : Tcp.host_release mem before now who = ok (answer, after)) : OthersSame mem who.row before after := by
  rw [TcpEffect.Tcp.host_release_eq] at run
  obtain ⟨⟨found, restore⟩, named, run⟩ := Library.bind_ok_inv run
  have others (row : Option (conn.Conn Bf Rn)) : OthersSame mem who.row before (restore row) :=
    .of_named_mut laws (fun _ _ _ => rfl) named row fun _ _ _ _ other => absurd rfl other
  cases found with
  | none => obtain ⟨-, rfl⟩ := Library.ok_pair_inj run; exact others none
  | some =>
    obtain ⟨closed, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    exact { others (some closed) with }

theorem host_call_others (laws : TcpStorageLaws mem) {now : U64} {call : TcpHostCall} {answer : TcpHostAnswer}
    (row : rowOfCall call = some at_) (run : Tcp.host_call mem before now call = ok (answer, after)) :
    OthersSame mem at_ before after := by
  rw [TcpEffect.Tcp.host_call_eq] at run
  obtain ⟨⟨_, clocked⟩, clock, run⟩ := Library.bind_ok_inv run
  refine (same_rows (step_clock_rows clock).1).trans ?_
  cases call <;> cases row
  case OpenPassive => exact open_passive_others laws run
  case SendWritten => exact .of_host_send laws (fun _ _ _ => rfl) (fun _ _ _ => absurd rfl) run
  case ReceiveRead => exact .of_host_receive laws (fun _ _ _ => rfl) (fun _ _ _ => absurd rfl) (fun _ => absurd rfl) run
  case Close => exact .of_host_close laws (fun _ _ _ => rfl) (fun _ _ => absurd rfl) run
  case Abort => exact (RowsRel.of_host_abort laws (fun _ _ _ => rfl) (fun _ _ _ => absurd rfl) run).1
  case Status =>
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    exact same_rows rfl
  case Set => exact .of_host_set laws (fun _ _ _ => rfl) (fun _ _ _ => ⟨absurd rfl, absurd rfl⟩) run
  case Release => exact release_others laws run

/-- SEND, CLOSE and ABORT by place. -/
theorem call_at_others (laws : TcpStorageLaws mem) {now : U64}
    (run : (∃ data said, stream.Tcp.write_send_at mem before now at_ data = ok (said, after)) ∨
      (∃ said, stream.Tcp.close_at mem before now at_ = ok (said, after)) ∨
      ∃ said, stream.Tcp.abort_at mem before now at_ = ok (said, after)) : OthersSame mem at_ before after := by
  rcases run with ⟨_, _, run⟩ | ⟨_, run⟩ | ⟨_, run⟩ <;>
  · simp only [stream.Tcp.write_send_at, stream.Tcp.close_at, stream.Tcp.abort_at, step_clock_eq, stepped_eq, bind_ok,
      uncurry_apply_pair] at run
    obtain ⟨⟨found, _⟩, select, run⟩ := Library.bind_ok_inv run
    cases found with
    | none => obtain ⟨-, rfl⟩ := Library.ok_pair_inj run; exact same_rows (laws.rows.2.2.2 _ _ _ select)
    | some => walk_lesson with_reducible (obtain ⟨-, rfl⟩ := Library.ok_pair_inj run; exact written_back laws select rfl)

end TcpTop
