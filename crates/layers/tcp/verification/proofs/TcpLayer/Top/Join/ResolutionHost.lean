import TcpLayer.Top.Join.ResolutionHost.Calls
import TcpLayer.Top.Join.ResolutionHost.HostOpenActive
import TcpLayer.Top.Join.ResolutionHost.HostRelease
import TcpLayer.Effect.Tcp.HostCall
import RfcFormTcpInPlace

/-! # What the public host call does to the rows

`callRows_in_place`: a taken OPEN gives its row the next generation and no waiter, a
taken RELEASE leaves its row released, and every other call keeps the rows. SEND carries
them through the caller's write into the send room and the native call. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

theorem step_clock_rows {s s1 : Tcp M Bf Rn Rw Ow} {now t : U64}
    (run : Tcp.step_clock mem s now = ok (t, s1)) : s1.rows = s.rows ∧ s1.generation = s.generation := by
  rw [TcpLayerStepClock.step_clock_ite] at run
  split at run <;> (obtain ⟨-, rfl⟩ := Library.ok_pair_inj run; exact ⟨rfl, rfl⟩)

private theorem send_call_rows_and_markers (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow} {now : U64}
    {nm count urgent} {x : fictionet_interface_streams.tcp.TcpHostAnswer}
    (run : Tcp.host_call mem s now (.SendWritten nm count urgent) = ok (x, s')) :
    RowsKept mem s s' ∧ StableWaiters mem s s' := by
  rw [TcpEffect.Tcp.host_call_eq] at run
  obtain ⟨⟨now1, s1⟩, clock, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  have same := (step_clock_rows clock).1
  have stable : StableWaiters mem s s1 := .of_rows (fun _ _ => rfl) same
  exact ⟨(RowsKept.of_rows same).trans (rowsKept_host_send laws run),
    StableWaiters.trans stable (host_send_markers laws run)⟩

theorem callRows_host_call_with_markers (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow} {now : U64}
    (counted : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    {c : fictionet_interface_streams.tcp.TcpHostCall}
    {x : fictionet_interface_streams.tcp.TcpHostAnswer}
    (run : Tcp.host_call mem s now c = ok (x, s')) : CallRows mem s s' c x ∧ CallWaitersKept mem s s' := by
  rw [TcpEffect.Tcp.host_call_eq] at run
  obtain ⟨⟨now1, s1⟩, clock, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  obtain ⟨rows, generation⟩ := step_clock_rows clock
  have counted' : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s1.rows = ok n := by
    rw [rows]; exact counted
  suffices CallRows mem s1 s' c x ∧ CallWaitersKept mem s1 s' by
    exact ⟨this.1.after_rowsKept rows generation,
      .after_stable (.of_rows (fun _ _ => rfl) rows) generation this.2⟩
  cases c <;> dsimp only at run
  case OpenActive => exact callRows_host_open_active_with_markers laws counted' run
  case OpenPassive => exact callRows_host_open_passive_with_markers laws counted' run
  case SendWritten => exact ⟨.of_rowsKept (rowsKept_host_send laws run)
      (fun opens => by cases opens) (fun _ same => by cases same), (host_send_markers laws run).call⟩
  case ReceiveRead => exact ⟨.kept (rowsTaken_host_receive laws run)
      (fun opens => by cases opens) (fun _ same => by cases same), host_receive_markers laws run⟩
  case Close => exact ⟨.of_rowsKept (rowsKept_host_close laws run)
      (fun opens => by cases opens) (fun _ same => by cases same), host_close_markers laws run⟩
  case Release => exact callRows_host_release_with_markers laws counted' run
  case Abort =>
    obtain ⟨rows, over⟩ := rowsKept_host_abort laws run
    refine ⟨.of_rowsKept rows (fun opens => by cases opens) ?_, host_abort_markers laws run⟩
    intro who same taken
    cases same
    exact ⟨rfl, (over taken).imp_left fun ⟨old, read, named⟩ => ⟨old, slotSome_of_read laws counted' read, named⟩⟩
  case Status =>
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    exact ⟨.of_rowsKept (.refl _) (fun opens => by cases opens) (fun _ same => by cases same), .of_rows rfl⟩
  case Set => exact ⟨.of_rowsKept (rowsKept_host_set laws run)
      (fun opens => by cases opens) (fun _ same => by cases same), host_set_markers laws run⟩

theorem callRows_host_call (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow} {now : U64}
    (counted : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    {c : fictionet_interface_streams.tcp.TcpHostCall}
    {x : fictionet_interface_streams.tcp.TcpHostAnswer}
    (run : Tcp.host_call mem s now c = ok (x, s')) : CallRows mem s s' c x :=
  (callRows_host_call_with_markers laws counted run).1

theorem callRows_in_place_with_markers (laws : TcpStorageLaws mem) {before after : Tcp M Bf Rn Rw Ow}
    (counted : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count before.rows = ok n)
    {now : U64} {q : fictionet_interface_streams.tcp.TcpHostCall × Slice U8}
    {answer : fictionet_interface_streams.tcp.TcpHostAnswer × List U8}
    (call : TcpProtoSpec.HostCalls.inPlaceCall mem before now q = ok (answer, after)) :
    CallRows mem before after q.1 answer.1 ∧ CallWaitersKept mem before after := by
  obtain ⟨c, data⟩ := q
  unfold TcpProtoSpec.HostCalls.inPlaceCall at call
  cases c <;> dsimp only at call
  case SendWritten =>
    obtain ⟨⟨room, back⟩, roomRun, call⟩ := Library.bind_ok_inv call
    simp only [uncurry_apply_pair] at call
    obtain ⟨⟨_, s2⟩, hostRun, call⟩ := Library.bind_ok_inv call
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj call
    obtain ⟨later, laterMarks⟩ := send_call_rows_and_markers laws hostRun
    refine ⟨.of_rowsKept (RowsKept.trans ?_ later)
      (fun opens => by cases opens) (fun _ same => by cases same),
      (StableWaiters.trans ?_ laterMarks).call⟩
    · split <;> exact rowsKept_send_room laws roomRun _
    · split <;> exact send_room_markers laws roomRun _
  case ReceiveRead =>
    obtain ⟨_, _, call⟩ := Library.bind_ok_inv call
    obtain ⟨⟨_, s2⟩, hostRun, call⟩ := Library.bind_ok_inv call
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj call
    exact callRows_host_call_with_markers laws counted hostRun
  all_goals
    obtain ⟨⟨_, s2⟩, hostRun, call⟩ := Library.bind_ok_inv call
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj call
    exact callRows_host_call_with_markers laws counted hostRun

theorem callRows_in_place (laws : TcpStorageLaws mem) {before after : Tcp M Bf Rn Rw Ow}
    (counted : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count before.rows = ok n)
    {now : U64} {q : fictionet_interface_streams.tcp.TcpHostCall × Slice U8}
    {answer : fictionet_interface_streams.tcp.TcpHostAnswer × List U8}
    (call : TcpProtoSpec.HostCalls.inPlaceCall mem before now q = ok (answer, after)) :
    CallRows mem before after q.1 answer.1 :=
  (callRows_in_place_with_markers laws counted call).1

end TcpLayerTopJoin
