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

private theorem rowsKept_send_call (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow} {now : U64}
    {nm count urgent} {x : fictionet_interface_streams.tcp.TcpHostAnswer}
    (run : Tcp.host_call mem s now (.SendWritten nm count urgent) = ok (x, s')) : RowsKept mem s s' := by
  rw [TcpEffect.Tcp.host_call_eq] at run
  obtain ⟨⟨now1, s1⟩, clock, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  exact (RowsKept.of_rows (step_clock_rows clock).1).trans (rowsKept_host_send laws run)

theorem callRows_host_call (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow} {now : U64}
    (counted : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    {c : fictionet_interface_streams.tcp.TcpHostCall}
    {x : fictionet_interface_streams.tcp.TcpHostAnswer}
    (run : Tcp.host_call mem s now c = ok (x, s')) : CallRows mem s s' c x := by
  rw [TcpEffect.Tcp.host_call_eq] at run
  obtain ⟨⟨now1, s1⟩, clock, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  obtain ⟨rows, generation⟩ := step_clock_rows clock
  have counted' : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s1.rows = ok n := by
    rw [rows]; exact counted
  refine .after_rowsKept rows generation ?_
  cases c <;> dsimp only at run
  case OpenActive => exact callRows_host_open_active laws counted' run
  case OpenPassive => exact callRows_host_open_passive laws counted' run
  case SendWritten => exact .kept (rowsKept_host_send laws run) (fun opens => by cases opens)
  case ReceiveRead => exact .kept (rowsKept_host_receive laws run) (fun opens => by cases opens)
  case Close => exact .kept (rowsKept_host_close laws run) (fun opens => by cases opens)
  case Release => exact callRows_host_release laws counted' run
  case Abort => exact .kept (rowsKept_host_abort laws run) (fun opens => by cases opens)
  case Status =>
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    exact .kept (.refl _) (fun opens => by cases opens)
  case Set => exact .kept (rowsKept_host_set laws run) (fun opens => by cases opens)

theorem callRows_in_place (laws : TcpStorageLaws mem) {before after : Tcp M Bf Rn Rw Ow}
    (counted : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count before.rows = ok n)
    {now : U64} {q : fictionet_interface_streams.tcp.TcpHostCall × Slice U8}
    {answer : fictionet_interface_streams.tcp.TcpHostAnswer × List U8}
    (call : TcpProtoSpec.HostCalls.inPlaceCall mem before now q = ok (answer, after)) :
    CallRows mem before after q.1 answer.1 := by
  obtain ⟨c, data⟩ := q
  unfold TcpProtoSpec.HostCalls.inPlaceCall at call
  cases c <;> dsimp only at call
  case SendWritten =>
    obtain ⟨⟨room, back⟩, roomRun, call⟩ := Library.bind_ok_inv call
    simp only [uncurry_apply_pair] at call
    obtain ⟨⟨_, s2⟩, hostRun, call⟩ := Library.bind_ok_inv call
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj call
    have written := rowsKept_send_room laws roomRun
    refine .kept (RowsKept.trans (b := match room with
      | none => back none
      | some (a, b) => back (some (TcpProtoSpec.HostCalls.writtenOver a data.val,
          TcpProtoSpec.HostCalls.writtenOver b (data.val.drop a.length)))) ?_ (rowsKept_send_call laws hostRun))
      (fun opens => by cases opens)
    split <;> exact written _
  case ReceiveRead =>
    obtain ⟨_, _, call⟩ := Library.bind_ok_inv call
    obtain ⟨⟨_, s2⟩, hostRun, call⟩ := Library.bind_ok_inv call
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj call
    exact callRows_host_call laws counted hostRun
  all_goals
    obtain ⟨⟨_, s2⟩, hostRun, call⟩ := Library.bind_ok_inv call
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj call
    exact callRows_host_call laws counted hostRun

theorem in_place_call_waiters_accounted (laws : TcpStorageLaws mem) {before after : Tcp M Bf Rn Rw Ow}
    (counted : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count before.rows = ok n)
    {now : U64} {q : fictionet_interface_streams.tcp.TcpHostCall × Slice U8}
    {answer : fictionet_interface_streams.tcp.TcpHostAnswer × List U8} {waits : Nat → Option Nat}
    (accounted : WaitersAccounted (mem := mem) before waits)
    (call : TcpProtoSpec.HostCalls.inPlaceCall mem before now q = ok (answer, after)) :
    WaitersAccounted (mem := mem) after waits :=
  accounted.of_waiterKept (.of_callRows (callRows_in_place laws counted call))

#print axioms in_place_call_waiters_accounted

end TcpLayerTopJoin
