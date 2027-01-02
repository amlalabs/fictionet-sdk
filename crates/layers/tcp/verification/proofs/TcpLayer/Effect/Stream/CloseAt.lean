import FictionetLayerTcp.Groups.stream_Tcp_close_at
import TcpLayer.Effect.Conn.MatchesName
import TcpLayer.Effect.Tcp.HostCall
import TcpLayer.Effect.Tcp.HostClose
import TcpLayer.Effect.Tcp.StepClock

/-! # `Tcp::close_at`, the one place proofs read it

It is the CLOSE of `host_call` on the name the place holds, except on a CLOSED row the program still
holds: there it answers before it writes the time to the row. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open fictionet_interface_streams.tcp (TcpError TcpHostAnswer TcpHostCall)

set_option autoImplicit false

namespace TcpEffect

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow)
  (now : U64) (place : Usize)

/-- The answer of `close_at` as `host_call` gives it. -/
def closeSaid : Option (core.result.Result Unit TcpError) → TcpHostAnswer
  | some (.Ok _) => .Taken
  | some (.Err why) => .Refused why
  | none => .Refused .ConnectionDoesNotExist

/-- No row at the place. -/
theorem close_at_vacant {back : Option (conn.Conn Bf Rn) → Rw} (generation : U64)
    (select : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut
      (TcpLayerStepClock.stepped s now).rows place = ok (none, back)) :
    fictionet_layer_tcp.Tcp.host_call mem s now (.Close ⟨place, generation⟩) = (do
      let (o, next) ← stream.Tcp.close_at mem s now place
      ok (closeSaid o, next)) := by
  simp only [stream.Tcp.close_at, Tcp.host_call_eq, Tcp.host_close_eq, TcpLayerStepClock.step_clock_eq, bind_ok,
    uncurry_apply_pair, select, closeSaid]

/-- A row that is not CLOSED, or that the program released. -/
theorem close_at_seated {row : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    (select : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut
      (TcpLayerStepClock.stepped s now).rows place = ok (some row, back))
    (other : row.incarnation.state = .Closed → row.orphaned = true) :
    fictionet_layer_tcp.Tcp.host_call mem s now (.Close ⟨place, row.generation⟩) = (do
      let (o, next) ← stream.Tcp.close_at mem s now place
      ok (closeSaid o, next)) := by
  have same : ∀ state, row.incarnation.state = state → { row.incarnation with state := state } = row.incarnation := by
    rintro _ rfl; rfl
  have asRead : ∀ state, row.incarnation.state = state →
      { row with incarnation := { row.incarnation with state := state } } = row := by
    rintro _ rfl; rfl
  simp only [stream.Tcp.close_at, Tcp.host_call_eq, Tcp.host_close_eq, TcpLayerStepClock.step_clock_eq, bind_ok,
    uncurry_apply_pair, select, conn.Conn.matches_name_eq]
  by_cases released : row.orphaned = true
  · cases state : row.incarnation.state <;>
      simp only [asRead _ state, bind_ok, uncurry_apply_pair] <;>
      simp only [released, Bool.not_true, Bool.false_and, Bool.or_true, Bool.false_eq_true, ↓reduceIte, bind_ok,
        uncurry_apply_pair, closeSaid]
  · have held : row.orphaned = false := by simpa using released
    cases state : row.incarnation.state
    case Closed => exact absurd (other state) released
    all_goals
      simp only [same _ state, bind_ok, uncurry_apply_pair, held, Bool.not_false, Bool.true_and,
        decide_true, ↓reduceIte, Bool.or_self, Bool.false_eq_true, Std.bind_assoc]
      refine congrArg (Std.bind _) (funext fun time => ?_)
      refine congrArg (Std.bind _) (funext fun ran => ?_)
      obtain ⟨res, next⟩ := ran
      simp only [uncurry_apply_pair, Std.bind_assoc]
      refine congrArg (Std.bind _) (funext fun owes => ?_)
      cases res <;> simp only [Std.bind_assoc, bind_ok, uncurry_apply_pair, closeSaid]

/-- A CLOSED row, or one that the program released. -/
theorem close_at_gone {row : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    (select : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut
      (TcpLayerStepClock.stepped s now).rows place = ok (some row, back))
    (gone : row.incarnation.state = .Closed ∨ row.orphaned = true) :
    stream.Tcp.close_at mem s now place =
      ok (some (.Err .ConnectionDoesNotExist), { TcpLayerStepClock.stepped s now with rows := back (some row) }) := by
  have same : ∀ state, row.incarnation.state = state → { row.incarnation with state := state } = row.incarnation := by
    rintro _ rfl; rfl
  simp only [stream.Tcp.close_at, TcpLayerStepClock.step_clock_eq, bind_ok, uncurry_apply_pair, select]
  cases state : row.incarnation.state <;>
    simp only [same _ state, bind_ok, uncurry_apply_pair, Bool.true_or, Bool.false_or, ↓reduceIte]
  all_goals exact ite_eq_left (gone.resolve_left fun closed => nomatch state.symm.trans closed)

end TcpEffect
