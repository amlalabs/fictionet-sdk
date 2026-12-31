import StackProofs.Top.Glue.PollReturnsTcpHost
import StackProofs.Top.Glue.PollPublicTcpLifecycleStreamRows

/-! # CLOSE and ABORT of a row by its place return

The socket table names a row by its place alone. On the row found there `close_at` and `abort_at`
run the code that the host's CLOSE and ABORT run for the row's full name, so they return where the
host's calls do. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section Host

variable {M B G C O : Type} {mem : memory.Memory M B G C O}

local notation "rowOps" => mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

private theorem incarnation_as_read (row : conn.Conn B G) (state : conn.State) (read : row.incarnation.state = state) :
    { row.incarnation with state := state } = row.incarnation := by
  rw [← read]

private theorem matches_own_generation {row : conn.Conn B G} (kept : row.orphaned = false) :
    conn.Conn.matches_name mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row row.generation =
        ok true := by
  unfold conn.Conn.matches_name
  simp [kept]

theorem tcp_close_at_returns (law : RowsLawful rowOps) {host : Tcp M B G C O} {now : U64} {at_ : Usize}
    (close : ∀ generation, ∃ r, Tcp.host_call mem host now (.Close ⟨at_, generation⟩) = ok r) :
    ∃ answer next, stream.Tcp.close_at mem host now at_ = ok (answer, next) := by
  obtain ⟨_, first⟩ := close 0#u64
  rw [TcpEffect.Tcp.host_call_eq] at first
  obtain ⟨⟨now1, ticked⟩, clock, _⟩ := Library.bind_ok_inv first
  obtain ⟨found, back, _, borrow⟩ := law.1 ticked.rows at_
  unfold stream.Tcp.close_at
  simp only [clock, Std.bind_ok, uncurry_apply_pair, borrow]
  cases found with
  | none => exact ⟨_, _, rfl⟩
  | some row =>
    dsimp only
    obtain ⟨_, ran⟩ := close row.generation
    rw [TcpEffect.Tcp.host_call_eq] at ran
    simp only [clock, Std.bind_ok, uncurry_apply_pair, Tcp.host_close, borrow] at ran
    by_cases gone : row.orphaned = true
    · cases state : row.incarnation.state <;>
        (simp only [Std.bind_ok, uncurry_apply_pair, gone, Bool.or_true, ↓reduceIte]; exact ⟨_, _, rfl⟩)
    · have kept : row.orphaned = false := by simpa using gone
      have alive : (false || row.orphaned) = false := by rw [kept, Bool.false_or]
      simp only [matches_own_generation kept, Std.bind_ok, ↓reduceIte] at ran
      obtain ⟨i, clockEq, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨⟨result, row1⟩, closed, ran⟩ := Library.bind_ok_inv ran
      simp only [uncurry_apply_pair] at ran
      obtain ⟨owed, owedEq, ran⟩ := Library.bind_ok_inv ran
      cases result with
      | Ok _ =>
        cases state : row.incarnation.state <;>
          (simp only [Std.bind_ok, uncurry_apply_pair, incarnation_as_read row _ state, alive, Bool.true_or, ↓reduceIte,
            Bool.false_eq_true, closed, clockEq, owedEq]; exact ⟨_, _, rfl⟩)
      | Err e =>
        obtain ⟨te, named, _⟩ := Library.bind_ok_inv ran
        cases state : row.incarnation.state <;>
          (simp only [Std.bind_ok, uncurry_apply_pair, incarnation_as_read row _ state, alive, Bool.true_or, ↓reduceIte,
            Bool.false_eq_true, closed, clockEq, owedEq, named]; exact ⟨_, _, rfl⟩)

theorem tcp_abort_at_returns (law : RowsLawful rowOps) {host : Tcp M B G C O} {now : U64} {at_ : Usize}
    (abort : ∀ generation, ∃ r, Tcp.host_call mem host now (.Abort ⟨at_, generation⟩) = ok r) :
    ∃ answer next, stream.Tcp.abort_at mem host now at_ = ok (answer, next) := by
  obtain ⟨_, first⟩ := abort 0#u64
  rw [TcpEffect.Tcp.host_call_eq] at first
  obtain ⟨⟨now1, ticked⟩, clock, _⟩ := Library.bind_ok_inv first
  obtain ⟨found, back, _, borrow⟩ := law.1 ticked.rows at_
  unfold stream.Tcp.abort_at
  simp only [clock, Std.bind_ok, uncurry_apply_pair, borrow]
  cases found with
  | none => exact ⟨_, _, rfl⟩
  | some row =>
    dsimp only
    obtain ⟨_, ran⟩ := abort row.generation
    rw [TcpEffect.Tcp.host_call_eq] at ran
    simp only [clock, Std.bind_ok, uncurry_apply_pair, Tcp.host_abort, borrow] at ran
    by_cases gone : row.orphaned = true
    · cases state : row.incarnation.state <;>
        (simp only [Std.bind_ok, uncurry_apply_pair, gone, Bool.or_true, ↓reduceIte]; exact ⟨_, _, rfl⟩)
    · have kept : row.orphaned = false := by simpa using gone
      have alive : (false || row.orphaned) = false := by rw [kept, Bool.false_or]
      simp only [matches_own_generation kept, Std.bind_ok, ↓reduceIte] at ran
      obtain ⟨i, clockEq, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨due, dueEq, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨row1, ticks, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨⟨result, row2⟩, aborted, ran⟩ := Library.bind_ok_inv ran
      simp only [uncurry_apply_pair] at ran
      obtain ⟨owed, owedEq, _⟩ := Library.bind_ok_inv ran
      obtain ⟨success, asked⟩ : ∃ success, core.result.Result.is_ok result = ok success := by
        cases result <;> exact ⟨_, rfl⟩
      cases state : row.incarnation.state <;>
          (simp only [Std.bind_ok, uncurry_apply_pair, incarnation_as_read row _ state, alive, Bool.true_or, ↓reduceIte,
            Bool.false_eq_true, dueEq, ticks, aborted, clockEq, owedEq, asked]; exact ⟨_, _, rfl⟩)

end Host

variable {p : PublicProfile} {m : PublicModel p} {one : p.TcpTable}

theorem TcpTableLive.close_at (live : TcpTableLive p m one) (at_ : Usize) :
    ∃ answer next, stream.Tcp.close_at p.tcp.fictionet_layer_tcpmemoryMemoryInst one.host one.now at_ = ok (answer, next) ∧
      TcpTableLive p m { one with host := next } := by
  obtain ⟨answer, next, ran⟩ := tcp_close_at_returns (at_ := at_) p.storage.tcpLayer.rows fun generation =>
    let ⟨_, _, ran⟩ := live.host_call one.now (.Close ⟨at_, generation⟩) nofun nofun
    ⟨_, ran⟩
  exact ⟨answer, next, ran, live.ran (opens := fun _ => True) (.of_close_at p.storage.tcpLayer.rows ran)⟩

theorem TcpTableLive.abort_at (live : TcpTableLive p m one) (at_ : Usize) :
    ∃ answer next, stream.Tcp.abort_at p.tcp.fictionet_layer_tcpmemoryMemoryInst one.host one.now at_ = ok (answer, next) ∧
      TcpTableLive p m { one with host := next } := by
  obtain ⟨answer, next, ran⟩ := tcp_abort_at_returns (at_ := at_) p.storage.tcpLayer.rows fun generation =>
    let ⟨_, _, ran⟩ := live.host_call one.now (.Abort ⟨at_, generation⟩) nofun nofun
    ⟨_, ran⟩
  exact ⟨answer, next, ran, live.ran (opens := fun _ => True) (.of_abort_at p.storage.tcpLayer.rows ran)⟩

#print axioms TcpTableLive.close_at
#print axioms TcpTableLive.abort_at

end StackGlue.Poll
