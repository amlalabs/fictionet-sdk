import FictionetStack.Groups.sockets_tcp_data_TcpSockets_peek_slice
import FictionetCore
import StackProofs.Effect.Sockets.TcpShown

/-! `TcpSockets.peek_slice` case by case, the one place proofs read it: it copies the ready octets
and writes in the entry how many it showed, when no longer look came before. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_tcp

set_option autoImplicit false

namespace StackEffect

variable {TM TE B G C O : Type} (tcp : sockets.TcpMemory TM TE B G C O)

local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O
local notation "TcpMem" => tcp.fictionet_layer_tcpmemoryMemoryInst

/-- The answer of `peek_slice` where no octet is ready. -/
def tcpNoneShown : core.result.Result Unit sockets.tcp.RecvError → core.result.Result Usize sockets.tcp.RecvError
  | .Ok _ => .Ok 0#usize
  | .Err error => .Err error

/-- What `peek_slice` into `out` answers, the table after it and what `out` holds then. -/
inductive TcpPeekSliceRun (table : TcpSocks) (handle : sockets.TcpHandle) (out : Slice U8) :
    core.result.Result Usize sockets.tcp.RecvError → TcpSocks → Slice U8 → Prop
  | badHandle (row : sockets.tcp.TcpSockets.row_of tcp table handle = ok (.Err ())) :
      TcpPeekSliceRun table handle out (.Err .InvalidHandle) table out
  | noConnection {slot : Usize} {error : sockets.tcp.RecvError}
      (row : sockets.tcp.TcpSockets.row_of tcp table handle = ok (.Ok slot))
      (named : sockets.tcp_data.TcpSockets.recv_name tcp table slot = ok (.Err error)) :
      TcpPeekSliceRun table handle out (.Err error) table out
  | noneReady {slot : Usize} {nm : fictionet_interface_streams.tcp.TcpName} {first second : Slice U8}
      {said : core.result.Result Unit sockets.tcp.RecvError}
      (row : sockets.tcp.TcpSockets.row_of tcp table handle = ok (.Ok slot))
      (named : sockets.tcp_data.TcpSockets.recv_name tcp table slot = ok (.Ok nm))
      (runs : stream.Tcp.readable TcpMem table.host nm = ok (first, second)) (none_ : first.length = 0)
      (ended : sockets.tcp_data.TcpSockets.recv_empty tcp table nm = ok said) :
      TcpPeekSliceRun table handle out (tcpNoneShown said) table out
  | copied {slot shown count : Usize} {nm : fictionet_interface_streams.tcp.TcpName} {first second written : Slice U8}
      {after : TcpSocks}
      (row : sockets.tcp.TcpSockets.row_of tcp table handle = ok (.Ok slot))
      (named : sockets.tcp_data.TcpSockets.recv_name tcp table slot = ok (.Ok nm))
      (runs : stream.Tcp.readable TcpMem table.host nm = ok (first, second)) (some_ : first.length ≠ 0)
      (copy : sockets.tcp_calls.copy_runs first second out = ok (count, written))
      (showed : sockets.tcp_data.TcpSockets.shown_at tcp table slot = ok shown)
      (raised : if shown.val < count.val then TcpShownWritten tcp slot count table after else after = table) :
      TcpPeekSliceRun table handle out (.Ok count) after written

private theorem is_empty_eq (octets : Slice U8) :
    core.slice.Slice.is_empty octets = ok (decide (octets.length = 0)) := by
  unfold core.slice.Slice.is_empty
  simp

variable {tcp}

theorem tcpSockets_peek_slice_effect {table after : TcpSocks} {handle : sockets.TcpHandle} {out written : Slice U8}
    {answer : core.result.Result Usize sockets.tcp.RecvError} :
    sockets.tcp_data.TcpSockets.peek_slice tcp table handle out = ok (answer, after, written) ↔
      TcpPeekSliceRun tcp table handle out answer after written := by
  constructor
  · intro run
    unfold sockets.tcp_data.TcpSockets.peek_slice at run
    obtain ⟨found, row, run⟩ := Library.bind_ok_inv run
    cases found with
    | Err _ => cases Library.ok_inj run; exact .badHandle row
    | Ok slot =>
      obtain ⟨said, named, run⟩ := Library.bind_ok_inv run
      cases said with
      | Err error =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at run
        obtain ⟨rfl, rfl, rfl⟩ := run
        exact .noConnection row named
      | Ok nm =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at run
        obtain ⟨⟨first, second⟩, runs, run⟩ := Library.bind_ok_inv run
        simp only [uncurry_apply_pair, is_empty_eq, Std.bind_ok, decide_eq_true_eq] at run
        split at run
        · rename_i none_
          obtain ⟨said, ended, run⟩ := Library.bind_ok_inv run
          have run : ok (tcpNoneShown said, table, out) = ok (answer, after, written) := by
            cases said <;> simpa [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, tcpNoneShown] using run
          cases Library.ok_inj run
          exact .noneReady row named runs none_ ended
        · rename_i some_
          obtain ⟨⟨count, filled⟩, copy, run⟩ := Library.bind_ok_inv run
          simp only [uncurry_apply_pair] at run
          obtain ⟨shown, showed, run⟩ := Library.bind_ok_inv run
          split at run
          · rename_i more
            obtain ⟨_, wrote, run⟩ := Library.bind_ok_inv run
            cases Library.ok_inj run
            exact .copied row named runs some_ copy showed
              (by rw [ite_eq_left (show shown.val < count.val from more)]; exact tcpSockets_set_shown_effect.mp wrote)
          · rename_i less
            cases Library.ok_inj run
            exact .copied row named runs some_ copy showed
              (by rw [ite_eq_right (show ¬ shown.val < count.val from less)])
  · intro run
    unfold sockets.tcp_data.TcpSockets.peek_slice
    cases run with
    | badHandle row => rw [row, Std.bind_ok]
    | noConnection row named =>
      simp [row, named, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
    | @noneReady _ _ _ _ said row named runs none_ ended =>
      simp only [row, named, runs, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, uncurry_apply_pair,
        is_empty_eq, none_, decide_true, ↓reduceIte, ended]
      cases said <;> simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, tcpNoneShown]
    | @copied _ shown count _ _ _ _ _ row named runs some_ copy showed raised =>
      simp only [row, named, runs, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, uncurry_apply_pair,
        is_empty_eq, some_, decide_false, Bool.false_eq_true, ↓reduceIte, copy, showed]
      by_cases more : shown.val < count.val
      · rw [ite_eq_left more] at raised
        rw [ite_eq_left (show count > shown from more), tcpSockets_set_shown_effect.mpr raised, Std.bind_ok]
      · rw [ite_eq_right more] at raised
        rw [ite_eq_right (show ¬ count > shown from more), raised]

/-- `peek_slice` changes no more than one count of shown octets, which it makes greater. -/
theorem TcpPeekSliceRun.moved {table after : TcpSocks} {handle : sockets.TcpHandle} {out written : Slice U8}
    {answer : core.result.Result Usize sockets.tcp.RecvError}
    (run : TcpPeekSliceRun tcp table handle out answer after written) :
    after = table ∨ ∃ slot, sockets.tcp.TcpSockets.row_of tcp table handle = ok (.Ok slot) ∧
      TcpShownLess tcp slot 0 table after := by
  cases run with
  | badHandle | noConnection | noneReady => exact .inl rfl
  | copied row _ _ _ _ showed raised =>
    split at raised
    next more => exact .inr ⟨_, row, .inr ⟨_, _, showed, more.le, raised⟩⟩
    · exact .inl raised

/-- Nothing but the entries changes. -/
theorem TcpPeekSliceRun.frame {table after : TcpSocks} {handle : sockets.TcpHandle} {out written : Slice U8}
    {answer : core.result.Result Usize sockets.tcp.RecvError}
    (run : TcpPeekSliceRun tcp table handle out answer after written) :
    after = { table with entries := after.entries } := by
  obtain rfl | ⟨_, _, less⟩ := run.moved
  · rfl
  · exact less.moved.frame

theorem TcpPeekSliceRun.host {table after : TcpSocks} {handle : sockets.TcpHandle} {out written : Slice U8}
    {answer : core.result.Result Usize sockets.tcp.RecvError}
    (run : TcpPeekSliceRun tcp table handle out answer after written) : after.host = table.host := by
  rw [run.frame]

open Machines.Storage in
/-- With octets ready it returns: the count is written wherever it has to be. -/
theorem TcpPeekSliceRun.copied_returns
    (law : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {table : TcpSocks} {handle : sockets.TcpHandle} {slot count : Usize}
    {nm : fictionet_interface_streams.tcp.TcpName} {first second out written : Slice U8}
    (row : sockets.tcp.TcpSockets.row_of tcp table handle = ok (.Ok slot))
    (named : sockets.tcp_data.TcpSockets.recv_name tcp table slot = ok (.Ok nm))
    (runs : stream.Tcp.readable TcpMem table.host nm = ok (first, second)) (some_ : first.length ≠ 0)
    (copy : sockets.tcp_calls.copy_runs first second out = ok (count, written)) :
    ∃ after, TcpPeekSliceRun tcp table handle out (.Ok count) after written := by
  obtain ⟨shown, showed⟩ := tcpSockets_shown_at_returns law slot table
  by_cases more : shown.val < count.val
  · obtain ⟨after, wrote⟩ := tcpSockets_set_shown_returns law slot count table
    exact ⟨after, .copied row named runs some_ copy showed (by rw [ite_eq_left more]; exact wrote)⟩
  · exact ⟨table, .copied row named runs some_ copy showed (by rw [ite_eq_right more])⟩

#print axioms tcpSockets_peek_slice_effect
#print axioms TcpPeekSliceRun.moved

end StackEffect
