import FictionetStack.Groups.sockets_tcp_calls_TcpSockets_abort
import FictionetStack.Groups.sockets_tcp_calls_TcpSockets_drop_room
import Library
import StackProofs.Effect.Sockets.TcpMarkInput

/-! `drop_room` and the public `abort` of `TcpSockets`, the one place proofs read them. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackEffect

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
  {s b : sockets.tcp.TcpSockets TM TE B G C O} {i : Usize}

theorem tcpSockets_drop_room_iff :
    sockets.tcp_calls.TcpSockets.drop_room tcp s i = ok b ↔
      ∃ es back, tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst.as_mut s.entries = ok (es, back) ∧
        b = { s with entries := back (es.set_opt i (es[i]?.map fun e => { e with room := 0#usize })) } := by
  unfold sockets.tcp_calls.TcpSockets.drop_room
  constructor
  · intro run
    obtain ⟨⟨es, back⟩, lent, run⟩ := Library.bind_ok_inv run
    refine ⟨es, back, lent, ?_⟩
    simp only [uncurry_apply_pair, core.slice.Slice.get_mut, Std.bind_ok] at run
    cases here : es[i]? <;> (rw [here] at run; exact (Library.ok_inj run).symm)
  · rintro ⟨es, back, lent, rfl⟩
    simp only [lent, uncurry_apply_pair, core.slice.Slice.get_mut, Std.bind_ok]
    cases es[i]? <;> rfl

/-- A handle the table does not know is refused and changes nothing. Else the room of the entry goes and the
layer is told ABORT; where a row was aborted, the table has input. -/
theorem tcpSockets_abort_iff {handle : sockets.TcpHandle} {answer : core.result.Result Unit sockets.InvalidHandle} :
    sockets.tcp_calls.TcpSockets.abort tcp s handle = ok (answer, b) ↔
      (sockets.tcp.TcpSockets.row_of tcp s handle = ok (.Err ()) ∧ answer = .Err () ∧ b = s) ∨
      ∃ slot dropped aborted host, sockets.tcp.TcpSockets.row_of tcp s handle = ok (.Ok slot) ∧
        sockets.tcp_calls.TcpSockets.drop_room tcp s slot = ok dropped ∧
        fictionet_layer_tcp.stream.Tcp.abort_at tcp.fictionet_layer_tcpmemoryMemoryInst dropped.host dropped.now slot =
          ok (aborted, host) ∧
        answer = .Ok () ∧
        b = if aborted.getD false
          then { dropped with host, due_at := 0#u64, input := true, touched := true, called := true }
          else { dropped with host } := by
  unfold sockets.tcp_calls.TcpSockets.abort
  constructor
  · intro run
    obtain ⟨found, row, run⟩ := Library.bind_ok_inv run
    cases found with
    | Err refused =>
      cases refused
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at run
      obtain ⟨rfl, rfl⟩ := run
      exact .inl ⟨row, rfl, rfl⟩
    | Ok slot =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at run
      obtain ⟨dropped, drop, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨aborted, host⟩, abort, run⟩ := Library.bind_ok_inv run
      refine .inr ⟨slot, dropped, aborted, host, row, drop, abort, ?_⟩
      rcases aborted with _ | _ | _ <;>
        simp only [uncurry_apply_pair, Std.bind_ok, tcpSockets_mark_input_eq, Bool.false_eq_true, ↓reduceIte] at run <;>
        (cases Library.ok_inj run; exact ⟨rfl, rfl⟩)
  · rintro (⟨row, rfl, rfl⟩ | ⟨slot, dropped, aborted, host, row, drop, abort, rfl, rfl⟩)
    · rw [row]
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
    · simp only [row, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, drop, abort, uncurry_apply_pair]
      rcases aborted with _ | _ | _ <;>
        simp only [Std.bind_ok, uncurry_apply_pair, tcpSockets_mark_input_eq, Bool.false_eq_true, ↓reduceIte,
          Option.getD_none, Option.getD_some]

end StackEffect
