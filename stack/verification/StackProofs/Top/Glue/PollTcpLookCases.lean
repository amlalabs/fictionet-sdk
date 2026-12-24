import FictionetStack.Groups.sockets_tcp_data_TcpSockets_peek
import FictionetStack.Groups.sockets_tcp_data_TcpSockets_peek_slice
import FictionetStack.Groups.sockets_tcp_data_TcpSockets_readable
import StackProofs.Top.Glue.PollCopyRuns
import StackProofs.Top.Glue.PollTcpDataCases

/-! # What `readable`, `peek` and `peek_slice` saw, case by case

The three calls look at the unread octets of a connection the same way (`TcpLooked`) and differ only in what
they make of it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_streams.tcp (TcpName)

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
  {ts : sockets.tcp.TcpSockets TM TE B G C O} {h : sockets.TcpHandle}

/-- What a look at the unread octets gave: a refusal, no octet yet, or the two runs of them. -/
inductive TcpLook where
  | refused (e : sockets.tcp.RecvError)
  | nothing
  | octets (first second : Slice U8)

/-- How the code came to it. -/
inductive TcpLooked (tcp : sockets.TcpMemory TM TE B G C O) (ts : sockets.tcp.TcpSockets TM TE B G C O)
    (h : sockets.TcpHandle) : TcpLook → Prop
  | unknown (row : sockets.tcp.TcpSockets.row_of tcp ts h = ok (.Err ())) :
      TcpLooked tcp ts h (.refused .InvalidHandle)
  | unnamed {at_ : Usize} (row : sockets.tcp.TcpSockets.row_of tcp ts h = ok (.Ok at_))
      (held : sockets.tcp_data.TcpSockets.recv_name tcp ts at_ = ok (.Err .InvalidState)) :
      TcpLooked tcp ts h (.refused .InvalidState)
  | over {at_ : Usize} {nm : TcpName} {first second : Slice U8} {e : sockets.tcp.RecvError}
      (row : sockets.tcp.TcpSockets.row_of tcp ts h = ok (.Ok at_))
      (held : sockets.tcp_data.TcpSockets.recv_name tcp ts at_ = ok (.Ok nm))
      (runs : fictionet_layer_tcp.stream.Tcp.readable tcp.fictionet_layer_tcpmemoryMemoryInst ts.host nm =
        ok (first, second)) (empty : first.val = [])
      (asked : sockets.tcp_data.TcpSockets.recv_empty tcp ts nm = ok (.Err e)) : TcpLooked tcp ts h (.refused e)
  | nothing {at_ : Usize} {nm : TcpName} {first second : Slice U8}
      (row : sockets.tcp.TcpSockets.row_of tcp ts h = ok (.Ok at_))
      (held : sockets.tcp_data.TcpSockets.recv_name tcp ts at_ = ok (.Ok nm))
      (runs : fictionet_layer_tcp.stream.Tcp.readable tcp.fictionet_layer_tcpmemoryMemoryInst ts.host nm =
        ok (first, second)) (empty : first.val = [])
      (asked : sockets.tcp_data.TcpSockets.recv_empty tcp ts nm = ok (.Ok ())) : TcpLooked tcp ts h .nothing
  | octets {at_ : Usize} {nm : TcpName} {first second : Slice U8}
      (row : sockets.tcp.TcpSockets.row_of tcp ts h = ok (.Ok at_))
      (held : sockets.tcp_data.TcpSockets.recv_name tcp ts at_ = ok (.Ok nm))
      (runs : fictionet_layer_tcp.stream.Tcp.readable tcp.fictionet_layer_tcpmemoryMemoryInst ts.host nm =
        ok (first, second)) (some_ : first.val ≠ []) : TcpLooked tcp ts h (.octets first second)

private theorem nil_of_empty {run : Slice U8} (empty : decide (run.length = 0) = true) : run.val = [] :=
  List.eq_nil_of_length_eq_zero (of_decide_eq_true empty)

private theorem octets_of_some {run : Slice U8} (some_ : ¬ decide (run.length = 0) = true) : run.val ≠ [] :=
  fun nil => some_ (decide_eq_true (congrArg List.length nil))

theorem tcp_readable_cases {answer : core.result.Result (Slice U8) sockets.tcp.RecvError}
    (run : sockets.tcp_data.TcpSockets.readable tcp ts h = ok answer) :
    (∃ e, answer = .Err e ∧ TcpLooked tcp ts h (.refused e)) ∨
      (answer = .Err .WouldBlock ∧ TcpLooked tcp ts h .nothing) ∨
      ∃ first second, answer = .Ok first ∧ TcpLooked tcp ts h (.octets first second) := by
  unfold sockets.tcp_data.TcpSockets.readable at run
  obtain ⟨found, row, run⟩ := Library.bind_ok_inv run
  cases found with
  | Err _ =>
    dsimp only at run
    exact .inl ⟨_, (Library.ok_inj run).symm, .unknown row⟩
  | Ok at_ =>
    dsimp only at run
    obtain ⟨looked, held, run⟩ := Library.bind_ok_inv run
    cases looked with
    | Err e =>
      obtain rfl := tcp_recv_name_refused held
      simp only [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
        Std.bind_ok, Std.bind_tc_ok] at run
      exact .inl ⟨_, (Library.ok_inj run).symm, .unnamed row held⟩
    | Ok nm =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at run
      obtain ⟨⟨first, second⟩, runs, run⟩ := Library.bind_ok_inv run
      simp only [Std.uncurry_apply_pair, core.slice.Slice.is_empty, Std.bind_ok] at run
      split at run
      next empty =>
        obtain ⟨said, asked, run⟩ := Library.bind_ok_inv run
        cases said with
        | Err e =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
            Std.bind_ok, Std.bind_tc_ok] at run
          exact .inl ⟨e, (Library.ok_inj run).symm, .over row held runs (nil_of_empty empty) asked⟩
        | Ok _ =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at run
          exact .inr (.inl ⟨(Library.ok_inj run).symm, .nothing row held runs (nil_of_empty empty) asked⟩)
      next some_ =>
        exact .inr (.inr ⟨first, second, (Library.ok_inj run).symm, .octets row held runs (octets_of_some some_)⟩)

theorem tcp_peek_cases {most : Usize} {answer : core.result.Result (Slice U8) sockets.tcp.RecvError}
    (run : sockets.tcp_data.TcpSockets.peek tcp ts h most = ok answer) :
    (∃ e, answer = .Err e ∧ TcpLooked tcp ts h (.refused e)) ∨
      ∃ lent, answer = .Ok lent ∧ ((lent.val = [] ∧ TcpLooked tcp ts h .nothing) ∨
        ∃ first second, lent.val = first.val.take most.val ∧ TcpLooked tcp ts h (.octets first second)) := by
  unfold sockets.tcp_data.TcpSockets.peek at run
  obtain ⟨found, row, run⟩ := Library.bind_ok_inv run
  cases found with
  | Err _ =>
    dsimp only at run
    exact .inl ⟨_, (Library.ok_inj run).symm, .unknown row⟩
  | Ok at_ =>
    dsimp only at run
    obtain ⟨looked, held, run⟩ := Library.bind_ok_inv run
    cases looked with
    | Err e =>
      obtain rfl := tcp_recv_name_refused held
      simp only [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
        Std.bind_ok, Std.bind_tc_ok] at run
      exact .inl ⟨_, (Library.ok_inj run).symm, .unnamed row held⟩
    | Ok nm =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at run
      obtain ⟨⟨first, second⟩, runs, run⟩ := Library.bind_ok_inv run
      simp only [Std.uncurry_apply_pair, core.slice.Slice.is_empty, Std.bind_ok] at run
      split at run
      next empty =>
        obtain ⟨said, asked, run⟩ := Library.bind_ok_inv run
        cases said with
        | Err e =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
            Std.bind_ok, Std.bind_tc_ok] at run
          exact .inl ⟨e, (Library.ok_inj run).symm, .over row held runs (nil_of_empty empty) asked⟩
        | Ok _ =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at run
          exact .inr ⟨first, (Library.ok_inj run).symm,
            .inl ⟨nil_of_empty empty, .nothing row held runs (nil_of_empty empty) asked⟩⟩
      next some_ =>
        refine .inr ?_
        split at run
        next less =>
          have size : most.val < (Slice.len first).val := less
          rw [Slice.len_val] at size
          obtain ⟨part, cut, is⟩ := Library.ok_of_spec
            (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
              ({ «end» := most } : core.ops.range.RangeTo Usize) first (Nat.le_of_lt size))
          rw [Slice.index_SliceIndexRangeToUsizeSliceInst, cut, Std.bind_ok] at run
          exact ⟨part, (Library.ok_inj run).symm,
            .inr ⟨first, second, is, .octets row held runs (octets_of_some some_)⟩⟩
        next all =>
          have size : ¬ most.val < (Slice.len first).val := all
          rw [Slice.len_val] at size
          exact ⟨first, (Library.ok_inj run).symm, .inr ⟨first, second,
            (List.take_of_length_le (Nat.le_of_not_lt size)).symm, .octets row held runs (octets_of_some some_)⟩⟩

theorem tcp_peek_slice_cases {out filled : Slice U8} {answer : core.result.Result Usize sockets.tcp.RecvError}
    (run : sockets.tcp_data.TcpSockets.peek_slice tcp ts h out = ok (answer, filled)) :
    (∃ e, answer = .Err e ∧ TcpLooked tcp ts h (.refused e)) ∨
      ∃ count, answer = .Ok count ∧ ((count = 0#usize ∧ TcpLooked tcp ts h .nothing) ∨
        ∃ first second, filled.val.take count.val = (first.val ++ second.val).take out.length ∧
          TcpLooked tcp ts h (.octets first second)) := by
  unfold sockets.tcp_data.TcpSockets.peek_slice at run
  obtain ⟨found, row, run⟩ := Library.bind_ok_inv run
  cases found with
  | Err _ =>
    dsimp only at run
    exact .inl ⟨_, (Library.ok_pair_inj run).1.symm, .unknown row⟩
  | Ok at_ =>
    dsimp only at run
    obtain ⟨looked, held, run⟩ := Library.bind_ok_inv run
    cases looked with
    | Err e =>
      obtain rfl := tcp_recv_name_refused held
      simp only [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
        Std.bind_ok, Std.bind_tc_ok] at run
      exact .inl ⟨_, (Library.ok_pair_inj run).1.symm, .unnamed row held⟩
    | Ok nm =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at run
      obtain ⟨⟨first, second⟩, runs, run⟩ := Library.bind_ok_inv run
      simp only [Std.uncurry_apply_pair, core.slice.Slice.is_empty, Std.bind_ok] at run
      split at run
      next empty =>
        obtain ⟨said, asked, run⟩ := Library.bind_ok_inv run
        cases said with
        | Err e =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
            Std.bind_ok, Std.bind_tc_ok] at run
          exact .inl ⟨e, (Library.ok_pair_inj run).1.symm, .over row held runs (nil_of_empty empty) asked⟩
        | Ok _ =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at run
          exact .inr ⟨_, (Library.ok_pair_inj run).1.symm,
            .inl ⟨rfl, .nothing row held runs (nil_of_empty empty) asked⟩⟩
      next some_ =>
        obtain ⟨count, written, copy, counted, is⟩ := observed_copy_runs first second out
        rw [copy, Std.bind_ok, Std.uncurry_apply_pair] at run
        obtain ⟨said, rfl⟩ := Library.ok_pair_inj run
        refine .inr ⟨count, said.symm, .inr ⟨first, second, ?_, .octets row held runs (octets_of_some some_)⟩⟩
        have all : (first.val ++ second.val).length = first.length + second.length := List.length_append
        rw [is, List.take_append_of_le_length (by rw [List.length_take]; omega), List.take_take, Nat.min_self,
          List.take_eq_take_min (i := out.length), all, counted]

#print axioms tcp_readable_cases
#print axioms tcp_peek_cases
#print axioms tcp_peek_slice_cases

end StackGlue.Poll
