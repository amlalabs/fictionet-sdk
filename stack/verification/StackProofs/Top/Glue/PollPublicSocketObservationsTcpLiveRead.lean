import StackProofs.Top.Glue.PollPublicSocketObservationsTcpLiveLookup
import FictionetStack.Groups.sockets_tcp_data_TcpSockets_peek
import FictionetStack.Groups.sockets_tcp_data_TcpSockets_peek_slice
import FictionetStack.Groups.sockets_tcp_data_TcpSockets_readable

/-! # The native results of `readable`, `peek` and `peek_slice` on a live connection -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopDataRing Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O

private theorem runs_empty {refB : core.convert.AsRef B (Slice U8)} {mutB : core.convert.AsMut B (Slice U8)}
    {law : PoolProofs.Lawful refB mutB} {buffer : ring.Ring B} {first second : Slice U8} (wf : RingWf law buffer)
    (runs : TcpUnreadRuns law buffer first second) :
    core.slice.Slice.is_empty first = ok (decide (buffer.len = 0#usize)) ∧ (buffer.len = 0#usize ↔ first.length = 0) := by
  obtain ⟨_, held, start, zero⟩ := wf
  have firstRun := runs.firstRun
  have none_ : buffer.len = 0#usize ↔ first.length = 0 := by
    constructor
    · intro h
      have : buffer.len.val = 0 := by rw [h]; rfl
      omega
    · intro h
      apply UScalar.eq_of_val_eq
      change buffer.len.val = 0
      by_cases cap : (law.view buffer.storage).length = 0
      · exact (zero cap).2
      · have := start (Nat.pos_of_ne_zero cap)
        omega
  refine ⟨?_, none_⟩
  unfold core.slice.Slice.is_empty
  simp [none_]

/-- `copy_prefix`: as much of `src` as fits, at the front of `dst`. -/
private theorem observed_copy_prefix (dst src : Slice U8) :
    ∃ count out, sockets.tcp_calls.copy_prefix dst src = ok (count, out) ∧
      count.val = min src.length dst.length ∧ out.val = src.val.take count.val ++ dst.val.drop count.val := by
  have srcLen : (Slice.len src).val = src.length := Slice.len_val src
  have dstLen : (Slice.len dst).val = dst.length := Slice.len_val dst
  obtain ⟨n, choose, value⟩ : ∃ n, (if Slice.len src < Slice.len dst then ok (Slice.len src) else ok (Slice.len dst)) =
      ok n ∧ n.val = min src.length dst.length := by
    by_cases less : Slice.len src < Slice.len dst
    · have : (Slice.len src).val < (Slice.len dst).val := less
      exact ⟨_, ite_eq_left less, by omega⟩
    · have : ¬ (Slice.len src).val < (Slice.len dst).val := less
      exact ⟨_, ite_eq_right less, by omega⟩
  unfold sockets.tcp_calls.copy_prefix
  dsimp only
  rw [choose, Std.bind_ok]
  by_cases some_ : n > 0#usize
  · obtain ⟨⟨window, back⟩, put, _, windowLen, write⟩ := Library.ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec
        ({ «end» := n } : core.ops.range.RangeTo Usize) dst (by change n.val ≤ dst.length; omega))
    obtain ⟨part, cut, partVal, partLen⟩ := Library.ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
        ({ «end» := n } : core.ops.range.RangeTo Usize) src (by change n.val ≤ src.length; omega))
    obtain ⟨copied, copy, same⟩ := Library.ok_of_spec
      (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 window part (windowLen.trans partLen.symm))
    rw [same] at copy
    refine ⟨n, back part, ?_, value, ?_⟩
    · rw [ite_eq_left some_, Slice.index_mut_SliceIndexRangeToUsizeSliceInst, put, Std.bind_ok, uncurry_apply_pair,
        Slice.index_SliceIndexRangeToUsizeSliceInst, cut, Std.bind_ok, copy, Std.bind_ok]
    · have fits : n.val ≤ dst.val.length := by change n.val ≤ dst.length; omega
      have long : n.val ≤ src.val.length := by change n.val ≤ src.length; omega
      rw [write, partVal]
      simp [List.setSlice!, List.slice, min_eq_left long, min_eq_left fits]
  · have none_ : n.val = 0 := by
      have : ¬ 0 < n.val := some_
      omega
    exact ⟨n, dst, ite_eq_right some_, value, by simp [none_]⟩

/-- `copy_runs`: as much of the two runs, in order, as fits. -/
private theorem observed_copy_runs (first second out : Slice U8) :
    ∃ count written, sockets.tcp_calls.copy_runs first second out = ok (count, written) ∧
      count.val = min out.length (first.length + second.length) ∧
      written.val = (first.val ++ second.val).take count.val ++ out.val.drop count.val := by
  obtain ⟨a, out1, copy, aVal, out1Val⟩ := observed_copy_prefix out first
  have firstLen : first.val.length = first.length := rfl
  have secondLen : second.val.length = second.length := rfl
  have outLen : out.val.length = out.length := rfl
  have out1Len : out1.length = out.length := by
    change out1.val.length = _
    rw [out1Val, List.length_append, List.length_take, List.length_drop]
    omega
  have size : (Slice.len out1).val = out.length := (Slice.len_val out1).trans out1Len
  have isEmpty : core.slice.Slice.is_empty second = ok (decide (second.length = 0)) := by
    unfold core.slice.Slice.is_empty
    simp
  unfold sockets.tcp_calls.copy_runs
  simp only [copy, isEmpty, Std.bind_ok, uncurry_apply_pair]
  by_cases done : (a >= Slice.len out1 || decide (second.length = 0)) = true
  · refine ⟨a, out1, ite_eq_left done, ?_, ?_⟩
    all_goals
      simp only [Bool.or_eq_true, decide_eq_true_eq] at done
      have over : out.length ≤ a.val ∨ second.length = 0 := by
        rcases done with h | h
        · exact .inl (by rw [← size]; exact h)
        · exact .inr h
    · omega
    · rw [out1Val, List.take_append_of_le_length (by omega)]
  · have more : a.val < out.length ∧ second.length ≠ 0 := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at done
      refine ⟨?_, done.2⟩
      have : ¬ (Slice.len out1).val ≤ a.val := done.1
      omega
    have whole : a.val = first.length := by omega
    rw [ite_eq_right done]
    obtain ⟨⟨window, back⟩, put, windowVal, windowLen, write⟩ := Library.ok_of_spec
      (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec
        ({ start := a } : core.ops.range.RangeFrom Usize) out1 (by change a.val ≤ out1.length; omega))
    have windowSize : window.length = out.length - a.val := windowLen.trans (by rw [← out1Len])
    obtain ⟨b, part, copy2, bVal, partVal⟩ := observed_copy_prefix window second
    have bound : out.length ≤ Usize.max := out.property
    obtain ⟨count, sum, countVal⟩ := Library.ok_of_spec (Usize.add_spec (x := a) (y := b) (by omega))
    refine ⟨count, back part, ?_, by omega, ?_⟩
    · rw [Slice.index_mut_SliceIndexRangeFromUsizeSliceInst, put, Std.bind_ok, uncurry_apply_pair, copy2, Std.bind_ok,
        uncurry_apply_pair, sum, Std.bind_ok]
    · have partLen : part.val.length = out.val.length - a.val := by
        have secondHas : b.val ≤ second.val.length := by omega
        have windowHas : window.val.length = out.length - a.val := windowSize
        rw [partVal, List.length_append, List.length_take, List.length_drop]
        omega
      have head : out1.val.take a.val = first.val := by
        rw [out1Val, whole]
        simp
      have rest : window.val.drop b.val = out.val.drop count.val := by
        rw [show window.val = out1.val.drop a.val from windowVal, out1Val, countVal, whole]
        simp [List.drop_drop]
      have set_ : (back part).val = out1.val.take a.val ++ part.val := by
        rw [write]
        change out1.val.setSlice! a.val part.val = _
        have : out1.val.length = out.val.length := out1Len
        have inside : a.val ≤ out1.val.length := by omega
        have all : min part.val.length (out1.val.length - a.val) = part.val.length := by omega
        simp only [List.setSlice!]
        rw [all, List.take_length, List.drop_eq_nil_of_le (by omega), List.append_nil]
      rw [set_, head, partVal, rest, ← List.append_assoc]
      congr 1
      rw [countVal, whole, ← firstLen, List.take_length_add_append]

theorem tcpSockets_readable_live (laws : TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst)
    {table : TcpSocks} {handle : sockets.TcpHandle} {slot : Usize} {entry : sockets.TcpEntry} {row : conn.Conn B G}
    (at_ : TcpLiveAt tcp table handle slot entry row) (received : RingWf (bufLaw laws) row.recv_buffer)
    (sends : RingWf (bufLaw laws) row.send_buffer) :
    ∃ answer, sockets.tcp_data.TcpSockets.readable tcp table handle = ok answer ∧
      TcpLiveReadable (bufLaw laws) row answer := by
  obtain ⟨first, second, run, runs⟩ := at_.readable laws received
  obtain ⟨isEmpty, _⟩ := runs_empty received runs
  unfold sockets.tcp_data.TcpSockets.readable
  simp only [at_.selected, at_.recv_name, core.result.Result.Insts.CoreOpsTry.branch, run, isEmpty, Std.bind_ok,
    uncurry_apply_pair, decide_eq_true_eq]
  by_cases none_ : row.recv_buffer.len = 0#usize
  · obtain ⟨answer, emptyRun, why⟩ := at_.recv_empty laws sends
    rw [ite_eq_left none_, emptyRun, Std.bind_ok]
    cases answer with
    | Ok _ => exact ⟨.Err .WouldBlock, by simp, .wouldBlock none_ why⟩
    | Err error =>
      exact ⟨.Err error, by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from],
        .refused error none_ why⟩
  · exact ⟨_, ite_eq_right none_, .octets first second none_ runs⟩

theorem tcpSockets_peek_live (laws : TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst)
    {table : TcpSocks} {handle : sockets.TcpHandle} {slot : Usize} {entry : sockets.TcpEntry} {row : conn.Conn B G}
    (at_ : TcpLiveAt tcp table handle slot entry row) (received : RingWf (bufLaw laws) row.recv_buffer)
    (sends : RingWf (bufLaw laws) row.send_buffer) (max : Usize) :
    ∃ answer, sockets.tcp_data.TcpSockets.peek tcp table handle max = ok answer ∧
      TcpLivePeek (bufLaw laws) row max answer := by
  obtain ⟨first, second, run, runs⟩ := at_.readable laws received
  obtain ⟨isEmpty, empty_iff⟩ := runs_empty received runs
  unfold sockets.tcp_data.TcpSockets.peek
  simp only [at_.selected, at_.recv_name, core.result.Result.Insts.CoreOpsTry.branch, run, isEmpty, Std.bind_ok,
    uncurry_apply_pair, decide_eq_true_eq]
  by_cases none_ : row.recv_buffer.len = 0#usize
  · obtain ⟨answer, emptyRun, why⟩ := at_.recv_empty laws sends
    rw [ite_eq_left none_, emptyRun, Std.bind_ok]
    cases answer with
    | Ok _ => exact ⟨.Ok first, by simp, .nothing first none_ why (List.eq_nil_of_length_eq_zero (empty_iff.mp none_))⟩
    | Err error =>
      exact ⟨.Err error, by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from],
        .refused error none_ why⟩
  · rw [ite_eq_right none_]
    have size : (Slice.len first).val = first.length := Slice.len_val first
    by_cases cut : max < Slice.len first
    · have fits : max.val ≤ first.length := by
        have : max.val < (Slice.len first).val := cut
        omega
      obtain ⟨data, take_, value, _⟩ := Library.ok_of_spec
        (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
          ({ «end» := max } : core.ops.range.RangeTo Usize) first fits)
      refine ⟨.Ok data, ?_, .octets first second data none_ runs (by rw [value]; simp [List.slice])⟩
      rw [ite_eq_left cut, Slice.index_SliceIndexRangeToUsizeSliceInst, take_, Std.bind_ok]
    · refine ⟨_, ite_eq_right cut, .octets first second first none_ runs (List.take_of_length_le ?_).symm⟩
      have : ¬ max.val < (Slice.len first).val := cut
      change first.length ≤ max.val
      omega

theorem tcpSockets_peek_slice_live (laws : TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst)
    {table : TcpSocks} {handle : sockets.TcpHandle} {slot : Usize} {entry : sockets.TcpEntry} {row : conn.Conn B G}
    (at_ : TcpLiveAt tcp table handle slot entry row) (received : RingWf (bufLaw laws) row.recv_buffer)
    (sends : RingWf (bufLaw laws) row.send_buffer) (out : Slice U8) :
    ∃ answer written, sockets.tcp_data.TcpSockets.peek_slice tcp table handle out = ok (answer, written) ∧
      TcpLivePeekSlice (bufLaw laws) row out answer written := by
  obtain ⟨first, second, run, runs⟩ := at_.readable laws received
  obtain ⟨isEmpty, _⟩ := runs_empty received runs
  unfold sockets.tcp_data.TcpSockets.peek_slice
  simp only [at_.selected, at_.recv_name, core.result.Result.Insts.CoreOpsTry.branch, run, isEmpty, Std.bind_ok,
    uncurry_apply_pair, decide_eq_true_eq]
  by_cases none_ : row.recv_buffer.len = 0#usize
  · obtain ⟨answer, emptyRun, why⟩ := at_.recv_empty laws sends
    rw [ite_eq_left none_, emptyRun, Std.bind_ok]
    cases answer with
    | Ok _ => exact ⟨.Ok 0#usize, out, by simp, .nothing none_ why⟩
    | Err error =>
      exact ⟨.Err error, out, by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from],
        .refused error none_ why⟩
  · obtain ⟨count, written, copy, counted, bytes⟩ := observed_copy_runs first second out
    refine ⟨.Ok count, written, ?_, .copied count written none_ (by rw [counted, runs.total])
      (by rw [bytes, runs.octets])⟩
    rw [ite_eq_right none_, copy, Std.bind_ok, uncurry_apply_pair]

/-- The buffer keeps its length, whatever the answer. -/
theorem TcpLivePeekSlice.length {refB : core.convert.AsRef B (Slice U8)} {mutB : core.convert.AsMut B (Slice U8)}
    {law : PoolProofs.Lawful refB mutB} {row : conn.Conn B G} (wf : RingWf law row.recv_buffer)
    {out written : Slice U8} {answer} (read : TcpLivePeekSlice law row out answer written) :
    written.length = out.length := by
  cases read with
  | nothing => rfl
  | refused => rfl
  | copied count written unread counted bytes =>
    have positive : 0 < (law.view row.recv_buffer.storage).val.length := by
      by_contra none_
      exact unread (UScalar.eq_of_val_eq (wf.2.2.2 (Nat.eq_zero_of_not_pos none_)).2)
    have size : (ringBytes law row.recv_buffer).length = row.recv_buffer.len.val := ringSlice_length _ _ _ positive
    change written.val.length = out.val.length
    have : out.val.length = out.length := rfl
    rw [bytes, List.length_append, List.length_take, List.length_drop, size]
    omega

end StackGlue.Poll
