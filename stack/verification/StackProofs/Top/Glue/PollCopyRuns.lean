import FictionetStack.Groups.sockets_tcp_data_TcpSockets_peek_slice
import CoreProofs.Lemmas.SliceWindows

/-! # Copying the unread octets, which lie in two runs -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace StackGlue.Poll

open fictionet_stack

/-- `copy_prefix`: as much of `src` as fits, at the front of `dst`. -/
theorem observed_copy_prefix (dst src : Slice U8) :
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
  · obtain ⟨window, back, part, copied, put, cut, copy, bytes⟩ :=
      SliceWindows.front_copied dst src n (by omega) (by omega)
    exact ⟨n, back copied, by rw [ite_eq_left some_, put, Std.bind_ok, uncurry_apply_pair, cut, Std.bind_ok, copy,
      Std.bind_ok], value, bytes⟩
  · have none_ : n.val = 0 := by
      have : ¬ 0 < n.val := some_
      omega
    exact ⟨n, dst, ite_eq_right some_, value, by simp [none_]⟩

/-- `copy_runs`: as much of the two runs, in order, as fits. -/
theorem observed_copy_runs (first second out : Slice U8) :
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
    obtain ⟨window, back, put, windowVal, windowLen, write⟩ := SliceWindows.rest_window out1 a (by omega)
    obtain ⟨b, part, copy2, bVal, partVal⟩ := observed_copy_prefix window second
    have bound : out.length ≤ Usize.max := out.property
    obtain ⟨count, sum, countVal⟩ := Library.ok_of_spec (Usize.add_spec (x := a) (y := b) (by omega))
    have windowSize : window.val.length = window.length := rfl
    have partLen : part.length = window.length := by
      change part.val.length = _
      rw [partVal, List.length_append, List.length_take, List.length_drop]
      omega
    refine ⟨count, back part, ?_, by omega, ?_⟩
    · rw [put, Std.bind_ok, uncurry_apply_pair, copy2, Std.bind_ok, uncurry_apply_pair, sum, Std.bind_ok]
    · have joined := SliceWindows.runs_joined (first := first.val) (second := second.val) (out := out.val)
        (b := b.val)
      rw [write part partLen, partVal, windowVal, out1Val, countVal, whole, ← firstLen, List.take_length]
      exact joined

end StackGlue.Poll
