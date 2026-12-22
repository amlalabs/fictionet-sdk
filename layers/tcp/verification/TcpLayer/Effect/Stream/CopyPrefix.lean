import CoreProofs.Lemmas.SliceWindows
import FictionetLayerTcp.Groups.stream_copy_prefix

/-! # `copy_prefix`, the one place proofs read it -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- As much of `src` as fits, at the front of `dst`. -/
theorem copy_prefix_spec (dst src : Slice U8) :
    ∃ count out, stream.copy_prefix dst src = ok (count, out) ∧ count.val = min src.length dst.length ∧
      out.val = src.val.take count.val ++ dst.val.drop count.val := by
  have srcLen : (Slice.len src).val = src.length := Slice.len_val src
  have dstLen : (Slice.len dst).val = dst.length := Slice.len_val dst
  obtain ⟨n, choose, value⟩ : ∃ n, (if Slice.len src < Slice.len dst then ok (Slice.len src) else ok (Slice.len dst)) =
      ok n ∧ n.val = min src.length dst.length := by
    by_cases less : (Slice.len src).val < (Slice.len dst).val
    · exact ⟨_, ite_eq_left less, by omega⟩
    · exact ⟨_, ite_eq_right less, by omega⟩
  unfold stream.copy_prefix
  dsimp only
  rw [choose, Std.bind_ok]
  by_cases some_ : n > 0#usize
  · obtain ⟨window, back, part, copied, put, cut, copy, bytes⟩ :=
      SliceWindows.front_copied dst src n (by omega) (by omega)
    exact ⟨n, back copied, by rw [ite_eq_left some_, put, Std.bind_ok, uncurry_apply_pair, cut, Std.bind_ok, copy,
      Std.bind_ok], value, bytes⟩
  · have none_ : n.val = 0 := Nat.eq_zero_of_not_pos some_
    exact ⟨n, dst, ite_eq_right some_, value, by simp [none_]⟩

end TcpEffect
