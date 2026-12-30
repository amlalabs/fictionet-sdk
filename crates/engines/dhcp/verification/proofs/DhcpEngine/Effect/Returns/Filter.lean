import DhcpEngine.Effect.Returns.Writer

/-! # Filtering the requested parameters, with any amount of room -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpClientEncode

set_option autoImplicit false

namespace DhcpReturns

private theorem filtered_loop {w : dhcp.Writer} (h : Cursor w) (prl out : Slice U8)
    (chunk : Std.Array U8 255#usize) (n i : Usize) (small : n.val < 255) :
    Writes (write_filtered_prl_loop w prl out chunk n i) := by
  rw [write_filtered_prl_loop]
  split
  next lt =>
    rw [DhcpEncode.slice_idx prl i lt, bind_ok]
    obtain ⟨j, step, jv⟩ := Library.ok_of_spec
      (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    split
    · obtain ⟨x, back, edit, -⟩ := DhcpEncode.array_index_mut_ok chunk n small
      obtain ⟨m, inc, mv⟩ := Library.ok_of_spec
        (Usize.add_spec (x := n) (y := 1#usize) (by scalar_tac))
      simp only [edit, bind_ok, uncurry_apply_pair, inc, step, lift]
      split
      · obtain ⟨res, put, hw⟩ := put_returns h 55#u8
          (Std.Array.to_slice (back (prl.val[i.val]'lt))) out
        simp only [put, bind_ok, uncurry]
        split
        · exact filtered_loop hw prl _ _ 0#usize j (by decide)
        · exact skip_write hw _ false
      · exact filtered_loop h prl out _ m j (by scalar_tac)
    · rw [step, bind_ok]
      exact filtered_loop h prl out chunk n j small
  · split
    · rw [Std.Array.index_SliceIndexRangeToUsizeSlice]
      obtain ⟨s, slice, -⟩ := Library.ok_of_spec
        (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
          { «end» := n } (Std.Array.to_slice chunk)
          (by change n.val ≤ (Std.Array.to_slice chunk).val.length
              rw [to_slice_length]
              scalar_tac))
      rw [slice, bind_ok]
      exact put_returns h 55#u8 s out
    · exact skip_write h out true
termination_by prl.val.length - i.val
decreasing_by all_goals scalar_tac

theorem filtered_returns {w : dhcp.Writer} (h : Cursor w) (prl out : Slice U8) :
    Writes (write_filtered_prl w prl out) := by
  rw [write_filtered_prl]
  exact filtered_loop h prl out _ _ _ (by decide)

end DhcpReturns
