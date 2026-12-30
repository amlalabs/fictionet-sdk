import Http1Engine.Effect.OverPipe.Provider

open Aeneas Aeneas.Std Result fictionet_engine_http1 fictionet_interface_streams
open Http1EngineReturns Streams.Pipe
set_option autoImplicit false

namespace Http1EngineOverPipe

variable {B H K C M : Type} {HEAD LINES PENDING USER WIRE N : Usize}

theorem copy_returns (room bytes : Slice U8) (done : Usize) :
    Returns (over.copy_part room bytes done) := by
  unfold over.copy_part
  dsimp only
  split
  · exact ⟨_, rfl⟩
  obtain ⟨left, minus, size⟩ := sub_ok bytes.len done (by scalar_tac)
  obtain ⟨count, selected, le, fit⟩ :
      ∃ n, (if left < room.len then ok left else ok room.len) = ok n ∧
        n.val ≤ left.val ∧ n.val ≤ room.len.val := by
    split <;> exact ⟨_, rfl, by scalar_tac, by scalar_tac⟩
  obtain ⟨stop, add, value⟩ := add_ok (N := bytes.len) done count (by scalar_tac)
  simp only [minus, bind_ok, selected, Slice.index_mut_SliceIndexRangeToUsizeSliceInst,
    core.slice.index.SliceIndexRangeToUsizeSlice.index_mut]
  split
  swap
  · scalar_tac
  simp only [bind_ok, uncurry_apply_pair, add, Slice.index_SliceIndexRangeUsizeSliceInst,
    core.slice.index.SliceIndexRangeUsizeSlice.index]
  split
  swap
  · scalar_tac
  simp only [bind_ok, core.slice.Slice.copy_from_slice]
  split
  · simp only [bind_ok]; exact ⟨_, rfl⟩
  · rename_i bad
    apply False.elim
    apply bad
    apply UScalar.eq_of_val_eq
    simp [List.slice, value]
    scalar_tac

end Http1EngineOverPipe
