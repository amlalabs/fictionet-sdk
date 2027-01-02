import TcpLayer.Effect.Tcp.BringToFront
import TcpLayer.Effect.Tcp.FollowsSamePath
import TcpLayer.Lemmas.Scoreboard.LostEdge

/-! # A reply that is read stands within the ring

A place past the ring fails the read. So a run that answers says how far a
place can be. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

theorem place_after_within {start nth size place : Usize}
    (run : place_after start nth size = ok place) (inside : place.val < size.val) :
    nth.val < 2 * size.val := by
  obtain ⟨left, less, run⟩ := Library.bind_ok_inv run
  have sub := UScalar.sub_equiv size start
  rw [less, Result.match.ok] at sub
  split at run
  · scalar_tac
  · have rest := UScalar.sub_equiv nth left
    rw [run, Result.match.ok] at rest
    omega

theorem Tcp.owed_at_within {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {s : Tcp M Bf Rn Rw Ow} {nth : Usize} {reply : Owed} {places : Slice Owed}
    (lent : mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s.owed = ok places)
    (run : fictionet_layer_tcp.Tcp.owed_at mem s nth = ok reply) :
    nth.val < 2 * places.length := by
  unfold fictionet_layer_tcp.Tcp.owed_at at run
  rw [lent, bind_ok] at run
  obtain ⟨_, placed, read⟩ := Library.bind_ok_inv run
  have size : (Slice.len places).val = places.length := Slice.len_val _
  exact size ▸ place_after_within placed
    (size.symm ▸ (TcpLayerScoreboard.slice_index_ok _ _ _ read).1)

/-- `owed_at_within` for a ring of at most `n` places. -/
theorem Tcp.owed_at_within_room {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {s : Tcp M Bf Rn Rw Ow} {nth : Usize} {reply : Owed} {n : Nat}
    (room : ∀ places, mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s.owed = ok places → places.length ≤ n)
    (run : fictionet_layer_tcp.Tcp.owed_at mem s nth = ok reply) : nth.val < 2 * n := by
  obtain ⟨_, lent, -⟩ := Library.bind_ok_inv run
  exact Nat.lt_of_lt_of_le (Tcp.owed_at_within lent run) (Nat.mul_le_mul_left 2 (room _ lent))

theorem Tcp.follows_same_path_within {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {s : Tcp M Bf Rn Rw Ow} {nth : Usize} {follows : Bool} {n : Nat}
    (room : ∀ places, mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s.owed = ok places → places.length ≤ n)
    (run : fictionet_layer_tcp.Tcp.follows_same_path mem s nth = ok follows) : nth.val < 2 * n := by
  obtain ⟨_, read, -⟩ := Library.bind_ok_inv run
  exact Tcp.owed_at_within_room room read

/-- A reply that follows another on its path is not the first. -/
theorem Tcp.follows_same_path_behind {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {s : Tcp M Bf Rn Rw Ow} {nth : Usize}
    (run : fictionet_layer_tcp.Tcp.follows_same_path mem s nth = ok true) : 0 < nth.val := by
  by_contra first
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  rw [Tcp.follows_same_path_loop, ite_eq_right (show ¬ 0#usize < nth from first)] at run
  exact Bool.false_ne_true (Library.ok_inj run)

theorem bring_to_front_within {start nth : Usize} {places brought : Slice Owed}
    (run : bring_to_front places start nth = ok brought) : nth.val ≤ 2 * places.length := by
  by_contra far
  have size : (Slice.len places).val = places.length := Slice.len_val _
  unfold bring_to_front at run
  rw [bring_to_front_loop, ite_eq_left (by scalar_tac)] at run
  obtain ⟨_, placed, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, swap, -⟩ := Library.bind_ok_inv run
  obtain ⟨_, read, -⟩ := Library.bind_ok_inv swap
  have := place_after_within placed
    (size.symm ▸ (TcpLayerScoreboard.slice_index_ok _ _ _ read).1)
  omega

end TcpEffect
