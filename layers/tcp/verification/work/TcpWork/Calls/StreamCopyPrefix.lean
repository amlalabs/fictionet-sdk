import FictionetLayerTcpCounted.stream_copy_prefix
import CoreProofs.Lemmas.CountedBound

/-! # The work of `stream.copy_prefix`

One step and one copy of at most `dst`'s octets; the slice it gives back is
as long as `dst`. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem stream.copy_prefix.work (dst src : Slice Std.U8) :
    Bounded (stream.copy_prefix dst src) (2 + dst.length) := by
  unfold stream.copy_prefix
  bound_done_split

/-- The slice `copy_prefix` gives back is as long as `dst`. -/
theorem stream.copy_prefix.len {dst src out : Slice Std.U8} {n : Std.Usize} {c : Nat}
    (h : (stream.copy_prefix dst src).run = ok ((n, out), c)) : out.length = dst.length := by
  unfold stream.copy_prefix at h
  run_walk h
  all_goals (obtain ⟨hy, -⟩ := Counted.run_pure_ok ‹_›; cases hy)
  all_goals first
    | rfl
    | exact (Counted.len_index_mut_range_to ‹_›).2.2 _

end fictionet_layer_tcp.Counted
