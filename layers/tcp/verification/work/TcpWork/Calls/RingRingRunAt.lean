import FictionetLayerTcpCounted.ring_Ring_run_at
import TcpWork.RunSplit
import TcpWork.Calls.EmptySlice
import FictionetLayerTcpCounted.output_Conn_copy_text

/-! # The two runs `ring.Ring.run_at` answers

Each is at most the `count` octets asked for: the text `copy_text` copies is
at most the bytes it is given. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

section
variable {B : Type _} (i1 : core.convert.AsRef B (Slice Std.U8))
    (i2 : core.convert.AsMut B (Slice Std.U8))

theorem ring.Ring.run_at_first_len (self : ring.Ring B) (offset count : Std.Usize)
    {r : Slice Std.U8 × Slice Std.U8} {c : Nat}
    (h : (ring.Ring.run_at i1 i2 self offset count).run = ok (r, c)) :
    r.1.length ≤ count.val := by
  have empty := @empty_slice_length
  have lifted := @Counted.result_monadLift_ok
  unfold ring.Ring.run_at at h
  run_walk h
  all_goals run_leaf h

theorem ring.Ring.run_at_second_len (self : ring.Ring B) (offset count : Std.Usize)
    {r : Slice Std.U8 × Slice Std.U8} {c : Nat}
    (h : (ring.Ring.run_at i1 i2 self offset count).run = ok (r, c)) :
    r.2.length ≤ count.val := by
  have empty := @empty_slice_length
  have lifted := @Counted.result_monadLift_ok
  unfold ring.Ring.run_at at h
  run_walk h
  all_goals run_leaf h

end

end fictionet_layer_tcp.Counted
