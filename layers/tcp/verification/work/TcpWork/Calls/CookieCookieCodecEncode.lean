import FictionetLayerTcpCounted.cookie_CookieCodec_encode
import CoreWork.Siphash

/-! # The work of `cookie.CookieCodec.encode`

The connection's ends, the peer's ISN and the epoch copied into a message of
at most 49 octets, then SipHash-2-4 of it. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

/-- A prefix of an array is no longer than the array. -/
theorem array_index_to_len {N : Std.Usize} (a : Array Std.U8 N)
    (r : core.ops.range.RangeTo Std.Usize) (s : Slice Std.U8)
    (h : core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a r = ok s) :
    s.length ≤ N.val := by
  simp only [core.array.Array.index, core.ops.index.IndexSlice] at h
  have := (Counted.len_index_range_to h).2
  have := (Counted.len_index_range_to h).1
  simp only [Array.length_to_slice] at *
  omega

/-- A fixed array's slice is as long as the array. -/
theorem lift_to_slice_len {N : Std.Usize} (a : Array Std.U8 N) (s : Slice Std.U8)
    (h : Std.lift a.to_slice = ok s) : s.length = N.val := by
  simp only [Std.lift, ok.injEq] at h
  subst h
  simp [Array.length_to_slice]

/-- The work of one `encode`: the copies, and SipHash-2-4 of 49 octets at most. -/
theorem cookie.CookieCodec.encode.work (self : cookie.CookieCodec) (ends : conn.Ends)
    (peer_isn : Std.U32) (epoch : Std.U64) (bucket : Std.U32) :
    Bounded (cookie.CookieCodec.encode self ends peer_isn epoch bucket)
      (100 + fictionet_core.Counted.siphash.fold_key.cost +
        50 * (fictionet_core.Counted.siphash.siphash24_loop0.body.cost +
          fictionet_core.Counted.siphash.siphash24_loop1.body.cost) +
        fictionet_core.Counted.siphash.init.cost + fictionet_core.Counted.siphash.compress.cost +
        fictionet_core.Counted.siphash.finalize.cost) := by
  have sip := fictionet_core.Counted.siphash.siphash24.work
  have hpre := @array_index_to_len
  have hsl := @lift_to_slice_len
  obtain ⟨network, local_port, remote_port⟩ := ends
  unfold cookie.CookieCodec.encode
  bound_done_split

end fictionet_layer_tcp.Counted
