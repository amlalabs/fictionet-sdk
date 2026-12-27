import IpWork.ProtocolHelpers
import FictionetProtoIpCounted.ipv4_options_checked
import FictionetProtoIpCounted.ipv4_decode
import FictionetProtoIpCounted.ipv4_decode_other
import FictionetProtoIpCounted.ipv4_options_ok

/-! # Work of bounded array validation and byte folding -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_proto_ip.Counted

private theorem array_range_to_bound {T : Type _} {n : Usize} (a : Array T n)
    (r : core.ops.range.RangeTo Usize) (s : Slice T) (back : Slice T → Array T n)
    (h : core.array.Array.index_mut
      (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeToUsizeSlice T))
      a r = ok (s, back)) : r.end.val ≤ n.val := by
  unfold core.array.Array.index_mut at h
  obtain ⟨p, hp, _⟩ := bind_ok_inv h
  rcases p with ⟨x, k⟩
  have hs : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice T)
      a.to_slice r = ok (x, k) := hp
  have hl := (Counted.len_index_mut_range_to' hs).2
  simpa using hl

theorem ipv4.options_checked.work (p : Slice U8) (header_len : Usize) (direction : ip.Direction) :
    Bounded (ipv4.options_checked p header_len direction) 1400 := by
  unfold ipv4.options_checked
  have cap := @array_range_to_bound U8 60#usize
  bound_done_split

theorem ipv4.options_ok.work
  (p : Slice Std.U8) (header_len : Std.Usize) (direction : ip.Direction) :
    Bounded (ipv4.options_ok p header_len direction) (1405) := by
  unfold ipv4.options_ok
  bound_done_split

theorem ipv4.decode_other.work
  (p : Slice Std.U8) (first : Std.U8) (direction : ip.Direction) :
    Bounded (ipv4.decode_other p first direction) (2000 + 20 * p.length) := by
  unfold ipv4.decode_other
  bound_done_split

theorem ipv4.decode.work
  (p : Slice Std.U8) (direction : ip.Direction) :
    Bounded (ipv4.decode p direction) (2200 + 20 * p.length) := by
  unfold ipv4.decode
  bound_done_split

end fictionet_proto_ip.Counted
