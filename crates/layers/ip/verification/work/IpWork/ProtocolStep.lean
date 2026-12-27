import IpWork.ProtocolHelpers
import FictionetProtoIpCounted.ipv6_extension
import FictionetProtoIpCounted.ipv6_step

/-! # Work of one composed byte-list step -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_proto_ip.Counted

theorem ipv6.extension.work
  {R : Type _} (RecognizesInst : ipv6.Recognizes R) (p : Slice Std.U8)
  (bounds : ipv6.Bounds) (next : Std.U8) («at» : Std.Usize)
  (field : Std.Usize) :
    Bounded (ipv6.extension RecognizesInst p bounds next «at» field) (100 + 20 * bounds.end.val) := by
  unfold ipv6.extension
  bound_done_split

theorem ipv6.fragment.work
  {R : Type _} (RecognizesInst : ipv6.Recognizes R) (p : Slice Std.U8)
  (bounds : ipv6.Bounds) («at» : Std.Usize) :
    Bounded (ipv6.fragment RecognizesInst p bounds «at») (200 + 40 * bounds.end.val) := by
  unfold ipv6.fragment
  bound_done_split

theorem ipv6.step.work
  {R : Type _} (RecognizesInst : ipv6.Recognizes R) (p : Slice Std.U8)
  (bounds : ipv6.Bounds) (next : Std.U8) («at» : Std.Usize)
  (field : Std.Usize) (first : Bool) :
    Bounded (ipv6.step RecognizesInst p bounds next «at» field first) (300 + 40 * bounds.end.val) := by
  unfold ipv6.step
  bound_done_split

end fictionet_proto_ip.Counted
