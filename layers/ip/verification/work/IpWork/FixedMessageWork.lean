import IpWork.FixedWrites
import IpWork.ChecksumV6
import FictionetProtoIpCounted.icmp_kind_and_code
import FictionetProtoIpCounted.icmp_seal4
import FictionetProtoIpCounted.icmp_quads
import FictionetProtoIpCounted.icmp_write
import FictionetProtoIpCounted.icmp_seal6

/-! # Work of fixed-width copying and byte folds -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_proto_ip.Counted

theorem icmp.put16.work
  (out : Slice Std.U8) («at» : Std.Usize) (value : Std.U16) :
    Bounded (icmp.put16 out «at» value) (4) := by
  unfold icmp.put16
  have hsize : ∀ (a : Array U8 2#usize) s,
      (lift (Array.to_slice a) : Result (Slice U8)) = ok s → s.length = 2 :=
    fun a _ h => lifted_array_slice_length a h
  bound_done_split

theorem icmp.put16_length (out : Slice U8) (j : Usize) (value : U16)
    (out' : Slice U8) (c : Nat)
    (h : (icmp.put16 out j value).run = ok (out', c)) :
    out'.length = out.length := by
  unfold icmp.put16 at h
  obtain ⟨_, _, _, -, h, -⟩ := Counted.run_bind_inv_explicit h
  obtain ⟨_, _, _, -, h, -⟩ := Counted.run_bind_inv_explicit h
  obtain ⟨pair, _, _, hi, h, -⟩ := Counted.run_bind_inv_explicit h
  rcases pair with ⟨view, back⟩
  obtain ⟨_, _, _, -, h, -⟩ := Counted.run_bind_inv_explicit h
  obtain ⟨_, _, _, -, h, -⟩ := Counted.run_bind_inv_explicit h
  obtain ⟨_, _, _, -, h, -⟩ := Counted.run_bind_inv_explicit h
  rw [(Counted.run_pure_ok h).1]
  exact (Counted.len_index_mut_range (Counted.run_lift_ok hi)).2.2 _

theorem icmp.put32.work
  (out : Slice Std.U8) («at» : Std.Usize) (value : Std.U32) :
    Bounded (icmp.put32 out «at» value) (6) := by
  unfold icmp.put32
  have hsize : ∀ (a : Array U8 4#usize) s,
      (lift (Array.to_slice a) : Result (Slice U8)) = ok s → s.length = 4 :=
    fun a _ h => lifted_array_slice_length a h
  bound_done_split

theorem icmp.put_echo.work
  (out : Slice Std.U8) (echo : icmp.Echo) :
    Bounded (icmp.put_echo out echo) (20) := by
  unfold icmp.put_echo
  bound_done_split

theorem icmp.put_fields.work
  (message : icmp.Message) (out : Slice Std.U8) :
    Bounded (icmp.put_fields message out) (40) := by
  unfold icmp.put_fields
  bound_done_split

theorem icmp.write.work
  (header : icmp.Header) (out : Slice Std.U8) :
    Bounded (icmp.write header out) (100) := by
  unfold icmp.write
  bound_done_split

theorem icmp.seal4.work (message : Slice Std.U8) :
    Bounded (icmp.seal4 message) (100 + 20 * message.length) := by
  have hLength := icmp.put16_length message
  unfold icmp.seal4
  bound_done_split

theorem icmp.seal6.work
  (source : Std.U128) (destination : Std.U128) (message : Slice Std.U8) :
    Bounded (icmp.seal6 source destination message) (3000 + 300 * message.length) := by
  have hLength := icmp.put16_length message
  unfold icmp.seal6
  bound_done_split

end fictionet_proto_ip.Counted
