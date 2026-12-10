import IpWork.FixedMessageWork
import FictionetProtoIpCounted.ipv4_rejoin
import FictionetProtoIpCounted.ipv6_rejoin

/-! # Work and length of fixed arena update subcalls -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_proto_ip.Counted

theorem ipv4.put16.work
  (out : Slice Std.U8) («at» : Std.Usize) (value : Std.U16) :
    Bounded (ipv4.put16 out «at» value) (4) := by
  unfold ipv4.put16
  have hsize : ∀ (a : Array U8 2#usize) s,
      (lift (Array.to_slice a) : Result (Slice U8)) = ok s → s.length = 2 :=
    fun a _ h => lifted_array_slice_length a h
  bound_done_split

theorem ipv4.put16_length (out : Slice U8) (j : Usize) (value : U16)
    (out' : Slice U8) (c : Nat)
    (h : (ipv4.put16 out j value).run = ok (out', c)) :
    out'.length = out.length := by
  unfold ipv4.put16 at h
  obtain ⟨_, _, _, -, h, -⟩ := Counted.run_bind_inv_explicit h
  obtain ⟨_, _, _, -, h, -⟩ := Counted.run_bind_inv_explicit h
  obtain ⟨pair, _, _, hi, h, -⟩ := Counted.run_bind_inv_explicit h
  rcases pair with ⟨view, back⟩
  obtain ⟨_, _, _, -, h, -⟩ := Counted.run_bind_inv_explicit h
  obtain ⟨_, _, _, -, h, -⟩ := Counted.run_bind_inv_explicit h
  obtain ⟨_, _, _, -, h, -⟩ := Counted.run_bind_inv_explicit h
  rw [(Counted.run_pure_ok h).1]
  exact (Counted.len_index_mut_range (Counted.run_lift_ok hi)).2.2 _

theorem ipv4.rejoin.work (unit : Slice U8) (hl : Usize) (ecn : U8) :
    Bounded (ipv4.rejoin unit hl ecn) (1000 + 100 * unit.length) := by
  have hLen := ipv4.put16_length
  unfold ipv4.rejoin
  bound_done_split

theorem ipv6.rejoin.work (unit : Slice U8) (field : Usize) (next ecn : U8) :
    Bounded (ipv6.rejoin unit field next ecn) 100 := by
  unfold ipv6.rejoin
  have hsize : ∀ (a : Array U8 2#usize) s,
      (lift (Array.to_slice a) : Result (Slice U8)) = ok s → s.length = 2 :=
    fun a _ h => lifted_array_slice_length a h
  bound_done_split

end fictionet_proto_ip.Counted
