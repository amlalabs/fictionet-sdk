import IpWork.FixedMessageWork

/-! # Length frames for successful fixed storage updates -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_proto_ip.Counted

theorem icmp.put32_length (out : Slice U8) (j : Usize) (value : U32)
    (out' : Slice U8) (c : Nat)
    (h : (icmp.put32 out j value).run = ok (out', c)) :
    out'.length = out.length := by
  unfold icmp.put32 at h
  obtain ⟨_, _, _, -, h, -⟩ := Counted.run_bind_inv_explicit h
  obtain ⟨_, _, _, -, h, -⟩ := Counted.run_bind_inv_explicit h
  obtain ⟨pair, _, _, hi, h, -⟩ := Counted.run_bind_inv_explicit h
  rcases pair with ⟨view, back⟩
  obtain ⟨_, _, _, -, h, -⟩ := Counted.run_bind_inv_explicit h
  obtain ⟨_, _, _, -, h, -⟩ := Counted.run_bind_inv_explicit h
  obtain ⟨_, _, _, -, h, -⟩ := Counted.run_bind_inv_explicit h
  rw [(Counted.run_pure_ok h).1]
  exact (Counted.len_index_mut_range (Counted.run_lift_ok hi)).2.2 _

theorem icmp.put_echo_length (out : Slice U8) (echo : icmp.Echo)
    (out' : Slice U8) (c : Nat)
    (h : (icmp.put_echo out echo).run = ok (out', c)) :
    out'.length = out.length := by
  unfold icmp.put_echo at h
  run_walk h
  solve_by_elim [icmp.put16_length, Eq.trans]

theorem icmp.seal4_length (out : Slice U8) (out' : Bool × Slice U8) (c : Nat)
    (h : (icmp.seal4 out).run = ok (out', c)) :
    out'.2.length = out.length := by
  unfold icmp.seal4 at h
  run_walk h
  all_goals
    rw [(Counted.run_pure_ok h).1]
  all_goals solve_by_elim [icmp.put16_length, Eq.trans]

theorem icmp.seal6_length (source destination : U128) (out : Slice U8)
    (out' : Bool × Slice U8) (c : Nat)
    (h : (icmp.seal6 source destination out).run = ok (out', c)) :
    out'.2.length = out.length := by
  unfold icmp.seal6 at h
  run_walk h
  all_goals
    rw [(Counted.run_pure_ok h).1]
  all_goals solve_by_elim [icmp.put16_length, Eq.trans]

theorem icmp.put_fields_length (message : icmp.Message) (out out' : Slice U8) (c : Nat)
    (h : (icmp.put_fields message out).run = ok (out', c)) :
    out'.length = out.length := by
  unfold icmp.put_fields at h
  run_walk h
  all_goals
    first
    | solve_by_elim [icmp.put32_length, icmp.put_echo_length, Eq.trans]
    | rw [(Counted.run_pure_ok h).1]
  all_goals
    first
    | solve_by_elim [icmp.put32_length, icmp.put_echo_length, Eq.trans]
    | exact (Counted.len_index_mut_range (by assumption)).2.2 _

theorem icmp.write_length (header : icmp.Header) (out : Slice U8)
    (out' : core.result.Result Usize icmp.Error × Slice U8) (c : Nat)
    (h : (icmp.write header out).run = ok (out', c)) :
    out'.2.length = out.length := by
  unfold icmp.write at h
  run_walk h
  all_goals rw [(Counted.run_pure_ok h).1]
  all_goals solve_by_elim [icmp.put16_length, icmp.put_fields_length, Eq.trans]

end fictionet_proto_ip.Counted
