import IpWork.RejoinWork

/-! # Length preservation through successful abstract view updates -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_proto_ip.Counted

private theorem update_length {T : Type _} (s : Slice T) (j : Usize) (x : T)
    (out : Slice T) (h : Slice.update s j x = ok out) : out.length = s.length := by
  unfold Slice.update at h
  split at h
  · contradiction
  · simp only [ok.injEq] at h
    subst out
    simp [Slice.length]

private theorem range_back_length {T : Type _} {s view : Slice T} {back : Slice T → Slice T}
    {r : core.ops.range.Range Usize}
    (h : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice T) s r =
      ok (view, back)) (out : Slice T) : (back out).length = s.length :=
  (Counted.len_index_mut_range h).2.2 out

theorem ipv4.rejoin_length (unit : Slice U8) (hl : Usize) (ecn : U8)
    (out : Bool × Slice U8) (cost : Nat)
    (h : (ipv4.rejoin unit hl ecn).run = ok (out, cost)) : out.2.length = unit.length := by
  unfold ipv4.rejoin at h
  run_walk h
  all_goals rw [(Counted.run_pure_value_ok h).1]
  all_goals solve_by_elim [ipv4.put16_length, update_length, Eq.trans]

theorem ipv6.rejoin_length (unit : Slice U8) (field : Usize) (next ecn : U8)
    (out : Bool × Slice U8) (cost : Nat)
    (h : (ipv6.rejoin unit field next ecn).run = ok (out, cost)) : out.2.length = unit.length := by
  unfold ipv6.rejoin at h
  run_walk h
  all_goals rw [(Counted.run_pure_value_ok h).1]
  all_goals solve_by_elim [range_back_length, update_length, Eq.trans]

end fictionet_proto_ip.Counted
