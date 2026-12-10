import IpWork.RejoinWork

/-! # Length preservation through successful abstract view updates -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_proto_ip.Counted

private theorem update_length {T : Type _} (s : Slice T) (j : Usize) (x : T)
    (out : Slice T) (h : Slice.update s j x = ok out) : out.length = s.length := by
  unfold Slice.update at h
  split at h <;> simp_all [Slice.length]
  subst out
  change (s.val.set j.val x).length = s.val.length
  simp

theorem ipv4.rejoin_length (unit : Slice U8) (hl : Usize) (ecn : U8)
    (out : Bool × Slice U8) (cost : Nat)
    (h : (ipv4.rejoin unit hl ecn).run = ok (out, cost)) : out.2.length = unit.length := by
  have hUpdate := @update_length U8
  have hPut := ipv4.put16_length
  unfold ipv4.rejoin at h
  run_walk h
  all_goals rw [(Counted.run_pure_value_ok h).1]
  bound_sat3
  all_goals scalar_tac

theorem ipv6.rejoin_length (unit : Slice U8) (field : Usize) (next ecn : U8)
    (out : Bool × Slice U8) (cost : Nat)
    (h : (ipv6.rejoin unit field next ecn).run = ok (out, cost)) : out.2.length = unit.length := by
  have hUpdate := @update_length U8
  unfold ipv6.rejoin at h
  run_walk h
  all_goals rw [(Counted.run_pure_value_ok h).1]
  all_goals
    have hb := (Counted.len_index_mut_range (by assumption)).2.2
    rw [hb]
  bound_sat3
  all_goals scalar_tac

end fictionet_proto_ip.Counted
