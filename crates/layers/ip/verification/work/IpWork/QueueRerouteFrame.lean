import FictionetLayerIpCounted.icmp_Icmp_reroute4_loop
import IpWork.Waits

/-! # The next hops of the messages that wait may change, and nothing else -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted.icmp.Icmp

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {q next : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {source destination gateway : U32} {tos : U8} {cost : Nat}

private theorem reroute4_loop_keeps {i : Usize} {out} (run : (reroute4_loop mem q source destination tos gateway i).run = ok (out, cost)) :
    ∃ queue, out = (queue, q.bytes, q.count, q.most, q.kept, q.limit, q.start, q.len, q.tail) ∧
      (Waits mem q → Waits mem { q with queue }) := by
  generalize hk : q.len.val - i.val = k
  induction k using Nat.strong_induction_on generalizing q i cost with
  | _ k ih =>
    subst hk
    rw [reroute4_loop] at run
    split at run
    · have closer {after : Usize} (on : i + 1#usize = ok after) : q.len.val - after.val < q.len.val - i.val := by
        have := Counted.uscalar_add_ok on
        scalar_tac
      run_walk run
      all_goals first
      | exact ih _ (closer (by assumption)) run rfl
      | obtain ⟨queue, rfl, again⟩ := ih _ (closer (by assumption)) run rfl
        refine ⟨queue, rfl, fun waits => again ?_⟩
        have short := waits.read (by assumption) (by assumption)
        refine waits.write (by assumption) (set_of_update (by assumption)) ?_ (by rfl) waits.fits
        exact short
    · exact ⟨_, (Counted.run_pure_value_ok run).1, id⟩

theorem reroute4_keeps (run : (reroute4 mem q source destination tos gateway).run = ok (next, cost)) :
    Kept mem q next ∧ next.len = q.len := by
  unfold reroute4 at run
  run_walk run
  obtain ⟨_, same, still⟩ := reroute4_loop_keeps (by assumption)
  cases same
  rw [(Counted.run_pure_value_ok run).1]
  exact ⟨⟨rfl, still⟩, rfl⟩

end fictionet_layer_ip.Counted.icmp.Icmp
