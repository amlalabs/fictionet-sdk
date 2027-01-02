import CoreProofs.Lemmas.CountedBound
import FictionetLayerIpCounted.icmp_Icmp_drop_unfitting_loop
import IpWork.ReadV6Helpers
import IpWork.Waits

/-! # The work of dropping the messages owed that are too long for their paths

Each round but the last removes one message. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_proto_ip.Counted

theorem ipv6.fixed_uniform (p : Slice U8) : Bounded (ipv6.fixed p) 100 :=
  (ipv6.fixed.work p).mono (by cost_norm; scalar_tac)

end fictionet_proto_ip.Counted

namespace fictionet_layer_ip.Counted.icmp.Icmp

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {q next : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

/-- `drop_message` takes one message off the queue. -/
theorem drop_message_keeps {cost : Nat} (run : (drop_message mem q).run = ok (next, cost)) :
    Kept mem q next ∧ next.len.val + 1 = q.len.val := by
  unfold drop_message keep at run
  run_walk run
  all_goals
    have less := Counted.uscalar_sub_ok (by assumption : q.len - 1#usize = ok _)
    rw [(Counted.run_pure_value_ok run).1]
    exact ⟨.of_queue rfl rfl (by dsimp only; scalar_tac), by dsimp only; scalar_tac⟩

/-- The most work of one round of `drop_unfitting`. -/
noncomputable def dropRound : Nat :=
  1 + icmp.Icmp.first_bytes.cost + 100 + path_payload6.cost + icmp.Message.next_len.cost + icmp.Icmp.drop_message.cost

theorem drop_unfitting_loop_rounds_le (pmtu6 : Slice Pmtu6) (link : U32) (now expiry : U64) (dropped : Bool) :
    Bounded (drop_unfitting_loop mem q pmtu6 link now expiry dropped) (q.len.val * dropRound) := by
  generalize hk : q.len.val = k
  induction k using Nat.strong_induction_on generalizing q dropped with
  | _ k ih =>
    subst hk
    rw [drop_unfitting_loop]
    bound_ite
    · have round : q.len.val * dropRound = (q.len.val - 1) * dropRound + dropRound := by
        simpa only [Nat.sub_zero] using Counted.mul_step (n := q.len.val) (a := 0) (b := 1) dropRound rfl (by scalar_tac)
      have rest {next cost} (run : (drop_message mem q).run = ok (next, cost)) :
          Bounded (drop_unfitting_loop mem next pmtu6 link now expiry true) ((q.len.val - 1) * dropRound) := by
        have less := (drop_message_keeps run).2
        have eq : next.len.val = q.len.val - 1 := by omega
        simpa only [eq] using ih next.len.val (by omega) true rfl
      have reader := fictionet_proto_ip.Counted.ipv6.fixed_uniform
      clear ih
      rw [round]
      generalize (q.len.val - 1) * dropRound = later at rest ⊢
      unfold dropRound
      bound_walk_split
      bound_prep
      all_goals omega
    · bound_done

private theorem drop_unfitting_loop_keeps {pmtu6 : Slice Pmtu6} {link : U32} {now expiry : U64} {dropped : Bool} {out}
    {cost : Nat} (run : (drop_unfitting_loop mem q pmtu6 link now expiry dropped).run = ok (out, cost)) :
    let (_, queue, bytes, count, most, kept, limit, start, len, tail) := out
    Kept mem q { queue, bytes, count, most, kept, limit, start, len, tail } ∧ len.val ≤ q.len.val := by
  generalize hk : q.len.val = k
  induction k using Nat.strong_induction_on generalizing q dropped cost with
  | _ k ih =>
    subst hk
    rw [drop_unfitting_loop] at run
    run_walk run
    all_goals first
      | obtain rfl := (Counted.run_pure_value_ok run).1; exact ⟨.refl, le_rfl⟩
      | obtain ⟨kept, less⟩ := drop_message_keeps (by assumption)
        obtain ⟨later, fewer⟩ := ih _ (by omega) run rfl
        exact ⟨kept.trans later, by omega⟩

/-- Dropping the messages too long for their paths adds none. -/
theorem drop_unfitting_keeps {pmtu6 : Slice Pmtu6} {link : U32} {clock : U64 × U64} {dropped : Bool} {cost : Nat}
    (run : (drop_unfitting mem q pmtu6 link clock).run = ok ((dropped, next), cost)) :
    Kept mem q next ∧ next.len.val ≤ q.len.val := by
  unfold drop_unfitting at run
  run_walk run
  cases (Counted.run_pure_value_ok run).1
  exact drop_unfitting_loop_keeps (by assumption)

end fictionet_layer_ip.Counted.icmp.Icmp
