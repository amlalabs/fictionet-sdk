import CoreProofs.Lemmas.CountedBound
import FictionetLayerIpCounted.icmp_Icmp_drop_unfitting_loop
import IpWork.ReadV6Helpers

/-! # The work of dropping the messages owed that are too long for their paths

Each round but the last removes one message. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_proto_ip.Counted

theorem ipv6.fixed_uniform (p : Slice U8) : Bounded (ipv6.fixed p) 100 :=
  (ipv6.fixed.work p).mono (by cost_norm; scalar_tac)

end fictionet_proto_ip.Counted

namespace fictionet_layer_ip.Counted

variable {M : Type _} {A4 : Type _} {A6 : Type _} {R4 : Type _} {R6 : Type _}
  {Sl : Type _} {Re : Type _} {Ms : Type _} {Mb : Type _} {P4 : Type _} {P6 : Type _}

/-- `drop_message` takes one message off the queue. -/
theorem icmp.Icmp.drop_message_frame
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (self next : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (c : Nat)
    (run : (icmp.Icmp.drop_message mem self).run = ok (next, c)) :
    next.len.val + 1 = self.len.val ∧ next.size = self.size := by
  unfold icmp.Icmp.drop_message at run
  run_walk run
  all_goals
    have less := Counted.uscalar_sub_ok (by assumption : self.len - 1#usize = ok _)
    rw [(Counted.run_pure_value_ok run).1]
    exact ⟨by dsimp only; scalar_tac, rfl⟩

/-- The most work of one round of `drop_unfitting`. -/
noncomputable def icmp.Icmp.dropRound : Nat :=
  1 + icmp.Icmp.first_bytes.cost + 100 + path_payload6.cost + 2 * icmp.Message.next_len.cost +
    icmp.Message.last.cost + icmp.Icmp.drop_message.cost

theorem icmp.Icmp.drop_unfitting_loop_rounds_le
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (self : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (pmtu6 : Slice Pmtu6) (link : U32) (now expiry : U64) (dropped : Bool) :
    Bounded (icmp.Icmp.drop_unfitting_loop mem self pmtu6 link now expiry dropped)
      (self.len.val * icmp.Icmp.dropRound) := by
  generalize hk : self.len.val = k
  induction k using Nat.strong_induction_on generalizing self dropped with
  | _ k ih =>
    subst hk
    rw [icmp.Icmp.drop_unfitting_loop]
    bound_ite
    · rename_i some_
      have round : self.len.val * dropRound = (self.len.val - 1) * dropRound + dropRound := by
        simpa only [Nat.sub_zero] using Counted.mul_step (n := self.len.val) (a := 0)
            (b := 1) dropRound rfl (by scalar_tac)
      have rest : ∀ next c, (icmp.Icmp.drop_message mem self).run = ok (next, c) → Bounded
          (icmp.Icmp.drop_unfitting_loop mem next pmtu6 link now expiry true) ((self.len.val - 1) * dropRound) := by
        intro next c run
        have less := (icmp.Icmp.drop_message_frame mem self next c run).1
        have eq : next.len.val = self.len.val - 1 := by omega
        simpa only [eq] using ih next.len.val (by omega) next true rfl
      have reader := fictionet_proto_ip.Counted.ipv6.fixed_uniform
      clear ih
      rw [round]
      generalize (self.len.val - 1) * dropRound = later at rest ⊢
      unfold dropRound
      bound_walk_split
      bound_prep
      all_goals omega
    · bound_done

end fictionet_layer_ip.Counted
