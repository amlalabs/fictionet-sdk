import FictionetProtoIpCounted.ipv6_extension
import CoreProofs.Lemmas.CountedBound
import FictionetProtoIpCounted.ipv6_step
import FictionetProtoIpCounted.ipv6_walk_loop

/-! # Composition of step work over a decreasing walk

A uniform bound of one step and its successful index progress give the
bound of the complete walk. Both hypotheses are explicit. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_proto_ip.Counted

def walkRounds (stop : Usize) : ipv6.Step → Nat
  | .Next _ j _ => stop.val - j.val + 1
  | .End _ => 0
  | .Refused _ => 0

theorem ipv6.walk_loop_rounds_le {R : Type _} (inst : ipv6.Recognizes R)
    (going : ipv6.Step) (p : Slice U8) (bounds : ipv6.Bounds)
    (next : U8) (j field : Usize) (first : Bool) (K : Nat)
    (hStep : ∀ n a f, Bounded (ipv6.step inst p bounds n a f false) K)
    (hAdvance : ∀ n a f n' a' f' c,
      (ipv6.step inst p bounds n a f false).run = ok (.Next n' a' f', c) →
      a.val < bounds.end.val ∧ a.val < a'.val) :
    Bounded (ipv6.walk_loop inst going p bounds next j field first)
      (walkRounds bounds.end going * (K + 1)) := by
  generalize hk : walkRounds bounds.end going = k
  induction k using Nat.strong_induction_on generalizing going next j field first with
  | _ k ih =>
    subst hk
    cases going with
    | End r =>
        rw [ipv6.walk_loop]
        exact Bounded.pure_le _ _
    | Refused r =>
        rw [ipv6.walk_loop]
        exact Bounded.pure_le _ _
    | Next n a f =>
        rw [ipv6.walk_loop]
        apply Bounded.bind_tick_sub
        · apply Bounded.bind_sub (hStep n a f)
          · intro s c hRun
            cases s with
            | End r =>
                rw [ipv6.walk_loop]
                exact Bounded.pure_le _ _
            | Refused r =>
                rw [ipv6.walk_loop]
                exact Bounded.pure_le _ _
            | Next n' a' f' =>
                obtain ⟨ha, haa'⟩ := hAdvance n a f n' a' f' c hRun
                have hlt : walkRounds bounds.end (.Next n' a' f') <
                    walkRounds bounds.end (.Next n a f) := by
                  simp only [walkRounds]
                  omega
                have hbound := ih _ hlt (.Next n' a' f') n a f false rfl
                apply Bounded.mono hbound
                have hm := Nat.mul_le_mul_right (K + 1) (Nat.succ_le_of_lt hlt)
                simp only [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul] at hm
                omega
          · have hp := Nat.mul_le_mul_right (K + 1)
              (show 1 ≤ walkRounds bounds.end (.Next n a f) by simp [walkRounds])
            simp only [Nat.one_mul] at hp
            omega
        · have hp := Nat.mul_le_mul_right (K + 1)
            (show 1 ≤ walkRounds bounds.end (.Next n a f) by simp [walkRounds])
          simp only [Nat.one_mul] at hp
          omega

end fictionet_proto_ip.Counted
