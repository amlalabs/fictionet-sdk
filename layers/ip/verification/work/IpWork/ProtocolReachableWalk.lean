import Ipv6Walk
import IpWork.ProtocolStep
import IpWork.Loops.Walk
import Ipv6Walk.Constants

/-! # Work of a walk with its reachable index invariant

The step bound is already checked. Successful progress preserves the
index domain required for the next step. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_proto_ip.Counted

theorem ipv6.walk_loop_reachable_le {R : Type _} (inst : ipv6.Recognizes R)
    (going : ipv6.Step) (p : Slice U8) (bounds : ipv6.Bounds)
    (next : U8) (j field : Usize) (first : Bool)
    (hAdvance : ∀ n a f b n' a' f' c, 40 ≤ a.val → a.val ≤ bounds.end.val →
      (ipv6.step inst p bounds n a f b).run = ok (.Next n' a' f', c) →
      a.val < a'.val ∧ a'.val ≤ bounds.end.val)
    (hValid : ∀ n a f, going = .Next n a f → 40 ≤ a.val ∧ a.val ≤ bounds.end.val) :
    Bounded (ipv6.walk_loop inst going p bounds next j field first)
      (walkRounds bounds.end going * (301 + 40 * bounds.end.val)) := by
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
        obtain ⟨h40, hEnd⟩ := hValid n a f rfl
        rw [ipv6.walk_loop]
        apply Bounded.bind_tick_sub
        · apply Bounded.bind_sub (ipv6.step.work inst p bounds n a f false)
          · intro s c hRun
            cases s with
            | End r =>
                rw [ipv6.walk_loop]
                exact Bounded.pure_le _ _
            | Refused r =>
                rw [ipv6.walk_loop]
                exact Bounded.pure_le _ _
            | Next n' a' f' =>
                obtain ⟨ha, haEnd⟩ := hAdvance n a f false n' a' f' c h40 hEnd hRun
                have hlt : walkRounds bounds.end (.Next n' a' f') <
                    walkRounds bounds.end (.Next n a f) := by
                  simp only [walkRounds]
                  omega
                have hvalid' : ∀ n0 a0 f0, ipv6.Step.Next n' a' f' = .Next n0 a0 f0 →
                    40 ≤ a0.val ∧ a0.val ≤ bounds.end.val := by
                  intro n0 a0 f0 he
                  cases he
                  exact ⟨by omega, haEnd⟩
                have hbound := ih _ hlt (.Next n' a' f') n a f false hvalid' rfl
                apply Bounded.mono hbound
                have hm := Nat.mul_le_mul_right (301 + 40 * bounds.end.val) (Nat.succ_le_of_lt hlt)
                simp only [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul] at hm
                omega
          · have hp := Nat.mul_le_mul_right (301 + 40 * bounds.end.val)
              (show 1 ≤ walkRounds bounds.end (.Next n a f) by simp [walkRounds])
            simp only [Nat.one_mul] at hp
            omega
        · have hp := Nat.mul_le_mul_right (301 + 40 * bounds.end.val)
            (show 1 ≤ walkRounds bounds.end (.Next n a f) by simp [walkRounds])
          simp only [Nat.one_mul] at hp
          omega

theorem ipv6.walk_reachable_work {R : Type _} (inst : ipv6.Recognizes R)
    (p : Slice U8) (bounds : ipv6.Bounds)
    (hEnd : 40 ≤ bounds.end.val)
    (hAdvance : ∀ n a f b n' a' f' c, 40 ≤ a.val → a.val ≤ bounds.end.val →
      (ipv6.step inst p bounds n a f b).run = ok (.Next n' a' f', c) →
      a.val < a'.val ∧ a'.val ≤ bounds.end.val) :
    Bounded (ipv6.walk inst p bounds)
      (1 + (300 + 40 * bounds.end.val) + (bounds.end.val + 1) * (301 + 40 * bounds.end.val)) := by
  have hHeader : ipv6.HEADER.val = 40 := by rw [ProtoIp.ipv6_HEADER_eq]; rfl
  unfold ipv6.walk
  apply Bounded.bind_tick_sub
  · apply Bounded.bind_lift
    intro n hn
    apply Bounded.bind_sub (ipv6.step.work inst p bounds n ipv6.HEADER 6#usize true)
    · intro going c hRun
      have hValid : ∀ n' a' f', going = .Next n' a' f' →
          40 ≤ a'.val ∧ a'.val ≤ bounds.end.val := by
        intro n' a' f' he
        subst going
        obtain ⟨ha, hb⟩ := hAdvance n ipv6.HEADER 6#usize true n' a' f' c
          (by omega) (by omega) hRun
        exact ⟨by omega, hb⟩
      apply Bounded.bind_sub (ipv6.walk_loop_reachable_le inst going p bounds
        n ipv6.HEADER 6#usize true hAdvance hValid)
      · intro r c h
        bound_done
      · have hRounds : walkRounds bounds.end going ≤ bounds.end.val + 1 := by
          cases going <;> simp [walkRounds]
        have hm := Nat.mul_le_mul_right (301 + 40 * bounds.end.val) hRounds
        omega
    · omega
  · omega

end fictionet_proto_ip.Counted
