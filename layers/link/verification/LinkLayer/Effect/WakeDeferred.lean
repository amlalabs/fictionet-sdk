import FictionetLayerLink
import Library

/-! # `Link::wake_deferred`, the one place proofs read it

`wake` while a frame is deferred at the link's time: at once (0) for a record
owed up; else, while a frame is owed now, the next time (`now + 1`, at most
`u64::MAX - 1`); else the first timer still to come. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

/-- A frame is owed at the link's time: an owed frame, or an ARP or ND timer
that has come. -/
def owedNow {M A N O N6 R6 D6 Ow OU : Type _} (s : Link M A N O N6 R6 D6 Ow OU) : Prop :=
  s.owed_len > 0#usize ∨ s.arp_due ≤ s.now ∨ s.due ≤ s.now

/-- The answer of `wake_deferred`. -/
inductive WakeDeferredRun {M A N O N6 R6 D6 Ow OU : Type _} (s : Link M A N O N6 R6 D6 Ow OU) :
    U64 → Prop
  /-- A record owed up: at once. -/
  | up : s.owed_up_len > 0#usize → WakeDeferredRun s 0#u64
  /-- A frame owed now: the next time, at most `u64::MAX - 1`. -/
  | next {w : U64} : ¬ s.owed_up_len > 0#usize → owedNow s →
      w.val = min (s.now.val + 1) (U64.max - 1) → WakeDeferredRun s w
  /-- Nothing owed now: the first timer. -/
  | timer : ¬ s.owed_up_len > 0#usize → ¬ owedNow s →
      WakeDeferredRun s (if s.arp_due < s.due then s.arp_due else s.due)

/-- The effect lemma of `Link::wake_deferred`: it answers, and its answer is
a `WakeDeferredRun`. -/
theorem wake_deferred_effect
    {M A N O N6 R6 D6 Ow OU : Type _}
    (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (s : Link M A N O N6 R6 D6 Ow OU) :
    ∃ w, Link.wake_deferred mem s = ok w ∧ WakeDeferredRun s w := by
  unfold Link.wake_deferred
  by_cases hup : s.owed_up_len > 0#usize
  · exact ⟨0#u64, by simp [hup], .up hup⟩
  · by_cases hnow : owedNow s
    · have hb : ((s.owed_len > 0#usize) || (s.arp_due ≤ s.now) || (s.due ≤ s.now)) = true := by
        rcases hnow with h | h | h <;> simp [h]
      have hmax : core.num.U64.MAX.val = U64.max := by
        simp [core.num.U64.MAX, U64.max, U64.numBits]; rfl
      have hone : (1#u64 : U64).val = 1 := rfl
      have hpos : 1 ≤ U64.max := by simp [U64.max, U64.numBits]
      obtain ⟨m1, hm1, hm1v⟩ := Library.ok_of_spec
        (UScalar.sub_spec (x := core.num.U64.MAX) (y := 1#u64) (by rw [hmax, hone]; exact hpos))
      have hm1val : m1.val = U64.max - 1 := by rw [hm1v.1, hmax, hone]
      by_cases hlt : s.now < m1
      · have hltv : s.now.val < m1.val := hlt
        obtain ⟨w, hw, hwv⟩ := Library.ok_of_spec
          (UScalar.add_spec (x := s.now) (y := 1#u64) (by rw [hone]; scalar_tac))
        refine ⟨w, ?_, .next hup hnow (by rw [hwv, hone]; omega)⟩
        simp only [hup, hb, ↓reduceIte, hm1, Std.bind_ok, hlt, hw]
      · have hltv : ¬ s.now.val < m1.val := hlt
        refine ⟨m1, ?_, .next hup hnow (by omega)⟩
        simp only [hup, hb, ↓reduceIte, hm1, Std.bind_ok, hlt]
    · have hb : ((s.owed_len > 0#usize) || (s.arp_due ≤ s.now) || (s.due ≤ s.now)) = false := by
        simp only [owedNow, not_or] at hnow
        simp [hnow.1, hnow.2.1, hnow.2.2]
      refine ⟨_, ?_, .timer hup hnow⟩
      simp only [hup, hb, Bool.false_eq_true, ↓reduceIte]
      split <;> rfl

end LinkEffect
