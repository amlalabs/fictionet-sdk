import Library
import FictionetLayerLink

/-! # `discovery::Link::give_up_place`, the one place proofs read it

`give_up_place` prepares to evict `evicted` for a new Neighbor Cache entry:
when `evicted` is still resolving (`Incomplete` and not `failed`), it queues
`OwedUp::Unreachable` within `up_capacity`; otherwise it succeeds without
changing the link. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

variable {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)

/-- The effect relation of `discovery::Link::give_up_place`. -/
inductive GiveUpPlaceRun (s : Link M A N O N6 R6 D6 Ow OU) (evicted : nd.Neighbour6) :
    Bool → Link M A N O N6 R6 D6 Ow OU → Prop
  | resolving {cap : Usize} {queued : Bool} {s' : Link M A N O N6 R6 D6 Ow OU}
      (incomplete : evicted.entry.reach = .Incomplete)
      (notFailed : evicted.failed = false)
      (capacity : Link.up_capacity mem s = ok cap)
      (queue : Link.queue_up mem s (.GivenUp evicted.address) cap = ok (queued, s')) :
      GiveUpPlaceRun s evicted queued s'
  | idle (notResolving : ¬ (evicted.entry.reach = .Incomplete ∧ evicted.failed = false)) :
      GiveUpPlaceRun s evicted true s

theorem give_up_place_effect (s : Link M A N O N6 R6 D6 Ow OU) (evicted : nd.Neighbour6)
    (okFlag : Bool) (s' : Link M A N O N6 R6 D6 Ow OU) :
    discovery.Link.give_up_place mem s evicted = ok (okFlag, s') ↔
      GiveUpPlaceRun mem s evicted okFlag s' := by
  constructor
  · intro h
    unfold discovery.Link.give_up_place at h
    cases hr : evicted.entry.reach with
    | Incomplete =>
      rw [hr] at h
      simp only [Std.bind_ok] at h
      cases hf : evicted.failed with
      | false =>
        rw [hf] at h
        simp only [Bool.true_and, Bool.false_eq_true, not_false_eq_true, decide_true,
          ↓reduceIte] at h
        obtain ⟨cap, hcap, hq⟩ := Library.bind_ok_inv h
        exact .resolving hr hf hcap hq
      | true =>
        rw [hf] at h
        simp only [Bool.true_and, not_true_eq_false, decide_false, Bool.false_eq_true,
          ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .idle (by simp [hf])
    | Reachable | Stale | Delay | Probe =>
      rw [hr] at h
      simp only [Std.bind_ok, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ok.injEq,
        Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .idle (by simp [hr])
  · intro h
    unfold discovery.Link.give_up_place
    cases h with
    | resolving incomplete notFailed capacity queue =>
      rw [incomplete, notFailed]
      simp only [Std.bind_ok, Bool.true_and, Bool.false_eq_true, not_false_eq_true, decide_true,
        ↓reduceIte, capacity, queue]
    | idle notResolving =>
      cases hr : evicted.entry.reach with
      | Incomplete =>
        have hf : evicted.failed = true := by
          cases hf' : evicted.failed
          · exact absurd ⟨hr, hf'⟩ notResolving
          · rfl
        rw [hf]
        simp
      | Reachable | Stale | Delay | Probe =>
        simp

/-- The effect relation of `discovery::Link::no_source_place`. -/
inductive NoSourcePlaceRun (s : Link M A N O N6 R6 D6 Ow OU) (evicted : nd.Neighbour6) :
    Bool → Link M A N O N6 R6 D6 Ow OU → Prop
  | resolving {cap : Usize} {queued : Bool} {s' : Link M A N O N6 R6 D6 Ow OU}
      (incomplete : evicted.entry.reach = .Incomplete)
      (notFailed : evicted.failed = false)
      (capacity : Link.up_capacity mem s = ok cap)
      (queue : Link.queue_up mem s (.NoSource evicted.address) cap = ok (queued, s')) :
      NoSourcePlaceRun s evicted queued s'
  | idle (notResolving : ¬ (evicted.entry.reach = .Incomplete ∧ evicted.failed = false)) :
      NoSourcePlaceRun s evicted true s

theorem no_source_place_effect (s : Link M A N O N6 R6 D6 Ow OU) (evicted : nd.Neighbour6)
    (okFlag : Bool) (s' : Link M A N O N6 R6 D6 Ow OU) :
    discovery.Link.no_source_place mem s evicted = ok (okFlag, s') ↔
      NoSourcePlaceRun mem s evicted okFlag s' := by
  constructor
  · intro h
    unfold discovery.Link.no_source_place at h
    cases hr : evicted.entry.reach with
    | Incomplete =>
      rw [hr] at h
      simp only [Std.bind_ok] at h
      cases hf : evicted.failed with
      | false =>
        rw [hf] at h
        simp only [Bool.true_and, Bool.false_eq_true, not_false_eq_true, decide_true,
          ↓reduceIte] at h
        obtain ⟨cap, hcap, hq⟩ := Library.bind_ok_inv h
        exact .resolving hr hf hcap hq
      | true =>
        rw [hf] at h
        simp only [Bool.true_and, not_true_eq_false, decide_false, Bool.false_eq_true,
          ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .idle (by simp [hf])
    | Reachable | Stale | Delay | Probe =>
      rw [hr] at h
      simp only [Std.bind_ok, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ok.injEq,
        Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .idle (by simp [hr])
  · intro h
    unfold discovery.Link.no_source_place
    cases h with
    | resolving incomplete notFailed capacity queue =>
      rw [incomplete, notFailed]
      simp only [Std.bind_ok, Bool.true_and, Bool.false_eq_true, not_false_eq_true, decide_true,
        ↓reduceIte, capacity, queue]
    | idle notResolving =>
      cases hr : evicted.entry.reach with
      | Incomplete =>
        have hf : evicted.failed = true := by
          cases hf' : evicted.failed
          · exact absurd ⟨hr, hf'⟩ notResolving
          · rfl
        rw [hf]
        simp
      | Reachable | Stale | Delay | Probe =>
        simp

end LinkEffect
