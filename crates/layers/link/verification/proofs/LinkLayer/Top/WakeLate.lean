import LinkLayer.Top.Ahead
import LinkLayer.Top.Form.Ethernet.Clock

/-! # Link asks to be woken for what is late

When a deadline of Neighbor Discovery is overdue at `t + 1`, however long ago it passed, the link asks to be woken
at `t` or before (`LinkConfigRel.wake_late`), also while its own clock is behind its log (`LinkClockRel.wake_late`).
`t` may be before the link's clock.

There is one exception. While the device has put off a frame at the link's own time, the link asks for the next
millisecond, since it offers that frame again only then (`LinkClockRel.wake_late_or_put_off`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerProgress

set_option autoImplicit false

namespace LinkLayerForm

variable {lm : _root_.Link.Calls.LinkMemory}

/-- The link always says when to wake it. -/
theorem wake_returns (s : lm.State) : ∃ w, lm.layer.wake s = ok w :=
  (LinkEffect.wake_effect lm.mem s).imp fun _ => And.left

variable {c₀ : _root_.Link.Calls.Config} {s : lm.State} {clock : U64} {l : List LinkConfigEv} {h : LinkCrossed}

/-- What is late, the link asks to be woken for at `t` or before, or the device put a frame off at the link's time. -/
theorem LinkClockRel.wake_late_or_put_off (rel : LinkClockRel c₀ s clock l h) (none_ : NoAnycast l) :
    ∃ w, lm.layer.wake s = ok w ∧ ∀ t, ¬ Ahead c₀ l (t + 1) → w.val ≠ U64.max ∧
      (w.val ≤ t ∨ LinkEffect.deferredAt s.deferred s.now = true ∧ t ≤ s.now.val ∧ w.val ≤ s.now.val + 1) := by
  obtain ⟨cs, body⟩ := rel
  obtain ⟨w, run, read⟩ := LinkEffect.wake_effect lm.mem s
  refine ⟨w, run, fun t late => ?_⟩
  have plain : (LinkEffect.plainWake s).val ≠ U64.max ∧ (LinkEffect.plainWake s).val ≤ t := by
    by_contra after
    exact late (ahead_of body.at_target.runs (wake_before_timers body.at_target.inv (w := LinkEffect.plainWake s) rfl
      (Nat.succ_pos t) (by omega)).2 (no_answer_of_no_anycast (none_.own body.at_target.runs)))
  have big : 1 < U64.max := by simp [U64.max, U64.numBits]
  cases read with
  | plain _ => exact ⟨plain.1, .inl plain.2⟩
  | held put run =>
    cases run with
    | up _ => exact ⟨by change 0 ≠ U64.max; omega, .inl (Nat.zero_le _)⟩
    | next _ _ value =>
      refine ⟨by omega, ?_⟩
      by_cases before : t ≤ s.now.val
      · exact .inr ⟨put, before, by omega⟩
      · exact .inl (by omega)
    | timer up owed =>
      have none_ : ¬ s.owed_len > 0#usize := fun some_ => owed (.inl some_)
      have same : (if s.arp_due < s.due then s.arp_due else s.due) = LinkEffect.plainWake s := by
        simp [LinkEffect.plainWake, up, none_]
      rw [same]
      exact ⟨plain.1, .inl plain.2⟩

/-- What is late, the link asks to be woken for at `t` or before, also while its clock is behind its log. -/
theorem LinkClockRel.wake_late (rel : LinkClockRel c₀ s clock l h)
    (free : LinkEffect.deferredAt s.deferred s.now = false) (none_ : NoAnycast l) :
    ∃ w, lm.layer.wake s = ok w ∧ ∀ t, ¬ Ahead c₀ l (t + 1) → w.val ≠ U64.max ∧ w.val ≤ t := by
  obtain ⟨w, run, wakes⟩ := rel.wake_late_or_put_off none_
  refine ⟨w, run, fun t late => ⟨(wakes t late).1, (wakes t late).2.resolve_right ?_⟩⟩
  rw [free]
  exact fun put => nomatch put.1

/-- The same for a link whose clock is at its log. -/
theorem LinkConfigRel.wake_late (rel : LinkConfigRel c₀ s l h)
    (free : LinkEffect.deferredAt s.deferred s.now = false) (none_ : NoAnycast l) :
    ∃ w, lm.layer.wake s = ok w ∧ ∀ t, ¬ Ahead c₀ l (t + 1) → w.val ≠ U64.max ∧ w.val ≤ t :=
  (LinkClockRel.of_linkConfigRel rel).wake_late free none_

#print axioms LinkClockRel.wake_late_or_put_off
#print axioms LinkClockRel.wake_late
#print axioms LinkConfigRel.wake_late

end LinkLayerForm
