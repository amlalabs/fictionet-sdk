import LinkLayer.Effect.Wake

/-! # Link's wake against its clock and its timers

`wake_behind`: Link's clock moves at a call of Link's, so its wake may be read while the clock is
behind the time `t` the caller is at. It is then no later than the wake read with the clock at
`t`, or no later than `t` itself.

`wake_later`: with nothing owed and no timer at 0, the wake is not 0.

`wake_never`: with nothing owed and both timers off, there is no wake. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkLayerTop

variable {M A N O N6 R6 D6 Ow OU : Type _}

private theorem behind {s : Link M A N O N6 R6 D6 Ow OU} {t w w' : U64} (before : s.now.val < t.val)
    (old : LinkEffect.WakeRun s w) (new : LinkEffect.WakeRun { s with now := t } w') :
    w.val ≤ w'.val ∨ w.val ≤ t.val := by
  have plain : (LinkEffect.plainWake s).val ≤ w'.val ∨ (LinkEffect.plainWake s).val ≤ t.val := by
    cases new with
    | plain _ => exact .inl (Nat.le_refl _)
    | held _ run =>
      cases run with
      | up some_ =>
        right
        have some_ : s.owed_up_len > 0#usize := some_
        simp [LinkEffect.plainWake, some_]
      | next _ owed _ =>
        right
        have owed : s.owed_len > 0#usize ∨ s.arp_due ≤ t ∨ s.due ≤ t := owed
        unfold LinkEffect.plainWake
        split
        · simp
        · rename_i none_
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at none_
          split <;> rcases owed with h | h | h <;> first | exact absurd h none_.1 | scalar_tac
      | timer up owed =>
        left
        have up : ¬ s.owed_up_len > 0#usize := up
        have owed : ¬ s.owed_len > 0#usize := fun h => owed (.inl h)
        simp [LinkEffect.plainWake, up, owed]
  cases old with
  | plain _ => exact plain
  | held _ run =>
    cases run with
    | up _ => exact .inr (Nat.zero_le _)
    | next _ _ value => right; omega
    | timer up owed =>
      have none_ : ¬ s.owed_len > 0#usize := fun h => owed (.inl h)
      simpa [LinkEffect.plainWake, up, none_] using plain

/-- The wake at the link's own clock against the wake with the clock moved on to `t`. -/
theorem wake_behind (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (s : Link M A N O N6 R6 D6 Ow OU) {t : U64}
    (before : s.now.val < t.val) :
    ∃ w w', Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake mem s = ok w ∧
      Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake mem { s with now := t } = ok w' ∧
      (w.val ≤ w'.val ∨ w.val ≤ t.val) := by
  obtain ⟨w, run, old⟩ := LinkEffect.wake_effect mem s
  obtain ⟨w', run', new⟩ := LinkEffect.wake_effect mem { s with now := t }
  exact ⟨w, w', run, run', behind before old new⟩

/-- Nothing owed and both timers after 0: the wake is after 0. -/
theorem wake_later (mem : memory.Memory M A N O N6 R6 D6 Ow OU) {s : Link M A N O N6 R6 D6 Ow OU}
    (owed : s.owed_len = 0#usize) (up : s.owed_up_len = 0#usize) (due : 0 < s.due.val) (arp : 0 < s.arp_due.val) :
    ∃ w, Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake mem s = ok w ∧ 0 < w.val := by
  obtain ⟨w, run, read⟩ := LinkEffect.wake_effect mem s
  refine ⟨w, run, ?_⟩
  cases read with
  | plain _ => simp only [LinkEffect.plainWake, owed, up]; simp; split <;> assumption
  | held _ run =>
    cases run with
    | up some_ => rw [up] at some_; simp at some_
    | next _ _ value =>
      have : 1 < U64.max := by simp [U64.max, U64.numBits]
      omega
    | timer _ _ => split <;> assumption

/-- Nothing owed and no timer runs. -/
theorem wake_never (mem : memory.Memory M A N O N6 R6 D6 Ow OU) {s : Link M A N O N6 R6 D6 Ow OU}
    (owed : s.owed_len = 0#usize) (up : s.owed_up_len = 0#usize) (due : s.due = core.num.U64.MAX)
    (arp : s.arp_due = core.num.U64.MAX) (now : s.now < core.num.U64.MAX) :
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake mem s = ok core.num.U64.MAX := by
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake
  have later : ¬ core.num.U64.MAX ≤ s.now := not_le.mpr now
  simp only [owed, up, due, arp, gt_iff_lt, lt_irrefl, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    Std.bind_ok, later]

#print axioms wake_behind
#print axioms wake_later
#print axioms wake_never

end LinkLayerTop
