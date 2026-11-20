module
public import FictionetCore
public import Stack
@[expose] public section

/-! A source read in place. `front` shows the next item where it sits and
`discard` drops it. A source is `InPlace` when, from every state, `front`
shows the very item `next` would give and `discard` ends at the very state
`next` ends at. One machine of a stack is in place when the machine is and
the adapter reads in place what it converts, and a `Stack` is in place when
the machine that gives the output is. So the law holds for a stack of any
depth by the same two theorems. -/

open Aeneas Aeneas.Std Result
open fictionet_core

namespace Machines

/-- From every state, `front` then `discard` is `next`. -/
def InPlace {S T : Type} (src : Source S T) : Prop :=
  ∀ s, ∃ o s', src.front s = ok o ∧ src.discard s = ok s' ∧ src.next s = ok (o, s')

/-- A source that is in place meets the `front` law of `SourceRefines`,
under any relation. -/
theorem InPlace.front {S B T : Type} {src : Source S T} (h : InPlace src) (R : S → B → Prop) :
    ∀ s b, R s b → ∃ o s',
      src.front s = ok o ∧ src.discard s = ok s' ∧ src.next s = ok (o, s') :=
  fun s _ _ => h s

section Side

variable {M Ad X X' Y' Y : Type} {ad : stack.Adapter Ad X X' Y' Y}

/-- One machine of a stack, read from above: in place when the machine is
and the adapter's `up_ref` shows what its `up` makes. -/
theorem InPlace.side_up {src : Source M (stack.Up X)} {f : X → X'} (h : InPlace src)
    (hu : ∀ x, ad.up x = ok (f x)) (hr : ∀ x, ad.up_ref x = ok (f x)) :
    InPlace (stack.Side.Insts.Fictionet_coreSourceUp ad src) := by
  intro s
  obtain ⟨o, m', ef, ed, en⟩ := h s.machine
  cases o with
  | none =>
    exact ⟨none, { s with machine := m' },
      by simp [stack.Side.Insts.Fictionet_coreSourceUp.front, ef],
      by simp [stack.Side.Insts.Fictionet_coreSourceUp.discard, ed],
      by simp [stack.Side.Insts.Fictionet_coreSourceUp.next, en]⟩
  | some x =>
    exact ⟨some (f x), { s with machine := m' },
      by simp [stack.Side.Insts.Fictionet_coreSourceUp.front, ef, hr x],
      by simp [stack.Side.Insts.Fictionet_coreSourceUp.discard, ed],
      by simp [stack.Side.Insts.Fictionet_coreSourceUp.next, en, hu x,
        stack.SourceSideUp.next.closure.Insts.CoreOpsFunctionFnOnceTupleUpUp.call_once]⟩

/-- The same read from below, through `down` and `down_ref`. -/
theorem InPlace.side_down {src : Source M (stack.Down Y')} {g : Y' → Y} (h : InPlace src)
    (hd : ∀ y, ad.down y = ok (g y)) (hr : ∀ y, ad.down_ref y = ok (g y)) :
    InPlace (stack.Side.Insts.Fictionet_coreSourceDown ad src) := by
  intro s
  obtain ⟨o, m', ef, ed, en⟩ := h s.machine
  cases o with
  | none =>
    exact ⟨none, { s with machine := m' },
      by simp [stack.Side.Insts.Fictionet_coreSourceDown.front, ef],
      by simp [stack.Side.Insts.Fictionet_coreSourceDown.discard, ed],
      by simp [stack.Side.Insts.Fictionet_coreSourceDown.next, en]⟩
  | some y =>
    exact ⟨some (g y), { s with machine := m' },
      by simp [stack.Side.Insts.Fictionet_coreSourceDown.front, ef, hr y],
      by simp [stack.Side.Insts.Fictionet_coreSourceDown.discard, ed],
      by simp [stack.Side.Insts.Fictionet_coreSourceDown.next, en, hd y,
        stack.SourceSideDown.next.closure.Insts.CoreOpsFunctionFnOnceTupleDownDown.call_once]⟩

end Side

/-- A stack's upward output is in place when its upper machine's is. -/
theorem InPlace.stack_up {O L U A : Type} {src : Source U (stack.Up O)} (h : InPlace src) :
    InPlace (stack.Stack.Insts.Fictionet_coreSourceUp L A src) := by
  intro s
  obtain ⟨o, m', ef, ed, en⟩ := h s.upper.machine
  exact ⟨o, { s with upper := { s.upper with machine := m' } },
    by simp [stack.Stack.Insts.Fictionet_coreSourceUp.front, ef],
    by simp [stack.Stack.Insts.Fictionet_coreSourceUp.discard, ed],
    by simp [stack.Stack.Insts.Fictionet_coreSourceUp.next, en]⟩

/-- A stack's downward output is in place when its lower machine's is. -/
theorem InPlace.stack_down {O L U A : Type} {src : Source L (stack.Down O)} (h : InPlace src) :
    InPlace (stack.Stack.Insts.Fictionet_coreSourceDown U A src) := by
  intro s
  obtain ⟨o, m', ef, ed, en⟩ := h s.lower.machine
  exact ⟨o, { s with lower := { s.lower with machine := m' } },
    by simp [stack.Stack.Insts.Fictionet_coreSourceDown.front, ef],
    by simp [stack.Stack.Insts.Fictionet_coreSourceDown.discard, ed],
    by simp [stack.Stack.Insts.Fictionet_coreSourceDown.next, en]⟩

#print axioms InPlace.side_up
#print axioms InPlace.side_down
#print axioms InPlace.stack_up
#print axioms InPlace.stack_down

end Machines
