import StackProofs.Acceptance.OnMemory
import Library
import StackProofs.Top.Glue.PollReceivePrepBootstrap
import FictionetStack.Groups.next_config_gen
import FictionetStack.Groups.Stack_copied

/-! # The count of copies in `config_gen`

`Stack::copied` counts its copies in `config_gen`. Each copy changes the count,
and a count is never `0` and never has `AUX_GEN_BIT`, so a socket set that has
taken no copy always takes one. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}

/-- A count `Stack::copied` writes: not the `0` of a new socket set, and without
the bit a socket set keeps for itself. -/
def StackConfigGenMarked (g : U64) : Prop :=
  g ≠ 0#u64 ∧ facade.has_aux_flag g = ok false

private theorem add_one_masked_ne (g : U64) :
    core.num.U64.wrapping_add g 1#u64 &&& ~~~9223372036854775808#u64 ≠ g := by
  intro same
  have low := congrArg (fun v : U64 => v.bv.getLsbD 0) same
  change ((core.num.U64.wrapping_add g 1#u64).bv &&& ~~~9223372036854775808#64).getLsbD 0 = g.bv.getLsbD 0 at low
  have mask : (~~~9223372036854775808#64).getLsbD 0 = true := by decide
  rw [core.num.U64.wrapping_add_bv_eq, BitVec.getLsbD_and, mask, Bool.and_true, ← BitVec.testBit_toNat,
    ← BitVec.testBit_toNat, BitVec.toNat_add, Nat.testBit_zero, Nat.testBit_zero] at low
  have one : (1#u64 : U64).bv.toNat = 1 := rfl
  rw [one, decide_eq_decide] at low
  omega

/-- The next count is marked and differs from the last one, whatever that was. -/
theorem next_config_gen_spec (g : U64) :
    ∃ g', next_config_gen g = ok g' ∧ StackConfigGenMarked g' ∧ g' ≠ g := by
  unfold next_config_gen
  simp only [lift, aux_gen_bit_ok, Std.bind_ok]
  split
  · rename_i zero
    refine ⟨1#u64, rfl, ⟨by decide, ?_⟩, ?_⟩
    · unfold facade.has_aux_flag
      simp only [aux_gen_bit_ok, Std.bind_ok, lift, ok.injEq]
      decide
    · rintro rfl
      exact absurd zero (by decide)
  · rename_i nonzero
    exact ⟨_, rfl, ⟨nonzero, has_aux_flag_mask_aux _⟩, add_one_masked_ne g⟩

/-- A copy counts once. -/
theorem stack_copied_counts {st st' : stackOn! lm im} (hCopied : Stack.copied lm.mem im.mem st = ok st') :
    next_config_gen st.config_gen = ok st'.config_gen := by
  unfold Stack.copied at hCopied
  iterate 7 obtain ⟨_, _, hCopied⟩ := Library.bind_ok_inv hCopied
  obtain ⟨_, counted, hCopied⟩ := Library.bind_ok_inv hCopied
  rw [counted, ← Library.ok_inj hCopied]

/-- Every copy changes `config_gen`. -/
theorem stack_copied_config_gen_changes {u u' : stackOn! lm im} (copied : Stack.copied lm.mem im.mem u = ok u') :
    u'.config_gen ≠ u.config_gen := by
  obtain ⟨_, run, _, changed⟩ := next_config_gen_spec u.config_gen
  rwa [← Library.ok_inj (run.symm.trans (stack_copied_counts copied))]

/-- `Stack.copied` leaves a marked count. -/
theorem stack_copied_config_gen_marked {st st' : stackOn! lm im}
    (hCopied : Stack.copied lm.mem im.mem st = ok st') : StackConfigGenMarked st'.config_gen := by
  obtain ⟨_, run, marked, _⟩ := next_config_gen_spec st.config_gen
  rwa [← Library.ok_inj (run.symm.trans (stack_copied_counts hCopied))]

/-- A socket set that has taken no copy, with `AUX_GEN_BIT` or without, takes one
from every stack. -/
theorem cold_config_gen_needs_sync {ssGen stackGen : U64}
    (hCold : ssGen &&& ~~~9223372036854775808#u64 = 0#u64) (hStack : StackConfigGenMarked stackGen) :
    ssGen ≠ stackGen ∧
    (ssGen != stackGen) = true ∧
    facade.needs_config_sync ssGen stackGen = ok true := by
  have hNe : ssGen ≠ stackGen := by
    rintro rfl
    exact hStack.1 ((mask_aux_eq_of_has_aux_false hStack.2).symm.trans hCold)
  refine ⟨hNe, bne_iff_ne.mpr hNe, ?_⟩
  unfold facade.needs_config_sync
  simp only [aux_gen_bit_ok, Std.bind_ok, lift, ok.injEq, hCold]
  exact bne_iff_ne.mpr (Ne.symm hStack.1)

/-- `facade.aux_gen_set` keeps the count. -/
theorem aux_gen_set_keeps_count {g g' : U64} {active : Bool}
    (hSet : facade.aux_gen_set g active = ok g') :
    g' &&& ~~~9223372036854775808#u64 = g &&& ~~~9223372036854775808#u64 := by
  have read := needs_config_sync_aux_gen_set g (g &&& ~~~9223372036854775808#u64) active hSet
  unfold facade.needs_config_sync at read
  simpa only [aux_gen_bit_ok, Std.bind_ok, lift, ok.injEq, bne_self_eq_false, bne_eq_false_iff_eq] using read

/-- A socket set in step stays so while its count stays. -/
theorem needs_config_sync_of_count {before after stackGen : U64} (inStep : facade.needs_config_sync before stackGen = ok false)
    (count : after &&& ~~~9223372036854775808#u64 = before &&& ~~~9223372036854775808#u64) :
    facade.needs_config_sync after stackGen = ok false := by
  unfold facade.needs_config_sync at inStep ⊢
  simp only [aux_gen_bit_ok, Std.bind_ok, lift] at inStep ⊢
  rwa [count]

/-- Clearing the flag of a marked count changes nothing. -/
theorem aux_gen_set_marked {g : U64} (marked : StackConfigGenMarked g) :
    facade.aux_gen_set g false = ok g := by
  unfold facade.aux_gen_set
  simp only [Bool.false_eq_true, ↓reduceIte, aux_gen_bit_ok, Std.bind_ok, lift,
    mask_aux_eq_of_has_aux_false marked.2]

/-- A socket set in step with one count is out of step with every other. -/
theorem needs_config_sync_of_changed {ssGen before after : U64}
    (inStep : facade.needs_config_sync ssGen before = ok false) (changed : after ≠ before) :
    facade.needs_config_sync ssGen after = ok true := by
  unfold facade.needs_config_sync at inStep ⊢
  simp only [aux_gen_bit_ok, Std.bind_ok, lift, ok.injEq, bne_eq_false_iff_eq] at inStep ⊢
  rw [inStep]
  exact bne_iff_ne.mpr (Ne.symm changed)

#print axioms next_config_gen_spec
#print axioms stack_copied_config_gen_changes
#print axioms stack_copied_config_gen_marked
#print axioms cold_config_gen_needs_sync
#print axioms aux_gen_set_keeps_count
#print axioms needs_config_sync_of_changed

end StackGlue.Poll
