module

public import WireProofs.Lemmas.Model

@[expose] public section

/-! # The network's small functions

One theorem per translated function, for every input: `later`,
`Counts::count`, the heap order `Due::before`, `first_due` and
`Network::schedule`. `schedule` is stated on the machine alone: it adds one
row to one link's heap, sets that link's key in `firsts` to the heap's first
due time, and touches nothing else.
-/

open Aeneas Aeneas.Std Result ControlFlow WP
open fictionet_core NetBasic NetSetup NetHeap NetRanked NetModel

namespace NetBasics

/-- `u128::from` on a `u64` is the zero-extending cast `as u128`. -/
theorem from_u64 (x : U64) : core.convert.num.FromU128U64.from x = UScalar.cast .U128 x := rfl

/-- `step` through `u128::from` on a `u64`: it is the cast `as u128`. -/
@[step]
theorem from_u64_spec (x : U64) :
    lift (core.convert.num.FromU128U64.from x) ⦃ r => r = UScalar.cast .U128 x ⦄ := by
  simp only [lift, spec_ok, from_u64]

/-- `later` is the later of a due time and the clock. -/
theorem later_spec (due : U128) (now : Time) :
    fictionet_network.later due now ⦃ r => r.val = max due.val (tval now) ⦄ := by
  unfold fictionet_network.later
  step as ⟨now1, h1⟩
  have hc : now1.val = tval now := by
    rw [h1]; unfold tval; scalar_tac
  split
  · rename_i h
    simp only [spec_ok]
    have : due.val < now1.val := by scalar_tac
    omega
  · rename_i h
    simp only [spec_ok]
    have : ¬ due.val < now1.val := by scalar_tac
    omega

/-- `at` sets the port the machine works at and nothing else; handing the
machine back changes nothing. -/
theorem at_spec (m : Net) (port : Usize) :
    fictionet_network.Network.impl.at mem m port ⦃ r =>
      r.1 = { m with «at» := port } ∧ ∀ n, r.2 n = n ⦄ := by
  unfold fictionet_network.Network.impl.at
  simp

/-- `count` adds one to the reason's count. -/
theorem count_spec (c : fictionet_network.Counts) (reason : fictionet_network.Reason)
    (room : (countsOf c).total < U64.max) :
    fictionet_network.Counts.count c reason ⦃ r =>
      countsOf r = (countsOf c).add (reasonOf reason) ⦄ := by
  unfold fictionet_network.Counts.count
  simp only [countsOf, NetworkSpec.Counts.total] at room
  cases reason <;> simp only <;> step as ⟨i, hi⟩ <;>
    simp [countsOf, reasonOf, NetworkSpec.Counts.add, hi]

theorem due_pure : PureB (fictionet_network.Due.Insts.Fictionet_networkHeapBefore Packet) dueLt := by
  intro a b
  simp only [fictionet_network.Due.Insts.Fictionet_networkHeapBefore.before, dueLt,
    UScalar.lt_equiv]
  by_cases h1 : a.deadline.val < b.deadline.val
  · simp [h1]
  · by_cases h2 : b.deadline.val < a.deadline.val
    · have h3 : a.deadline.val ≠ b.deadline.val := by omega
      simp [h1, h2, h3]
    · have h3 : a.deadline.val = b.deadline.val := by omega
      simp [h3]

theorem due_order : Order dueLt := by
  refine ⟨fun a => by simp [dueLt], fun a b c h1 h2 => ?_, fun a b c h1 h2 => ?_⟩ <;>
    simp only [dueLt, decide_eq_true_eq, decide_eq_false_iff_not] at * <;> omega

/-- `first_due` reads the due time of the first row of a link with rows. -/
theorem first_due_spec (rows : Rows) (h : 0 < rows.val.length) :
    fictionet_network.first_due rows ⦃ r =>
      r = (get rows.val 0).map (fun d => d.deadline) ⦄ := by
  unfold fictionet_network.first_due
  step as ⟨o, ho⟩
  rw [get_eq _ _ h, ← ho]
  cases o <;> simp

/-- `schedule` puts a row into the heap of the link to `target` and sets the
link's key in `firsts` to its first due time. Nothing else changes. -/
theorem schedule_spec (m : Net) (target : Usize) (row : fictionet_network.Due Packet) (n : Nat)
    (ht : target.val < m.lanes.val.length) (hn : target.val < n)
    (heap : Heap dueLt (m.lanes.val[target.val]).rows.val (m.lanes.val[target.val]).scheduled.val)
    (room : (m.lanes.val[target.val]).scheduled.val < (m.lanes.val[target.val]).rows.val.length)
    (firsts : RInv u128Lt m.firsts n) :
    fictionet_network.Network.schedule mem m target row ⦃ m' =>
      ∃ l' : Lane,
        m'.lanes.val = m.lanes.val.set target.val l' ∧
        l'.scheduled.val = (m.lanes.val[target.val]).scheduled.val + 1 ∧
        l'.rows.val.length = (m.lanes.val[target.val]).rows.val.length ∧
        Heap dueLt l'.rows.val l'.scheduled.val ∧
        (contents l'.rows.val l'.scheduled.val).Perm
          (contents (m.lanes.val[target.val]).rows.val (m.lanes.val[target.val]).scheduled.val ++
            [row]) ∧
        RInv u128Lt m'.firsts n ∧
        (∀ j, keyOf m'.firsts j =
          if j = target.val then (get l'.rows.val 0).map (fun d => d.deadline)
          else keyOf m.firsts j) ∧
        m'.config = m.config ∧ m'.«at» = m.«at» ∧ m'.now = m.now ∧ m'.held = m.held ∧
        m'.taken = m.taken ∧ m'.delivered = m.delivered ∧ m'.drops = m.drops ⦄ := by
  unfold fictionet_network.Network.schedule
  simp only [mem, asMut_ok, bind_ok, uncurry_apply_pair]
  step as ⟨lane, back, hlane, hback⟩
  subst hlane hback
  have hsched : (m.lanes.val[target.val]).scheduled.val < Usize.max := by
    have := (m.lanes.val[target.val]).rows.property; omega
  step with push_spec (fictionet_network.Due.Insts.Fictionet_networkHeapBefore Packet) dueLt
    due_order due_pure _ _ row heap room as ⟨v, hheap, hperm, hlen⟩
  have hv0 : 0 < v.val.length := by have := hheap.le; omega
  step with first_due_spec v hv0 as ⟨o, ho⟩
  step as ⟨i, hi⟩
  obtain ⟨first, hfirst⟩ := some_of_full hheap.full (Nat.succ_pos _)
  rw [hfirst] at ho
  subst ho
  simp only [Option.map_some]
  step with set_spec m.firsts n firsts target first.deadline hn as ⟨r, hr, hkeys⟩
  refine ⟨{ rows := v, scheduled := i }, by simp, hi, hlen, by rw [hi]; exact hheap,
    by rw [hi]; exact hperm, hr, fun j => ?_⟩
  rw [hkeys j, hfirst]; rfl

#print axioms later_spec
#print axioms at_spec
#print axioms count_spec
#print axioms due_pure
#print axioms due_order
#print axioms first_due_spec
#print axioms schedule_spec

end NetBasics
