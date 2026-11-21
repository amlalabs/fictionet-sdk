module

public import NetModel

@[expose] public section

/-! # The network's small functions

One theorem per translated function, for every input: `later`, `sooner`,
`Counts::count`, the two heap orders (`Due::before`, `Head::before`) and
`Network::schedule`. `schedule` is stated on the machine alone: it adds one
row to one link's heap, sets that link's key in `firsts` to the heap's first
due time, and touches nothing else.
-/

open Aeneas Aeneas.Std Result ControlFlow WP
open fictionet_core NetBasic NetSetup NetTimeline NetHeap NetRanked NetModel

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

/-- `sooner` is the earlier of two times, `none` being never. -/
theorem sooner_spec (best : Option U128) (at' : U128) :
    fictionet_network.sooner best at' ⦃ r => r.map (·.val) =
      some (match best with | none => at'.val | some b => min b.val at'.val) ⦄ := by
  unfold fictionet_network.sooner
  cases best with
  | none => simp
  | some b =>
    simp only
    split
    · rename_i h
      have : b.val ≤ at'.val := by scalar_tac
      simp [Nat.min_eq_left this]
    · rename_i h
      have : at'.val ≤ b.val := by scalar_tac
      simp [Nat.min_eq_right this]

/-- `at` sets the port the machine works at and nothing else; handing the
machine back changes nothing. -/
theorem at_spec {P : Type} (m : fictionet_network.Network P) (port : Usize) :
    fictionet_network.Network.impl.at m port ⦃ r => r.1 = { m with «at» := port } ∧ ∀ n, r.2 n = n ⦄ := by
  unfold fictionet_network.Network.impl.at
  simp

/-- `count` adds one to the reason's count. -/
theorem count_spec (c : fictionet_network.Counts) (reason : fictionet_network.Reason)
    (room : (countsOf c).total < U64.max) :
    fictionet_network.Counts.count c reason ⦃ r => countsOf r = (countsOf c).add (reasonOf reason) ⦄ := by
  unfold fictionet_network.Counts.count
  simp only [countsOf, NetworkSpec.Counts.total] at room
  cases reason <;> simp only <;> step as ⟨i, hi⟩ <;>
    simp [countsOf, reasonOf, NetworkSpec.Counts.add, hi]

theorem due_pure : PureB (fictionet_network.Due.Insts.Fictionet_networkHeapBefore Packet) dueLt := by
  intro a b
  simp only [fictionet_network.Due.Insts.Fictionet_networkHeapBefore.before, dueLt, UScalar.lt_equiv]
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

theorem head_pure : PureB fictionet_network.Head.Insts.Fictionet_networkHeapBefore headLt := by
  intro a b
  simp [fictionet_network.Head.Insts.Fictionet_networkHeapBefore.before, headLt]

theorem head_order : Order headLt := by
  refine ⟨fun a => by simp [headLt], fun a b c h1 h2 => ?_, fun a b c h1 h2 => ?_⟩ <;>
    simp only [headLt, decide_eq_true_eq, decide_eq_false_iff_not] at * <;> omega

/-- `schedule` puts a row into the heap of the link to `target` and sets the
link's key in `firsts` to its first due time. Nothing else changes. -/
theorem schedule_spec (m : fictionet_network.Network Packet) (target : Usize) (row : fictionet_network.Due Packet) (n : Nat)
    (ht : target.val < m.lanes.val.length) (hn : target.val < n)
    (heap : Heap dueLt (m.lanes.val[target.val]).rows.val (m.lanes.val[target.val]).scheduled.val)
    (room : (m.lanes.val[target.val]).scheduled.val < Usize.max)
    (firsts : RInv u128Lt m.firsts n) :
    fictionet_network.Network.schedule m target row ⦃ m' =>
      ∃ l' : fictionet_network.Lane Packet,
        m'.lanes.val = m.lanes.val.set target.val l' ∧
        l'.held = (m.lanes.val[target.val]).held ∧
        l'.scheduled.val = (m.lanes.val[target.val]).scheduled.val + 1 ∧
        l'.rows.val.length = max (m.lanes.val[target.val]).rows.val.length
          ((m.lanes.val[target.val]).scheduled.val + 1) ∧
        Heap dueLt l'.rows.val l'.scheduled.val ∧
        (contents l'.rows.val l'.scheduled.val).Perm
          (contents (m.lanes.val[target.val]).rows.val (m.lanes.val[target.val]).scheduled.val ++ [row]) ∧
        RInv u128Lt m'.firsts n ∧
        (∀ j, keyOf m'.firsts j =
          if j = target.val then (get l'.rows.val 0).map (fun d => d.deadline) else keyOf m.firsts j) ∧
        m'.config = m.config ∧ m'.holds = m.holds ∧ m'.edges = m.edges ∧
        m'.drops_due = m.drops_due ∧ m'.dropping = m.dropping ∧ m'.«at» = m.«at» ∧
        m'.now = m.now ∧ m'.held = m.held ∧ m'.taken = m.taken ∧
        m'.delivered = m.delivered ∧ m'.drops = m.drops ⦄ := by
  unfold fictionet_network.Network.schedule
  step as ⟨lane, back, hlane, hback⟩
  subst hlane
  step with push_spec (fictionet_network.Due.Insts.Fictionet_networkHeapBefore Packet) dueLt due_order due_pure _ _ row
    heap room as ⟨v, hheap, hperm, hlen⟩
  step as ⟨i, hi⟩
  have hv0 : 0 < v.val.length := by have := hheap.le; omega
  step as ⟨o, ho⟩
  obtain ⟨first, hfirst⟩ := some_of_full hheap.full (Nat.succ_pos _)
  have hget : get v.val 0 = v.val[0] := get_eq _ _ hv0
  have ho' : o = some first := by rw [ho, ← hfirst, hget]
  subst ho'
  simp only
  step with set_spec core.marker.CopyU128 fictionet_network.U128.Insts.Fictionet_networkHeapBefore u128Lt u128_order
    u128_pure m.firsts n firsts target first.deadline hn as ⟨r, hr, hkeys⟩
  subst hback
  refine ⟨{ rows := v, scheduled := i, held := _ }, ?_, rfl, hi, hlen, ?_, ?_, hr, ?_⟩
  · simp
  · simp only; rw [hi]; exact hheap
  · simp only; rw [hi]; exact hperm
  · intro j; rw [hkeys j, hfirst]; rfl

#print axioms later_spec
#print axioms sooner_spec
#print axioms at_spec
#print axioms count_spec
#print axioms due_pure
#print axioms due_order
#print axioms head_pure
#print axioms head_order
#print axioms schedule_spec

end NetBasics
