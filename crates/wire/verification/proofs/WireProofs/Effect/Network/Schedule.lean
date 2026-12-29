module

public import WireProofs.Effect.Network.Accessors
public import WireProofs.Effect.Heap.Ops
public import WireProofs.Inv.Net.Frame
import all FictionetWire.Groups.Network_schedule

@[expose] public section

/-! # Effect lemma for `Network::schedule`

`schedule_spec`: `Network::schedule` puts one row into one link's heap and
ranks the link by its first due time (`SchedulePost`).
-/

open Aeneas Aeneas.Std Result ControlFlow WP
open fictionet_core NetBasic NetSetup NetHeap NetRanked NetModel WireRecord WireInvNet

namespace NetBasics

theorem due_order : Order dueLt :=
  { irrefl := fun a => by simp [dueLt]
    trans := fun a b c h1 h2 => by
      simp only [dueLt, decide_eq_true_eq] at *
      omega
    ntrans := fun a b c h1 h2 => by
      simp only [dueLt, decide_eq_false_iff_not] at *
      omega }

/-- Postcondition of `Network::schedule`: `link` is the link to `target` with
`row` in its heap, and it is ranked by its first due time. -/
structure SchedulePost (m : Net) (target : Usize) (row : fictionet_wire.Due Packet)
    (ht : target.val < m.links.val.length) (m' : Net) (link : Link) : Prop where
  same : NetSameExcept [.links, .ranked] m m'
  relinked : Relinked m target link m'
  sched_eq : link.scheduled.val = m.links.val[target.val].scheduled.val + 1
  heap : Heap dueLt link.rows.val link.scheduled.val
  perm : (contents link.rows.val link.scheduled.val).Perm
    (contents m.links.val[target.val].rows.val m.links.val[target.val].scheduled.val ++ [row])

/-- `schedule` puts a row into the heap of the link to `target` and ranks the
link by its first due time. Nothing else changes. -/
theorem schedule_spec (m : Net) (target : Usize) (row : fictionet_wire.Due Packet)
    (ht : target.val < m.links.val.length)
    (heap : Heap dueLt m.links.val[target.val].rows.val m.links.val[target.val].scheduled.val)
    (room : m.links.val[target.val].scheduled.val < m.links.val[target.val].rows.val.length)
    (ranking : RInv u128Lt (ranksOf m.links.val) m.ranked.val) :
    fictionet_wire.Network.schedule mem m target row ⦃ m' =>
      ∃ link, SchedulePost m target row ht m' link ⦄ := by
  unfold fictionet_wire.Network.schedule
  simp only [mem, asMut_ok, bind_ok, uncurry_apply_pair]
  rw [index_mut_eq m.links target ht]
  simp only [bind_ok, uncurry_apply_pair]
  have hsched : m.links.val[target.val].scheduled.val < Usize.max := by
    have := m.links.val[target.val].rows.property; omega
  step with push_spec (fictionet_wire.Due.Insts.Fictionet_wireHeapBefore Packet) dueLt
    due_order due_pure _ _ row heap room as ⟨rows, hheap, hperm, hlen⟩
  step with first_due_spec rows (by have := hheap.le; omega) as ⟨o, ho⟩
  step as ⟨i, hi⟩
  obtain ⟨first, hfirst⟩ := some_of_full hheap.full (Nat.succ_pos _)
  rw [hfirst] at ho
  subst ho
  simp only [Option.map_some]
  let link : Link := { m.links.val[target.val] with rows := rows, scheduled := i }
  step with set_spec (m.links.set target link) m.ranked target first.deadline
    (by rw [Slice.set_val_eq, ranksOf_keep _ _ ht link rfl]; exact ranking)
    (by simpa using ht) as ⟨ranked, links, hr⟩
  refine ⟨link, ?_⟩
  exact
    { same := by intro p hp; cases p <;> simp_all [NetPart.Same]
      relinked :=
        { port_lt := ht
          rank_eq := rfl
          fixed_eq := by simp only [fixedLink, link, hlen]
          ranking := by rw [show firstOf link = some first.deadline by simp [firstOf, link, hfirst]]; exact hr }
      sched_eq := hi
      heap := by simp only [link, hi]; exact hheap
      perm := by simp only [link, hi]; exact hperm }

end NetBasics
