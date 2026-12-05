module

public import WireProofs.Effect.Network.Accessors
public import WireProofs.Effect.Heap.Ops
public import WireProofs.Effect.Ranked.Ops

@[expose] public section

/-! # Effect lemma for `Network::schedule`

`schedule_spec` states the effect of `Network::schedule` in `network/src/lib.rs`
using the named postcondition `SchedulePost`.
-/

open Aeneas Aeneas.Std Result ControlFlow WP
open fictionet_core NetBasic NetSetup NetHeap NetRanked NetModel

namespace NetBasics

theorem due_order : Order dueLt :=
  { irrefl := fun a => by simp [dueLt]
    trans := fun a b c h1 h2 => by
      simp only [dueLt, decide_eq_true_eq] at *
      omega
    ntrans := fun a b c h1 h2 => by
      simp only [dueLt, decide_eq_false_iff_not] at *
      omega }

/-- `schedule` puts a row into the heap of the link to `target` and sets the
link's key in `firsts` to its first due time. Nothing else changes. -/
theorem schedule_spec (m : Net) (target : Usize) (row : fictionet_network.Due Packet) (n : Nat)
    (ht : target.val < m.lanes.val.length) (hn : target.val < n)
    (heap : Heap dueLt (m.lanes.val[target.val]).rows.val (m.lanes.val[target.val]).scheduled.val)
    (room : (m.lanes.val[target.val]).scheduled.val < (m.lanes.val[target.val]).rows.val.length)
    (firsts : RInv u128Lt m.firsts n) :
    fictionet_network.Network.schedule mem m target row ⦃ m' =>
      ∃ lane, SchedulePost m target row n ht m' lane ⦄ := by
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
  refine ⟨{ m.lanes.val[target.val] with rows := v, scheduled := i }, ?_⟩
  exact
    { lanes_eq := by simp
      sched_eq := hi
      rows_len := hlen
      heap := by rw [hi]; exact hheap
      perm := by rw [hi]; exact hperm
      firsts := hr
      keys_eq := fun j => by rw [hkeys j, hfirst]; rfl
      config_eq := rfl
      at_eq := rfl
      now_eq := rfl
      held_eq := rfl
      taken_eq := rfl
      delivered_eq := rfl
      drops_eq := rfl }

#print axioms due_order
#print axioms schedule_spec

end NetBasics
