module

import Millis
public import WireProofs.Effect.Network.Schedule
import all FictionetWire.Groups.Network_deliver

@[expose] public section

/-! # Effect lemma for `Network::deliver`

What `Network::deliver` of `crates/wire/src/lib.rs` does to the machine
(`DeliverRun`), apart from the spec.
-/

open Aeneas Aeneas.Std Result ControlFlow WP
open fictionet_core NetBasic NetSetup NetHeap NetRanked NetModel NetBasics WireRecord WireInvNet

namespace WireEffectNetwork

/-- Setting a row of a slice to what it holds changes nothing. -/
theorem set_same {T : Type} (v : Slice T) (i : Usize) (h : i.val < v.val.length) :
    v.set i (v.val[i.val]) = v := by
  simp only [Slice.eq_iff, Slice.set_val_eq, List.set_getElem_self]

/-- The machine-level outcome of `Network::deliver` when a packet is popped
and delivered from `port`. -/
structure DeliveredStep (m : Net) (port : Usize) (hp : port.val < m.links.val.length)
    (popped_due : fictionet_wire.Due Packet) (link : Link)
    (d : fictionet_wire.Delivery Packet) (m' : Net) : Prop where
  same_except : NetSameExcept [.links, .ranked, .held, .delivered] m m'
  relinked : Relinked m port link m'
  popped : Popped dueLt m.links.val[port.val].rows.val m.links.val[port.val].scheduled.val
    (some popped_due) link.rows.val popped_due
  sched_eq : link.scheduled.val = m.links.val[port.val].scheduled.val - 1
  due_ready : popped_due.deadline.val ≤ tval m.now
  held_eq : m'.held.val = m.held.val - 1
  delivered_eq : m'.delivered.val = m.delivered.val + 1
  delivery_eq : d = fictionet_wire.Delivery.mk popped_due.source popped_due.ordinal popped_due.packet

/-- The four machine-level branches of `Network::deliver`. -/
inductive DeliverRun (m : Net) (port : Usize) :
    Option (fictionet_wire.Delivery Packet) → Net → Prop where
  | out_of_range (hge : m.links.val.length ≤ port.val) : DeliverRun m port none m
  | empty (hp : port.val < m.links.val.length) (hz : m.links.val[port.val].scheduled.val = 0) :
      DeliverRun m port none m
  | not_due (hp : port.val < m.links.val.length) (first : fictionet_wire.Due Packet)
      (hfirst : get m.links.val[port.val].rows.val 0 = some first)
      (hlate : tval m.now < first.deadline.val) :
      DeliverRun m port none m
  | delivered (hp : port.val < m.links.val.length) (popped_due : fictionet_wire.Due Packet)
      (link : Link) (d : fictionet_wire.Delivery Packet) (m' : Net)
      (step : DeliveredStep m port hp popped_due link d m') :
      DeliverRun m port (some d) m'

/-- What `deliver` needs of the machine: its ranking and each link's heap in
order, and counts that a link with a row can move. -/
structure Deliverable (m : Net) : Prop where
  ranking : RInv u128Lt (ranksOf m.links.val) m.ranked.val
  heaps : ∀ t (ht : t < m.links.val.length),
    Heap dueLt m.links.val[t].rows.val m.links.val[t].scheduled.val
  counts : ∀ t (ht : t < m.links.val.length), 0 < m.links.val[t].scheduled.val →
    0 < m.held.val ∧ m.delivered.val < U64.max

/-- Machine-level effect of `Network::deliver`. -/
theorem deliver_effect (m : Net) (can : Deliverable m) (port : Usize) :
    fictionet_wire.Network.deliver mem m port ⦃ x => DeliverRun m port x.1 x.2 ⦄ := by
  unfold fictionet_wire.Network.deliver
  simp only [Machines.as_micros_eq, bind_ok]
  step as ⟨now, hnow⟩
  have hnowv : now.val = tval m.now := by rw [hnow]; exact U64.cast_U128_val_eq _
  simp only [mem_links_mut, asMut_ok, bind_ok, uncurry_apply_pair]
  split
  · rw [spec_ok]
    exact DeliverRun.out_of_range (by scalar_tac)
  · have hp : port.val < m.links.val.length := by scalar_tac
    rw [index_mut_eq m.links port hp]
    simp only [bind_ok, uncurry_apply_pair]
    have hheap := can.heaps port.val hp
    have hsame := set_same m.links port hp
    have hle := hheap.le
    split
    · rename_i hz
      rw [spec_ok, hsame]
      exact DeliverRun.empty hp (by scalar_tac)
    · rename_i hnz
      have hpos : 0 < m.links.val[port.val].scheduled.val := by
        have : m.links.val[port.val].scheduled.val ≠ 0 := fun h => hnz (by scalar_tac)
        omega
      simp only [mem_rows_mut, asMut_ok, bind_ok, uncurry_apply_pair]
      step with first_due_spec m.links.val[port.val].rows (by omega) as ⟨o, ho⟩
      obtain ⟨first, hfirst⟩ := Option.isSome_iff_exists.mp (hheap.full 0 hpos)
      rw [hfirst] at ho
      subst ho
      simp only [Option.map_some]
      split
      · rename_i hlate
        simp only [spec_ok, hsame]
        exact DeliverRun.not_due hp first hfirst (by scalar_tac)
      · rename_i hdue
        have hdue' : first.deadline.val ≤ tval m.now := by scalar_tac
        step with pop_spec (fictionet_wire.Due.Insts.Fictionet_wireHeapBefore Packet) dueLt
          due_order due_pure _ m.links.val[port.val].scheduled hheap
          as ⟨o1, rows, hzero, hsome⟩
        obtain ⟨x, hpop⟩ := hsome hpos
        have hx := hpop.val_eq
        subst hx
        simp only
        have hxdue : x.deadline.val ≤ tval m.now := by
          have := hpop.least first ((mem_contents _ _ first).2 ⟨0, hpos, hfirst⟩)
          simp only [dueLt, decide_eq_false_iff_not] at this
          omega
        refine WP.spec_bind (Pₘ := fun first => first = (get rows.val 0).map (·.deadline)) ?_ ?_
        · split
          · rename_i h1
            rw [spec_ok, hpop.heap.vacant 0 (by scalar_tac)]; rfl
          · rename_i h1
            exact first_due_spec rows (by
              have := hpop.heap.le
              have : m.links.val[port.val].scheduled.val ≠ 1 := fun e => h1 (by scalar_tac)
              omega)
        · intro first1 hf1
          step as ⟨i2, hi2⟩
          let link : Link := { m.links.val[port.val] with rows := rows, scheduled := i2 }
          have hranks : RInv u128Lt (ranksOf (m.links.set port link).val) m.ranked.val := by
            rw [Slice.set_val_eq, ranksOf_keep _ _ hp link rfl]; exact can.ranking
          have hp' : port.val < (m.links.set port link).val.length := by simpa using hp
          refine WP.spec_bind (Pₘ := fun r =>
            Ranking (m.links.set port link) port.val first1 r.2 r.1) ?_ ?_
          · cases first1 with
            | none =>
              step with clear_spec _ _ port hranks hp' as ⟨ranked, links, h⟩
              exact h
            | some due =>
              step with set_spec _ _ port due hranks hp' as ⟨ranked, links, h⟩
              exact h
          · rintro ⟨links, ranked⟩ hr
            obtain ⟨hheld, hdel⟩ := can.counts port.val hp hpos
            step as ⟨i3, hi3⟩
            step as ⟨i4, hi4⟩
            refine DeliverRun.delivered hp x link _ _ ?_
            exact
              { same_except := by intro p hp'; cases p <;> simp_all [NetPart.Same]
                relinked :=
                  { port_lt := hp
                    rank_eq := rfl
                    fixed_eq := by simp only [fixedLink, link, hpop.len_eq]
                    ranking := by rw [firstOf, ← hf1]; exact hr }
                popped := hpop
                sched_eq := hi2
                due_ready := hxdue
                held_eq := hi3
                delivered_eq := hi4
                delivery_eq := rfl }

end WireEffectNetwork
