module

public import WireProofs.Effect.Network.Schedule
public import WireProofs.Effect.Setup.Config
public import WireProofs.Record.Net

@[expose] public section

/-! # Effect lemma for `Network::deliver` and `Source::next`

Machine-level effect specification (`DeliverRun`) for `Network::deliver` and
the `Source::next` implementation in `network/src/lib.rs`, independent of
`NetworkSpec` transitions.
-/

open Aeneas Aeneas.Std Result ControlFlow WP
open fictionet_core NetBasic NetSetup NetHeap NetRanked NetModel NetBasics WireRecord

namespace WireEffectNetwork

/-- Setting a row of a slice to what it holds changes nothing. -/
theorem set_same {T : Type} (v : Slice T) (i : Usize) (h : i.val < v.val.length) :
    v.set i (v.val[i.val]) = v := by
  simp only [Slice.eq_iff, Slice.set_val_eq, List.set_getElem_self]

/-- The machine-level outcome of `Network::deliver` when a packet is popped
and delivered from `port`. -/
structure DeliveredStep (m : Net) (port : Usize) (n : Nat) (hp : port.val < m.lanes.val.length)
    (popped_due : fictionet_network.Due Packet) (lane' : Lane)
    (d : fictionet_network.Delivery Packet) (m' : Net) : Prop where
  pos : 0 < (m.lanes.val[port.val]).scheduled.val
  same_except : NetSameExcept [.lanes, .firsts, .held, .delivered] m m'
  popped : Popped dueLt (m.lanes.val[port.val]).rows.val (m.lanes.val[port.val]).scheduled.val
    (some popped_due) lane'.rows.val popped_due
  sched_eq : lane'.scheduled.val = (m.lanes.val[port.val]).scheduled.val - 1
  due_ready : popped_due.deadline.val ≤ tval m.now
  lanes_eq : m'.lanes.val = m.lanes.val.set port.val lane'
  firsts : RInv u128Lt m'.firsts n
  keys_eq : ∀ j, keyOf m'.firsts j =
    if j = port.val then (get lane'.rows.val 0).map (fun x => x.deadline) else keyOf m.firsts j
  held_eq : m'.held.val = m.held.val - 1
  delivered_eq : m'.delivered.val = m.delivered.val + 1
  delivery_eq : d = fictionet_network.Delivery.mk popped_due.source popped_due.ordinal popped_due.packet

/-- The four machine-level branches of `Network::deliver`. -/
inductive DeliverRun (m : Net) (port : Usize) (n : Nat) :
    Option (fictionet_network.Delivery Packet) → Net → Prop where
  | out_of_range (hge : n ≤ port.val) : DeliverRun m port n none m
  | empty (hp : port.val < m.lanes.val.length) (hz : (m.lanes.val[port.val]).scheduled.val = 0) :
      DeliverRun m port n none m
  | not_due (hp : port.val < m.lanes.val.length) (hpos : 0 < (m.lanes.val[port.val]).scheduled.val)
      (first : fictionet_network.Due Packet)
      (hfirst : get (m.lanes.val[port.val]).rows.val 0 = some first)
      (hlate : tval m.now < first.deadline.val) :
      DeliverRun m port n none m
  | delivered (hp : port.val < m.lanes.val.length) (popped_due : fictionet_network.Due Packet)
      (lane' : Lane) (d : fictionet_network.Delivery Packet) (m' : Net)
      (step : DeliveredStep m port n hp popped_due lane' d m') :
      DeliverRun m port n (some d) m'

/-- Machine-level effect of `Network::deliver`. -/
theorem deliver_effect (c : NetworkSpec.Config) (m : Net) (hcfg : CInv m.config c)
    (hll : m.lanes.val.length = c.links.length) (hfirsts : RInv u128Lt m.firsts c.links.length)
    (hheaps : ∀ t (ht : t < m.lanes.val.length),
      Heap dueLt (m.lanes.val[t]).rows.val (m.lanes.val[t]).scheduled.val)
    (hheld : ∀ t (ht : t < m.lanes.val.length), 0 < (m.lanes.val[t]).scheduled.val → 0 < m.held.val)
    (hdel : ∀ t (ht : t < m.lanes.val.length),
      0 < (m.lanes.val[t]).scheduled.val → m.delivered.val < U64.max)
    (port : Usize) :
    fictionet_network.Network.deliver mem m port ⦃ x =>
      DeliverRun m port c.links.length x.1 x.2 ⦄ := by
  unfold fictionet_network.Network.deliver
  step with ports_spec m.config c hcfg as ⟨ports, hports⟩
  split
  · rename_i hge
    rw [spec_ok]
    exact DeliverRun.out_of_range (by scalar_tac)
  · rename_i hlt
    have hpc : port.val < c.links.length := by scalar_tac
    have hp : port.val < m.lanes.val.length := by omega
    step as ⟨now, hnow⟩
    have hnowv : now.val = tval m.now := by
      rw [hnow, UScalar.cast_val_eq]
      apply Nat.mod_eq_of_lt
      have := m.now.hBounds
      simp_all
      omega
    simp only [mem_lanes_mut, asMut_ok, bind_ok, uncurry_apply_pair]
    rw [index_mut_eq m.lanes port hp]
    simp only [bind_ok, uncurry_apply_pair]
    have hheap := hheaps port.val hp
    have hsame := set_same m.lanes port hp
    have hle := hheap.le
    split
    · rename_i hz
      rw [spec_ok, hsame]
      exact DeliverRun.empty hp (by scalar_tac)
    · rename_i hnz
      have hpos : 0 < (m.lanes.val[port.val]).scheduled.val := by
        have : (m.lanes.val[port.val]).scheduled.val ≠ 0 := fun h => hnz (by scalar_tac)
        omega
      simp only [mem_rows_mut, asMut_ok, bind_ok, uncurry_apply_pair]
      step with first_due_spec (m.lanes.val[port.val]).rows (by omega) as ⟨o, ho⟩
      obtain ⟨first, hfirst⟩ := Option.isSome_iff_exists.mp (hheap.full 0 hpos)
      rw [hfirst] at ho
      subst ho
      simp only [Option.map_some]
      have hlane : ({ m.lanes.val[port.val] with rows := (m.lanes.val[port.val]).rows } : Lane) =
          m.lanes.val[port.val] := rfl
      split
      · rename_i hlate
        rw [spec_ok, hlane, hsame]
        exact DeliverRun.not_due hp hpos first hfirst (by scalar_tac)
      · rename_i hdue
        have hdue' : first.deadline.val ≤ tval m.now := by scalar_tac
        step with pop_spec (fictionet_network.Due.Insts.Fictionet_networkHeapBefore Packet) dueLt
          due_order due_pure _ (m.lanes.val[port.val]).scheduled hheap
          as ⟨o1, rows1, hzero, hsome⟩
        obtain ⟨x, hpop⟩ := hsome hpos
        have hx := hpop.val_eq
        subst hx
        simp only
        have hxdue : x.deadline.val ≤ tval m.now := by
          have := hpop.least first ((mem_contents _ _ first).2 ⟨0, hpos, hfirst⟩)
          simp only [dueLt, decide_eq_false_iff_not] at this
          omega
        refine WP.spec_bind (Pₘ := fun first1 =>
          first1 = (get rows1.val 0).map (fun d => d.deadline)) ?_ ?_
        · split
          · rename_i h1
            rw [spec_ok, hpop.heap.vacant 0 (by scalar_tac)]; rfl
          · rename_i h1
            have hs1 : 0 < rows1.val.length := by
              have := hpop.heap.le
              have : (m.lanes.val[port.val]).scheduled.val ≠ 1 := fun e => h1 (by scalar_tac)
              omega
            exact first_due_spec rows1 hs1
        · intro first1 hf1
          step as ⟨i2, hi2⟩
          refine WP.spec_bind (Pₘ := fun r' => RInv u128Lt r' c.links.length ∧
            ∀ j, keyOf r' j = if j = port.val then first1 else keyOf m.firsts j) ?_ ?_
          · simp only [mem_order_ref, mem_order_mut, mem_places_ref, mem_places_mut,
              mem_times_ref, mem_times_mut]
            cases first1 with
            | none => exact clear_spec m.firsts _ hfirsts port hpc
            | some due => exact set_spec m.firsts _ hfirsts port due hpc
          · intro r' ⟨hr, hk⟩
            have hheld_pos := hheld port.val hp hpos
            have hdel_lt := hdel port.val hp hpos
            step as ⟨i3, hi3⟩
            step as ⟨i4, hi4⟩
            let lane' : Lane := { m.lanes.val[port.val] with rows := rows1, scheduled := i2 }
            refine DeliverRun.delivered hp x lane' _ _ ?_
            exact
              { pos := hpos
                same_except := by intro p hp'; cases p <;> simp_all [NetPart.Same]
                popped := hpop
                sched_eq := hi2
                due_ready := hxdue
                lanes_eq := by simp [lane', Slice.set_val_eq]
                firsts := hr
                keys_eq := fun j => by rw [hk j, hf1]
                held_eq := hi3
                delivered_eq := hi4
                delivery_eq := rfl }

/-- Machine-level effect of the network's `Source::next` (pulls at `m.«at»`). -/
theorem next_effect (c : NetworkSpec.Config) (m : Net) (hcfg : CInv m.config c)
    (hll : m.lanes.val.length = c.links.length) (hfirsts : RInv u128Lt m.firsts c.links.length)
    (hheaps : ∀ t (ht : t < m.lanes.val.length),
      Heap dueLt (m.lanes.val[t]).rows.val (m.lanes.val[t]).scheduled.val)
    (hheld : ∀ t (ht : t < m.lanes.val.length), 0 < (m.lanes.val[t]).scheduled.val → 0 < m.held.val)
    (hdel : ∀ t (ht : t < m.lanes.val.length),
      0 < (m.lanes.val[t]).scheduled.val → m.delivered.val < U64.max) :
    (fictionet_network.Network.Insts.Fictionet_codecMachineSourceDelivery mem).next m ⦃ x =>
      DeliverRun m m.«at» c.links.length x.1 x.2 ⦄ :=
  deliver_effect c m hcfg hll hfirsts hheaps hheld hdel m.«at»

#print axioms deliver_effect
#print axioms next_effect

end WireEffectNetwork
