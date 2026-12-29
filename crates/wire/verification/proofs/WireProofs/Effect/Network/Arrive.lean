module

public import WireProofs.Effect.Network.Fate
public import WireProofs.Effect.Network.Schedule
import all FictionetWire.Groups.Network_arrive

@[expose] public section

/-! # Effect lemma for `Network::arrive`

`arrive_spec` states the effect of `Network::arrive` in `network/src/lib.rs`,
preserving `Inv` through the field-indexed frame lemmas in `WireInvNet`.
-/

open Aeneas Aeneas.Std Result ControlFlow WP
open fictionet_core NetBasic NetSetup NetHeap NetRanked NetModel WireRecord WireInvNet

namespace NetTake

/-- Postcondition of `Network::arrive` on a machine standing for `s`. -/
structure ArrivePost (c : NetworkSpec.Config) (m : Net) (s : NetworkSpec.State)
    (packet : Packet) (notes : List (fictionet_wire.Dropped Packet))
    (m' : Net) (notes' : List (fictionet_wire.Dropped Packet)) : Prop where
  inv : Inv c m' (NetworkSpec.arrive s m.«at».val (bytesOf packet)).1
  notes_eq : ∃ ds, notes' = notes ++ ds ∧
    ds.map noteOf = (NetworkSpec.arrive s m.«at».val (bytesOf packet)).2.toList.map shown
  fixed_eq : fixed m' = fixed m
  at_eq : m'.«at» = m.«at»

/-- `arrive` takes one packet from the current port: the machine stands for
the model's state after `arrive`, and the note added, if any, is the
model's. -/
theorem arrive_spec (c : NetworkSpec.Config) (m : Net) (s : NetworkSpec.State)
    (inv : Inv c m s) (r : NetReach.Reach c s) (packet : Packet)
    (notes : List (fictionet_wire.Dropped Packet)) (room : s.taken + 1 < NetworkSpec.Limit)
    (attached : m.«at».val < c.links.length) :
    fictionet_wire.Network.arrive mem collect m packet notes ⦃ x =>
      ArrivePost c m s packet notes x.1 x.2 ⦄ := by
  unfold fictionet_wire.Network.arrive
  have hgood := NetReach.good r
  have hacc : s.taken = s.delivered + s.drops.total + s.held.length := hgood.counted
  have hlim : s.taken + 1 < 2 ^ 64 := room
  have htaken := inv.taken
  have hheld := inv.held
  simp only [mem_packet_ref, asRef_ok, bind_ok]
  step with fate_spec c m s inv r m.«at» packet attached as ⟨fate, hfate⟩
  step as ⟨i, hi⟩
  cases fate with
  | Drop reason =>
    simp only
    have hf : NetworkSpec.fate s (arriving s m.«at».val (bytesOf packet)) =
        .drop (reasonOf reason) := hfate
    have htot : (countsOf m.drops).total < U64.max := by
      rw [inv.drops]; scalar_tac
    step with NetBasics.count_spec m.drops reason htot as ⟨cnt, hcnt⟩
    simp only [collect, bind_ok]
    refine (spec_ok _).2 ?_
    exact
      { inv := by rw [arrive_drop s _ _ _ hf]; exact inv_drop inv i cnt _ (by rw [hi, htaken]) (by rw [hcnt, inv.drops])
        notes_eq := by rw [arrive_drop s _ _ _ hf]; exact ⟨[_], rfl, rfl⟩
        fixed_eq := rfl
        at_eq := rfl }
  | Due target due =>
    simp only
    obtain ⟨hf, ht, hroom⟩ := hfate
    have hf : NetworkSpec.fate s (arriving s m.«at».val (bytesOf packet)) =
        .keep ⟨arriving s m.«at».val (bytesOf packet), target.val, due.val⟩ := hf
    have old := inv.links target.val ht
    step as ⟨i1, hi1⟩
    let row : fictionet_wire.Due Packet := fictionet_wire.Due.mk packet m.«at» m.taken due
    apply WP.spec_bind (NetBasics.schedule_spec { m with held := i1, taken := i } target row ht
      old.heap hroom inv.ranking)
    intro m' ⟨link, h⟩
    rw [spec_ok]
    have hrow : dueRow row =
        dueModel ⟨arriving s m.«at».val (bytesOf packet), target.val, due.val⟩ := by
      simp only [row, dueRow, dueModel, arriving, htaken]
    have hperm := h.perm.map dueRow
    simp only [List.map_append, List.map_cons, List.map_nil, hrow] at hperm
    have hsame : NetSameExcept [.links, .ranked, .held, .taken, .delivered] m m' := by
      intro p hp
      have := h.same p (by simp at hp ⊢; tauto)
      cases p <;> first | exact this | simp at hp
    have relinked : Relinked m target link m' := h.relinked.of_counts
    exact
      { inv := by
          rw [arrive_keep s _ _ _ hf]
          exact frame_link inv hsame relinked
            { heap := h.heap
              rows := by
                rw [dueOf_snoc rfl, iteT rfl]
                simp only [List.map_append, List.map_cons, List.map_nil]
                exact hperm.trans (List.Perm.append_right _ old.rows)
              count := by rw [h.sched_eq, occupancy_snoc rfl, iteT rfl, old.count] }
            (fun t ne => by
              rw [dueOf_snoc rfl, iteF (Ne.symm ne), occupancy_snoc rfl, iteF (Ne.symm ne)]
              exact ⟨List.append_nil _, rfl⟩)
            rfl rfl
            (by rw [← h.same.held (by decide), List.length_append, ← hheld]; exact hi1)
            (by rw [← h.same.taken (by decide), ← htaken]; exact hi)
            (by rw [← h.same.delivered (by decide)]; exact inv.delivered)
        notes_eq := by rw [arrive_keep s _ _ _ hf]; exact ⟨[], by simp, rfl⟩
        fixed_eq := relinked.fixed (h.same.routing (by decide)).symm
        at_eq := (h.same.at_ (by decide)).symm }

end NetTake
