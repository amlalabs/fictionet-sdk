module

public import WireProofs.Effect.Network.Fate
public import WireProofs.Inv.Net.Frame
import all FictionetNetwork.Groups.Network_arrive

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
    (packet : Packet) (notes : List (fictionet_network.Dropped Packet))
    (m' : Net) (notes' : List (fictionet_network.Dropped Packet)) : Prop where
  inv : Inv c m' (NetworkSpec.arrive s m.«at».val (bytesOf packet)).1
  notes_eq : ∃ ds, notes' = notes ++ ds ∧
    ds.map noteOf = (NetworkSpec.arrive s m.«at».val (bytesOf packet)).2.toList.map shown
  config_eq : m'.config = m.config
  at_eq : m'.«at» = m.«at»

/-- `arrive` takes one packet from the current port: the machine stands for
the model's state after `arrive`, and the note added, if any, is the
model's. -/
theorem arrive_spec (c : NetworkSpec.Config) (m : Net) (s : NetworkSpec.State)
    (inv : Inv c m s) (r : NetReach.Reach c s) (packet : Packet)
    (notes : List (fictionet_network.Dropped Packet)) (room : s.taken + 1 < NetworkSpec.Limit) :
    fictionet_network.Network.arrive mem collect m packet notes ⦃ x =>
      ArrivePost c m s packet notes x.1 x.2 ⦄ := by
  unfold fictionet_network.Network.arrive
  have hgood := NetReach.good r
  have hacc : s.taken = s.delivered + s.drops.total + s.held.length := hgood.counted
  have hlim : s.taken + 1 < 2 ^ 64 := room
  have htaken := inv.taken
  have hheld := inv.held
  simp only [mem_packet_ref, asRef_ok, bind_ok]
  step with fate_spec c m s inv r m.«at» packet as ⟨fate, hfate⟩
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
        config_eq := rfl
        at_eq := rfl }
  | Due target due =>
    simp only
    obtain ⟨hf, link, hlink, hocc⟩ := hfate
    have hf : NetworkSpec.fate s (arriving s m.«at».val (bytesOf packet)) =
        .keep ⟨arriving s m.«at».val (bytesOf packet), target.val, due.val⟩ := hf
    have htc : target.val < c.links.length := by
      by_contra hge
      rw [List.getElem?_eq_none (by omega)] at hlink
      cases hlink
    have htl : target.val < m.lanes.val.length := by rw [inv.lanes_len]; exact htc
    have old := inv.lanes target.val htl
    have hroomOf : roomOf c target.val = link.holds := by simp [roomOf, hlink]
    have hsched : (m.lanes.val[target.val]).scheduled.val <
        (m.lanes.val[target.val]).rows.val.length := by
      rw [old.count, inv.lane_len target.val htl, hroomOf]; exact hocc
    step as ⟨i1, hi1⟩
    let dueEntry : fictionet_network.Due Packet :=
      fictionet_network.Due.mk packet m.«at» m.taken due
    apply WP.spec_bind (NetBasics.schedule_spec { m with held := i1, taken := i } target
      dueEntry c.links.length htl htc old.heap hsched inv.firsts)
    intro m' ⟨l', hsp⟩
    rw [spec_ok]
    have hrow : dueRow dueEntry =
        dueModel ⟨arriving s m.«at».val (bytesOf packet), target.val, due.val⟩ := by
      simp only [dueEntry, dueRow, dueModel, arriving, htaken]
    have hperm := hsp.perm.map dueRow
    simp only [List.map_append, List.map_cons, List.map_nil] at hperm
    rw [hrow] at hperm
    have hsame : NetSameExcept [.lanes, .firsts, .held, .taken] m m' := by
      intro p hp
      cases p with
      | config => exact hsp.config_eq.symm
      | at_ => exact hsp.at_eq.symm
      | now => exact hsp.now_eq.symm
      | delivered => exact hsp.delivered_eq.symm
      | drops => exact hsp.drops_eq.symm
      | lanes | firsts | held | taken => simp at hp
    exact
      { inv := by
          rw [arrive_keep s _ _ _ hf]
          exact frame_due inv hsame _ target.val l' htl hsp.lanes_eq hsp.sched_eq hsp.rows_len
            hsp.heap hperm hsp.firsts hsp.keys_eq
            (by rw [hsp.held_eq]; exact hi1) (by rw [hsp.taken_eq]; exact hi)
            rfl rfl rfl rfl rfl rfl
        notes_eq := by rw [arrive_keep s _ _ _ hf]; exact ⟨[], by simp, rfl⟩
        config_eq := hsp.config_eq
        at_eq := hsp.at_eq }

end NetTake
