import LinkLayer.Effect.SetIpv4Broadcasts
import LinkLayer.Lemmas.Arp.Cache
import LinkLayer.Top.Broadcasts
import Library

/-! # A table with no open lookup, and the new broadcast list

On bare IP the ARP table can hold what the user taught, and no row of it is an open lookup. The new list
clears the rows of its addresses, so that stays so, and no ARP request is due. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_link
open LinkEffect LinkLayerState

set_option autoImplicit false

namespace LinkLayerTop

/-- `b` is `a` but for the ARP table, its used count and its hint. -/
def SameButNeighbours (a b : ArrayLink) : Prop :=
  b = { a with
    neighbours := b.neighbours
    neighbours_used := b.neighbours_used
    neighbour_hint := b.neighbour_hint }

/-- No row is an open lookup, wanted or asked for. -/
def RowsIdle (link : ArrayLink) : Prop :=
  ∀ n ∈ link.neighbours.val, n.kept ≠ .Unresolved ∧ n.want = .No ∧ n.asked = .Never

/-- With no open lookup, no ARP request is ever due. -/
theorem next_arp_idle {s : ArrayLink} (idle : RowsIdle s) : Link.next_arp Mem s = ok core.num.U64.MAX := by
  obtain ⟨res, read, none_, some_⟩ := LinkLayerArp.next_arp_spec s
  have most : res.val = U64.max := by
    by_cases zero : s.addresses_len.val = 0
    · exact none_ zero
    · rcases (some_ (by omega)).2 with most | ⟨n, member, open_, -, -⟩
      · exact most
      · exact absurd open_ (idle n member).1
  rw [read, show res = core.num.U64.MAX from UScalar.eq_of_val_eq (most.trans u64_max_val.symm)]

/-- What the call leaves: the list it copied, no ARP request due, and a table with no open lookup. -/
theorem broadcasts_rows_idle {s s' : ArrayLink} {addresses : Slice U32} (idle : RowsIdle s)
    {w : SetIpv4BroadcastsWitness} (run : SetIpv4BroadcastsRun Mem s addresses s' w) :
    RowsIdle s' ∧ SameButNeighbours { s with
      ipv4_broadcasts := w.placesBack w.places1, broadcasts_len := w.broadcastsLen, arp_due := core.num.U64.MAX } s' := by
  have ran := set_ipv4_broadcasts_of_run Mem s addresses s' run
  have idle' : RowsIdle s' := by
    intro n member
    obtain ⟨place, inside, rfl⟩ := List.getElem_of_mem member
    have here := List.getElem?_eq_getElem (l := s.neighbours.val) (i := place)
      (by rw [s.neighbours.property]; rwa [s'.neighbours.property] at inside)
    have before := idle _ (List.mem_of_getElem? here)
    obtain ⟨struck, others⟩ :=
      LinkLayerTop.set_ipv4_broadcasts_row ran place _ _ here (List.getElem?_eq_getElem inside)
    by_cases broadcast : place < s.neighbours_used.val ∧
        Link.broadcast_hop4 Mem s' (s.neighbours.val[place]'(List.getElem?_eq_some_iff.mp here).1).address = ok true
    · rcases struck broadcast.1 broadcast.2 with ⟨gone, _⟩ | ⟨_, _, asked, _⟩
      · rw [gone]; simp [NO_NEIGHBOUR]
      · rw [before.2.2] at asked; cases asked
    · rw [others broadcast]; exact before
  have due : s'.arp_due = core.num.U64.MAX := by
    have out := run.outEq
    have rows : w.afterTrim.neighbours = s'.neighbours := by rw [out]
    have idleTrim : RowsIdle w.afterTrim := by unfold RowsIdle; rw [rows]; exact idle'
    rw [out]
    exact Library.ok_inj (run.nextArpCall.symm.trans (next_arp_idle idleTrim))
  -- the list is the one the call copied
  obtain ⟨size, taken, rest⟩ := LinkLayerTop.set_ipv4_broadcasts_list ran
  obtain ⟨places, count, copy, length, size', _, taken', rest'⟩ :=
    set_ipv4_broadcasts_loop0_spec s.broadcasts_capacity addresses w.places 0#usize
  have copied := run.copyRun.symm.trans copy
  rw [ok.injEq, Prod.mk.injEq] at copied
  obtain ⟨rfl, rfl⟩ := copied
  have asMut : ok (s.ipv4_broadcasts.to_slice, arrayMutBack s.ipv4_broadcasts) = ok (w.places, w.placesBack) :=
    run.bcastMut
  rw [ok.injEq, Prod.mk.injEq] at asMut
  have before : w.places.val = s.ipv4_broadcasts.val := by rw [← asMut.1, Array.val_to_slice]
  have four : w.places.val.length = 4 := by rw [before, s.ipv4_broadcasts.property]; rfl
  have sizes : s'.broadcasts_len = w.broadcastsLen := by
    apply UScalar.eq_of_val_eq
    rw [size, size', four]
    simp
  have list : s'.ipv4_broadcasts = w.placesBack w.places1 := by
    apply Std.Array.ext
    rw [← asMut.2, arrayMutBack_val _ _ (by rw [length, four]; rfl)]
    apply List.ext_getElem?
    intro place
    by_cases inside : place < s'.broadcasts_len.val
    · rw [taken place inside, taken' place (Nat.zero_le _) (by rwa [← sizes])]
    · have past := Nat.le_of_not_lt inside
      rw [rest place past, rest' place (by rwa [← sizes]), before]
  refine ⟨idle', ?_⟩
  unfold SameButNeighbours
  have same := LinkLayerTop.set_ipv4_broadcasts_frame ran
  rw [due, list, sizes] at same
  exact same

end LinkLayerTop
