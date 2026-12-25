import LinkLayer.Inv.ArpSpaced
import LinkLayer.Lemmas.Arp.Hint.Broadcasts
import LinkLayer.Lemmas.Arp.Table
import LinkLayer.Top.Broadcasts

/-! # A new list of IPv4 broadcasts keeps the ARP table ready -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkEffect

set_option autoImplicit false

namespace LinkLayerArp

/-- A row whose address is on the new list is emptied, or keeps its address and is out of date.
No empty row is filled again: its last request is a second old. -/
theorem set_ipv4_broadcasts_table {a b : ArrayLink} {broadcasts : Slice U32} (ready : LinkCoherent a ∧ Distinct a)
    (spaced : EmptySpacedAt a.neighbours a.now)
    (ran : Link.set_ipv4_broadcasts Mem a broadcasts = ok b) : LinkCoherent b ∧ Distinct b := by
  refine ⟨set_ipv4_broadcasts_preserves_coherent ready.1 ran,
    ready.2.traced fun i row here some_ => ?_⟩
  have inside : i < a.neighbours.val.length := by
    have := (List.getElem?_eq_some_iff.mp here).1
    rw [nb_len_8] at this ⊢
    exact this
  have old := List.getElem?_eq_getElem inside
  obtain ⟨struck, others⟩ := LinkLayerTop.set_ipv4_broadcasts_row ran i _ row old here
  refine ⟨_, old, ?_⟩
  by_cases is : i < a.neighbours_used.val ∧ Link.broadcast_hop4 Mem b (a.neighbours.val[i]).address = ok true
  · rcases struck is.1 is.2 with ⟨gone, _⟩ | ⟨stays, t, asked, young⟩
    · rw [gone] at some_
      exact (some_ (by rw [LinkEffect.no_neighbour_eq])).elim
    · refine ⟨fun empty => ?_, by rw [stays]⟩
      have := spaced _ (List.getElem_mem inside) empty t asked
      omega
  · have same := others is
    subst same
    exact ⟨some_, rfl⟩

theorem UnresolvedRequestsSent.broadcasts {a b : ArrayLink} {broadcasts : Slice U32}
    (sent : UnresolvedRequestsSent a) (ran : Link.set_ipv4_broadcasts Mem a broadcasts = ok b) :
    UnresolvedRequestsSent b := by
  intro row found pending
  obtain ⟨i, inside, here⟩ := List.getElem_of_mem found
  have earlier : i < a.neighbours.val.length := by simpa only [nb_len_8] using inside
  have now_ : b.neighbours.val[i]? = some row := by rw [List.getElem?_eq_getElem inside, here]
  obtain ⟨struck, others⟩ :=
    LinkLayerTop.set_ipv4_broadcasts_row ran i _ row (List.getElem?_eq_getElem earlier) now_
  by_cases broadcast : i < a.neighbours_used.val ∧
      Link.broadcast_hop4 Mem b (a.neighbours.val[i]'earlier).address = ok true
  · rcases struck broadcast.1 broadcast.2 with ⟨gone, _⟩ | ⟨stale, _⟩
    · rw [gone, LinkEffect.no_neighbour_eq] at pending
      cases pending
    · rw [stale] at pending
      cases pending
  · obtain rfl := others broadcast
    exact sent _ (List.getElem_mem earlier) pending

end LinkLayerArp
