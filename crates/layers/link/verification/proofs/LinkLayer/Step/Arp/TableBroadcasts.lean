import LinkLayer.Inv.EmptyCleared
import LinkLayer.Lemmas.Arp.Hint.Broadcasts
import LinkLayer.Lemmas.Arp.Table
import LinkLayer.Top.Broadcasts

/-! # A new list of IPv4 broadcasts keeps the ARP table ready -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkEffect

set_option autoImplicit false

namespace LinkLayerArp

variable {lm : _root_.Link.Calls.LinkMemory}

/-- A row whose address is on the new list is emptied, or keeps its address and is out of date.
No empty row is filled again: it names no request. -/
theorem set_ipv4_broadcasts_table {a b : lm.State} {broadcasts : Slice U32} (ready : LinkCoherent a ∧ Distinct a)
    (cleared : EmptyCleared a.neighbours)
    (ran : Link.set_ipv4_broadcasts lm.mem a broadcasts = ok b) : LinkCoherent b ∧ Distinct b := by
  refine ⟨set_ipv4_broadcasts_preserves_coherent ready.1 ran,
    ready.2.traced fun i row here some_ => ?_⟩
  have inside : i < a.neighbours.val.length :=
    (List.getElem?_eq_some_iff.mp here).1.trans_eq (LinkLayerTop.set_ipv4_broadcasts_places ran)
  have old := List.getElem?_eq_getElem inside
  obtain ⟨visited, others⟩ := LinkLayerTop.set_ipv4_broadcasts_row ran i _ row old here
  refine ⟨_, old, ?_⟩
  by_cases used : i < a.neighbours_used.val
  · rcases (visited used).2 with ⟨_, stays⟩ | ⟨_, _, gone⟩ | ⟨_, ⟨t, asked, _⟩, stays⟩
    · rw [stays] at some_ ⊢
      exact ⟨some_, rfl⟩
    · rw [gone] at some_
      exact (some_ rfl).elim
    · refine ⟨fun empty => ?_, by rw [stays]⟩
      rw [(cleared _ (List.getElem_mem inside) empty).1] at asked
      cases asked
  · have same := others used
    subst same
    exact ⟨some_, rfl⟩

theorem UnresolvedRequestsSent.broadcasts {a b : lm.State} {broadcasts : Slice U32}
    (sent : UnresolvedRequestsSent a) (ran : Link.set_ipv4_broadcasts lm.mem a broadcasts = ok b) :
    UnresolvedRequestsSent b := by
  intro row found pending
  obtain ⟨i, inside, here⟩ := List.getElem_of_mem found
  have earlier : i < a.neighbours.val.length := inside.trans_eq (LinkLayerTop.set_ipv4_broadcasts_places ran)
  have now_ : b.neighbours.val[i]? = some row := by rw [List.getElem?_eq_getElem inside, here]
  obtain ⟨struck, others⟩ :=
    LinkLayerTop.set_ipv4_broadcasts_row ran i _ row (List.getElem?_eq_getElem earlier) now_
  by_cases used : i < a.neighbours_used.val
  · rcases (struck used).2 with ⟨_, stays⟩ | ⟨_, _, gone⟩ | ⟨_, _, stale⟩
    · rw [stays] at pending ⊢
      exact sent a.neighbours.val[i] (List.getElem_mem earlier) pending
    · rw [gone] at pending
      cases pending
    · rw [stale] at pending
      cases pending
  · obtain rfl := others used
    exact sent _ (List.getElem_mem earlier) pending

end LinkLayerArp
