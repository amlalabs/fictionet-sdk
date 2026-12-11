import LinkLayer.Inv.State.Memory
import LinkLayer.Effect.Owe
import LinkLayer.Effect.AskAt
import LinkLayer.Effect.QueueUp
import LinkLayer.Effect.PopOwed
import LinkLayer.Effect.Address4
import LinkLayer.Effect.Advance

/-! # Steps that keep the ARP table

`ArpCacheUnchanged s s'`: `s'` keeps the ARP table of `s`, its used prefix
and its hint. The calls here keep them, read off their `Keeps` frames. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkEffect
open LinkLayerState

set_option autoImplicit false

namespace LinkLayerArp

/-- Predicate stating that an operation left the ARP cache and its hint/prefix
metadata untouched. -/
def ArpCacheUnchanged (s s' : ArrayLink) : Prop :=
  s'.neighbours = s.neighbours ∧
  s'.neighbours_used = s.neighbours_used ∧
  s'.neighbour_hint = s.neighbour_hint

theorem ArpCacheUnchanged.refl (s : ArrayLink) : ArpCacheUnchanged s s :=
  ⟨rfl, rfl, rfl⟩

theorem ArpCacheUnchanged.trans {s1 s2 s3 : ArrayLink}
    (h1 : ArpCacheUnchanged s1 s2) (h2 : ArpCacheUnchanged s2 s3) :
    ArpCacheUnchanged s1 s3 :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

/-- `Link::owe` leaves the ARP cache and hint untouched, preserving `LinkCoherent`. -/
theorem owe_arp_unchanged {s s' : ArrayLink} {owed : Owed} {b : Bool}
    (h : Link.owe Mem s owed = ok (b, s')) :
    ArpCacheUnchanged s s' := by
  have keep := owe_keeps_parts Mem h
  exact ⟨keep.neighbours, keep.neighbours_used, keep.neighbour_hint⟩

/-- `Link::ask_at` leaves the ARP cache and hint untouched, preserving `LinkCoherent`. -/
theorem ask_at_arp_unchanged {s s' : ArrayLink} {at_ : U64}
    (h : Link.ask_at Mem s at_ = ok s') :
    ArpCacheUnchanged s s' := by
  have keep := ask_at_keeps_parts Mem h
  exact ⟨keep.neighbours, keep.neighbours_used, keep.neighbour_hint⟩

theorem address4_arp_unchanged {s s' : ArrayLink}
    {req : fictionet_interface_packets.Address4Request}
    (h : Link.address4 Mem s req = ok s') :
    ArpCacheUnchanged s s' := by
  have keep := address4_keeps_parts Mem h
  exact ⟨keep.neighbours, keep.neighbours_used, keep.neighbour_hint⟩

theorem pop_owed_arp_unchanged {s s' : ArrayLink} {offset : Usize} {item : Owed}
    (h : Link.pop_owed Mem s offset = ok (item, s')) :
    ArpCacheUnchanged s s' := by
  have keep := pop_owed_keeps_parts Mem h
  exact ⟨keep.neighbours, keep.neighbours_used, keep.neighbour_hint⟩

theorem advance_arp_unchanged {s s' : ArrayLink} {now : U64}
    (h : Link.advance Mem s now = ok s') :
    ArpCacheUnchanged s s' := by
  rw [advance_eq, ok.injEq] at h
  rw [← h]
  exact ⟨rfl, rfl, rfl⟩

theorem owe_nd_arp_unchanged {s s' : ArrayLink} {out : ndwire.NdOut} {b : Bool}
    (h : discovery.Link.owe_nd Mem s out = ok (b, s')) :
    ArpCacheUnchanged s s' := by
  have keep := owe_nd_keeps_parts Mem h
  exact ⟨keep.neighbours, keep.neighbours_used, keep.neighbour_hint⟩

theorem queue_up_arp_unchanged {s s' : ArrayLink} {item : OwedUp} {limit : Usize} {b : Bool}
    (h : Link.queue_up Mem s item limit = ok (b, s')) :
    ArpCacheUnchanged s s' := by
  have keep := queue_up_keeps_parts Mem h
  exact ⟨keep.neighbours, keep.neighbours_used, keep.neighbour_hint⟩

end LinkLayerArp
