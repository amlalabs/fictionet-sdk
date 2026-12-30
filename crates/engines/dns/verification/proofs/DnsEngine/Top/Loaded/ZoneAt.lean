import DnsEngine.Top.Loaded.Refused
import DnsEngine.Top.Loaded.Tables

/-! # A zone of the data and its place in the store

`Refused.lean` speaks of the zones of the data and the store's lemmas of the zone with a number. `ZoneAt` says that they are the same zone, and
`named_iff` that a handle is the number of the zone that was loaded with it. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore

set_option autoImplicit false

namespace DnsLoaded

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {udp : Nat} {loads : Loads} {s : responder.Server M Z R B O S X}
  {k : Nat} {handle : Usize} {z : Dns.Zone × Fin (2 ^ 16) × List Dns.RR}

/-- `z` is the zone `k` of `s`. -/
structure ZoneAt (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (k : Nat)
    (z : Dns.Zone × Fin (2 ^ 16) × List Dns.RR) : Prop where
  inUse : k < (zoneRows MI s).length
  mem : z ∈ (dataOf MI s).zones
  origin : z.1.origin = orgOf MI s k
  rclass : z.2.1 = clOf MI s k
  cuts : z.1.cuts = cutsAt MI s k
  rrs : z.2.2 = zoneRRs MI s k

theorem zone_at (inUse : k < (zoneRows MI s).length) : ∃ z, ZoneAt MI s k z :=
  ⟨_, inUse, zoneOf_mem MI s k inUse, (orgOf_eq MI s inUse).symm, (clOf_eq MI s inUse).symm, (cutsAt_eq MI s inUse).symm, rfl⟩

theorem zone_at_of_mem (mem : z ∈ (dataOf MI s).zones) : ∃ k, ZoneAt MI s k z := by
  simp only [dataOf, List.mem_map] at mem
  obtain ⟨⟨_, k⟩, isRow, rfl⟩ := mem
  have inUse := (List.mem_zipIdx' isRow).1
  obtain rfl : _ = (zoneRows MI s)[k] := (List.mem_zipIdx' isRow).2
  exact ⟨k, inUse, zoneOf_mem MI s k inUse, (orgOf_eq MI s inUse).symm, (clOf_eq MI s inUse).symm, (cutsAt_eq MI s inUse).symm, rfl⟩

theorem Tables.loaded (tables : Tables MI udp loads s) (inUse : handle.val < (zoneRows MI s).length) : ∃ zone, (handle, zone) ∈ loads.zones := by
  rw [tables.count] at inUse
  have same : handle = loads.zones[handle.val].1 := (UScalar.eq_of_val_eq (tables.handles (List.getElem?_eq_getElem inUse))).symm
  refine ⟨loads.zones[handle.val].2, ?_⟩
  rw [show (handle, loads.zones[handle.val].2) = loads.zones[handle.val] from Prod.ext same rfl]
  exact List.getElem_mem inUse

theorem Tables.named_iff (tables : Tables MI udp loads s) : Named loads (dataOf MI s) handle z ↔ ZoneAt MI s handle.val z := by
  constructor
  · rintro ⟨mem, zone, isZone, origin, rclass⟩
    obtain ⟨k, at_⟩ := zone_at_of_mem mem
    obtain ⟨inUse, origin', rclass'⟩ := tables.loaded_at isZone
    obtain ⟨_, good, _⟩ := tables.good
    have same : k = handle.val := by
      by_contra ne
      exact (base_of MI (good.toW MI none)).distinct _ _ at_.inUse inUse ne (at_.rclass.symm.trans (rclass.symm.trans rclass'))
        (by rw [← at_.origin, ← origin, origin']; exact eqv_refl _)
    exact same ▸ at_
  · intro at_
    obtain ⟨zone, isZone⟩ := tables.loaded at_.inUse
    obtain ⟨-, origin, rclass⟩ := tables.loaded_at isZone
    exact ⟨at_.mem, zone, isZone, origin.trans at_.origin.symm, rclass.trans at_.rclass.symm⟩

end DnsLoaded
