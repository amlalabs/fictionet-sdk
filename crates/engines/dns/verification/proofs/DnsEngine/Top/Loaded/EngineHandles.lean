import DnsEngine.Top.Loaded.Handles
import DnsEngine.Top.Loaded.Tables

/-! # The server that runs gives each zone a handle of its own -/

set_option autoImplicit false

namespace DnsLoaded

variable {M Z R B O S X : Type} {MI : fictionet_engine_dns.responder.Memory M Z R B O S X}

/-- The handle of a zone is its place among the zones. -/
theorem engine_tells_zones_apart (hlaw : DnsResponderArena.MemoryLawful MI) : TellsZonesApart (engine MI) := by
  intro _ _ loads _ given
  refine List.nodup_iff_getElem?_ne_getElem?.mpr fun i j less inside same => ?_
  have place {k : Nat} (inside : k < loads.zones.length) : loads.zones[k].1.val = k :=
    (tables hlaw given).handles (List.getElem?_eq_getElem inside)
  simp only [List.length_map] at inside
  simp only [List.getElem?_map, List.getElem?_eq_getElem inside, List.getElem?_eq_getElem (less.trans inside), Option.map_some,
    Option.some.injEq] at same
  have := place inside
  rw [← same, place (less.trans inside)] at this
  omega

end DnsLoaded
