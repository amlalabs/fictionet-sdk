import DnsEngine.Lemmas.Responder.Lookup.Full.Asks
import DnsEngine.Lemmas.Responder.Lookup.Full.Kept
import DnsEngine.Lemmas.Responder.Lookup.Sets.Base

/-! # The records that a server holds beside those of one zone

A server holds the records of all its zones. `Stocked` says what one zone may leave to the others: NS and DS records where one zone ends and the next
begins. The store keeps it (`stocked_of`). -/

open Aeneas Aeneas.Std fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupChain DnsResponderLookupSets DnsResponderLookupExact

set_option autoImplicit false

namespace DnsResponderFull

structure Stocked (zones : List HeldZone) (held : List Dns.RR) : Prop where
  kept : WellKept zones
  formed : Formed zones
  /-- A zone that has one record of an RRset has them all (RFC 2181, section 5). -/
  shared : ∀ z ∈ zones, ∀ a ∈ z.2.2, ∀ b ∈ held, Dns.SameRRSet a b → ∃ c ∈ z.2.2, Dns.SameRR c b
  /-- A record of a name that the zone contains is in the zone, but for the NS and DS records of its origin, which the zone above has too. -/
  elsewhere : ∀ z ∈ zones, ∀ n, z.1.Contains n → ∀ b ∈ held, b.rclass = z.2.1 → Dns.Name.Equiv b.name n →
    b ∈ z.2.2 ∨ Dns.Name.Equiv b.name z.1.origin ∧ (b.type.val = Dns.RRType.ns ∨ b.type.val = 43)

theorem stocked_of {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {config : responder.Config}
    {s : responder.Server M Z R B O S X} (good : StoreGood MI config s) : Stocked (dataOf MI s).zones (dataOf MI s).held where
  kept := wellKept_of good
  formed := formed_of good
  shared z isZone a memA b memB same := by
    obtain ⟨p, inUse, rfl⟩ := mem_zones MI s isZone
    obtain ⟨j, inRows, row⟩ := held_row MI good memB
    by_cases here : ((recordRows MI s)[j]).zone.val = p
    · exact ⟨b, here ▸ row.mem, DnsResponderStore.sameRR_refl b⟩
    · exact (good.rrsets p _ inUse row.zone_lt (Ne.symm here) a memA b row.mem same).2
  elsewhere z isZone n inZone b mem rclass owner := by
    obtain ⟨p, inUse, rfl⟩ := mem_zones MI s isZone
    obtain ⟨j, inRows, row⟩ := held_row MI good mem
    by_cases here : ((recordRows MI s)[j]).zone.val = p
    · exact .inl (here ▸ row.mem)
    · exact .inr (other_zone_at MI good p _ inUse row.zone_lt here inZone row.mem rclass owner)

/-- No zone has a record of a name that is in a zone but does not exist there. -/
theorem Stocked.nowhere {zones : List HeldZone} {held : List Dns.RR} (stocked : Stocked zones held) {z : HeldZone} (isZone : z ∈ zones)
    {n : Dns.Name} (inZone : z.1.Contains n) (absent : ¬ z.1.NameExists z.2.1 z.2.2 n) {b : Dns.RR} (mem : b ∈ held) (rclass : b.rclass = z.2.1) :
    ¬ Dns.Name.Equiv b.name n := fun owner => by
  have rules := stocked.kept.rules z isZone
  rcases stocked.elsewhere z isZone n inZone b mem rclass owner with here | ⟨atOrigin, -⟩
  · exact absent (exists_of_owner rules here owner)
  · obtain ⟨-, ⟨ns, isHere, nsOwner, -⟩, -⟩ := rules.zone_structure
    exact absent (exists_of_owner rules isHere (nsOwner.trans (atOrigin.symm.trans owner)))

end DnsResponderFull
