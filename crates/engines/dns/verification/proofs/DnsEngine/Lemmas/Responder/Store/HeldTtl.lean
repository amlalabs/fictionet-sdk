import DnsEngine.Lemmas.Responder.Store.Accepted
import DnsEngine.Lemmas.Responder.Store.CoveredType
import DnsEngine.Lemmas.Responder.Store.Push

/-! # The TTL of a record that is accepted

"The TTLs of all RRs in an RRSet must be the same" (RFC 2181, section 5.2), so `add_record` takes a record only with the TTL of the RRs that the
server holds of its RRset. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun

namespace DnsResponderStore

variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

/-- What the server holds of the RRset of a record that it accepts has the TTL of the record. -/
theorem held_ttl (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config} {s : responder.Server M Z R B O S X} {w : Option Nat}
    (hg : StoreGoodW MI w config s) {zone : Usize} (inUse : zone.val < (zoneRows MI s).length) {owner data : Slice U8} {kind : U16} {ttl : U32}
    {n : Dns.Name} (facts : RecordOkFacts MI s zone owner kind ttl data n) {x : Dns.RR}
    (read : RecordRR (clOf MI s zone.val) n kind ttl (wireOf data.val) x) :
    ∀ a ∈ (dataOf MI s).held, Dns.SameRRSet a x → a.ttlRaw = x.ttlRaw := by
  intro a mem same
  obtain ⟨cover, isCover, sameTtl⟩ := facts.ttls inUse
  obtain ⟨oc, octets, view⟩ := octets_ok MI hlaw s
  obtain ⟨r, isRow, isRR⟩ := List.mem_filterMap.mp mem
  obtain ⟨y, row⟩ := hg.rows r isRow
  obtain rfl := Option.some.inj (row.rr.symm.trans isRR)
  obtain ⟨j, inside, rfl⟩ := List.getElem_of_mem isRow
  obtain ⟨type, rclass, ttlRaw⟩ := rrOf_fields row.rr
  have set_ := sameRRSet_iff.mp same
  have isKind : ((recordRows MI s)[j]).kind = kind := fin16_inj (type.symm.trans (set_.type.trans read.type))
  have cls := set_.rclass.trans read.rclass
  have isClass : ((recordRows MI s)[j]).class = ((zoneRows MI s)[zone.val]).class := fin16_inj (by rw [← rclass, cls, clOf_eq MI s inUse])
  have fits := rowOk_fits row hg.sizes.octets
  rw [ttlRaw, read.ttlRaw]
  refine congrArg fin32 (sameTtl j inside y row.rr isClass isKind (read.owner ▸ set_.owner) fun oc' octets' => ?_)
  obtain rfl : oc = oc' := by simpa [octets] using octets'
  rw [isKind, isClass] at fits
  rw [(covered_iff (cls := ((zoneRows MI s)[zone.val]).class) (by rw [type, isKind]) read.type fits
    (by have := read.fits; rwa [clOf_eq MI s inUse, fin16_val] at this) (view ▸ at_of_slice row.flat)
    (atY := 0#usize) (by rw [read.flat]; exact Dns.Wire.at_whole _)).mpr set_.covered]
  exact isCover

end DnsResponderStore
