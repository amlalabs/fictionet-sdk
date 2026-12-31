import DnsEngine.Lemmas.Responder.Lookup.Absent.Base
import DnsEngine.Lemmas.Responder.Lookup.Chain.OneAlias

/-! # What the store keeps, said of its zones

The rules for the data of the zones (`wellKept_of`), and the form of the data of a DNAME and of an SOA (`formed_of`). -/

open Aeneas Aeneas.Std fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupChain

set_option autoImplicit false

namespace DnsResponderFull

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {config : responder.Config} {s : responder.Server M Z R B O S X}

theorem wellKept_of (good : StoreGood MI config s) : WellKept (dataOf MI s).zones := by
  refine ⟨good.zones, fun z mem z' mem' rclass n here there => ?_⟩
  obtain ⟨p, inUse, rfl⟩ := DnsResponderLookupExact.mem_zones MI s mem'
  exact zone_unique MI good mem p inUse rclass here there

/-- The data of a CNAME is one name (RFC 1035, section 3.3.1), and so is that of a DNAME (RFC 6672, section 2.1). That of an SOA has its seven
fields (RFC 1035, section 3.3.13). -/
structure Formed (zones : List HeldZone) : Prop where
  cname : ∀ z ∈ zones, ∀ y ∈ z.2.2, y.type.val = Dns.RRType.cname → ∃ target, y.rdata = .cname target ∧ target.Valid
  dname : ∀ z ∈ zones, ∀ y ∈ z.2.2, y.type.val = 39 → ∃ target, y.rdata = .fields [] [target] []
  soa : ∀ z ∈ zones, ∀ y ∈ z.2.2, y.type.val = Dns.RRType.soa →
    ∃ primary mailbox serial refresh retry expire minimum, y.rdata = .soa primary mailbox serial refresh retry expire minimum

/-- An RR of a zone stands in a row that the server holds, with the RR's TYPE. -/
theorem row_of (good : StoreGood MI config s) {z : HeldZone} (isZone : z ∈ (dataOf MI s).zones) {y : Dns.RR} (mem : y ∈ z.2.2) :
    ∃ row ∈ recordRows MI s, RowOk (octetsOf MI s) s.octets_len.val (zoneRows MI s) row y ∧ row.kind.val = y.type.val := by
  obtain ⟨p, _, rfl⟩ := DnsResponderLookupExact.mem_zones MI s isZone
  obtain ⟨j, inUse, _, rr⟩ := (DnsResponderStore.mem_zoneRRs MI s _ y).mp mem
  obtain ⟨_, ok_⟩ := good.rows _ (List.getElem_mem inUse)
  obtain rfl := Option.some.inj (rr.symm.trans ok_.rr)
  exact ⟨_, List.getElem_mem inUse, ok_, by rw [(rrOf_fields rr).1, fin16_val]⟩

theorem formed_of (good : StoreGood MI config s) : Formed (dataOf MI s).zones := by
  constructor
  · intro z isZone y mem type
    obtain ⟨r, -, ok_, kind⟩ := row_of good isZone mem
    obtain ⟨target, rdata, valid, -⟩ :=
      DnsResponderLookupBuilt.cname_target ok_ good.sizes.octets (UScalar.eq_of_val_eq (by rw [kind, type, CNAME_val]; rfl))
    exact ⟨target, rdata, valid⟩
  · intro z isZone y mem type
    obtain ⟨r, -, ok_, kind⟩ := row_of good isZone mem
    obtain ⟨target, rdata, -⟩ := DnsResponderLookupBuilt.dname_target ok_ good.sizes.octets (UScalar.eq_of_val_eq (by rw [kind, type, DNAME_val]))
    exact ⟨target, rdata⟩
  · intro z isZone y mem type
    obtain ⟨r, -, ok_, kind⟩ := row_of good isZone mem
    exact DnsResponderLookupAbsent.soa_rdata ok_ good.sizes.octets (kind.trans type)

end DnsResponderFull
