import DnsEngine.Lemmas.Responder.Lookup.Absent.Base
import DnsEngine.Lemmas.Responder.Lookup.Full.Saying
import DnsWork.Tables.Names

/-! # The octets that a record of the tables takes in a reply

Its owner's name and its data are copied. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupBuilt

set_option autoImplicit false

namespace DnsWork

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {config : responder.Config}

structure RowsCopied (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) : Prop where
  row : ∀ i row c, i < s.records_len → (Counted.responder.store.Server.record MI s i).run = ok (row, c) → copied row ≤ 65790
  /-- The data of a SOA record is two names and five numbers. -/
  soa : ∀ z zone row c c', z < s.zones_len → (Counted.responder.store.Server.zone MI s z).run = ok (zone, c) →
    (Counted.responder.store.Server.record MI s zone.soa).run = ok (row, c') → copied row ≤ 785

theorem rows_copied (hlaw : DnsResponderArena.MemoryLawful MI) {s : responder.Server M Z R B O S X} (good : StoreGood MI config s) :
    RowsCopied MI s where
  row i row c inUse read := by
    obtain ⟨_, _, read', rowOk⟩ := row_view MI hlaw (good.toW MI none) i inUse
    obtain rfl := DnsEffect.Lib.ok_inj (read'.symm.trans ((Counted.responder.store.Server.record.erase MI s i row).mpr ⟨c, read⟩))
    have := DnsResponderFull.owner_short rowOk
    have := rowOk.rdlen
    unfold copied
    omega
  soa z zone row c c' inUse readZone read := by
    have goodW := good.toW MI none
    obtain ⟨inZones, readZone'⟩ := zone_view MI hlaw goodW z inUse
    obtain rfl := DnsEffect.Lib.ok_inj (readZone'.symm.trans ((Counted.responder.store.Server.zone.erase MI s z zone).mpr ⟨c, readZone⟩))
    obtain ⟨_, isSoa⟩ := (good.zoneRowsOk z.val inZones).soa
    obtain ⟨inRows, isRow⟩ := List.getElem?_eq_some_iff.mp isSoa.row_eq
    obtain ⟨_, _, read', rowOk⟩ := row_view MI hlaw goodW _ (by rwa [recordRows_length MI goodW] at inRows)
    obtain rfl := DnsEffect.Lib.ok_inj (read'.symm.trans ((Counted.responder.store.Server.record.erase MI s _ row).mpr ⟨c', read⟩))
    obtain ⟨mname, rname, _, _, _, _, _, rdata⟩ :=
      DnsResponderLookupAbsent.soa_rdata rowOk good.sizes.octets (isRow ▸ isSoa.kind_soa)
    obtain ⟨-, -, fits, -⟩ := (rowOk_rrFits rowOk good.sizes.octets).1
    rw [rdata, (rrOf_fields rowOk.rr).1, fin16_val, isRow, isSoa.kind_soa, Dns.RRType.soa, DnsResponderLookupAbsent.rdataFormat_soa] at fits
    obtain ⟨mnameShort, rnameShort⟩ : mname.flat.length ≤ 255 ∧ rname.flat.length ≤ 255 := by
      simp only [Dns.Wire.length_flat]; exact ⟨fits.1.2, fits.2.2⟩
    have length := rowOk_dataLength rowOk good.sizes.octets
    have := DnsResponderFull.owner_short rowOk
    simp only [rdata, Dns.flatRData, List.length_append, List.length_flatMap, Dns.Wire.length_beBytes, List.map_const',
      List.sum_replicate, smul_eq_mul, List.length_cons, List.length_nil] at length
    unfold copied
    omega

end DnsWork
