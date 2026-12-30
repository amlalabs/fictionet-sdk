import DnsEngine.Lemmas.Responder.Lookup.Absent.Base
import DnsEngine.Lemmas.Responder.Lookup.Returns.Add
import DnsEngine.Lemmas.Responder.Lookup.Returns.ReplyRows

/-! # `negative` returns

It reads the zone's SOA record, adds it to the authority section and writes its TTL. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupBuilt
open DnsNameWire (usize_at)
open DnsEffect.Responder.Resolve (Negative.Soa negative_effect)

namespace DnsResponderLookupReturns
variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {config : responder.Config} {s : responder.Server M Z R B O S X}

/-- A zone in use has a SOA record, and its MINIMUM can be read. -/
theorem soa_returns (hlaw : DnsResponderArena.MemoryLawful MI) (good : StoreGood MI config s) {z : Usize} (inUse : z.val < s.zones_len.val) :
    ∃ zone row minimum, Negative.Soa MI s z zone row minimum ∧ zone.soa.val < s.records_len.val := by
  have goodW := good.toW MI none
  obtain ⟨inZones, zone⟩ := zone_view MI hlaw goodW z inUse
  obtain ⟨row, isSoa⟩ := (good.zoneRowsOk z.val inZones).soa
  obtain ⟨inRows, isRow⟩ := List.getElem?_eq_some_iff.mp isSoa.row_eq
  have soaInUse : ((zoneRows MI s)[z.val]'inZones).soa.val < s.records_len.val := by rwa [recordRows_length MI goodW] at inRows
  obtain ⟨_, y, read, stored⟩ := row_view MI hlaw goodW _ soaInUse
  rw [isRow] at read stored
  obtain ⟨oc, octets, same⟩ := octets_ok MI hlaw s
  have inOctets := stored.data.trans good.sizes.octets
  obtain ⟨_, _, _, _, _, _, _, data⟩ := DnsResponderLookupAbsent.soa_rdata stored good.sizes.octets isSoa.kind_soa
  obtain ⟨four, -⟩ := DnsResponderLookupAbsent.soa_minimum_at (stored.flat.trans (congrArg _ data)) inOctets
  rw [same, wireOf_length] at inOctets
  have counted := oc.property
  obtain ⟨last, isLast⟩ := usize_at (row.data.val + row.data_len.val - 4) (by omega)
  obtain ⟨minimum, isMinimum, -⟩ := DnsResponderLookupAbsent.be32_spec oc last (by omega)
  exact ⟨_, row, minimum, .mk zone read octets (by omega) (by omega) isMinimum, soaInUse⟩

theorem negative_returns (hlaw : DnsResponderArena.MemoryLawful MI) {held : List Dns.RR} {phase : responder.resolve.Part}
    {rp : responder.write.Reply} (inv : Inv MI config held phase s rp) (before : rank phase ≤ rank .Authority) {z : Usize}
    (inUse : z.val < s.zones_len.val) (rcode : U16) :
    ∃ r s' rp', responder.resolve.Server.negative MI s rp z rcode = ok (r, s', rp') := by
  obtain ⟨zone, row, minimum, soa, soaInUse⟩ := soa_returns hlaw inv.good inUse
  obtain ⟨L, rows⟩ := inv.rows
  have built : Built MI s { rp with rcode } L := rows.built.withHead rfl rfl rfl rfl rfl rfl
  obtain ⟨r, s1, rp1, add⟩ := add_returns hlaw inv.good built .Authority .Own nofun soaInUse
  cases r with
  | Err => exact ⟨_, _, _, (negative_effect ..).mpr (.full soa add)⟩
  | Ok d =>
  obtain ⟨_, _, added⟩ := (add_built MI hlaw inv.good _ L .Authority _ .Own [] soaInUse built (open_mono rows.isOpen before) nofun add).on_ok d rfl
  obtain ⟨st, sections, at_⟩ := id added.built
  have one := at_.authorities_len
  have fit := at_.sections_fit
  simp only [Secs.add, List.length_append, List.length_singleton] at one
  obtain ⟨n, isLast⟩ := usize_at (rp1.answers.val + rp1.authorities.val - 1) (by scalar_tac)
  obtain ⟨record, _, readRow, -⟩ := reply_row added.built at_.stage_ref (n := n) (.inl (by omega))
  obtain ⟨_, _, view⟩ := hlaw.sections s1.arenas.sections
  exact ⟨_, _, _, (negative_effect ..).mpr (.added soa add (by scalar_tac) (by omega) readRow
    ((DnsEffect.Responder.Write.put_effect MI ..).mpr (.stored view.as_mut (by
      have same := view.as_ref
      rw [at_.sections_ref, ok.injEq] at same
      rw [← same]; omega))))⟩

end DnsResponderLookupReturns
