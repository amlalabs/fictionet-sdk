import DnsEngine.Effect.Lib.Climb
import DnsEngine.Effect.Responder.Resolve.ServesCut
import DnsEngine.Effect.Responder.Resolve.Usable
import DnsEngine.Lemmas.Names.Anywhere
import DnsEngine.Lemmas.Responder.Lookup.Returns.CutOf
import DnsEngine.Lemmas.Responder.Store.AddZone1

/-! # `usable` returns

It searches for the cut above an address record, and then goes over the record rows once
for a name server of a cut that has the address. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore
open DnsEffect.Responder.Store (Scan)
open DnsEffect.Responder.Resolve (ServesCut ServesCut.At serves_cut_effect usable_effect)

namespace DnsResponderLookupReturns
variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {config : responder.Config}

private theorem serves_cut_returns (hlaw : DnsResponderArena.MemoryLawful MI) {s : responder.Server M Z R B O S X}
    (good : StoreGood MI config s) {row : responder.RecordRow} (inUse : row.zone.val < s.zones_len.val) :
    ∃ serves, responder.resolve.Server.serves_cut MI s row = ok serves := by
  obtain ⟨oc, octets, same⟩ := octets_ok MI hlaw s
  have ⟨_, walk⟩ := DnsEffect.Lib.climb (n := s.records_len.val) (motive := fun i => ∃ serves, ServesCut MI s row i serves)
    (by scalar_tac) (fun _ past => ⟨_, .done past⟩)
    (fun i next lt succ ⟨_, rest⟩ => by
      obtain ⟨_, y, read, stored⟩ := row_view MI hlaw (good.toW MI none) i lt
      obtain ⟨serves, at_⟩ : ∃ serves, ServesCut.At MI s row i serves := by
        by_cases isNs : ((recordRows MI s)[i.val]).zone = row.zone ∧ ((recordRows MI s)[i.val]).kind = responder.store.NS
        · obtain ⟨names, target⟩ := DnsEngineNames.same_name_returns oc oc ((recordRows MI s)[i.val]).data row.owner
          cases names with
          | false => exact ⟨_, .elsewhere read isNs octets target⟩
          | true =>
            obtain ⟨_, cut⟩ := is_cut_returns hlaw (good.toW MI none) inUse stored.owner.1 (drop_of_nameAt oc same stored.owner)
            exact ⟨_, .target read isNs octets target cut⟩
        · exact ⟨_, .other read isNs⟩
      cases serves with
      | false => exact ⟨_, .next lt at_ succ rest⟩
      | true => exact ⟨_, .found lt ⟨rfl, at_⟩⟩) 0#usize
  exact ⟨_, (serves_cut_effect ..).mpr walk⟩

theorem usable_returns (hlaw : DnsResponderArena.MemoryLawful MI) {s : responder.Server M Z R B O S X}
    (good : StoreGood MI config s) {row : responder.RecordRow} {y : Dns.RR}
    (stored : RowOk (octetsOf MI s) s.octets_len.val (zoneRows MI s) row y) :
    ∃ usable, responder.resolve.Server.usable MI s row = ok usable := by
  have inUse : row.zone.val < s.zones_len.val := by
    simpa only [zoneRows_length MI (good.toW MI none)] using zone_lt stored
  obtain ⟨oc, octets, same⟩ := octets_ok MI hlaw s
  obtain ⟨found, cut⟩ := cut_of_returns hlaw (good.toW MI none) inUse stored.owner.1 (drop_of_nameAt oc same stored.owner)
  cases found with
  | none => exact ⟨_, (usable_effect ..).mpr (.noCut octets cut)⟩
  | some _ =>
    obtain ⟨_, serves⟩ := serves_cut_returns hlaw good inUse
    exact ⟨_, (usable_effect ..).mpr (.cut octets cut serves)⟩

end DnsResponderLookupReturns
