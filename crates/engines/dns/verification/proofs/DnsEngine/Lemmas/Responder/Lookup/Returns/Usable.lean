import DnsEngine.Effect.Lib.Climb
import DnsEngine.Effect.Responder.Resolve.ServesCut
import DnsEngine.Effect.Responder.Resolve.Usable
import DnsEngine.Lemmas.Names.Anywhere
import DnsEngine.Lemmas.Responder.Lookup.Returns.CutOf
import DnsEngine.Lemmas.Responder.Lookup.Returns.Searches
import DnsEngine.Lemmas.Responder.Store.CutPartner

/-! # `usable` returns

It searches for the zone of a name and the cut above it, and then goes over the record rows once
for a name server of a cut that has the name. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore
open DnsEffect.Responder.Store (Scan)
open DnsEffect.Responder.Resolve (ServesCut ServesCut.At serves_cut_effect usable_effect)

namespace DnsResponderLookupReturns
variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {config : responder.Config}

private theorem serves_cut_returns (hlaw : DnsResponderArena.MemoryLawful MI) {s : responder.Server M Z R B O S X}
    (good : StoreGood MI config s) {z : Usize} (inUse : z.val < s.zones_len.val) (x : Slice U8) (a : Usize) :
    ∃ serves, responder.resolve.Server.serves_cut MI s z x a = ok serves := by
  obtain ⟨oc, octets, same⟩ := octets_ok MI hlaw s
  have ⟨_, walk⟩ := DnsEffect.Lib.climb (n := s.records_len.val) (motive := fun i => ∃ serves, ServesCut MI s z x a i serves)
    (by scalar_tac) (fun _ past => ⟨_, .done past⟩)
    (fun i next lt succ ⟨_, rest⟩ => by
      obtain ⟨_, y, read, stored⟩ := row_view MI hlaw (good.toW MI none) i lt
      obtain ⟨serves, at_⟩ : ∃ serves, ServesCut.At MI s z x a i serves := by
        by_cases isNs : ((recordRows MI s)[i.val]).zone = z ∧ ((recordRows MI s)[i.val]).kind = responder.store.NS
        · obtain ⟨names, target⟩ := DnsEngineNames.same_name_returns oc x ((recordRows MI s)[i.val]).data a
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
    (good : StoreGood MI config s) {rp : responder.write.Reply} {t : Usize} {host : Dns.Name} (valid : host.Valid)
    (staged : DnsResponderLookupExact.StagedName MI s rp t host) (cls : U16) :
    ∃ usable, responder.resolve.Server.usable MI s t cls = ok usable := by
  obtain ⟨_, x, ready⟩ := good.sizes.arenas
  have view := ready.stage_ref
  have most := ready.stage_max
  obtain ⟨_, here⟩ := DnsResponderLookupBuilt.drop_of_at (staged _ view)
  obtain ⟨best, zone⟩ := best_zone_returns hlaw good cls (x := x) (by omega) t
  cases best with
  | none => exact ⟨_, (usable_effect ..).mpr (.noZone view zone)⟩
  | some z =>
    have inUse : z.val < s.zones_len.val := by
      simpa only [zoneRows_length MI (good.toW MI none)] using
        ((best_zone_max MI hlaw (good.toW MI none) _ _ _ _ valid here _ _ zone).1 z rfl).lt
    obtain ⟨found, cut⟩ := cut_of_returns hlaw (good.toW MI none) inUse valid here
    cases found with
    | none => exact ⟨_, (usable_effect ..).mpr (.noCut view zone cut)⟩
    | some _ =>
      obtain ⟨_, serves⟩ := serves_cut_returns hlaw good inUse x t
      exact ⟨_, (usable_effect ..).mpr (.cut view zone cut serves)⟩

end DnsResponderLookupReturns
