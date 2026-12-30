import DnsEngine.Lemmas.Responder.Store.AddZone3
import DnsEngine.Top.Loaded.PlaceRefused
import DnsEngine.Top.Loaded.StagedRefused
import DnsEngine.Top.Loaded.Tables

/-! # Why `add_zone` refuses a zone

It has faults of its own, no place among the other zones, a blocked name above it or another TTL for its NS records, or a table is full. Its own NS
record is added last, to a zone that has only an SOA record and NS records, so `add_record` can refuse it for fewer reasons than another. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderTakes
open DnsEffect.Names (nameBytes nameBytes_length)
open DnsEffect.Responder.Store (soaOctets dataOctets)
open DnsResponderStoreShare (below_anti)

set_option autoImplicit false

namespace DnsLoaded

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {config : responder.Config} {s s' : responder.Server M Z R B O S X}
  {zone : responder.store.Zone} {on : Dns.Name} {why : responder.Refusal}

/-- Why the server `s` refuses a zone at `on`. -/
inductive ZoneRefused (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (zone : responder.store.Zone) (on : Dns.Name) :
    responder.Refusal → Prop
  | noZone (wrong : ¬ IsZone zone) : ZoneRefused MI s zone on .Data
  | blocked {m : Dns.Name} (mem : m ∈ blockedNames MI s) (below : Dns.Name.AtOrBelow on m) : ZoneRefused MI s zone on .Blocked
  | place {why : responder.Refusal} (fault : PlaceFault MI s on (fin16 zone.class) why) : ZoneRefused MI s zone on why
  | ttl {x : Dns.RR} (mem : x ∈ (dataOf MI s).held) (rclass : x.rclass = fin16 zone.class) (isNs : x.type.val = Dns.RRType.ns)
      (owner : Dns.Name.Equiv x.name on) (other : x.ttlRaw ≠ fin32 zone.name_server_ttl_s) : ZoneRefused MI s zone on .Ttl
  | zones (full : (listOf MI.coreconvertAsRefSelf_ZonesSliceZoneRowInst s.arenas.zones).length ≤ s.zones_len.val) :
      ZoneRefused MI s zone on .NoRoom
  | rows {outer : Option Usize} (placed : PlacedZone MI s on zone.class zone.soa_ttl_s outer)
      (full : (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst s.arenas.records).length <
        s.records_len.val + 3 + (cutsTo MI s zone.class outer on s.records_len.val).length) : ZoneRefused MI s zone on .NoRoom
  | octets (full : (octetsOf MI s).length <
      s.octets_len.val + (2 * on.flat.length + (soaOctets zone.soa).length + (dataOctets (.Ns zone.name_server)).length)) :
      ZoneRefused MI s zone on .NoRoom

/-- `zone_rows` refuses an SOA record that is no RR or that does not fit. -/
theorem zone_rows_refused (hlaw : DnsResponderArena.MemoryLawful MI) (good : StoreGoodW MI none config s) (named : IsName zone.origin on)
    (rclass : DnsEffect.Responder.Store.DataClass zone.class.val) {z : Usize}
    (run : responder.store.Server.zone_rows MI s z (nameBytes zone.origin) zone.class zone.soa_ttl_s zone.soa = ok (.Err why, s')) :
    ZoneRefused MI s zone on why := by
  have owner : on.flat.length = (nameBytes zone.origin).length := by rw [← named.2]; simp [wireOf]
  obtain ⟨written, s1, wrote⟩ := DnsEffect.Responder.Store.zone_rows_wrote MI run
  cases written with
  | Err e =>
    obtain ⟨⟨⟩, rfl⟩ := Prod.mk.inj (DnsEffect.Lib.ok_inj ((DnsEffect.Responder.Store.zone_rows_refused MI wrote ..).symm.trans run))
    obtain ⟨rfl, long⟩ := (wrote_refused MI hlaw good (DnsEffect.Responder.Store.write_soa_fills zone.soa) wrote).resolve_right (·.2)
    exact .octets (by omega)
  | Ok len =>
    have kept := wrote_kept MI hlaw good (DnsEffect.Responder.Store.write_soa_fills zone.soa) wrote
    obtain ⟨data, isData, front⟩ := wrote_front MI hlaw (DnsEffect.Responder.Store.write_soa_fills zone.soa) wrote
    have length : data.length = (soaOctets zone.soa).length := congrArg List.length isData
    have cap := kept.octets_length
    have mark := congrArg UScalar.val kept.octets_len
    cases (DnsEffect.Responder.Store.zone_rows_effect MI wrote front ..).mp run with
    | originFails first =>
      obtain ⟨rfl, full⟩ := append_misfit hlaw first
      exact .octets (by omega)
    | soaFails first second =>
      obtain ⟨rfl, full⟩ := second_misfit hlaw first second
      exact .octets (by omega)
    | notEncodable appended encode =>
      obtain ⟨first, second⟩ := appended
      refine .noZone fun is => ?_
      obtain ⟨_, reads⟩ := is.soa
      have fits := reads.fits
      rw [fin16_val] at fits
      refine not_encodable hlaw (good_of_kept MI good kept) named.1 named.2 (by rw [SOA_val]; constructor <;> decide) rclass.ne_any
        first second encode ?_ (isData ▸ reads.flat) (by rw [SOA_val]; exact fits)
      rw [length]
      simp [soaOctets, DnsEffect.Names.nameBytes_val]
      omega

/-- `add_record` refuses the NS record of the new zone only if its data is wrong, if the name is blocked, for the TTL or for want of octets. -/
theorem made_refused (hlaw : DnsResponderArena.MemoryLawful MI) (good : StoreGoodW MI none config s) (named : IsName zone.origin on)
    {s2 : responder.Server M Z R B O S X} {origin : Slice U8} {outer : Option Usize}
    (made : MadeZone MI config s s2 origin on zone.class zone.soa_ttl_s zone.soa outer)
    (run : responder.store.Server.add_record MI s2 s.zones_len (DnsEffect.Responder.Store.AddZone.ns zone) = ok (.Err why, s')) :
    ZoneRefused MI s zone on why := by
  obtain ⟨inUse, org, cls⟩ := made.apex MI (zoneRows_length MI good)
  obtain ⟨-, _, isTxt, -⟩ | refused := add_record_refused hlaw made.good made.cuts named (DnsEffect.Responder.Store.ns_kind zone.name_server) run
  · cases isTxt
  have isNs {r : Dns.RR} (type : r.type = fin16 responder.store.NS) : r.type.val = 2 := by rw [type, fin16_val, NS_val]
  cases refused with
  | noZone none => omega
  | noRR _ none =>
    refine .noZone fun is => none ?_
    rw [cls]
    obtain ⟨_, reads⟩ := is.nameServer
    exact { read := ⟨_, by rw [← nameOf_eq named, show responder.store.NS = 2#u16 from UScalar.eq_of_val_eq NS_val]; exact reads⟩
            type := by rw [NS_val]; constructor <;> decide
            notSoa := by rw [NS_val]; decide
            short := by simp [wireOf, dataOctets, DnsEffect.Names.nameBytes_val]
            ttl := is.serverTtl }
  | rows full => have := made.spare; simp [rowsOf, DnsEffect.Responder.Store.NS_eq] at full; omega
  | octets full =>
    have mark := made.octets_len
    rw [made.room.octets] at full
    simp only [wireOf, List.length_map] at full
    exact .octets (by omega)
  | @fault r _ _ is fault =>
    have type := isNs is.type
    cases fault with
    | blocked mem below => exact .blocked (made.room.names MI good made.octets ▸ mem) (is.owner ▸ below)
    | outside noPlace =>
      -- the zone is the lowest one at its own origin
      exfalso
      cases noPlace with
      | notIn out =>
        have atOrigin : r.name = orgOf MI s2 s.zones_len.val := is.owner.trans org.symm
        exact out ⟨is.rclass, .inl ⟨by omega, atOrigin ▸ below_refl _, fun _ _ _ under => atOrigin ▸ under⟩⟩
      | noCut isDs => omega
      | notDelegated _ _ _ _ isCut higher =>
        rw [cutsAt_of MI s2 inUse] at isCut
        obtain ⟨_, source⟩ := (cutsOf_source _ _).source _ isCut
        obtain rfl := source.name_eq
        rw [is.owner] at higher
        exact higher.2 (below_anti higher.1 (org ▸ source.below))
    | conflict mem _ clash =>
      -- an NS record clashes with no NS record and not with the SOA record
      exfalso
      have none {a b : Dns.RR} (typeA : a.type.val = Dns.RRType.soa ∨ a.type.val = Dns.RRType.ns)
          (typeB : b.type.val = Dns.RRType.soa ∨ b.type.val = Dns.RRType.ns) : ¬ Clash (orgOf MI s2 s.zones_len.val) a b := by
        simp only [Dns.RRType.soa, Dns.RRType.ns] at typeA typeB
        rintro (⟨is : _ = 5⟩ | ⟨is⟩ | ⟨is⟩ | ⟨is⟩ | ⟨-, -, is⟩ | ⟨-, -, is⟩) <;> omega
      exact clash.elim (none (made.types _ mem) (.inr type)) (none (.inr type) (made.types _ mem))
    | ttl _ mem same other =>
      obtain ⟨owner, rclass, sameType, -⟩ := sameRRSet_iff.mp same
      obtain ⟨x, isSoa, took⟩ := made.held
      obtain old | rfl := took.new _ (mem_held MI mem)
      · exact .ttl old (rclass.trans (is.rclass.trans cls)) (sameType ▸ type) (is.owner ▸ owner) (is.ttlRaw ▸ other)
      · rw [← sameType, isSoa.type, fin16_val, SOA_val] at type
        cases type

theorem add_zone_refused (hlaw : DnsResponderArena.MemoryLawful MI) (good : StoreGood MI config s) (named : IsName zone.origin on)
    (run : responder.store.Server.add_zone MI s zone = ok (.Err why, s')) : ZoneRefused MI s zone on why := by
  have goodW := good.toW MI none
  cases (DnsEffect.Responder.Store.add_zone_effect MI s zone _ s').mp run with
  | data bad => exact .noZone fun is => bad ⟨is.rclass, is.soaTtl⟩
  | blocked _ isBlocked =>
    obtain ⟨_, run, clear⟩ := is_blocked_spec MI hlaw goodW (nameBytes zone.origin) 0#usize on [] named.1 (by simpa [wireOf] using named.2)
    obtain rfl := DnsEffect.Lib.ok_inj (run.symm.trans isBlocked)
    have found := mt clear.mpr (by simp)
    simp only [not_forall, not_not] at found
    obtain ⟨row, mem, m, isName, below⟩ := found
    exact .blocked ((mem_blockedNames MI goodW).mpr ⟨row, mem, isName⟩) below
  | misplaced _ _ place => exact .place (zone_place_refused hlaw goodW named.1 named.2 place)
  | noRoom placed room =>
    obtain ⟨_, cut, fits⟩ := zone_room MI room
    have full := mt fits.mpr (by simp)
    rw [cut_rows_spec MI hlaw goodW _ _ _ on named.1 (by simpa [wireOf] using named.2) _ cut, not_and_or, not_lt, not_le] at full
    exact full.elim .zones (.rows (placed_zone MI hlaw good named.1 named.2 placed))
  | rowsFail placed _ rows => exact zone_rows_refused hlaw goodW named (placed_zone MI hlaw good named.1 named.2 placed).rclass rows
  | nsFails placed room made add _ => exact made_refused hlaw goodW named (made_zone MI hlaw good named.1 named.2 placed room made) add

end DnsLoaded
