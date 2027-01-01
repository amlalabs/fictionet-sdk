import DnsEngine.Top.Loaded.Room
import DnsEngine.Top.Loaded.ZoneAt

/-! # A load is refused for the reason that the server gives -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore
open DnsEffect.Responder.Store (dataOctets)

set_option autoImplicit false

namespace DnsLoaded

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {limits : responder.Limits} {udp : Nat} {loads : Loads}
  {s s' : responder.Server M Z R B O S X} {why : responder.Refusal}

/-- The server gives a reason that is true, or there is no room. -/
theorem explained_err {T : Type} {fits : Prop} {Fault : responder.Refusal → Prop} (reason : why = .NoRoom ∧ ¬ fits ∨ why ≠ .NoRoom ∧ Fault why) :
    Explained (T := T) fits Fault (.Err why) := by
  obtain ⟨rfl, misfit⟩ | ⟨other, fault⟩ := reason
  · exact misfit
  · cases why <;> first | exact fault | exact (other rfl).elim

theorem IsRR.readable {cls : Fin (2 ^ 16)} {record : records.Record} (is : IsRR cls record) :
    Readable cls (nameOf record.owner) (typeOf record.data) record.ttl_s (wireOf (dataOctets record.data)) := by
  obtain ⟨⟨special, qtype⟩, ttl, -, short, read⟩ := is
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at special
  exact ⟨read, ⟨special.1, special.2.2.1, special.2.2.2.1, special.2.2.2.2, by omega⟩, special.2.1, by simpa [wireOf] using short, ttl⟩

theorem record_reason (hlaw : DnsResponderArena.MemoryLawful MI) (given : Given (engine MI) limits udp loads s) {handle : Usize}
    {record : records.Record} (owner : NameOk record.owner) (call : responder.store.Server.add_record MI s handle record = ok (.Err why, s')) :
    why = .NoRoom ∧ ¬ Fits limits (loads.zones.map Prod.snd) (loads.records.map Prod.snd ++ [record]) loads.blocked ∨
      why ≠ .NoRoom ∧ RecordFault loads (dataOf MI s) handle record why := by
  have tables := tables hlaw given
  have room := room_left hlaw given
  obtain ⟨_, good, _⟩ := tables.good
  obtain ⟨n, named⟩ := owner
  obtain ⟨rfl, texts, isTxt, text, mem, long⟩ | refused :=
    add_record_refused hlaw (good.toW MI none) (.of_good MI good) named (kind_typeOf _) call
  · exact .inr ⟨nofun, .noRR fun _ _ is => absurd (is.texts texts isTxt text mem) (by omega)⟩
  rw [← nameOf_eq named] at refused
  cases refused with
  | noZone none => exact .inr ⟨nofun, .noZone fun _ isZone => absurd (tables.loaded_at isZone).1 (by omega)⟩
  | noRR inUse none =>
    obtain ⟨_, isZone⟩ := tables.loaded inUse
    refine .inr ⟨nofun, .noRR fun cls same is => none ?_⟩
    rw [← (tables.loaded_at isZone).2.2, same _ isZone]
    exact is.readable
  | rows full =>
    refine .inl ⟨rfl, fun fits => ?_⟩
    have := fits.forRows
    have := rows_fit tables
    rw [room.records] at full
    have : recordRows record = rowsOfKind (typeOf record.data) := rfl
    simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton] at *
    omega
  | octets full =>
    refine .inl ⟨rfl, fun fits => ?_⟩
    have := fits.forOctets
    have taken := room.taken
    rw [room.octets, nameOf_eq named, name_length named] at full
    simp [octetsTaken, recordOctets, wireOf] at *
    omega
  | @fault r _ inUse is fault =>
    obtain ⟨z, at_⟩ := zone_at inUse
    have zone := tables.named_iff.mpr at_
    have stands : StandsFor z.2.1 record r := by
      rw [at_.rclass]
      exact ⟨is.owner, is.type, is.rclass, is.ttlRaw, is.read⟩
    cases fault with
    | blocked mem below =>
      rw [tables.blocked] at mem
      obtain ⟨blocked, isBlocked, rfl⟩ := List.mem_map.mp mem
      exact .inr ⟨nofun, .blocked isBlocked (is.owner ▸ below)⟩
    | outside noPlace =>
      refine .inr ⟨nofun, ?_⟩
      cases noPlace with
      | notIn out => exact .outside zone stands (by rwa [data_apexes, at_.origin, at_.rclass])
      | noCut isDs none => exact .noCut zone stands isDs (at_.cuts ▸ none)
      | notDelegated isNs inner rclass origin isCut higher none =>
        obtain ⟨_, inner⟩ := zone_at inner
        exact .notDelegated zone stands isNs inner.mem (inner.rclass.trans (rclass.trans at_.rclass.symm)) (inner.origin ▸ origin) (at_.cuts ▸ isCut)
          higher (at_.rrs ▸ none)
    | conflict mem other clash => exact .inr ⟨nofun, .conflict zone stands (at_.rrs ▸ mem) other (at_.origin ▸ clash)⟩
    | ttl _ mem same other => exact .inr ⟨nofun, .ttl zone stands (mem_held MI mem) same other⟩

theorem zone_reason (hlaw : DnsResponderArena.MemoryLawful MI) (given : Given (engine MI) limits udp loads s) {zone : responder.store.Zone}
    (origin : NameOk zone.origin) (call : responder.store.Server.add_zone MI s zone = ok (.Err why, s')) :
    why = .NoRoom ∧ ¬ Fits limits (loads.zones.map Prod.snd ++ [zone]) (loads.records.map Prod.snd) loads.blocked ∨
      why ≠ .NoRoom ∧ ZoneFault loads (dataOf MI s) zone why := by
  have tables := tables hlaw given
  have room := room_left hlaw given
  obtain ⟨_, good, _⟩ := tables.good
  obtain ⟨on, named⟩ := origin
  have refused := add_zone_refused hlaw good named call
  cases refused with
  | noZone wrong => exact .inr ⟨nofun, .noZone wrong⟩
  | blocked mem below =>
    rw [tables.blocked] at mem
    obtain ⟨blocked, isBlocked, rfl⟩ := List.mem_map.mp mem
    exact .inr ⟨nofun, .blocked isBlocked (nameOf_eq named ▸ below)⟩
  | place fault =>
    rw [← nameOf_eq named] at fault
    cases fault with
    | twice inUse rclass origin =>
      obtain ⟨_, at_⟩ := zone_at inUse
      exact .inr ⟨nofun, .twice at_.mem (at_.rclass.trans rclass) (at_.origin ▸ origin)⟩
    | notDelegated inUse rclass above none =>
      obtain ⟨_, at_⟩ := zone_at inUse
      exact .inr ⟨nofun, .notDelegated at_.mem (at_.rclass.trans rclass) (by rwa [data_apexes, at_.origin, at_.rclass]) (at_.cuts ▸ none)⟩
    | taken inUse rclass above mem below notNs notDs =>
      obtain ⟨_, at_⟩ := zone_at inUse
      exact .inr ⟨nofun, .taken at_.mem (at_.rclass.trans rclass) (at_.origin ▸ above) (at_.rrs ▸ mem) below notNs notDs⟩
  | ttl mem rclass isNs owner other => exact .inr ⟨nofun, .ttl mem rclass isNs (nameOf_eq named ▸ owner) other⟩
  | zones full =>
    refine .inl ⟨rfl, fun fits => ?_⟩
    have := fits.forZones
    have count := (zoneRows_length MI (good.toW MI none)).symm.trans tables.count
    rw [room.zones] at full
    simp at this
    omega
  | rows placed full =>
    refine .inl ⟨rfl, fun fits => ?_⟩
    have := fits.forRows
    have := cuts_fit tables placed
    rw [room.records] at full
    simp only [List.length_append, List.length_singleton] at *
    omega
  | octets full =>
    refine .inl ⟨rfl, fun fits => ?_⟩
    have := fits.forOctets
    have taken := room.taken
    rw [room.octets, name_length named] at full
    simp [octetsTaken, zoneOctets] at *
    omega

theorem block_reason (hlaw : DnsResponderArena.MemoryLawful MI) (given : Given (engine MI) limits udp loads s) {blocked : names.Name}
    (isName : NameOk blocked) (call : responder.store.Server.block MI s blocked = ok (.Err why, s')) :
    why = .NoRoom ∧ ¬ Fits limits (loads.zones.map Prod.snd) (loads.records.map Prod.snd) (loads.blocked ++ [blocked]) ∨
      why ≠ .NoRoom ∧ BlockFault (dataOf MI s) blocked why := by
  have tables := tables hlaw given
  have room := room_left hlaw given
  obtain ⟨_, good, _⟩ := tables.good
  obtain ⟨n, named⟩ := isName
  cases (block_out MI hlaw (good.toW MI none) named call).answer with
  | hasData mem below => exact .inr ⟨nofun, .hasData mem (nameOf_eq named ▸ below)⟩
  | noRow full =>
    refine .inl ⟨rfl, fun fits => ?_⟩
    have := fits.forBlocked
    rw [room.blocked, tables.blocked] at full
    simp at full this
    omega
  | noOctets full =>
    refine .inl ⟨rfl, fun fits => ?_⟩
    have := fits.forOctets
    have taken := room.taken
    rw [room.octets, name_length named] at full
    simp [octetsTaken] at *
    omega

end DnsLoaded
