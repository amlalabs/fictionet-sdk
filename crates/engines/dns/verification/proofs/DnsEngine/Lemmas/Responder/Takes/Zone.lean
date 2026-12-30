import DnsEngine.Lemmas.Responder.Takes.Record

/-! # `add_zone` takes the first zone

The server holds nothing and has room for the zone, and the zone's data is well formed. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsEffect.Responder.Store DnsEffect.Names

set_option autoImplicit false

namespace DnsResponderTakes

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X}

/-- `s` holds no zone, no record and no blocked name. -/
structure Empty (s : responder.Server M Z R B O S X) : Prop where
  zones : s.zones_len = 0#usize
  records : s.records_len = 0#usize
  blocked : s.blocked_len = 0#usize

variable {n : Dns.Name} {cls : U16} {s s1 : responder.Server M Z R B O S X} {config : responder.Config}

/-- The zone and its SOA row are written. -/
theorem zone_rows_takes (hlaw : DnsResponderArena.MemoryLawful MI) (good : StoreGood MI config s) {z : Usize} {origin : Slice U8}
    {soa : records.Soa} {rd : Dns.RData} (ttl : U32) (valid : n.Valid) (wire : wireOf origin.val = n.flat)
    (class_ne : cls.val ≠ Dns.RRClass.any) (flat : wireOf (soaOctets soa) = Dns.flatRData rd) (short : (soaOctets soa).length < 2 ^ 16)
    (fits : Dns.Wire.RData.Fits (Dns.rdataFormat Dns.RRType.soa cls.val) rd)
    (zones : z.val < (listOf MI.coreconvertAsRefSelf_ZonesSliceZoneRowInst s.arenas.zones).length)
    (room : Room MI 1 (origin.length + (soaOctets soa).length) s) :
    ∃ s1, responder.store.Server.zone_rows MI s z origin cls ttl soa = ok (.Ok (), s1) := by
  have good := good.toW MI none
  have kind : responder.store.SOA.val = Dns.RRType.soa := DnsEffect.Responder.Store.SOA_val
  match stage_takes hlaw good (write_soa_fills soa) (write_soa_takes soa) (by have := room.octets; omega) with
  | .mk (data := data) wrote isData front kept =>
  have room := room.of_kept kept
  have more_rows := room.rows
  have more_octets := room.octets
  have data_length : data.length = (soaOctets soa).length := congrArg List.length isData
  match encoded_takes hlaw (good_of_kept MI good kept) (x := origin)
    (data := data) (kind := responder.store.SOA) valid wire (.inr (.inr kind)) class_ne (isData ▸ flat) (by omega) (kind ▸ fits) (by omega) with
  | .mk (at1 := at_) (at2 := dat) (s2 := s2) first second encode both =>
  obtain ⟨zs, zback, openZones⟩ := hlaw.zones s2.arenas.zones
  obtain ⟨rs, rback, openRecords⟩ := hlaw.records s2.arenas.records
  rw [← kept.zones, ← both.arena_zones, listOf_ok _ _ _ openZones.as_ref] at zones
  rw [← both.arena_records, ← both.records_len, listOf_ok _ _ _ openRecords.as_ref] at more_rows
  obtain ⟨_, writeZone, -⟩ := Library.ok_of_spec (Slice.update_spec zs z
    { responder.ZoneRow.EMPTY with origin := at_, origin_len := Slice.len origin, «class» := cls, soa := s2.records_len } zones)
  obtain ⟨_, writeRecord, -⟩ := Library.ok_of_spec (Slice.update_spec rs s2.records_len
    { responder.RecordRow.EMPTY with zone := z, owner := at_, owner_len := Slice.len origin, kind := responder.store.SOA, «class» := cls, ttl,
                                     data := dat, data_len := Slice.len data } (by simpa [Slice.length] using more_rows))
  exact ⟨_, (zone_rows_effect MI wrote front ..).mpr (.written (.mk first second) encode openZones.as_mut (by constructor <;> rfl) writeZone
    openRecords.as_mut (by constructor <;> rfl) writeRecord)⟩

/-- The first zone, with its SOA record alone. -/
theorem first_zone {origin : Slice U8} {ttl : U32} {soa : Slice U8} {dat : Usize} (empty : Empty s) (valid : n.Valid)
    (wire : wireOf origin.val = n.flat) (zones : 0 < (listOf MI.coreconvertAsRefSelf_ZonesSliceZoneRowInst s.arenas.zones).length)
    (records : 0 < (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst s.arenas.records).length)
    (out : ZoneRowsOut MI s s1 s.zones_len origin cls ttl soa dat) :
    OnlyZone MI { s1 with zones_len := 1#usize, records_len := 1#usize } n cls ∧
      ∀ r ∈ zoneRRs MI { s1 with zones_len := 1#usize, records_len := 1#usize } 0, r.type.val = Dns.RRType.soa := by
  have zoneRow := out.zones
  have recordRow := out.records
  simp only [empty.zones, empty.records] at zoneRow recordRow
  have zone : zoneRows MI { s1 with zones_len := 1#usize, records_len := 1#usize } =
      [{ responder.ZoneRow.EMPTY with origin := s.octets_len, origin_len := Slice.len origin, «class» := cls, soa := 0#usize }] := by
    show (listOf _ s1.arenas.zones).take 1 = _
    rw [zoneRow]; exact take_set_succ _ 0 _ zones
  have record : recordRows MI { s1 with zones_len := 1#usize, records_len := 1#usize } =
      [{ responder.RecordRow.EMPTY with zone := 0#usize, owner := s.octets_len, owner_len := Slice.len origin, kind := responder.store.SOA,
                                        «class» := cls, ttl, data := dat, data_len := Slice.len soa }] := by
    show (listOf _ s1.arenas.records).take 1 = _
    rw [recordRow]; exact take_set_succ _ 0 _ records
  have soa_ : ∀ r ∈ zoneRRs MI { s1 with zones_len := 1#usize, records_len := 1#usize } 0, r.type.val = Dns.RRType.soa := fun r mem => by
    obtain ⟨j, lt, -, rr⟩ := (mem_zoneRRs MI _ _ r).mp mem
    rw [(rrOf_fields rr).1, fin16_val]
    simp only [record, List.getElem_singleton, SOA_eq]; rfl
  have named : NameAt (octetsOf MI s1) s1.octets_len.val s.octets_len.val (Slice.len origin).val n :=
    .intro valid (by rw [← wire]; simp [wireOf]) (by rw [out.octets_len]; simp) (by rw [← wire]; simpa using out.origin_at)
  exact ⟨{ one := by rw [zone]; rfl, origin := orgOf_nameAt MI _ (by rw [zone]; exact Nat.one_pos) (by simp only [zone]; exact named),
           cls := by rw [clOf_eq MI _ (by rw [zone]; exact Nat.one_pos)]; simp [zone], rrs := fun r mem => .inl (soa_ r mem) }, soa_⟩

private theorem usize_add {x y z : Usize} (sum : x.val + y.val = z.val) : x + y = ok z := by
  obtain ⟨z', run, eq⟩ := Library.usize_add_ok x y (by scalar_tac)
  rw [run, UScalar.eq_of_val_eq (eq.trans sum)]

/-- `add_zone` takes the zone, and there is still room for `rows` records with `octets` octets. -/
theorem add_zone_takes (hlaw : DnsResponderArena.MemoryLawful MI) (good : StoreGood MI config s) (empty : Empty s)
    {zone : responder.store.Zone} {server : Dns.Name} {rd : Dns.RData} {rows octets : Nat} (origin : IsName zone.origin n)
    (name_server : IsName zone.name_server server) (cls_ok : 1 ≤ zone.class.val ∧ zone.class.val < 254) (soa_ttl : zone.soa_ttl_s.val < 2 ^ 31)
    (ns_ttl : zone.name_server_ttl_s.val < 2 ^ 31) (flat : wireOf (soaOctets zone.soa) = Dns.flatRData rd)
    (fits : Dns.Wire.RData.Fits (Dns.rdataFormat Dns.RRType.soa zone.class.val) rd) (short : (soaOctets zone.soa).length < 2 ^ 16)
    (zones : 0 < (listOf MI.coreconvertAsRefSelf_ZonesSliceZoneRowInst s.arenas.zones).length)
    (room : Room MI (rows + 3) ((nameBytes zone.origin).length + (soaOctets zone.soa).length +
      ((nameBytes zone.origin).length + (nameBytes zone.name_server).length + octets)) s) :
    ∃ s', responder.store.Server.add_zone MI s zone = ok (.Ok 0#usize, s') ∧ Bare MI n zone.class s' ∧ Room MI (rows + 1) octets s' := by
  have goodW := good.toW MI none
  have more_rows := room.rows
  have more_octets := room.octets
  -- the checks
  obtain ⟨blocked, view⟩ := ref_ok hlaw.blocked s.arenas.blocked
  have notBlocked : responder.store.Server.is_blocked MI s (nameBytes zone.origin) 0#usize = ok false :=
    (is_blocked_effect ..).mpr ⟨blocked, view, .done (by simp [empty.blocked])⟩
  have place : responder.store.Server.zone_place_ok MI s (nameBytes zone.origin) zone.class = ok (.Ok none) :=
    (zone_place_ok_effect ..).mpr (.topClear ((best_zone_effect ..).mpr (.done (by simp [empty.zones])))
      ((data_below_effect ..).mpr (.done (by simp [empty.records]))))
  have placed : AddZone.Placed MI s (nameBytes zone.origin) zone.class zone.soa_ttl_s none := by
    refine .mk ?_ notBlocked place
    simp only [ne_eq, Bool.or_eq_true, decide_eq_true_eq, not_or]
    exact ⟨⟨by rintro h; simp [h] at cls_ok, by scalar_tac⟩, by scalar_tac⟩
  obtain ⟨zs, isZones⟩ := ref_ok hlaw.zones s.arenas.zones
  obtain ⟨rs, isRecords⟩ := ref_ok hlaw.records s.arenas.records
  have roomy : AddZone.Room MI s (nameBytes zone.origin) zone.class none false := by
    refine .mk (n := 3#usize) (m := 3#usize) ((cut_rows_effect ..).mpr (.done (by simp [empty.records]))) (usize_add rfl) isZones (usize_add (by rw [empty.records]; rfl))
      isRecords ?_
    rw [listOf_ok _ _ _ isZones] at zones
    rw [listOf_ok _ _ _ isRecords, empty.records] at more_rows
    simp only [empty.zones, Bool.or_eq_false_iff, decide_eq_false_iff_not]
    have three : 3 ≤ rs.val.length := by rw [show (0#usize).val = 0 from rfl] at more_rows; omega
    constructor
    · simpa [List.length_pos_iff] using zones
    · simpa using three
  -- the zone and its SOA record
  have zones' : s.zones_len.val < (listOf MI.coreconvertAsRefSelf_ZonesSliceZoneRowInst s.arenas.zones).length := by rw [empty.zones]; exact zones
  have records' : s.records_len.val < (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst s.arenas.records).length := by omega
  obtain ⟨s1, written⟩ := zone_rows_takes hlaw good (z := s.zones_len) (cls := zone.class) zone.soa_ttl_s origin.valid origin.flat
    (by simp [Dns.RRClass.any]; omega) flat short fits zones' ⟨by omega, by omega⟩
  obtain ⟨soa, dat, isSoa, out⟩ := (zone_rows_spec MI hlaw goodW _ _ _ _ _ _ zones' records' n origin.valid origin.flat written).2 rfl
  obtain ⟨b, isBlocked, clear⟩ := is_blocked_spec MI hlaw goodW _ 0#usize n [] origin.valid (by simpa [wireOf] using origin.flat)
  have good1 := new_zone_good MI good _ _ _ soa n origin.valid origin.flat cls_ok soa_ttl
    (clear (ok.injEq .. |>.mp (isBlocked.symm.trans notBlocked)))
    (zone_place_ok_spec MI hlaw goodW (Cuts.of_good MI good) _ _ n origin.valid origin.flat _ place) zones' records' dat out 1#usize 1#usize
    (by simp [empty.zones]) (by simp [empty.records])
  obtain ⟨only_, soa_⟩ := first_zone empty origin.valid origin.flat zones (by omega) out
  have bare : Bare MI n zone.class { s1 with zones_len := 1#usize, records_len := 1#usize } :=
    { good := ⟨_, _, good1⟩, one := only_, unblocked := by show s1.blocked_len.val = 0; rw [out.blocked_len, empty.blocked]; rfl }
  -- it has no cut to copy
  have mirror : responder.store.Server.mirror_cut MI { s1 with zones_len := 1#usize, records_len := 1#usize } s.zones_len (nameBytes zone.origin)
      zone.class none = ok { s1 with zones_len := 1#usize, records_len := 1#usize } := by
    refine (mirror_cut_effect ..).mpr (Fold.of_all (by scalar_tac) (fun i lt => ?_) _ _ le_rfl)
    obtain ⟨row, y, at_⟩ := bare.row hlaw i lt
    have kind : row.kind.val = 6 := at_.type.symm.trans (soa_ y at_.mem)
    exact .pass ((shares_cut_effect ..).mpr (.other at_.read (by simp [NS_eq]; left; rintro h; simp [h] at kind)))
  -- its NS record
  obtain ⟨s2, add, room2⟩ := bare.add_record hlaw (rec := AddZone.ns zone) (kind := responder.store.NS) (rd := .ns server) (rows := rows + 1)
    (octets := octets) origin (ns_kind _) (.inr rfl) (fun r mem => by rw [soa_ r mem]; simp [NS_eq, Dns.RRType.soa]) ns_ttl
    (by simp [Dns.RRClass.any]; omega) (write_ns_takes _) (by simpa [dataOctets, Dns.flatRData] using name_server.flat)
    (by simp [dataOctets, nameBytes, Slice.from_val]) (by simpa [NS_eq, Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.Wire.RData.Fits] using name_server.valid)
    { rows := by show 1 + _ ≤ (listOf _ s1.arenas.records).length; rw [out.records, List.length_set]; omega
      octets := by
        have length : soa.length = (soaOctets zone.soa).length := congrArg List.length isSoa
        show s1.octets_len.val + _ ≤ (octetsOf MI s1).length
        rw [out.octets_len, out.octets_length]; simp only [dataOctets]; simp only [Slice.length] at *; omega }
  have added : responder.store.Server.add_zone MI s zone = ok (.Ok 0#usize, s2) := by
    rw [← empty.zones]
    exact (add_zone_effect ..).mpr (.added placed roomy (.mk written (usize_add (by rw [empty.zones]; rfl)) (usize_add (by rw [empty.records]; rfl)) mirror rfl)
      (by rw [empty.zones]; exact add))
  have after := (add_zone_added MI hlaw good zone origin added).2
  exact ⟨s2, added, { good := ⟨none, config, (add_zone_good MI hlaw good zone ⟨n, origin⟩ _ added).toW MI none⟩,
                      one := after.first (by simp [empty.zones]), unblocked := by rw [after.blocked_len, empty.blocked]; rfl }, room2⟩

end DnsResponderTakes
