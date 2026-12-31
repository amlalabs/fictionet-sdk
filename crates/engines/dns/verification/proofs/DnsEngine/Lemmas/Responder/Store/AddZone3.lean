import DnsEngine.Lemmas.Responder.Store.MadeZone

/-! # `add_zone` keeps the invariant

A zone that is added is after the others, with its SOA and its NS record (`ZoneAdded`). A refusal leaves the data as it was. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun
open DnsEffect.Responder.Store (soaOctets dataOctets)

namespace DnsResponderStore

variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

/-- The rows `add_zone` gives back. -/
theorem gave_back_spec (hlaw : DnsResponderArena.MemoryLawful MI) {s t : responder.Server M Z R B O S X}
    (hcap : s.records_len.val ≤
      (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst s.arenas.records).length)
    (hread : ∀ r ∈ recordRows MI s, ∃ y lim, rrOf (octetsOf MI s) r = some y ∧
      NameAt (octetsOf MI s) lim r.owner.val r.owner_len.val y.name) (origin : Slice U8)
    (on : Dns.Name) (hv : Dns.Name.Valid on)
    (hx : (origin.val.drop (0#usize).val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = on.flat ++ [])
    (z : Usize) (outer : Option Usize) (h : DnsEffect.Responder.Store.AddZone.GaveBack MI origin z outer s t) :
    Moved MI s on (outer.map fun _ => z.val) (outer.getD z) t := by
  cases outer with
  | none => obtain rfl : s = t := h; exact Moved.none MI s on z
  | some p => exact move_below_spec MI hlaw hcap hread z p origin on hv hx h

/-- The store `s` has one zone, at `on` and of the CLASS `cls`, with its SOA RR and NS RRs at its origin alone. -/
structure OnlyZone (s : responder.Server M Z R B O S X) (on : Dns.Name) (cls : U16) : Prop where
  one : (zoneRows MI s).length = 1
  origin : orgOf MI s 0 = on
  cls : clOf MI s 0 = fin16 cls
  rrs : ∀ r ∈ zoneRRs MI s 0, r.type.val = Dns.RRType.soa ∨ r.type.val = Dns.RRType.ns ∧ r.name = on

/-- What `add_zone` leaves besides the invariant, when it adds to `s` a zone at `on` of the CLASS `cls`, with `soa` and the NS record `ns`. -/
structure ZoneAdded (s s' : responder.Server M Z R B O S X) (on : Dns.Name) (cls : U16) (soaTtl : U32) (soa : records.Soa) (ns : records.Record) :
    Prop where
  sections : s'.arenas.sections = s.arenas.sections
  room : SameRoom MI s s'
  octets : Frame (octetsOf MI s) (octetsOf MI s') s.octets_len.val
  octets_len : s'.octets_len.val ≤ s.octets_len.val + 2 * on.flat.length + (soaOctets soa).length + (dataOctets ns.data).length
  one : (zoneRows MI s').length = (zoneRows MI s).length + 1
  old : ∀ k < (zoneRows MI s).length, orgOf MI s' k = orgOf MI s k ∧ clOf MI s' k = clOf MI s k
  origin : orgOf MI s' (zoneRows MI s).length = on
  rclass : clOf MI s' (zoneRows MI s).length = fin16 cls
  held : ∃ x y between, RecordRR (fin16 cls) on responder.store.SOA soaTtl (wireOf (soaOctets soa)) x ∧ Took x (dataOf MI s).held between ∧
    RecordRR (fin16 cls) on responder.store.NS ns.ttl_s (wireOf (dataOctets ns.data)) y ∧ Took y between (dataOf MI s').held

variable {MI} in
theorem ZoneAdded.only {config : responder.Config} {s s' : responder.Server M Z R B O S X} (good : StoreGood MI config s) {on : Dns.Name} {cls : U16}
    {soaTtl : U32} {soa : records.Soa} {ns : records.Record} (added : ZoneAdded MI s s' on cls soaTtl soa ns) (none : s.zones_len.val = 0) :
    OnlyZone MI s' on cls := by
  have noZone := (zoneRows_length MI (good.toW MI .none)).trans none
  refine ⟨by rw [added.one, noZone], noZone ▸ added.origin, noZone ▸ added.rclass, fun r mem => ?_⟩
  obtain ⟨x, y, between, isSoa, tookSoa, isNs, tookNs⟩ := added.held
  rcases tookNs.new r (mem_held MI mem) with old | rfl
  · rcases tookSoa.new r old with old | rfl
    · obtain ⟨row, mem, -⟩ := (held_row MI).mp old
      obtain ⟨j, inUse, -⟩ := List.getElem_of_mem mem
      have := (zone_of_row MI (good.toW MI .none) inUse).1
      omega
    · exact .inl (by rw [isSoa.type, fin16_val, SOA_val]; rfl)
  · exact .inr ⟨by rw [isNs.type, fin16_val, NS_val]; rfl, isNs.owner⟩

/-- The zone gets its NS record. -/
theorem MadeZone.added (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config} {s s2 s3 s4 : responder.Server M Z R B O S X}
    (hg : StoreGood MI config s) {origin : Slice U8} {on : Dns.Name} {cls : U16} {soaTtl : U32} {soa : records.Soa} {outer : Option Usize}
    (made : MadeZone MI config s s2 origin on cls soaTtl soa outer) {ns : records.Record} (named : IsName ns.owner on)
    (isNs : ns.data.kind = ok responder.store.NS) (add : responder.store.Server.add_record MI s2 s.zones_len ns = ok (.Ok (), s3))
    (mark : responder.store.Server.mark_cuts MI s3 s.zones_len = ok s4) :
    StoreGood MI config s4 ∧ ZoneAdded MI s s4 on cls soaTtl soa ns := by
  have hgw := hg.toW MI none
  have count := zoneRows_length MI hgw
  obtain ⟨inUse, org, cls_⟩ := made.apex MI count
  obtain ⟨good3, out3, cuts3, marked3⟩ := add_record_goodW MI hlaw made.good made.marked s.zones_len ns named isNs _ add
  have ⟨same, marked⟩ := mark_cuts_spec hlaw good3 (by simpa only [zoneRows, out3.grows.zones, out3.grows.zones_len] using inUse) marked3 mark
  have good := same.good good3
  have out := out3.remarked same
  have rows : zoneRows MI s4 = zoneRows MI s2 := by simp only [zoneRows, out.grows.zones, out.grows.zones_len]
  have octets := frame_trans made.octets out.grows.octets (by rw [made.octets_len]; omega)
  have view := org_extend MI made.good [] (rows.trans (List.append_nil _).symm) out.grows.octets
  rw [← (view _ inUse).1] at org
  obtain ⟨x, isSoa, tookSoa⟩ := made.held
  obtain ⟨y, isNs', tookNs⟩ := out.took rfl
  refine ⟨StoreGood.ofCuts MI good (fun p hp hw => ?_) ((cuts3 made.cuts).of_view MI same.view) marked, {
    sections := out.grows.sections.trans made.sections
    room := made.room.trans MI out.grows.room
    octets
    octets_len := by
      have length := out.octets_len
      have soaLength := made.octets_len
      simp only [wireOf, List.length_map] at length
      omega
    one := by rw [rows, made.zones]; simp
    old := org_extend MI hgw _ (rows.trans made.zones) octets
    origin := count ▸ org
    rclass := by rw [count, (view _ inUse).2, cls_]
    held := ⟨x, y, _, isSoa, tookSoa, cls_ ▸ isNs', tookNs⟩ }⟩
  obtain rfl := Option.some.inj hw
  obtain ⟨y, mem, type, owner⟩ := (out.added rfl).holds
  rw [← org, orgOf_eq MI s4 hp] at owner
  exact apexNs_iff.mpr ⟨y, { mem, owner, rclass := ((good.zones _ (zoneOf_mem MI s4 _ hp)).in_zone y mem).1,
                             type := by rw [type, fin16_val, NS_val]; rfl }⟩

/-- The zone does not get its NS record, and what `add_zone` puts back is what `s` held. -/
theorem MadeZone.refused (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config} {s s2 s3 s4 : responder.Server M Z R B O S X}
    (hg : StoreGood MI config s) {origin : Slice U8} {on : Dns.Name} (hx : wireOf origin.val = on.flat) {cls : U16} {soaTtl : U32}
    {soa : records.Soa} {outer : Option Usize} (made : MadeZone MI config s s2 origin on cls soaTtl soa outer) {ns : records.Record}
    (named : IsName ns.owner on) (isNs : ns.data.kind = ok responder.store.NS) {why : responder.Refusal}
    (add : responder.store.Server.add_record MI s2 s.zones_len ns = ok (.Err why, s3))
    (back : DnsEffect.Responder.Store.AddZone.GaveBack MI origin s.zones_len outer
      { s3 with zones_len := s.zones_len, records_len := s.records_len, octets_len := s.octets_len } s4) :
    StoreGood MI config s4 ∧ dataOf MI s4 = dataOf MI s ∧ SameRoom MI s s4 ∧ Frame (octetsOf MI s) (octetsOf MI s4) s.octets_len.val ∧
      s4.octets_len = s.octets_len := by
  have hgw := hg.toW MI none
  obtain ⟨-, out, -⟩ := add_record_goodW MI hlaw made.good made.marked s.zones_len ns named isNs _ add
  have kept := out.kept why rfl
  have room3 := made.room.trans MI kept.room
  set s3' : responder.Server M Z R B O S X :=
    { s3 with zones_len := s.zones_len, records_len := s.records_len, octets_len := s.octets_len } with hs3'
  have records_le : s.records_len.val ≤ s2.records_len.val := by
    have := congrArg List.length made.old
    rw [List.length_take, List.length_map, recordRows_length MI hgw, recordRows_length MI made.good] at this
    omega
  have hrows3 : recordRows MI s3' = (recordRows MI s).map (moveRow (octetsOf MI s2) on (outer.map UScalar.val) s.zones_len) := by
    show (listOf _ s3.arenas.records).take s.records_len.val = _
    rw [← made.old, kept.records, recordRows, List.take_take, Nat.min_eq_left records_le]
  have eF : Frame (octetsOf MI s) (octetsOf MI s3) s.octets_len.val :=
    frame_trans made.octets kept.octets (by rw [made.octets_len]; omega)
  have hread : ∀ {r}, r ∈ recordRows MI s → ∃ y, rrOf (octetsOf MI s2) r = some y ∧ rrOf (octetsOf MI s3) r = some y ∧
      NameAt (octetsOf MI s3) s.octets_len.val r.owner.val r.owner_len.val y.name := fun hr =>
    have ⟨y, hy⟩ := hgw.rows _ hr
    ⟨y, (rrOf_frame hy made.octets).trans hy.rr, (rrOf_frame hy eF).trans hy.rr, nameAt_frame hy.owner eF (le_refl _)⟩
  have hback := gave_back_spec MI hlaw (s := s3') (room3.records ▸ hg.sizes.records) (fun r' hr' => by
    rw [hrows3] at hr'
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
    obtain ⟨y, -, hy, hn⟩ := hread hr
    exact ⟨y, _, (rrOf_moveRow _ _ _ _ _ r).trans hy, by unfold moveRow; split <;> exact hn⟩)
    origin on named.1 (by simpa [wireOf] using hx) s.zones_len outer back
  obtain ⟨rb, hs4⟩ := hback.kept
  have eZ : zoneRows MI s4 = zoneRows MI s := by
    have count := zoneRows_length MI hgw
    have count2 := zoneRows_length MI made.good
    have := congrArg (List.take s.zones_len.val) made.zones
    rw [made.zones, List.length_append] at count2
    rw [List.take_left' count, zoneRows, List.take_take, Nat.min_eq_left (by omega), ← kept.zones] at this
    rw [hs4, ← this]
    rfl
  have eR : recordRows MI s4 = recordRows MI s := by
    rw [hback.rows, hrows3, List.map_map]
    refine (List.map_congr_left fun r hr => ?_).trans (List.map_id _)
    obtain ⟨y, hy, hy3, -⟩ := hread hr
    refine moveRow_back (fun h => ?_) hy hy3
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
    have := (zone_of_row MI hgw hj).1
    rw [h, zoneRows_length MI hgw] at this
    omega
  have eF4 : Frame (octetsOf MI s) (octetsOf MI s4) s.octets_len.val := by rw [hs4]; exact eF
  have view := SameView.of_frame MI hgw eZ eR eF4
  have room4 : SameRoom MI s s4 := room3.trans MI ⟨by rw [hs4], hback.cap, by rw [hs4]; rfl, by rw [hs4], by rw [hs4], by rw [hs4]⟩
  refine ⟨StoreGood.ofCuts MI (good_of_view MI hgw ?_ eZ eR (by simp only [blockedRows, room4.blocked, room4.blocked_len]) (by rw [hs4]) (by rw [hs4])
    room4.blocked_len (by rw [hs4]) room4.zones room4.records (by rw [room4.blocked]) eF4 room4.octets ?_ ?_) (fun _ _ h => by cases h)
    (Cuts.of_view MI view (Cuts.of_good MI hg)) (hg.marked.of_frame MI hgw eZ eR eF4), view.same MI (room4.names MI hgw eF4), room4, eF4, by rw [hs4]⟩
  all_goals rw [hs4]
  · exact kept.config.trans made.config_eq
  · intro st hst
    obtain ⟨st1, hst1, hl1⟩ := made.stage st hst
    obtain ⟨st3, hst3, hl3⟩ := kept.stage st1 hst1
    exact ⟨st3, hst3, hl3.trans hl1⟩
  · exact kept.sections.trans made.sections

/-- What a call of `add_zone` leaves: the invariant, the room of the tables, the data and the octets in use too when it refuses, and the zone
after the others when it accepts. -/
structure AddZoneOut (config : responder.Config) (s s' : responder.Server M Z R B O S X) (zone : responder.store.Zone) (on : Dns.Name)
    (result : core.result.Result Usize responder.Refusal) : Prop where
  good : StoreGood MI config s'
  room : SameRoom MI s s'
  octets : Frame (octetsOf MI s) (octetsOf MI s') s.octets_len.val
  refused : ∀ why, result = .Err why → dataOf MI s' = dataOf MI s
  octets_len : ∀ why, result = .Err why → s'.octets_len = s.octets_len
  added : ∀ z, result = .Ok z →
    z = s.zones_len ∧ ZoneAdded MI s s' on zone.class zone.soa_ttl_s zone.soa (DnsEffect.Responder.Store.AddZone.ns zone)

theorem add_zone_out (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config} {s s' : responder.Server M Z R B O S X}
    (hg : StoreGood MI config s) {zone : responder.store.Zone} {on : Dns.Name} (named : IsName zone.origin on)
    {result : core.result.Result Usize responder.Refusal} (h : responder.store.Server.add_zone MI s zone = ok (result, s')) :
    AddZoneOut MI config s s' zone on result := by
  have isNs := DnsEffect.Responder.Store.ns_kind zone.name_server
  match (DnsEffect.Responder.Store.add_zone_effect MI s zone result s').mp h with
  | .data .. | .blocked .. | .misplaced .. | .noRoom .. =>
    exact ⟨hg, .refl MI s, ⟨hg.sizes.octets, hg.sizes.octets, rfl⟩, fun _ _ => rfl, fun _ _ => rfl, nofun⟩
  | .rowsFail (room := room) (rows := rows) .. =>
    obtain ⟨_, -, fits⟩ := zone_room MI room
    have ⟨zones, records⟩ := fits.mp rfl
    have kept := (zone_rows_spec MI hlaw (hg.toW MI none) s.zones_len _ _ _ _ _ zones (by omega) on named.1 named.2 rows).1 _ rfl
    exact ⟨StoreGood.ofCuts MI (good_of_kept MI (hg.toW MI none) kept) (fun _ _ h => by cases h) (.of_kept MI (hg.toW MI none) kept (.of_good MI hg))
        (hg.marked.of_kept MI (hg.toW MI none) kept),
      kept.room, kept.octets, fun _ _ => kept.data MI (hg.toW MI none), fun _ _ => rfl, nofun⟩
  | .nsFails (placed := placed) (room := room) (made := made) (add := add) (back := back) =>
    have ⟨good, same, room, octets, mark⟩ := (made_zone MI hlaw hg named.1 named.2 placed room made).refused MI hlaw hg named.2 named isNs add back
    exact ⟨good, room, octets, fun _ _ => same, fun _ _ => mark, nofun⟩
  | .added (placed := placed) (room := room) (made := made) (add := add) (mark := mark) .. =>
    have ⟨good, added⟩ := (made_zone MI hlaw hg named.1 named.2 placed room made).added MI hlaw hg named isNs add mark
    exact ⟨good, added.room, added.octets, nofun, nofun, by rintro _ ⟨⟩; exact ⟨rfl, added⟩⟩

end DnsResponderStore
