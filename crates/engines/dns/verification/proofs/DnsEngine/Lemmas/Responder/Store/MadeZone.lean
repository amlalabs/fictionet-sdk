import DnsEngine.Effect.Responder.Store.AddZone
import DnsEngine.Lemmas.Responder.Store.AddZone1
import DnsEngine.Lemmas.Responder.Store.NewZoneHeld

/-! # The new zone before its NS record

`add_zone` writes the zone and its SOA record, copies the NS records of the cuts it shares into it and takes the rows below its origin from the
zone around it. `MadeZone` is what the server then holds. Only the NS record of the zone is missing, which `add_record` adds. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun
open DnsEffect.Responder.Store (DataClass soaOctets)

set_option autoImplicit false

namespace DnsResponderStore

variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

/-- The rows `add_zone` takes from the zone around the new one, if any. -/
theorem took_spec (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s t : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s) (origin : Slice U8)
    (on : Dns.Name) (hv : Dns.Name.Valid on)
    (hx : (origin.val.drop (0#usize).val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = on.flat ++ [])
    (z : Usize) (outer : Option Usize) (h : DnsEffect.Responder.Store.AddZone.Took MI origin z outer s t) :
    Moved MI s on (outer.map UScalar.val) z t := by
  cases outer with
  | none => obtain rfl : s = t := h; exact Moved.none MI s on z
  | some p =>
    exact move_below_spec MI hlaw hg.sizes.records (fun r hr => by
      obtain ⟨y, hy⟩ := hg.rows r hr
      exact ⟨y, _, hy.rr, hy.owner⟩) p z origin on hv hx h

/-! ## The checks -/

/-- What the checks of `add_zone` found for a zone at `on` with this CLASS and TTL. -/
structure PlacedZone (s : responder.Server M Z R B O S X) (on : Dns.Name) (cls : U16) (ttl : U32) (outer : Option Usize) : Prop where
  rclass : DataClass cls.val
  ttl : ttl.val < 2 ^ 31
  clear : ∀ row ∈ blockedRows MI s, ∀ m, NameAt (octetsOf MI s) s.octets_len.val row.name.val row.len.val m → ¬ Dns.Name.AtOrBelow on m
  place : DnsResponderStoreShare.Place (zoneRows MI s).length (orgOf MI s) (clOf MI s) (zoneRRs MI s) (cutsAt MI s) (fin16 cls) on
    (outer.map UScalar.val)

theorem placed_zone (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config} {s : responder.Server M Z R B O S X}
    (hg : StoreGood MI config s) {origin : Slice U8} {on : Dns.Name} (hv : on.Valid) (hx : wireOf origin.val = on.flat) {cls : U16} {ttl : U32}
    {outer : Option Usize} (placed : DnsEffect.Responder.Store.AddZone.Placed MI s origin cls ttl outer) : PlacedZone MI s on cls ttl outer := by
  obtain ⟨⟨rclass, ttl⟩, notBlocked, place⟩ := placed
  obtain ⟨_, isBlocked, clear⟩ := is_blocked_spec MI hlaw (hg.toW MI none) origin 0#usize on [] hv (by simpa [wireOf] using hx)
  obtain rfl := DnsEffect.Lib.ok_inj (isBlocked.symm.trans notBlocked)
  exact ⟨rclass, ttl, clear.mp rfl, zone_place_ok_spec MI hlaw (hg.toW MI none) (Cuts.of_good MI hg) origin cls on hv hx outer place⟩

/-- `add_zone` finds room for a zone and its rows: its SOA record, its NS record on both sides of the cut, and a copy for each cut it shares. -/
theorem zone_room {s : responder.Server M Z R B O S X} {origin : Slice U8} {cls : U16} {outer : Option Usize} {full : Bool}
    (room : DnsEffect.Responder.Store.AddZone.Room MI s origin cls outer full) :
    ∃ shared, responder.store.Server.cut_rows MI s origin cls outer = ok shared ∧
      (full = false ↔ s.zones_len.val < (listOf MI.coreconvertAsRefSelf_ZonesSliceZoneRowInst s.arenas.zones).length ∧
        s.records_len.val + 3 + shared.val ≤ (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst s.arenas.records).length) := by
  obtain ⟨cut, rows, zones, need, records, rfl⟩ := room
  refine ⟨_, cut, ?_⟩
  rw [listOf_ok _ _ _ zones, listOf_ok _ _ _ records]
  have rows := add_val rows
  have need := add_val need
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
  scalar_tac

/-! ## The zone -/

/-- The row of a zone that is added to `s`. -/
def newZoneRow (s : responder.Server M Z R B O S X) (origin : Slice U8) (cls : U16) : responder.ZoneRow :=
  { responder.ZoneRow.EMPTY with origin := s.octets_len, origin_len := Slice.len origin, «class» := cls, soa := s.records_len }

/-- `s2` is `s` with a new zone at `on`, which has its SOA record but not yet its NS record. -/
structure MadeZone (config : responder.Config) (s s2 : responder.Server M Z R B O S X) (origin : Slice U8) (on : Dns.Name) (cls : U16)
    (soaTtl : U32) (soa : records.Soa) (outer : Option Usize) : Prop where
  good : StoreGoodW MI (some s.zones_len.val) config s2
  cuts : Cuts MI s2
  marked : MarkedW MI (some s.zones_len.val) s2
  room : SameRoom MI s s2
  config_eq : s2.config = s.config
  sections : s2.arenas.sections = s.arenas.sections
  stage : ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st →
    ∃ st', MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s2.arenas.stage = ok st' ∧ st'.length = st.length
  octets : Frame (octetsOf MI s) (octetsOf MI s2) s.octets_len.val
  octets_len : s2.octets_len.val = s.octets_len.val + on.flat.length + (soaOctets soa).length
  zones : zoneRows MI s2 = zoneRows MI s ++ [newZoneRow s origin cls]
  origin_at : NameAt (octetsOf MI s2) s2.octets_len.val s.octets_len.val (Slice.len origin).val on
  /-- The rows of `s` come first, some of them moved to the new zone. -/
  old : (recordRows MI s2).take s.records_len.val = (recordRows MI s).map (moveRow (octetsOf MI s2) on (outer.map UScalar.val) s.zones_len)
  /-- An NS record still fits, on both sides of the cut. -/
  spare : s2.records_len.val + 2 ≤ (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst s2.arenas.records).length
  types : ∀ r ∈ zoneRRs MI s2 s.zones_len.val, r.type.val = Dns.RRType.soa ∨ r.type.val = Dns.RRType.ns
  held : ∃ x, RecordRR (fin16 cls) on responder.store.SOA soaTtl (wireOf (soaOctets soa)) x ∧ Took x (dataOf MI s).held (dataOf MI s2).held

/-- The new zone is after the others. -/
theorem MadeZone.apex {config : responder.Config} {s s2 : responder.Server M Z R B O S X} {origin : Slice U8} {on : Dns.Name} {cls : U16}
    {soaTtl : U32} {soa : records.Soa} {outer : Option Usize} (made : MadeZone MI config s s2 origin on cls soaTtl soa outer)
    (count : (zoneRows MI s).length = s.zones_len.val) :
    s.zones_len.val < (zoneRows MI s2).length ∧ orgOf MI s2 s.zones_len.val = on ∧ clOf MI s2 s.zones_len.val = fin16 cls := by
  have inUse : s.zones_len.val < (zoneRows MI s2).length := by rw [made.zones]; simp [count]
  have row : (zoneRows MI s2)[s.zones_len.val] = newZoneRow s origin cls := by simp [made.zones, ← count]
  exact ⟨inUse, orgOf_nameAt MI s2 inUse (by rw [row]; exact made.origin_at), by rw [clOf_eq MI s2 inUse, row]; rfl⟩

theorem made_zone (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config} {s s2 : responder.Server M Z R B O S X}
    (hg : StoreGood MI config s) {origin : Slice U8} {on : Dns.Name} (hv : on.Valid) (hx : wireOf origin.val = on.flat) {cls : U16} {soa_ttl : U32}
    {soa : records.Soa} {outer : Option Usize} (placed : DnsEffect.Responder.Store.AddZone.Placed MI s origin cls soa_ttl outer)
    (room : DnsEffect.Responder.Store.AddZone.Room MI s origin cls outer false)
    (made : DnsEffect.Responder.Store.AddZone.Made MI s origin cls soa_ttl soa outer s2) :
    MadeZone MI config s s2 origin on cls soa_ttl soa outer := by
  have hgw := hg.toW MI none
  have hy0 : (origin.val.drop (0#usize).val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = on.flat ++ [] := by simpa [wireOf] using hx
  obtain ⟨hcls, httl, hblk0, hP⟩ := placed_zone MI hlaw hg hv hx placed
  obtain ⟨i, hcr, fits⟩ := zone_room MI room
  obtain ⟨hzroom, hrfit⟩ := fits.mp rfl
  have hrroom : s.records_len.val < (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst s.arenas.records).length := by omega
  match made with
  | .mk (u := u2) (s1 := s1) (s2 := sm) (z1 := i4) (n1 := i5) (rows := hzr) (zones := hi4) (records := hi5)
      (mirror := hm) (took := took) =>
  obtain ⟨-, hzok⟩ := zone_rows_spec MI hlaw hgw s.zones_len origin cls soa_ttl soa _ hzroom
    hrroom on hv hx hzr
  obtain ⟨rdata, dat, isSoa, hout⟩ := hzok (by cases u2; rfl)
  have hi4v : i4.val = s.zones_len.val + 1 := by have := add_val hi4; simpa using this
  have hi5v : i5.val = s.records_len.val + 1 := by have := add_val hi5; simpa using this
  have hg1 := new_zone_good MI hg origin cls soa_ttl rdata on hv hx hcls httl hblk0 hP hzroom hrroom dat
    hout i4 i5 hi4v hi5v
  set s1' : responder.Server M Z R B O S X := { s1 with zones_len := i4, records_len := i5 } with hs1'
  -- the rows of `s1'`: those of `s`, then the new zone and its SOA row
  have hzl0 := zoneRows_length MI hgw
  have hrl0 := recordRows_length MI hgw
  set zrow : responder.ZoneRow := newZoneRow s origin cls with hzrow
  set srow : responder.RecordRow :=
    { zone := s.zones_len, owner := s.octets_len, owner_len := Slice.len origin,
      kind := responder.store.SOA, «class» := cls, ttl := soa_ttl, data := dat,
      data_len := Slice.len rdata, cut := false } with hsrow
  have hzrows1 : DnsResponderRun.zoneRows MI s1' = DnsResponderRun.zoneRows MI s ++ [zrow] := by
    show (listOf _ s1.arenas.zones).take i4.val = _
    rw [hout.zones, hi4v, take_set_succ _ _ _ hzroom]; rfl
  have hrows1 : recordRows MI s1' = recordRows MI s ++ [srow] := by
    show (listOf _ s1.arenas.records).take i5.val = _
    rw [hout.records, hi5v, take_set_succ _ _ _ hrroom]; rfl
  have hol0 : origin.length = on.flat.length := by
    have := congrArg List.length hx; simpa [wireOf] using this
  have honA : NameAt (octetsOf MI s1) s1.octets_len.val s.octets_len.val (Slice.len origin).val on := by
    refine ⟨hv, by simpa using hol0, ?_, ?_⟩
    · rw [hout.octets_len]; simp
    · rw [← hx]; simpa using hout.origin_at
  -- the view of `s1'`: the zones of `s`, then the new one with its SOA RR alone
  have hzn1 : s.zones_len.val < (zoneRows MI s1').length := by rw [hzrows1, List.length_append]; simp [hzl0]
  have hz1 : (zoneRows MI s1')[s.zones_len.val]'hzn1 = zrow := by
    rw [List.getElem_of_eq hzrows1 hzn1, List.getElem_append_right (by omega)]; simp [hzl0]
  have horg1 : orgOf MI s1' s.zones_len.val = on := orgOf_nameAt MI s1' hzn1 (by rw [hz1]; exact honA)
  have hcl1 : clOf MI s1' s.zones_len.val = fin16 cls := by rw [clOf_eq MI s1' hzn1, hz1]; rfl
  have hget : ∀ j (hj : j < (recordRows MI s).length), ∃ hj1 : j < (recordRows MI s1').length,
      (recordRows MI s1')[j]'hj1 = (recordRows MI s)[j]'hj := fun j hj =>
    ⟨by rw [hrows1, List.length_append]; omega, by
      rw [List.getElem_of_eq hrows1]; exact List.getElem_append_left hj⟩
  have hsoa1 : ∀ r ∈ zoneRRs MI s1' s.zones_len.val, r.type.val = 6 := by
    intro r hr
    obtain ⟨j, hj, hjz, hjr⟩ := (mem_zoneRRs MI s1' _ r).mp hr
    by_cases hjs : j < (recordRows MI s).length
    · rw [(hget j hjs).2] at hjz
      have := (zone_of_row MI hgw hjs).1
      omega
    · rw [(rrOf_fields hjr).1, fin16_val, List.getElem_of_eq hrows1 hj,
        List.getElem_append_right (by omega)]
      simp [hsrow, SOA_val]
  -- `mirror_cut` copies the rows `cut_rows` counted in `s`
  have hcuts : cutsTo MI s1' cls outer on s1'.records_len.val = cutsTo MI s cls outer on s.records_len.val := by
    have hlast : ¬ CutMatch MI s1' cls outer on s.records_len.val := by
      rintro ⟨y, hm⟩
      have := hm.hit.1
      rw [List.getElem_of_eq hrows1 hm.lt, List.getElem_append_right (by omega)] at this
      have := congrArg UScalar.val this
      simp [hrl0, hsrow, SOA_val, NS_val] at this
    rw [show s1'.records_len.val = s.records_len.val + 1 from hi5v, cutsTo_succ_not MI hlast]
    refine List.filter_congr fun j hj => ?_
    have hjs : j < (recordRows MI s).length := by rw [hrl0]; exact List.mem_range.mp hj
    obtain ⟨y, hy⟩ := hgw.rows _ (List.getElem_mem hjs)
    have := cutMatch_kept (cls := cls) (outer := outer) (on := on) MI (s := s) (t := s1') (by rw [hzrows1]; simp)
      (org_extend MI hgw [zrow] hzrows1 hout.octets)
      (fun k h1 h2 => by
        rw [hzrows1, List.length_append, List.length_singleton] at h2
        rw [show k = s.zones_len.val by omega, horg1]
        exact fun h => h.2 (eqv_refl _))
      (fun p hp => rrs_extend MI hgw [srow] hrows1 (by simp [hsrow, hzl0]) hout.octets p.val
        (hP.around p.val (by rw [hp]; rfl)).lt)
      hjs (hget j hjs).1 (hget j hjs).2 (rrOf_frame hy hout.octets) (zone_of_row MI hgw hjs).1
    simp [this]
  have hci := cut_rows_spec MI hlaw hgw origin cls outer on hv hy0 i hcr
  have hzout : outer ≠ some s.zones_len := fun h => by
    have := (hP.around s.zones_len.val (by rw [h]; rfl)).lt
    omega
  have hmir := mirror_walk MI hlaw (recordRows_length MI hg1) s.zones_len hzn1 origin cls outer hzout on hv hy0
    horg1 hcl1 hsoa1 (by
      rw [hcuts, ← hci, show s1'.records_len.val = s.records_len.val + 1 from hi5v]
      show _ ≤ (listOf _ s1.arenas.records).length
      rw [hout.records, List.length_set]; omega)
    ((DnsEffect.Responder.Store.mirror_cut_effect MI s1' s.zones_len origin cls outer sm).mp hm) (by simp)
    { good := hg1, rows := by simp [cutsTo], kept := ⟨_, _, rfl⟩, cap := rfl }
  have hgm := hmir.good
  obtain ⟨ri, ra, hsm⟩ := hmir.kept
  have hrowsm : recordRows MI sm = recordRows MI s ++
      srow :: (cutsTo MI s cls outer on s.records_len.val).map (copyRow MI s s.zones_len) := by
    rw [hmir.rows, hcuts, hrows1, List.append_assoc, List.singleton_append]
    congr 2
    refine List.map_congr_left fun j hj => ?_
    have hjs : j < (recordRows MI s).length := by rw [hrl0]; exact ((mem_cutsTo MI).mp hj).1
    simp only [copyRow, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjs,
      List.getElem?_eq_getElem (hget j hjs).1, (hget j hjs).2]
  have hZm : zoneRows MI sm = zoneRows MI s1' := by rw [hsm]; rfl
  have hOm : octetsOf MI sm = octetsOf MI s1 := by rw [hsm]; rfl
  have horgm : orgOf MI sm = orgOf MI s1' := by rw [hsm]; rfl
  have hclm : clOf MI sm = clOf MI s1' := by rw [hsm]; rfl
  have hnzm : NewZone MI s s.zones_len cls outer on zrow srow sm := {
    last := hzl0.symm, zones := by rw [hZm, hzrows1], rows := hrowsm,
    octets := by rw [hOm]; exact hout.octets,
    org := by rw [horgm]; exact horg1, cls := by rw [hclm]; exact hcl1,
    soa_zone := rfl, soa_kind := rfl,
    soa_name := fun x hx => by
      obtain ⟨y, hy⟩ := hgm.rows srow (by rw [hrowsm]; simp)
      rw [hy.rr, Option.some.injEq] at hx
      rw [← hx]
      exact nameAt_unique hy.owner (by rw [hOm]; exact honA) }
  -- the rows below the origin move from the zone around it
  have hmv := took_spec MI hlaw hgm origin on hv hy0 s.zones_len outer took
  have hgive : ∀ p, outer.map UScalar.val = some p → Gives MI sm on s.zones_len p := by
    intro p hp
    have ha := hP.around p hp
    have hview := org_extend MI hgw [zrow] hnzm.zones hnzm.octets p ha.lt
    have hold := rrs_extend MI hgw _ hrowsm (fun q hq => by
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hzl0.le
      · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hq
        exact hzl0.le) hnzm.octets p ha.lt
    refine { ne := by have := ha.lt; omega, cls := by rw [hview.2, hnzm.cls, ha.cls_eq], ns := fun r hr hb => ?_,
             cut := ?_ }
    · rw [hold] at hr
      exact (hP.taken (base_of MI hgw) (Or.inr ⟨hr, hp, hb⟩)).ns
    · rw [cutsAt_of MI sm (by rw [hnzm.zones, List.length_append]; have := ha.lt; omega), hview.1, hold,
        ← cutsAt_of MI s ha.lt]
      exact hP.delegated p ha.lt ha.cls_eq ha.below
  have hg2 := good_moved MI hgm hmv (by rw [hZm]; exact hzn1) hnzm.org (hmir.soa_or_ns MI hsoa1) hgive
  have hc2 := Cuts.new_zone MI hg hgm hP hnzm hmv hgive
  obtain ⟨rm, hs2⟩ := hmv.kept
  rw [hsm] at hs2
  have hoct2 : octetsOf MI s2 = octetsOf MI sm := by rw [hs2, hsm]; rfl
  have hoctl2 : s2.octets_len = s1.octets_len := by rw [hs2]
  have soaLength : rdata.length = (soaOctets soa).length := congrArg List.length isSoa
  have rows2 : recordRows MI s2 = _ := hmv.rows
  rw [hrowsm, List.map_append] at rows2
  exact {
    good := hg2
    cuts := hc2
    marked := hnzm.marked MI hg hmv hgive
    room := hout.room.trans MI (s2 := s2) ⟨by rw [hs2], hmv.cap.trans hmir.cap, by rw [hs2]; rfl, by rw [hs2], by rw [hs2], by rw [hs2]⟩
    config_eq := by rw [hs2]; exact hout.config
    sections := by rw [hs2]; exact hout.sections
    stage := by rw [hs2]; exact hout.stage
    octets := by rw [hoct2]; exact hnzm.octets
    octets_len := by rw [hoctl2, hout.octets_len, soaLength, hol0]
    zones := by rw [show zoneRows MI s2 = zoneRows MI sm by rw [hs2, hsm]; rfl]; exact hnzm.zones
    origin_at := by rw [hoct2, hOm, hoctl2]; exact honA
    old := by rw [rows2, hoct2]; exact List.take_left' (by rw [List.length_map]; exact hrl0)
    spare := by
      have count := congrArg List.length rows2
      rw [recordRows_length MI hg2] at count
      simp only [List.length_append, List.length_map, List.length_cons, hrl0, ← hci] at count
      rw [hmv.cap, hmir.cap, show (listOf _ s1'.arenas.records).length = _ from hout.room.records]
      omega
    types := fun r mem => by
      obtain ⟨old, -⟩ | ⟨-, p, old, isOuter, below⟩ := (mem_moved MI hmv _ r).mp mem
      · exact hmir.soa_or_ns MI hsoa1 r old
      · exact .inr ((hgive p isOuter).ns r old below)
    held := by
      obtain ⟨x, hx1⟩ := hgm.rows srow (by rw [hrowsm]; simp)
      obtain ⟨type, rclass, ttlRaw⟩ := rrOf_fields hx1.rr
      have flat := hout.soa_at
      rw [← hOm, show rdata.length = srow.data_len.val by simp [hsrow, Slice.length]] at flat
      exact ⟨x, { owner := hnzm.soa_name x hx1.rr, type, rclass, ttlRaw, fits := rowOk_fits hx1 hgm.sizes.octets,
                  flat := by rw [← isSoa, ← flat]; exact hx1.flat }, hmv.held ▸ hnzm.took MI hg hx1.rr⟩ }

end DnsResponderStore
