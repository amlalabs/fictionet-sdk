import DnsEngine.Lemmas.Responder.Store.NewZoneHeld
import DnsEngine.Lemmas.Responder.Store.AddZone1
import DnsEngine.Effect.Responder.Store.AddZone

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun
open DnsEffect.Responder.Store (soaOctets dataOctets)

namespace DnsResponderStore

section AddZone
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
  blocked_len : s'.blocked_len = s.blocked_len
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

/-- `add_zone` past its checks: the zone and SOA rows refused leave the
invariant and the data; written, `mirror_cut`, `move_below` and `add_record` of `ns` keep it,
and what `add_zone` puts back when `add_record` refuses keeps the data too. -/
theorem add_zone_after (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {s : responder.Server M Z R B O S X} (hg : StoreGood MI config s)
    (origin : Slice U8) (cls : U16) (soa_ttl : U32) (soa : records.Soa) (ns : records.Record)
    (hns : ∃ nameServer, ns.data = .Ns nameServer) {on : Dns.Name} (named : IsName ns.owner on)
    (hx : wireOf origin.val = on.flat)
    (outer : Option Usize) (placed : DnsEffect.Responder.Store.AddZone.Placed MI s origin cls soa_ttl outer)
    (room : DnsEffect.Responder.Store.AddZone.Room MI s origin cls outer false) :
    (∀ why (s1 : responder.Server M Z R B O S X),
      responder.store.Server.zone_rows MI s s.zones_len origin cls soa_ttl soa = ok (.Err why, s1) →
      StoreGood MI config { s1 with octets_len := s.octets_len } ∧ dataOf MI { s1 with octets_len := s.octets_len } = dataOf MI s) ∧
    (∀ (s2 : responder.Server M Z R B O S X) r1 (s3 : responder.Server M Z R B O S X),
      DnsEffect.Responder.Store.AddZone.Made MI s origin cls soa_ttl soa outer s2 →
      responder.store.Server.add_record MI s2 s.zones_len ns = ok (r1, s3) →
      (∀ u, r1 = .Ok u → StoreGood MI config s3 ∧ ZoneAdded MI s s3 on cls soa_ttl soa ns) ∧
      (∀ why, r1 = .Err why → ∀ s4, DnsEffect.Responder.Store.AddZone.GaveBack MI origin s.zones_len outer
        { s3 with zones_len := s.zones_len, records_len := s.records_len, octets_len := s.octets_len } s4 →
        StoreGood MI config s4 ∧ dataOf MI s4 = dataOf MI s)) := by
  have hgw := hg.toW MI none
  have hmark := hg.sizes.octets
  match placed with
  | .mk (good := hcl) (notBlocked := hb2') (place := hr) =>
  have hv := named.1
  have hy0 : (origin.val.drop (0#usize).val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) =
      on.flat ++ [] := by simpa [wireOf] using hx
  have hcls : 1 ≤ cls.val ∧ cls.val < 254 := by
    simp only [ne_eq, Bool.or_eq_true, decide_eq_true_eq, not_or, ge_iff_le, UScalar.le_equiv, not_le] at hcl
    obtain ⟨⟨h1, h2⟩, -⟩ := hcl
    refine ⟨?_, by scalar_tac⟩
    have : cls.val ≠ 0 := by intro h0; exact h1 (UScalar.eq_of_val_eq (by simpa using h0))
    omega
  have httl : soa_ttl.val < 2 ^ 31 := by
    simp only [ne_eq, Bool.or_eq_true, decide_eq_true_eq, not_or, ge_iff_le, UScalar.le_equiv, not_le] at hcl
    have := hcl.2; scalar_tac
  have hnsk : ns.data.kind = ok responder.store.NS := by
    obtain ⟨nameServer, h⟩ := hns
    rw [h]; exact DnsEffect.Responder.Store.ns_kind nameServer
  obtain ⟨b2, hb2, hb2v⟩ := is_blocked_spec MI hlaw hgw origin 0#usize on [] hv (by simpa [wireOf] using hx)
  rw [hb2, ok.injEq] at hb2'
  subst hb2'
  have hblk0 := hb2v rfl
  have hP := zone_place_ok_spec MI hlaw hgw (Cuts.of_good MI hg) origin cls on hv hx outer hr
  match room with
  | .mk (c := i) (n := rows) (m := i2) (zs := sl) (rs := sl1) (cut := hcr) (rows := hrows) (zones := hsl)
      (need := hi2) (records := hsl1) (verdict := verdict) .. =>
  have hroom : ¬ (((s.zones_len >= Slice.len sl) || (i2 > Slice.len sl1)) = true) := by
    rw [verdict]; simp
  have hrowsv : rows.val = 3 + i.val := by have := add_val hrows; simpa using this
  have hi2v := add_val hi2
  have hsll := listOf_ok _ _ _ hsl
  have hsll1 := listOf_ok _ _ _ hsl1
  have hzroom : s.zones_len.val < (listOf MI.coreconvertAsRefSelf_ZonesSliceZoneRowInst s.arenas.zones).length := by
    rw [hsll]
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, ge_iff_le, UScalar.le_equiv, not_le,
      gt_iff_lt, UScalar.lt_equiv, not_lt, Slice.len_val] at hroom
    simpa [Slice.length] using hroom.1
  have hrroom : s.records_len.val <
      (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst s.arenas.records).length := by
    rw [hsll1]
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, ge_iff_le, UScalar.le_equiv, not_le,
      gt_iff_lt, UScalar.lt_equiv, not_lt, Slice.len_val] at hroom
    have := hroom.2
    simp only [Slice.length] at this ⊢
    omega
  have hrfit : s.records_len.val + 3 + i.val ≤
      (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst s.arenas.records).length := by
    rw [hsll1]
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, ge_iff_le, UScalar.le_equiv, not_le,
      gt_iff_lt, UScalar.lt_equiv, not_lt, Slice.len_val] at hroom
    have := hroom.2
    simp only [Slice.length] at this ⊢
    omega
  refine ⟨fun why s1 hzr => ?_, fun s2 r1 s3 made har => ?_⟩
  · obtain ⟨hzerr, -⟩ := zone_rows_spec MI hlaw hgw s.zones_len origin cls soa_ttl soa _ hzroom
      hrroom on hv hx hzr
    exact ⟨StoreGood.ofCuts MI (good_of_kept MI hgw (hzerr why rfl)) (fun _ _ h => by cases h)
      (Cuts.of_kept MI hgw (hzerr why rfl) (Cuts.of_good MI hg)), (SameView.of_kept MI hgw (hzerr why rfl)).data⟩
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
  set zrow : responder.ZoneRow :=
    { responder.ZoneRow.EMPTY with
      origin := s.octets_len, origin_len := Slice.len origin, «class» := cls, soa := s.records_len }
    with hzrow
  set srow : responder.RecordRow :=
    { responder.RecordRow.EMPTY with
      zone := s.zones_len, owner := s.octets_len, owner_len := Slice.len origin,
      kind := responder.store.SOA, «class» := cls, ttl := soa_ttl, data := dat,
      data_len := Slice.len rdata } with hsrow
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
  have hcl1 : clOf MI s1' s.zones_len.val = fin16 cls := by rw [clOf_eq MI s1' hzn1, hz1]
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
  obtain ⟨hg3, hout3, hcut3⟩ := add_record_goodW MI hlaw hg2 s.zones_len ns named hnsk r1 har
  -- the zone rows and the origin of the new zone, through to `s3`
  have hzs3 : s3.arenas.zones = s1.arenas.zones := by rw [hout3.grows.zones, hs2]
  have hzl3 : s3.zones_len = i4 := by rw [hout3.grows.zones_len, hs2]
  have hoctl2 : s2.octets_len = s1.octets_len := by rw [hs2]
  have hoct2 : octetsOf MI s2 = octetsOf MI s1 := by rw [hs2]; rfl
  have hon2 : NameAt (octetsOf MI s2) s2.octets_len.val s.octets_len.val (Slice.len origin).val on := by
    rw [hoct2, hoctl2]; exact honA
  have hon3 := nameAt_frame hon2 hout3.grows.octets hout3.grows.mark
  have eF : Frame (octetsOf MI s) (octetsOf MI s3) s.octets_len.val :=
    frame_trans hout.octets (hoct2 ▸ hoctl2 ▸ hout3.grows.octets) (by rw [hout.octets_len]; omega)
  refine ⟨fun u3 hu3 => ?_, fun why hwhy => ?_⟩
  · subst hu3
    have took3 := hout3.added (by cases u3; rfl)
    refine ⟨StoreGood.ofCuts MI hg3 (fun p hp hw => ?_) (hcut3 hc2), ?_⟩
    swap
    · have rows3 : zoneRows MI s3 = zoneRows MI s ++ [zrow] := by
        rw [← hnzm.zones, hsm]; simp only [DnsResponderRun.zoneRows, hzs3, hzl3]; rfl
      have hlast : (zoneRows MI s).length < (zoneRows MI s3).length := by rw [rows3]; simp
      obtain ⟨x, hx1⟩ := hgm.rows srow (by rw [hrowsm]; simp)
      obtain ⟨type, rclass, ttlRaw⟩ := rrOf_fields hx1.rr
      have fits := rowOk_fits hx1 hgm.sizes.octets
      have flat := hout.soa_at
      rw [← hOm, show rdata.length = srow.data_len.val by simp [hsrow, Slice.length]] at flat
      obtain ⟨y, isNs, tookNs⟩ := hout3.took (by cases u3; rfl)
      have cls2 : clOf MI s2 s.zones_len.val = fin16 cls := by rw [← hnzm.cls, hs2, hsm]; rfl
      exact {
        sections := by rw [hout3.grows.sections, hs2]; exact hout.sections
        blocked_len := by rw [hout3.grows.blocked_len, hs2]; exact hout.blocked_len
        one := by rw [rows3]; simp
        old := org_extend MI hgw [zrow] rows3 eF
        origin := orgOf_nameAt MI s3 hlast (by simpa [rows3, hzrow] using hon3)
        rclass := by rw [clOf_eq MI s3 hlast]; simp [rows3, hzrow]
        held := ⟨x, y, _, {
          owner := hnzm.soa_name x hx1.rr, type, rclass, ttlRaw, fits
          flat := by rw [← isSoa, ← flat]; exact hx1.flat }, hmv.held ▸ hnzm.took MI hg hx1.rr, cls2 ▸ isNs, tookNs⟩ }
    rw [Option.some.injEq] at hw
    subst hw
    obtain ⟨y, hy, hyt, hye⟩ := took3.holds
    have hzr3 : (DnsResponderRun.zoneRows MI s3)[s.zones_len.val]'hp =
        { responder.ZoneRow.EMPTY with
          origin := s.octets_len, origin_len := Slice.len origin, «class» := cls,
          soa := s.records_len } := by
      simp only [DnsResponderRun.zoneRows, hzs3, hzl3, hout.zones]
      simp []
    have hrules := hg3.zones _ (zoneOf_mem MI s3 s.zones_len.val hp)
    rw [hzr3] at hrules ⊢
    have hzo : (zoneOf MI s3 s.zones_len.val
        { responder.ZoneRow.EMPTY with
          origin := s.octets_len, origin_len := Slice.len origin, «class» := cls,
          soa := s.records_len }).1.origin = on := by
      simp only [zoneOf, nameAt_of hon3]; rfl
    refine apexNs_iff.mpr ⟨y, { mem := hy, owner := by rw [hzo]; exact hye, rclass := ?_,
                                type := ?_ }⟩
    · exact (hrules.in_zone y hy).1
    · rw [hyt, fin16_val, NS_val]; rfl
  · subst hwhy
    intro s4 back
    have hk3 := hout3.kept why rfl
    set s3' : responder.Server M Z R B O S X :=
      { s3 with zones_len := s.zones_len, records_len := s.records_len, octets_len := s.octets_len } with hs3'
    have hle : s.records_len.val ≤ s2.records_len.val := by
      rw [← recordRows_length MI hg2, hmv.rows, hrowsm, List.length_map, List.length_append, hrl0]; omega
    have hcap3 : (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst s3.arenas.records).length =
        (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst s.arenas.records).length := by
      rw [hk3.records, hmv.cap, hmir.cap]
      show (listOf _ s1.arenas.records).length = _
      rw [hout.records, List.length_set]
    -- the first rows of `s3` are those of `s`, some of them moved
    have hrows3 : recordRows MI s3' = (recordRows MI s).map
        (moveRow (octetsOf MI sm) on (outer.map UScalar.val) s.zones_len) := by
      show (listOf _ s3.arenas.records).take s.records_len.val = _
      have := congrArg (List.take s.records_len.val) hmv.rows
      rw [hrowsm, List.map_append, List.take_left' (by rw [List.length_map]; exact hrl0)] at this
      rw [hk3.records, ← this, recordRows, List.take_take, Nat.min_eq_left hle]
    have hread : ∀ {r}, r ∈ recordRows MI s → ∃ y, rrOf (octetsOf MI sm) r = some y ∧ rrOf (octetsOf MI s3) r = some y ∧
        NameAt (octetsOf MI s3) s.octets_len.val r.owner.val r.owner_len.val y.name := fun hr =>
      have ⟨y, hy⟩ := hgw.rows _ hr
      ⟨y, (rrOf_frame hy (by rw [hOm]; exact hout.octets)).trans hy.rr, (rrOf_frame hy eF).trans hy.rr,
        nameAt_frame hy.owner eF (le_refl _)⟩
    have hback := gave_back_spec MI hlaw (s := s3') (hcap3 ▸ hg.sizes.records) (fun r' hr' => by
      rw [hrows3] at hr'
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
      obtain ⟨y, -, hy, hn⟩ := hread hr
      exact ⟨y, _, (rrOf_moveRow _ _ _ _ _ r).trans hy, by unfold moveRow; split <;> exact hn⟩)
      origin on hv hy0 s.zones_len outer back
    obtain ⟨rb, hs4⟩ := hback.kept
    have eZ : DnsResponderRun.zoneRows MI s4 = DnsResponderRun.zoneRows MI s := by
      rw [hs4]
      show (listOf _ s3.arenas.zones).take s.zones_len.val = (listOf _ s.arenas.zones).take s.zones_len.val
      rw [hzs3, hout.zones, List.take_set_of_le (le_refl _)]
    have eR : recordRows MI s4 = recordRows MI s := by
      rw [hback.rows, hrows3, List.map_map]
      refine (List.map_congr_left fun r hr => ?_).trans (List.map_id _)
      obtain ⟨y, hy, hy3, -⟩ := hread hr
      refine moveRow_back (fun h => ?_) hy hy3
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
      have := (zone_of_row MI hgw hj).1
      rw [h] at this
      omega
    have eF4 : Frame (octetsOf MI s) (octetsOf MI s4) s.octets_len.val := by rw [hs4]; exact eF
    have view := SameView.of_frame MI hgw eZ eR eF4
    refine ⟨StoreGood.ofCuts MI (good_of_view MI hgw ?_ eZ eR ?_ (by rw [hs4]) (by rw [hs4]) ?_ (by rw [hs4]) ?_
      (hback.cap.trans hcap3) ?_ eF4 ?_ ?_ ?_) (fun _ _ h => by cases h)
      (Cuts.of_view MI view (Cuts.of_good MI hg)), view.data⟩
    all_goals rw [hs4]
    · show s3.config = s.config
      rw [hk3.config, hs2]; exact hout.config
    · show (listOf _ s3.arenas.blocked).take s3.blocked_len.val = (listOf _ s.arenas.blocked).take s.blocked_len.val
      rw [hk3.blocked, hk3.blocked_len, hs2]
      show (listOf _ s1.arenas.blocked).take s1.blocked_len.val = _
      rw [hout.blocked, hout.blocked_len]
    · show s3.blocked_len = s.blocked_len
      rw [hk3.blocked_len, hs2]; exact hout.blocked_len
    · show (listOf _ s3.arenas.zones).length = _
      rw [hzs3, hout.zones, List.length_set]
    · show (listOf _ s3.arenas.blocked).length = _
      rw [hk3.blocked, hs2]
      show (listOf _ s1.arenas.blocked).length = _
      rw [hout.blocked]
    · show (octetsOf MI s3).length = _
      rw [hk3.octets_length, hoct2, hout.octets_length]
    · intro st hst
      obtain ⟨st1, hst1, hl1⟩ := hout.stage st hst
      have hst2 : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s2.arenas.stage = ok st1 := by
        rw [hs2]; exact hst1
      obtain ⟨st3, hst3, hl3⟩ := hk3.stage st1 hst2
      exact ⟨st3, hst3, by rw [hl3, hl1]⟩
    · show s3.arenas.sections = s.arenas.sections
      rw [hk3.sections, hs2]; exact hout.sections

/-- What a call of `add_zone` leaves: the invariant, the data too when it refuses, and the zone after the others when it accepts. -/
structure AddZoneOut (config : responder.Config) (s s' : responder.Server M Z R B O S X) (zone : responder.store.Zone) (on : Dns.Name)
    (result : core.result.Result Usize responder.Refusal) : Prop where
  good : StoreGood MI config s'
  refused : ∀ why, result = .Err why → dataOf MI s' = dataOf MI s
  added : ∀ z, result = .Ok z →
    z = s.zones_len ∧ ZoneAdded MI s s' on zone.class zone.soa_ttl_s zone.soa (DnsEffect.Responder.Store.AddZone.ns zone)

theorem add_zone_out (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config} {s s' : responder.Server M Z R B O S X}
    (hg : StoreGood MI config s) {zone : responder.store.Zone} {on : Dns.Name} (named : IsName zone.origin on)
    {result : core.result.Result Usize responder.Refusal} (h : responder.store.Server.add_zone MI s zone = ok (result, s')) :
    AddZoneOut MI config s s' zone on result := by
  have after := fun outer => add_zone_after MI hlaw hg (DnsEffect.Names.nameBytes zone.origin) zone.class
    zone.soa_ttl_s zone.soa (DnsEffect.Responder.Store.AddZone.ns zone) ⟨_, rfl⟩ named named.2 outer
  match (DnsEffect.Responder.Store.add_zone_effect MI s zone result s').mp h with
  | .data .. | .blocked .. | .misplaced .. | .noRoom .. => exact ⟨hg, fun _ _ => rfl, nofun⟩
  | .rowsFail (placed := placed) (room := room) (rows := rows) .. =>
    have ⟨good, same⟩ := (after _ placed room).1 _ _ rows
    exact ⟨good, fun _ _ => same, nofun⟩
  | .nsFails (placed := placed) (room := room) (made := made) (add := add) (back := back) =>
    have ⟨good, same⟩ := ((after _ placed room).2 _ _ _ made add).2 _ rfl _ back
    exact ⟨good, fun _ _ => same, nofun⟩
  | .added (placed := placed) (room := room) (made := made) (add := add) .. =>
    have ⟨good, added⟩ := ((after _ placed room).2 _ _ _ made add).1 _ rfl
    exact ⟨good, nofun, by rintro _ ⟨⟩; exact ⟨rfl, added⟩⟩

end AddZone


end DnsResponderStore
