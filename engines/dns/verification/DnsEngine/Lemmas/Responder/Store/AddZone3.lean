import DnsEngine.Lemmas.Responder.Store.AddZone2
import DnsEngine.Effect.Responder.Store.AddZone
import DnsEngine.Effect.Responder.Store.MirrorCut
import DnsEngine.Effect.Responder.Store.CutRows

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun

namespace DnsResponderStore
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

section AddZone
variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

/-- A refused call that left everything read as it was keeps the invariant. -/
theorem good_of_kept {config : responder.Config} {s t : responder.Server M Z R B O S X}
    {w : Option Nat} (hg : StoreGoodW MI w config s) (hk : Kept MI s t) : StoreGoodW MI w config t := by
  refine good_of_view MI hg hk.config ?_ ?_ ?_ hk.zones_len hk.records_len hk.blocked_len
    hk.octets_len ?_ ?_ ?_ hk.octets hk.octets_length hk.stage hk.sections
  · simp only [DnsResponderRun.zoneRows, hk.zones, hk.zones_len]
  · simp only [recordRows, hk.records, hk.records_len]
  · simp only [blockedRows, hk.blocked, hk.blocked_len]
  · rw [hk.zones]
  · rw [hk.records]
  · rw [hk.blocked]

/-- A state whose zone rows are those of `s` and more, its octets kept below
the mark: the view reads the zones of `s` as `s` does. -/
theorem org_extend {config : responder.Config} {s s2 : responder.Server M Z R B O S X} {w : Option Nat}
    (hg : StoreGoodW MI w config s) (extra : List responder.ZoneRow)
    (hz : DnsResponderRun.zoneRows MI s2 = DnsResponderRun.zoneRows MI s ++ extra)
    (hf : Frame (octetsOf MI s) (octetsOf MI s2) s.octets_len.val) :
    ∀ k, k < (DnsResponderRun.zoneRows MI s).length → orgOf MI s2 k = orgOf MI s k ∧ clOf MI s2 k = clOf MI s k := by
  intro k hk
  have hk2 : k < (DnsResponderRun.zoneRows MI s2).length := by rw [hz, List.length_append]; omega
  have he : (DnsResponderRun.zoneRows MI s2)[k]'hk2 = (DnsResponderRun.zoneRows MI s)[k]'hk := by
    rw [List.getElem_of_eq hz hk2]; exact List.getElem_append_left hk
  obtain ⟨n0, hn0⟩ := (hg.zoneRowsOk k hk).origin
  refine ⟨?_, ?_⟩
  · rw [orgOf_eq MI s2 hk2, orgOf_eq MI s hk, he]
    simp only [zoneOf, nameAt_of hn0, nameAt_of (nameAt_frame hn0 hf (le_refl _))]
  · rw [clOf_eq MI s2 hk2, clOf_eq MI s hk, he]

/-- A state whose record rows are those of `s` and rows of zones past those of
`s`, its octets kept below the mark: the zones of `s` hold what they held. -/
theorem rrs_extend {config : responder.Config} {s s2 : responder.Server M Z R B O S X} {w : Option Nat}
    (hg : StoreGoodW MI w config s) (more : List responder.RecordRow)
    (hr : recordRows MI s2 = recordRows MI s ++ more)
    (hm : ∀ r ∈ more, (DnsResponderRun.zoneRows MI s).length ≤ r.zone.val)
    (hf : Frame (octetsOf MI s) (octetsOf MI s2) s.octets_len.val) :
    ∀ k, k < (DnsResponderRun.zoneRows MI s).length → zoneRRs MI s2 k = zoneRRs MI s k := by
  intro k hk
  simp only [zoneRRs]
  rw [hr, List.filter_append]
  have : more.filter (fun r => decide (r.zone.val = k)) = [] := by
    rw [List.filter_eq_nil_iff]; intro r hr'; have := hm r hr'; simp; omega
  rw [this, List.append_nil]
  apply List.filterMap_congr
  intro r hr'
  obtain ⟨x, hx⟩ := hg.rows r (List.mem_of_mem_filter hr')
  exact rrOf_frame hx hf

/-- Copy `q` in the rows of `s2` of row `j` of `s`, a `CutMatch` row, into the
zone `s` adds. -/
structure CopyOf (s s2 : responder.Server M Z R B O S X) (cls : U16) (on : Dns.Name) (q : responder.RecordRow)
    (j : Nat) : Prop where
  lt : j < (recordRows MI s).length
  match_ : CutMatch MI s cls on j
  rr_eq : rrOf (octetsOf MI s2) q = rrOf (octetsOf MI s) ((recordRows MI s)[j]'lt)
  eq : q = { (recordRows MI s)[j]'lt with zone := s.zones_len }

/-- RR `c`, held by zone `j` below `n`, is an NS RR of CLASS `cls` owned by
`on`. -/
@[mk_iff nsHeldIn_iff]
structure NsHeldIn (n : Nat) (rrs : Nat → List Dns.RR) (cls : Fin (2 ^ 16)) (on : Dns.Name) (c : Dns.RR)
    (j : Nat) : Prop where
  lt : j < n
  mem : c ∈ rrs j
  ns : c.type.val = Dns.RRType.ns
  rclass : c.rclass = cls
  owner : Dns.Name.Equiv c.name on

/-- `add_zone` past its checks: the zone and SOA rows refused leave the
invariant; written, `mirror_cut` and `add_record` of `ns` keep it, whether
`add_record` accepts or refuses. -/
theorem add_zone_after (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {s : responder.Server M Z R B O S X} (hg : StoreGood MI config s)
    (origin : Slice U8) (cls : U16) (soa_ttl : U32) (soa : Slice U8) (ns : responder.store.Data)
    (placed : DnsEffect.Responder.Store.AddZone.Placed MI s origin cls soa_ttl ns)
    (room : DnsEffect.Responder.Store.AddZone.Room MI s origin cls false) :
    (∀ why (s1 : responder.Server M Z R B O S X),
      responder.store.Server.zone_rows MI s s.zones_len origin cls soa_ttl soa = ok (.Err why, s1) →
      StoreGood MI config { s1 with octets_len := s.octets_len }) ∧
    (∀ (s2 : responder.Server M Z R B O S X) r1 (s3 : responder.Server M Z R B O S X),
      DnsEffect.Responder.Store.AddZone.Made MI s origin cls soa_ttl soa s2 →
      responder.store.Server.add_record MI s2 s.zones_len ns = ok (r1, s3) →
      (∀ u, r1 = .Ok u → StoreGood MI config s3) ∧
      (∀ why, r1 = .Err why → StoreGood MI config
        { s3 with zones_len := s.zones_len, records_len := s.records_len, octets_len := s.octets_len })) := by
  have hgw := hg.toW MI none
  have hmark := hg.sizes.octets
  match placed with
  | .mk (b1 := b1) (valid := hb) (good := hcl) (nsOwner := hb1) (nsGood := hns) (notBlocked := hb2') (place := hr) =>
  obtain ⟨on, hv, hx⟩ := names_valid_true origin hb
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
  have hnsk : ns.kind = responder.store.NS := by
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_eq_eq_not, Bool.not_true, not_or,
      not_not] at hns
    exact hns.1
  have hb1t : b1 = true := by
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_eq_eq_not, Bool.not_true, not_or,
      not_not] at hns
    simpa using hns.2
  obtain ⟨b2, hb2, hb2v⟩ := is_blocked_spec MI hlaw hgw origin on hv hx
  rw [hb2, ok.injEq] at hb2'
  subst hb2'
  have hblk0 := hb2v rfl
  have hpl := zone_place_ok_spec MI hlaw hgw origin cls on hv hx hr
  have hplace := zone_place_ok_place MI hlaw hgw (Cuts.of_good MI hg).nested origin cls on hv hx hr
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
    exact StoreGood.ofCuts MI (good_of_kept MI hgw (hzerr why rfl)) (fun _ _ h => by cases h)
      (Cuts.of_kept MI hgw (hzerr why rfl) (Cuts.of_good MI hg))
  match made with
  | .mk (u := u2) (s1 := s1) (z1 := i4) (n1 := i5) (rows := hzr) (zones := hi4) (records := hi5) (mirror := hm) .. =>
  obtain ⟨-, hzok⟩ := zone_rows_spec MI hlaw hgw s.zones_len origin cls soa_ttl soa _ hzroom
    hrroom on hv hx hzr
  obtain ⟨dat, hout⟩ := hzok (by cases u2; rfl)
  have hi4v : i4.val = s.zones_len.val + 1 := by have := add_val hi4; simpa using this
  have hi5v : i5.val = s.records_len.val + 1 := by have := add_val hi5; simpa using this
  have hg1 := new_zone_good MI hg origin cls soa_ttl soa on hv hx hcls httl hblk0 hpl hzroom hrroom dat
    hout i4 i5 hi4v hi5v
  set s1' : responder.Server M Z R B O S X := { s1 with zones_len := i4, records_len := i5 } with hs1'
  obtain ⟨zr, rr, hmo⟩ := (DnsEffect.Responder.Store.mirror_cut_effect MI s1' s.zones_len s2).mp hm
  have hzr0 := hmo.zone; have hloop := hmo.walk; have hm := hmo.server
  obtain ⟨ri, ra⟩ := rr
  have hzl1 : s.zones_len.val < s1'.zones_len.val := by show _ < i4.val; omega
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
      data_len := Slice.len soa } with hsrow
  have hzrows1 : DnsResponderRun.zoneRows MI s1' = DnsResponderRun.zoneRows MI s ++ [zrow] := by
    show (listOf _ s1.arenas.zones).take i4.val = _
    rw [hout.zones, hi4v, take_set_succ _ _ _ hzroom]; rfl
  have hrows1 : recordRows MI s1' = recordRows MI s ++ [srow] := by
    show (listOf _ s1.arenas.records).take i5.val = _
    rw [hout.records, hi5v, take_set_succ _ _ _ hrroom]; rfl
  have hrowz : ∀ r ∈ recordRows MI s, r.zone.val < s.zones_len.val := by
    intro r hr; obtain ⟨y, hy⟩ := hgw.rows r hr; have := zone_lt hy; rw [hzl0] at this; exact this
  have hrrOld : ∀ r ∈ recordRows MI s, rrOf (octetsOf MI s1) r = rrOf (octetsOf MI s) r := by
    intro r hr; obtain ⟨x, hx⟩ := hgw.rows r hr; exact rrOf_frame hx hout.octets
  have hol0 : origin.length = on.flat.length := by
    have := congrArg List.length hx; simpa [wireOf] using this
  have honA : NameAt (octetsOf MI s1) s1.octets_len.val s.octets_len.val (Slice.len origin).val on := by
    refine ⟨hv, by simpa using hol0, ?_, ?_⟩
    · rw [hout.octets_len]; simp
    · rw [← hx]; simpa using hout.origin_at
  have hzrz : zr = zrow := by
    obtain ⟨hzl1', hzv⟩ := zone_view MI hlaw hg1 s.zones_len hzl1
    rw [hzr0, ok.injEq] at hzv
    rw [hzv]
    have e := List.getElem_of_eq hzrows1 hzl1'
    rw [e, List.getElem_append_right (by omega)]
    simp [hzl0]
  have hzrc : zr.class = cls := by rw [hzrz]
  -- what `mirror_cut` copies, counted as `cut_rows` counts
  have hmm : ∀ j, j < s.records_len.val →
      (MirrorMatch MI s1' s.zones_len zr.class on j ↔ CutMatch MI s cls on j) := by
    intro j hj
    have hjs : j < (recordRows MI s).length := by rw [hrl0]; exact hj
    have hj1 : j < (recordRows MI s1').length := by rw [hrows1, List.length_append]; omega
    have he : (recordRows MI s1')[j]'hj1 = (recordRows MI s)[j]'hjs := by
      rw [List.getElem_of_eq hrows1 hj1]; exact List.getElem_append_left hjs
    have hrr : rrOf (octetsOf MI s1') ((recordRows MI s)[j]'hjs) =
        rrOf (octetsOf MI s) ((recordRows MI s)[j]'hjs) := hrrOld _ (List.getElem_mem hjs)
    have hzne : ((recordRows MI s)[j]'hjs).zone ≠ s.zones_len := by
      intro hzz; have := hrowz _ (List.getElem_mem hjs); rw [hzz] at this; omega
    constructor
    · rintro ⟨hj', y, hmm⟩
      have hy := hmm.rr; have hk := hmm.kind_ns; have hc := hmm.class_eq
      rw [he, hrr] at hy
      rw [he] at hk hc
      exact ⟨y, { lt := hjs, rr := hy, hit := ⟨hk, by rw [hc, hzrc], hmm.name_equiv⟩ }⟩
    · rintro ⟨y, hcm⟩
      obtain ⟨hk, hc, he'⟩ := hcm.hit
      have hy := hcm.rr
      exact ⟨hj1, y, {
        rr := by rw [he, hrr]; exact hy, zone_ne := by rw [he]; exact hzne,
        kind_ns := by rw [he]; exact hk, class_eq := by rw [he, hc, hzrc], name_equiv := he' }⟩
  have hmmR : ¬ MirrorMatch MI s1' s.zones_len zr.class on s.records_len.val := by
    rintro ⟨hj', y, hmm⟩
    apply hmm.zone_ne
    rw [List.getElem_of_eq hrows1 hj', List.getElem_append_right (by omega)]
    simp [hrl0, hsrow]
  have hcount : matchCount (MirrorMatch MI s1' s.zones_len zr.class on) (s.records_len.val + 1) = i.val := by
    rw [matchCount_succ_neg _ _ hmmR, matchCount_congr _ _ _ hmm]
    have hci := cut_rows_walk MI hlaw hgw origin on hv hy0 cls
      ((DnsEffect.Responder.Store.cut_rows_effect MI s origin cls i).mp hcr) (by simp)
    simp [matchCount] at hci
    omega
  have hon1' : NameAt (octetsOf MI s1') s1'.octets_len.val zr.origin.val zr.origin_len.val on := by
    rw [hzrz]; exact honA
  have hroomS : s1'.records_len.val + matchCount (MirrorMatch MI s1' s.zones_len zr.class on) s1'.records_len.val <
      (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst s1'.arenas.records).length := by
    show i5.val + matchCount (MirrorMatch MI s1' s.zones_len zr.class on) i5.val <
      (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst s1.arenas.records).length
    rw [hi5v, hcount, hout.records, List.length_set]
    omega
  obtain ⟨hg2, hkm2, hmr2⟩ := mirror_walk MI hlaw s1' s.zones_len zr hzr0 hzl1 on hon1'
    (recordRows_length MI hg1) hroomS hloop hg1
    {
      zones := rfl,
      blocked := rfl,
      octets := rfl,
      stage := rfl,
      sections := rfl,
      length := rfl,
      pre := rfl,
      count := le_refl _ }
    ⟨[], {
      rows_eq := (List.append_nil _).symm, bef_eq := by simp, copies_match := by simp,
      covered := fun j _ hj0 _ => absurd hj0 (by simp), length_eq := by simp [matchCount],
      pairwise_lt := List.Pairwise.nil, copies_below := fun q hq => absurd hq (by simp) }⟩ (by simp)
  have hs2 : s2 = { s1' with records_len := ri, arenas := ra } := hm
  rw [← hs2] at hg2 hkm2 hmr2
  obtain ⟨hg3, hout3, hcut3⟩ := add_record_goodW MI hlaw hg2 s.zones_len ns r1 har
  -- the zone rows and the origin of the new zone, through to `s3`
  have hzs3 : s3.arenas.zones = s1.arenas.zones := by
    rw [hout3.grows.zones, hkm2.zones]
  have hzl3 : s3.zones_len = i4 := by
    rw [hout3.grows.zones_len, hs2]
  have hoctl2 : s2.octets_len = s1.octets_len := by rw [hs2]
  have hoct2 : octetsOf MI s2 = octetsOf MI s1 := by
    show wireOf (listOf _ s2.arenas.octets) = wireOf (listOf _ s1.arenas.octets)
    rw [show s2.arenas.octets = s1'.arenas.octets from hkm2.octets]
  have hol : origin.length = on.flat.length := by
    have := congrArg List.length hx; simpa [wireOf] using this
  have hon1 : NameAt (octetsOf MI s1) s1.octets_len.val s.octets_len.val (Slice.len origin).val on := by
    refine ⟨hv, by simpa using hol, ?_, ?_⟩
    · rw [hout.octets_len]; simp
    · rw [← hx]; simpa using hout.origin_at
  have hon3 : NameAt (octetsOf MI s3) s3.octets_len.val s.octets_len.val (Slice.len origin).val on := by
    have hf2 : Frame (octetsOf MI s1) (octetsOf MI s2) s1.octets_len.val :=
      ⟨hout.octets_room, by rw [hoct2]; exact hout.octets_room, by rw [hoct2]⟩
    have hn2 := nameAt_frame hon1 hf2 (le_refl _)
    rw [← hoctl2] at hn2
    exact nameAt_frame hn2 hout3.grows.octets hout3.grows.mark
  -- the policy after `mirror_cut`: `s` with zone `n`, its SOA RR and the NS RRs at its origin
  have hc2 : Cuts MI s2 := by
    obtain ⟨L2, hmr2a⟩ := hmr2
    have hL2 := hmr2a.rows_eq; have hL2c := hmr2a.copies_match
    have hL2cov := hmr2a.covered; have hL2p := hmr2a.pairwise_lt
    have hcs := Cuts.of_good MI hg
    have hB := base_of MI hgw
    have hzrows2 : DnsResponderRun.zoneRows MI s2 = DnsResponderRun.zoneRows MI s ++ [zrow] := by
      rw [← hzrows1]
      show (listOf _ s2.arenas.zones).take s2.zones_len.val = (listOf _ s1'.arenas.zones).take s1'.zones_len.val
      rw [hkm2.zones, show s2.zones_len = s1'.zones_len by rw [hs2]]
    have hrows2 : recordRows MI s2 = recordRows MI s ++ (srow :: L2) := by
      rw [hL2, hrows1, List.append_assoc]; rfl
    have hf2 : Frame (octetsOf MI s) (octetsOf MI s2) s.octets_len.val := by rw [hoct2]; exact hout.octets
    have hn : (DnsResponderRun.zoneRows MI s).length < (DnsResponderRun.zoneRows MI s2).length := by
      rw [hzrows2, List.length_append]; simp
    have hl2 : (DnsResponderRun.zoneRows MI s2).length = (DnsResponderRun.zoneRows MI s).length + 1 := by
      rw [hzrows2, List.length_append]; simp
    have hzn : (DnsResponderRun.zoneRows MI s2)[(DnsResponderRun.zoneRows MI s).length]'hn = zrow := by
      rw [List.getElem_of_eq hzrows2 hn, List.getElem_append_right (by omega)]
      simp
    have horgcl := org_extend MI hgw [zrow] hzrows2 hf2
    have hon2 : NameAt (octetsOf MI s2) s2.octets_len.val s.octets_len.val (Slice.len origin).val on := by
      rw [hoct2, hoctl2]; exact honA
    have horg' : orgOf MI s2 (DnsResponderRun.zoneRows MI s).length = on := by
      rw [orgOf_eq MI s2 hn, hzn]
      simp only [zoneOf, hzrow, nameAt_of hon2]; rfl
    have hcl' : clOf MI s2 (DnsResponderRun.zoneRows MI s).length = fin16 cls := by
      rw [clOf_eq MI s2 hn, hzn]
    -- the copies' zone is the new one
    have hL2z : ∀ q ∈ L2, q.zone = s.zones_len := by
      intro q hq; obtain ⟨j, hj, -, hqe⟩ := hL2c q hq; rw [hqe]
    have hrrOld2 := rrs_extend MI hgw (srow :: L2) hrows2 (fun r hr => by
      rcases List.mem_cons.mp hr with hr | hr
      · rw [hr, hzl0]
      · rw [hL2z r hr, hzl0]) hf2
    -- the SOA RR
    obtain ⟨soaRR, hsoaok⟩ := hg2.rows srow (by rw [hrows2]; simp)
    have hsoan : soaRR.name = on := by
      have h1 := hsoaok.owner
      rw [hsrow] at h1
      exact nameAt_unique h1 hon2
    have hsoaf := rrOf_fields hsoaok.rr
    -- a copy's RR is that of the row it copies, of the store `s`
    have hcopyrr : ∀ q ∈ L2, ∃ j, CopyOf MI s s2 cls on q j := by
      intro q hq
      obtain ⟨j, hj, hmj, hqe⟩ := hL2c q hq
      have hjR : j < s.records_len.val := by
        have hj2 : j < s.records_len.val + 1 := by
          have := hj
          rw [hrows1, List.length_append, hrl0] at this
          simpa using this
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj2) with h' | h'
        · exact h'
        · exact (hmmR (by rw [← h']; exact hmj)).elim
      have hjs : j < (recordRows MI s).length := by rw [hrl0]; exact hjR
      have he : (recordRows MI s1')[j]'hj = (recordRows MI s)[j]'hjs := by
        rw [List.getElem_of_eq hrows1 hj]; exact List.getElem_append_left hjs
      refine ⟨j, { lt := hjs, match_ := (hmm j hjR).mp hmj, rr_eq := ?_, eq := by rw [hqe, he] }⟩
      rw [hqe, he, hoct2]
      have e : rrOf (octetsOf MI s1) { (recordRows MI s)[j]'hjs with zone := s.zones_len } =
          rrOf (octetsOf MI s1) ((recordRows MI s)[j]'hjs) := by unfold rrOf; rfl
      rw [e]
      exact hrrOld _ (List.getElem_mem hjs)
    -- a copy of row `j`, read in `s2`, is row `j`'s RR in `s`
    have hcopy2 : ∀ j (hj : j < (recordRows MI s1').length), MirrorMatch MI s1' s.zones_len zr.class on j →
        ∃ hjs : j < (recordRows MI s).length, CutMatch MI s cls on j ∧
          rrOf (octetsOf MI s2) { (recordRows MI s1')[j]'hj with zone := s.zones_len } =
            rrOf (octetsOf MI s) ((recordRows MI s)[j]'hjs) := by
      intro j hj hmj
      have hjR : j < s.records_len.val := by
        have hj2 : j < s.records_len.val + 1 := by
          have := hj
          rw [hrows1, List.length_append, hrl0] at this
          simpa using this
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj2) with h' | h'
        · exact h'
        · exact (hmmR (by rw [← h']; exact hmj)).elim
      have hjs : j < (recordRows MI s).length := by rw [hrl0]; exact hjR
      have he : (recordRows MI s1')[j]'hj = (recordRows MI s)[j]'hjs := by
        rw [List.getElem_of_eq hrows1 hj]; exact List.getElem_append_left hjs
      refine ⟨hjs, (hmm j hjR).mp hmj, ?_⟩
      rw [he, hoct2]
      have e : rrOf (octetsOf MI s1) { (recordRows MI s)[j]'hjs with zone := s.zones_len } =
          rrOf (octetsOf MI s1) ((recordRows MI s)[j]'hjs) := by unfold rrOf; rfl
      rw [e]
      exact hrrOld _ (List.getElem_mem hjs)
    have hz2n : zoneRRs MI s2 (DnsResponderRun.zoneRows MI s).length =
        soaRR :: L2.filterMap (rrOf (octetsOf MI s2)) := by
      simp only [zoneRRs]
      rw [hrows2, List.filter_append]
      have h1 : (recordRows MI s).filter (fun r => decide (r.zone.val = (DnsResponderRun.zoneRows MI s).length)) = [] := by
        rw [List.filter_eq_nil_iff]; intro r hr; have := hrowz r hr; simp; omega
      have h3 : (srow :: L2).filter (fun r => decide (r.zone.val = (DnsResponderRun.zoneRows MI s).length)) =
          srow :: L2 := by
        rw [List.filter_eq_self]
        intro q hq
        rcases List.mem_cons.mp hq with hq | hq
        · rw [hq, hsrow]; simp [hzl0]
        · rw [hL2z q hq]; simp [hzl0]
      rw [h1, h3, List.nil_append, List.filterMap_cons_some hsoaok.rr]
    -- `zone_place_ok`'s check, read on the zone RRs
    have hplR : ∀ j, j < (DnsResponderRun.zoneRows MI s).length → ∀ a ∈ zoneRRs MI s j,
        a.rclass = fin16 cls → Dns.Name.AtOrBelow a.name on →
        (a.type.val = Dns.RRType.ns ∨ a.type.val = 43) ∧ Dns.Name.Equiv a.name on := by
      intro j _ a ha hac hab
      obtain ⟨r, hr, -, hra⟩ := (mem_zoneRRs MI s j a).mp ha
      obtain ⟨hat, hacl, -⟩ := rrOf_fields hra
      obtain ⟨hk, he⟩ := hpl r hr a hra (fin16_inj (hacl.symm.trans hac)) hab
      refine ⟨?_, he⟩
      rw [hat, fin16_val]
      exact hk.imp (fun h => by simp [h, NS_val, Dns.RRType.ns])
        (fun h => by simp [h, DS_val])
    have hshare := DnsResponderStoreShare.Share.add_zone hB hcs.share on (fin16 cls) soaRR
      (L2.filterMap (rrOf (octetsOf MI s2))) (orgOf MI s2) (clOf MI s2) (zoneRRs MI s2)
      (fun k hk => (horgcl k hk).1) horg' (fun k hk => (horgcl k hk).2) hcl' hrrOld2 hz2n hplR
      ⟨by rw [hsoan]; exact eqv_refl _, by
        rw [hsoaf.1, fin16_val]; show responder.store.SOA.val = Dns.RRType.soa; rw [SOA_val]; rfl,
        hsoaf.2.1⟩
      (by
        intro c hc
        obtain ⟨q, hq, hqc⟩ := List.mem_filterMap.mp hc
        obtain ⟨j, hco⟩ := hcopyrr q hq
        have hj := hco.lt; have hqr := hco.rr_eq
        obtain ⟨y, hcm5⟩ := hco.match_
        obtain ⟨hk, hcl, he⟩ := hcm5.hit
        have hy := hcm5.rr
        rw [hqr, hy, Option.some.injEq] at hqc
        rw [← hqc]
        have hzj := hrowz _ (List.getElem_mem hj)
        have hyt : y.type.val = Dns.RRType.ns := by rw [(rrOf_fields hy).1, fin16_val, hk, NS_val]; rfl
        have hyc : y.rclass = fin16 cls := by rw [(rrOf_fields hy).2.1, hcl]
        exact ⟨((recordRows MI s)[j]'hj).zone.val, (nsHeldIn_iff _ _ _ _ _ _).mp
          { lt := by rw [hzl0]; exact hzj, mem := (mem_zoneRRs MI s _ y).mpr ⟨j, hj, rfl, hy⟩, ns := hyt,
            rclass := hyc, owner := he }⟩)
      (by
        intro j _ b hb hbt hbc hbe
        obtain ⟨r, hr, -, hrb⟩ := (mem_zoneRRs MI s j b).mp hb
        obtain ⟨hbt', hbc', -⟩ := rrOf_fields hrb
        have hR : r < s.records_len.val := by rw [← hrl0]; exact hr
        have hrk : ((recordRows MI s)[r]'hr).kind = responder.store.NS := by
          rw [UScalar.eq_equiv, NS_val]; rw [hbt', fin16_val] at hbt; exact hbt
        have hcm : CutMatch MI s cls on r :=
          ⟨b, { lt := hr, rr := hrb, hit := ⟨hrk, fin16_inj (hbc'.symm.trans hbc), hbe⟩ }⟩
        have hr1 : r < (recordRows MI s1').length := by rw [hrows1, List.length_append]; omega
        have hin := hL2cov r hr1 (by show r < i5.val; omega) ((hmm r hR).mpr hcm)
        have he : (recordRows MI s1')[r]'hr1 = (recordRows MI s)[r]'hr := by
          rw [List.getElem_of_eq hrows1 hr1]; exact List.getElem_append_left hr
        rw [he] at hin
        refine List.mem_filterMap.mpr ⟨_, hin, ?_⟩
        rw [hoct2]
        have e : rrOf (octetsOf MI s1) { (recordRows MI s)[r]'hr with zone := s.zones_len } =
            rrOf (octetsOf MI s1) ((recordRows MI s)[r]'hr) := by unfold rrOf; rfl
        rw [e, hrrOld _ (List.getElem_mem hr)]
        exact hrb)
    have hcuts2 : ∀ k, k < (DnsResponderRun.zoneRows MI s).length → cutsAt MI s2 k = cutsAt MI s k := by
      intro k hk
      rw [cutsAt_of MI s2 (by omega), cutsAt_of MI s hk, (horgcl k hk).1, hrrOld2 k hk]
    have hnest := DnsResponderStoreShare.NestedV.add_zone hB hcs.nested on (fin16 cls) (orgOf MI s2)
      (clOf MI s2) (cutsAt MI s2) (fun k hk => (horgcl k hk).1) horg' (fun k hk => (horgcl k hk).2) hcl'
      hcuts2 hplR hplace
    -- no zone holds two copies of one RR: the old zones are as in `s`; the
    -- new one holds its SOA RR and one copy of each NS row at its origin
    have hcopies : (L2.filterMap (rrOf (octetsOf MI s2))).Pairwise (fun a b => ¬ Dns.SameRR a b) := by
      rw [List.pairwise_filterMap]
      refine List.Pairwise.imp (fun {a b} hab => ?_) hL2p
      obtain ⟨ja, jb, hcp⟩ := hab
      have hja := hcp.lt_a; have hjb := hcp.lt_b; have hlt := hcp.lt
      have hma := hcp.match_a; have hmb := hcp.match_b
      have hae : a = { (recordRows MI s1')[ja]'hja with zone := s.zones_len } := hcp.a_eq
      have hbe : b = { (recordRows MI s1')[jb]'hjb with zone := s.zones_len } := hcp.b_eq
      subst hae hbe
      intro x hx y hy hxy
      obtain ⟨hjas, hca, hra⟩ := hcopy2 ja hja hma
      obtain ⟨hjbs, -, hrb⟩ := hcopy2 jb hjb hmb
      rw [hra] at hx
      rw [hrb] at hy
      exact cutMatch_apart MI hgw hcs on cls hplR hjas hjbs hlt hca hx hy hxy
    have hnd2 : ∀ k, k < (DnsResponderRun.zoneRows MI s2).length →
        (zoneRRs MI s2 k).Pairwise (fun a b => ¬ Dns.SameRR a b) := by
      intro k hk
      rw [hl2] at hk
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hk | hk
      · rw [hrrOld2 k hk]; exact hcs.nodup k hk
      · subst hk
        rw [hz2n, List.pairwise_cons]
        refine ⟨fun c hc hsc => ?_, hcopies⟩
        obtain ⟨q, hq, hqc⟩ := List.mem_filterMap.mp hc
        obtain ⟨j, hco⟩ := hcopyrr q hq
        have hqr := hco.rr_eq
        obtain ⟨y, hcm2⟩ := hco.match_
        obtain ⟨hk, -, -⟩ := hcm2.hit
        have hy := hcm2.rr
        rw [hqr, hy, Option.some.injEq] at hqc
        subst hqc
        have h6 : soaRR.type.val = Dns.RRType.soa := by
          rw [hsoaf.1, fin16_val]; show responder.store.SOA.val = Dns.RRType.soa; rw [SOA_val]; rfl
        have h2 : y.type.val = Dns.RRType.ns := by rw [(rrOf_fields hy).1, fin16_val, hk, NS_val]; rfl
        have hsct := (sameRRSet_iff.mp hsc.1).type
        rw [hsct, h2] at h6
        simp [Dns.RRType.ns, Dns.RRType.soa] at h6
    exact ⟨by rw [hl2]; exact hshare, by rw [hl2]; exact hnest, hnd2⟩
  refine ⟨fun u3 hu3 => ?_, fun why hwhy => ?_⟩
  · subst hu3
    refine StoreGood.ofCuts MI hg3 (fun p hp hw => ?_) (hcut3 hc2)
    rw [Option.some.injEq] at hw
    subst hw
    obtain ⟨n, had⟩ := hout3.added (by cases u3; rfl)
    have hnv := had.valid; have hnx := had.flat
    obtain ⟨y, hy, hyt, hye⟩ := had.held
    have hn0 : (ns.owner.val.drop (0#usize).val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) =
        n.flat ++ [] := by simpa [wireOf] using hnx
    obtain ⟨b1', hb1', hb1v⟩ := DnsEngineNames.zones_same_name_rfc ns.owner origin 0#usize 0#usize n on
      [] [] hnv hv hn0 hy0
    rw [hb1, ok.injEq] at hb1'
    subst hb1'
    have hnon : Dns.Name.Equiv n on := hb1v.mp hb1t
    have hzr3 : (DnsResponderRun.zoneRows MI s3)[s.zones_len.val]'hp =
        { responder.ZoneRow.EMPTY with
          origin := s.octets_len, origin_len := Slice.len origin, «class» := cls,
          soa := s.records_len } := by
      simp only [DnsResponderRun.zoneRows, hzs3, hzl3, hout.zones]
      simp [hzroom]
    have hrules := hg3.zones _ (zoneOf_mem MI s3 s.zones_len.val hp)
    rw [hzr3] at hrules ⊢
    have hzo : (zoneOf MI s3 s.zones_len.val
        { responder.ZoneRow.EMPTY with
          origin := s.octets_len, origin_len := Slice.len origin, «class» := cls,
          soa := s.records_len }).1.origin = on := by
      simp only [zoneOf, nameAt_of hon3]; rfl
    refine apexNs_iff.mpr ⟨y, { mem := hy, owner := by rw [hzo]; exact eqv_trans hye hnon, rclass := ?_,
                                type := ?_ }⟩
    · exact (hrules.in_zone y hy).1
    · rw [hyt, fin16_val, hnsk, NS_val]; rfl
  · subst hwhy
    have hk3 := hout3.kept why rfl
    have eZ : DnsResponderRun.zoneRows MI { s3 with zones_len := s.zones_len, records_len := s.records_len, octets_len := s.octets_len } = DnsResponderRun.zoneRows MI s := by
      show (listOf _ s3.arenas.zones).take s.zones_len.val = (listOf _ s.arenas.zones).take s.zones_len.val
      rw [hzs3, hout.zones, List.take_set_of_le (le_refl _)]
    have eR : recordRows MI { s3 with zones_len := s.zones_len, records_len := s.records_len, octets_len := s.octets_len } = recordRows MI s := by
      show (listOf _ s3.arenas.records).take s.records_len.val =
        (listOf _ s.arenas.records).take s.records_len.val
      rw [hk3.records]
      have hpre := hkm2.pre
      have e1 : (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst s2.arenas.records).take s.records_len.val =
          ((listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst s2.arenas.records).take s1'.records_len.val).take
            s.records_len.val := by
        rw [List.take_take, Nat.min_eq_left (by show _ ≤ i5.val; omega)]
      rw [e1, hpre, List.take_take, Nat.min_eq_left (by show _ ≤ i5.val; omega)]
      show (listOf _ s1.arenas.records).take s.records_len.val = _
      rw [hout.records, List.take_set_of_le (le_refl _)]
    have eF : Frame (octetsOf MI s) (octetsOf MI { s3 with zones_len := s.zones_len, records_len := s.records_len, octets_len := s.octets_len }) s.octets_len.val := by
      show Frame (octetsOf MI s) (octetsOf MI s3) s.octets_len.val
      have h13 := hk3.octets
      rw [hoct2, hoctl2] at h13
      exact frame_trans hout.octets h13 (by rw [hout.octets_len]; omega)
    refine StoreGood.ofCuts MI (good_of_view MI hgw ?_ eZ eR ?_ rfl rfl ?_ rfl ?_ ?_ ?_ eF ?_ ?_ ?_)
      (fun _ _ h => by cases h)
      (Cuts.of_view MI (SameView.of_frame MI hgw eZ eR eF) (Cuts.of_good MI hg))
    · show s3.config = s.config
      rw [hk3.config, hs2]; exact hout.config
    · show (listOf _ s3.arenas.blocked).take s3.blocked_len.val = (listOf _ s.arenas.blocked).take s.blocked_len.val
      rw [hk3.blocked, hk3.blocked_len, hkm2.blocked, hs2]
      show (listOf _ s1.arenas.blocked).take s1.blocked_len.val = _
      rw [hout.blocked, hout.blocked_len]
    · show s3.blocked_len = s.blocked_len
      rw [hk3.blocked_len, hs2]; exact hout.blocked_len
    · show (listOf _ s3.arenas.zones).length = _
      rw [hzs3, hout.zones, List.length_set]
    · show (listOf _ s3.arenas.records).length = _
      rw [hk3.records, hkm2.length]
      show (listOf _ s1.arenas.records).length = _
      rw [hout.records, List.length_set]
    · show (listOf _ s3.arenas.blocked).length = _
      rw [hk3.blocked, hkm2.blocked]
      show (listOf _ s1.arenas.blocked).length = _
      rw [hout.blocked]
    · show (octetsOf MI s3).length = _
      rw [hk3.octets_length, hoct2, hout.octets_length]
    · intro st hst
      obtain ⟨st1, hst1, hl1⟩ := hout.stage st hst
      have hst2 : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s2.arenas.stage = ok st1 := by
        rw [hkm2.stage]; exact hst1
      obtain ⟨st3, hst3, hl3⟩ := hk3.stage st1 hst2
      exact ⟨st3, hst3, by rw [hl3, hl1]⟩
    · show s3.arenas.sections = s.arenas.sections
      rw [hk3.sections, hkm2.sections]; exact hout.sections

/-- `add_zone` keeps the invariant. -/
theorem add_zone_good (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {s s' : responder.Server M Z R B O S X} (hg : StoreGood MI config s)
    (origin : Slice U8) (cls : U16) (soa_ttl : U32) (soa : Slice U8) (ns : responder.store.Data)
    (res : core.result.Result Usize responder.Refusal)
    (h : responder.store.Server.add_zone MI s origin cls soa_ttl soa ns = ok (res, s')) :
    StoreGood MI config s' := by
  match (DnsEffect.Responder.Store.add_zone_effect MI s origin cls soa_ttl soa ns res s').mp h with
  | .invalid .. => exact hg
  | .data .. => exact hg
  | .nsData .. => exact hg
  | .blocked .. => exact hg
  | .misplaced .. => exact hg
  | .noRoom .. => exact hg
  | .rowsFail (placed := placed) (room := room) (rows := rows) .. =>
    exact (add_zone_after MI hlaw hg origin cls soa_ttl soa ns placed room).1 _ _ rows
  | .nsFails (placed := placed) (room := room) (made := made) (add := add) .. =>
    exact ((add_zone_after MI hlaw hg origin cls soa_ttl soa ns placed room).2 _ _ _ made add).2 _ rfl
  | .added (placed := placed) (room := room) (made := made) (add := add) .. =>
    exact ((add_zone_after MI hlaw hg origin cls soa_ttl soa ns placed room).2 _ _ _ made add).1 _ rfl

end AddZone


end DnsResponderStore
