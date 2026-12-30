import DnsEngine.Lemmas.Responder.Store.Rows2
import DnsEngine.Effect.Responder.Store.PushRow
import DnsEngine.Effect.Responder.Store.IsCut
import DnsEngine.Effect.Responder.Store.DelegationOk
import DnsEngine.Lemmas.Responder.Names.Order
import DnsEngine.Lemmas.Responder.Names.StrictlyBelow

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun

namespace DnsResponderStore

/-! ## One more record row -/

section Push

variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

theorem rrOf_fields {o : Dns.Bytes} {r : responder.RecordRow} {x : Dns.RR} (h : rrOf o r = some x) :
    x.type = fin16 r.kind ∧ x.rclass = fin16 r.class ∧ x.ttlRaw = fin32 r.ttl := by
  unfold rrOf at h
  split at h
  · rename_i n d t hn hd
    simp only [Option.some.injEq] at h
    subst h
    exact ⟨rfl, rfl, rfl⟩
  · cases h

theorem mem_zoneRRs (s : responder.Server M Z R B O S X) (z : Nat) (x : Dns.RR) :
    x ∈ zoneRRs MI s z ↔ ∃ j, ∃ hj : j < (recordRows MI s).length,
      ((recordRows MI s)[j]'hj).zone.val = z ∧ rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some x := by
  simp only [zoneRRs, List.mem_filterMap, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨r, ⟨hr, hz⟩, hx⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
    exact ⟨j, hj, hz, hx⟩
  · rintro ⟨j, hj, hz, hx⟩
    exact ⟨_, ⟨List.getElem_mem hj, hz⟩, hx⟩

theorem mem_held {s : responder.Server M Z R B O S X} {z : Nat} {x : Dns.RR} (mem : x ∈ zoneRRs MI s z) : x ∈ (dataOf MI s).held :=
  have ⟨_, isRow, isRR⟩ := List.mem_filterMap.mp mem
  List.mem_filterMap.mpr ⟨_, List.mem_of_mem_filter isRow, isRR⟩

theorem fin16_inj {a b : U16} (h : fin16 a = fin16 b) : a = b := by
  unfold fin16 at h
  simp only [Fin.mk.injEq] at h
  apply UScalar.eq_of_val_eq
  simpa using h

/-- The records arena `t` and count `i1` `push_row` of `row` leaves: one more
row, `row` at the old count, the arena's length kept. -/
structure PushOut (s : responder.Server M Z R B O S X) (row : responder.RecordRow) (t : R) (i1 : Usize) :
    Prop where
  count : i1.val = s.records_len.val + 1
  length_eq : (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst t).length =
    (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst s.arenas.records).length
  rows_eq : (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst t).take i1.val =
    recordRows MI s ++ [row]

theorem push_row_spec (hlaw : DnsResponderArena.MemoryLawful MI) (s s' : responder.Server M Z R B O S X)
    (row : responder.RecordRow)
    (hroom : s.records_len.val <
      (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst s.arenas.records).length)
    (h : responder.store.Server.push_row MI s row = ok s') :
    ∃ t i1, s' = { s with records_len := i1, arenas := { s.arenas with records := t } } ∧
      PushOut MI s row t i1 := by
  match (DnsEffect.Responder.Store.push_row_effect MI s row s').mp h with
  | .pushed (rows := rows) (rows' := r1) (back := back) (n := i1) (open_ := hm) (room := hlt) (write := hw)
      (count := hi1) =>
    obtain ⟨hr, hb⟩ := mut_ok hlaw.records hm
    have hl := listOf_ok _ _ _ hr
    have hrl : s.records_len.val < rows.length := by simpa using hlt
    obtain ⟨r2, hr2, hr1v⟩ := Library.ok_of_spec (Slice.update_spec rows s.records_len row hrl)
    rw [hw, ok.injEq] at hr2
    subst hr2
    have hl1 : r1.length = rows.length := by rw [hr1v]; simp [Slice.length]
    have hl2 := listOf_ok _ _ _ (hb r1 hl1)
    refine ⟨back r1, i1, rfl, { count := by have := add_val hi1; simpa using this, length_eq := ?_,
                                rows_eq := ?_ }⟩
    · rw [hl2, hl]; simpa [Slice.length] using hl1
    · rw [hl2, hr1v, Slice.set_val_eq, show i1.val = s.records_len.val + 1 by
        have := add_val hi1; simpa using this]
      rw [take_set_succ _ _ _ hrl]
      simp only [recordRows, hl]
  | .full (open_ := hm) (noRoom := hno) .. =>
    obtain ⟨hr, -⟩ := mut_ok hlaw.records hm
    have hl := listOf_ok _ _ _ hr
    rw [hl] at hroom
    exact absurd (by simpa using hroom) hno

/-- One more row the code accepted, written at the count, keeps the invariant. -/
theorem good_pushed {config : responder.Config}
    {s s' : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s)
    (row : responder.RecordRow) (x : Dns.RR)
    (hrow : RowOk (octetsOf MI s) s.octets_len.val (DnsResponderRun.zoneRows MI s) row x)
    (hroom : s.records_len.val <
      (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst s.arenas.records).length)
    (hnew : NewRR (zoneRRs MI s row.zone.val) x)
    (hb : ∀ (hz : row.zone.val < (DnsResponderRun.zoneRows MI s).length),
      Dns.Name.AtOrBelow x.name
        (zoneOf MI s row.zone.val ((DnsResponderRun.zoneRows MI s)[row.zone.val]'hz)).1.origin)
    (httl : ∀ a ∈ (dataOf MI s).held, Dns.SameRRSet a x → a.ttlRaw = x.ttlRaw)
    (hblk : ∀ br ∈ blockedRows MI s, ∀ m,
      NameAt (octetsOf MI s) s.octets_len.val br.name.val br.len.val m → ¬ Dns.Name.AtOrBelow x.name m)
    (hds : ∀ (hz : row.zone.val < (DnsResponderRun.zoneRows MI s).length),
      NewDS (zoneOf MI s row.zone.val ((DnsResponderRun.zoneRows MI s)[row.zone.val]'hz)).1.origin
        (zoneRRs MI s row.zone.val) x)
    (t : R) (i1 : Usize) (hs' : s' = { s with records_len := i1, arenas := { s.arenas with records := t } })
    (hi1 : i1.val = s.records_len.val + 1)
    (hlen : (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst t).length =
      (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst s.arenas.records).length)
    (htake : (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst t).take i1.val =
      recordRows MI s ++ [row]) : StoreGoodW MI w config s' := by
  have hrows' : recordRows MI s' = recordRows MI s ++ [row] := by rw [hs']; exact htake
  have ho' : octetsOf MI s' = octetsOf MI s := by rw [hs']; rfl
  have hzs' : DnsResponderRun.zoneRows MI s' = DnsResponderRun.zoneRows MI s := by rw [hs']; rfl
  have hbs' : blockedRows MI s' = blockedRows MI s := by rw [hs']; rfl
  have hol' : s'.octets_len = s.octets_len := by rw [hs']
  have hzr : ∀ z, zoneRRs MI s' z = zoneRRs MI s z ++ (if row.zone.val = z then [x] else []) := by
    intro z
    simp only [zoneRRs]
    rw [hrows', ho', List.filter_append, List.filterMap_append]
    congr 1
    by_cases hz : row.zone.val = z
    · simp [hz, hrow.rr]
    · simp [hz]
  have hzo : ∀ z zr, zoneOf MI s' z zr =
      (⟨(zoneOf MI s z zr).1.origin, cutsOf (zoneOf MI s z zr).1.origin (zoneRRs MI s' z)⟩,
        fin16 zr.class, zoneRRs MI s' z) := by
    intro z zr; simp only [zoneOf, ho']
  have hheld : (dataOf MI s').held = (dataOf MI s).held ++ [x] := by
    simp only [dataOf]
    rw [hrows', ho', List.filterMap_append]
    simp [hrow.rr]
  have hzones' : (dataOf MI s').zones =
      ((DnsResponderRun.zoneRows MI s).zipIdx.map (fun p => zoneOf MI s' p.2 p.1)) := by
    simp only [dataOf, hzs']
  have hclsx := rrOf_fields hrow.rr
  have hTtl : HeldTtls ((dataOf MI s).held ++ [x]) := by
    intro a ha b hb' hab
    simp only [List.mem_append, List.mem_singleton] at ha hb'
    rcases ha with ha | rfl <;> rcases hb' with hb' | rfl
    · exact hg.ttls a ha b hb' hab
    · exact httl a ha hab
    · exact (httl b hb' (sameRRSet_symm hab)).symm
    · rfl
  have _hs6 := hg; have _hsz := _hs6.sizes; have h1 := _hsz.sameConfig; have h2 := _hsz.payload
  have h3 := _hsz.zones; have h4 := _hsz.records; have h5 := _hsz.blocked; have h6 := _hsz.octets
  have h7 := _hsz.arenas; have hrowsOk := _hs6.rows
  have hzrows := _hs6.zoneRowsOk; have hzones := _hs6.zones; have httls := _hs6.ttls
  have horig := _hs6.origins; have hblks := _hs6.blocked; have hapex := _hs6.apex
  have hsz : Sizes MI config s' := by
    rw [hs']
    have h7' : ∃ sec st, ArenasReadyAt MI { s with records_len := i1, arenas := { s.arenas with records := t } } sec st := by
      obtain ⟨sec, st, har⟩ := h7
      exact ⟨sec, st, {
        sections_ref := har.sections_ref, stage_ref := har.stage_ref,
        sections_ge := har.sections_ge, sections_le := har.sections_le,
        stage_room := har.stage_room, stage_max := har.stage_max }⟩
    exact {
      sameConfig := h1,
      payload := h2,
      zones := h3,
      records := (by rw [hi1]; rw [hlen]; omega),
      blocked := h5,
      octets := h6,
      arenas := h7' }
  refine {
    sizes := hsz,
    rows := ?_,
    zoneRowsOk := ?_,
    zones := ?_,
    ttls := ?_,
    origins := ?_,
    blocked := ?_,
    apex := ?_ }
  · intro r hr
    rw [hrows', List.mem_append, List.mem_singleton] at hr
    rw [ho', hol', hzs']
    rcases hr with hr | rfl
    · exact hrowsOk r hr
    · exact ⟨x, hrow⟩
  · intro z hz
    rw [hzs'] at hz
    have hzz := hzrows z hz
    obtain ⟨r, hsr⟩ := hzz.soa
    simp only [ho', hol', hzs', hrows']
    refine {
      origin := hzz.origin, cls := hzz.cls,
      soa := ⟨r, {
        row_eq := ?_, zone_eq := hsr.zone_eq, kind_soa := hsr.kind_soa,
        owner_eq := hsr.owner_eq, owner_len_eq := hsr.owner_len_eq }⟩ }
    have hr := hsr.row_eq
    obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp hr
    rw [List.getElem?_append_left hlt]; exact hr
  · intro zd hzd
    rw [hzones', List.mem_map] at hzd
    obtain ⟨⟨zr, z⟩, hp, rfl⟩ := hzd
    obtain ⟨hzl, hzeq⟩ := List.mem_zipIdx' hp
    have hold := hzones (zoneOf MI s z zr) (by
      simp only [dataOf, List.mem_map]; exact ⟨(zr, z), hp, rfl⟩)
    rw [hzo z zr]
    have hold' : RulesSans ⟨(zoneOf MI s z zr).1.origin, cutsOf (zoneOf MI s z zr).1.origin
        (zoneRRs MI s z)⟩ (fin16 zr.class) (zoneRRs MI s z) := hold
    show RulesSans ⟨(zoneOf MI s z zr).1.origin, cutsOf (zoneOf MI s z zr).1.origin
        (zoneRRs MI s' z)⟩ (fin16 zr.class) (zoneRRs MI s' z)
    rw [hzr z]
    by_cases hz : row.zone.val = z
    · rw [ite_t hz]
      subst hz
      have hzr0 := hrow.zone
      rw [List.getElem?_eq_getElem hzl, Option.map_some, Option.some.injEq, ← hzeq] at hzr0
      refine rulesSans_snoc _ _ _ x hold' ?_ hrow.owner.1 ?_ ?_ hnew ?_ ?_
      · intro r hr
        obtain ⟨j, hj, -, hrj⟩ := (mem_zoneRRs MI s _ r).mp hr
        obtain ⟨y, hy⟩ := hrowsOk _ (List.getElem_mem hj)
        rw [hy.rr, Option.some.injEq] at hrj
        rw [← hrj]; exact hy.owner.1
      · rw [hclsx.2.1, hzr0]
      · have := hb hzl
        rw [← hzeq] at this
        exact this
      · have := hds hzl
        rw [← hzeq] at this
        exact this
      · intro a ha b hb' hab
        refine hTtl a ?_ b ?_ hab
        · simp only [List.mem_append, List.mem_singleton] at ha ⊢
          rcases ha with ha | rfl
          · left
            obtain ⟨j, hj, -, hrj⟩ := (mem_zoneRRs MI s _ a).mp ha
            simp only [dataOf, List.mem_filterMap]
            exact ⟨_, List.getElem_mem hj, hrj⟩
          · right; rfl
        · simp only [List.mem_append, List.mem_singleton] at hb' ⊢
          rcases hb' with hb' | rfl
          · left
            obtain ⟨j, hj, -, hrj⟩ := (mem_zoneRRs MI s _ b).mp hb'
            simp only [dataOf, List.mem_filterMap]
            exact ⟨_, List.getElem_mem hj, hrj⟩
          · right; rfl
    · rw [ite_f hz, List.append_nil]
      exact hold'
  · rw [hheld]; exact hTtl
  · intro i j hi hj hij hc
    simp only [hzs'] at hi hj hc ⊢
    rw [hzo, hzo]
    exact horig i j hi hj hij hc
  · intro br hbr
    rw [hbs'] at hbr
    obtain ⟨m, hm, hno⟩ := hblks br hbr
    refine ⟨m, by rw [ho', hol']; exact hm, ?_⟩
    rw [hheld]
    intro y hy
    simp only [List.mem_append, List.mem_singleton] at hy
    rcases hy with hy | rfl
    · exact hno y hy
    · exact hblk br hbr m hm
  · intro p hp hw
    simp only [hzs'] at hp ⊢
    rw [hzo]
    have ha := hapex p hp hw
    show ApexNs ⟨(zoneOf MI s p (DnsResponderRun.zoneRows MI s)[p]).1.origin, _⟩ _ (zoneRRs MI s' p)
    rw [hzr p]
    by_cases hz : row.zone.val = p
    · rw [ite_t hz]; exact apexNs_snoc x ha rfl
    · rw [ite_f hz, List.append_nil]; exact ha

/-- Pushing one more row the code accepted keeps the invariant. -/
theorem good_push_row (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s s' : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s)
    (row : responder.RecordRow) (x : Dns.RR)
    (hrow : RowOk (octetsOf MI s) s.octets_len.val (DnsResponderRun.zoneRows MI s) row x)
    (hroom : s.records_len.val <
      (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst s.arenas.records).length)
    (hnew : NewRR (zoneRRs MI s row.zone.val) x)
    (hb : ∀ (hz : row.zone.val < (DnsResponderRun.zoneRows MI s).length),
      Dns.Name.AtOrBelow x.name
        (zoneOf MI s row.zone.val ((DnsResponderRun.zoneRows MI s)[row.zone.val]'hz)).1.origin)
    (httl : ∀ a ∈ (dataOf MI s).held, Dns.SameRRSet a x → a.ttlRaw = x.ttlRaw)
    (hblk : ∀ br ∈ blockedRows MI s, ∀ m,
      NameAt (octetsOf MI s) s.octets_len.val br.name.val br.len.val m → ¬ Dns.Name.AtOrBelow x.name m)
    (hds : ∀ (hz : row.zone.val < (DnsResponderRun.zoneRows MI s).length),
      NewDS (zoneOf MI s row.zone.val ((DnsResponderRun.zoneRows MI s)[row.zone.val]'hz)).1.origin
        (zoneRRs MI s row.zone.val) x)
    (h : responder.store.Server.push_row MI s row = ok s') : StoreGoodW MI w config s' := by
  obtain ⟨t, i1, hs', ho⟩ := push_row_spec MI hlaw s s' row hroom h
  exact good_pushed MI hg row x hrow hroom hnew hb httl hblk hds t i1 hs' ho.count ho.length_eq ho.rows_eq

/-- RDATA of the SIG or RRSIG form: 18 fixed octets, then names and a tail. -/
structure SigFields (rd : Dns.RData) (f : Dns.Bytes) (ns : List Dns.Name) (t : Dns.Bytes) : Prop where
  rdata_eq : rd = .fields f ns t
  fixed_len : f.length = 18

theorem fields_of_sig (fmt : Dns.RDataFormat) (hfmt : fmt = .sig ∨ fmt = .rrsig) (rd : Dns.RData)
    (hf : Dns.Wire.RData.Fits fmt rd) : ∃ f ns t, SigFields rd f ns t := by
  rcases hfmt with rfl | rfl <;> cases rd <;> simp only [Dns.Wire.RData.Fits] at hf
  all_goals (rename_i f ns t; exact ⟨f, ns, t, { rdata_eq := rfl, fixed_len := hf.2.1.1 }⟩)

theorem covered_eq (k cls : U16) (oc data : Slice U8) (d : Usize)
    (a x : Dns.RR) (hat : a.type = fin16 k) (hxt : x.type = fin16 k)
    (hf : Dns.Wire.RData.Fits (Dns.rdataFormat k.val cls.val) a.rdata)
    (hf' : Dns.Wire.RData.Fits (Dns.rdataFormat k.val cls.val) x.rdata)
    (hsl : Dns.Wire.At (wireOf oc.val) d.val (Dns.flatRData a.rdata))
    (hsl' : wireOf data.val = Dns.flatRData x.rdata) (hcov : a.covered = x.covered) :
    responder.store.covered k oc d = responder.store.covered k data 0#usize := by
  by_cases hk : k.val = 24 ∨ k.val = 46
  · have hfmt : Dns.rdataFormat k.val cls.val = .sig ∨ Dns.rdataFormat k.val cls.val = .rrsig := by
      rcases hk with h | h <;> simp [Dns.rdataFormat, h, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md,
        Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr,
        Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo,
        Dns.RRType.mx, Dns.RRType.txt, Dns.RRType.aaaa]
    obtain ⟨f, ns, t, hsf⟩ := fields_of_sig _ hfmt _ hf
    have hrd := hsf.rdata_eq; have hfl := hsf.fixed_len
    obtain ⟨f', ns', t', hsf'⟩ := fields_of_sig _ hfmt _ hf'
    have hrd' := hsf'.rdata_eq; have hfl' := hsf'.fixed_len
    have hd1 : d.val + 1 ≤ Usize.max := by
      have hl := Dns.Wire.at_length hsl (by rw [hrd]; simp [Dns.flatRData]; intro h; rw [h] at hfl; simp at hfl)
      rw [hrd] at hl
      simp [Dns.flatRData, wireOf] at hl
      have := oc.property
      scalar_tac
    have hkt : a.type.val = 24 ∨ a.type.val = 46 := by rw [hat]; exact hk
    have hkt' : x.type.val = 24 ∨ x.type.val = 46 := by rw [hxt]; exact hk
    unfold Dns.RR.covered at hcov
    rw [ite_t hkt, ite_t hkt', hrd, hrd'] at hcov
    simp only [Option.some.injEq] at hcov
    have e0 : f[0]'(by omega) = f'[0]'(by omega) := by
      have := congrArg (fun l => l[0]?) hcov
      simp [] at this
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at this
      exact Option.some.inj this
    have e1 : f[1]'(by omega) = f'[1]'(by omega) := by
      have := congrArg (fun l => l[1]?) hcov
      simp [] at this
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at this
      exact Option.some.inj this
    rw [hrd] at hsl
    rw [hrd'] at hsl'
    have hat0 : Dns.Wire.At (wireOf data.val) 0 (Dns.flatRData (.fields f' ns' t')) := by
      rw [← hsl']; exact Dns.Wire.at_whole _
    have hlen : ∀ (g : Dns.Bytes) ns t, 18 ≤ g.length → 2 ≤ (Dns.flatRData (.fields g ns t)).length := by
      intro g ns t hg; simp [Dns.flatRData]; omega
    apply covered_congr k oc data d 0#usize hd1 (by simp; scalar_tac)
    · have h1 := Dns.Wire.at_octet hsl (i := 0) (by have := hlen f ns t (by omega); omega)
      have h2 := Dns.Wire.at_octet hat0 (i := 0) (by have := hlen f' ns' t' (by omega); omega)
      simp only [Nat.add_zero] at h1 h2
      rw [h1, show ((0#usize : Usize).val) = 0 from rfl, h2]
      simp only [Dns.flatRData, List.append_assoc]
      rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega), e0]
    · have h1 := Dns.Wire.at_octet hsl (i := 1) (by have := hlen f ns t (by omega); omega)
      have h2 := Dns.Wire.at_octet hat0 (i := 1) (by have := hlen f' ns' t' (by omega); omega)
      rw [h1, show ((0#usize : Usize).val) + 1 = 0 + 1 from rfl, h2]
      simp only [Dns.flatRData, List.append_assoc]
      rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega), e1]
  · have hk' : (k = 24#u16 || k = 46#u16) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, UScalar.eq_equiv]; scalar_tac
    have hk2 : (k = 24#u16 || k = 46#u16) ≠ true := by rw [hk']; simp
    rw [(DnsEffect.Responder.Store.covered_effect k oc d 0#u16).mpr (.other hk2),
      (DnsEffect.Responder.Store.covered_effect k data 0#usize 0#u16).mpr (.other hk2)]

theorem kind_eq_iff (k c : U16) : k = c ↔ k.val = c.val := UScalar.eq_equiv k c



/-- The row facts `rules_ok` gives, as the spec's facts on the zone's RRs. -/
theorem newRR_of_rules {s : responder.Server M Z R B O S X} (zone : Usize) (n : Dns.Name) (kind : U16)
    (hr : RulesOk MI s zone n kind) (hsoa : kind.val ≠ 6) (x : Dns.RR) (hxn : x.name = n)
    (hxt : x.type = fin16 kind) : NewRR (zoneRRs MI s zone.val) x := by
  have hzv : ∀ j (hj : j < (recordRows MI s).length), ((recordRows MI s)[j]'hj).zone.val = zone.val →
      ((recordRows MI s)[j]'hj).zone = zone := fun j hj h => UScalar.eq_of_val_eq h
  have hxv : x.type.val = kind.val := by rw [hxt]; rfl
  subst hxn
  refine { cname := ?_, noCname := ?_, dnameAbove := ?_, dname := ?_, nxt := ?_, notSoa := ?_ }
  · intro hc b hb he
    obtain ⟨j, hj, hz, hrj⟩ := (mem_zoneRRs MI s _ b).mp hb
    have hbt := (rrOf_fields hrj).1
    have hkc : kind = responder.store.CNAME := by
      rw [kind_eq_iff, CNAME_val]; rw [hxv] at hc; exact hc
    obtain ⟨h1, h2⟩ := hr.cname hkc
    rw [hbt, fin16_val]
    by_contra hnb
    by_cases hjc : ((recordRows MI s)[j]'hj).kind = responder.store.CNAME
    · exact h2 ⟨j, b, { lt := hj, rr := hrj, hit := ⟨hzv j hj hz, hjc, he⟩ }⟩
    · exact h1 ⟨j, b, { lt := hj, rr := hrj, hit := ⟨hzv j hj hz, ⟨hnb, hjc⟩, he⟩ }⟩
  · intro hc hb a ha hac he
    obtain ⟨j, hj, hz, hrj⟩ := (mem_zoneRRs MI s _ a).mp ha
    have hat := (rrOf_fields hrj).1
    have hkc : kind ≠ responder.store.CNAME := by
      rw [ne_eq, kind_eq_iff, CNAME_val]; rw [hxv] at hc; exact hc
    rw [hxv] at hb
    refine hr.other hkc hb ⟨j, a, { lt := hj, rr := hrj, hit := ⟨hzv j hj hz, ?_, he⟩ }⟩
    beta_reduce
    rw [kind_eq_iff, CNAME_val]; rw [hat, fin16_val] at hac; exact hac
  · intro d hd hdt
    obtain ⟨j, hj, hz, hrj⟩ := (mem_zoneRRs MI s _ d).mp hd
    have hdt' := (rrOf_fields hrj).1
    refine hr.dnameAbove j hj d hrj (hzv j hj hz) ?_
    rw [kind_eq_iff, DNAME_val]; rw [hdt', fin16_val] at hdt; exact hdt
  · intro hdt
    have hkd : kind = responder.store.DNAME := by
      rw [kind_eq_iff, DNAME_val]; rw [hxv] at hdt; exact hdt
    obtain ⟨h1, h2⟩ := hr.dname hkd
    refine ⟨fun r hrm => ?_, fun d hd hdt2 he => ?_⟩
    · obtain ⟨j, hj, hz, hrj⟩ := (mem_zoneRRs MI s _ r).mp hrm
      exact h2 j hj r hrj (hzv j hj hz)
    · obtain ⟨j, hj, hz, hrj⟩ := (mem_zoneRRs MI s _ d).mp hd
      have hdt' := (rrOf_fields hrj).1
      refine h1 ⟨j, d, { lt := hj, rr := hrj, hit := ⟨hzv j hj hz, ?_, he⟩ }⟩
      beta_reduce
      rw [kind_eq_iff, DNAME_val]; rw [hdt', fin16_val] at hdt2; exact hdt2
  · intro hnx b hb hbt he
    obtain ⟨j, hj, hz, hrj⟩ := (mem_zoneRRs MI s _ b).mp hb
    have hbt' := (rrOf_fields hrj).1
    have hkn : kind = responder.store.NXT := by
      rw [kind_eq_iff, NXT_val]; rw [hxv] at hnx; exact hnx
    refine hr.nxt hkn ⟨j, b, { lt := hj, rr := hrj, hit := ⟨hzv j hj hz, ?_, he⟩ }⟩
    beta_reduce
    rw [kind_eq_iff, NXT_val]; rw [hbt', fin16_val] at hbt; exact hbt
  · rw [hxv]; exact hsoa

structure PushView (s s' : responder.Server M Z R B O S X) (row : responder.RecordRow) (x : Dns.RR) : Prop where
  octets : octetsOf MI s' = octetsOf MI s
  zone_rows : DnsResponderRun.zoneRows MI s' = DnsResponderRun.zoneRows MI s
  blocked_rows : blockedRows MI s' = blockedRows MI s
  octets_len : s'.octets_len = s.octets_len
  records_len : s'.records_len.val = s.records_len.val + 1
  zones_len : s'.zones_len = s.zones_len
  records_cap : (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst s'.arenas.records).length =
    (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst s.arenas.records).length
  zone_rrs : ∀ z, zoneRRs MI s' z = zoneRRs MI s z ++ (if row.zone.val = z then [x] else [])
  held : (dataOf MI s').held = (dataOf MI s).held ++ [x]
  zone_origin : ∀ z zr, (zoneOf MI s' z zr).1.origin = (zoneOf MI s z zr).1.origin

theorem push_view (hlaw : DnsResponderArena.MemoryLawful MI) (s s' : responder.Server M Z R B O S X)
    (row : responder.RecordRow) (x : Dns.RR) (hrr : rrOf (octetsOf MI s) row = some x)
    (hroom : s.records_len.val <
      (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst s.arenas.records).length)
    (h : responder.store.Server.push_row MI s row = ok s') :
    PushView MI s s' row x := by
  obtain ⟨t, i1, hs', ho⟩ := push_row_spec MI hlaw s s' row hroom h
  have hi1 := ho.count; have hlen := ho.length_eq; have htake := ho.rows_eq
  have hrows' : recordRows MI s' = recordRows MI s ++ [row] := by rw [hs']; exact htake
  have ho' : octetsOf MI s' = octetsOf MI s := by rw [hs']; rfl
  refine {
    octets := ho',
    zone_rows := by rw [hs']; rfl,
    blocked_rows := by rw [hs']; rfl,
    octets_len := by rw [hs'],
    records_len := by rw [hs']; exact hi1,
    zones_len := by rw [hs'],
    records_cap := by rw [hs']; exact hlen,
    zone_rrs := ?_, held := ?_, zone_origin := ?_ }
  · intro z
    simp only [zoneRRs]
    rw [hrows', ho', List.filter_append, List.filterMap_append]
    congr 1
    by_cases hz : row.zone.val = z
    · simp [hz, hrr]
    · simp [hz]
  · simp only [dataOf]
    rw [hrows', ho', List.filterMap_append]
    simp [hrr]
  · intro z zr; simp only [zoneOf, ho']


/-- The RR of a row that `cut_of` may choose is an NS RR of the zone below the origin. -/
theorem CutCandAt.owner {s : responder.Server M Z R B O S X} {z : Usize} {on n : Dns.Name} {j : Nat} {hj : j < (recordRows MI s).length}
    {y : Dns.RR} (h : CutCandAt MI s z on n j hj y) : CutOwner on (zoneRRs MI s z.val) y.name y where
  mem := (mem_zoneRRs MI s _ y).mpr ⟨j, hj, by rw [h.zone_eq], h.rr⟩
  ns := by rw [(rrOf_fields h.rr).1, fin16_val, h.kind_ns, NS_val]; rfl
  below := h.below_origin
  ne_origin := h.ne_origin
  equiv := eqv_refl _

/-- The row that `cut_of` finds for a name is of a cut of the zone (`cutsOf`), at or above the name. -/
theorem cut_row (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s) (z : Usize)
    (hz : z.val < s.zones_len.val) (x : Slice U8) (a : Usize) (n : Dns.Name) (rest : Dns.Bytes)
    (hv : Dns.Name.Valid n)
    (hx : (x.val.drop a.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ rest)
    (on : Dns.Name) (hzl : z.val < (DnsResponderRun.zoneRows MI s).length)
    (hon : NameAt (octetsOf MI s) s.octets_len.val
      ((DnsResponderRun.zoneRows MI s)[z.val]'hzl).origin.val
      ((DnsResponderRun.zoneRows MI s)[z.val]'hzl).origin_len.val on) {cut : Usize}
    (hcut : responder.store.Server.cut_of MI s z x a = ok (some cut)) :
    ∃ (hil : cut.val < (recordRows MI s).length) (y : Dns.RR), CutCandAt MI s z on n cut.val hil y ∧
      ∃ c ∈ cutsOf on (zoneRRs MI s z.val), Dns.Name.Equiv y.name c := by
  obtain ⟨⟨hil, y, hcc⟩, lb, hlb, hmin⟩ := cut_of_spec MI hlaw hg z hz x a n rest hv hx on hzl hon _ hcut cut rfl
  refine ⟨hil, y, hcc, (mem_cutsOf_iff ..).mpr ⟨⟨y, hcc.owner⟩, fun r hr hrk hrb hrn hyr => ?_⟩⟩
  obtain ⟨j, hj, hjz, hrj⟩ := (mem_zoneRRs MI s _ r).mp hr
  have hjk : ((recordRows MI s)[j]'hj).kind = responder.store.NS := by
    rw [UScalar.eq_equiv, NS_val]; rw [(rrOf_fields hrj).1, fin16_val] at hrk; exact hrk
  have fewest := hmin j ⟨hj, r, {
    rr := hrj, zone_eq := UScalar.eq_of_val_eq hjz, kind_ns := hjk, below_origin := hrb, ne_origin := hrn,
    above_name := below_trans hcc.above_name hyr }⟩ r.name.length
    (fun _ _ hy => by rw [hrj, Option.some.injEq] at hy; rw [hy])
  have labels := hlb hil y hcc.rr
  have := DnsResponderNames.atOrBelow_length hyr
  exact DnsResponderNames.atOrBelow_equiv_of_length hyr (by omega)

/-- The cut `cut_of` answers for a name is owned by the name (`owned_by`)
exactly when the name is a cut of the zone (`cutsOf`). -/
theorem cut_owned_iff (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s) (z : Usize)
    (hz : z.val < s.zones_len.val) (x : Slice U8) (a : Usize) (n : Dns.Name) (rest : Dns.Bytes)
    (hv : Dns.Name.Valid n)
    (hx : (x.val.drop a.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ rest)
    (on : Dns.Name) (hzl : z.val < (DnsResponderRun.zoneRows MI s).length)
    (hon : NameAt (octetsOf MI s) s.octets_len.val
      ((DnsResponderRun.zoneRows MI s)[z.val]'hzl).origin.val
      ((DnsResponderRun.zoneRows MI s)[z.val]'hzl).origin_len.val on) {cut : Usize} {b : Bool}
    (hcut : responder.store.Server.cut_of MI s z x a = ok (some cut))
    (hown : responder.store.Server.owned_by MI s cut x a = ok b) :
    b = true ↔ ∃ c ∈ cutsOf on (zoneRRs MI s z.val), Dns.Name.Equiv n c := by
  obtain ⟨hil, y, hcc, isCut⟩ := cut_row MI hlaw hg z hz x a n rest hv hx on hzl hon hcut
  obtain ⟨_, y', b', hob⟩ := owned_by_row MI hlaw hg cut (lt_records MI hg hil) x a n rest hv hx
  obtain rfl : y' = y := Option.some.inj (hob.row.rr.symm.trans hcc.rr)
  obtain rfl : b' = b := DnsEffect.Lib.ok_inj (hob.owned.symm.trans hown)
  rw [hob.equiv]
  constructor
  · intro owned
    obtain ⟨c, hc, same⟩ := isCut
    exact ⟨c, hc, eqv_trans (eqv_symm owned) same⟩
  · intro named
    exact eqv_symm (((mem_cutsOf_iff ..).mp named).2 y' hcc.owner.mem hcc.owner.ns hcc.below_origin hcc.ne_origin hcc.above_name)

/-- `delegation_ok` accepting: RFC 4034 5 holds of the record against zone
`zone` (`NewDS`). -/
theorem delegation_ok_spec (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s) (zone : Usize)
    (hz : zone.val < s.zones_len.val) (owner : Slice U8) (kind : U16) (n : Dns.Name)
    (hv : Dns.Name.Valid n) (hx : wireOf owner.val = n.flat)
    (h : responder.store.Server.delegation_ok MI s zone owner kind = ok (.Ok ())) :
    ∀ (hzl : zone.val < (DnsResponderRun.zoneRows MI s).length) on,
      NameAt (octetsOf MI s) s.octets_len.val
        ((DnsResponderRun.zoneRows MI s)[zone.val]'hzl).origin.val
        ((DnsResponderRun.zoneRows MI s)[zone.val]'hzl).origin_len.val on →
      (kind.val = 43 → ∃ c ∈ cutsOf on (zoneRRs MI s zone.val), Dns.Name.Equiv n c) ∧
      (kind.val = 2 → Dns.Name.AtOrBelow n on → ¬ Dns.Name.Equiv n on →
        ∀ d ∈ zoneRRs MI s zone.val, d.type.val = 43 →
          ¬ (Dns.Name.AtOrBelow d.name n ∧ ¬ Dns.Name.Equiv d.name n)) := by
  intro hzl on hon
  have hy0 : (owner.val.drop (0#usize).val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) =
      n.flat ++ [] := by simpa [wireOf] using hx
  obtain ⟨hzl', hzr⟩ := zone_view MI hlaw hg zone hz
  obtain ⟨oc, hoc, hov⟩ := octets_ok MI hlaw s
  obtain ⟨b, hcutb, hrun⟩ : ∃ b, responder.store.Server.is_cut MI s zone owner 0#usize = ok b ∧
      ((kind = responder.store.DS) && (¬ b)) ≠ true ∧
      (kind = responder.store.NS → ∃ strict ds,
        DnsEffect.Responder.Store.DelegationOk.Ns MI s zone owner strict ds ∧ (strict && ds) ≠ true) := by
    match (DnsEffect.Responder.Store.delegation_ok_effect MI s zone owner kind _).mp h with
    | .nsOk (cut := cut) (dsOk := dsOk) (ns := ns) (clear := clear) .. =>
      exact ⟨_, cut, dsOk, fun _ => ⟨_, _, ns, clear⟩⟩
    | .other (cut := cut) (dsOk := dsOk) (notNs := notNs) .. => exact ⟨_, cut, dsOk, fun hk => absurd hk notNs⟩
  have hzv : ∀ j (hj : j < (recordRows MI s).length), ((recordRows MI s)[j]'hj).zone.val = zone.val →
      ((recordRows MI s)[j]'hj).zone = zone := fun j hj h => UScalar.eq_of_val_eq h
  refine ⟨fun hk => ?_, fun hk hnb hne d hd hdt => ?_⟩
  · -- a DS record: `is_cut` said yes
    have hkd : kind = responder.store.DS := by rw [UScalar.eq_equiv, DS_val]; exact hk
    have hbt : b = true := by
      by_contra hbf
      exact hrun.1 (by simp [hkd, hbf])
    subst hbt
    match (DnsEffect.Responder.Store.is_cut_effect MI s zone owner 0#usize true).mp hcutb with
    | .cut (cut := ho) (owned := hown) .. =>
      exact (cut_owned_iff MI hlaw hg zone hz owner 0#usize n [] hv hy0 on hzl hon ho hown).mp rfl
  · -- an NS record strictly below the origin: no DS of the zone below it
    have hkn : kind = responder.store.NS := by rw [UScalar.eq_equiv, NS_val]; exact hk
    obtain ⟨strict, ds, hns, hclear⟩ := hrun.2 hkn
    match hns with
    | .mk (read := read) (octets := octets) (below := below) (dsBelow := dsBelow) .. =>
    rw [hzr, ok.injEq] at read
    subst read
    rw [hoc, ok.injEq] at octets
    subst octets
    obtain ⟨sb, hsb, hsbv⟩ := DnsResponderNames.strictly_below_rfc owner oc 0#usize _ n on _ _ hv hon.1
      hy0 (drop_of_nameAt oc hov hon)
    rw [hsb, ok.injEq] at below
    subst below
    obtain ⟨db, hdb, hdbv⟩ := ds_below_spec MI hlaw hg zone owner n hv hx
    rw [hdb, ok.injEq] at dsBelow
    subst dsBelow
    have hsbt : sb = true := hsbv.mpr ⟨hnb, hne⟩
    subst hsbt
    cases db
    · obtain ⟨j, hj, hjz, hdj⟩ := (mem_zoneRRs MI s _ d).mp hd
      have hjk : ((recordRows MI s)[j]'hj).kind = responder.store.DS := by
        rw [UScalar.eq_equiv, DS_val]; rw [(rrOf_fields hdj).1, fin16_val] at hdt; exact hdt
      exact hdbv rfl j hj d hdj (hzv j hj hjz) hjk
    · exact absurd (by simp) hclear


end Push


end DnsResponderStore
