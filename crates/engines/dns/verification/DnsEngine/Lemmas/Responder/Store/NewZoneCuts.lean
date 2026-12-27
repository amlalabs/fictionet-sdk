import DnsEngine.Lemmas.Responder.Store.AddZone2

/-! # The policy after a new zone is written

`Cuts.new_zone`: a store with one more zone at a place for it (`Place`), its
SOA row and a copy of each NS row of the cuts it shares (`cutsTo`), keeps the
policy `Cuts`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun
open DnsResponderStoreShare (Place CutRR below_cg eqv_rf eqv_tr eqv_sy)

namespace DnsResponderStore

variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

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

/-- The store `t`: `s` with the zone row `zrow` of zone `z` at `on`, its SOA row
`srow` and the copies of the NS rows at the cuts it shares. -/
structure NewZone (s : responder.Server M Z R B O S X) (z : Usize) (cls : U16) (on : Dns.Name)
    (zrow : responder.ZoneRow) (srow : responder.RecordRow) (t : responder.Server M Z R B O S X) : Prop where
  last : z.val = (zoneRows MI s).length
  zones : zoneRows MI t = zoneRows MI s ++ [zrow]
  rows : recordRows MI t = recordRows MI s ++
    srow :: (cutsTo MI s cls on s.records_len.val).map (copyRow MI s z)
  octets : Frame (octetsOf MI s) (octetsOf MI t) s.octets_len.val
  org : orgOf MI t z.val = on
  cls : clOf MI t z.val = fin16 cls
  soa_zone : srow.zone = z
  soa_kind : srow.kind = responder.store.SOA
  soa_name : ∀ x, rrOf (octetsOf MI t) srow = some x → x.name = on

/-- The policy after the new zone, its SOA row and its copies. -/
theorem Cuts.new_zone {config : responder.Config} {s t : responder.Server M Z R B O S X} {w : Option Nat}
    (hg : StoreGood MI config s) (hgt : StoreGoodW MI w config t) {z : Usize} {cls : U16} {on : Dns.Name}
    (hP : Place (zoneRows MI s).length (orgOf MI s) (clOf MI s) (zoneRRs MI s) (cutsAt MI s) (fin16 cls) on)
    {zrow : responder.ZoneRow} {srow : responder.RecordRow} (h : NewZone MI s z cls on zrow srow t) :
    Cuts MI t := by
  have hgw := hg.toW MI none
  have hcs := Cuts.of_good MI hg
  have hB := base_of MI hgw
  have hlen : (zoneRows MI t).length = (zoneRows MI s).length + 1 := by rw [h.zones]; simp
  have hview := org_extend MI hgw [zrow] h.zones h.octets
  have hcz : ∀ q ∈ srow :: (cutsTo MI s cls on s.records_len.val).map (copyRow MI s z),
      q.zone.val = (zoneRows MI s).length := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · rw [h.soa_zone, h.last]
    · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hq
      exact h.last
  have hold := rrs_extend MI hgw _ h.rows (fun q hq => (hcz q hq).ge) h.octets
  -- a copy reads as the row it copies
  have hread : ∀ j (hj : j < (recordRows MI s).length),
      rrOf (octetsOf MI t) (copyRow MI s z j) = rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) := by
    intro j hj
    obtain ⟨y, hy⟩ := hgw.rows _ (List.getElem_mem hj)
    rw [← rrOf_frame hy h.octets]
    simp only [copyRow, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some, rrOf]
  -- the new zone's RRs: its SOA RR and the copies
  obtain ⟨soa, hsoa⟩ := hgt.rows srow (by rw [h.rows]; simp)
  have hsoat : soa.type.val = Dns.RRType.soa := by
    rw [(rrOf_fields hsoa.rr).1, fin16_val, h.soa_kind, SOA_val]; rfl
  let copies := (cutsTo MI s cls on s.records_len.val).filterMap
    fun j => rrOf (octetsOf MI t) (copyRow MI s z j)
  have hnew : zoneRRs MI t (zoneRows MI s).length = soa :: copies := by
    simp only [zoneRRs]
    rw [h.rows, List.filter_append, List.filter_eq_nil_iff.mpr, List.filter_eq_self.mpr, List.nil_append,
      List.filterMap_cons_some hsoa.rr, List.filterMap_map]
    · rfl
    · exact fun q hq => by simp [hcz q hq]
    · intro r hr
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
      have := (zone_of_row MI hgw hj).1
      simp; omega
  have hcutrr : ∀ j c, CutMatch MI s cls on j → rrOf (octetsOf MI t) (copyRow MI s z j) = some c →
      ∃ hj : j < (recordRows MI s).length, rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some c ∧
        CutRR (zoneRows MI s).length (orgOf MI s) (clOf MI s) (zoneRRs MI s) (fin16 cls) on c
          ((recordRows MI s)[j]'hj).zone.val := by
    rintro j c ⟨y, hm⟩ hc
    rw [hread j hm.lt, hm.rr, Option.some.injEq] at hc
    subst hc
    obtain ⟨hk, hcl, hs⟩ := hm.hit
    exact ⟨hm.lt, hm.rr, {
      lt := (zone_of_row MI hgw hm.lt).1, mem := (mem_zoneRRs MI s _ y).mpr ⟨j, hm.lt, rfl, hm.rr⟩,
      ns := by rw [(rrOf_fields hm.rr).1, fin16_val, hk, NS_val]; rfl,
      rclass := by rw [(rrOf_fields hm.rr).2.1, hcl], shares := hs }⟩
  have hcopy : ∀ c, c ∈ copies ↔ ∃ k, CutRR (zoneRows MI s).length (orgOf MI s) (clOf MI s) (zoneRRs MI s)
      (fin16 cls) on c k := by
    intro c
    rw [List.mem_filterMap]
    constructor
    · rintro ⟨j, hj, hc⟩
      obtain ⟨_, -, hrr⟩ := hcutrr j c ((mem_cutsTo MI).mp hj).2 hc
      exact ⟨_, hrr⟩
    · rintro ⟨k, hc⟩
      obtain ⟨j, hj, rfl, hjr⟩ := (mem_zoneRRs MI s k c).mp hc.mem
      obtain ⟨hat, hac, -⟩ := rrOf_fields hjr
      have hns := hc.ns
      rw [hat, fin16_val] at hns
      exact ⟨j, (mem_cutsTo MI).mpr ⟨lt_records MI hgw hj, c, { lt := hj, rr := hjr, hit :=
        ⟨by rw [UScalar.eq_equiv, NS_val]; exact hns, fin16_inj (hac.symm.trans hc.rclass), hc.shares⟩ }⟩,
        by rw [hread j hj]; exact hjr⟩
  have horg := h.last ▸ h.org
  have hcl := h.last ▸ h.cls
  refine { share := ?_, nested := ?_, nodup := ?_ }
  · rw [hlen]
    exact hcs.share.add_zone hB hP soa copies _ _ _ (fun k hk => (hview k hk).1) horg
      (fun k hk => (hview k hk).2) hcl hold hnew
      ⟨by rw [h.soa_name soa hsoa.rr]; exact eqv_rf _, hsoat, by
        rw [← hcl]; exact ((base_of MI hgt).inZone _ (by omega) soa (by rw [hnew]; simp)).1⟩ hcopy
  · rw [hlen]
    refine hcs.nested.add_zone hP _ _ _ (fun k hk => (hview k hk).1) horg (fun k hk => (hview k hk).2) hcl
      (fun k hk => by rw [cutsAt_of MI t (by omega), cutsAt_of MI s hk, (hview k hk).1, hold k hk])
      fun k hk hck hd => ?_
    -- a zone directly inside holds its apex NS RRs, so a copy is there
    obtain ⟨r, hr⟩ := apexNs_iff.mp ((zoneRules_iff _ _ _).mp (hg.zones _ (zoneOf_mem MI s k hk))).1
    have hre : Dns.Name.Equiv r.name (orgOf MI s k) := by rw [orgOf_eq MI s hk]; exact hr.owner
    have hcr : CutRR (zoneRows MI s).length (orgOf MI s) (clOf MI s) (zoneRRs MI s) (fin16 cls) on r k :=
      { lt := hk, mem := hr.mem, ns := hr.type, rclass := by rw [(hB.inZone k hk r hr.mem).1, hck],
        shares := Or.inr ⟨hre, hd⟩ }
    have hmem : r ∈ copies := (hcopy r).mpr ⟨k, hcr⟩
    obtain ⟨c, hc, hrc⟩ := (cutsOf_source on (zoneRRs MI t (zoneRows MI s).length)).cover r
      (by rw [hnew]; exact List.mem_cons_of_mem _ hmem) hr.type (below_cg (eqv_sy hre) (eqv_rf _) hd.inside.1)
      (fun he => hd.inside.2 (eqv_tr (eqv_sy hre) he))
    exact ⟨c, by rw [cutsAt_of MI t (by omega), horg]; exact hc, below_cg hre (eqv_rf _) hrc⟩
  · intro k hk
    rw [hlen] at hk
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hk | rfl
    · rw [hold k hk]; exact hcs.nodup k hk
    rw [hnew, List.pairwise_cons]
    refine ⟨fun c hc hsc => ?_, List.pairwise_filterMap.mpr ?_⟩
    · obtain ⟨_, hc⟩ := (hcopy c).mp hc
      have := hc.ns
      rw [← hsc.1.2.2.1, hsoat] at this
      simp [Dns.RRType.ns, Dns.RRType.soa] at this
    · refine List.Pairwise.imp_of_mem (fun {a b} ha hb hlt x hx y hy hxy => ?_)
        (List.pairwise_lt_range.filter _)
      obtain ⟨hja, hrx, hcx⟩ := hcutrr a x ((mem_cutsTo MI).mp ha).2 hx
      obtain ⟨hjb, hry, hcy⟩ := hcutrr b y ((mem_cutsTo MI).mp hb).2 hy
      have hnd := hcs.nodup _ hcx.lt
      simp only [zoneRRs] at hnd
      rw [List.pairwise_filterMap, List.pairwise_filter, List.pairwise_iff_getElem] at hnd
      exact hnd a b hja hjb hlt (by simp) (by simp [hcx.same_zone hB hcs.share.owned hP hcy hxy])
        x hrx y hry hxy

end DnsResponderStore
