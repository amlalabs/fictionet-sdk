import DnsEngine.Lemmas.Responder.Store.AddZone2
import DnsEngine.Lemmas.Responder.Store.CutChange
import DnsEngine.Lemmas.Responder.Store.MoveBelow

/-! # The policy after a new zone is written

`Cuts.new_zone`: a store with one more zone at a place for it (`Place`), its
SOA row and a copy of each NS row of the cuts it shares (`cutsTo`), keeps the
policy `Cuts` once the zone has the rows strictly below it of the zone around it
(`Moved`). `NewZone.marked`: the marks are then right in every other zone. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun
open DnsResponderStoreShare (Place CutRR Moves below_cg eqv_rf eqv_tr eqv_sy)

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
  refine fun k hk => zoneRRs_append MI hr (fun r h => ((hm r h).trans_lt' hk).ne') fun r h => ?_
  obtain ⟨x, hx⟩ := hg.rows r h
  exact rrOf_frame hx hf

/-- The store `t`: `s` with the zone row `zrow` of zone `z` at `on`, its SOA row
`srow` and the copies of the NS rows at the cuts it shares. -/
structure NewZone (s : responder.Server M Z R B O S X) (z : Usize) (cls : U16)
    (outer : Option Usize) (on : Dns.Name) (zrow : responder.ZoneRow) (srow : responder.RecordRow)
    (t : responder.Server M Z R B O S X) : Prop where
  last : z.val = (zoneRows MI s).length
  zones : zoneRows MI t = zoneRows MI s ++ [zrow]
  rows : recordRows MI t = recordRows MI s ++
    srow :: (cutsTo MI s cls outer on s.records_len.val).map (copyRow MI s z)
  octets : Frame (octetsOf MI s) (octetsOf MI t) s.octets_len.val
  org : orgOf MI t z.val = on
  cls : clOf MI t z.val = fin16 cls
  soa_zone : srow.zone = z
  soa_kind : srow.kind = responder.store.SOA
  soa_name : ∀ x, rrOf (octetsOf MI t) srow = some x → x.name = on

variable {MI} in
/-- The rows of a new zone are after the others. -/
theorem NewZone.fresh {s u : responder.Server M Z R B O S X} {z : Usize} {cls : U16} {on : Dns.Name} {outer : Option Usize}
    {zrow : responder.ZoneRow} {srow : responder.RecordRow} (h : NewZone MI s z cls outer on zrow srow u) :
    ∀ q ∈ srow :: (cutsTo MI s cls outer on s.records_len.val).map (copyRow MI s z), q.zone.val = (zoneRows MI s).length := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · rw [h.soa_zone, h.last]
  · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hq
    exact h.last

/-- A zone of `s` keeps its cuts when a zone is added: it lost only RRs below them. -/
theorem NewZone.cut_iff {config : responder.Config} {s u t : responder.Server M Z R B O S X} (hg : StoreGood MI config s) {z : Usize} {cls : U16}
    {on : Dns.Name} {outer : Option Usize} {zrow : responder.ZoneRow} {srow : responder.RecordRow} (h : NewZone MI s z cls outer on zrow srow u)
    (hm : Moved MI u on (outer.map UScalar.val) z t) (hgive : ∀ p, outer.map UScalar.val = some p → Gives MI u on z p) {k : Nat}
    (hk : k < (zoneRows MI s).length) (n : Dns.Name) :
    (∃ c ∈ cutsAt MI s k, Dns.Name.Equiv n c) ↔ ∃ c ∈ cutsAt MI t k, Dns.Name.Equiv n c := by
  have hgw := hg.toW MI none
  have hk' : k < (zoneRows MI u).length := by rw [h.zones, List.length_append]; omega
  have rrs := rrs_extend MI hgw _ h.rows (fun q hq => (h.fresh q hq).ge) h.octets k hk
  have org := (org_extend MI hgw [zrow] h.zones h.octets k hk).1
  rw [cutsAt_of MI s hk, cutsAt_of MI t (by rw [hm.view.zones]; exact hk'), hm.view.org, org, ← rrs]
  refine cut_still (fun r hr => ((mem_moved MI hm k r).mp hr).elim (·.1) fun new => absurd (new.1.trans h.last) hk.ne) (fun r hr gone => ?_) n
  have moves := hm.lost MI hr gone
  exact org ▸ (hgive k moves.1).below MI hk' moves.2

/-- The marks after the new zone are right but in that zone. -/
theorem NewZone.marked {config : responder.Config} {s u t : responder.Server M Z R B O S X} (hg : StoreGood MI config s) {z : Usize} {cls : U16}
    {on : Dns.Name} {outer : Option Usize} {zrow : responder.ZoneRow} {srow : responder.RecordRow} (h : NewZone MI s z cls outer on zrow srow u)
    (hm : Moved MI u on (outer.map UScalar.val) z t) (hgive : ∀ p, outer.map UScalar.val = some p → Gives MI u on z p) :
    MarkedW MI (some z.val) t := by
  have hgw := hg.toW MI none
  intro row mem isNs x read free
  rw [hm.rows, h.rows] at mem
  obtain ⟨old, held, rfl⟩ := List.mem_map.mp mem
  -- a row that is not in the new zone is a row of `s` that stayed where it was
  have stays : moveRow (octetsOf MI u) on (outer.map UScalar.val) z old = old := by
    unfold moveRow at free ⊢
    split at free
    · exact absurd rfl free
    · next no => rw [ite_eq_right no]
  rw [stays] at isNs read free ⊢
  rcases List.mem_append.mp held with mem | mem
  · obtain ⟨y, ok⟩ := hgw.rows old mem
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem mem
    rw [hm.view.octets, rrOf_frame ok h.octets] at read
    rw [← h.cut_iff MI hg hm hgive (zone_of_row MI hgw hj).1]
    exact hg.marked _ mem isNs x read nofun
  · exact absurd (congrArg some (h.last.trans (h.fresh old mem).symm)) free

/-- The policy after the new zone, its SOA row and its copies (`u`), and the
rows it takes from the zone around it (`t`). -/
theorem Cuts.new_zone {config : responder.Config} {s u t : responder.Server M Z R B O S X} {w : Option Nat}
    (hg : StoreGood MI config s) (hgt : StoreGoodW MI w config u) {z : Usize} {cls : U16} {on : Dns.Name}
    {outer : Option Usize} (hP : Place (zoneRows MI s).length (orgOf MI s) (clOf MI s) (zoneRRs MI s)
      (cutsAt MI s) (fin16 cls) on (outer.map UScalar.val))
    {zrow : responder.ZoneRow} {srow : responder.RecordRow} (h : NewZone MI s z cls outer on zrow srow u)
    (hm : Moved MI u on (outer.map UScalar.val) z t) (hgive : ∀ p, outer.map UScalar.val = some p →
      Gives MI u on z p) :
    Cuts MI t := by
  have hgw := hg.toW MI none
  have hcs := Cuts.of_good MI hg
  have hB := base_of MI hgw
  have hlen : (zoneRows MI u).length = (zoneRows MI s).length + 1 := by rw [h.zones]; simp
  have hv := hm.view
  have hview := org_extend MI hgw [zrow] h.zones h.octets
  have hcz := h.fresh
  have hold := rrs_extend MI hgw _ h.rows (fun q hq => (hcz q hq).ge) h.octets
  -- a copy reads as the row it copies
  have hread : ∀ j (hj : j < (recordRows MI s).length),
      rrOf (octetsOf MI u) (copyRow MI s z j) = rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) := by
    intro j hj
    obtain ⟨y, hy⟩ := hgw.rows _ (List.getElem_mem hj)
    rw [← rrOf_frame hy h.octets]
    simp only [copyRow, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some, rrOf]
  -- the new zone's RRs: its SOA RR and the copies
  obtain ⟨soa, hsoa⟩ := hgt.rows srow (by rw [h.rows]; simp)
  have hsoat : soa.type.val = Dns.RRType.soa := by
    rw [(rrOf_fields hsoa.rr).1, fin16_val, h.soa_kind, SOA_val]; rfl
  let copies := (cutsTo MI s cls outer on s.records_len.val).filterMap
    fun j => rrOf (octetsOf MI u) (copyRow MI s z j)
  have hnew : zoneRRs MI u (zoneRows MI s).length = soa :: copies := by
    simp only [zoneRRs]
    rw [h.rows, List.filter_append, List.filter_eq_nil_iff.mpr, List.filter_eq_self.mpr, List.nil_append,
      List.filterMap_cons_some hsoa.rr, List.filterMap_map]
    · rfl
    · exact fun q hq => by simp [hcz q hq]
    · intro r hr
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
      have := (zone_of_row MI hgw hj).1
      simp; omega
  have hcutrr : ∀ j c, CutMatch MI s cls outer on j → rrOf (octetsOf MI u) (copyRow MI s z j) = some c →
      ∃ hj : j < (recordRows MI s).length, rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some c ∧
        CutRR (zoneRows MI s).length (orgOf MI s) (clOf MI s) (zoneRRs MI s) (fin16 cls) on
          (outer.map UScalar.val) c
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
      (fin16 cls) on (outer.map UScalar.val) c k := by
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
  have hsoans : ¬ soa.type.val = Dns.RRType.ns := by rw [hsoat]; simp [Dns.RRType.ns, Dns.RRType.soa]
  -- what the zones hold after the move
  have hup : outer.map UScalar.val ≠ some z.val := fun hu => (hgive _ hu).ne rfl
  have hmem := mem_moved MI hm
  have hmemk : ∀ k, k < (zoneRows MI s).length → ∀ r, r ∈ zoneRRs MI t k ↔
      r ∈ zoneRRs MI s k ∧ ¬ Moves on (outer.map UScalar.val) k r := by
    intro k hk r
    rw [hmem, hold k hk]
    exact or_iff_left fun h' => by have := h'.1; rw [h.last] at this; omega
  have hmemn : ∀ r, r ∈ zoneRRs MI t (zoneRows MI s).length ↔ r = soa ∨ ∃ j,
      DnsResponderStoreShare.Takes (zoneRows MI s).length (orgOf MI s) (clOf MI s) (zoneRRs MI s) (fin16 cls) on
        (outer.map UScalar.val) r j := by
    intro r
    rw [hmem, hnew, List.mem_cons, hcopy, and_iff_left fun h' => hup (h.last ▸ h'.1),
      and_iff_right h.last.symm, or_assoc, ← exists_or]
    refine or_congr_right (exists_congr fun j => or_congr_right (and_congr_left fun h' => ?_))
    rw [hold j (hP.around j h'.1).lt]
  refine { share := ?_, nested := ?_, nodup := fun k _ => ?_ }
  · rw [hv.zones, hv.org, hv.cls, hlen]
    exact hcs.share.add_zone hB hP soa _ _ _ (fun k hk => (hview k hk).1) horg
      (fun k hk => (hview k hk).2) hcl hmemk hmemn
      ⟨by rw [h.soa_name soa hsoa.rr]; exact eqv_rf _, hsoat, by
        rw [← hcl]; exact ((base_of MI hgt).inZone _ (by omega) soa (by rw [hnew]; simp)).1⟩
  · have hcutst : ∀ k, k < (zoneRows MI u).length → cutsAt MI t k = cutsOf (orgOf MI u k) (zoneRRs MI t k) :=
      fun k hk => by rw [cutsAt_of MI t (by rw [hv.zones]; exact hk), hv.org]
    rw [hv.zones, hv.org, hv.cls, hlen]
    refine hcs.nested.add_zone hP _ _ _ (fun k hk => (hview k hk).1) horg (fun k hk => (hview k hk).2) hcl
      (fun k hk c hc => ?_) fun k hk hck hd => ?_
    · obtain ⟨c', hc', he⟩ := (h.cut_iff MI hg hm hgive hk c).mp ⟨c, hc, eqv_rf _⟩
      exact ⟨c', hc', below_of_eqv he⟩
    -- the new zone holds an NS RR where a zone directly inside begins
    obtain ⟨r, hr⟩ := apexNs_iff.mp ((zoneRules_iff _ _ _).mp (hg.zones _ (zoneOf_mem MI s k hk))).1
    have hre : Dns.Name.Equiv r.name (orgOf MI s k) := by rw [orgOf_eq MI s hk]; exact hr.owner
    obtain ⟨q, j, hq, hqe⟩ : ∃ q j, DnsResponderStoreShare.Takes (zoneRows MI s).length (orgOf MI s) (clOf MI s)
        (zoneRRs MI s) (fin16 cls) on (outer.map UScalar.val) q j ∧ Dns.Name.Equiv q.name (orgOf MI s k) := by
      by_cases hfree : ∀ p, outer.map UScalar.val = some p → ∀ a ∈ zoneRRs MI s p,
          a.type.val = Dns.RRType.ns → ¬ Dns.Name.Equiv a.name r.name
      · exact ⟨r, k, Or.inl { lt := hk, mem := hr.mem, ns := hr.type,
                              rclass := by rw [(hB.inZone k hk r hr.mem).1, hck],
                              shares := Or.inr { apex := hre, inside := hd, free := hfree } }, hre⟩
      · simp only [not_forall, not_not] at hfree
        obtain ⟨p, hp, a, ha, -, he⟩ := hfree
        have hae := eqv_tr he hre
        exact ⟨a, p, Or.inr ⟨ha, hp, hd.inside.congr (eqv_sy hae)⟩, hae⟩
    have hqb := hd.inside.congr (eqv_sy hqe)
    obtain ⟨c, hc, hqc⟩ := (cutsOf_source on (zoneRRs MI t (zoneRows MI s).length)).cover q
      ((hmemn q).mpr (Or.inr ⟨j, hq⟩)) (hP.taken hB hq).ns hqb.1 hqb.2
    exact ⟨c, by rw [hcutst _ (by omega), horg]; exact hc, below_cg hqe (eqv_rf _) hqc⟩
  · refine moved_nodup MI hgt hm (fun k hk => ?_) (fun p x hx hmv y hy hxy => ?_) k
    · rw [hlen] at hk
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hk | rfl
      · rw [hold k hk]; exact hcs.nodup k hk
      rw [hnew, List.pairwise_cons]
      refine ⟨fun c hc hsc => ?_, List.pairwise_filterMap.mpr ?_⟩
      · obtain ⟨_, hc⟩ := (hcopy c).mp hc
        exact hsoans (hsc.1.2.2.1 ▸ hc.ns)
      · refine List.Pairwise.imp_of_mem (fun {a b} ha hb hlt x hx y hy hxy => ?_)
          (List.pairwise_lt_range.filter _)
        obtain ⟨hja, hrx, hcx⟩ := hcutrr a x ((mem_cutsTo MI).mp ha).2 hx
        obtain ⟨hjb, hry, hcy⟩ := hcutrr b y ((mem_cutsTo MI).mp hb).2 hy
        exact (pairwise_zoneRRs MI s _ _).mp (hcs.nodup _ hcx.lt) a b hja hjb hlt rfl
          (hcx.same_zone hB hcs.share.owned hP hcy hxy).symm x hrx y hry hxy
    · -- an RR that moves is an NS RR, and the zone took no copy where one is
      have hxs : x ∈ zoneRRs MI s p := by rw [← hold p (hP.around p hmv.1).lt]; exact hx
      have hxt := (hP.taken hB (Or.inr ⟨hxs, hmv⟩)).ns
      rw [h.last, hnew, List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact hsoans (hxy.1.2.2.1 ▸ hxt)
      · obtain ⟨j, hc⟩ := (hcopy y).mp hy
        rcases hc.shares with he | hi
        · exact hmv.2.2 (eqv_tr hxy.1.1 he)
        · exact hi.free p hmv.1 x hxs hxt hxy.1.1

end DnsResponderStore
