import DnsEngine.Lemmas.Responder.Lookup.Chain.Visited

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupFrame DnsResponderLookupBuilt DnsResponderFinish
open DnsResponderLookupExact

namespace DnsResponderLookupChain
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
variable {M Z R B O S X : Type}

section Store
variable (MI : responder.Memory M Z R B O S X)

/-! ## Rows as the zone's RRs -/

theorem mem_rows {s : responder.Server M Z R B O S X} {p : Nat} {x : Dns.RR} :
    x ∈ zoneRRs MI s p ↔ ∃ r ∈ recordRows MI s, r.zone.val = p ∧ rrOf (octetsOf MI s) r = some x := by
  simp only [zoneRRs, List.mem_filterMap, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨r, ⟨hr, hz⟩, hx⟩; exact ⟨r, hr, hz, hx⟩
  · rintro ⟨r, hr, hz, hx⟩; exact ⟨r, ⟨hr, hz⟩, hx⟩

theorem type_val {o : Dns.Bytes} {r : responder.RecordRow} {x : Dns.RR} (h : rrOf o r = some x) :
    x.type.val = r.kind.val := by
  obtain ⟨hty, -, -⟩ := rrOf_fields h; rw [hty, fin16_val]

theorem kind_of_type {o : Dns.Bytes} {r : responder.RecordRow} {x : Dns.RR} {k : U16} (h : rrOf o r = some x)
    (ht : x.type.val = k.val) : r.kind = k := by
  rw [kind_eq_iff, ← type_val h, ht]

theorem sameRR_cname {a b : Dns.RR} (ha : a.type.val = Dns.RRType.cname) (hb : b.type.val = Dns.RRType.cname)
    (hn : Dns.Name.Equiv a.name b.name) (hc : a.rclass = b.rclass) (hd : a.rdata.canon = b.rdata.canon) :
    Dns.SameRR a b := by
  have ht : a.type = b.type := Fin.ext (by rw [ha, hb])
  refine ⟨⟨hn, hc, ht, ⟨?_, fun h30 => absurd (ha ▸ h30 : Dns.RRType.cname = 30) (by decide)⟩⟩, hd⟩
  simp [Dns.RR.covered, ha, hb, Dns.RRType.cname]

/-- A zone containing a name contains every name above it at or below its
origin. -/
theorem contains_up {z : Dns.Zone} {m n : Dns.Name} (hc : z.Contains m) (hb : Dns.Name.AtOrBelow m n)
    (ho : Dns.Name.AtOrBelow n z.origin) : z.Contains n :=
  ⟨ho, fun c hcm hnc => hc.2 c hcm (below_trans hb hnc)⟩

/-- RFC 6672 2.4 (`DnameRules`): at most one DNAME of a zone is at or above
a name. -/
theorem dname_unique {rs : List Dns.RR} (hr : DnameRules rs) {d d' : Dns.RR} (hd : d ∈ rs) (hd' : d' ∈ rs)
    (h39 : d.type.val = 39) (h39' : d'.type.val = 39) {m : Dns.Name} (hm : Dns.Name.AtOrBelow m d.name)
    (hm' : Dns.Name.AtOrBelow m d'.name) : d' = d := by
  rcases suffix_total hm hm' with h | h
  · have he : Dns.Name.Equiv d'.name d.name := (hr d hd h39).1 d' hd' h
    exact (hr d hd h39).2 d' hd' h39' he
  · have he : Dns.Name.Equiv d.name d'.name := (hr d' hd' h39').1 d hd h
    exact ((hr d' hd' h39').2 d hd h39 he).symm

theorem zone_rules {config : responder.Config} {s : responder.Server M Z R B O S X}
    (hg : DnsResponderStore.StoreGood MI config s) (p : Nat) (hp : p < (zoneRows MI s).length) :
    ZoneRules (zoneOf MI s p ((zoneRows MI s)[p]'hp)).1 (zoneOf MI s p ((zoneRows MI s)[p]'hp)).2.1
      (zoneOf MI s p ((zoneRows MI s)[p]'hp)).2.2 :=
  hg.zones _ (zoneOf_mem MI s p hp)

/-- The cut-free branches of `one_name`: `ds_zone` kept the closest zone,
which is of the class and contains the name. -/
theorem inzone (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} (hg : DnsResponderStore.StoreGood MI config s) {st : Slice U8}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st) (at_ : Usize) (cls qtype : U16)
    (n : Dns.Name) (rest : Dns.Bytes) (hv : Dns.Name.Valid n)
    (hx : (st.val.drop at_.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ rest) {best z : Usize}
    (hzone : responder.store.Server.best_zone MI s st at_ cls = ok (some best))
    (hz : responder.resolve.Server.ds_zone MI s best qtype at_ = ok z)
    (ho : responder.store.Server.cut_of MI s z st at_ = ok none) :
    z = best ∧ ∃ hzl : z.val < (zoneRows MI s).length,
      (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.1.val = cls.val ∧
      (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).1.Contains n := by
  rcases ds_zone_cases MI s best qtype at_ z hz with h | ⟨-, st', cut, ⟨hst', hc, -⟩⟩
  · subst h; exact ⟨rfl, visit_zone MI hlaw hg st at_ cls n rest hv hx hzone ho⟩
  · rw [hst, ok.injEq] at hst'; subst hst'
    rw [ho, ok.injEq] at hc; cases hc

theorem inz_eq {config : responder.Config} {s : responder.Server M Z R B O S X}
    (hg : DnsResponderStore.StoreGood MI config s) {Zs : List (Dns.Zone × Fin (2 ^ 16) × List Dns.RR)}
    (hzs : (dataOf MI s).zones = Zs) {q : Dns.Message} {qn : Dns.Question}
    {zd : Dns.Zone × Fin (2 ^ 16) × List Dns.RR} {v : Dns.Name} (p : Nat) (hp : p < (zoneRows MI s).length)
    (hcl : (zoneOf MI s p ((zoneRows MI s)[p]'hp)).2.1.val = qn.qclass.val)
    (hc : (zoneOf MI s p ((zoneRows MI s)[p]'hp)).1.Contains v) (h : InZ Zs q qn zd v) :
    zd = zoneOf MI s p ((zoneRows MI s)[p]'hp) :=
  zone_unique MI hg (by rw [hzs]; exact h.1) p hp (Fin.ext (by rw [h.2.1]; exact hcl.symm)) h.2.2.1 hc

/-- `ds_zone`'s loop: the closest zone, or a zone of the class `cls`. -/
theorem ds_zone_loop_class (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} (hg : DnsResponderStore.StoreGood MI config s) (best a : Usize)
    (stage : Slice U8) (cls : U16) (outer z : Usize) (fuel : Nat) (hbound : s.zones_len.val ≤ outer.val + fuel)
    (h : responder.resolve.Server.ds_zone_loop MI s.zones_len s.records_len s.blocked_len
      s.octets_len s.config s.arenas.zones s.arenas.records s.arenas.blocked s.arenas.octets
      s.arenas.stage s.arenas.sections s.scratch best a stage cls outer = ok z) :
    z = best ∨ ∃ hzl : z.val < (zoneRows MI s).length, ((zoneRows MI s)[z.val]'hzl).class = cls := by
  induction fuel generalizing outer with
  | zero =>
    have hstop : ¬ outer < s.zones_len := by simp only [UScalar.lt_equiv]; omega
    rw [responder.resolve.Server.ds_zone_loop.eq_1] at h
    simp only [hstop, ↓reduceIte, ok.injEq] at h
    exact Or.inl h.symm
  | succ fuel ih =>
    rw [responder.resolve.Server.ds_zone_loop.eq_1] at h
    by_cases hlt : outer < s.zones_len
    · have hlt' : outer.val < s.zones_len.val := by simpa only [UScalar.lt_equiv] using hlt
      let loop := responder.resolve.Server.ds_zone_loop MI s.zones_len s.records_len s.blocked_len
        s.octets_len s.config s.arenas.zones s.arenas.records s.arenas.blocked s.arenas.octets
        s.arenas.stage s.arenas.sections s.scratch best a stage cls
      obtain ⟨next, hn, hnext⟩ := DnsResponderStore.next_ok loop outer
        (DnsResponderStore.records_room hlt')
      have hcontinue : (do let i ← outer + 1#usize; loop i) = ok z → z = best ∨
          ∃ hzl : z.val < (zoneRows MI s).length, ((zoneRows MI s)[z.val]'hzl).class = cls := by
        rw [hnext]
        exact ih next (by omega)
      simp only [hlt, ↓reduceIte] at h
      split at h
      · obtain ⟨zone, hzr, h⟩ := bind_eq_ok h
        obtain ⟨hzl, hzv⟩ := DnsResponderStore.zone_view MI hlaw (hg.toW MI none) outer hlt'
        have hzr' : responder.store.Server.zone MI s outer = ok zone := hzr
        rw [hzv, ok.injEq] at hzr'
        split at h
        · rename_i hcl
          obtain ⟨cut, -, h⟩ := bind_eq_ok h
          cases cut with
          | none => exact hcontinue h
          | some i =>
            obtain ⟨owns, -, h⟩ := bind_eq_ok h
            split at h
            · rw [ok.injEq] at h
              subst h
              exact Or.inr ⟨hzl, by rw [hzr']; exact hcl⟩
            · exact hcontinue h
        · exact hcontinue h
      · exact hcontinue h
    · simp only [hlt, ↓reduceIte, ok.injEq] at h
      exact Or.inl h.symm

/-- `ds_zone` answered from a zone other than the closest: a DS query at the
closest zone's origin, from a zone of its class. -/
theorem ds_zone_outer (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} (hg : DnsResponderStore.StoreGood MI config s) (best : Usize)
    (hbl : best.val < (zoneRows MI s).length) (qtype : U16) (a z : Usize) {st : Slice U8}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (n : Dns.Name) (rest : Dns.Bytes) (hv : Dns.Name.Valid n)
    (hx : (st.val.drop a.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ rest)
    (h : responder.resolve.Server.ds_zone MI s best qtype a = ok z) (hne : z ≠ best) :
    ∃ hzl : z.val < (zoneRows MI s).length,
      ((zoneRows MI s)[z.val]'hzl).class = ((zoneRows MI s)[best.val]'hbl).class ∧
      Dns.Name.Equiv (zoneOf MI s best.val ((zoneRows MI s)[best.val]'hbl)).1.origin n := by
  have hbz : best.val < s.zones_len.val := by
    rw [← DnsResponderStore.zoneRows_length MI (hg.toW MI none)]; exact hbl
  unfold responder.resolve.Server.ds_zone at h
  split at h
  · rw [ok.injEq] at h; exact absurd h.symm hne
  · obtain ⟨stage, hst', h⟩ := bind_eq_ok h
    rw [hst, ok.injEq] at hst'; subst hst'
    obtain ⟨child, hch, h⟩ := bind_eq_ok h
    obtain ⟨hbl', hzv⟩ := DnsResponderStore.zone_view MI hlaw (hg.toW MI none) best hbz
    rw [hzv, ok.injEq] at hch; subst hch
    obtain ⟨oc, hoc, h⟩ := bind_eq_ok h
    obtain ⟨oc', hoc', hov⟩ := octets_ok MI hlaw s
    rw [hoc', ok.injEq] at hoc; subst hoc
    obtain ⟨same, hsame, h⟩ := bind_eq_ok h
    have hon := DnsResponderLookupNegative.origin_at MI hg best.val hbl'
    obtain ⟨res, hres, hiff⟩ := DnsEngineNames.zones_same_name_rfc oc' st _ a _ n _ rest hon.1 hv
      (drop_of_nameAt oc' hov hon) hx
    rw [hres, ok.injEq] at hsame; subst hsame
    split at h
    · rename_i htrue
      rcases ds_zone_loop_class MI hlaw hg best a st _ 0#usize z s.zones_len.val (by omega) h with
        hb | ⟨hzl, hcl⟩
      · exact absurd hb hne
      · exact ⟨hzl, hcl, hiff.mp htrue⟩
    · rw [ok.injEq] at h; exact absurd h.symm hne

/-- `at_cut` true: the name is the owner of the cut's NS row. -/
theorem at_cut_true (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} (hg : DnsResponderStore.StoreGood MI config s) {st : Slice U8}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st) (cut a : Usize)
    (hc : cut.val < s.records_len.val) (n : Dns.Name) (rest : Dns.Bytes) (hv : Dns.Name.Valid n)
    (hx : (st.val.drop a.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ rest)
    (h : responder.resolve.Server.at_cut MI s cut a = ok true) :
    ∃ (hil : cut.val < (recordRows MI s).length) (y : Dns.RR),
      rrOf (octetsOf MI s) ((recordRows MI s)[cut.val]'hil) = some y ∧ Dns.Name.Equiv y.name n := by
  obtain ⟨hil, y, hrec, hy⟩ := row_view MI hlaw (hg.toW MI none) cut hc
  obtain ⟨oc, hoc, hov⟩ := octets_ok MI hlaw s
  unfold responder.resolve.Server.at_cut at h
  rw [hrec, bind_ok, hoc, bind_ok, hst, bind_ok] at h
  obtain ⟨res, hres, hiff⟩ := DnsEngineNames.zones_same_name_rfc oc st _ a y.name n _ rest hy.owner.1 hv
    (drop_of_nameAt oc hov hy.owner) hx
  rw [hres, ok.injEq] at h
  exact ⟨hil, y, hy.rr, hiff.mp h⟩

/-- The DS query `node` answers at a cut (RFC 4035 3.1.4.1): every served
zone of the class containing the name is the child zone with the name as its
origin, and a served zone above the cut answers it (`Dns.Run.ParentDsAt`). -/
theorem dsnode_exempt (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} (hg : DnsResponderStore.StoreGood MI config s) (q : Dns.Message)
    (qn : Dns.Question) (hq : q.question = [qn]) {st : Slice U8}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st) (at_ : Usize) (cls qtype : U16)
    (hqc : cls.val = qn.qclass.val) (hqt : qtype.val = qn.qtype.val) (n : Dns.Name) (rest : Dns.Bytes)
    (hv : Dns.Name.Valid n)
    (hx : (st.val.drop at_.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ rest)
    {best z cut : Usize} (hzone : responder.store.Server.best_zone MI s st at_ cls = ok (some best))
    (hz : responder.resolve.Server.ds_zone MI s best qtype at_ = ok z)
    (ho : responder.store.Server.cut_of MI s z st at_ = ok (some cut))
    (hb : responder.resolve.Server.at_cut MI s cut at_ = ok true) (hds : qtype = responder.store.DS) :
    ∃ hzl : z.val < (zoneRows MI s).length, (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.1 = qn.qclass ∧
      ∀ zd ∈ (dataOf MI s).zones, zd.2.1 = qn.qclass → zd.1.Contains n →
        Dns.Run.ParentDsAt (dataOf MI s).zones q zd ∧ Dns.Name.Equiv n zd.1.origin := by
  have hgw := hg.toW MI none
  obtain ⟨bl, hbs, -⟩ := best_zone_full MI hlaw hgw st at_ cls n rest hv hx hzone
  obtain ⟨hbl, hbcls, hbelow, _hr7⟩ := hbs best rfl; obtain ⟨-, -⟩ := _hr7
  have hzlen : z.val < s.zones_len.val := by
    have := DnsResponderLookupBuilt.ds_zone_lt MI best
      (by rw [← DnsResponderStore.zoneRows_length MI hgw]; exact hbl) qtype at_ z hz
    exact this
  have hzl : z.val < (zoneRows MI s).length := by rw [DnsResponderStore.zoneRows_length MI hgw]; exact hzlen
  by_cases hzb : z = best
  · subst hzb
    refine ⟨hzl, Fin.ext (by show (fin16 _).val = _; rw [fin16_val, hbcls, hqc]), fun zd hzd hzc hc => ?_⟩
    exfalso
    obtain ⟨p, hp, rfl⟩ := mem_zones MI s hzd
    have hclp : ((zoneRows MI s)[p]'hp).class = cls := by
      apply UScalar.eq_of_val_eq
      have := congrArg Fin.val hzc
      simp only [zoneOf, fin16_val] at this
      rw [this, hqc]
    obtain ⟨b, hb', hbv⟩ := DnsResponderLookupNegative.best_of_contains MI hlaw hg hg.zonesNested st at_ n rest hv
      hx cls p hp hclp hc
    rw [hzone, ok.injEq, Option.some.injEq] at hb'
    subst hb'
    have hc' : (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).1.Contains n := by
      have e : z.val = p := hbv
      subst e; exact hc
    have := DnsResponderLookupNegative.cut_none_of_contains MI hlaw hg z hzlen st at_ n rest hv hx hzl hc' ho
    cases this
  · obtain ⟨hzl', hcl, heq⟩ := ds_zone_outer MI hlaw hg best hbl qtype at_ z hst n rest hv hx hz hzb
    have hzcls : (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.1 = qn.qclass :=
      Fin.ext (by show (fin16 _).val = _; rw [fin16_val, hcl, hbcls, hqc])
    refine ⟨hzl, hzcls, fun zd hzd hzc hc => ?_⟩
    -- the closest zone contains its own origin
    have hstr := (zone_rules MI hg best.val hbl).zone_structure
    have hbc : (zoneOf MI s best.val ((zoneRows MI s)[best.val]'hbl)).1.Contains n := by
      refine ⟨below_of_eqv (eqv_symm heq), fun c hc hnc => ?_⟩
      obtain ⟨_, _, _, _hr6⟩ := hstr; obtain ⟨hcuts, -⟩ := _hr6
      obtain ⟨-, hco, hcne, -⟩ := hcuts c hc
      have hoc : Dns.Name.AtOrBelow (zoneOf MI s best.val ((zoneRows MI s)[best.val]'hbl)).1.origin c :=
        below_congr (eqv_symm heq) (eqv_refl _) hnc
      exact hcne (hoc.eq_of_length (Nat.le_antisymm hoc.length_le hco.length_le))
    have hbq : (zoneOf MI s best.val ((zoneRows MI s)[best.val]'hbl)).2.1.val = qn.qclass.val := by
      show (fin16 _).val = _; rw [fin16_val, hbcls, hqc]
    have e : zd = zoneOf MI s best.val ((zoneRows MI s)[best.val]'hbl) :=
      zone_unique MI hg hzd best.val hbl (Fin.ext (by rw [hzc]; exact hbq.symm)) hc hbc
    subst e
    refine ⟨⟨⟨qn, by rw [hq]; exact List.mem_singleton_self _, by rw [← hqt, hds, DS_val], by
      exact Fin.ext hbq.symm⟩, zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl), zoneOf_mem MI s z.val hzl, ⟨by rw [hzcls]; exact Fin.ext hbq.symm, ?_⟩⟩, eqv_symm heq⟩
    -- the cut `cut_of` finds is the name, and a cut of the zone
    obtain ⟨hzl'', hzr⟩ := DnsResponderStore.zone_view MI hlaw hgw z hzlen
    unfold responder.store.Server.cut_of at ho
    rw [hzr, bind_ok] at ho
    obtain ⟨⟨hj, y, hcc⟩, lb, hlb, hmin⟩ := DnsResponderStore.cut_of_loop_spec MI hlaw
      hgw z st at_ n rest hv hx _ _ _ (DnsResponderLookupNegative.origin_at MI hg z.val hzl'')
      (s.records_len.val + 1) none 0#usize 0#usize _ (by omega) (by simp) (fun _ j hj => by simp at hj) ho cut rfl
    have hy := hcc.rr; have hyz := hcc.zone_eq; have hyk := hcc.kind_ns
    have hyb := hcc.below_origin; have hyne := hcc.ne_origin; have hny := hcc.above_name
    have hcr : cut.val < s.records_len.val := by rw [← recordRows_length MI hgw]; exact hj
    obtain ⟨hil, y', hy', hyn⟩ := at_cut_true MI hlaw hg hst cut at_ hcr n rest hv hx hb
    have e' : y' = y := by
      have : ((recordRows MI s)[cut.val]'hil) = ((recordRows MI s)[cut.val]'hj) := rfl
      rw [this, hy, Option.some.injEq] at hy'; exact hy'.symm
    subst e'
    have hym : y' ∈ (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl'')).2.2 :=
      (DnsResponderStore.mem_zoneRRs MI s z.val y').mpr ⟨cut.val, hj, by rw [hyz], hy⟩
    have hns : y'.type.val = Dns.RRType.ns := by rw [type_val hy, hyk, NS_val]; rfl
    obtain ⟨-, -, hcov⟩ := DnsResponderStore.cutsOf_props
      (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl'')).1.origin (zoneRRs MI s z.val)
    obtain ⟨c, hcm, hyc⟩ := hcov y' hym hns hyb hyne
    obtain ⟨r, hr, hrns, _hr5⟩ := (DnsResponderStore.cutsOf_props _ _).1 c hcm
    obtain ⟨hro, hrne, hrc⟩ := _hr5
    obtain ⟨j', hj', hjz', hjr'⟩ := (DnsResponderStore.mem_zoneRRs MI s z.val r).mp hr
    have hcand : CutCand MI s z (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl'')).1.origin n j' :=
      ⟨hj', r, {
        rr := hjr', zone_eq := UScalar.eq_of_val_eq hjz',
        kind_ns := kind_of_type hjr' (by rw [hrns, NS_val]; rfl),
        below_origin := hro, ne_origin := hrne, above_name := hrc ▸ below_trans hny hyc }⟩
    have hrl : RowLabels MI s j' r.name.length := by
      intro hj2 y2 hy2
      have : ((recordRows MI s)[j']'hj2) = ((recordRows MI s)[j']'hj') := rfl
      rw [this, hjr', Option.some.injEq] at hy2; rw [hy2]
    have h1 := hmin j' hcand r.name.length hrl
    have h2 : lb = y'.name.length := (hlb hj y' hy).symm
    have hyc' : Dns.Name.AtOrBelow y'.name r.name := hrc ▸ hyc
    have hl := hyc'.length_le
    simp only [Dns.Name.canon, List.length_map] at hl
    have hcy : Dns.Name.Equiv r.name y'.name :=
      hyc'.eq_of_length (by simp only [Dns.Name.canon, List.length_map]; omega)
    refine ⟨c, ?_, ?_⟩
    · have : (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)) = (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl'')) := rfl
      rw [this]; exact hcm
    · rw [← hrc]; exact eqv_trans' hcy (eqv_trans' hyn heq.symm)

/-! ## A DS query at a cut (RFC 4035 3.1.4.1) -/

theorem below_antisymm {a b : Dns.Name} (h1 : Dns.Name.AtOrBelow a b) (h2 : Dns.Name.AtOrBelow b a) :
    Dns.Name.Equiv a b := by
  unfold Dns.Name.AtOrBelow at h1 h2
  unfold Dns.Name.Equiv
  exact h2.eq_of_length (le_antisymm h2.length_le h1.length_le)

/-- Zone `j`'s origin at or below zone `p`'s: no cut of `j` is a cut of `p`. -/
theorem cut_zone_aux {config : responder.Config} {s : responder.Server M Z R B O S X}
    (hg : DnsResponderStore.StoreGood MI config s) (p j : Nat) (hp : p < (zoneRows MI s).length)
    (hj : j < (zoneRows MI s).length) (hne : p ≠ j)
    (hcl : ((zoneRows MI s)[p]'hp).class = ((zoneRows MI s)[j]'hj).class)
    (hjp : Dns.Name.AtOrBelow (zoneOf MI s j ((zoneRows MI s)[j]'hj)).1.origin
      (zoneOf MI s p ((zoneRows MI s)[p]'hp)).1.origin) {c c' : Dns.Name}
    (hc : c ∈ (zoneOf MI s p ((zoneRows MI s)[p]'hp)).1.cuts)
    (hc' : c' ∈ (zoneOf MI s j ((zoneRows MI s)[j]'hj)).1.cuts) (he : Dns.Name.Equiv c c') : False := by
  obtain ⟨c1, hc1, hjc1⟩ := hg.nested p j hp hj hne hcl hjp
  have hsp := (zone_rules MI hg p hp).zone_structure
  have hsj := (zone_rules MI hg j hj).zone_structure
  obtain ⟨_, _, _, _hr4⟩ := hsj; obtain ⟨hcutsj, -⟩ := _hr4
  obtain ⟨-, hc'o, hc'ne, -⟩ := hcutsj c' hc'
  have hcj : Dns.Name.AtOrBelow c (zoneOf MI s j ((zoneRows MI s)[j]'hj)).1.origin :=
    below_trans (below_of_eqv he) hc'o
  obtain ⟨-, -, -, hsp_rest⟩ := hsp
  have e := pairwise_eq_of_below hsp_rest.2.1 hc hc1 (below_trans hcj hjc1)
  subst e
  exact hc'ne (eqv_trans (eqv_symm he) (below_antisymm hcj hjc1))

/-- Two served zones of a class with cuts at one name are the same zone
(cuts strictly below the origin, not below one another; nested zones). -/
theorem cut_zone_unique {config : responder.Config} {s : responder.Server M Z R B O S X}
    (hg : DnsResponderStore.StoreGood MI config s) (p j : Nat) (hp : p < (zoneRows MI s).length)
    (hj : j < (zoneRows MI s).length) (hcl : ((zoneRows MI s)[p]'hp).class = ((zoneRows MI s)[j]'hj).class)
    {c c' : Dns.Name} (hc : c ∈ (zoneOf MI s p ((zoneRows MI s)[p]'hp)).1.cuts)
    (hc' : c' ∈ (zoneOf MI s j ((zoneRows MI s)[j]'hj)).1.cuts) (he : Dns.Name.Equiv c c') : p = j := by
  by_contra hne
  obtain ⟨-, hco, -, -⟩ := (zone_rules MI hg p hp).cuts_ok c hc
  obtain ⟨-, hc'o, -, -⟩ := (zone_rules MI hg j hj).cuts_ok c' hc'
  have h1 : Dns.Name.AtOrBelow c (zoneOf MI s j ((zoneRows MI s)[j]'hj)).1.origin :=
    below_trans (below_of_eqv he) hc'o
  rcases suffix_total hco h1 with h | h
  · exact cut_zone_aux MI hg p j hp hj hne hcl h hc hc' he
  · exact cut_zone_aux MI hg j p hj hp (Ne.symm hne) hcl.symm h hc' hc (eqv_symm he)

/-- At a name `n` ≡ a cut `c` of zone `z`, `cut_of` finds a cut row and
`at_cut` says the name is its owner. -/
theorem cut_at_name (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} (hg : DnsResponderStore.StoreGood MI config s) (z : Usize)
    (hz : z.val < s.zones_len.val) {st : Slice U8}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st) (a : Usize)
    (n : Dns.Name) (rest : Dns.Bytes) (hv : Dns.Name.Valid n)
    (hx : (st.val.drop a.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ rest)
    (hzl : z.val < (zoneRows MI s).length) {c : Dns.Name}
    (hc : c ∈ (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).1.cuts) (hnc : Dns.Name.Equiv n c)
    {o : Option Usize} (h : responder.store.Server.cut_of MI s z st a = ok o) :
    ∃ cut, o = some cut ∧ ∀ b, responder.resolve.Server.at_cut MI s cut a = ok b → b = true := by
  have hgw := hg.toW MI none
  cases o with
  | none => exact absurd (below_of_eqv hnc) (cut_of_none MI hlaw hg z hz st a n rest hv hx hzl h c hc)
  | some cut =>
    refine ⟨cut, rfl, fun b hb => ?_⟩
    obtain ⟨hzl'', hzr⟩ := DnsResponderStore.zone_view MI hlaw hgw z hz
    unfold responder.store.Server.cut_of at h
    rw [hzr, bind_ok] at h
    obtain ⟨⟨hj, y, _hcc⟩, -⟩ := DnsResponderStore.cut_of_loop_spec MI hlaw
      hgw z st a n rest hv hx _ _ _ (DnsResponderLookupNegative.origin_at MI hg z.val hzl'')
      (s.records_len.val + 1) none 0#usize 0#usize _ (by omega) (by simp) (fun _ j hj => by simp at hj) h cut rfl
    have hy := _hcc.rr; have hyz := _hcc.zone_eq; have hyk := _hcc.kind_ns
    have hyb := _hcc.below_origin; have hyne := _hcc.ne_origin; have hny := _hcc.above_name
    have hcr : cut.val < s.records_len.val := by rw [← recordRows_length MI hgw]; exact hj
    obtain ⟨hil, y', hrec, hy'⟩ := row_view MI hlaw hgw cut hcr
    obtain ⟨oc, hoc, hov⟩ := octets_ok MI hlaw s
    unfold responder.resolve.Server.at_cut at hb
    rw [hrec, bind_ok, hoc, bind_ok, hst, bind_ok] at hb
    obtain ⟨res, hres, hiff⟩ := DnsEngineNames.zones_same_name_rfc oc st _ a y'.name n _ rest hy'.owner.1 hv
      (drop_of_nameAt oc hov hy'.owner) hx
    rw [hres, ok.injEq] at hb
    subst hb
    apply hiff.mpr
    have e' : y' = y := by
      have h1 := hy'.rr
      have : ((recordRows MI s)[cut.val]'hil) = ((recordRows MI s)[cut.val]'hj) := rfl
      rw [this, hy, Option.some.injEq] at h1
      exact h1.symm
    subst e'
    have hym : y' ∈ (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl'')).2.2 :=
      (DnsResponderStore.mem_zoneRRs MI s z.val y').mpr ⟨cut.val, hj, by rw [hyz], hy⟩
    have hns : y'.type.val = Dns.RRType.ns := by rw [type_val hy, hyk, NS_val]; rfl
    obtain ⟨-, hpw, hcov⟩ := DnsResponderStore.cutsOf_props
      (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl'')).1.origin (zoneRRs MI s z.val)
    obtain ⟨c1, hc1, hyc1⟩ := hcov y' hym hns hyb hyne
    have hcn : Dns.Name.AtOrBelow c n := below_of_eqv (eqv_symm hnc)
    have e := pairwise_eq_of_below hpw hc hc1 (below_trans (below_trans hcn hny) hyc1)
    subst e
    exact below_antisymm (below_trans hyc1 hcn) hny

/-- `cut_of` found a cut row whose owner is the name: a cut of the zone ≡ the
name. -/
theorem found_cut (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} (hg : DnsResponderStore.StoreGood MI config s) (z : Usize)
    (hz : z.val < s.zones_len.val) {st : Slice U8}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st) (a : Usize)
    (n : Dns.Name) (rest : Dns.Bytes) (hv : Dns.Name.Valid n)
    (hx : (st.val.drop a.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ rest) {cut : Usize}
    (ho : responder.store.Server.cut_of MI s z st a = ok (some cut))
    (hb : responder.resolve.Server.at_cut MI s cut a = ok true) :
    ∃ hzl : z.val < (zoneRows MI s).length,
      ∃ c ∈ (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).1.cuts, Dns.Name.Equiv c n := by
  have hgw := hg.toW MI none
  obtain ⟨hzl'', hzr⟩ := DnsResponderStore.zone_view MI hlaw hgw z hz
  unfold responder.store.Server.cut_of at ho
  rw [hzr, bind_ok] at ho
  obtain ⟨⟨hj, y, hcc⟩, lb, hlb, hmin⟩ := DnsResponderStore.cut_of_loop_spec MI hlaw
    hgw z st a n rest hv hx _ _ _ (DnsResponderLookupNegative.origin_at MI hg z.val hzl'')
    (s.records_len.val + 1) none 0#usize 0#usize _ (by omega) (by simp) (fun _ j hj => by simp at hj) ho cut rfl
  have hy := hcc.rr; have hyz := hcc.zone_eq; have hyk := hcc.kind_ns
  have hyb := hcc.below_origin; have hyne := hcc.ne_origin; have hny := hcc.above_name
  have hcr : cut.val < s.records_len.val := by rw [← recordRows_length MI hgw]; exact hj
  obtain ⟨hil, y', hy', hyn⟩ := at_cut_true MI hlaw hg hst cut a hcr n rest hv hx hb
  have e' : y' = y := by
    have : ((recordRows MI s)[cut.val]'hil) = ((recordRows MI s)[cut.val]'hj) := rfl
    rw [this, hy, Option.some.injEq] at hy'; exact hy'.symm
  subst e'
  have hym : y' ∈ (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl'')).2.2 :=
    (DnsResponderStore.mem_zoneRRs MI s z.val y').mpr ⟨cut.val, hj, by rw [hyz], hy⟩
  have hns : y'.type.val = Dns.RRType.ns := by rw [type_val hy, hyk, NS_val]; rfl
  obtain ⟨-, -, hcov⟩ := DnsResponderStore.cutsOf_props
    (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl'')).1.origin (zoneRRs MI s z.val)
  obtain ⟨c, hcm, hyc⟩ := hcov y' hym hns hyb hyne
  obtain ⟨r, hr, hrns, _hr3⟩ := (DnsResponderStore.cutsOf_props _ _).1 c hcm
  obtain ⟨hro, hrne, hrc⟩ := _hr3
  obtain ⟨j', hj', hjz', hjr'⟩ := (DnsResponderStore.mem_zoneRRs MI s z.val r).mp hr
  have hcand : CutCand MI s z (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl'')).1.origin n j' :=
    ⟨hj', r, {
      rr := hjr', zone_eq := UScalar.eq_of_val_eq hjz',
      kind_ns := kind_of_type hjr' (by rw [hrns, NS_val]; rfl),
      below_origin := hro, ne_origin := hrne, above_name := hrc ▸ below_trans hny hyc }⟩
  have hrl : RowLabels MI s j' r.name.length := by
    intro hj2 y2 hy2
    have : ((recordRows MI s)[j']'hj2) = ((recordRows MI s)[j']'hj') := rfl
    rw [this, hjr', Option.some.injEq] at hy2; rw [hy2]
  have h1 := hmin j' hcand r.name.length hrl
  have h2 : lb = y'.name.length := (hlb hj y' hy).symm
  have hyc' : Dns.Name.AtOrBelow y'.name r.name := hrc ▸ hyc
  have hl := hyc'.length_le
  simp only [Dns.Name.canon, List.length_map] at hl
  have hcy : Dns.Name.Equiv r.name y'.name :=
    hyc'.eq_of_length (by simp only [Dns.Name.canon, List.length_map]; omega)
  exact ⟨hzl'', c, hcm, by rw [← hrc]; exact eqv_trans' hcy hyn⟩

/-- `ds_zone`'s loop returned the closest zone `best`: no zone `j` at or after
`outer` of the class answers at the name (a cut row found and owned by it). -/
theorem ds_zone_loop_skips (s : responder.Server M Z R B O S X) (best a : Usize) (stage : Slice U8)
    (cls : U16) (j : Nat) (hjb : j ≠ best.val)
    (hzc : ∀ u : Usize, u.val = j → ∀ zr, responder.store.Server.zone MI s u = ok zr → zr.class = cls)
    (hq : ∀ u : Usize, u.val = j → ∀ o, responder.store.Server.cut_of MI s u stage a = ok o →
      ∃ cut, o = some cut ∧ ∀ b, responder.resolve.Server.at_cut MI s cut a = ok b → b = true)
    (hjl : j < s.zones_len.val) (fuel : Nat) :
    ∀ outer : Usize, s.zones_len.val ≤ outer.val + fuel → outer.val ≤ j →
      responder.resolve.Server.ds_zone_loop MI s.zones_len s.records_len s.blocked_len
        s.octets_len s.config s.arenas.zones s.arenas.records s.arenas.blocked s.arenas.octets
        s.arenas.stage s.arenas.sections s.scratch best a stage cls outer = ok best → False := by
  induction fuel with
  | zero => intro outer hbound hoj _; omega
  | succ fuel ih =>
    intro outer hbound hoj h
    rw [responder.resolve.Server.ds_zone_loop.eq_1] at h
    by_cases hlt : outer < s.zones_len
    · have hlt' : outer.val < s.zones_len.val := by simpa only [UScalar.lt_equiv] using hlt
      let loop := responder.resolve.Server.ds_zone_loop MI s.zones_len s.records_len s.blocked_len
        s.octets_len s.config s.arenas.zones s.arenas.records s.arenas.blocked s.arenas.octets
        s.arenas.stage s.arenas.sections s.scratch best a stage cls
      obtain ⟨next, hn, hnext⟩ := DnsResponderStore.next_ok loop outer
        (DnsResponderStore.records_room hlt')
      have hcontinue : outer.val ≠ j → (do let i ← outer + 1#usize; loop i) = ok best → False := by
        intro hne h'
        rw [hnext] at h'
        exact ih next (by omega) (by omega) h'
      simp only [hlt, ↓reduceIte] at h
      split at h
      · rename_i hob
        obtain ⟨zone, hzone, h⟩ := bind_eq_ok h
        split at h
        · obtain ⟨cut, hcut, h⟩ := bind_eq_ok h
          cases cut with
          | none =>
            by_cases hoj' : outer.val = j
            · obtain ⟨_, e, -⟩ := hq outer hoj' _ hcut
              cases e
            · exact hcontinue hoj' h
          | some i =>
            obtain ⟨owns, hown, h⟩ := bind_eq_ok h
            split at h
            · rw [ok.injEq] at h
              subst h
              simp at hob
            · rename_i hf
              by_cases hoj' : outer.val = j
              · obtain ⟨c', e, hb⟩ := hq outer hoj' _ hcut
                cases e
                exact hf (hb owns hown)
              · exact hcontinue hoj' h
        · rename_i hcl
          by_cases hoj' : outer.val = j
          · exact hcl (hzc outer hoj' zone hzone)
          · exact hcontinue hoj' h
      · rename_i hob
        by_cases hoj' : outer.val = j
        · apply hjb
          simp at hob
          rw [← hoj', hob]
        · exact hcontinue hoj' h
    · exfalso
      simp only [UScalar.lt_equiv, not_lt] at hlt
      omega

/-- `ds_zone` for a DS query at the closest zone's origin does not keep the
closest zone when a zone `j` of the class answers at the name. -/
theorem ds_zone_skips (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} (hg : DnsResponderStore.StoreGood MI config s) (best : Usize)
    (hbl : best.val < (zoneRows MI s).length) (a : Usize) {st : Slice U8}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (n : Dns.Name) (rest : Dns.Bytes) (hv : Dns.Name.Valid n)
    (hx : (st.val.drop a.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ rest)
    (hbo : Dns.Name.Equiv (zoneOf MI s best.val ((zoneRows MI s)[best.val]'hbl)).1.origin n)
    (j : Nat) (hjl : j < (zoneRows MI s).length) (hjb : j ≠ best.val)
    (hjc : ((zoneRows MI s)[j]'hjl).class = ((zoneRows MI s)[best.val]'hbl).class)
    (hq : ∀ u : Usize, u.val = j → ∀ o, responder.store.Server.cut_of MI s u st a = ok o →
      ∃ cut, o = some cut ∧ ∀ b, responder.resolve.Server.at_cut MI s cut a = ok b → b = true)
    (h : responder.resolve.Server.ds_zone MI s best responder.store.DS a = ok best) : False := by
  have hgw := hg.toW MI none
  have hbz : best.val < s.zones_len.val := by
    rw [← DnsResponderStore.zoneRows_length MI hgw]; exact hbl
  unfold responder.resolve.Server.ds_zone at h
  split at h
  · rename_i hq'
    simp at hq'
  · obtain ⟨stage, hst', h⟩ := bind_eq_ok h
    rw [hst, ok.injEq] at hst'; subst hst'
    obtain ⟨child, hch, h⟩ := bind_eq_ok h
    obtain ⟨hbl', hzv⟩ := DnsResponderStore.zone_view MI hlaw hgw best hbz
    rw [hzv, ok.injEq] at hch; subst hch
    obtain ⟨oc, hoc, h⟩ := bind_eq_ok h
    obtain ⟨oc', hoc', hov⟩ := octets_ok MI hlaw s
    rw [hoc', ok.injEq] at hoc; subst hoc
    obtain ⟨same, hsame, h⟩ := bind_eq_ok h
    have hon := DnsResponderLookupNegative.origin_at MI hg best.val hbl'
    obtain ⟨res, hres, hiff⟩ := DnsEngineNames.zones_same_name_rfc oc' st _ a _ n _ rest hon.1 hv
      (drop_of_nameAt oc' hov hon) hx
    rw [hres, ok.injEq] at hsame; subst hsame
    split at h
    · refine ds_zone_loop_skips MI s best a st _ j hjb ?_ hq
        (by rw [← DnsResponderStore.zoneRows_length MI hgw]; exact hjl) s.zones_len.val 0#usize (by simp)
        (Nat.zero_le _) h
      intro u hu zr hzr
      have hu' : u.val < s.zones_len.val := by
        rw [hu, ← DnsResponderStore.zoneRows_length MI hgw]; exact hjl
      obtain ⟨hul, hzu⟩ := DnsResponderStore.zone_view MI hlaw hgw u hu'
      rw [hzu, ok.injEq] at hzr; subst hzr
      subst hu
      exact hjc
    · rename_i hfalse
      exact hfalse (hiff.mpr hbo)

/-- At a name `n` ≡ a cut `c` of served zone `p` of the class, a DS query:
`best_zone` finds a zone and `ds_zone` answers from `p`, where `cut_of` finds
a cut row `at_cut` says the name owns (RFC 4035 3.1.4.1: the zone above the
cut holds the DS RRset). -/
theorem at_cut_zone (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} (hg : DnsResponderStore.StoreGood MI config s) {st : Slice U8}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st) (at_ : Usize) (cls : U16)
    (n : Dns.Name) (rest : Dns.Bytes) (hv : Dns.Name.Valid n)
    (hx : (st.val.drop at_.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ rest)
    (p : Nat) (hp : p < (zoneRows MI s).length) (hpc : ((zoneRows MI s)[p]'hp).class = cls) {c : Dns.Name}
    (hc : c ∈ (zoneOf MI s p ((zoneRows MI s)[p]'hp)).1.cuts) (hnc : Dns.Name.Equiv n c) :
    responder.store.Server.best_zone MI s st at_ cls ≠ ok none ∧
    ∀ best z, responder.store.Server.best_zone MI s st at_ cls = ok (some best) →
      responder.resolve.Server.ds_zone MI s best responder.store.DS at_ = ok z → z.val = p ∧
        ∀ o, responder.store.Server.cut_of MI s z st at_ = ok o →
          ∃ cut, o = some cut ∧ ∀ b, responder.resolve.Server.at_cut MI s cut at_ = ok b → b = true := by
  have hgw := hg.toW MI none
  have hsp := (zone_rules MI hg p hp).zone_structure
  have hsp0 := hsp; obtain ⟨_, _, _, _hr2⟩ := hsp0; obtain ⟨hsp_cuts, -⟩ := _hr2
  obtain ⟨-, hco, -, -⟩ := hsp_cuts c hc
  have hcn : Dns.Name.AtOrBelow c n := below_of_eqv (eqv_symm hnc)
  have hpo : Dns.Name.AtOrBelow n (zoneOf MI s p ((zoneRows MI s)[p]'hp)).1.origin :=
    below_trans (below_of_eqv hnc) hco
  have hq : ∀ u : Usize, u.val = p → ∀ o, responder.store.Server.cut_of MI s u st at_ = ok o →
      ∃ cut, o = some cut ∧ ∀ b, responder.resolve.Server.at_cut MI s cut at_ = ok b → b = true := by
    intro u hu o ho
    subst hu
    exact cut_at_name MI hlaw hg u (by rw [← DnsResponderStore.zoneRows_length MI hgw]; exact hp) hst at_ n
      rest hv hx hp hc hnc ho
  refine ⟨fun h => DnsResponderLookupReferral.none_of_best_zone MI hlaw hg st at_ cls n rest hv hx h p hp hp hpc hpo,
    fun best z hzone hz => ?_⟩
  have hzp : z.val = p := by
    obtain ⟨bl, hbs, -⟩ := best_zone_full MI hlaw hgw st at_ cls n rest hv hx hzone
    obtain ⟨hbl, hbcls, hbelow, _hr1⟩ := hbs best rfl; obtain ⟨hbll, hclose⟩ := _hr1
    by_cases hzb : z = best
    · subst hzb
      by_contra hne
      have hbo : Dns.Name.Equiv (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hbl)).1.origin n := by
        rcases suffix_total hbelow hpo with h | h
        · exfalso
          have hl : (zoneOf MI s p ((zoneRows MI s)[p]'hp)).1.origin.length ≤ bl.val := hclose p hp hp hpc hpo
          have hbl2 : bl.val = (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hbl)).1.origin.length := hbll
          have hl2 := h.length_le
          simp only [Dns.Name.canon, List.length_map] at hl2
          have heq : Dns.Name.Equiv (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hbl)).1.origin
              (zoneOf MI s p ((zoneRows MI s)[p]'hp)).1.origin :=
            h.eq_of_length (by simp only [Dns.Name.canon, List.length_map]; omega)
          exact hg.origins z.val p hbl hp hne (hbcls.trans hpc.symm) heq
        · obtain ⟨c1, hc1, hbc1⟩ := hg.nested p z.val hp hbl (fun e => hne e.symm) (hpc.trans hbcls.symm) h
          obtain ⟨-, -, -, hsp_rest⟩ := hsp
          have e := pairwise_eq_of_below hsp_rest.2.1 hc hc1 (below_trans (below_trans hcn hbelow) hbc1)
          subst e
          exact below_antisymm (below_trans hbc1 hcn) hbelow
      exact ds_zone_skips MI hlaw hg z hbl at_ hst n rest hv hx hbo p hp (fun e => hne e.symm)
        (hpc.trans hbcls.symm) hq hz
    · obtain ⟨hzl, hcl, -⟩ := ds_zone_outer MI hlaw hg best hbl _ at_ z hst n rest hv hx hz hzb
      rcases ds_zone_cases MI s best _ at_ z hz with e | ⟨-, st', cut, ⟨hst', hcut, hat⟩⟩
      · exact absurd e hzb
      · rw [hst, ok.injEq] at hst'; subst hst'
        have hzlen : z.val < s.zones_len.val := by
          rw [← DnsResponderStore.zoneRows_length MI hgw]; exact hzl
        obtain ⟨hzl', c0, hc0, hc0n⟩ := found_cut MI hlaw hg z hzlen hst at_ n rest hv hx hcut hat
        exact cut_zone_unique MI hg z.val p hzl' hp (hcl.trans (hbcls.trans hpc.symm)) hc0 hc (eqv_trans hc0n hnc)
  exact ⟨hzp, fun o ho => hq z hzp o ho⟩

/-- `node`'s scan (node_loop0) where no row of zone `z` the QTYPE selects is
owned by the name `m` from row `i` on, with nothing added: NODATA, the
zone's SOA from `negative`. -/
theorem node_loop0_skip (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    (z at_ : Usize) (qtype : U16) (m : Dns.Name) (hmv : m.Valid) (fresh : Bool) (added : I32)
    (hadd : added = 0#i32) :
    ∀ k (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (i : Usize) r s' rp',
      s.records_len.val - i.val ≤ k → DnsResponderStore.StoreGood MI config s → StagedName MI s rp at_ m →
      (∀ j (hj : j < (recordRows MI s).length), i.val ≤ j → ∀ y,
        rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y → ((recordRows MI s)[j]'hj).zone = z →
        Dns.QuestionSelectsType qtype.val ((recordRows MI s)[j]'hj).kind.val → ¬ Dns.Name.Equiv y.name m) →
      responder.resolve.Server.node_loop0 MI s rp z at_ qtype fresh added i = ok (r, s', rp') →
      ∀ st, r = .Ok st →
        responder.resolve.Server.negative MI s rp z responder.write.NOERROR = ok (.Ok (), s', rp') := by
  have hend : ∀ (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (i : Usize) r s' rp',
      s.records_len.val ≤ i.val →
      responder.resolve.Server.node_loop0 MI s rp z at_ qtype fresh added i = ok (r, s', rp') →
      ∀ st, r = .Ok st →
        responder.resolve.Server.negative MI s rp z responder.write.NOERROR = ok (.Ok (), s', rp') := by
    intro s rp i r s' rp' hi h st hst
    rw [responder.resolve.Server.node_loop0] at h
    simp only [lt_false hi, ↓reduceIte] at h
    split at h
    · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      simp only [uncurry_apply_pair] at h
      obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
      split at h
      · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        rw [branch_cont hcf] at h1
        exact h1
      · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨e, rfl⟩ := from_residual_err hr2
        cases hst
    · rename_i h0
      exact absurd hadd h0
  intro k
  induction k with
  | zero =>
    intro s rp i r s' rp' hn _ _ _ h
    exact hend s rp i r s' rp' (by omega) h
  | succ k ih =>
    intro s rp i r s' rp' hn hg hm hno h
    by_cases hlt : i < s.records_len
    swap
    · exact hend s rp i r s' rp' (by simp only [UScalar.lt_equiv, not_lt] at hlt; omega) h
    have hi : i.val < s.records_len.val := by simpa using hlt
    obtain ⟨hil, y, hrec, hrow⟩ := row_view MI hlaw (hg.toW MI none) i hi
    obtain ⟨sb, hsb, hsbv⟩ := DnsResponderNames.selects_rfc qtype ((recordRows MI s)[i.val]'hil).kind
    rw [responder.resolve.Server.node_loop0] at h
    simp only [hlt, ↓reduceIte, hrec, bind_ok, hsb] at h
    have hskip : ∀ i1 : Usize, i1.val = i.val + 1 →
        responder.resolve.Server.node_loop0 MI s rp z at_ qtype fresh added i1 = ok (r, s', rp') →
        ∀ st, r = .Ok st →
          responder.resolve.Server.negative MI s rp z responder.write.NOERROR = ok (.Ok (), s', rp') :=
      fun i1 hi1 h' => ih s rp i1 r s' rp' (by omega) hg hm
        (fun j hj hij => hno j hj (by omega)) h'
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨hcz, hcb⟩ := hc
      have hsel := hsbv.mp hcb
      obtain ⟨oc, hoc, hov⟩ := octets_ok MI hlaw s
      obtain ⟨o1, ho1, h⟩ := bind_eq_ok h
      rw [hoc, ok.injEq] at ho1; subst ho1
      obtain ⟨st, hst, h⟩ := bind_eq_ok h
      obtain ⟨rest, hrest⟩ := drop_of_at (hm st hst)
      obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
      obtain ⟨c, hcb1, hcv⟩ := DnsEngineNames.zones_same_name_rfc oc st _ at_ y.name m _ _ hrow.owner.1 hmv
        (drop_of_nameAt oc hov hrow.owner) hrest
      rw [hcb1, ok.injEq] at hb1; subst hb1
      split at h
      · rename_i hb1
        exact absurd (hcv.mp hb1) (hno i.val hil le_rfl y hrow.rr hcz hsel)
      · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
        exact hskip i1 (add_one_val hi1) h
    · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
      exact hskip i1 (add_one_val hi1) h

/-- `node` for a DS query where no DS row of the zone is owned by the name,
completing the answer: NODATA from `negative`. -/
theorem node_nodata (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} (hg : DnsResponderStore.StoreGood MI config s)
    {rp : responder.write.Reply} (z at_ len : Usize) (m : Dns.Name) (hmv : m.Valid)
    (hm : StagedName MI s rp at_ m) (hqd : rp.qtype = responder.store.DS)
    (hno : ∀ j (hj : j < (recordRows MI s).length) y,
      rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y → ((recordRows MI s)[j]'hj).zone = z →
      y.type.val = 43 → ¬ Dns.Name.Equiv y.name m) {s' rp'}
    (h : responder.resolve.Server.node MI s rp z at_ len = ok (.Ok .Done, s', rp')) :
    responder.resolve.Server.negative MI s rp z responder.write.NOERROR = ok (.Ok (), s', rp') := by
  unfold responder.resolve.Server.node at h
  obtain ⟨bb, hbb, h⟩ := bind_eq_ok h
  -- DS is not a TYPE that may be beside a CNAME
  have hnb : ¬ Beside rp.qtype.val := by rw [hqd, DS_val]; unfold Beside; decide
  have hbf : bb = false := by
    unfold responder.resolve.Server.beside_answers at hbb
    rw [beside_cname_eq] at hbb
    simp only [bind_ok, decide_eq_true_eq, hnb, ↓reduceIte, ok.injEq] at hbb
    exact hbb.symm
  split at h
  · obtain ⟨st, hst, h⟩ := bind_eq_ok h
    obtain ⟨o, ho, h⟩ := bind_eq_ok h
    cases o with
    | none =>
      refine node_loop0_skip MI hlaw z at_ rp.qtype m hmv _ _ rfl _ s rp 0#usize _ s' rp' le_rfl hg hm ?_ h _ rfl
      intro j hj _ y hy hjz hs
      refine hno j hj y hy hjz ?_
      rw [type_val hy]
      rw [hqd, DS_val] at hs
      simp only [Dns.QuestionSelectsType, Dns.RRType.any, Dns.RRType.mailb, Dns.RRType.maila] at hs
      omega
    | some c =>
      obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      simp only [uncurry_apply_pair] at h
      obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
      split at h
      · obtain ⟨row, -, h⟩ := bind_eq_ok h
        rw [ok.injEq, Prod.mk.injEq] at h
        cases h.1
      · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
        rw [ok.injEq, Prod.mk.injEq] at h
        obtain ⟨e, he⟩ := from_residual_err hr2
        rw [he] at h
        cases h.1
  · rename_i hc
    exfalso
    apply hc
    rw [hqd, hbf]
    simp [kind_eq_iff, DS_val, CNAME_val, DnsResponderLookupNegative.ANY_val]

end Store


end DnsResponderLookupChain
