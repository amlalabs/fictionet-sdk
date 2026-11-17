import DnsEngineSpec

namespace DnsEngine.Semantics

open Dns (Name RR Message)

def protocolZone (z : Zone) : Dns.Zone := ⟨z.origin, z.cuts⟩

theorem below_iff (n parent : Name) : below n parent = true ↔ Dns.Name.AtOrBelow n parent := by
  simp only [below, Bool.and_eq_true, decide_eq_true_eq, sameName, beq_iff_eq]
  constructor
  · rintro ⟨_, he⟩
    apply List.suffix_iff_eq_drop.mpr
    simpa [Dns.Name.canon, List.map_drop] using he.symm
  · intro h
    refine ⟨?_, ?_⟩
    · simpa [Dns.Name.canon] using h.length_le
    · have he := List.suffix_iff_eq_drop.mp h
      simpa [Dns.Name.canon, List.map_drop] using he.symm

theorem sameName_iff (a b : Name) : sameName a b = true ↔ Dns.Name.Equiv a b := by
  simp [sameName, Dns.Name.Equiv]

theorem below_refl (n : Name) : below n n = true :=
  (below_iff _ _).mpr (List.suffix_refl _)

theorem below_trans {a b c : Name} (hab : below a b = true) (hbc : below b c = true) :
    below a c = true :=
  (below_iff _ _).mpr (((below_iff _ _).mp hbc).trans ((below_iff _ _).mp hab))

theorem outerCut_mem {cuts : List Name} {candidate n : Name}
    (h : n ∈ outerCut cuts candidate) : n ∈ cuts ∨ n = candidate := by
  unfold outerCut at h
  split at h
  · exact Or.inl h
  · rcases List.mem_append.mp h with h | h
    · exact Or.inl (List.mem_filter.mp h).1
    · exact Or.inr (List.mem_singleton.mp h)

theorem outerCut_pairwise {cuts : List Name} (candidate : Name)
    (hp : cuts.Pairwise fun a b => ¬ Dns.Name.AtOrBelow a b ∧ ¬ Dns.Name.AtOrBelow b a) :
    (outerCut cuts candidate).Pairwise fun a b =>
      ¬ Dns.Name.AtOrBelow a b ∧ ¬ Dns.Name.AtOrBelow b a := by
  unfold outerCut
  split
  · exact hp
  · rename_i hn
    apply List.pairwise_append.mpr
    refine ⟨hp.filter _, by simp, ?_⟩
    intro a ha b hb
    rw [List.mem_singleton] at hb
    subst b
    obtain ⟨ha, hnot⟩ := List.mem_filter.mp ha
    refine ⟨?_, ?_⟩
    · simpa [← below_iff] using hnot
    · intro hba
      apply hn
      exact List.any_eq_true.mpr ⟨a, ha, (below_iff _ _).mpr hba⟩

theorem outerCut_covers {cuts : List Name} (candidate : Name) {n : Name}
    (hn : n ∈ cuts ∨ n = candidate) :
    ∃ cut ∈ outerCut cuts candidate, below n cut = true := by
  unfold outerCut
  split
  · rename_i hsome
    rcases hn with hn | rfl
    · exact ⟨n, hn, below_refl _⟩
    · exact List.any_eq_true.mp hsome
  · rcases hn with hn | rfl
    · cases hb : below n candidate with
      | false => exact ⟨n, List.mem_append_left _ (List.mem_filter.mpr ⟨hn, by simp [hb]⟩),
          below_refl _⟩
      | true => exact ⟨candidate, List.mem_append_right _ (by simp), hb⟩
    · exact ⟨n, List.mem_append_right _ (by simp), below_refl _⟩

theorem fold_cuts_cover (raw cuts : List Name) :
    ∀ n ∈ cuts ++ raw, ∃ cut ∈ raw.foldl outerCut cuts, below n cut = true := by
  induction raw generalizing cuts with
  | nil => intro n hn; exact ⟨n, by simpa using hn, below_refl _⟩
  | cons c raw ih =>
    intro n hn
    simp only [List.mem_append, List.mem_cons] at hn
    rcases hn with hn | rfl | hn
    · obtain ⟨mid, hm, hnm⟩ := outerCut_covers c (Or.inl hn)
      obtain ⟨final, hf, hmf⟩ := ih _ mid (List.mem_append_left _ hm)
      exact ⟨final, hf, below_trans hnm hmf⟩
    · obtain ⟨mid, hm, hnm⟩ := outerCut_covers n (Or.inr rfl)
      obtain ⟨final, hf, hmf⟩ := ih _ mid (List.mem_append_left _ hm)
      exact ⟨final, hf, below_trans hnm hmf⟩
    · exact ih _ n (List.mem_append_right _ hn)

theorem cuts_mem {z : Zone} {cut : Name} (hc : cut ∈ z.cuts) : cut ∈ z.delegations := by
  have hi : ∀ c ∈ z.cuts, c ∈ z.delegations := by
    unfold Zone.cuts
    apply List.foldlRecOn (motive := fun cuts : List Name => ∀ c ∈ cuts, c ∈ z.delegations)
    · intro c hc; cases hc
    · intro cuts ih candidate hc c hm
      rcases outerCut_mem hm with hm | rfl
      · exact ih c hm
      · exact hc
  exact hi cut hc

theorem cuts_pairwise (z : Zone) : z.cuts.Pairwise fun a b =>
    ¬ Dns.Name.AtOrBelow a b ∧ ¬ Dns.Name.AtOrBelow b a := by
  unfold Zone.cuts
  apply List.foldlRecOn
  · simp
  · intro cuts hp candidate _
    exact outerCut_pairwise candidate hp

theorem sameRR_refl (r : RR) : Dns.SameRR r r := by
  simp [Dns.SameRR, Dns.SameRRSet, Dns.Name.Equiv]

/-- Every zone admitted by the load contract has the protocol's zone
structure. Configured nested NS data is ignored below the outer cut. -/
theorem zone_structure {z : Zone} (hz : z.Valid) :
    Dns.ZoneStructure (protocolZone z) z.rclass z.records := by
  obtain ⟨ns, hns, hnsname, hnstype⟩ := hz.2.2.2.1
  obtain ⟨soa, hsoa, hsoaname, _⟩ := hz.2.2.2.2.1
  have hsoamem : soa ∈ z.records := by
    have : soa ∈ z.records.filter (fun r => r.type.val == 6) := by rw [hsoa]; simp
    exact (List.mem_filter.mp this).1
  have hsoatype : soa.type.val = 6 := by
    have : soa ∈ z.records.filter (fun r => r.type.val == 6) := by rw [hsoa]; simp
    simpa using (List.mem_filter.mp this).2
  refine ⟨hz.1, ⟨ns, hns, (sameName_iff _ _).mp hnsname,
      (hz.2.2.2.2.2.1 _ hns).2.2.1, hnstype⟩,
    ⟨soa, hsoamem, (sameName_iff _ _).mp hsoaname,
      (hz.2.2.2.2.2.1 _ hsoamem).2.2.1, hsoatype, ?_⟩,
    ?_, cuts_pairwise z, ?_, hz.2.2.2.2.2.2.2.2.2.1⟩
  · intro r hr _ _ ht
    have : r ∈ z.records.filter (fun r => r.type.val == 6) := by simp [hr, ht, Dns.RRType.soa]
    rw [hsoa, List.mem_singleton] at this
    subst r
    exact sameRR_refl _
  · intro c hc
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (cuts_mem hc)
    obtain ⟨hr, hb⟩ := List.mem_filter.mp hr
    have hh : (r.type.val == 2) = true ∧ (!sameName r.name z.origin) = true := by
      simpa only [Bool.and_eq_true] using hb
    obtain ⟨ht, hn⟩ := hh
    obtain ⟨hv, hbelow, hcls, _⟩ := hz.2.2.2.2.2.1 r hr
    refine ⟨hv, (below_iff _ _).mp hbelow, ?_, r, hr,
      (sameName_iff _ _).mp (by simp [sameName]), hcls, by simpa [Dns.RRType.ns] using ht⟩
    simpa [← sameName_iff, protocolZone] using hn
  · intro r hr _ ht _ hn
    have hd : r.name ∈ z.delegations := by
      apply List.mem_map.mpr
      refine ⟨r, List.mem_filter.mpr ⟨hr, ?_⟩, rfl⟩
      have hnot : sameName r.name z.origin = false := by
        simpa [sameName, Dns.Name.Equiv, protocolZone] using hn
      simp [ht, Dns.RRType.ns, hnot]
    obtain ⟨cut, hc, hbelow⟩ := fold_cuts_cover z.delegations [] r.name (by simpa using hd)
    exact ⟨cut, hc, (below_iff _ _).mp hbelow⟩

/-- A TYPE A record carrying NS data was admitted by the former load
contract. It can never be a source in a zone accepted by the fixed one. -/
theorem rdata_type_mismatch_rejected {z : Zone}
    (hr : (⟨[], 1, 1, 0, .ns []⟩ : RR) ∈ z.records) : ¬ z.Valid := by
  intro hz
  have hw := (hz.2.2.2.2.2.1 _ hr).2.2.2.2.2.2.2
  cases hw.2

theorem ordinary_ttl {z : Zone} (hz : z.Valid) {r : RR} (hr : r ∈ z.records) :
    Dns.ZoneResponseTtl (protocolZone z) z.records r r := by
  obtain ⟨_, hb, _, ht, _⟩ := hz.2.2.2.2.2.1 r hr
  have hlt : r.ttlRaw.val < 2 ^ 31 := by omega
  exact ⟨hr, (below_iff _ _).mp hb, by simpa using sameRR_refl r,
    by simp [Dns.RR.ttl, hlt], by simpa [Dns.maxTtl] using ht⟩

/-- Every source the engine's zone selectors can read obeys the protocol's
delegation rule, for arbitrary configured records and cuts. -/
theorem eligible_data (z : Zone) :
    Dns.ZoneCutDataIgnored (protocolZone z) z.records z.eligible := by
  refine ⟨fun _ h => (List.mem_filter.mp h).1, ?_⟩
  intro r hr
  simp only [Zone.eligible, List.mem_filter, hr, true_and]
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true,
    beq_iff_eq]
  simp only [protocolZone, Dns.CutDataUsable, Dns.RRType.ns, Dns.RRType.a, Dns.RRType.aaaa,
    ← sameName_iff, ← below_iff]
  simp only [and_assoc, or_assoc]
  constructor
  · rintro (h | ⟨⟨c, hc, hn⟩, ht⟩ | ⟨ht, ns, hns, ⟨c, hc, hn⟩, hcls, hd⟩)
    · exact Or.inl (by simpa [List.any_eq_false] using h)
    · exact Or.inr (Or.inl ⟨c, hc, hn, ht⟩)
    · apply Or.inr ∘ Or.inr
      cases hrd : ns.rdata <;> simp [hrd] at hd
      rename_i n
      exact ⟨ht, ns, hns, n, hrd, ⟨c, hc, hn⟩, hd, hcls⟩
  · rintro (h | (⟨c, hc, hn, ht⟩ | ⟨ht, ns, hns, n, hd, ⟨c, hc, hn⟩, hrn, hcls⟩))
    · exact Or.inl (by simpa [List.any_eq_false] using h)
    · exact Or.inr (Or.inl ⟨⟨c, hc, hn⟩, ht⟩)
    · exact Or.inr (Or.inr ⟨ht, ns, hns, ⟨c, hc, hn⟩, hcls, by simpa [hd] using hrn⟩)

/-- Owner synthesis in the exact node expression used by `answerIn`
preserves every configured source TTL, including wildcard answers. -/
theorem node_ttl {z : Zone} (hz : z.Valid) (src owner : Name) (cls : Fin (2^16))
    {sent : RR} (hs : sent ∈ (atName z.eligible src cls).map fun r => { r with name := owner }) :
    ∃ source ∈ z.records, Dns.ZoneResponseTtl (protocolZone z) z.records source sent := by
  obtain ⟨source, hm, rfl⟩ := List.mem_map.mp hs
  have hr := (List.mem_filter.mp (List.mem_filter.mp hm).1).1
  obtain ⟨_, hb, _, ht, _⟩ := hz.2.2.2.2.2.1 source hr
  have hlt : source.ttlRaw.val < 2 ^ 31 := by omega
  exact ⟨source, hr, hr, (below_iff _ _).mp hb, sameRR_refl _,
    by simp [Dns.RR.ttl, hlt], by simpa [Dns.maxTtl] using ht⟩

theorem negative_ttl {z : Zone} (hz : z.Valid) {source : RR}
    (hr : source ∈ z.records) (ht : source.type.val = 6) :
    ∃ mn rn serial refresh retry expire minimum,
      source.rdata = .soa mn rn serial refresh retry expire minimum ∧
      ∃ sent ∈ negativeSoa z, Dns.SameRR source sent ∧
        sent.ttlRaw.val = min source.ttl minimum.val := by
  obtain ⟨s, hs, _, mn, rn, serial, refresh, retry, expire, minimum, hd, _⟩ := hz.2.2.2.2.1
  have hmem : source ∈ z.records.filter (fun r => r.type.val == 6) := by
    simp [hr, ht]
  rw [hs, List.mem_singleton] at hmem
  subst source
  have hb := (hz.2.2.2.2.2.1 s hr).2.2.2.1
  have hlt : s.ttlRaw.val < 2 ^ 31 := by omega
  refine ⟨mn, rn, serial, refresh, retry, expire, minimum, hd,
    { s with ttlRaw := ⟨min s.ttlRaw.val minimum.val,
      Nat.lt_of_le_of_lt (Nat.min_le_left _ _) s.ttlRaw.isLt⟩ }, ?_, ?_, ?_⟩
  · simp [negativeSoa, hs, hd]
  · simp [Dns.SameRR, Dns.SameRRSet, Dns.Name.Equiv, Dns.RR.covered]
  · simp [Dns.RR.ttl, hlt]

/-- The engine's actual negative-SOA operation supplies the protocol's
negative TTL contract, for every admitted zone, message and question. -/
theorem negative_contract {z : Zone} (hz : z.Valid) (q full : Message)
    (ha : full.authority = negativeSoa z) :
    Dns.NegativeSoaTtl (protocolZone z) z.records q full := by
  intro source hr ht _ _ _
  obtain ⟨mn, rn, serial, refresh, retry, expire, minimum, hd, sent, hs, hsame, httl⟩ :=
    negative_ttl hz hr ht
  exact ⟨mn, rn, serial, refresh, retry, expire, minimum, hd, sent,
    ha ▸ hs, hsame, httl⟩

theorem bestZone_selected {zs : List Zone} {n : Name} {cls : Fin (2^16)} {z : Zone}
    (h : bestZone zs n cls = some z) : z ∈ zs ∧ z.rclass = cls ∧ below n z.origin = true := by
  unfold bestZone at h
  have hi : ∀ z, (zs.filter fun z => z.rclass == cls && below n z.origin).foldl
      (fun acc z => match acc with
        | none => some z
        | some old => if old.origin.length < z.origin.length then some z else acc)
      none = some z → z ∈ zs.filter (fun z => z.rclass == cls && below n z.origin) := by
    apply List.foldlRecOn (motive := fun acc : Option Zone =>
      ∀ z, acc = some z → z ∈ zs.filter (fun z => z.rclass == cls && below n z.origin))
    · intro z hz; cases hz
    · intro acc ih z hz result he
      cases acc with
      | none => cases he; exact hz
      | some old =>
        simp only at he
        split at he
        · cases he; exact hz
        · exact ih result he
  obtain ⟨hm, hb⟩ := List.mem_filter.mp (hi z h)
  exact ⟨hm, by simpa only [Bool.and_eq_true, beq_iff_eq] using hb⟩

theorem bestZone_mem {zs : List Zone} {n : Name} {cls : Fin (2^16)} {z : Zone}
    (h : bestZone zs n cls = some z) : z ∈ zs := (bestZone_selected h).1

theorem fold_cut_none (cuts : List Name) (acc : Option Name) :
    cuts.foldl (fun best c => match best with
      | none => some c
      | some b => if c.length < b.length then some c else best) acc = none ↔
      cuts = [] ∧ acc = none := by
  induction cuts generalizing acc with
  | nil => simp
  | cons cut cuts ih =>
    simp only [List.foldl_cons, ih, List.cons_ne_nil, false_and, iff_false, not_and]
    intro _
    cases acc with
    | none => simp
    | some a => simp only; split <;> simp

theorem cutFor_none_iff (z : Zone) (n : Name) :
    z.cutFor n = none ↔ ∀ cut ∈ z.cuts, ¬ Dns.Name.AtOrBelow n cut := by
  unfold Zone.cutFor
  change ((z.cuts.filter (below n)).foldl
    (fun best c => match best with
      | none => some c
      | some b => if c.length < b.length then some c else best) none = none) ↔ _
  rw [fold_cut_none]
  simp [List.filter_eq_nil_iff, ← below_iff]

/-- Any authoritative result originates in the selected zone above its
delegations, for every query and every work budget. -/
theorem answerIn_aa_origin {zs : List Zone} (qt : Nat) (cls : Fin (2^16))
    (fuel : Nat) (n : Name) (seen : List Name)
    (ha : (answerIn zs qt cls fuel n seen none).aa = true) :
    ∃ z ∈ zs, z.rclass = cls ∧ (protocolZone z).Contains n := by
  cases fuel with
  | zero => cases ha
  | succ fuel =>
    simp only [answerIn] at ha
    cases hb : bestZone zs n cls with
    | none => simp [hb] at ha
    | some z =>
      obtain ⟨hm, hcls, hbelow⟩ := bestZone_selected hb
      cases hc : z.cutFor n with
      | some cut => simp [hb, hc] at ha
      | none => exact ⟨z, hm, hcls, (below_iff _ _).mp hbelow, (cutFor_none_iff _ _).mp hc⟩

theorem cnameTarget_typed {rs : List RR} {target : Name} (h : cnameTarget rs = some target) :
    ∃ r ∈ rs, r.type.val = 5 := by
  obtain ⟨r, hr, ht⟩ := List.exists_of_findSome?_eq_some h
  cases hd : r.rdata <;> simp [hd] at ht
  exact ⟨r, hr, ht.1⟩

/-- Whenever the authority selector has a first answer, it belongs to the
original owner and class. CNAME following cannot change that first owner. -/
theorem answerIn_first_owner {zs : List Zone} (qt : Nat) (cls : Fin (2^16))
    (fuel : Nat) (n : Name) (seen : List Name) (first : Option Bool) {r : RR}
    (hr : (answerIn zs qt cls fuel n seen first).answer.head? = some r) :
    r.name = n ∧ r.rclass = cls := by
  cases fuel with
  | zero => cases hr
  | succ fuel =>
    simp only [answerIn] at hr
    cases hb : bestZone zs n cls with
    | none => simp [hb] at hr
    | some z =>
      simp only [hb] at hr
      cases hc : z.cutFor n with
      | some cut => simp [hc] at hr
      | none =>
        simp only [hc] at hr
        cases hs : z.source n with
        | none => simp [hs] at hr
        | some src =>
          simp only [hs] at hr
          have nodemem {r : RR}
              (hm : r ∈ (atName z.eligible src cls).map fun r => { r with name := n }) :
              r.name = n ∧ r.rclass = cls := by
            obtain ⟨source, hsource, rfl⟩ := List.mem_map.mp hm
            have hc : sameName source.name src = true ∧ source.rclass = cls := by
              simpa only [Bool.and_eq_true, beq_iff_eq] using (List.mem_filter.mp hsource).2
            exact ⟨rfl, hc.2⟩
          split at hr
          · rename_i target htarget
            split at hr
            · exact nodemem (List.mem_filter.mp (List.mem_of_head? hr)).1
            · split at hr
              · cases hr
              · have hnonempty : ((atName z.eligible src cls).map
                      (fun r => { r with name := n })).filter (fun r => r.type.val == 5) ≠ [] := by
                  obtain ⟨r, hm, ht⟩ := cnameTarget_typed htarget
                  intro he
                  have hm' : r ∈ ((atName z.eligible src cls).map
                      (fun r => { r with name := n })).filter (fun r => r.type.val == 5) := by
                    exact List.mem_filter.mpr ⟨hm, by simpa using ht⟩
                  rw [he] at hm'
                  cases hm'
                cases hl : ((atName z.eligible src cls).map
                    (fun r => { r with name := n })).filter (fun r => r.type.val == 5) with
                | nil => exact (hnonempty hl).elim
                | cons head tail =>
                  rw [hl] at hr
                  simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hr
                  subst r
                  exact nodemem (List.mem_filter.mp (by rw [hl]; simp)).1
          · exact nodemem (List.mem_filter.mp (List.mem_of_head? hr)).1

def AnswerTtls (zs : List Zone) (rs : List RR) : Prop :=
  ∀ sent ∈ rs, ∃ z ∈ zs, ∃ source ∈ z.records,
    Dns.ZoneResponseTtl (protocolZone z) z.records source sent

theorem answerIn_all {zs : List Zone} (P : RR → Prop) (qt : Nat) (cls : Fin (2^16))
    (hnode : ∀ z ∈ zs, ∀ src owner r,
      r ∈ (atName z.eligible src cls).map (fun r => { r with name := owner }) → P r) :
    ∀ fuel n seen first sent, sent ∈ (answerIn zs qt cls fuel n seen first).answer → P sent := by
  intro fuel
  induction fuel with
  | zero => intro n seen first sent hs; cases hs
  | succ fuel ih =>
    intro n seen first sent hs
    simp only [answerIn] at hs
    cases hb : bestZone zs n cls with
    | none => simp [hb] at hs
    | some z =>
      have hzm := bestZone_mem hb
      simp only [hb] at hs
      split at hs
      · cases hs
      · split at hs
        · cases hs
        · rename_i src hsrc
          split at hs
          · split at hs
            · exact hnode z hzm src n sent (List.mem_filter.mp hs).1
            · split at hs
              · cases hs
              · rcases List.mem_append.mp hs with hs | hs
                · exact hnode z hzm src n sent (List.mem_filter.mp hs).1
                · exact ih _ _ _ sent hs
          · exact hnode z hzm src n sent (List.mem_filter.mp hs).1

/-- All answer records emitted by the actual recursive authority selector
retain their configured TTL. This includes wildcard owner substitution and
every traversed CNAME, for every admitted zone list and work budget. -/
theorem answerIn_ttls {zs : List Zone} (hz : ZonesValid zs) (qt : Nat) (cls : Fin (2^16)) :
    ∀ fuel n seen first, AnswerTtls zs (answerIn zs qt cls fuel n seen first).answer := by
  apply answerIn_all
  intro z hzm src owner r hr
  exact ⟨z, hzm, node_ttl (hz.1 z hzm) src owner cls hr⟩

theorem answerIn_classes {zs : List Zone} (qt : Nat) (cls : Fin (2^16)) :
    ∀ fuel n seen first r, r ∈ (answerIn zs qt cls fuel n seen first).answer → r.rclass = cls := by
  apply answerIn_all
  intro z _ src owner r hr
  obtain ⟨source, hm, rfl⟩ := List.mem_map.mp hr
  have hc : sameName source.name src = true ∧ source.rclass = cls := by
    simpa only [Bool.and_eq_true, beq_iff_eq] using (List.mem_filter.mp hm).2
  exact hc.2

theorem mem_distinct {rs : List RR} {r : RR} (hr : r ∈ distinct rs) : r ∈ rs := by
  have hi : ∀ r ∈ distinct rs, r ∈ rs := by
    unfold distinct
    apply List.foldlRecOn (motive := fun out : List RR => ∀ r ∈ out, r ∈ rs)
    · intro r hr; cases hr
    · intro out ih a ha r hr
      split at hr
      · exact ih r hr
      · rcases List.mem_append.mp hr with hr | hr
        · exact ih r hr
        · exact List.mem_singleton.mp hr ▸ ha
  exact hi r hr

theorem distinct_head (rs : List RR) : (distinct rs).head? = rs.head? := by
  cases rs with
  | nil => rfl
  | cons first rest =>
    change (rest.foldl (fun out r => if out.any (sameRecord r) then out else out ++ [r])
      [first]).head? = some first
    apply List.foldlRecOn (motive := fun out : List RR => out.head? = some first)
    · rfl
    · intro out ih r _
      split
      · exact ih
      · simp [List.head?_append, ih]

/-- Both ordinary-class and QCLASS ANY selection retain source TTLs;
duplicate suppression never creates a record or replaces its TTL. -/
theorem authorityPlan_ttls {zs : List Zone} (hz : ZonesValid zs) (fuel : Nat)
    (q : Dns.Question) : AnswerTtls zs (authorityPlan zs fuel q).answer := by
  unfold authorityPlan
  split
  · intro r hr
    obtain ⟨plan, hp, hr⟩ := List.mem_flatMap.mp (mem_distinct hr)
    obtain ⟨cls, _, rfl⟩ := List.mem_map.mp hp
    exact answerIn_ttls hz _ _ _ _ _ _ r hr
  · exact answerIn_ttls hz _ _ _ _ _ _

/-- The messages queued by `serverOutput` preserve the TTL provenance of
every authority-plan answer; all records are ordinary TTL sources. -/
theorem response_answer_ttls {zs : List Zone} (hz : ZonesValid zs) (cfg : Config)
    (q : Message) (qn : Dns.Question) :
    AnswerTtls zs (responseMessage cfg q (authorityPlan zs cfg.workLimit qn)).answer := by
  intro r hr
  exact authorityPlan_ttls hz _ _ r (mem_distinct hr)

/-- All authoritative responses produced by the real selector speak only
for a served zone in the requested class. CNAME targets do not acquire the
authority of the initial owner, and QCLASS ANY never sets AA. -/
theorem response_authority_aa (zs : List Zone) (cfg : Config) (q : Message)
    (qn : Dns.Question) (hq : q.question = [qn]) :
    Dns.AaOnlyForServedZones (zs.map fun z => (protocolZone z, z.rclass))
      (responseMessage cfg q (authorityPlan zs cfg.workLimit qn)) := by
  intro haa
  change (authorityPlan zs cfg.workLimit qn).aa = true at haa
  by_cases h255 : qn.qclass.val = 255
  · simp [authorityPlan, h255] at haa
  · simp only [authorityPlan, h255, ↓reduceIte] at haa
    obtain ⟨z, hzm, hcls, hn⟩ := answerIn_aa_origin _ _ _ _ _ haa
    have hzmem : (protocolZone z, z.rclass) ∈ zs.map (fun z => (protocolZone z, z.rclass)) :=
      List.mem_map.mpr ⟨z, hzm, rfl⟩
    have hqs : (responseMessage cfg q (authorityPlan zs cfg.workLimit qn)).question = [qn] := by
      simp [responseMessage, hq]
    refine ⟨?_, ?_⟩
    · intro q' hq'
      rw [hqs, List.mem_singleton] at hq'
      subst q'
      exact ⟨(protocolZone z, z.rclass), hzmem, hn, Or.inl hcls.symm⟩
    · intro a ha hcovers
      have hm : a ∈ (answerIn zs qn.qtype.val qn.qclass cfg.workLimit qn.qname [] none).answer := by
        change a ∈ distinct (authorityPlan zs cfg.workLimit qn).answer at ha
        simpa only [authorityPlan, h255, ↓reduceIte] using mem_distinct ha
      have haClass := answerIn_classes _ _ _ _ _ _ a hm
      have hname : Dns.Name.Equiv a.name qn.qname := by
        rcases hcovers.2.2 with ⟨q', hq', hname⟩ | ⟨first, hhead, hname⟩
        · rw [hqs, List.mem_singleton] at hq'
          subst q'
          exact hname
        · change (distinct (authorityPlan zs cfg.workLimit qn).answer).head? = some first at hhead
          rw [distinct_head] at hhead
          simp only [authorityPlan, h255, ↓reduceIte] at hhead
          rw [(answerIn_first_owner _ _ _ _ _ _ hhead).1] at hname
          exact hname
      have hcontains : (protocolZone z).Contains a.name := by
        change Dns.Name.canon a.name = Dns.Name.canon qn.qname at hname
        constructor
        · unfold Dns.Name.AtOrBelow
          rw [hname]
          exact hn.1
        · intro cut hc hbelow
          apply hn.2 cut hc
          unfold Dns.Name.AtOrBelow at hbelow ⊢
          rwa [← hname]
      exact ⟨(protocolZone z, z.rclass), hzmem, hcontains, haClass.trans hcls.symm⟩

theorem distinct_negativeSoa {z : Zone} (hz : z.Valid) :
    distinct (negativeSoa z) = negativeSoa z := by
  obtain ⟨soa, hs, _, mn, rn, serial, refresh, retry, expire, minimum, hd, _⟩ := hz.2.2.2.2.1
  simp [negativeSoa, hs, hd, distinct]

theorem negative_response_contract {z : Zone} (hz : z.Valid) (cfg : Config)
    (q : Message) (p : AnswerPlan) (ha : p.authority = negativeSoa z) :
    Dns.NegativeSoaTtl (protocolZone z) z.records q (responseMessage cfg q p) := by
  apply negative_contract hz
  change distinct p.authority = negativeSoa z
  rw [ha, distinct_negativeSoa hz]

def FixedAuthorityOrigin (zs : List Zone) (p : AnswerPlan) : Prop :=
  AnswerTtls zs p.authority ∨
    ∃ z ∈ zs, p.authority = negativeSoa z ∧
      ∀ cfg q, Dns.NegativeSoaTtl (protocolZone z) z.records q (responseMessage cfg q p)

/-- The authority selector itself supplies the negative TTL evidence.
Every recursive result has either ordinary referral TTLs or the actual
terminal zone's negative SOA, whose response satisfies `NegativeSoaTtl`.
No equality describing the output is assumed by the caller. -/
theorem answerIn_authority_shape {zs : List Zone} (hz : ZonesValid zs)
    (qt : Nat) (cls : Fin (2^16)) :
    ∀ fuel n seen first, FixedAuthorityOrigin zs (answerIn zs qt cls fuel n seen first) := by
  intro fuel
  induction fuel with
  | zero => intro n seen first; exact Or.inl (by intro r hr; cases hr)
  | succ fuel ih =>
    intro n seen first
    simp only [answerIn]
    cases hb : bestZone zs n cls with
    | none => exact Or.inl (by intro r hr; cases hr)
    | some z =>
      have hzm := bestZone_mem hb
      have hzv := hz.1 z hzm
      have neg (p : AnswerPlan) (ha : p.authority = negativeSoa z) : FixedAuthorityOrigin zs p :=
        Or.inr ⟨z, hzm, ha, fun cfg q => negative_response_contract hzv cfg q p ha⟩
      simp only
      cases hc : z.cutFor n with
      | some cut =>
        simp only
        apply Or.inl
        intro r hr
        have hm := (List.mem_filter.mp (List.mem_filter.mp (List.mem_filter.mp hr).1).1).1
        exact ⟨z, hzm, r, hm, ordinary_ttl hzv hm⟩
      | none =>
        simp only
        cases hs : z.source n with
        | none => simp only; exact neg _ rfl
        | some src =>
          simp only
          split
          · split
            · exact Or.inl (by intro r hr; cases hr)
            · split
              · exact Or.inl (by intro r hr; cases hr)
              · rcases ih _ _ _ with ho | ⟨terminal, hterminal, ha, _⟩
                · exact Or.inl ho
                · exact Or.inr ⟨terminal, hterminal, ha,
                    fun cfg q => negative_response_contract (hz.1 _ hterminal) cfg q _ ha⟩
          · by_cases he : ((atName z.eligible src cls).map fun r => { r with name := n }).filter
                (fun r => decide (Dns.QuestionSelectsType qt r.type.val)) = []
            · apply neg
              simp [he]
            · apply Or.inl
              intro r hr
              have hempty : (((atName z.eligible src cls).map fun r => { r with name := n }).filter
                (fun r => decide (Dns.QuestionSelectsType qt r.type.val))).isEmpty = false := by
                simpa using he
              simp [hempty] at hr

theorem negativeSoa_type {z : Zone} {r : RR} (hr : r ∈ negativeSoa z) : r.type.val = 6 := by
  obtain ⟨source, hs, rfl⟩ := List.mem_map.mp hr
  have ht : source.type.val = 6 := by simpa using (List.mem_filter.mp hs).2
  split <;> exact ht

def NegativeTtlFrom (z : Zone) (sent : RR) : Prop :=
  ∃ source ∈ z.records, source.type.val = 6 ∧
    ∃ mn rn serial refresh retry expire minimum,
      source.rdata = .soa mn rn serial refresh retry expire minimum ∧
      Dns.SameRR source sent ∧ sent.ttlRaw.val = min source.ttl minimum.val

def AuthorityOrigin (zs : List Zone) (p : AnswerPlan) : Prop :=
  ∀ sent ∈ p.authority, ∃ z ∈ zs,
    (∃ source ∈ z.records, Dns.ZoneResponseTtl (protocolZone z) z.records source sent) ∨
      NegativeTtlFrom z sent

theorem negativeSoa_origin {z : Zone} (hz : z.Valid) {sent : RR}
    (hm : sent ∈ negativeSoa z) : NegativeTtlFrom z sent := by
  obtain ⟨source, hs, rfl⟩ := List.mem_map.mp hm
  have hmem := (List.mem_filter.mp hs).1
  have ht : source.type.val = 6 := by simpa using (List.mem_filter.mp hs).2
  obtain ⟨soa, hsoa, _, mn, rn, serial, refresh, retry, expire, minimum, hd, _⟩ := hz.2.2.2.2.1
  rw [hsoa, List.mem_singleton] at hs
  subst source
  have hb := (hz.2.2.2.2.2.1 soa hmem).2.2.2.1
  have hlt : soa.ttlRaw.val < 2^31 := by omega
  refine ⟨soa, hmem, ht, mn, rn, serial, refresh, retry, expire, minimum, hd, ?_⟩
  simp only [hd]
  exact ⟨by simp [Dns.SameRR, Dns.SameRRSet, Dns.Name.Equiv, Dns.RR.covered, hd, ht],
    by simp [Dns.RR.ttl, hlt]⟩

theorem answerIn_authority_origins {zs : List Zone} (hz : ZonesValid zs)
    (qt : Nat) (cls : Fin (2^16)) (fuel : Nat) (n : Name)
    (seen : List Name) (first : Option Bool) :
    AuthorityOrigin zs (answerIn zs qt cls fuel n seen first) := by
  intro sent hm
  rcases answerIn_authority_shape hz qt cls fuel n seen first with ordinary | ⟨z, hzm, ha, _⟩
  · obtain ⟨z, hzm, source, hs, ht⟩ := ordinary sent hm
    exact ⟨z, hzm, Or.inl ⟨source, hs, ht⟩⟩
  · exact ⟨z, hzm, Or.inr (negativeSoa_origin (hz.1 z hzm) (ha ▸ hm))⟩

/-- Class aggregation retains each selected referral or negative SOA,
including negative records from more than one class. -/
theorem authorityPlan_origins {zs : List Zone} (hz : ZonesValid zs) (fuel : Nat)
    (q : Dns.Question) : AuthorityOrigin zs (authorityPlan zs fuel q) := by
  unfold authorityPlan
  split
  · intro r hr
    obtain ⟨plan, hp, hr⟩ := List.mem_flatMap.mp (mem_distinct hr)
    obtain ⟨cls, _, rfl⟩ := List.mem_map.mp hp
    exact answerIn_authority_origins hz _ _ _ _ _ _ r hr
  · exact answerIn_authority_origins hz _ _ _ _ _ _

/-- These contracts are about the engine's actual zone operations, for
every admitted zone list and every question, rather than selected example
messages. Wire encoding and full answer semantics remain separate duties. -/
theorem protocol_authority_operations {zs : List Zone} (hz : ZonesValid zs) :
    (∀ z ∈ zs, Dns.ZoneStructure (protocolZone z) z.rclass z.records ∧
      Dns.ZoneCutDataIgnored (protocolZone z) z.records z.eligible) ∧
    (∀ cfg q qn, AnswerTtls zs
      (responseMessage cfg q (authorityPlan zs cfg.workLimit qn)).answer) ∧
    (∀ fuel qn, AuthorityOrigin zs (authorityPlan zs fuel qn)) :=
  ⟨fun z hzmem => ⟨zone_structure (hz.1 z hzmem), eligible_data z⟩,
    fun cfg q qn => response_answer_ttls hz cfg q qn, authorityPlan_origins hz⟩

namespace Examples

def apex : Name := [[101]]
def primary : Name := [[110], [101]]
def aliasName : Name := [[97], [101]]
def soa : RR := ⟨apex, 6, 1, 60, .soa primary primary 1 60 30 600 30⟩
def ns : RR := ⟨apex, 2, 1, 60, .ns primary⟩
def address : RR := ⟨primary, 1, 1, 60, .a 1⟩
def cname : RR := ⟨aliasName, 5, 1, 60, .cname primary⟩
def signature : RR := ⟨aliasName, 24, 1, 60, .fields (List.replicate 18 0) [primary] [1]⟩
def cnameZone : Zone := ⟨apex, 1, primary, [soa, ns, address, cname, signature]⟩

theorem cname_zone_valid : cnameZone.Valid := by
  letI (n : Name) : Decidable (Dns.Name.Valid n) := by
    unfold Dns.Name.Valid Dns.Label.Valid; infer_instance
  refine ⟨by decide, by decide, by decide, ⟨ns, by decide, by decide, by decide⟩,
    ⟨soa, by decide, by decide, primary, primary, 1, 60, 30, 600, 30, rfl, by decide⟩,
    ?_, by decide, by decide, ?_, ?_, by decide⟩
  · intro r hr
    simp only [cnameZone, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by decide, by decide, rfl, by decide, by decide, by decide,
        (fun h _ => absurd h (by decide)), by decide +kernel⟩
  · intro r hr ht s hs
    simp only [cnameZone, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> try exact absurd ht (by decide)
    have hat : atName cnameZone.records cname.name cnameZone.rclass = [cname, signature] := by decide
    rw [hat] at hs
    have hs' : s = cname ∨ s = signature := by simpa using hs
    rcases hs' with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · intro r hr ht
    simp only [cnameZone, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact absurd ht (by decide)

def signatureQuery : Message :=
  ⟨⟨1, false, 0, false, false, false, false, 0, 0⟩, [⟨aliasName, 24, 1⟩], [], [], []⟩

def config : Config :=
  { listeners := [⟨[127, 0, 0, 1], 53⟩], sources := [⟨[127, 0, 0, 1], 53000⟩],
    unicastAddresses := [[127, 0, 0, 1]] }

def signatureResponse : Message :=
  responseMessage config signatureQuery (authorityPlan [cnameZone] 5 ⟨aliasName, 24, 1⟩)

/-- RFC 1034 section 4.3.2 step 3a follows the alias. Requiring a direct
SIG answer as well contradicts the mandated search restart, even on this
admitted zone containing the allowed CNAME and SIG combination. -/
theorem old_direct_cname_conflict :
    ¬ (∀ a ∈ cnameZone.records, a.rclass = 1 → Dns.Name.Equiv a.name aliasName →
      Dns.QuestionSelectsType 24 a.type.val →
        ∃ x ∈ signatureResponse.answer, Dns.SameRR x a) := by
  intro h
  obtain ⟨x, hx, hsame⟩ := h signature (by decide) rfl rfl (by decide)
  have ha : signatureResponse.answer = [cname] := by decide +kernel
  rw [ha, List.mem_singleton] at hx
  subst x
  have ht := congrArg Fin.val hsame.1.2.2.1
  change 5 = 24 at ht
  omega

def anyQuestion : Dns.Question := ⟨primary, 1, 255⟩

/-- The old authoritative-answer requirement included QCLASS ANY, while
RFC 1035 section 7.1 forbids treating such an answer as authoritative. -/
theorem old_any_authority_conflict :
    (protocolZone cnameZone).Contains primary ∧
    (authorityPlan [cnameZone] 5 anyQuestion).rcode = 0 ∧
    (authorityPlan [cnameZone] 5 anyQuestion).aa = false := by
  refine ⟨⟨?_, ?_⟩, by decide +kernel, by decide +kernel⟩
  · unfold Dns.Name.AtOrBelow
    decide
  · intro c hc
    have he : cnameZone.cuts = [] := by decide
    change c ∈ cnameZone.cuts at hc
    rw [he] at hc
    cases hc

def wildcard : RR := ⟨[[42], [101]], 1, 1, 7, .a 2⟩
def wildcardZone : Zone := ⟨apex, 1, primary, [soa, ns, address, wildcard]⟩

theorem wildcard_zone_valid : wildcardZone.Valid := by
  letI (n : Name) : Decidable (Dns.Name.Valid n) := by
    unfold Dns.Name.Valid Dns.Label.Valid; infer_instance
  refine ⟨by decide, by decide, by decide, ⟨ns, by decide, by decide, by decide⟩,
    ⟨soa, by decide, by decide, primary, primary, 1, 60, 30, 600, 30, rfl, by decide⟩,
    ?_, by decide, by decide, ?_, ?_, by decide⟩
  · intro r hr
    simp only [wildcardZone, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;>
      exact ⟨by decide, by decide, rfl, by decide, by decide, by decide,
        (fun h _ => absurd h (by decide)), by decide +kernel⟩
  · intro r hr ht
    simp only [wildcardZone, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> exact absurd ht (by decide)
  · intro r hr ht
    simp only [wildcardZone, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> exact absurd ht (by decide)

def wildcardQuestion : Dns.Question := ⟨[[120], [101]], 1, 1⟩
def wildcardSent : RR := { wildcard with name := wildcardQuestion.qname }

/-- The actual authority operation synthesizes the requested owner and
retains the source TTL. The former owner-equality demand rejected it. -/
theorem wildcard_operation :
    (authorityPlan [wildcardZone] 5 wildcardQuestion).answer = [wildcardSent] ∧
    Dns.ZoneResponseTtl (protocolZone wildcardZone) wildcardZone.records wildcard wildcardSent ∧
    ¬ Dns.SameRR wildcard wildcardSent := by
  refine ⟨by decide +kernel, ?_, ?_⟩
  · obtain ⟨hm, hb, _, ht, hbound⟩ := ordinary_ttl wildcard_zone_valid
      (show wildcard ∈ wildcardZone.records by decide)
    exact ⟨hm, hb, sameRR_refl _, ht, hbound⟩
  · intro h
    have hn := h.1.1
    exact absurd hn (by unfold Dns.Name.Equiv; decide)

def child : Name := [[99], [101]]
def nested : Name := [[100], [99], [101]]
def childNs : RR := ⟨child, 2, 1, 60, .ns primary⟩
def nestedNs : RR := ⟨nested, 2, 1, 60, .ns primary⟩
def nestedZone : Zone := ⟨apex, 1, primary, [soa, ns, address, childNs, nestedNs]⟩

/-- Parent-zone cuts stop at the outer delegation; the former list of all
NS owners violates the protocol's zone partition. -/
theorem nested_cuts_rejected :
    nestedZone.cuts = [child] ∧
    ¬ Dns.ZoneStructure ⟨apex, [child, nested]⟩ 1 nestedZone.records := by
  refine ⟨by decide, ?_⟩
  intro h
  have hp := h.2.2.2.2.1
  have hr := (List.pairwise_cons.mp hp).1 nested (by simp)
  apply hr.2
  unfold Dns.Name.AtOrBelow
  decide

def firstNxt : RR := ⟨apex, 30, 1, 60, .fields [] [primary] [0, 0, 0, 2]⟩
def secondNxt : RR := ⟨apex, 30, 1, 60, .fields [] [primary] [0, 0, 0, 3]⟩
def conflictingNxtZone : Zone := ⟨apex, 1, primary, [soa, ns, address, firstNxt, secondNxt]⟩

/-- Wire-valid differing NXT data at one owner is not one valid zone,
even though the old duplicate and TTL checks both accepted the pair. -/
theorem conflicting_nxt_rejected :
    RDataOnLoad firstNxt ∧ RDataOnLoad secondNxt ∧
    sameSet firstNxt secondNxt = true ∧ sameRecord firstNxt secondNxt = false ∧
    ¬ conflictingNxtZone.Valid := by
  refine ⟨by decide +kernel, by decide +kernel, by decide, by decide, ?_⟩
  intro hz
  have h := hz.2.2.2.2.2.2.2.2.2.1 firstNxt (by decide) rfl secondNxt (by decide)
    (show Dns.SameOwnerType firstNxt secondNxt by exact ⟨rfl, rfl, rfl⟩)
  exact absurd h (by decide)

end Examples

#print axioms ordinary_ttl
#print axioms rdata_type_mismatch_rejected
#print axioms eligible_data
#print axioms node_ttl
#print axioms negative_ttl
#print axioms negative_contract
#print axioms answerIn_ttls
#print axioms authorityPlan_ttls
#print axioms response_answer_ttls
#print axioms response_authority_aa
#print axioms answerIn_aa_origin
#print axioms answerIn_first_owner
#print axioms negative_response_contract
#print axioms answerIn_authority_shape
#print axioms negativeSoa_origin
#print axioms answerIn_authority_origins
#print axioms authorityPlan_origins
#print axioms protocol_authority_operations
#print axioms zone_structure
#print axioms Examples.cname_zone_valid
#print axioms Examples.old_direct_cname_conflict
#print axioms Examples.old_any_authority_conflict
#print axioms Examples.wildcard_zone_valid
#print axioms Examples.wildcard_operation
#print axioms Examples.nested_cuts_rejected
#print axioms Examples.conflicting_nxt_rejected

end DnsEngine.Semantics
