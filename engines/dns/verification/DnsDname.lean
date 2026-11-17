import DnsAuthoritativeWire

namespace DnsEngine.Dname

open Dns (Name RR Question)
open AnswerWellformed AnswerData Semantics PoolCoverage

theorem dnameFor_selected {z : Zone} {n : Name} {cls : Fin (2^16)}
    {r : RR} {result : Dns.DnameResult} (h : z.dnameFor n cls = some (r, result)) :
    r ∈ z.records ∧ r.rclass = cls ∧ r.type.val = 39 ∧
      ∃ target, r.rdata = .fields [] [target] [] ∧
        n.dnameSubstitute r.name target = result ∧ result ≠ .unmatched := by
  unfold Zone.dnameFor at h
  obtain ⟨owner, _, howner⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨source, hm, hs⟩ := List.exists_of_findSome?_eq_some howner
  obtain ⟨he, hnameClass⟩ := List.mem_filter.mp hm
  simp only [Bool.and_eq_true, beq_iff_eq] at hnameClass
  have hclass := hnameClass.2
  have hmem := (List.mem_filter.mp he).1
  split at hs
  · rename_i htype
    split at hs
    · rename_i target hdata
      split at hs
      · cases hs
      · cases hs
        exact ⟨hmem, hclass, htype, target, hdata, rfl, by assumption⟩
    · cases hs
  · cases hs

private theorem cnameHop_ready {z : Zone} (hz : z.Valid) {n target : Name}
    {qt : Nat} {cls : Fin (2^16)} {rs : List RR} (hn : n.Valid)
    (h : z.cnameHop n qt cls = some (target, rs)) :
    target.Valid ∧ ∀ r ∈ rs, Ready r ∧ r.rclass = cls ∧ r.type.val = 5 := by
  unfold Zone.cnameHop at h
  split at h
  · cases h
  · obtain ⟨src, _, hs⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨alias, ha, hpair⟩ := Option.bind_eq_some_iff.mp hs
    cases hpair
    refine ⟨node_cname_target_valid hz src n cls ha, ?_⟩
    intro r hr
    obtain ⟨hm, ht⟩ := List.mem_filter.mp hr
    obtain ⟨source, hs, rfl⟩ := List.mem_map.mp hm
    obtain ⟨he, hnameClass⟩ := List.mem_filter.mp hs
    simp only [Bool.and_eq_true, beq_iff_eq] at hnameClass
    have hclass := hnameClass.2
    exact ⟨⟨hn, content_owner (source_ready hz (List.mem_filter.mp he).1).2 n⟩,
      hclass, by simpa using ht⟩

private theorem synthesizedCname_ready {owner target : Name} {r : RR}
    (ho : owner.Valid) (ht : target.Valid) (hr : Ready r) :
    Ready (synthesizedCname owner target r) := by
  refine ⟨ho, ?_, (show (5 : Nat) ≠ 41 by decide), hr.2.2.2.1, hr.2.2.2.2.1,
    (show Dns.RRType.isQueryOnly 5 = false by decide)⟩
  unfold RDataOnLoad
  change target.flat.length < 2^16 ∧ _
  refine ⟨?_, ?_⟩
  · rw [Interface.name_flat_length]
    have := ht.2
    omega
  · obtain ⟨entries, he⟩ := Interface.decodeNameRData_flat .cname target ht [] [] []
    simp only [List.nil_append, List.append_nil, List.length_nil, Nat.zero_add] at he
    change (match Dns.decodeRData target.flat false [] .cname 0 target.flat.length with
      | .ok (rd, _) => rd = .cname target
      | .error _ => False)
    rw [show Dns.decodeRData target.flat false [] .cname 0 target.flat.length =
      .ok (.cname target, entries) from he]

structure PlanReady (zs : List Zone) (cls : Fin (2^16)) (p : AnswerPlan) : Prop where
  code : p.rcode ≤ Dns.Rcode.yxDomain
  answer : ∀ r ∈ p.answer, Ready r ∧ r.rclass = cls
  authority : ∀ r ∈ p.authority, Ready r ∧ r.rclass = cls ∧ (r.type.val = 2 ∨ r.type.val = 6)
  disjoint : ∀ a ∈ p.answer, ∀ b ∈ p.authority, ¬ Dns.SameRRSet a b
  pool : ∀ a ∈ availableAddresses zs, ∀ b ∈ p.answer, Dns.SameRRSet a b →
    ∃ x ∈ p.answer, Dns.SameRR x a

private theorem ordinary_ready {zs : List Zone} (hz : ZonesValid zs) (qt : Nat)
    (cls : Fin (2^16)) (fuel : Nat) (n : Name) (seen : List Name) (first : Option Bool)
    (hn : n.Valid) : PlanReady zs cls (answerIn zs qt cls fuel n seen first) where
  code := Nat.le_trans (Interface.answerIn_rcode_le zs qt cls fuel n seen first) (by decide)
  answer := fun r hr => ⟨answerIn_ready hz qt cls fuel n seen first hn r hr,
    answerIn_classes qt cls fuel n seen first r hr⟩
  authority := fun r hr => ⟨answerIn_authority_ready hz qt cls fuel n seen first r hr,
    answerIn_authority_class hz qt cls fuel n seen first r hr,
    answerIn_authority_type zs qt cls fuel n seen first r hr⟩
  disjoint := answerIn_sections_disjoint zs qt cls fuel n seen first
  pool := fun _ ha _ hb hsame => answerIn_pool_coverage ha hb hsame

private theorem empty_ready {zs : List Zone} {cls : Fin (2^16)} (aa : Bool) (code : Nat)
    (hc : code ≤ Dns.Rcode.yxDomain) : PlanReady zs cls ⟨aa, code, [], []⟩ :=
  ⟨hc, by simp, by simp, by simp, by simp⟩

private theorem PlanReady.prepend {zs : List Zone} {cls : Fin (2^16)} {p : AnswerPlan}
    (h : PlanReady zs cls p) {aliases : List RR}
    (hp : ∀ r ∈ aliases, Ready r ∧ r.rclass = cls ∧ (r.type.val = 5 ∨ r.type.val = 39)) :
    PlanReady zs cls (p.prepend aliases) := by
  refine ⟨h.code, ?_, h.authority, ?_, ?_⟩
  · intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact ⟨(hp r hr).1, (hp r hr).2.1⟩
    · exact h.answer r hr
  · intro a ha b hb hset
    rcases List.mem_append.mp ha with ha | ha
    · have ht := congrArg Fin.val hset.2.2.1
      rcases (hp a ha).2.2 with ha | ha <;>
        rcases (h.authority b hb).2.2 with hb | hb <;> omega
    · exact h.disjoint a ha b hb hset
  · intro a ha b hb hset
    rcases List.mem_append.mp hb with hb | hb
    · have ht := congrArg Fin.val hset.2.2.1
      rcases Interface.availableAddresses_address_type zs a ha with ha | ha <;>
        rcases (hp b hb).2.2 with hb | hb <;> omega
    · obtain ⟨x, hx, hs⟩ := h.pool a ha b hb hset
      exact ⟨x, List.mem_append_right _ hx, hs⟩

theorem primaryAnswerIn_ready {zs : List Zone} (hz : ZonesValid zs) (qt : Nat)
    (cls : Fin (2^16)) :
    ∀ fuel n seen first, n.Valid → PlanReady zs cls (primaryAnswerIn zs qt cls fuel n seen first) := by
  intro fuel
  induction fuel with
  | zero => exact fun n seen first hn => ordinary_ready hz qt cls 0 n seen first hn
  | succ fuel ih =>
    intro n seen first hn
    have ordinary := ordinary_ready hz qt cls (fuel + 1) n seen first hn
    cases hbest : bestZone zs n cls with
    | none => simpa only [primaryAnswerIn, hbest] using ordinary
    | some z =>
      have zone := hz.1 z (bestZone_mem hbest)
      have fallback :
          PlanReady zs cls (match z.cnameHop n qt cls with
            | none => answerIn zs qt cls (fuel + 1) n seen first
            | some (target, aliases) =>
              if (n :: seen).any (sameName target) then answerIn zs qt cls (fuel + 1) n seen first
              else (primaryAnswerIn zs qt cls fuel target (n :: seen) (some (first.getD true))).prepend aliases) := by
        cases hc : z.cnameHop n qt cls with
        | none => exact ordinary
        | some hop =>
          obtain ⟨target, aliases⟩ := hop
          have ⟨ht, ha⟩ := cnameHop_ready zone hn hc
          dsimp only
          split
          · exact ordinary
          · exact (ih target (n :: seen) (some (first.getD true)) ht).prepend
              (fun r hr => ⟨(ha r hr).1, (ha r hr).2.1, .inl (ha r hr).2.2⟩)
      cases hd : z.dnameFor n cls with
      | none =>
        simp only [primaryAnswerIn, hbest, hd]
        cases hc : z.cnameHop n qt cls with
        | none => simpa only [hc] using fallback
        | some hop =>
          cases hop
          simpa only [hc] using fallback
      | some matchResult =>
        obtain ⟨source, outcome⟩ := matchResult
        obtain ⟨hm, hc, ht, target, hdata, heq, hmatched⟩ := dnameFor_selected hd
        have hs := source_ready zone hm
        have hsrc : Ready source ∧ source.rclass = cls ∧ (source.type.val = 5 ∨ source.type.val = 39) :=
          ⟨hs, hc, .inr ht⟩
        cases outcome with
        | unmatched => exact (hmatched rfl).elim
        | yxdomain =>
          simp only [primaryAnswerIn, hbest, hd]
          exact (empty_ready (first.getD true) Dns.Rcode.yxDomain (Nat.le_refl _)).prepend
            (aliases := [source]) (by simpa using hsrc)
        | redirected destination =>
          have targetValid : target.Valid := by
            have hv := Interface.rdataOnLoad_names_valid hs.2.1
            simpa [hdata, Interface.RDataNamesValid] using hv
          have hdv := Dns.Name.dnameSubstitute_valid hn targetValid heq
          have hca := synthesizedCname_ready hn hdv hs
          have hprefix : ∀ r ∈ [source, synthesizedCname n destination source],
              Ready r ∧ r.rclass = cls ∧ (r.type.val = 5 ∨ r.type.val = 39) := by
            intro r hr
            rcases List.mem_cons.mp hr with rfl | hr
            · exact hsrc
            · rw [List.mem_singleton.mp hr]
              exact ⟨hca, hc, .inl rfl⟩
          simp only [primaryAnswerIn, hbest, hd]
          split
          · exact (empty_ready (first.getD true) 0 (by decide)).prepend hprefix
          · split
            · exact (empty_ready false 2 (by decide)).prepend hprefix
            · exact (ih destination (n :: seen) (some (first.getD true)) hdv).prepend hprefix

/-- The authoritative plan meets the response encoder's obligations,
including when an ANY-class question combines several class plans. -/
theorem primaryAuthorityPlan_ready {zs : List Zone} (hz : ZonesValid zs)
    (fuel : Nat) (q : Question) (hn : q.qname.Valid) :
    let p := primaryAuthorityPlan zs fuel q
    p.rcode ≤ Dns.Rcode.yxDomain ∧
      (∀ r ∈ p.answer, Ready r) ∧
      (∀ r ∈ p.authority, Ready r) ∧
      (∀ r ∈ p.authority, r.type.val = 2 ∨ r.type.val = 6) ∧
      (∀ a ∈ p.answer, ∀ b ∈ p.authority, ¬ Dns.SameRRSet a b) ∧
      (∀ a ∈ availableAddresses zs, ∀ b ∈ p.answer, Dns.SameRRSet a b →
        ∃ x ∈ p.answer, Dns.SameRR x a) := by
  dsimp only
  unfold primaryAuthorityPlan
  split
  · let classes := (zs.map (·.rclass)).eraseDups
    let plan := fun cls => primaryAnswerIn zs q.qtype.val cls fuel q.qname [] none
    have ready (cls) : PlanReady zs cls (plan cls) :=
      primaryAnswerIn_ready hz q.qtype.val cls fuel q.qname [] none hn
    have source (records : AnswerPlan → List RR) {r : RR}
        (hr : r ∈ distinct ((classes.map plan).flatMap records)) :
        ∃ cls ∈ classes, r ∈ records (plan cls) := by
      obtain ⟨p, hp, hr⟩ := List.mem_flatMap.mp (mem_distinct hr)
      obtain ⟨cls, hc, rfl⟩ := List.mem_map.mp hp
      exact ⟨cls, hc, hr⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · change (if (classes.map plan).any (fun p => p.rcode == 2) then 2
        else if (classes.map plan).any (fun p => p.rcode == Dns.Rcode.yxDomain) then
          Dns.Rcode.yxDomain
        else if classes.isEmpty then 5 else 0) ≤ Dns.Rcode.yxDomain
      by_cases hfail : (classes.map plan).any (fun p => p.rcode == 2) = true
      · simp only [hfail, ↓reduceIte]
        decide
      by_cases hover : (classes.map plan).any (fun p => p.rcode == Dns.Rcode.yxDomain) = true
      · simp only [hfail, hover, Bool.false_eq_true, ↓reduceIte, Nat.le_refl]
      by_cases hempty : classes.isEmpty = true <;>
        simp only [hfail, hover, hempty, ↓reduceIte] <;> decide
    · intro r hr
      obtain ⟨cls, _, hr⟩ := source AnswerPlan.answer hr
      exact ((ready cls).answer r hr).1
    · intro r hr
      obtain ⟨cls, _, hr⟩ := source AnswerPlan.authority hr
      exact ((ready cls).authority r hr).1
    · intro r hr
      obtain ⟨cls, _, hr⟩ := source AnswerPlan.authority hr
      exact ((ready cls).authority r hr).2.2
    · intro a ha b hb hs
      obtain ⟨ac, _, ha⟩ := source AnswerPlan.answer ha
      obtain ⟨bc, _, hb⟩ := source AnswerPlan.authority hb
      have hc : ac = bc := ((ready ac).answer a ha).2.symm.trans
        (hs.2.1.trans ((ready bc).authority b hb).2.1)
      subst bc
      exact (ready ac).disjoint a ha b hb hs
    · intro a ha b hb hs
      obtain ⟨cls, hc, hb⟩ := source AnswerPlan.answer hb
      obtain ⟨x, hx, hsame⟩ := (ready cls).pool a ha b hb hs
      have hxflat : x ∈ (classes.map plan).flatMap (·.answer) :=
        List.mem_flatMap.mpr ⟨_, List.mem_map.mpr ⟨cls, hc, rfl⟩, hx⟩
      obtain ⟨rep, hm, hr⟩ := Authority.distinct_covers_sameRR hxflat
        ((ready cls).answer x hx).1.2.1
      exact ⟨rep, hm, Authority.sameRR_trans hr hsame⟩
  · have h := primaryAnswerIn_ready hz q.qtype.val q.qclass fuel q.qname [] none hn
    exact ⟨h.code, fun r hr => (h.answer r hr).1, fun r hr => (h.authority r hr).1,
      fun r hr => (h.authority r hr).2.2, h.disjoint, h.pool⟩

theorem primary_serverOutput_writes {zs : List Zone} (hz : ZonesValid zs)
    (cfg : Config) (route : Route) (q : Dns.Message) (qn : Question)
    (hq : q.question = [qn]) (hn : qn.qname.Valid) (he : immediateError q = none) :
    ∃ bytes, Interface.Writes (serverOutput cfg route q (primaryAuthorityPlan zs cfg.workLimit qn) zs)
      bytes := by
  obtain ⟨hc, ha, hns, htypes, hseparate, hpool⟩ := primaryAuthorityPlan_ready hz cfg.workLimit qn hn
  apply Interface.serverOutput_writes_of_wire
  apply Interface.response_wire_exists (Interface.normalResponseCode he hc) (Or.inl hc)
    ?_ ha hns (availableAddresses_ready hz) (Interface.availableAddresses_address_type zs)
    htypes hseparate hpool (Interface.responseBudget_lower cfg route q)
  intro x hx
  rw [hq] at hx
  exact List.mem_singleton.mp hx ▸ hn

theorem primary_answered_output_writes (cfg : Config) (a : Asked) (hz : ZonesValid a.zones)
    (hn : ∀ qn ∈ a.query.question, qn.qname.Valid) (he : immediateError a.query = none) :
    let p := match a.query.question with
      | [qn] => primaryAuthorityPlan a.zones cfg.workLimit qn
      | _ => ⟨false, 1, [], []⟩
    ∃ bytes, Interface.Writes (serverOutput cfg a.route a.query p a.zones) bytes := by
  obtain ⟨qn, hq⟩ := Interface.immediateError_none_singleton he
  simpa only [hq] using primary_serverOutput_writes hz cfg a.route a.query qn hq
    (hn qn (by simp [hq])) he

/-- A CNAME query below a DNAME returns both records, with the inherited
TTL and the rewritten target carried in the synthesized CNAME. -/
theorem cname_query {zs : List Zone} {z : Zone} {n target : Name} {source : RR}
    {cls : Fin (2^16)} (fuel : Nat)
    (hz : bestZone zs n cls = some z)
    (hd : z.dnameFor n cls = some (source, .redirected target)) :
    primaryAnswerIn zs 5 cls (fuel + 1) n [] none =
      ⟨true, 0, [source, synthesizedCname n target source], []⟩ := by
  simp [primaryAnswerIn, hz, hd]

/-- An overlong replacement returns the DNAME as evidence, with YXDOMAIN. -/
theorem overflow_answer {zs : List Zone} {z : Zone} {n : Name} {source : RR}
    {qt : Nat} {cls : Fin (2^16)} (fuel : Nat)
    (hz : bestZone zs n cls = some z)
    (hd : z.dnameFor n cls = some (source, .yxdomain)) :
    primaryAnswerIn zs qt cls (fuel + 1) n [] none =
      ⟨true, Dns.Rcode.yxDomain, [source], []⟩ := by
  simp [primaryAnswerIn, hz, hd]

private def origin : Name := [[101]]
private def owner : Name := [[111]] ++ origin
private def queried : Name := [[88], [79]] ++ origin
private def target : Name := [[116]] ++ origin
private def destination : Name := [[88]] ++ target
private def record (n : Name) : RR := ⟨owner, 39, 1, 640, .fields [] [n] []⟩
private def address : RR := ⟨destination, 1, 1, 300, .a 0xc0000201⟩
private def zone (rs : List RR) : Zone := ⟨origin, 1, [[110, 115]] ++ origin, rs⟩

-- The suffix comparison folds ASCII case and keeps the unmatched label
-- as written in the question. The primary then resolves the local target.
example : primaryAuthorityPlan [zone [record target, address]] 3 ⟨queried, 1, 1⟩ =
    ⟨true, 0, [record target, synthesizedCname queried destination (record target), address], []⟩ := by
  decide

-- The owner of the DNAME can be queried directly.
example : primaryAuthorityPlan [zone [record target]] 3 ⟨owner, 39, 1⟩ =
    ⟨true, 0, [record target], []⟩ := by
  decide

private def longName : Name :=
  [List.replicate 63 97, List.replicate 63 98, List.replicate 63 99, List.replicate 61 100]

example : longName.wireLength = 255 ∧
    primaryAuthorityPlan [zone [record longName]] 3 ⟨queried, 1, 1⟩ =
      ⟨true, Dns.Rcode.yxDomain, [record longName], []⟩ := by
  decide

#print axioms primaryAuthorityPlan_ready
#print axioms primary_answered_output_writes

end DnsEngine.Dname
