import DnsSemantics

namespace DnsEngine.Authority

open Dns (Name RR Message RData)
open DnsEngine.Semantics

theorem decodeExtension_fields {b : Dns.Bytes} {legacy : Bool} {tbl : Dns.Table}
    {fmt : Dns.RDataFormat} {s e : Nat} {rd : RData} {tbl' : Dns.Table}
    (h : Dns.decodeExtension b legacy tbl fmt s e = .ok (rd, tbl')) :
    ∃ fixed names suffix, rd = .fields fixed names suffix := by
  simp only [Dns.decodeExtension, bind, Except.bind, pure, Except.pure] at h
  repeat' first | split at h | cases h
  all_goals exact ⟨_, _, _, rfl⟩

theorem nxt_source_fields {r : RR} (hw : RDataOnLoad r) (ht : r.type.val = 30) :
    ∃ fixed names suffix, r.rdata = .fields fixed names suffix := by
  have hf : Dns.rdataFormat r.type.val r.rclass.val = .nxt := by
    rw [ht]
    rfl
  have hd := hw.2
  simp only [hf, Dns.decodeRData] at hd
  cases he : Dns.decodeExtension (flatRData r.rdata) false [] .nxt 0 (flatRData r.rdata).length with
  | error _ => simp [he] at hd
  | ok p =>
    obtain ⟨rd, tbl⟩ := p
    have heq : rd = r.rdata := by simpa [he] using hd
    rw [← heq]
    exact decodeExtension_fields he

theorem rdata_canon_fields {rd : RData} {fixed : Dns.Bytes} {names : List Name} {suffix : Dns.Bytes}
    (h : rd.canon = .fields fixed names suffix) : rd = .fields fixed names suffix := by
  cases rd <;> simp_all [Dns.RData.canon]

theorem covered_canon_rdata (r : RR) :
    Dns.RR.covered { r with rdata := r.rdata.canon } = r.covered := by
  cases hd : r.rdata <;> simp [Dns.RR.covered, Dns.RData.canon, hd]

theorem sameRecord_sameRR {a b : RR} (h : sameRecord a b = true) (hb : RDataOnLoad b) :
    Dns.SameRR a b := by
  have hh : sameName a.name b.name = true ∧ a.type = b.type ∧ a.rclass = b.rclass ∧
      covered a = covered b ∧ a.rdata.canon = b.rdata.canon := by
    simpa only [sameRecord, sameSet, Bool.and_eq_true, beq_iff_eq, and_assoc] using h
  obtain ⟨hn, ht, hc, _, hd⟩ := hh
  refine ⟨⟨(sameName_iff _ _).mp hn, hc, ht, ?_, ?_⟩, hd⟩
  · rw [← covered_canon_rdata a, ← covered_canon_rdata b]
    simp only [Dns.RR.covered]
    rw [ht, hd]
  · intro ha30
    have hb30 : b.type.val = 30 := by rwa [← ht]
    obtain ⟨fixed, names, suffix, hfields⟩ := nxt_source_fields hb hb30
    rw [hfields] at hd
    exact (rdata_canon_fields hd).trans hfields.symm

theorem sameRecord_refl (r : RR) : sameRecord r r = true := by
  simp [sameRecord, sameSet, sameName]

theorem sameRecord_symm {a b : RR} (h : sameRecord a b = true) : sameRecord b a = true := by
  simp only [sameRecord, sameSet, sameName, Bool.and_eq_true, beq_iff_eq, and_assoc] at h ⊢
  exact ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.1.symm, h.2.2.2.2.symm⟩

theorem sameRecord_trans {a b c : RR} (hab : sameRecord a b = true) (hbc : sameRecord b c = true) :
    sameRecord a c = true := by
  simp only [sameRecord, sameSet, sameName, Bool.and_eq_true, beq_iff_eq, and_assoc] at hab hbc ⊢
  exact ⟨hab.1.trans hbc.1, hab.2.1.trans hbc.2.1, hab.2.2.1.trans hbc.2.2.1,
    hab.2.2.2.1.trans hbc.2.2.2.1, hab.2.2.2.2.trans hbc.2.2.2.2⟩

theorem fold_distinct_keeps (rs out : List RR) :
    ∀ r ∈ out, r ∈ rs.foldl (fun out r => if out.any (sameRecord r) then out else out ++ [r]) out := by
  induction rs generalizing out with
  | nil => intro r hr; exact hr
  | cons a rs ih =>
    intro r hr
    simp only [List.foldl_cons]
    split
    · exact ih _ r hr
    · exact ih _ r (List.mem_append_left _ hr)

theorem fold_distinct_covers (rs out : List RR) :
    ∀ r ∈ rs, ∃ representative ∈ rs.foldl
      (fun out r => if out.any (sameRecord r) then out else out ++ [r]) out,
      sameRecord representative r = true := by
  induction rs generalizing out with
  | nil => intro r hr; cases hr
  | cons a rs ih =>
    intro r hr
    simp only [List.foldl_cons]
    split
    · rename_i hsome
      rcases List.mem_cons.mp hr with rfl | hr
      · obtain ⟨representative, hm, hs⟩ := List.any_eq_true.mp hsome
        exact ⟨representative, fold_distinct_keeps rs out _ hm, sameRecord_symm hs⟩
      · exact ih _ r hr
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨r, fold_distinct_keeps rs (out ++ [r]) r (by simp), sameRecord_refl _⟩
      · exact ih _ r hr

theorem distinct_covers {rs : List RR} {r : RR} (hr : r ∈ rs) :
    ∃ representative ∈ distinct rs, sameRecord representative r = true :=
  fold_distinct_covers rs [] r hr

theorem distinct_covers_sameRR {rs : List RR} {r : RR} (hr : r ∈ rs) (hw : RDataOnLoad r) :
    ∃ representative ∈ distinct rs, Dns.SameRR representative r := by
  obtain ⟨representative, hm, hs⟩ := distinct_covers hr
  exact ⟨representative, hm, sameRecord_sameRR hs hw⟩

theorem below_equiv_left {a b : Name} (he : Dns.Name.Equiv a b) (parent : Name) :
    below a parent = below b parent := by
  apply Bool.eq_iff_iff.mpr
  simp only [below_iff, Dns.Name.AtOrBelow]
  rw [he]

theorem cutFor_equiv {z : Zone} {a b : Name} (he : Dns.Name.Equiv a b) :
    z.cutFor a = z.cutFor b := by
  have hf : below a = below b := funext (below_equiv_left he)
  unfold Zone.cutFor
  rw [hf]

theorem authoritative_equiv {z : Zone} {a b : Name} (he : Dns.Name.Equiv a b) :
    z.authoritative a = z.authoritative b := by
  unfold Zone.authoritative
  rw [below_equiv_left he, cutFor_equiv he]

theorem eligible_of_contains {z : Zone} {n : Name} (hn : (protocolZone z).Contains n)
    {r : RR} (hr : r ∈ z.records) (he : Dns.Name.Equiv r.name n) : r ∈ z.eligible := by
  apply ((eligible_data z).2 r hr).mpr
  apply Or.inl
  intro cut hc hbelow
  apply hn.2 cut hc
  unfold Dns.Name.AtOrBelow at hbelow ⊢
  rwa [← he]

theorem source_of_record {z : Zone} {n : Name} (hn : (protocolZone z).Contains n)
    {r : RR} (hr : r ∈ z.records) (he : Dns.Name.Equiv r.name n) : z.source n = some n := by
  have hc : z.cutFor n = none := (cutFor_none_iff _ _).mpr hn.2
  have hinside : below n z.origin = true := (below_iff _ _).mpr hn.1
  have ha : z.authoritative n = true := by
    simp [Zone.authoritative, hinside, hc]
  have harn : z.authoritative r.name = true := (authoritative_equiv he).trans ha
  have hbelow : below r.name n = true := by
    rw [below_equiv_left he]
    exact below_refl _
  have hex : z.exists n = true := by
    simp only [Zone.exists, Bool.or_eq_true]
    exact Or.inr (List.any_eq_true.mpr ⟨r, hr, by simp [hbelow, harn]⟩)
  simp [Zone.source, hex]

theorem sameRR_trans {a b c : RR} (hab : Dns.SameRR a b) (hbc : Dns.SameRR b c) :
    Dns.SameRR a c := by
  refine ⟨⟨hab.1.1.trans hbc.1.1, hab.1.2.1.trans hbc.1.2.1,
    hab.1.2.2.1.trans hbc.1.2.2.1, hab.1.2.2.2.1.trans hbc.1.2.2.2.1, ?_⟩,
    hab.2.trans hbc.2⟩
  intro ha30
  exact (hab.1.2.2.2.2 ha30).trans (hbc.1.2.2.2.2 (by rwa [← hab.1.2.2.1]))

theorem synthesized_sameRR {source : RR} {owner : Name} (he : Dns.Name.Equiv source.name owner) :
    Dns.SameRR { source with name := owner } source := by
  exact ⟨⟨he.symm, rfl, rfl, rfl, fun _ => rfl⟩, rfl⟩

theorem answerIn_direct_records {zs : List Zone} (hz : ZonesValid zs) (qn : Dns.Question)
    {z : Zone} (hb : bestZone zs qn.qname qn.qclass = some z)
    (hn : (protocolZone z).Contains qn.qname)
    (hdirect : qn.qtype.val = 5 ∨ qn.qtype.val = 255 ∨
      ¬ ∃ c ∈ z.records, c.rclass = z.rclass ∧ Dns.Name.Equiv c.name qn.qname ∧ c.type.val = 5)
    (fuel : Nat) (hf : 0 < fuel) {a : RR} (ha : a ∈ z.records) (hclass : a.rclass = z.rclass)
    (hname : Dns.Name.Equiv a.name qn.qname) (hselect : Dns.QuestionSelectsType qn.qtype.val a.type.val) :
    ∃ sent ∈ (answerIn zs qn.qtype.val qn.qclass fuel qn.qname [] none).answer,
      Dns.SameRR sent a ∧ RDataOnLoad sent := by
  have hzm := bestZone_mem hb
  have hzv := hz.1 z hzm
  have hzclass := (bestZone_selected hb).2.1
  have hcut := (cutFor_none_iff _ _).mpr hn.2
  have hsrc := source_of_record hn ha hname
  let sent : RR := { a with name := qn.qname }
  have hnode : sent ∈ (atName z.eligible qn.qname qn.qclass).map
      (fun r => { r with name := qn.qname }) := by
    apply List.mem_map.mpr
    refine ⟨a, List.mem_filter.mpr ⟨eligible_of_contains hn ha hname, ?_⟩, rfl⟩
    simp [(sameName_iff _ _).mpr hname, hclass.trans hzclass]
  have hdata : RDataOnLoad sent := (hzv.2.2.2.2.2.1 a ha).2.2.2.2.2.2.2
  have hs : sent ∈ ((atName z.eligible qn.qname qn.qclass).map
      (fun r => { r with name := qn.qname })).filter
      (fun r => decide (Dns.QuestionSelectsType qn.qtype.val r.type.val)) :=
    List.mem_filter.mpr ⟨hnode, by simpa only [decide_eq_true_eq] using hselect⟩
  cases fuel with
  | zero => omega
  | succ fuel =>
    simp only [answerIn, hb, hcut, hsrc]
    cases hcname : cnameTarget ((atName z.eligible qn.qname qn.qclass).map
        (fun r => { r with name := qn.qname })) with
    | none => exact ⟨sent, hs, synthesized_sameRR hname, hdata⟩
    | some target =>
      have hqt : (decide (qn.qtype.val = 5) || decide (qn.qtype.val = 255)) = true := by
        rcases hdirect with h5 | h255 | hnoc
        · simp [h5]
        · simp [h255]
        · obtain ⟨c, hcm, hct⟩ := cnameTarget_typed hcname
          obtain ⟨source, hsource, rfl⟩ := List.mem_map.mp hcm
          obtain ⟨hsource, hpred⟩ := List.mem_filter.mp hsource
          have hcfg := (List.mem_filter.mp hsource).1
          have hnclass : sameName source.name qn.qname = true ∧ source.rclass = qn.qclass := by
            simpa only [Bool.and_eq_true, beq_iff_eq] using hpred
          exact (hnoc ⟨source, hcfg, (hzv.2.2.2.2.2.1 source hcfg).2.2.1,
            (sameName_iff _ _).mp hnclass.1, hct⟩).elim
      simp only [hqt, ↓reduceIte]
      exact ⟨sent, hs, synthesized_sameRR hname, hdata⟩

theorem answerIn_rcode_lt (zs : List Zone) (qt : Nat) (cls : Fin (2^16)) :
    ∀ fuel n seen first, (answerIn zs qt cls fuel n seen first).rcode < 16 := by
  intro fuel
  induction fuel with
  | zero => intro n seen first; simp [answerIn]
  | succ fuel ih =>
    intro n seen first
    simp only [answerIn]
    split
    · split <;> simp
    · split
      · simp
      · split
        · simp
        · split
          · split
            · simp
            · split
              · simp
              · exact ih _ _ _
          · simp

theorem authorityPlan_rcode_lt (zs : List Zone) (fuel : Nat) (qn : Dns.Question) :
    (authorityPlan zs fuel qn).rcode < 16 := by
  unfold authorityPlan
  split
  · simp only
    repeat' split <;> simp
  · exact answerIn_rcode_lt _ _ _ _ _ _ _

theorem response_rcode {p : AnswerPlan} (hp : p.rcode < 16) (cfg : Config) (q : Message) :
    (responseMessage cfg q p).rcode = p.rcode := by
  cases ho : q.opt? with
  | none =>
    simp only [responseMessage, ho, responseOpt, Option.toList_none, List.map_nil]
    simp [Dns.Message.rcode, Dns.Message.opt?, Nat.mod_eq_of_lt hp]
  | some o =>
    simp only [responseMessage, ho, responseOpt, Option.toList_some, List.map_cons, List.map_nil]
    simp [Dns.Message.rcode, Dns.Message.opt?, Nat.mod_eq_of_lt hp, Nat.div_eq_of_lt hp]

theorem answerIn_success_aa (zs : List Zone) (qt : Nat) (cls : Fin (2^16)) :
    ∀ fuel n seen,
      ((answerIn zs qt cls fuel n seen (some true)).rcode = 0 ∨
        (answerIn zs qt cls fuel n seen (some true)).rcode = 3) →
      (answerIn zs qt cls fuel n seen (some true)).aa = true := by
  intro fuel
  induction fuel with
  | zero => intro n seen hs; rcases hs with hs | hs <;> cases hs
  | succ fuel ih =>
    intro n seen hs
    simp only [answerIn] at hs ⊢
    split
    · rfl
    · rename_i z hb
      split
      · rfl
      · rename_i hc
        split
        · rfl
        · rename_i src hsrc
          split
          · rename_i target htarget
            split
            · rfl
            · rename_i hqt
              split
              · rename_i hloop
                simp [hb, hc, hsrc, htarget, hqt, hloop] at hs
              · apply ih
                rename_i hloop
                simpa [hb, hc, hsrc, htarget, hqt, hloop] using hs
          · rfl

theorem answerIn_selected_success_aa {zs : List Zone} (qt : Nat) (cls : Fin (2^16))
    (fuel : Nat) (n : Name) {z : Zone} (hb : bestZone zs n cls = some z)
    (hc : z.cutFor n = none)
    (hs : (answerIn zs qt cls fuel n [] none).rcode = 0 ∨
      (answerIn zs qt cls fuel n [] none).rcode = 3) :
    (answerIn zs qt cls fuel n [] none).aa = true := by
  cases fuel with
  | zero => rcases hs with hs | hs <;> cases hs
  | succ fuel =>
    simp only [answerIn, hb, hc] at hs ⊢
    cases hsrc : z.source n with
    | none => rfl
    | some src =>
      simp only [hsrc] at hs ⊢
      cases htarget : cnameTarget ((atName z.eligible src cls).map fun r => { r with name := n }) with
      | none => rfl
      | some target =>
        simp only [htarget] at hs ⊢
        by_cases hqt : (decide (qt = 5) || decide (qt = 255)) = true
        · simp [hqt]
        · by_cases hloop : ([n] : List Name).any (sameName target) = true
          · simp [hqt, hloop] at hs
          · have hs' : (answerIn zs qt cls fuel target [n] (some true)).rcode = 0 ∨
                (answerIn zs qt cls fuel target [n] (some true)).rcode = 3 := by
              simpa [hqt, hloop] using hs
            simpa [hqt, hloop] using answerIn_success_aa zs qt cls fuel target [n] hs'

/-- Every ordinary-class primary response meets all fields of the
protocol's authoritative completeness contract for its selected zone.
This covers every configured record and every directly selected QTYPE. -/
theorem response_complete_normal {zs : List Zone} (hz : ZonesValid zs) (cfg : Config)
    (q : Message) (qn : Dns.Question) (hq : q.question = [qn]) (hnotAny : qn.qclass.val ≠ 255)
    {z : Zone} (hb : bestZone zs qn.qname qn.qclass = some z) :
    Dns.ZoneAnswerComplete (protocolZone z) z.rclass z.records q
      (responseMessage cfg q (authorityPlan zs cfg.workLimit qn)) := by
  refine ⟨zone_structure (hz.1 z (bestZone_mem hb)), ?_, ?_⟩
  · intro hs ⟨qn', hqn, hn, _⟩
    rw [hq, List.mem_singleton] at hqn
    subst qn'
    rw [response_rcode (authorityPlan_rcode_lt zs cfg.workLimit qn) cfg q] at hs
    simp only [authorityPlan, hnotAny, ↓reduceIte] at hs
    change (authorityPlan zs cfg.workLimit qn).aa = true
    simp only [authorityPlan, hnotAny, ↓reduceIte]
    exact answerIn_selected_success_aa _ _ _ _ hb ((cutFor_none_iff _ _).mpr hn.2) hs
  · intro _ qn' hqn hn _ hdir a ha hclass hname hselect
    rw [hq, List.mem_singleton] at hqn
    subst qn'
    obtain ⟨raw, hm, hsame, hdata⟩ := answerIn_direct_records hz qn hb hn hdir cfg.workLimit
      cfg.workPositive ha hclass hname hselect
    obtain ⟨sent, hsent, hsame'⟩ := distinct_covers_sameRR hm hdata
    refine ⟨sent, ?_, sameRR_trans hsame' hsame⟩
    change sent ∈ distinct (authorityPlan zs cfg.workLimit qn).answer
    simpa only [authorityPlan, hnotAny, ↓reduceIte] using hsent

/-- QCLASS ANY gathers the selected answer from every loaded class while
leaving AA clear. Both duplicate-suppression passes preserve each directly
selected record, including NXT's exact singleton data. -/
theorem response_complete_any {zs : List Zone} (hz : ZonesValid zs) (cfg : Config)
    (q : Message) (qn : Dns.Question) (hq : q.question = [qn]) (hAny : qn.qclass.val = 255)
    {z : Zone} (hb : bestZone zs qn.qname z.rclass = some z) :
    Dns.ZoneAnswerComplete (protocolZone z) z.rclass z.records q
      (responseMessage cfg q (authorityPlan zs cfg.workLimit qn)) := by
  have hzm := bestZone_mem hb
  have hzv := hz.1 z hzm
  refine ⟨zone_structure hzv, ?_, ?_⟩
  · intro _ ⟨qn', hqn, _, hclass⟩
    rw [hq, List.mem_singleton] at hqn
    subst qn'
    have hc : z.rclass.val = 255 := by rw [← hclass]; exact hAny
    exact (hzv.2.2.1 hc).elim
  · intro _ qn' hqn hn _ hdir a ha hclass hname hselect
    rw [hq, List.mem_singleton] at hqn
    subst qn'
    obtain ⟨raw, hm, hsame, hdata⟩ := answerIn_direct_records hz
      { qn with qclass := z.rclass } hb hn hdir cfg.workLimit cfg.workPositive
      ha hclass hname hselect
    have hcm : z.rclass ∈ (zs.map (·.rclass)).eraseDups := by
      simp only [List.mem_eraseDups]
      exact List.mem_map.mpr ⟨z, hzm, rfl⟩
    have hraw : raw ∈ ((zs.map (·.rclass)).eraseDups.map
        (fun cls => answerIn zs qn.qtype.val cls cfg.workLimit qn.qname [] none)).flatMap (·.answer) := by
      exact List.mem_flatMap.mpr ⟨_, List.mem_map.mpr ⟨z.rclass, hcm, rfl⟩, hm⟩
    obtain ⟨representative, hrep, hsame1⟩ := distinct_covers hraw
    obtain ⟨sent, hsent, hsame2⟩ := distinct_covers hrep
    refine ⟨sent, ?_, sameRR_trans (sameRecord_sameRR (sameRecord_trans hsame2 hsame1) hdata) hsame⟩
    change sent ∈ distinct (authorityPlan zs cfg.workLimit qn).answer
    simpa only [authorityPlan, hAny, ↓reduceIte] using hsent

/-- The full primary answer contract holds for every question and every
zone selected in its class. A question in a different specific class
cannot invoke that zone's answer obligations; QCLASS ANY invokes them all. -/
theorem response_complete_selected {zs : List Zone} (hz : ZonesValid zs) (cfg : Config)
    (q : Message) (qn : Dns.Question) (hq : q.question = [qn])
    {z : Zone} (hb : bestZone zs qn.qname z.rclass = some z) :
    Dns.ZoneAnswerComplete (protocolZone z) z.rclass z.records q
      (responseMessage cfg q (authorityPlan zs cfg.workLimit qn)) := by
  by_cases hAny : qn.qclass.val = 255
  · exact response_complete_any hz cfg q qn hq hAny hb
  · by_cases hclass : qn.qclass = z.rclass
    · exact response_complete_normal hz cfg q qn hq hAny (by simpa only [hclass] using hb)
    · refine ⟨zone_structure (hz.1 z (bestZone_mem hb)), ?_, ?_⟩
      · intro _ ⟨qn', hqn, _, hcls⟩
        rw [hq, List.mem_singleton] at hqn
        subst qn'
        exact (hclass hcls).elim
      · intro _ qn' hqn _ hcls
        rw [hq, List.mem_singleton] at hqn
        subst qn'
        rcases hcls with hc | hc
        · exact (hclass hc).elim
        · exact (hAny hc).elim

/-- All authoritative primary contracts proved here hold together for the
actual response operation, on every admitted zone list and question. -/
theorem authority_response_rules {zs : List Zone} (hz : ZonesValid zs) (cfg : Config)
    (q : Message) (qn : Dns.Question) (hq : q.question = [qn]) :
    Dns.AaOnlyForServedZones (zs.map fun z => (protocolZone z, z.rclass))
      (responseMessage cfg q (authorityPlan zs cfg.workLimit qn)) ∧
    (∀ z, bestZone zs qn.qname z.rclass = some z →
      Dns.ZoneAnswerComplete (protocolZone z) z.rclass z.records q
        (responseMessage cfg q (authorityPlan zs cfg.workLimit qn))) ∧
    AnswerTtls zs (responseMessage cfg q (authorityPlan zs cfg.workLimit qn)).answer ∧
    AuthorityOrigin zs (authorityPlan zs cfg.workLimit qn) :=
  ⟨response_authority_aa zs cfg q qn hq,
    fun _ hb => response_complete_selected hz cfg q qn hq hb,
    response_answer_ttls hz cfg q qn, authorityPlan_origins hz cfg.workLimit qn⟩

#print axioms response_complete_normal
#print axioms response_complete_any
#print axioms response_complete_selected
#print axioms authority_response_rules

end DnsEngine.Authority
