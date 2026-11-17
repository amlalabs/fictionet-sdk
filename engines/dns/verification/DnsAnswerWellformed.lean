import DnsAuthority
import DnsDecodedNames

namespace DnsEngine.AnswerWellformed

open Dns (Name RR Message)
open DnsEngine.Semantics DnsEngine.Authority

/-- These primitive record facts are needed by the real wire encoder and
sender rules. They do not assume the existence of a complete encoding. -/
def Content (r : RR) : Prop :=
  RDataOnLoad r ∧ r.type.val ≠ 41 ∧ r.rclass.val ≠ 255 ∧
    r.ttlRaw.val < 2^31 ∧ Dns.RRType.isQueryOnly r.type.val = false

def Ready (r : RR) : Prop := r.name.Valid ∧ Content r

theorem source_ready {z : Zone} (hz : z.Valid) {r : RR} (hr : r ∈ z.records) : Ready r := by
  obtain ⟨hn, _, hc, httl, hopt, hqt, _, hdata⟩ := hz.2.2.2.2.2.1 r hr
  refine ⟨hn, hdata, hopt, ?_, by omega, ?_⟩
  · rw [hc]
    exact hz.2.2.1
  · cases h : Dns.RRType.isQueryOnly r.type.val with
    | false => rfl
    | true =>
      have hb : 252 ≤ r.type.val ∧ r.type.val ≤ 255 := by
        simpa [Dns.RRType.isQueryOnly] using h
      exact (hqt ⟨by omega, hb.2⟩).elim

theorem content_owner {r : RR} (hr : Content r) (owner : Name) :
    Content { r with name := owner } := hr

theorem ready_ttl {r : RR} (hr : Ready r) (ttl : Fin (2^32)) (ht : ttl.val ≤ r.ttlRaw.val) :
    Ready { r with ttlRaw := ttl } := by
  exact ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, Nat.lt_of_le_of_lt ht hr.2.2.2.2.1,
    hr.2.2.2.2.2⟩

theorem node_content {z : Zone} (hz : z.Valid) (src owner : Name) (cls : Fin (2^16)) :
    ∀ r ∈ (atName z.eligible src cls).map (fun r => { r with name := owner }), Content r := by
  intro r hr
  obtain ⟨source, hm, rfl⟩ := List.mem_map.mp hr
  have hs := (List.mem_filter.mp (List.mem_filter.mp hm).1).1
  exact content_owner (source_ready hz hs).2 owner

theorem answerIn_content {zs : List Zone} (hz : ZonesValid zs) (qt : Nat) (cls : Fin (2^16)) :
    ∀ fuel n seen first r, r ∈ (answerIn zs qt cls fuel n seen first).answer → Content r := by
  apply answerIn_all
  intro z hzmem src owner r hr
  exact node_content (hz.1 z hzmem) src owner cls r hr

theorem cnameTarget_witness {rs : List RR} {target : Name} (h : cnameTarget rs = some target) :
    ∃ r ∈ rs, r.rdata = .cname target ∧ r.type.val = 5 := by
  obtain ⟨r, hr, ht⟩ := List.exists_of_findSome?_eq_some h
  cases hd : r.rdata <;> simp [hd] at ht
  exact ⟨r, hr, by simpa [ht.2] using hd, ht.1⟩

theorem node_cname_target_valid {z : Zone} (hz : z.Valid) (src owner : Name) (cls : Fin (2^16))
    {target : Name} (h : cnameTarget ((atName z.eligible src cls).map
      (fun r => { r with name := owner })) = some target) : target.Valid := by
  obtain ⟨r, hr, hd, _⟩ := cnameTarget_witness h
  have hw := (node_content hz src owner cls r hr).1
  have hv := Interface.rdataOnLoad_names_valid hw
  simpa [Interface.RDataNamesValid, hd] using hv

theorem answerIn_names {zs : List Zone} (hz : ZonesValid zs) (qt : Nat) (cls : Fin (2^16)) :
    ∀ fuel n seen first, n.Valid →
      ∀ r ∈ (answerIn zs qt cls fuel n seen first).answer, r.name.Valid := by
  intro fuel
  induction fuel with
  | zero => intro n seen first hn r hr; cases hr
  | succ fuel ih =>
    intro n seen first hn r hr
    simp only [answerIn] at hr
    cases hb : bestZone zs n cls with
    | none => simp [hb] at hr
    | some z =>
      have hzv := hz.1 z (bestZone_mem hb)
      have node (src : Name) {r : RR}
          (hm : r ∈ (atName z.eligible src cls).map fun r => { r with name := n }) : r.name.Valid := by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm
        exact hn
      simp only [hb] at hr
      split at hr
      · cases hr
      · split at hr
        · cases hr
        · rename_i src hsrc
          split at hr
          · rename_i target htarget
            split at hr
            · exact node src (List.mem_filter.mp hr).1
            · split at hr
              · cases hr
              · rcases List.mem_append.mp hr with hr | hr
                · exact node src (List.mem_filter.mp hr).1
                · exact ih _ _ _ (node_cname_target_valid hzv src n cls htarget) r hr
          · exact node src (List.mem_filter.mp hr).1

theorem answerIn_ready {zs : List Zone} (hz : ZonesValid zs) (qt : Nat) (cls : Fin (2^16))
    (fuel : Nat) (n : Name) (seen : List Name) (first : Option Bool) (hn : n.Valid) :
    ∀ r ∈ (answerIn zs qt cls fuel n seen first).answer, Ready r := by
  intro r hr
  exact ⟨answerIn_names hz qt cls fuel n seen first hn r hr,
    answerIn_content hz qt cls fuel n seen first r hr⟩

theorem negativeSoa_ready {z : Zone} (hz : z.Valid) : ∀ r ∈ negativeSoa z, Ready r := by
  intro r hr
  obtain ⟨source, hs, rfl⟩ := List.mem_map.mp hr
  have hsource := source_ready hz (List.mem_filter.mp hs).1
  split
  · exact ready_ttl hsource _ (Nat.min_le_left _ _)
  · exact hsource

theorem answerIn_authority_ready {zs : List Zone} (hz : ZonesValid zs) (qt : Nat) (cls : Fin (2^16)) :
    ∀ fuel n seen first r, r ∈ (answerIn zs qt cls fuel n seen first).authority → Ready r := by
  intro fuel
  induction fuel with
  | zero => intro n seen first r hr; cases hr
  | succ fuel ih =>
    intro n seen first r hr
    simp only [answerIn] at hr
    cases hb : bestZone zs n cls with
    | none => simp [hb] at hr
    | some z =>
      have hzv := hz.1 z (bestZone_mem hb)
      simp only [hb] at hr
      split at hr
      · exact source_ready hzv (List.mem_filter.mp (List.mem_filter.mp (List.mem_filter.mp hr).1).1).1
      · split at hr
        · exact negativeSoa_ready hzv r hr
        · split at hr
          · split at hr
            · cases hr
            · split at hr
              · cases hr
              · exact ih _ _ _ r hr
          · split at hr
            · exact negativeSoa_ready hzv r hr
            · cases hr

theorem authorityPlan_answer_ready {zs : List Zone} (hz : ZonesValid zs) (fuel : Nat)
    (qn : Dns.Question) (hn : qn.qname.Valid) :
    ∀ r ∈ (authorityPlan zs fuel qn).answer, Ready r := by
  unfold authorityPlan
  split
  · intro r hr
    obtain ⟨plan, hp, hr⟩ := List.mem_flatMap.mp (mem_distinct hr)
    obtain ⟨cls, _, rfl⟩ := List.mem_map.mp hp
    exact answerIn_ready hz _ _ _ _ _ _ hn r hr
  · exact answerIn_ready hz _ _ _ _ _ _ hn

theorem authorityPlan_authority_ready {zs : List Zone} (hz : ZonesValid zs) (fuel : Nat)
    (qn : Dns.Question) : ∀ r ∈ (authorityPlan zs fuel qn).authority, Ready r := by
  unfold authorityPlan
  split
  · intro r hr
    obtain ⟨plan, hp, hr⟩ := List.mem_flatMap.mp (mem_distinct hr)
    obtain ⟨cls, _, rfl⟩ := List.mem_map.mp hp
    exact answerIn_authority_ready hz _ _ _ _ _ _ r hr
  · exact answerIn_authority_ready hz _ _ _ _ _ _

theorem localAddresses_ready {zs : List Zone} (hz : ZonesValid zs) (n : Name)
    (cls : Fin (2^16)) (hn : n.Valid) : ∀ r ∈ localAddresses zs n cls, Ready r := by
  intro r hr
  obtain ⟨type, _, hr⟩ := List.mem_flatMap.mp hr
  let auth : List RR := match bestZone zs n cls with
    | some z => if z.authoritative n then
        match z.source n with
        | none => []
        | some src => (selected z.eligible src type cls).map fun r => { r with name := n }
      else []
    | none => []
  let glue := zs.map fun z =>
        if z.eligible.any (fun ns => ns.type.val == 2 && (z.cutFor ns.name).isSome &&
          match ns.rdata with | .ns target => sameName target n | _ => false)
        then selected z.eligible n type cls else []
  change r ∈ (if !auth.isEmpty then distinct auth else
    (glue.find? fun set => !set.isEmpty).getD []) at hr
  by_cases he : (!auth.isEmpty) = true
  · rw [ite_eq_left he] at hr
    have hm := mem_distinct hr
    dsimp [auth] at hm
    cases hb : bestZone zs n cls with
    | none => simp [hb] at hm
    | some z =>
      simp only [hb] at hm
      split at hm
      · split at hm
        · cases hm
        · obtain ⟨source, hs, rfl⟩ := List.mem_map.mp hm
          have hv := source_ready (hz.1 z (bestZone_mem hb))
            (List.mem_filter.mp (List.mem_filter.mp (List.mem_filter.mp hs).1).1).1
          exact ⟨hn, content_owner hv.2 n⟩
      · cases hm
  · rw [ite_eq_right he] at hr
    cases hf : glue.find? (fun set => !set.isEmpty) with
    | none => rw [hf] at hr; cases hr
    | some set =>
      rw [hf] at hr
      obtain ⟨z, hzm, he⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hf)
      rw [← he] at hr
      split at hr
      · exact source_ready (hz.1 z hzm)
          (List.mem_filter.mp (List.mem_filter.mp (List.mem_filter.mp hr).1).1).1
      · cases hr

theorem additionalTarget_valid {r : RR} (hw : RDataOnLoad r) {n : Name} {six : Bool}
    (ht : Dns.additionalTarget r = some (n, six)) : n.Valid := by
  have hv := Interface.rdataOnLoad_names_valid hw
  cases hd : r.rdata <;> simp_all [Dns.additionalTarget, Interface.RDataNamesValid]
  split at ht <;> simp_all

theorem availableAddresses_ready {zs : List Zone} (hz : ZonesValid zs) :
    ∀ r ∈ availableAddresses zs, Ready r := by
  intro r hr
  rcases List.mem_append.mp (mem_distinct hr) with hr | hr
  · obtain ⟨z, hzm, hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨source, hs, hr⟩ := List.mem_flatMap.mp hr
    exact localAddresses_ready hz source.name source.rclass
      (source_ready (hz.1 z hzm) hs).1 r hr
  · obtain ⟨z, hzm, hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨source, hs, hr⟩ := List.mem_flatMap.mp hr
    cases ht : Dns.additionalTarget source with
    | none => simp [ht] at hr
    | some target =>
      obtain ⟨n, six⟩ := target
      simp only [ht] at hr
      exact localAddresses_ready hz n source.rclass
        (additionalTarget_valid (source_ready (hz.1 z hzm) (List.mem_filter.mp hs).1).2.1 ht) r hr

theorem decode_srv_shape {b : Dns.Bytes} {s e : Nat} {rd : Dns.RData} {tbl tbl' : Dns.Table}
    (hl : e ≤ b.length)
    (h : Dns.decodeExtension b false tbl .srv s e = .ok (rd, tbl')) :
    ∃ fixed n, rd = .fields fixed [n] [] ∧ fixed.length = 6 := by
  simp only [Dns.decodeExtension, Dns.extensionLayout, Dns.decodeRDataNames,
    bind, Except.bind, pure, Except.pure, Bool.false_and] at h
  repeat' first | split at h | cases h
  all_goals
    rename_i hbound discarded value hnames discardedEnd valueEnd hend
    first | cases hbound | skip
  all_goals
    simp only [Bool.false_eq_true, ite_false] at hnames
    cases hn : Dns.decodeName b [] e (s + 6) with
    | error _ => simp [hn] at hnames
    | ok value =>
      obtain ⟨n, p, entries⟩ := value
      simp only [hn, Except.ok.injEq] at hnames
      cases hnames
      simp only [Dns.expectEnd] at hend
      split at hend
      · rename_i hp
        refine ⟨Dns.slice b s 6, n, ?_, ?_⟩
        · simp [Dns.slice, hp]
        · have h6 : s + 6 ≤ b.length := by omega
          simp [Dns.slice, List.length_take, List.length_drop]
          omega
      · cases hend

theorem srv_shape {r : RR} (hw : RDataOnLoad r) (ht : r.type.val = 33) :
    ∃ fixed n, r.rdata = .fields fixed [n] [] ∧ fixed.length = 6 ∧ n.Valid := by
  have hf : Dns.rdataFormat r.type.val r.rclass.val = .srv := by rw [ht]; rfl
  have hd := hw.2
  simp only [hf, Dns.decodeRData] at hd
  cases he : Dns.decodeExtension (flatRData r.rdata) false [] .srv 0 (flatRData r.rdata).length with
  | error _ => simp [he] at hd
  | ok p =>
    obtain ⟨rd, tbl⟩ := p
    have heq : rd = r.rdata := by simpa [he] using hd
    obtain ⟨fixed, n, hrd, hlen⟩ := decode_srv_shape (Nat.le_refl _) he
    have hshape := heq.symm.trans hrd
    refine ⟨fixed, n, hshape, hlen, ?_⟩
    simpa [hshape, Interface.RDataNamesValid] using Interface.rdataOnLoad_names_valid hw

#print axioms srv_shape
#print axioms availableAddresses_ready
#print axioms authorityPlan_answer_ready
#print axioms authorityPlan_authority_ready

end DnsEngine.AnswerWellformed
