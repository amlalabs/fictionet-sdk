import DnsAuthority
import DnsDecodedNames

namespace DnsEngine.AnswerData

open Dns (Name RR Message)
open DnsEngine.Semantics DnsEngine.Authority

/-- Nonempty authority accompanies only a CNAME prefix, never terminal
positive data. This is a property of every actual authority selection. -/
theorem answerIn_authority_cnames (zs : List Zone) (qt : Nat) (cls : Fin (2^16)) :
    ∀ fuel n seen first, (answerIn zs qt cls fuel n seen first).authority ≠ [] →
      ∀ r ∈ (answerIn zs qt cls fuel n seen first).answer, r.type.val = 5 := by
  intro fuel
  induction fuel with
  | zero => intro n seen first ha; exact (ha rfl).elim
  | succ fuel ih =>
    intro n seen first ha r hr
    simp only [answerIn] at ha hr
    split at hr
    · cases hr
    · rename_i z hb
      split at hr
      · cases hr
      · rename_i hc
        split at hr
        · cases hr
        · rename_i src hsrc
          split at hr
          · rename_i target htarget
            split at hr
            · rename_i hqt
              simp [hb, hc, hsrc, htarget, hqt] at ha
            · rename_i hqt
              split at hr
              · cases hr
              · rename_i hloop
                rcases List.mem_append.mp hr with hr | hr
                · simpa using (List.mem_filter.mp hr).2
                · apply ih _ _ _ _ r hr
                  simpa [hb, hc, hsrc, htarget, hqt, hloop] using ha
          · rename_i htarget
            by_cases he : (((atName z.eligible src cls).map fun r => { r with name := n }).filter
                (fun r => decide (Dns.QuestionSelectsType qt r.type.val))).isEmpty = true
            · have hempty := List.isEmpty_iff.mp he
              rw [hempty] at hr
              cases hr
            · simp [hb, hc, hsrc, htarget, he] at ha

theorem selected_ns_type {rs : List RR} {n : Name} {cls : Fin (2^16)} {r : RR}
    (hr : r ∈ selected rs n 2 cls) : r.type.val = 2 := by
  have hs : Dns.QuestionSelectsType 2 r.type.val := by simpa using (List.mem_filter.mp hr).2
  have ht : 2 = r.type.val := by
    simpa [Dns.QuestionSelectsType, Dns.RRType.any, Dns.RRType.mailb, Dns.RRType.maila] using hs
  exact ht.symm

theorem answerIn_authority_type (zs : List Zone) (qt : Nat) (cls : Fin (2^16)) :
    ∀ fuel n seen first r, r ∈ (answerIn zs qt cls fuel n seen first).authority →
      r.type.val = 2 ∨ r.type.val = 6 := by
  intro fuel
  induction fuel with
  | zero => intro n seen first r hr; cases hr
  | succ fuel ih =>
    intro n seen first r hr
    simp only [answerIn] at hr
    split at hr
    · cases hr
    · split at hr
      · exact Or.inl (selected_ns_type hr)
      · split at hr
        · exact Or.inr (negativeSoa_type hr)
        · split at hr
          · split at hr
            · cases hr
            · split at hr
              · cases hr
              · exact ih _ _ _ r hr
          · split at hr
            · exact Or.inr (negativeSoa_type hr)
            · cases hr

theorem answerIn_sections_disjoint (zs : List Zone) (qt : Nat) (cls : Fin (2^16))
    (fuel : Nat) (n : Name) (seen : List Name) (first : Option Bool) :
    ∀ a ∈ (answerIn zs qt cls fuel n seen first).answer,
      ∀ b ∈ (answerIn zs qt cls fuel n seen first).authority, ¬ Dns.SameRRSet a b := by
  intro a ha b hb hsame
  have hnonempty := List.ne_nil_of_mem hb
  have hat := answerIn_authority_cnames zs qt cls fuel n seen first hnonempty a ha
  have hbt := answerIn_authority_type zs qt cls fuel n seen first b hb
  have heq := congrArg Fin.val hsame.2.2.1
  rcases hbt with hbt | hbt <;> omega

theorem negativeSoa_class {z : Zone} (hz : z.Valid) {r : RR} (hr : r ∈ negativeSoa z) :
    r.rclass = z.rclass := by
  obtain ⟨source, hs, rfl⟩ := List.mem_map.mp hr
  have hc := (hz.2.2.2.2.2.1 source (List.mem_filter.mp hs).1).2.2.1
  split <;> exact hc

theorem answerIn_authority_class {zs : List Zone} (hz : ZonesValid zs) (qt : Nat)
    (cls : Fin (2^16)) : ∀ fuel n seen first r,
      r ∈ (answerIn zs qt cls fuel n seen first).authority → r.rclass = cls := by
  intro fuel
  induction fuel with
  | zero => intro n seen first r hr; cases hr
  | succ fuel ih =>
    intro n seen first r hr
    simp only [answerIn] at hr
    cases hb : bestZone zs n cls with
    | none => simp [hb] at hr
    | some z =>
      have hzm := bestZone_mem hb
      have hcls := (bestZone_selected hb).2.1
      have neg {r : RR} (hm : r ∈ negativeSoa z) : r.rclass = cls :=
        (negativeSoa_class (hz.1 z hzm) hm).trans hcls
      simp only [hb] at hr
      split at hr
      · have hp := (List.mem_filter.mp (List.mem_filter.mp hr).1).2
        simp only [Bool.and_eq_true, beq_iff_eq] at hp
        exact hp.2
      · split at hr
        · exact neg hr
        · split at hr
          · split at hr
            · cases hr
            · split at hr
              · cases hr
              · exact ih _ _ _ r hr
          · split at hr
            · exact neg hr
            · cases hr

theorem authorityPlan_authority_type (zs : List Zone) (fuel : Nat) (qn : Dns.Question) :
    ∀ r ∈ (authorityPlan zs fuel qn).authority, r.type.val = 2 ∨ r.type.val = 6 := by
  unfold authorityPlan
  split
  · intro r hr
    obtain ⟨plan, hp, hr⟩ := List.mem_flatMap.mp (mem_distinct hr)
    obtain ⟨cls, _, rfl⟩ := List.mem_map.mp hp
    exact answerIn_authority_type _ _ _ _ _ _ _ r hr
  · exact answerIn_authority_type _ _ _ _ _ _ _

theorem authorityPlan_sections_disjoint {zs : List Zone} (hz : ZonesValid zs)
    (fuel : Nat) (qn : Dns.Question) :
    ∀ a ∈ (authorityPlan zs fuel qn).answer, ∀ b ∈ (authorityPlan zs fuel qn).authority,
      ¬ Dns.SameRRSet a b := by
  unfold authorityPlan
  split
  · intro a ha b hb hsame
    obtain ⟨pa, hpa, ha⟩ := List.mem_flatMap.mp (mem_distinct ha)
    obtain ⟨cla, _, rfl⟩ := List.mem_map.mp hpa
    obtain ⟨pb, hpb, hb⟩ := List.mem_flatMap.mp (mem_distinct hb)
    obtain ⟨clb, _, rfl⟩ := List.mem_map.mp hpb
    have haClass := answerIn_classes _ _ _ _ _ _ a ha
    have hbClass := answerIn_authority_class hz _ _ _ _ _ _ b hb
    have heq : cla = clb := haClass.symm.trans (hsame.2.1.trans hbClass)
    rw [← heq] at hb
    exact answerIn_sections_disjoint _ _ _ _ _ _ _ a ha b hb hsame
  · exact answerIn_sections_disjoint _ _ _ _ _ _ _

#print axioms authorityPlan_authority_type
#print axioms authorityPlan_sections_disjoint

end DnsEngine.AnswerData
