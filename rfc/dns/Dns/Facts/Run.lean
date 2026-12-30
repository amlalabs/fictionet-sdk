import Dns.Facts.ProtoSpec
import Dns.Spec.Run

section

namespace Dns.Run
open TimersSpec
open Dns.Resolver

theorem LookupOk.result_of_used_answer {p : Requestor} {l : Lookup} (lookup : LookupOk p l)
    (i j : Nat) (q r : Message) (used : l.used = some i) (answer : l.Answers p.opq i j q r) :
    ∃ res, l.result = some res ∧ GeneralLookupResultRecommended l.question r res := by
  unfold LookupOk at lookup
  iterate 14 (replace lookup := lookup.2)
  exact lookup.1 i j q r used answer

theorem LookupOk.negative_cache_update {p : Requestor} {l : Lookup} (lookup : LookupOk p l)
    {i j : Nat} {q r : Message} (used : l.used = some i) (answer : l.Answers p.opq i j q r) :
    NegativeCacheUpdate p.caching l.now l.negative.1 q r l.negative.2 := by
  unfold LookupOk at lookup
  iterate 16 (replace lookup := lookup.2)
  exact (lookup.1 i used j q r answer).2

/-- A query that asks for no AXFR meets `AxfrAnswerOk`, whatever the
response. -/
theorem axfrAnswerOk_of_not {q full : Message}
    (h : ∀ qn ∈ q.question, qn.qtype.val ≠ RRType.axfr) : AxfrAnswerOk q full :=
  fun ⟨qn, hm, hq⟩ => absurd hq (h qn hm)

/-- `RcodeOfLastName` binds only NXDOMAIN and YXDOMAIN. -/
theorem rcodeOfLastName_of_not {zones : List (Zone × Fin (2 ^ 16) × List RR)} {blocked : List Name} {q full : Message}
    (nx : full.rcode ≠ Rcode.nxDomain) (yx : full.rcode ≠ Rcode.yxDomain) : RcodeOfLastName zones blocked q full :=
  ⟨(absurd · nx), (absurd · yx)⟩

/-- `DsAtCutRules` binds only a DS query in the zone's class. -/
theorem dsAtCutRules_of_class {z : Zone} {cls : Fin (2 ^ 16)} {configured : List RR} {q full : Message}
    (h : ∀ qn ∈ q.question, qn.qtype.val = 43 → qn.qclass ≠ cls) :
    DsAtCutRules z cls configured q full :=
  fun qn hqn ht hc => absurd hc (h qn hqn ht)

/-- `DsAtCutRules` binds only a DS query. -/
theorem dsAtCutRules_of_type {z : Zone} {cls : Fin (2 ^ 16)} {configured : List RR} {q full : Message}
    (h : ∀ qn ∈ q.question, qn.qtype.val ≠ 43) : DsAtCutRules z cls configured q full :=
  fun qn hqn ht => absurd ht (h qn hqn)

/-- `DsAtCutRules` binds only at a cut: a zone without cuts meets it. -/
theorem dsAtCutRules_of_no_cuts {z : Zone} {cls : Fin (2 ^ 16)} {configured : List RR} {q full : Message}
    (h : z.cuts = []) : DsAtCutRules z cls configured q full := by
  intro _ _ _ _ _ _ c hc
  rw [h] at hc
  cases hc

/-- `ReferralRules` binds only below a cut: a zone without cuts meets it. -/
theorem referralRules_of_no_cuts {zones : List (Zone × Fin (2 ^ 16) × List RR)} {q full : Message}
    {z : Zone × Fin (2 ^ 16) × List RR} (h : z.1.cuts = []) : ReferralRules zones q full z := by
  intro _ _ _ _ _ _ c hc
  rw [h] at hc
  cases hc

/-- `ReferralRules` binds only below a cut that no other served zone takes over at: a zone whose cuts are origins of served zones meets it. -/
theorem referralRules_of_served {zones : List (Zone × Fin (2 ^ 16) × List RR)} {q full : Message}
    {z : Zone × Fin (2 ^ 16) × List RR} (h : ∀ c ∈ z.1.cuts, ∃ p ∈ zones, p.2.1 = z.2.1 ∧ p.1.origin = c) :
    ReferralRules zones q full z := by
  intro _ _ _ _ _ _ c hc below _ noZone
  obtain ⟨p, held, rclass, rfl⟩ := h c hc
  exact absurd ⟨p, held, rclass, below, List.suffix_refl _⟩ noZone

/-- No DS question, no `ParentDsAt`. -/
theorem not_parentDsAt_of_type {zones : List (Zone × Fin (2 ^ 16) × List RR)} {q : Message}
    {z : Zone × Fin (2 ^ 16) × List RR} (h : ∀ qn ∈ q.question, qn.qtype.val ≠ 43) :
    ¬ ParentDsAt zones q z :=
  fun ⟨⟨qn, hqn, ht, _⟩, _⟩ => h qn hqn ht

/-- The zone rules without the skip (`parentDs` `False`) give them with any. -/
theorem zoneAnswerComplete_skip {z : Zone} {cls : Fin (2 ^ 16)} {configured : List RR} {q full : Message}
    (P : Prop) (h : ZoneAnswerComplete z cls configured q full) :
    ZoneAnswerComplete z cls configured q full P := by
  obtain ⟨hs, ha, h1, h2, h3, h4⟩ := h
  exact ⟨hs, ha, fun qn hqn hc n han hz => h1 qn hqn hc n han ⟨hz.1, fun h => h.1⟩,
    fun hr qn hqn hc h4 h5 n han hz => h2 hr qn hqn hc h4 h5 n han ⟨hz.1, fun h => h.1⟩,
    fun hr qn hqn hc n han hz => h3 hr qn hqn hc n han ⟨hz.1, fun h => h.1⟩,
    fun hr qn hqn hc n han hz => h4 hr qn hqn hc n han ⟨hz.1, fun h => h.1⟩⟩

theorem zoneWildcardRules_skip {z : Zone} {cls : Fin (2 ^ 16)} {configured : List RR} {q full : Message}
    (P : Prop) (h : ZoneWildcardRules z cls configured q full) :
    ZoneWildcardRules z cls configured q full P :=
  fun qn hqn hc n han hz => h qn hqn hc n han ⟨hz.1, fun h => h.1⟩

theorem negativeSoaTtl_skip {z : Zone} {configured : List RR} {q full : Message}
    (P : Prop) (h : NegativeSoaTtl z configured q full) : NegativeSoaTtl z configured q full P :=
  fun s hs ht he hn ⟨qn, hqn, hc, n, han, hz, hcn⟩ =>
    h s hs ht he hn ⟨qn, hqn, hc, n, han, ⟨hz.1, fun h => h.1⟩, hcn⟩

/-- `ServedZoneRules` from the zone's three answer rules (without the skip),
`DsAtCutRules` and `ReferralRules`. -/
theorem servedZoneRules_of {zones : List (Zone × Fin (2 ^ 16) × List RR)} {q full : Message}
    {z : Zone × Fin (2 ^ 16) × List RR}
    (h : ZoneAnswerComplete z.1 z.2.1 z.2.2 q full ∧ ZoneWildcardRules z.1 z.2.1 z.2.2 q full ∧
      NegativeSoaTtl z.1 z.2.2 q full)
    (hds : DsAtCutRules z.1 z.2.1 z.2.2 q full) (href : ReferralRules zones q full z) : ServedZoneRules zones q full z :=
  ⟨zoneAnswerComplete_skip _ h.1, zoneWildcardRules_skip _ h.2.1, negativeSoaTtl_skip _ h.2.2, hds, href⟩

/-- Full `ZoneAnswerComplete` (`minimalAny := false`) implies `minimalAny` for
any choice of `minimalAny`. -/
theorem zoneAnswerComplete_minimalAny {z : Zone} {cls : Fin (2 ^ 16)} {configured : List RR}
    {q full : Message} {P : Prop} (minimalAny : Bool)
    (h : ZoneAnswerComplete z cls configured q full P false) :
    ZoneAnswerComplete z cls configured q full P minimalAny := by
  cases minimalAny with
  | false => exact h
  | true =>
    obtain ⟨hs, ha, h1, h2, h3, h4⟩ := h
    refine ⟨hs, ha, h1, h2, ?_, h4⟩
    intro hr qn hqn hc n han hz ht
    have hfull := h3 hr qn hqn hc n han hz ht
    by_cases hany : qn.qtype.val = RRType.any
    · simp only [Bool.true_and, beq_iff_eq, hany, ↓reduceIte]
      rintro ⟨a, ha, hcl, hnm, _⟩
      refine ⟨a.type.val, ⟨a, ha, hcl, hnm, rfl⟩, fun b hb hbcl hbnm hbt => ?_⟩
      exact hfull b hb hbcl hbnm (by rw [hany]; right; left; rfl)
    · simp only [Bool.true_and, beq_iff_eq, hany, ↓reduceIte]
      exact hfull

/-- Full `ZoneWildcardRules` (`minimalAny := false`) implies `minimalAny` for
any choice of `minimalAny`. -/
theorem zoneWildcardRules_minimalAny {z : Zone} {cls : Fin (2 ^ 16)} {configured : List RR}
    {q full : Message} {P : Prop} (minimalAny : Bool)
    (h : ZoneWildcardRules z cls configured q full P false) :
    ZoneWildcardRules z cls configured q full P minimalAny := by
  cases minimalAny with
  | false => exact h
  | true =>
    intro qn hqn hc n han hz
    obtain ⟨hd, hab, hex⟩ := h qn hqn hc n han hz
    refine ⟨hd, fun hne hnd => ?_, hex⟩
    obtain ⟨hnx, hsyn, hbes, hcn, hno⟩ := hab hne hnd
    refine ⟨hnx, ?_, hbes, hcn, hno⟩
    intro src hws hr
    have hfull := hsyn src hws hr
    by_cases hany : qn.qtype.val = RRType.any
    · simp only [Bool.true_and, beq_iff_eq, hany, ↓reduceIte]
      rintro ⟨a, ha, hcl, hnm, _, _⟩
      refine ⟨a.type.val, ⟨a, ha, hcl, hnm, rfl⟩, fun b hb hbcl hbnm hbt => ?_⟩
      refine hfull b hb hbcl hbnm (Or.inl (by rw [hany]; right; left; rfl)) ?_
      intro _ hB
      obtain ⟨hbt', _⟩ := hB
      rw [hany] at hbt'
      exact absurd hbt' (by decide)
    · simp only [Bool.true_and, beq_iff_eq, hany, ↓reduceIte]
      exact hfull

/-- Full `ServedZoneRules` (`minimalAny := false`) implies `ServedZoneRules` for
any choice of `minimalAny`. -/
theorem servedZoneRules_minimalAny {zones : List (Zone × Fin (2 ^ 16) × List RR)} {q full : Message}
    {z : Zone × Fin (2 ^ 16) × List RR} (minimalAny : Bool)
    (h : ServedZoneRules zones q full z false) :
    ServedZoneRules zones q full z minimalAny :=
  ⟨zoneAnswerComplete_minimalAny minimalAny h.1,
    zoneWildcardRules_minimalAny minimalAny h.2.1, h.2.2⟩

/-- Every RR of a CNAME chain is a CNAME. -/
theorem cnameChainFrom_cname {cls : Fin (2 ^ 16)} :
    ∀ {start : Name} {l : List RR}, CnameChainFrom cls start l → ∀ r ∈ l, r.type.val = RRType.cname
  | _, [], _, _, hr => by cases hr
  | _, _ :: _, ⟨ht, _, _, _, _, hrest⟩, r, hr => by
      rcases List.mem_cons.mp hr with rfl | hr
      · exact ht
      · exact cnameChainFrom_cname hrest r hr

/-- `CnameLoopSignalledRecommended` holds when no CNAME of the answer points
at the owner of a CNAME of the answer: the answer holds no CNAME loop. -/
theorem cnameLoopSignalled_of_targets {q full : Message}
    (h : ∀ a ∈ full.answer, ∀ b ∈ full.answer, a.type.val = RRType.cname →
      b.type.val = RRType.cname → ∀ t, a.rdata = .cname t → ¬ Name.Equiv b.name t) :
    CnameLoopSignalledRecommended q full := by
  intro qn _ _ _ ⟨chain, last, t, hmem, hch, hlt, r, hr, hrt⟩ _
  have hl : last ∈ chain ++ [last] := List.mem_append_right _ (List.mem_singleton_self _)
  exact h last (hmem last hl) r (hmem r hr) (cnameChainFrom_cname hch last hl)
    (cnameChainFrom_cname hch r hr) t hlt hrt

/-- `CnameLoopSignalledRecommended` holds when the answer's one CNAME `c`
does not point at its own owner. -/
theorem cnameLoopSignalled_of_one {q full : Message} {c : RR} {t0 : Name}
    (hc : ∀ r ∈ full.answer, r.type.val = RRType.cname → r = c) (hrd : c.rdata = .cname t0)
    (hne : ¬ Name.Equiv c.name t0) : CnameLoopSignalledRecommended q full :=
  cnameLoopSignalled_of_targets fun a ha b hb hat hbt t ht => by
    rw [hc a ha hat, hrd] at ht
    cases ht
    rw [hc b hb hbt]
    exact hne

/-- `CnameLoopSignalledRecommended` holds when the answer holds no CNAME. -/
theorem cnameLoopSignalled_of_no_cname {q full : Message}
    (h : ∀ r ∈ full.answer, r.type.val ≠ RRType.cname) : CnameLoopSignalledRecommended q full :=
  cnameLoopSignalled_of_targets fun a ha _ _ hat _ _ _ => absurd hat (h a ha)

end Dns.Run

end
