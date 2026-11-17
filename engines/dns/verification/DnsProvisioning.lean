import DnsAuthority

namespace DnsEngine.Provisioning

open Dns (Name RR RData)
open DnsEngine.Semantics
open DnsEngine.Authority

theorem zone_cname_exclusive {z : Zone} (hz : z.Valid) : Dns.CnameExclusive z.records := by
  intro a ha ht b hb hname hclass
  have haclass := (hz.2.2.2.2.2.1 a ha).2.2.1
  have hmem : b ∈ atName z.records a.name z.rclass := by
    apply List.mem_filter.mpr
    exact ⟨hb, by simp [(sameName_iff _ _).mpr hname, hclass.trans haclass]⟩
  rcases hz.2.2.2.2.2.2.2.2.1 a ha ht b hmem with he | h24 | h25 | h30 | h46 | h47
  · subst b
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ht, rfl⟩))))
  · exact Or.inl h24
  · exact Or.inr (Or.inl h25)
  · exact Or.inr (Or.inr (Or.inl h30))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h46)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h47))))

theorem decodeCname_shape {b : Dns.Bytes} {opq : Bool} {tbl : Dns.Table} {s e : Nat}
    {rd : RData} {tbl' : Dns.Table}
    (h : Dns.decodeRData b opq tbl .cname s e = .ok (rd, tbl')) : ∃ n, rd = .cname n := by
  simp only [Dns.decodeRData, bind, Except.bind, pure, Except.pure] at h
  repeat' first | split at h | cases h
  all_goals exact ⟨_, rfl⟩

theorem cname_source_target {r : RR} (hw : RDataOnLoad r) (ht : r.type.val = 5) :
    ∃ n, r.rdata = .cname n := by
  have hf : Dns.rdataFormat r.type.val r.rclass.val = .cname := by rw [ht]; rfl
  have hd := hw.2
  rw [hf] at hd
  cases he : Dns.decodeRData (flatRData r.rdata) false [] .cname 0 (flatRData r.rdata).length with
  | error _ => simp [he] at hd
  | ok p =>
    obtain ⟨rd, tbl⟩ := p
    have heq : rd = r.rdata := by simpa [he] using hd
    rw [← heq]
    exact decodeCname_shape he

theorem cname_target_not_none {rs : List RR} {r : RR} {target : Name}
    (hr : r ∈ rs) (ht : r.type.val = 5) (hd : r.rdata = .cname target) :
    cnameTarget rs ≠ none := by
  intro hnone
  have h := List.findSome?_eq_none_iff.mp hnone r hr
  simp [hd, ht] at h

theorem zones_targets_not_aliases {zs : List Zone} (hz : ZonesValid zs) :
    Dns.TargetsNotAliases (zs.flatMap (·.records)) := by
  intro a ha
  obtain ⟨za, hza, ha⟩ := List.mem_flatMap.mp ha
  have noAlias (n : Name)
      (hdata : a.rdata = .ptr n ∨ a.rdata = .ns n ∨ ∃ p, a.rdata = .mx p n) :
      ¬ Dns.isAlias (zs.flatMap (·.records)) n a.rclass := by
    rintro ⟨c, hc, ht, hn, hclass⟩
    obtain ⟨zc, hzc, hc⟩ := List.mem_flatMap.mp hc
    have hnone := hz.2.2 za hza zc hzc a ha n hdata
    have hw := (hz.1 zc hzc).2.2.2.2.2.1 c hc
    obtain ⟨target, hd⟩ := cname_source_target hw.2.2.2.2.2.2.2 ht
    apply cname_target_not_none (target := target) _ ht hd hnone
    apply List.mem_filter.mpr
    exact ⟨hc, by simp [(sameName_iff _ _).mpr hn, hclass]⟩
  exact ⟨fun n hd => noAlias n (Or.inr (Or.inl hd)),
    fun n hd => noAlias n (Or.inl hd), fun p n hd => noAlias n (Or.inr (Or.inr ⟨p, hd⟩))⟩

theorem decodeRData_soa_format {b : Dns.Bytes} {opq : Bool} {tbl : Dns.Table}
    {fmt : Dns.RDataFormat} {s e : Nat} {tbl' : Dns.Table}
    {mn rn : Name} {serial refresh retry expire minimum : Fin (2^32)}
    (h : Dns.decodeRData b opq tbl fmt s e =
      .ok (.soa mn rn serial refresh retry expire minimum, tbl')) : fmt = .soa := by
  cases fmt
  case soa => rfl
  all_goals simp only [Dns.decodeRData, bind, Except.bind, pure, Except.pure] at h
  all_goals first
    | obtain ⟨fixed, names, suffix, hf⟩ := decodeExtension_fields h; cases hf
    | skip
  all_goals repeat' first | split at h | cases h

theorem rdataFormat_soa_type {type cls : Nat} (h : Dns.rdataFormat type cls = .soa) : type = 6 := by
  have ite_equal (p : Prop) [Decidable p] (left right result : Dns.RDataFormat) :
      (if p then left else right) = result ↔ (p ∧ left = result) ∨ (¬ p ∧ right = result) := by
    by_cases hp : p <;> simp [hp]
  simp [Dns.rdataFormat, ite_equal, Dns.RRType.soa] at h
  by_cases hs : type = 6
  · exact hs
  · simp [hs, ite_equal] at h

theorem soa_source_type {r : RR} (hw : RDataOnLoad r)
    {mn rn : Name} {serial refresh retry expire minimum : Fin (2^32)}
    (hr : r.rdata = .soa mn rn serial refresh retry expire minimum) : r.type.val = 6 := by
  have hd := hw.2
  cases he : Dns.decodeRData (flatRData r.rdata) false []
      (Dns.rdataFormat r.type.val r.rclass.val) 0 (flatRData r.rdata).length with
  | error _ => simp [he] at hd
  | ok p =>
    obtain ⟨rd, tbl⟩ := p
    have hrd : rd = r.rdata := by simpa [he] using hd
    rw [hrd, hr] at he
    exact rdataFormat_soa_type (decodeRData_soa_format he)

theorem zone_soa_mname_from_primary {z : Zone} (hz : z.Valid)
    (hprimary : sameName z.primary z.origin = false) :
    Dns.SoaMnameRule (protocolZone z) z.primary z.records := by
  intro r hr _ mn rn serial refresh retry expire minimum hd
  have ht := soa_source_type (hz.2.2.2.2.2.1 r hr).2.2.2.2.2.2.2 hd
  obtain ⟨soa, hs, _, mn', rn', serial', refresh', retry', expire', minimum', hsoa, hmn⟩ :=
    hz.2.2.2.2.1
  have hm : r ∈ z.records.filter (fun r => r.type.val == 6) := by simp [hr, ht]
  rw [hs, List.mem_singleton] at hm
  subst r
  rw [hsoa] at hd
  cases hd
  have he := (sameName_iff _ _).mp hmn
  refine ⟨he, ?_⟩
  intro hbad
  have hp : Dns.Name.Equiv z.primary z.origin := he.symm.trans hbad
  have hp' := (sameName_iff _ _).mpr hp
  rw [hprimary] at hp'
  cases hp'

theorem zone_soa_mname {z : Zone} (hz : z.Valid) :
    Dns.SoaMnameRule (protocolZone z) z.primary z.records :=
  zone_soa_mname_from_primary hz hz.2.2.2.2.2.2.2.2.2.2.2

def originPrimary : Name := [[101]]
def originSoa : RR := ⟨originPrimary, 6, 1, 60,
  .soa originPrimary originPrimary 1 60 30 600 30⟩
def originNs : RR := ⟨originPrimary, 2, 1, 60, .ns originPrimary⟩
def originAddress : RR := ⟨originPrimary, 1, 1, 60, .a 1⟩
def originPrimaryZone : Zone := ⟨originPrimary, 1, originPrimary, [originSoa, originNs, originAddress]⟩

/-- The old check equated MNAME to the configured primary even when both
were the zone origin. The repaired load contract rejects that case. -/
theorem origin_primary_rejected :
    ¬ originPrimaryZone.Valid ∧
    ¬ Dns.SoaMnameRule (protocolZone originPrimaryZone) originPrimary originPrimaryZone.records := by
  refine ⟨?_, ?_⟩
  · intro hz
    have h := hz.2.2.2.2.2.2.2.2.2.2.2
    exact absurd h (by decide)
  · intro h
    have hp := h originSoa (by decide) rfl originPrimary originPrimary 1 60 30 600 30 rfl
    exact hp.2 rfl

theorem provisioning_rules {zs : List Zone} (hz : ZonesValid zs) :
    (∀ z ∈ zs, Dns.CnameExclusive z.records ∧
      Dns.SoaMnameRule (protocolZone z) z.primary z.records) ∧
    Dns.TargetsNotAliases (zs.flatMap (·.records)) :=
  ⟨fun z hzmem => ⟨zone_cname_exclusive (hz.1 z hzmem), zone_soa_mname (hz.1 z hzmem)⟩,
    zones_targets_not_aliases hz⟩

#print axioms zone_cname_exclusive
#print axioms zones_targets_not_aliases
#print axioms zone_soa_mname
#print axioms origin_primary_rejected
#print axioms provisioning_rules

end DnsEngine.Provisioning
