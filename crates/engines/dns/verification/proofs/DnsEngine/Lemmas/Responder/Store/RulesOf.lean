import DnsEngine.Lemmas.Responder.Store.Cuts
import DnsEngine.Lemmas.Responder.Store.ZoneShare

/-! # The rules of a zone from what it holds

`RulesSans.of_subset`: a zone that loses only NS RRs below its cuts keeps its
rules, and `cut_stays` its cuts. `rulesSans_soa_ns`: a zone that holds its SOA RR and NS RRs has them. -/

open DnsResponderRun
open DnsResponderStoreShare (StrictlyBelow)

namespace DnsResponderStore

/-- A cut stays when a zone loses RRs strictly below its cuts. -/
theorem cut_stays {origin : Dns.Name} {rs rs' : List Dns.RR} (hsub : ∀ r ∈ rs', r ∈ rs)
    (hgone : ∀ r ∈ rs, r ∉ rs' → ∃ c ∈ cutsOf origin rs, StrictlyBelow r.name c) {n : Dns.Name}
    (h : ∃ c ∈ cutsOf origin rs, Dns.Name.Equiv n c) : ∃ c ∈ cutsOf origin rs', Dns.Name.Equiv n c := by
  obtain ⟨⟨q, hq⟩, hall⟩ := (mem_cutsOf_iff origin rs n).mp h
  refine (mem_cutsOf_iff origin rs' n).mpr ⟨⟨q, { hq with mem := ?_ }⟩, fun r hr => hall r (hsub r hr)⟩
  by_contra hno
  obtain ⟨c, hc, hqc⟩ := hgone q hq.mem hno
  obtain ⟨r, hr⟩ := (cutsOf_source origin rs).source c hc
  obtain rfl := hr.name_eq
  exact hqc.2 (eqv_trans hq.equiv (hall r hr.mem hr.ns hr.below hr.ne_origin
    (below_congr hq.equiv (eqv_refl _) hqc.1)))

/-- The rules but the apex NS RRs after a zone lost NS RRs strictly below its
cuts. -/
theorem RulesSans.of_subset {origin : Dns.Name} {cls : Fin (2 ^ 16)} {rs rs' : List Dns.RR}
    (h : RulesSans ⟨origin, cutsOf origin rs⟩ cls rs) (hvalid : ∀ r ∈ rs, Dns.Name.Valid r.name)
    (hsub : ∀ r ∈ rs', r ∈ rs) (hns : ∀ r ∈ rs, r ∉ rs' → r.type.val = Dns.RRType.ns)
    (hgone : ∀ r ∈ rs, r ∉ rs' → ∃ c ∈ cutsOf origin rs, StrictlyBelow r.name c) :
    RulesSans ⟨origin, cutsOf origin rs'⟩ cls rs' := by
  have hs := h.structure_sans
  have hnxt : Dns.ZoneNxtUnique rs' := fun a ha hat b hb => hs.nxt_unique a (hsub a ha) hat b (hsub b hb)
  refine {
    structure_sans := structureSans_of origin cls rs' hs.origin_valid ?_
      (fun r hr => ⟨hvalid r (hsub r hr), (h.in_zone r (hsub r hr)).1⟩) hnxt
      fun d hd hdc hdt => cut_stays hsub hgone (hs.ds_at_cut d (hsub d hd) hdc hdt)
    cname_exclusive := fun a ha hat b hb => h.cname_exclusive a (hsub a ha) hat b (hsub b hb)
    dname_rules := fun d hd hdt => ⟨fun r hr => (h.dname_rules d (hsub d hd) hdt).1 r (hsub r hr),
      fun d' hd' => (h.dname_rules d (hsub d hd) hdt).2 d' (hsub d' hd')⟩
    ttls_uniform := ⟨hnxt, fun a ha b hb => h.ttls_uniform.2 a (hsub a ha) b (hsub b hb)⟩
    in_zone := fun r hr => h.in_zone r (hsub r hr) }
  obtain ⟨x, hx⟩ := hs.soa
  refine ⟨x, { mem := ?_, owner := hx.owner, rclass := hx.rclass, type := hx.type,
               unique := fun r hr hb => hx.unique r (hsub r hr) ⟨hb.1, fun c hc hrc => ?_⟩ }⟩
  · by_contra hno
    have := hns x hx.mem hno
    rw [hx.type] at this
    simp [Dns.RRType.ns, Dns.RRType.soa] at this
  · obtain ⟨c', hc', he⟩ := cut_stays hsub hgone ⟨c, hc, eqv_refl _⟩
    exact hb.2 c' hc' (below_congr (eqv_refl _) he hrc)

/-- An SOA or NS RR of a zone with this origin and CLASS. -/
structure SoaOrNs (origin : Dns.Name) (cls : Fin (2 ^ 16)) (r : Dns.RR) : Prop where
  valid : Dns.Name.Valid r.name
  rclass : r.rclass = cls
  below : Dns.Name.AtOrBelow r.name origin
  type : r.type.val = Dns.RRType.soa ∨ r.type.val = Dns.RRType.ns

/-- The rules but the apex NS RRs of a zone holding its SOA RR and NS RRs. -/
theorem rulesSans_soa_ns {origin : Dns.Name} {cls : Fin (2 ^ 16)} {rs : List Dns.RR}
    (hv : Dns.Name.Valid origin) (hsoa : ∃ x, SoaRR ⟨origin, cutsOf origin rs⟩ cls rs x)
    (hrr : ∀ r ∈ rs, SoaOrNs origin cls r)
    (httl : ∀ a ∈ rs, ∀ b ∈ rs, Dns.SameRRSet a b → a.ttlRaw = b.ttlRaw) :
    RulesSans ⟨origin, cutsOf origin rs⟩ cls rs := by
  have hno : ∀ r ∈ rs, ∀ k, r.type.val = k → k = 6 ∨ k = 2 := fun r hr k hk => hk ▸ (hrr r hr).type
  have hnxt : Dns.ZoneNxtUnique rs := fun a ha hat => absurd (hno a ha _ hat) (by omega)
  exact {
    structure_sans := structureSans_of origin cls rs hv hsoa (fun r hr => ⟨(hrr r hr).valid, (hrr r hr).rclass⟩)
      hnxt fun d hd _ hdt => absurd (hno d hd _ hdt) (by omega)
    cname_exclusive := fun a ha hat => absurd (hno a ha _ hat) (by simp [Dns.RRType.cname])
    dname_rules := fun d hd hdt => absurd (hno d hd _ hdt) (by omega)
    ttls_uniform := ⟨hnxt, httl⟩
    in_zone := fun r hr => ⟨(hrr r hr).rclass, (hrr r hr).below⟩ }

end DnsResponderStore
