import DnsEngine.Lemmas.Responder.Store.RulesOf

/-! # Which names stay cuts when a zone changes

`cut_snoc`: one more RR changes whether an owner is a cut only for the
owners at or below a new cut. `cut_still`: a zone that loses RRs strictly
below its cuts has the same cuts. -/

open DnsResponderRun

set_option autoImplicit false

namespace DnsResponderStore

/-- One more RR `x` leaves the owner of an NS RR a cut, or no cut, unless it
makes its own owner a cut at or above it. -/
theorem cut_snoc {origin : Dns.Name} {rs : List Dns.RR} {r x : Dns.RR} (mem : r ∈ rs) (ns : r.type.val = Dns.RRType.ns)
    (far : ¬ (Dns.Name.AtOrBelow r.name x.name ∧ ∃ c ∈ cutsOf origin (rs ++ [x]), Dns.Name.Equiv x.name c)) :
    (∃ c ∈ cutsOf origin (rs ++ [x]), Dns.Name.Equiv r.name c) ↔ ∃ c ∈ cutsOf origin rs, Dns.Name.Equiv r.name c := by
  rw [mem_cutsOf_iff origin (rs ++ [x]) r.name, mem_cutsOf_iff origin rs r.name]
  constructor
  · rintro ⟨⟨q, hq⟩, top⟩
    exact ⟨⟨r, { mem, ns, below := below_congr hq.equiv (eqv_refl _) hq.below,
                 ne_origin := fun he => hq.ne_origin (eqv_trans hq.equiv he), equiv := eqv_refl _ }⟩,
      fun a ha => top a (List.mem_append_left _ ha)⟩
  · rintro ⟨⟨q, hq⟩, top⟩
    refine ⟨⟨q, { hq with mem := List.mem_append_left _ hq.mem }⟩, fun a ha hat hab hao le => ?_⟩
    rcases List.mem_append.mp ha with ha | ha
    · exact top a ha hat hab hao le
    obtain rfl := List.mem_singleton.mp ha
    by_contra ne
    refine far ⟨le, (mem_cutsOf_iff ..).mpr ⟨⟨a, { mem := by simp, ns := hat, below := hab, ne_origin := hao, equiv := eqv_refl _ }⟩,
      fun b hb hbt hbb hbo le' => ?_⟩⟩
    rcases List.mem_append.mp hb with hb | hb
    · have same := top b hb hbt hbb hbo (below_trans le le')
      exact absurd (DnsResponderStoreShare.below_anti le (below_congr (eqv_refl _) (eqv_symm same) le')) ne
    · exact List.mem_singleton.mp hb ▸ eqv_refl _

/-- A zone that loses RRs strictly below its cuts has the same cuts. -/
theorem cut_still {origin : Dns.Name} {rs rs' : List Dns.RR} (hsub : ∀ r ∈ rs', r ∈ rs)
    (hgone : ∀ r ∈ rs, r ∉ rs' → ∃ c ∈ cutsOf origin rs, DnsResponderStoreShare.StrictlyBelow r.name c) (n : Dns.Name) :
    (∃ c ∈ cutsOf origin rs, Dns.Name.Equiv n c) ↔ ∃ c ∈ cutsOf origin rs', Dns.Name.Equiv n c := by
  refine ⟨cut_stays hsub hgone, fun h => ?_⟩
  obtain ⟨⟨q, hq⟩, top⟩ := (mem_cutsOf_iff ..).mp h
  refine (mem_cutsOf_iff ..).mpr ⟨⟨q, { hq with mem := hsub q hq.mem }⟩, fun r hr hrt hrb hro le => ?_⟩
  by_cases left : r ∈ rs'
  · exact top r left hrt hrb hro le
  -- a lost RR at or above `n` is below a cut that is still there
  obtain ⟨c, hc, below⟩ := hgone r hr left
  obtain ⟨⟨a, ha⟩, -⟩ := (mem_cutsOf_iff ..).mp (cut_stays hsub hgone ⟨c, hc, eqv_refl _⟩)
  have same := top a ha.mem ha.ns ha.below ha.ne_origin (below_congr (eqv_refl _) (eqv_symm ha.equiv) (below_trans le below.1))
  exact absurd (DnsResponderStoreShare.below_anti below.1 (below_congr (eqv_trans same ha.equiv) (eqv_refl _) le)) below.2

end DnsResponderStore
