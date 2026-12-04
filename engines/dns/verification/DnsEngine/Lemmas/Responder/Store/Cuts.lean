import DnsEngine.Lemmas.Responder.Store.Inv

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun

namespace DnsResponderStore
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

private theorem bind_eq_ok {α β : Type _} {m : Result α} {f : α → Result β} {y : β}
    (h : (m >>= f) = ok y) : ∃ x, m = ok x ∧ f x = ok y := by
  cases hm : m with
  | ret x => rw [hm] at h; simp only [bind_tc_ok] at h; exact ⟨x, rfl, h⟩
  | vis e k =>
    rw [hm, bind_tc_vis] at h
    have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
    rw [← h] at h1; simp at h1
  | div =>
    rw [hm, bind_tc_div] at h
    have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
    rw [← h] at h1; simp at h1

/-! ## The cuts of a zone -/

section Cuts

open Classical

/-- The dedup fold: keeps members of its input, keeps one of each class, and
meets every input member up to `Equiv`. -/
theorem dedup_fold (R : Dns.Name → Dns.Name → Prop) (top : List Dns.Name)
    (hR : ∀ a ∈ top, ∀ b ∈ top, ¬ Dns.Name.Equiv a b → R a b) :
    ∀ (l acc : List Dns.Name), (∀ x ∈ l, x ∈ top) → (∀ x ∈ acc, x ∈ top) → acc.Pairwise R →
      let res := l.foldl (fun acc n => if ∃ m ∈ acc, Dns.Name.Equiv m n then acc else acc ++ [n]) acc
      (∀ x ∈ res, x ∈ top) ∧ res.Pairwise R ∧ (∀ x ∈ acc, x ∈ res) ∧
        ∀ x ∈ l, ∃ c ∈ res, Dns.Name.Equiv c x := by
  intro l
  induction l with
  | nil => intro acc _ hacc hp; exact ⟨hacc, hp, fun x hx => hx, fun x hx => by cases hx⟩
  | cons n l ih =>
    intro acc hl hacc hp
    simp only [List.foldl_cons]
    by_cases hex : ∃ m ∈ acc, Dns.Name.Equiv m n
    · rw [ite_t hex]
      obtain ⟨h1, h2, h3, h4⟩ := ih acc (fun x hx => hl x (List.mem_cons_of_mem _ hx)) hacc hp
      refine ⟨h1, h2, h3, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · obtain ⟨m, hm, he⟩ := hex
        exact ⟨m, h3 m hm, he⟩
      · exact h4 x hx
    · rw [ite_f hex]
      have hnt := hl n (List.mem_cons_self ..)
      have hacc' : ∀ x ∈ acc ++ [n], x ∈ top := by
        intro x hx; rcases List.mem_append.mp hx with hx | hx
        · exact hacc x hx
        · rw [List.mem_singleton] at hx; rw [hx]; exact hnt
      have hp' : (acc ++ [n]).Pairwise R := by
        rw [List.pairwise_append]
        refine ⟨hp, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
        rw [List.mem_singleton] at hb; subst hb
        exact hR a (hacc a ha) _ hnt (fun he => hex ⟨a, ha, he⟩)
      obtain ⟨h1, h2, h3, h4⟩ := ih (acc ++ [n]) (fun x hx => hl x (List.mem_cons_of_mem _ hx))
        hacc' hp'
      refine ⟨h1, h2, fun x hx => h3 x (List.mem_append_left _ hx), fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨x, h3 x (List.mem_append_right _ (List.mem_singleton_self _)), eqv_refl _⟩
      · exact h4 x hx

/-- The cuts' shape for any filters and fold that compute `cutsOf`. -/
theorem cuts_general (origin : Dns.Name) (rs : List Dns.RR) (pb : Dns.RR → Bool)
    (hpb : ∀ r, pb r = true ↔ (r.type.val = Dns.RRType.ns ∧ Dns.Name.AtOrBelow r.name origin ∧
      ¬ Dns.Name.Equiv r.name origin))
    (pt : Dns.Name → Bool)
    (hpt : ∀ n, pt n = true ↔ ∀ m ∈ (rs.filter pb).map Dns.RR.name,
      Dns.Name.AtOrBelow n m → Dns.Name.Equiv n m)
    (g : List Dns.Name → Dns.Name → List Dns.Name)
    (hg : ∀ acc n, g acc n = if ∃ m ∈ acc, Dns.Name.Equiv m n then acc else acc ++ [n]) :
    let cuts := (((rs.filter pb).map Dns.RR.name).filter pt).foldl g []
    (∀ c ∈ cuts, ∃ r ∈ rs, r.type.val = Dns.RRType.ns ∧
      Dns.Name.AtOrBelow r.name origin ∧ ¬ Dns.Name.Equiv r.name origin ∧ r.name = c) ∧
    cuts.Pairwise (fun a b => ¬ Dns.Name.AtOrBelow a b ∧ ¬ Dns.Name.AtOrBelow b a) ∧
    (∀ r ∈ rs, r.type.val = Dns.RRType.ns → Dns.Name.AtOrBelow r.name origin →
      ¬ Dns.Name.Equiv r.name origin → ∃ c ∈ cuts, Dns.Name.AtOrBelow r.name c) := by
  intro cuts
  have hgf : g = fun acc n => if ∃ m ∈ acc, Dns.Name.Equiv m n then acc else acc ++ [n] := by
    funext acc n; exact hg acc n
  set below := (rs.filter pb).map Dns.RR.name with hbelow
  set top := below.filter pt with htop
  have hR : ∀ a ∈ top, ∀ b ∈ top, ¬ Dns.Name.Equiv a b →
      (¬ Dns.Name.AtOrBelow a b ∧ ¬ Dns.Name.AtOrBelow b a) := by
    intro a ha b hb hne
    rw [htop, List.mem_filter] at ha hb
    have ha2 := (hpt a).mp ha.2
    have hb2 := (hpt b).mp hb.2
    exact ⟨fun h => hne (ha2 b hb.1 h), fun h => hne (eqv_symm (hb2 a ha.1 h))⟩
  obtain ⟨h1, h2, -, h4⟩ := dedup_fold _ top hR top [] (fun x hx => hx)
    (by simp) List.Pairwise.nil
  have hcuts : cuts = top.foldl (fun acc n => if ∃ m ∈ acc, Dns.Name.Equiv m n then acc else acc ++ [n]) [] := by
    show (((rs.filter pb).map Dns.RR.name).filter pt).foldl g [] = _
    rw [hgf]
  rw [hcuts]
  refine ⟨?_, h2, ?_⟩
  · intro c hc
    have := h1 c hc
    rw [htop, List.mem_filter, hbelow, List.mem_map] at this
    obtain ⟨⟨r, hr, rfl⟩, -⟩ := this
    rw [List.mem_filter] at hr
    have := (hpb r).mp hr.2
    exact ⟨r, hr.1, this.1, ⟨this.2.1, this.2.2, rfl⟩⟩
  · intro r hr hk hb hne
    have hmem : r.name ∈ below := by
      rw [hbelow, List.mem_map]
      exact ⟨r, List.mem_filter.mpr ⟨hr, (hpb r).mpr ⟨hk, hb, hne⟩⟩, rfl⟩
    have key : ∀ k, ∀ m ∈ below, m.length ≤ k → ∃ t ∈ top, Dns.Name.AtOrBelow m t := by
      intro k
      induction k with
      | zero =>
        intro m hm hl
        refine ⟨m, ?_, below_refl m⟩
        rw [htop, List.mem_filter]
        refine ⟨hm, (hpt m).mpr (fun m' _ hab => ?_)⟩
        have := DnsResponderNames.atOrBelow_length hab
        exact DnsResponderNames.atOrBelow_equiv_of_length hab (by omega)
      | succ k ih =>
        intro m hm hl
        by_cases htm : ∀ m' ∈ below, Dns.Name.AtOrBelow m m' → Dns.Name.Equiv m m'
        · exact ⟨m, List.mem_filter.mpr ⟨hm, (hpt m).mpr htm⟩, below_refl m⟩
        · simp only [not_forall] at htm
          obtain ⟨m', hm', hab, hne'⟩ := htm
          have hle := DnsResponderNames.atOrBelow_length hab
          have hlt : m'.length < m.length := by
            rcases Nat.lt_or_ge m'.length m.length with h | h
            · exact h
            · exact absurd (DnsResponderNames.atOrBelow_equiv_of_length hab (by omega)) hne'
          obtain ⟨t, ht, hbt⟩ := ih m' hm' (by omega)
          exact ⟨t, ht, below_trans hab hbt⟩
    obtain ⟨t, ht, hbt⟩ := key r.name.length r.name hmem (le_refl _)
    obtain ⟨c, hc, he⟩ := h4 t ht
    exact ⟨c, hc, below_congr (eqv_refl _) (eqv_symm he) hbt⟩

theorem cutsOf_props (origin : Dns.Name) (rs : List Dns.RR) :
    (∀ c ∈ cutsOf origin rs, ∃ r ∈ rs, r.type.val = Dns.RRType.ns ∧
      Dns.Name.AtOrBelow r.name origin ∧ ¬ Dns.Name.Equiv r.name origin ∧ r.name = c) ∧
    (cutsOf origin rs).Pairwise (fun a b => ¬ Dns.Name.AtOrBelow a b ∧ ¬ Dns.Name.AtOrBelow b a) ∧
    (∀ r ∈ rs, r.type.val = Dns.RRType.ns → Dns.Name.AtOrBelow r.name origin →
      ¬ Dns.Name.Equiv r.name origin → ∃ c ∈ cutsOf origin rs, Dns.Name.AtOrBelow r.name c) := by
  unfold cutsOf
  exact cuts_general origin rs _ (fun r => by simp) _ (fun n => by simp) _
    (fun acc n => by by_cases h : ∃ m ∈ acc, Dns.Name.Equiv m n <;> simp [h])

/-- Two members of a list of names none at or below another are the same
member when one is at or below the other. -/
theorem pairwise_eq_of_below {l : List Dns.Name}
    (hp : l.Pairwise (fun a b => ¬ Dns.Name.AtOrBelow a b ∧ ¬ Dns.Name.AtOrBelow b a))
    {a b : Dns.Name} (ha : a ∈ l) (hb : b ∈ l) (hab : Dns.Name.AtOrBelow a b) : a = b := by
  induction l with
  | nil => cases ha
  | cons x t ih =>
    rw [List.pairwise_cons] at hp
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact absurd hab (hp.1 b hb').1
    · exact absurd hab (hp.1 a ha').2
    · exact ih hp.2 ha' hb'

/-- A name is a cut of the zone, up to case, exactly when it owns an NS RR of
the zone strictly below the origin and no NS RR of the zone strictly below
the origin is strictly above it. -/
theorem mem_cutsOf_iff (origin : Dns.Name) (rs : List Dns.RR) (n : Dns.Name) :
    (∃ c ∈ cutsOf origin rs, Dns.Name.Equiv n c) ↔
      (∃ r ∈ rs, r.type.val = Dns.RRType.ns ∧ Dns.Name.AtOrBelow r.name origin ∧
        ¬ Dns.Name.Equiv r.name origin ∧ Dns.Name.Equiv r.name n) ∧
      (∀ r ∈ rs, r.type.val = Dns.RRType.ns → Dns.Name.AtOrBelow r.name origin →
        ¬ Dns.Name.Equiv r.name origin → Dns.Name.AtOrBelow n r.name → Dns.Name.Equiv n r.name) := by
  obtain ⟨hmem, hpw, hcov⟩ := cutsOf_props origin rs
  constructor
  · rintro ⟨c, hc, he⟩
    obtain ⟨r, hr, hk, _hr9⟩ := hmem c hc; obtain ⟨hb, hne, rfl⟩ := _hr9
    refine ⟨⟨r, hr, hk, ⟨hb, hne, eqv_symm he⟩⟩, fun r' hr' hk' hb' hne' hab => ?_⟩
    obtain ⟨c', hc', hrc'⟩ := hcov r' hr' hk' hb' hne'
    have h1 : Dns.Name.AtOrBelow r.name c' :=
      below_trans (below_congr he (eqv_refl _) hab) hrc'
    have hcc := pairwise_eq_of_below hpw hc hc' h1
    subst hcc
    have h2 : Dns.Name.AtOrBelow r'.name r.name := hrc'
    have h3 : Dns.Name.AtOrBelow r.name r'.name := below_congr he (eqv_refl _) hab
    have l1 := DnsResponderNames.atOrBelow_length h2
    have l2 := DnsResponderNames.atOrBelow_length h3
    exact eqv_trans he (DnsResponderNames.atOrBelow_equiv_of_length h3 (by omega))
  · rintro ⟨⟨r, hr, hk, ⟨hb, hne, he⟩⟩, hall⟩
    obtain ⟨c, hc, hrc⟩ := hcov r hr hk hb hne
    obtain ⟨q, hq, hqk, _hr8⟩ := hmem c hc; obtain ⟨hqb, hqn, rfl⟩ := _hr8
    exact ⟨q.name, hc, hall q hq hqk hqb hqn (below_congr he (eqv_refl _) hrc)⟩

/-- An RR that is not NS leaves the cuts as they are. -/
theorem cutsOf_snoc_of_not_ns (origin : Dns.Name) (rs : List Dns.RR) (x : Dns.RR)
    (hx : x.type.val ≠ Dns.RRType.ns) : cutsOf origin (rs ++ [x]) = cutsOf origin rs := by
  unfold cutsOf
  simp [List.filter_append, hx]

end Cuts

/-- What the code checks of a new RR `x` of a zone with origin `origin` and
RRs `rs`, for RFC 4034 5: a DS RR is at a cut, and an NS RR strictly below
the origin has no DS RR of the zone strictly below it. -/
structure NewDS (origin : Dns.Name) (rs : List Dns.RR) (x : Dns.RR) : Prop where
  atCut : x.type.val = 43 → ∃ c ∈ cutsOf origin rs, Dns.Name.Equiv x.name c
  noOcclude : x.type.val = Dns.RRType.ns → Dns.Name.AtOrBelow x.name origin →
    ¬ Dns.Name.Equiv x.name origin →
    ∀ d ∈ rs, d.type.val = 43 → ¬ (Dns.Name.AtOrBelow d.name x.name ∧ ¬ Dns.Name.Equiv d.name x.name)

/-- RFC 4034 5 after one more RR the code accepted. -/
theorem ds_snoc (origin : Dns.Name) (cls : Fin (2 ^ 16)) (rs : List Dns.RR) (x : Dns.RR)
    (h : ∀ r ∈ rs, r.rclass = cls → r.type.val = 43 → ∃ c ∈ cutsOf origin rs, Dns.Name.Equiv r.name c)
    (hx : NewDS origin rs x) :
    ∀ r ∈ rs ++ [x], r.rclass = cls → r.type.val = 43 →
      ∃ c ∈ cutsOf origin (rs ++ [x]), Dns.Name.Equiv r.name c := by
  intro r hr hrc hrt
  by_cases hxn : x.type.val = Dns.RRType.ns
  · simp only [List.mem_append, List.mem_singleton] at hr
    rcases hr with hr | rfl
    · obtain ⟨⟨q, hq, hqk, ⟨hqb, hqn, hqe⟩⟩, hall⟩ := (mem_cutsOf_iff origin rs r.name).mp (h r hr hrc hrt)
      refine (mem_cutsOf_iff origin _ r.name).mpr ⟨⟨q, List.mem_append_left _ hq, hqk, ⟨hqb, hqn, hqe⟩⟩,
        fun q' hq' hqk' hqb' hqn' hab => ?_⟩
      simp only [List.mem_append, List.mem_singleton] at hq'
      rcases hq' with hq' | rfl
      · exact hall q' hq' hqk' hqb' hqn' hab
      · by_contra hne
        exact hx.noOcclude hxn hqb' hqn' r hr hrt ⟨hab, hne⟩
    · rw [hxn] at hrt; simp [Dns.RRType.ns] at hrt
  · rw [cutsOf_snoc_of_not_ns origin rs x hxn]
    simp only [List.mem_append, List.mem_singleton] at hr
    rcases hr with hr | rfl
    · exact h r hr hrc hrt
    · exact hx.atCut hrt

/-! ## A zone's rules after one more RR -/

theorem structureSans_of (origin : Dns.Name) (cls : Fin (2 ^ 16)) (rs : List Dns.RR)
    (hv : Dns.Name.Valid origin)
    (hsoa : ∃ s ∈ rs, Dns.Name.Equiv s.name origin ∧ s.rclass = cls ∧ s.type.val = Dns.RRType.soa ∧
      ∀ r ∈ rs, (⟨origin, cutsOf origin rs⟩ : Dns.Zone).Contains r.name → r.rclass = cls →
        r.type.val = Dns.RRType.soa → Dns.SameRR s r)
    (hrr : ∀ r ∈ rs, Dns.Name.Valid r.name ∧ r.rclass = cls) (hnxt : Dns.ZoneNxtUnique rs)
    (hds : ∀ r ∈ rs, r.rclass = cls → r.type.val = 43 →
      ∃ c ∈ cutsOf origin rs, Dns.Name.Equiv r.name c) :
    StructureSans ⟨origin, cutsOf origin rs⟩ cls rs := by
  obtain ⟨hmem, hpw, hcov⟩ := cutsOf_props origin rs
  exact {
    origin_valid := hv
    soa := hsoa
    cuts_ok := fun c hc => by
      obtain ⟨r, hr, hk, _hr7⟩ := hmem c hc; obtain ⟨hb, hne, rfl⟩ := _hr7
      exact ⟨(hrr r hr).1, hb, hne, ⟨r, hr, eqv_refl _, ⟨(hrr r hr).2, hk⟩⟩⟩
    cuts_disjoint := hpw
    ns_under_cut := fun r hr _ hk hb hne => hcov r hr hk hb hne
    nxt_unique := hnxt
    ds_at_cut := hds
  }

theorem zoneStructure_of (origin : Dns.Name) (cls : Fin (2 ^ 16)) (rs : List Dns.RR)
    (hv : Dns.Name.Valid origin)
    (hns : ∃ r ∈ rs, Dns.Name.Equiv r.name origin ∧ r.rclass = cls ∧ r.type.val = Dns.RRType.ns)
    (hsoa : ∃ s ∈ rs, Dns.Name.Equiv s.name origin ∧ s.rclass = cls ∧ s.type.val = Dns.RRType.soa ∧
      ∀ r ∈ rs, (⟨origin, cutsOf origin rs⟩ : Dns.Zone).Contains r.name → r.rclass = cls →
        r.type.val = Dns.RRType.soa → Dns.SameRR s r)
    (hrr : ∀ r ∈ rs, Dns.Name.Valid r.name ∧ r.rclass = cls) (hnxt : Dns.ZoneNxtUnique rs)
    (hds : ∀ r ∈ rs, r.rclass = cls → r.type.val = 43 →
      ∃ c ∈ cutsOf origin rs, Dns.Name.Equiv r.name c) :
    Dns.ZoneStructure ⟨origin, cutsOf origin rs⟩ cls rs :=
  (zoneStructure_iff _ _ _).mpr ⟨hns, structureSans_of origin cls rs hv hsoa hrr hnxt hds⟩

/-- What the code checks of a new RR `x` against the zone's RRs `rs`. -/
structure NewRR (rs : List Dns.RR) (x : Dns.RR) : Prop where
  cname : x.type.val = Dns.RRType.cname → ∀ b ∈ rs, Dns.Name.Equiv b.name x.name → Beside b.type.val
  noCname : x.type.val ≠ Dns.RRType.cname → ¬ Beside x.type.val →
    ∀ a ∈ rs, a.type.val = Dns.RRType.cname → ¬ Dns.Name.Equiv a.name x.name
  dnameAbove : ∀ d ∈ rs, d.type.val = 39 →
    ¬ (Dns.Name.AtOrBelow x.name d.name ∧ ¬ Dns.Name.Equiv x.name d.name)
  dname : x.type.val = 39 → (∀ r ∈ rs, ¬ (Dns.Name.AtOrBelow r.name x.name ∧
    ¬ Dns.Name.Equiv r.name x.name)) ∧ ∀ d ∈ rs, d.type.val = 39 → ¬ Dns.Name.Equiv d.name x.name
  nxt : x.type.val = 30 → ∀ b ∈ rs, b.type.val = 30 → ¬ Dns.Name.Equiv b.name x.name
  notSoa : x.type.val ≠ Dns.RRType.soa

theorem nxt_snoc (rs : List Dns.RR) (x : Dns.RR) (h : Dns.ZoneNxtUnique rs) (hx : NewRR rs x) :
    Dns.ZoneNxtUnique (rs ++ [x]) := by
  intro a ha hat b hb hab
  obtain ⟨hn, hc, ht⟩ := hab
  simp only [List.mem_append, List.mem_singleton] at ha hb
  rcases ha with ha | rfl <;> rcases hb with hb | rfl
  · exact h a ha hat b hb ⟨hn, hc, ht⟩
  · exact absurd hn (hx.nxt (by rw [← ht]; exact hat) a ha hat)
  · exact absurd (eqv_symm hn) (hx.nxt hat b hb (by rw [← ht]; exact hat))
  · rfl

theorem cname_snoc (rs : List Dns.RR) (x : Dns.RR) (h : Dns.CnameExclusive rs) (hx : NewRR rs x) :
    Dns.CnameExclusive (rs ++ [x]) := by
  intro a ha hac b hb hbn hbc
  simp only [List.mem_append, List.mem_singleton] at ha hb
  have hbes : ∀ k, Beside k → k = 24 ∨ k = 25 ∨ k = 30 ∨ k = 46 ∨ k = 47 := fun k hk => hk
  rcases ha with ha | rfl <;> rcases hb with hb | rfl
  · exact h a ha hac b hb hbn hbc
  · by_cases hxc : b.type.val = Dns.RRType.cname
    · have := hx.cname hxc a ha (eqv_symm hbn)
      rw [hac] at this; unfold Beside at this; simp [Dns.RRType.cname] at this
    · by_cases hxb : Beside b.type.val
      · rcases hbes _ hxb with h1 | h1 | h1 | h1 | h1 <;> simp [h1]
      · exact absurd (eqv_symm hbn) (hx.noCname hxc hxb a ha hac)
  · have := hx.cname hac b hb hbn
    rcases hbes _ this with h1 | h1 | h1 | h1 | h1 <;> simp [h1]
  · right; right; right; right; right; exact ⟨hac, rfl⟩

theorem dname_snoc (rs : List Dns.RR) (x : Dns.RR) (h : DnameRules rs) (hx : NewRR rs x) :
    DnameRules (rs ++ [x]) := by
  intro d hd hdt
  simp only [List.mem_append, List.mem_singleton] at hd
  rcases hd with hd | rfl
  · obtain ⟨h1, h2⟩ := h d hd hdt
    refine ⟨fun r hr hab => ?_, fun d' hd' hdt' he => ?_⟩
    · simp only [List.mem_append, List.mem_singleton] at hr
      rcases hr with hr | rfl
      · exact h1 r hr hab
      · by_contra hne; exact hx.dnameAbove d hd hdt ⟨hab, hne⟩
    · simp only [List.mem_append, List.mem_singleton] at hd'
      rcases hd' with hd' | rfl
      · exact h2 d' hd' hdt' he
      · exact absurd (eqv_symm he) ((hx.dname hdt').2 d hd hdt)
  · obtain ⟨h1, h2⟩ := hx.dname hdt
    refine ⟨fun r hr hab => ?_, fun d' hd' hdt' he => ?_⟩
    · simp only [List.mem_append, List.mem_singleton] at hr
      rcases hr with hr | rfl
      · by_contra hne; exact h1 r hr ⟨hab, hne⟩
      · exact eqv_refl _
    · simp only [List.mem_append, List.mem_singleton] at hd'
      rcases hd' with hd' | rfl
      · exact absurd he (h2 d' hd' hdt')
      · rfl

theorem below_antisymm {a b : Dns.Name} (h1 : Dns.Name.AtOrBelow a b) (h2 : Dns.Name.AtOrBelow b a) :
    Dns.Name.Equiv a b := by
  have l1 := DnsResponderNames.atOrBelow_length h1
  have l2 := DnsResponderNames.atOrBelow_length h2
  exact DnsResponderNames.atOrBelow_equiv_of_length h1 (by omega)

/-- An NS RR for a zone, at its origin or where it already holds NS RRs, meets
the code's checks against that zone. -/
theorem newRR_ns (origin : Dns.Name) (cls : Fin (2 ^ 16)) (rs : List Dns.RR)
    (h : RulesSans ⟨origin, cutsOf origin rs⟩ cls rs) (x : Dns.RR) (hxt : x.type.val = 2)
    (hcase : Dns.Name.Equiv origin x.name ∨ ∃ y ∈ rs, y.type.val = 2 ∧ Dns.Name.Equiv y.name x.name) :
    NewRR rs x := by
  obtain ⟨s0, hs0, hs1, _hr6⟩ := h.structure_sans.soa; obtain ⟨hs2, hs3, -⟩ := _hr6
  have hcn := h.cname_exclusive; have hdn := h.dname_rules; have hcl := h.in_zone
  refine {
    cname := (fun hc => by rw [hxt] at hc; simp [Dns.RRType.cname] at hc),
    noCname := (fun _ _ a ha hac he => ?_),
    dnameAbove := (fun d hd hdt ⟨hab, hne⟩ => ?_),
    dname := (fun hd => by rw [hxt] at hd; simp at hd),
    nxt := (fun hn => by rw [hxt] at hn; simp at hn),
    notSoa := (by rw [hxt]; simp [Dns.RRType.soa]) }
  · rcases hcase with he2 | ⟨y, hy, hyt, hye⟩
    · have := hcn a ha hac s0 hs0 (eqv_trans hs1 (eqv_trans he2 (eqv_symm he)))
        (by rw [(hcl s0 hs0).1, (hcl a ha).1])
      rw [hs3] at this; simp [Dns.RRType.soa, Dns.RRType.cname] at this
    · have := hcn a ha hac y hy (eqv_trans hye (eqv_symm he)) (by rw [(hcl y hy).1, (hcl a ha).1])
      rw [hyt] at this; simp [Dns.RRType.cname] at this
  · rcases hcase with he2 | ⟨y, hy, hyt, hye⟩
    · have hdo := (hcl d hd).2
      have h1 : Dns.Name.AtOrBelow origin d.name := below_congr (eqv_symm he2) (eqv_refl _) hab
      exact hne (eqv_trans (eqv_symm he2) (below_antisymm h1 hdo))
    · have := (hdn d hd hdt).1 y hy (below_congr (eqv_symm hye) (eqv_refl _) hab)
      exact hne (eqv_trans (eqv_symm hye) this)

/-- An NS RR for a zone, at its origin or where it already holds NS RRs, meets
RFC 4034 5 against that zone. -/
theorem newDS_ns (origin : Dns.Name) (cls : Fin (2 ^ 16)) (rs : List Dns.RR)
    (h : RulesSans ⟨origin, cutsOf origin rs⟩ cls rs) (x : Dns.RR) (hxt : x.type.val = 2)
    (hcase : Dns.Name.Equiv origin x.name ∨ ∃ y ∈ rs, y.type.val = 2 ∧ Dns.Name.Equiv y.name x.name) :
    NewDS origin rs x := by
  have hds := h.structure_sans.ds_at_cut; have hcl := h.in_zone
  refine ⟨fun h43 => by rw [hxt] at h43; simp at h43, fun _ hb hne d hd hdt ⟨hab, hne2⟩ => ?_⟩
  rcases hcase with he | ⟨y, hy, hyt, hye⟩
  · exact hne (eqv_symm he)
  · obtain ⟨-, hall⟩ := (mem_cutsOf_iff origin rs d.name).mp (hds d hd (hcl d hd).1 hdt)
    have hyb : Dns.Name.AtOrBelow y.name origin := below_congr (eqv_symm hye) (eqv_refl _) hb
    have hyn : ¬ Dns.Name.Equiv y.name origin := fun h => hne (eqv_trans (eqv_symm hye) h)
    have := hall y hy (by rw [hyt]; rfl) hyb hyn (below_congr (eqv_refl _) (eqv_symm hye) hab)
    exact hne2 (eqv_trans this hye)

/-- A zone's rules but its apex NS RRs after one more RR the code accepted. -/
theorem rulesSans_snoc (origin : Dns.Name) (cls : Fin (2 ^ 16)) (rs : List Dns.RR) (x : Dns.RR)
    (h : RulesSans ⟨origin, cutsOf origin rs⟩ cls rs) (hvalid : ∀ r ∈ rs, Dns.Name.Valid r.name)
    (hxv : Dns.Name.Valid x.name) (hxc : x.rclass = cls) (hxb : Dns.Name.AtOrBelow x.name origin)
    (hx : NewRR rs x) (hxds : NewDS origin rs x)
    (httl : ∀ a ∈ rs ++ [x], ∀ b ∈ rs ++ [x], Dns.SameRRSet a b → a.ttlRaw = b.ttlRaw) :
    RulesSans ⟨origin, cutsOf origin (rs ++ [x])⟩ cls (rs ++ [x]) := by
  have hzs := h.structure_sans; have hcn := h.cname_exclusive
  have hdn := h.dname_rules; have hcl := h.in_zone
  obtain ⟨hnx, -⟩ := h.ttls_uniform
  have hv := hzs.origin_valid; have hds := hzs.ds_at_cut
  obtain ⟨s0, hs0, hs1, _hr5⟩ := hzs.soa; obtain ⟨hs2, hs3, hs4⟩ := _hr5
  have hnx' := nxt_snoc rs x hnx hx
  refine {
    structure_sans := ?_, cname_exclusive := cname_snoc rs x hcn hx,
    dname_rules := dname_snoc rs x hdn hx, ttls_uniform := ⟨hnx', httl⟩, in_zone := ?_ }
  · apply structureSans_of origin cls _ hv
    · refine ⟨s0, List.mem_append_left _ hs0, hs1, ⟨hs2, hs3, fun r hr hc hrc hrt => ?_⟩⟩
      simp only [List.mem_append, List.mem_singleton] at hr
      rcases hr with hr | rfl
      · refine hs4 r hr ⟨hc.1, fun c hcm hrb => ?_⟩ hrc hrt
        obtain ⟨hmem, -, -⟩ := cutsOf_props origin rs
        obtain ⟨-, -, hcov2⟩ := cutsOf_props origin (rs ++ [x])
        obtain ⟨q, hq, hqk, _hr4⟩ := hmem c hcm; obtain ⟨hqb, hqn, rfl⟩ := _hr4
        obtain ⟨c', hc', hqc'⟩ := hcov2 q (List.mem_append_left _ hq) hqk hqb hqn
        exact hc.2 c' hc' (below_trans hrb hqc')
      · exact absurd hrt hx.notSoa
    · intro r hr
      simp only [List.mem_append, List.mem_singleton] at hr
      rcases hr with hr | rfl
      · exact ⟨hvalid r hr, (hcl r hr).1⟩
      · exact ⟨hxv, hxc⟩
    · exact hnx'
    · exact ds_snoc origin cls rs x hds hxds
  · intro r hr
    simp only [List.mem_append, List.mem_singleton] at hr
    rcases hr with hr | rfl
    · exact hcl r hr
    · exact ⟨hxc, hxb⟩

theorem apexNs_snoc {z z' : Dns.Zone} {cls : Fin (2 ^ 16)} {rs : List Dns.RR} (x : Dns.RR)
    (h : ApexNs z cls rs) (ho : z'.origin = z.origin) : ApexNs z' cls (rs ++ [x]) := by
  obtain ⟨r, hr, h1⟩ := h
  exact ⟨r, List.mem_append_left _ hr, by rw [ho]; exact h1⟩

/-- A zone's rules after one more RR the code accepted. -/
theorem zoneRules_snoc (origin : Dns.Name) (cls : Fin (2 ^ 16)) (rs : List Dns.RR) (x : Dns.RR)
    (h : ZoneRules ⟨origin, cutsOf origin rs⟩ cls rs) (hvalid : ∀ r ∈ rs, Dns.Name.Valid r.name)
    (hxv : Dns.Name.Valid x.name) (hxc : x.rclass = cls) (hxb : Dns.Name.AtOrBelow x.name origin)
    (hx : NewRR rs x) (hxds : NewDS origin rs x)
    (httl : ∀ a ∈ rs ++ [x], ∀ b ∈ rs ++ [x], Dns.SameRRSet a b → a.ttlRaw = b.ttlRaw) :
    ZoneRules ⟨origin, cutsOf origin (rs ++ [x])⟩ cls (rs ++ [x]) := by
  obtain ⟨ha, hs⟩ := (zoneRules_iff _ _ _).mp h
  exact (zoneRules_iff _ _ _).mpr ⟨apexNs_snoc x ha rfl,
    rulesSans_snoc origin cls rs x hs hvalid hxv hxc hxb hx hxds httl⟩

/-! ## Lawful arenas -/

theorem ref_ok {A T : Type} {r : core.convert.AsRef A (Slice T)} {m : core.convert.AsMut A (Slice T)}
    (h : DnsResponderArena.Lawful r m) (x : A) : ∃ s, r.as_ref x = ok s := by
  obtain ⟨s, _, _, _hr3⟩ := h x; obtain ⟨hs, -⟩ := _hr3
  exact ⟨s, hs⟩

theorem mut_ok {A T : Type} {r : core.convert.AsRef A (Slice T)} {m : core.convert.AsMut A (Slice T)}
    (h : DnsResponderArena.Lawful r m) {x : A} {s : Slice T} {back : Slice T → A}
    (hm : m.as_mut x = ok (s, back)) :
    r.as_ref x = ok s ∧ ∀ s' : Slice T, s'.length = s.length → r.as_ref (back s') = ok s' := by
  obtain ⟨s0, back0, hm0, _hr2⟩ := h x; obtain ⟨hs0, hb0⟩ := _hr2
  rw [hm0, ok.injEq, Prod.mk.injEq] at hm
  obtain ⟨rfl, rfl⟩ := hm
  exact ⟨hs0, hb0⟩

/-! ## `names::copy` and `append` -/

theorem copy_loop_spec (x out : Slice U8) (dst : Usize) (hfit : dst.val + x.length ≤ out.length) :
    ∀ k (i : Usize) (out1 : Slice U8), x.length - i.val ≤ k → i.val ≤ x.length →
      out1.val = out.val.take dst.val ++ x.val.take i.val ++ out.val.drop (dst.val + i.val) →
      ∃ out2, responder.names.copy_loop x 0#usize (Slice.len x) out1 dst i = ok out2 ∧
        out2.val = out.val.take dst.val ++ x.val ++ out.val.drop (dst.val + x.length) := by
  intro k
  induction k with
  | zero =>
    intro i out1 hk hi h1
    rw [responder.names.copy_loop]
    have : ¬ i < Slice.len x := by simp only [UScalar.lt_equiv, Slice.len_val]; omega
    simp only [this, ↓reduceIte]
    refine ⟨out1, rfl, ?_⟩
    rw [h1, show i.val = x.length by omega, show x.val.take x.length = x.val from
      List.take_of_length_le (le_refl _)]
  | succ k ih =>
    intro i out1 hk hi h1
    rw [responder.names.copy_loop]
    by_cases hlt : i < Slice.len x
    swap
    · simp only [hlt, ↓reduceIte]
      have hi' : i.val = x.length := by simp only [UScalar.lt_equiv, Slice.len_val] at hlt; omega
      refine ⟨out1, rfl, ?_⟩
      rw [h1, hi', show x.val.take x.length = x.val from List.take_of_length_le (le_refl _)]
    have hil : i.val < x.length := by simpa using hlt
    simp only [hlt, ↓reduceIte]
    obtain ⟨a1, ha1, ha1v⟩ := Library.ok_of_spec (UScalar.add_spec (x := 0#usize) (y := i)
      (by scalar_tac))
    have ha1' : a1.val = i.val := by simp at ha1v; exact ha1v
    have hix : a1.val < x.length := by omega
    obtain ⟨a2, ha2, ha2v⟩ := Library.ok_of_spec (UScalar.add_spec (x := dst) (y := i)
      (by scalar_tac))
    have hl1 : out1.length = out.length := by
      simp only [Slice.length, h1, List.length_append, List.length_take, List.length_drop]
      simp only [Slice.length] at hfit hil
      omega
    have hio : a2.val < out1.length := by rw [hl1]; scalar_tac
    obtain ⟨u, hu, huv⟩ := Library.ok_of_spec (Slice.update_spec out1 a2 (x.val[a1.val]'hix) hio)
    obtain ⟨i4, hi4, hi4v⟩ := Library.ok_of_spec (UScalar.add_spec (x := i) (y := 1#usize)
      (by scalar_tac))
    simp only [ha1, index_ok x a1 hix, ha2, hu, hi4, bind_ok]
    apply ih i4 u (by scalar_tac) (by scalar_tac)
    rw [huv, Slice.set_val_eq, h1]
    have hto : (out.val.take dst.val).length = dst.val := by
      simp only [List.length_take]; simp only [Slice.length] at hfit; omega
    have hxi : (x.val.take i.val).length = i.val := by simp only [List.length_take]; simp only [Slice.length] at hil; omega
    have hout : dst.val + i.val < out.val.length := by simp only [Slice.length] at hfit hil; omega
    rw [List.drop_eq_getElem_cons hout, List.append_assoc,
      List.set_append_right _ _ (by omega), hto, List.set_append_right _ _ (by omega), hxi]
    have ha2' : a2.val - dst.val - i.val = 0 := by scalar_tac
    rw [ha2', List.set_cons_zero, show i4.val = i.val + 1 by scalar_tac,
      List.take_succ_eq_append_getElem (by simpa [Slice.length] using hil)]
    simp only [List.append_assoc, List.singleton_append, ha1', Nat.add_assoc]

/-- `names::copy` of all of `x` dst `dst`: refused when it does not fit, else
`x` written there and every other octet kept. -/
theorem copy_spec (x out : Slice U8) (dst : Usize) :
    ∃ b out', responder.names.copy x 0#usize (Slice.len x) out dst = ok (b, out') ∧
      (b = true ↔ dst.val + x.length ≤ out.length) ∧
      (b = true → out'.val = out.val.take dst.val ++ x.val ++ out.val.drop (dst.val + x.length)) ∧
      (b = false → out' = out) := by
  unfold responder.names.copy
  have h0 : ¬ (0#usize : Usize) > Slice.len x := by scalar_tac
  obtain ⟨d, hd, hdv⟩ := Library.ok_of_spec (UScalar.sub_spec (x := Slice.len x) (y := 0#usize)
    (by scalar_tac))
  have h1 : ¬ Slice.len x > d := by scalar_tac
  simp only [h0, ↓reduceIte, hd, bind_ok, h1]
  by_cases hto : dst > Slice.len out
  · simp only [hto, ↓reduceIte]
    refine ⟨false, out, rfl, ⟨by simp; scalar_tac, by simp, fun _ => rfl⟩⟩
  simp only [hto, ↓reduceIte]
  obtain ⟨e, he, hev⟩ := Library.ok_of_spec (UScalar.sub_spec (x := Slice.len out) (y := dst)
    (by scalar_tac))
  simp only [he, bind_ok]
  by_cases hbig : Slice.len x > e
  · simp only [hbig, ↓reduceIte]
    refine ⟨false, out, rfl, ⟨by simp; scalar_tac, by simp, fun _ => rfl⟩⟩
  simp only [hbig, ↓reduceIte]
  have hfit : dst.val + x.length ≤ out.length := by scalar_tac
  obtain ⟨out2, h2, h2v⟩ := copy_loop_spec x out dst hfit (x.length + 1) 0#usize out (by simp)
    (by simp) (by simp)
  simp only [h2, bind_ok]
  exact ⟨true, out2, rfl, ⟨by simp [hfit], fun _ => h2v, by simp⟩⟩

section Append

variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

/-- `append` of `x`: it writes `x` at `octets_len` and moves the mark past
it, or refuses with `NoRoom` and keeps the octets read; nothing else
changes. -/
theorem append_spec
    (hlaw : DnsResponderArena.Lawful MI.coreconvertAsRefSelf_OctetsSliceU8Inst
      MI.coreconvertAsMutSelf_OctetsSliceU8Inst)
    (s s' : responder.Server M Z R B O S X) (x : Slice U8)
    (res : core.result.Result Usize responder.Refusal)
    (run : responder.store.Server.append MI s x = ok (res, s')) :
    ∃ t n, s' = { s with octets_len := n, arenas := { s.arenas with octets := t } } ∧
      (octetsOf MI s').length = (octetsOf MI s).length ∧
      match res with
      | .Ok at_ => at_ = s.octets_len ∧ n.val = s.octets_len.val + x.length ∧
          octetsOf MI s' = (octetsOf MI s).take s.octets_len.val ++ wireOf x.val ++
            (octetsOf MI s).drop (s.octets_len.val + x.length)
      | .Err e => e = .NoRoom ∧ n = s.octets_len ∧ octetsOf MI s' = octetsOf MI s := by
  unfold responder.store.Server.append at run
  obtain ⟨⟨sl, back⟩, hm, run⟩ := bind_eq_ok run
  have hm' := mut_ok hlaw hm
  have hview : octetsOf MI s = wireOf sl.val := by
    simp only [octetsOf]; rw [listOf_ok _ _ _ hm'.1]
  have hview' : ∀ t : Slice U8, t.length = sl.length → ∀ n,
      octetsOf MI { s with octets_len := n, arenas := { s.arenas with octets := back t } } =
        wireOf t.val := by
    intro t ht n
    simp only [octetsOf]; rw [listOf_ok _ _ _ (hm'.2 t ht)]
  have hsl : (octetsOf MI s).length = sl.length := by
    rw [hview]; simp [wireOf, Slice.length]
  change (do
    let (copied, out) ← responder.names.copy x 0#usize (Slice.len x) sl s.octets_len
    if copied then do
      let end_ ← s.octets_len + Slice.len x
      ok (.Ok s.octets_len, {s with octets_len := end_, arenas := { s.arenas with octets := back out }})
    else ok (.Err .NoRoom, {s with arenas := { s.arenas with octets := back out }})) =
      ok (res, s') at run
  obtain ⟨b, out', hc, _hr1⟩ := copy_spec x sl s.octets_len; obtain ⟨hiff, htrue, hfalse⟩ := _hr1
  rw [hc, bind_ok] at run
  cases b
  · have ho := hfalse rfl
    subst ho
    change ok (.Err .NoRoom, {s with arenas := { s.arenas with octets := back out' }}) =
      ok (res, s') at run
    rw [ok.injEq, Prod.mk.injEq] at run
    obtain ⟨rfl, rfl⟩ := run
    refine ⟨back out', s.octets_len, rfl, ⟨?_, rfl, rfl, ?_⟩⟩
    · rw [hview' out' rfl]; rw [hview]
    · rw [hview' out' rfl, hview]
  · have hfit := hiff.mp rfl
    have hv := htrue rfl
    change (do
      let end_ ← s.octets_len + Slice.len x
      ok (.Ok s.octets_len, {s with octets_len := end_, arenas := { s.arenas with octets := back out' }})) =
        ok (res, s') at run
    obtain ⟨n, hn, run⟩ := bind_eq_ok run
    rw [ok.injEq, Prod.mk.injEq] at run
    obtain ⟨rfl, rfl⟩ := run
    have hnv := add_val hn
    have hl : out'.length = sl.length := by
      simp only [Slice.length, hv, List.length_append, List.length_take, List.length_drop]
      simp only [Slice.length] at hfit
      omega
    refine ⟨back out', n, rfl, ⟨?_, rfl, by simpa using hnv, ?_⟩⟩
    · rw [hview' out' hl, hsl]; simp [wireOf, Slice.length] at hl ⊢; exact hl
    · rw [hview' out' hl, hv, hview]
      simp [wireOf, List.map_take, List.map_drop]

end Append

/-! ## A state whose rows stay and whose octets grow -/

section Frame

variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

theorem rrOf_frame {o o' : Dns.Bytes} {lim : Nat} {zs : List responder.ZoneRow}
    {r : responder.RecordRow} {x : Dns.RR} (h : RowOk o lim zs r x) (hf : Frame o o' lim) :
    rrOf o' r = rrOf o r := by
  rw [(rowOk_frame h hf (le_refl _)).rr, h.rr]

/-- The data read from `s'` is the data read from `s` when `s'` has the rows
of `s` and keeps the octets below the mark of `s`. -/
theorem dataOf_frame {config : responder.Config} {s s' : responder.Server M Z R B O S X}
    {w : Option Nat} (hg : StoreGoodW MI w config s) (hz : DnsResponderRun.zoneRows MI s' = DnsResponderRun.zoneRows MI s)
    (hr : recordRows MI s' = recordRows MI s)
    (hf : Frame (octetsOf MI s) (octetsOf MI s') s.octets_len.val) :
    (∀ r ∈ recordRows MI s, rrOf (octetsOf MI s') r = rrOf (octetsOf MI s) r) ∧
    (∀ z, zoneRRs MI s' z = zoneRRs MI s z) ∧
    (∀ z row, row ∈ DnsResponderRun.zoneRows MI s → zoneOf MI s' z row = zoneOf MI s z row) ∧
    dataOf MI s' = dataOf MI s := by
  have hrr : ∀ r ∈ recordRows MI s, rrOf (octetsOf MI s') r = rrOf (octetsOf MI s) r := by
    intro r hm
    obtain ⟨x, hx⟩ := hg.rows r hm
    exact rrOf_frame hx hf
  have hzr : ∀ z, zoneRRs MI s' z = zoneRRs MI s z := by
    intro z
    simp only [zoneRRs, hr]
    apply List.filterMap_congr
    intro r hm
    exact hrr r (List.mem_of_mem_filter hm)
  have hzo : ∀ z row, row ∈ DnsResponderRun.zoneRows MI s → zoneOf MI s' z row = zoneOf MI s z row := by
    intro z row hm
    obtain ⟨i, hi, hrow⟩ := List.getElem_of_mem hm
    obtain ⟨n, hn⟩ := (hg.zoneRowsOk i hi).origin
    rw [hrow] at hn
    have h1 := nameAt_of hn
    have h2 := nameAt_of (nameAt_frame hn hf (le_refl _))
    simp only [zoneOf, hzr, h1, h2]
  refine ⟨hrr, hzr, hzo, ?_⟩
  simp only [dataOf, hz, hr]
  congr 1
  · apply List.map_congr_left
    intro p hp
    obtain ⟨h1, h2⟩ := List.mem_zipIdx' hp
    apply hzo p.2 p.1
    rw [h2]; exact List.getElem_mem _
  · apply List.filterMap_congr
    exact hrr

/-- Writing octets past the mark and moving the mark keeps the invariant. -/
theorem good_of_octets {config : responder.Config} {s : responder.Server M Z R B O S X}
    {w : Option Nat} (hg : StoreGoodW MI w config s) (t : O) (n : Usize)
    (hf : Frame (octetsOf MI s)
      (octetsOf MI { s with octets_len := n, arenas := { s.arenas with octets := t } })
      s.octets_len.val)
    (hn : s.octets_len.val ≤ n.val)
    (hl : (octetsOf MI { s with octets_len := n, arenas := { s.arenas with octets := t } }).length =
      (octetsOf MI s).length)
    (hn' : n.val ≤ (octetsOf MI s).length) :
    StoreGoodW MI w config { s with octets_len := n, arenas := { s.arenas with octets := t } } := by
  obtain ⟨hrr, -, hzo, hd⟩ := dataOf_frame MI (s := s)
    (s' := { s with octets_len := n, arenas := { s.arenas with octets := t } }) hg rfl rfl hf
  obtain ⟨sec, st, har⟩ := hg.sizes.arenas
  have hrows := hg.rows; have hzrows := hg.zoneRowsOk; have hzones := hg.zones
  have httl := hg.ttls; have horig := hg.origins; have hbl := hg.blocked; have hapex := hg.apex
  refine {
    sizes := {
      sameConfig := hg.sizes.sameConfig, payload := hg.sizes.payload,
      zones := hg.sizes.zones, records := hg.sizes.records, blocked := hg.sizes.blocked,
      octets := by rw [hl]; exact hn',
      arenas := ⟨sec, st, {
        sections_ref := har.sections_ref, stage_ref := har.stage_ref,
        sections_ge := har.sections_ge, sections_le := har.sections_le,
        stage_room := by rw [hl]; exact har.stage_room, stage_max := har.stage_max }⟩ },
    rows := ?_, zoneRowsOk := ?_, zones := ?_, ttls := ?_, origins := ?_,
    blocked := ?_, apex := fun p hp hw => ?_ }
  · intro r hr
    obtain ⟨x, hx⟩ := hrows r hr
    exact ⟨x, rowOk_frame hx hf hn⟩
  · intro z hz
    obtain ⟨⟨o, ho⟩, hc, hsoa⟩ := hzrows z hz
    exact ⟨⟨o, nameAt_frame ho hf hn⟩, hc, hsoa⟩
  · rw [hd]; exact hzones
  · rw [hd]; exact httl
  · intro i j hi hj hij hc
    have := horig i j hi hj hij hc
    rw [hzo i _ (List.getElem_mem hi), hzo j _ (List.getElem_mem hj)]
    exact this
  · intro b hb
    obtain ⟨m, hm, hno⟩ := hbl b hb
    exact ⟨m, nameAt_frame hm hf hn, by rw [hd]; exact hno⟩
  · rw [hzo p _ (List.getElem_mem hp)]
    exact hapex p hp hw

end Frame

/-! ## Loops over the rows -/

/-- A loop that answers true at the first index where `P` holds and false
past `len`. -/
theorem scan_true (len : Nat) (f : Usize → Result Bool) (P : Nat → Prop)
    (hstep : ∀ i : Usize, i.val < len →
      (P i.val ∧ f i = ok true) ∨ (¬ P i.val ∧ ∃ i1 : Usize, i1.val = i.val + 1 ∧ f i = f i1))
    (hend : ∀ i : Usize, len ≤ i.val → f i = ok false) :
    ∀ k (i : Usize), len - i.val ≤ k →
      ∃ b, f i = ok b ∧ (b = true ↔ ∃ j, i.val ≤ j ∧ j < len ∧ P j) := by
  intro k
  induction k with
  | zero =>
    intro i hk
    refine ⟨false, hend i (by omega), ?_⟩
    simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    intro j h1 h2; omega
  | succ k ih =>
    intro i hk
    by_cases hi : i.val < len
    · rcases hstep i hi with ⟨hp, hf⟩ | ⟨hp, i1, hi1, hf⟩
      · exact ⟨true, hf, by simp only [true_iff]; exact ⟨i.val, le_refl _, hi, hp⟩⟩
      · obtain ⟨b, hb, hiff⟩ := ih i1 (by omega)
        refine ⟨b, hf.trans hb, ?_⟩
        rw [hiff]
        constructor
        · rintro ⟨j, h1, h2, h3⟩; exact ⟨j, by omega, h2, h3⟩
        · rintro ⟨j, h1, h2, h3⟩
          refine ⟨j, ?_, h2, h3⟩
          by_cases hj : j = i.val
          · subst hj; exact absurd h3 hp
          · omega
    · refine ⟨false, hend i (by omega), ?_⟩
      simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
      intro j h1 h2; omega

/-- A loop that stops with a value other than `miss` at the first index
where `P` holds, and returns `miss` past `len`. -/
theorem scan_gen {α : Type} (len : Nat) (f : Usize → Result α) (miss : α) (P : Nat → Prop)
    (hstep : ∀ i : Usize, i.val < len →
      (P i.val ∧ ∃ v, f i = ok v ∧ v ≠ miss) ∨
        (¬ P i.val ∧ ∃ i1 : Usize, i1.val = i.val + 1 ∧ f i = f i1))
    (hend : ∀ i : Usize, len ≤ i.val → f i = ok miss) :
    ∀ k (i : Usize), len - i.val ≤ k →
      ∃ v, f i = ok v ∧ (v = miss ↔ ∀ j, i.val ≤ j → j < len → ¬ P j) := by
  intro k
  induction k with
  | zero =>
    intro i hk
    exact ⟨miss, hend i (by omega), by simp only [true_iff]; intro j h1 h2; omega⟩
  | succ k ih =>
    intro i hk
    by_cases hi : i.val < len
    · rcases hstep i hi with ⟨hp, v, hf, hv⟩ | ⟨hp, i1, hi1, hf⟩
      · refine ⟨v, hf, ?_⟩
        simp only [hv, false_iff, not_forall]
        exact ⟨i.val, le_refl _, hi, by simpa using hp⟩
      · obtain ⟨v, hv, hiff⟩ := ih i1 (by omega)
        refine ⟨v, hf.trans hv, ?_⟩
        rw [hiff]
        constructor
        · intro hall j h1 h2
          by_cases hj : j = i.val
          · subst hj; exact hp
          · exact hall j (by omega) h2
        · intro hall j h1 h2; exact hall j (by omega) h2
    · exact ⟨miss, hend i (by omega), by simp only [true_iff]; intro j h1 h2; omega⟩

/-- `scan_gen` that also says what the value at a stop holds. -/
theorem scan_hit {α : Type} (len : Nat) (f : Usize → Result α) (miss : α) (P : Nat → Prop)
    (H : Nat → α → Prop)
    (hstep : ∀ i : Usize, i.val < len →
      (P i.val ∧ ∃ v, f i = ok v ∧ v ≠ miss ∧ H i.val v) ∨
        (¬ P i.val ∧ ∃ i1 : Usize, i1.val = i.val + 1 ∧ f i = f i1))
    (hend : ∀ i : Usize, len ≤ i.val → f i = ok miss) :
    ∀ k (i : Usize), len - i.val ≤ k →
      ∃ v, f i = ok v ∧ (v = miss ↔ ∀ j, i.val ≤ j → j < len → ¬ P j) ∧
        (v ≠ miss → ∃ j, i.val ≤ j ∧ j < len ∧ H j v) := by
  intro k
  induction k with
  | zero =>
    intro i hk
    exact ⟨miss, hend i (by omega), by simp only [true_iff]; intro j h1 h2; omega,
      fun h => absurd rfl h⟩
  | succ k ih =>
    intro i hk
    by_cases hi : i.val < len
    · rcases hstep i hi with ⟨hp, v, hf, ⟨hv, hh⟩⟩ | ⟨hp, i1, hi1, hf⟩
      · refine ⟨v, hf, ?_, fun _ => ⟨i.val, le_refl _, hi, hh⟩⟩
        simp only [hv, false_iff, not_forall]
        exact ⟨i.val, le_refl _, hi, by simpa using hp⟩
      · obtain ⟨v, hv, hiff, hhit⟩ := ih i1 (by omega)
        refine ⟨v, hf.trans hv, ?_, fun hn => ?_⟩
        · rw [hiff]
          constructor
          · intro hall j h1 h2
            by_cases hj : j = i.val
            · subst hj; exact hp
            · exact hall j (by omega) h2
          · intro hall j h1 h2; exact hall j (by omega) h2
        · obtain ⟨j, h1, h2, h3⟩ := hhit hn
          exact ⟨j, by omega, h2, h3⟩
    · exact ⟨miss, hend i (by omega), by simp only [true_iff]; intro j h1 h2; omega,
        fun h => absurd rfl h⟩

/-- A loop that returns `miss` from `i`: no index from `i` on has `P`. -/
theorem scan_miss {α : Type} (len : Nat) (f : Usize → Result α) (miss : α) (P : Nat → Prop)
    (hstep : ∀ i : Usize, i.val < len → f i = ok miss →
      ¬ P i.val ∧ ∃ i1 : Usize, i1.val = i.val + 1 ∧ f i1 = ok miss) :
    ∀ k (i : Usize), len - i.val ≤ k → f i = ok miss → ∀ j, i.val ≤ j → j < len → ¬ P j := by
  intro k
  induction k with
  | zero => intro i hk _ j h1 h2; omega
  | succ k ih =>
    intro i hk hf j h1 h2
    obtain ⟨hp, i1, hi1, hf1⟩ := hstep i (by omega) hf
    by_cases hj : j = i.val
    · subst hj; exact hp
    · exact ih i1 (by omega) hf1 j (by omega) h2


end DnsResponderStore
