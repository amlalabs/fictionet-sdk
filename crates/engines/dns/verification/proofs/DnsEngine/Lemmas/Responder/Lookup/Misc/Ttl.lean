import DnsEngine.Lemmas.Responder.Lookup.Misc.Sections
import DnsEngine.Lemmas.Responder.MessageFields
import DnsEngine.Lemmas.Responder.Store.SpecFields

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderLift DnsResponderLookupFrame DnsResponderFinish DnsResponderLookupBuilt
open DnsResponderLookupDone DnsResponderLookupNegative DnsResponderLookupContent
open DnsResponderEchoed (echoReply)
open DnsResponderLookup (staged0)

namespace DnsResponderLookupMisc
variable {M Z R B O S X : Type}

/-! ## One TTL per RRSet (RFC 2181 5.2, RFC 2308 3)

The answer's RRs are held RRs (a name's own, a DNAME), copies of a
wildcard's held RRs with the name as owner (RFC 4592 3.3.1), and CNAMEs made
from a DNAME with its TTL (RFC 6672 3.1). The walk follows each name once
(`followed`), and a name it goes on from leaves a CNAME owned by it; so an
answer RR owned by a name an earlier name added an RR for is that earlier
RR's DNAME, and then the name exists in its zone and no wildcard answers it.
The authority and additional sections hold held RRs, or the one negative
SOA. -/

/-- RFC 2181 5.2 over `A`: one TTL per RRSet. -/
def OneTtl (A : List Dns.RR) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, Dns.SameRRSet a b → a.ttlRaw = b.ttlRaw

/-- What an RR of the answer `A` before a name is: a CNAME; a held DNAME
of a zone of `Zs` holding its owner; or an RR owned by a name of a zone of
`Zs` that does not exist there, with a CNAME of that owner in `A`. -/
def Kind (H : List Dns.RR) (Zs : List (Dns.Zone × Fin (2 ^ 16) × List Dns.RR)) (A : List Dns.RR)
    (x : Dns.RR) : Prop :=
  x.type.val = 5 ∨
  (x.type.val = 39 ∧ x ∈ H ∧ ∃ zd ∈ Zs, zd.2.1 = x.rclass ∧ zd.1.Contains x.name ∧ x ∈ zd.2.2) ∨
  ((∃ zd ∈ Zs, zd.2.1 = x.rclass ∧ zd.1.Contains x.name ∧ ¬ zd.1.NameExists zd.2.1 zd.2.2 x.name) ∧
    ∃ c ∈ A, c.type.val = 5 ∧ Dns.Name.Equiv c.name x.name)

/-- No CNAME of `A` is owned by `m`. -/
def NoC (A : List Dns.RR) (m : Dns.Name) : Prop :=
  ∀ c ∈ A, c.type.val = 5 → ¬ Dns.Name.Equiv c.name m

theorem srs_copy {y1 y2 : Dns.RR} {n1 n2 : Dns.Name}
    (h : Dns.SameRRSet { y1 with «name» := n1 } { y2 with «name» := n2 }) (he : Dns.Name.Equiv y1.name y2.name) :
    Dns.SameRRSet y1 y2 :=
  by
  obtain ⟨-, h2, h3, h4⟩ := h
  exact ⟨he, h2, h3, h4⟩

theorem oneTtl_append {A B : List Dns.RR} (hA : OneTtl A) (hB : OneTtl B)
    (hx : ∀ a ∈ A, ∀ b ∈ B, Dns.SameRRSet a b → a.ttlRaw = b.ttlRaw) : OneTtl (A ++ B) := by
  intro a ha b hb hab
  rcases List.mem_append.mp ha with ha | ha <;> rcases List.mem_append.mp hb with hb | hb
  · exact hA a ha b hb hab
  · exact hx a ha b hb hab
  · exact (hx b hb a ha (DnsResponderStore.sameRRSet_symm hab)).symm
  · exact hB a ha b hb hab

theorem oneTtl_single (x : Dns.RR) : OneTtl [x] := by
  intro a ha b hb _
  rw [List.mem_singleton] at ha hb
  rw [ha, hb]

theorem oneTtl_held {H B : List Dns.RR} (hH : DnsResponderStore.HeldTtls H) (hB : ∀ x ∈ B, x ∈ H) : OneTtl B :=
  fun a ha b hb hab => hH a (hB a ha) b (hB b hb) hab

theorem oneTtl_of_ainv {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}
    {ph : responder.resolve.Part} {A : List Dns.RR} {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} (hI : AInv MI config held ph A s rp) (hA : OneTtl A) :
    ∀ L, Built MI s rp L → OneTtl L.an := by
  intro L hb
  rw [hI.an_eq hb]
  exact hA

theorem kind_mono {H : List Dns.RR} {Zs : List (Dns.Zone × Fin (2 ^ 16) × List Dns.RR)} {A A' : List Dns.RR}
    {x : Dns.RR} (hAA : ∀ y ∈ A, y ∈ A') (h : Kind H Zs A x) : Kind H Zs A' x := by
  rcases h with h | h | ⟨h, c, hc, h5e⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨h, c, hAA c hc, h5e⟩)

/-- An RR of `A` owned by the name `m`, with no CNAME of `A` owned by `m`, is
a held DNAME of a zone holding `m`. -/
theorem old_at {H : List Dns.RR} {Zs : List (Dns.Zone × Fin (2 ^ 16) × List Dns.RR)} {A : List Dns.RR}
    {m : Dns.Name} (hnoc : NoC A m) {a : Dns.RR} (ha : a ∈ A) (hK : Kind H Zs A a)
    (he : Dns.Name.Equiv a.name m) :
    a.type.val = 39 ∧ a ∈ H ∧ ∃ zd ∈ Zs, zd.2.1 = a.rclass ∧ zd.1.Contains a.name ∧ a ∈ zd.2.2 := by
  rcases hK with h5 | h39 | ⟨-, c, hc, hce5⟩
  · exact absurd he (hnoc a ha h5)
  · exact h39
  · exact absurd (DnsResponderStore.eqv_trans hce5.2 he) (hnoc c hc hce5.1)

/-- A name two zones of one class hold exists in one and not in the other:
never (one zone holds a name, `zone_unique`). -/
theorem clash (MI : responder.Memory M Z R B O S X) {config : responder.Config}
    {s : responder.Server M Z R B O S X} (hg : DnsResponderStore.StoreGood MI config s)
    {zd zd' : Dns.Zone × Fin (2 ^ 16) × List Dns.RR} (hzd : zd ∈ (dataOf MI s).zones)
    (hzd' : zd' ∈ (dataOf MI s).zones) (hcl : zd.2.1 = zd'.2.1) {n : Dns.Name} (hc : zd.1.Contains n)
    (hc' : zd'.1.Contains n) (hex : zd.1.NameExists zd.2.1 zd.2.2 n)
    (hne : ¬ zd'.1.NameExists zd'.2.1 zd'.2.2 n) : False := by
  obtain ⟨q, hq, rfl⟩ := DnsResponderLookupExact.mem_zones MI s hzd'
  have e := DnsResponderLookupChain.zone_unique MI hg hzd q hq hcl hc hc'
  subst e
  exact hne hex

/-- No RR of the answer is a copy, with the owner `m`, of an RR of the zone that has `m` in it and holds no such name. -/
theorem not_copied {MI : responder.Memory M Z R B O S X} {config : responder.Config} {s : responder.Server M Z R B O S X}
    (good : DnsResponderStore.StoreGood MI config s) {held A : List Dns.RR} {m : Dns.Name} (fresh : NoC A m)
    (kinds : ∀ x ∈ A, Kind held (dataOf MI s).zones A x) {p : Nat} (inUse : p < (zoneRows MI s).length)
    (here : (zoneOf MI s p (zoneRows MI s)[p]).1.Contains m)
    (absent : ¬ (zoneOf MI s p (zoneRows MI s)[p]).1.NameExists (zoneOf MI s p (zoneRows MI s)[p]).2.1 (zoneOf MI s p (zoneRows MI s)[p]).2.2 m) :
    ∀ x ∈ A, ∀ y ∈ zoneRRs MI s p, ¬ Dns.SameRR x { y with «name» := m } := fun x mem y held same => by
  obtain ⟨-, -, zd, isZone, rclass, inZone, isHeld⟩ := old_at fresh mem (kinds x mem) same.1.1
  have named : Dns.Name.Equiv m x.name := DnsResponderStore.eqv_symm same.1.1
  exact clash MI good isZone (DnsResponderStore.zoneOf_mem MI s p inUse) (rclass.trans (same.1.2.1.trans (zone_rr_facts MI good p inUse y held).1))
    inZone (contains_congr named here) ⟨x, isHeld, rclass.symm, inZone.1, DnsResponderStore.below_refl _⟩
    (mt (nameExists_congr same.1.1) absent)

/-- Where the walk is before each `one_name` call: the answer `A` has one
TTL per RRSet and every RR of it is of a `Kind`; the zones are `Zs`. -/
structure TInv (MI : responder.Memory M Z R B O S X) (config : responder.Config) (held : List Dns.RR)
    (Zs : List (Dns.Zone × Fin (2 ^ 16) × List Dns.RR)) (A : List Dns.RR) (first : Bool)
    (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (at_ len : Usize) : Prop where
  ainv : AInv MI config held .Answer A s rp
  zones : (dataOf MI s).zones = Zs
  rcode : rp.rcode = responder.write.NOERROR
  named : ∃ m, NameIs MI s rp at_ len m
  fst : first = true → A = []
  one : OneTtl A
  kind : ∀ x ∈ A, Kind held Zs A x

/-- One `one_name` call keeps `TInv`, and the answer it completes has one
TTL per RRSet. -/
theorem one_name_ttl (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {Zs : List (Dns.Zone × Fin (2 ^ 16) × List Dns.RR)}
    {A : List Dns.RR} {first : Bool} {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    {at_ len : Usize} (hT : TInv MI config held Zs A first s rp at_ len) (ask : responder.Ask)
    {r : core.result.Result responder.resolve.Step responder.resolve.Full}
    {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (h : responder.resolve.Server.one_name MI s rp at_ len first ask = ok (r, s', rp')) :
    (r = .Ok .Done → ∀ L, Built MI s' rp' L → OneTtl L.an) ∧
    (∀ a l, r = .Ok (.Next a l) → ∃ A1, TInv MI config held Zs A1 false s' rp' a l) := by
  have _hs21 := hT; have hAI := _hs21.ainv; have hzs := _hs21.zones; have hrc := _hs21.rcode
  obtain ⟨m, hmv, hml, hmat⟩ := _hs21.named; have hfst := _hs21.fst; have hone := _hs21.one
  have hkind := _hs21.kind
  have hg := hAI.good
  have hd : (dataOf MI s).held = held := hAI.data
  have hHT : DnsResponderStore.HeldTtls held := by rw [← hd]; exact hg.ttls
  have hmem : ∀ r ∈ recordRows MI s, ∀ y, rrOf (octetsOf MI s) r = some y → y ∈ held := by
    intro r hr y hy; rw [← hd]; simp only [dataOf, List.mem_filterMap]; exact ⟨r, hr, hy⟩
  have hNI : NameIs MI s rp at_ len m := ⟨hmv, hml, hmat⟩
  obtain ⟨Ls, hLs⟩ := stageLen_of MI hlaw s
  obtain ⟨hmvs, -⟩ := DnsResponderLookupFrame.one_name_moves MI hlaw _ Ls s rp at_ len first ask le_rfl hLs
    (DnsResponderLookup.storeGood_rowsShort MI hlaw hg) (DnsResponderLookupChain.name_in MI hlaw hNI hLs) h
  have hdat : (dataOf MI s').zones = Zs := by rw [(keeps_good MI hmvs.keeps hg).2]; exact hzs
  have hAh : ∀ b1 : Bool, AInv MI config held .Answer A s { rp with aa := b1 } := fun b1 =>
    hAI.head rp.rcode b1 rp.blocked
  have noc : (first = true ∨ responder.resolve.Server.followed MI s rp at_ = ok false) → NoC A m := by
    intro hfr
    rcases hfr with hf | hf
    · rw [hfst hf]; intro c hc; cases hc
    · intro c hc h5 he
      have := (DnsResponderLookupExact.followed_spec MI hlaw hAI at_ m hmv hmat hf).mpr ⟨c, hc, h5, he⟩
      cases this
  have hnode : ∀ z, z.val < s.zones_len.val → (first = true ∨ responder.resolve.Server.followed MI s rp at_ = ok false) →
      responder.resolve.Server.node MI s { rp with aa := first || rp.aa } z at_ len = ok (r, s', rp') →
      (r = .Ok .Done → ∀ L, Built MI s' rp' L → OneTtl L.an) ∧
      (∀ a l, r = .Ok (.Next a l) → ∃ A1, TInv MI config held Zs A1 false s' rp' a l) := by
    intro z hzl hfr hnd
    have hnc := noc hfr
    obtain ⟨hnext, hdone⟩ := DnsResponderLookupExact.node_ainv MI hlaw (hAh (first || rp.aa)) z at_ len hzl m hmv
      hmat hnd
    refine ⟨fun hr => ?_, fun a l hr => ?_⟩
    · have hNd161 := hdone hr
      obtain ⟨_, Bs, ph, -, _hr20⟩ := hNd161.sel; obtain ⟨hI1, hBs, -⟩ := _hr20
      have hBH : ∀ x ∈ Bs, x ∈ held := by
        intro x hx; obtain ⟨r0, hr0, hx0, -⟩ := hBs x hx; exact hmem r0 hr0 x hx0
      refine oneTtl_of_ainv hI1 (oneTtl_append hone (oneTtl_held hHT hBH) fun a ha b hb hab => ?_)
      obtain ⟨_, _hs19⟩ := hBs b hb; have hbm := _hs19.name_equiv
      obtain ⟨-, haH, -⟩ := old_at hnc ha (hkind a ha) (DnsResponderStore.eqv_trans hab.1 hbm)
      exact hHT a haH b (hBH b hb) hab
    · have hNx171 := hnext a l hr; have hsh := hNx171.head; obtain ⟨c, y, t, hNx171c⟩ := hNx171.cname; have hc := hNx171c.mem; have hyr := hNx171c.rr; have hck := hNx171c.kind; have hym := hNx171c.owner; have hI1 := hNx171c.inv; have hyt := hNx171c.target; have htv := hNx171c.valid; have hl := hNx171c.len; have hsn := hNx171c.staged
      have hy5 : y.type.val = 5 := by
        rw [DnsResponderLookupChain.type_val hyr, hck, DnsResponderStore.CNAME_val]
      have hyH := hmem c hc y hyr
      refine ⟨A ++ [y], {
          ainv := hI1,
          zones := hdat,
          rcode := (by rw [hsh.1]; exact hrc),
          named := ⟨t, htv, hl, hsn⟩,
          fst := (fun h => by cases h),
          one := ?_,
          kind := ?_ }⟩
      · refine oneTtl_append hone (oneTtl_single y) fun a ha b hb hab => ?_
        rw [List.mem_singleton] at hb; subst hb
        obtain ⟨-, haH, -⟩ := old_at hnc ha (hkind a ha) (DnsResponderStore.eqv_trans hab.1 hym)
        exact hHT a haH b hyH hab
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact kind_mono (fun y hy => List.mem_append_left _ hy) (hkind x hx)
        · rw [List.mem_singleton] at hx; subst hx; exact Or.inl hy5
  rcases r with v | e
  swap
  · exact ⟨(fun h => by cases h), fun _ _ h => by cases h⟩
  have hon := DnsResponderLookupNegative.one_name_cases MI s rp at_ len first ask h v rfl
  cases hon with
  | loop hf hfo => exact ⟨fun _ => oneTtl_of_ainv (hAI.head responder.write.SERVFAIL rp.aa rp.blocked) hone, fun _ _ h => by cases h⟩
  | outsideFirst hf hst hbz hout =>
    refine ⟨fun _ => ?_, fun _ _ h => by cases h⟩
    obtain ⟨hs1, run⟩ := (DnsEffect.Responder.Resolve.outside_effect MI _ _ _ _ _).mp hout
    subst hs1
    have hI1 : AInv MI config held .Answer A s' rp' := by
      cases run with
      | blocked view isBlocked => exact hAI.head responder.write.NXDOMAIN rp.aa true
      | refused view notBlocked => exact hAI.head responder.write.REFUSED rp.aa rp.blocked
    exact oneTtl_of_ainv hI1 hone
  | outsideLater hf hfo hst hbz => exact ⟨fun _ => oneTtl_of_ainv hAI hone, fun _ _ h => by cases h⟩
  | referral hfr hst hbz hz hcut hat hnds href =>
    obtain ⟨-, -, -, hI'⟩ := referral_ainv MI hlaw hAI (by simp [rank]) _ _ href
    exact ⟨fun _ => oneTtl_of_ainv (hI' rfl) hone,
      fun _ _ h => by cases h⟩
  | dsNode hfr hst hbz hz hcut hat hds hnd =>
    rename_i st best z cut
    exact hnode z (ds_zone_lt MI best (best_zone_lt MI hlaw hg st at_ _ best hbz) _ _ z hz) hfr hnd
  | node hfr hst hbz hz hcut hex hnd =>
    rename_i st best z
    exact hnode z (ds_zone_lt MI best (best_zone_lt MI hlaw hg st at_ _ best hbz) _ _ z hz) hfr hnd
  | ent hfr hst hbz hz hcut hex hne hneg =>
    rename_i st best z
    have hzl := ds_zone_lt MI best (best_zone_lt MI hlaw hg st at_ _ best hbz) _ _ z hz
    exact ⟨fun _ => oneTtl_of_ainv ((negative_ainv MI hlaw (hAh (first || rp.aa)) (by simp [rank]) z hzl _
      hneg).2 rfl).1 hone, fun _ _ h => by cases h⟩
  | dname hfr hst hbz hz hcut hex hne hdab hdn =>
    rename_i st best z d
    have hnc := noc hfr
    obtain ⟨rest, hrest⟩ := drop_of_at (hmat st hst)
    obtain ⟨-, hzl, -, hcont⟩ := DnsResponderLookupChain.inzone MI hlaw hg hst at_ rp.qclass rp.qtype m rest hmv
      hrest hbz hz hcut
    obtain ⟨hj0, y0, _hdas⟩ := dname_above_some MI hlaw hg z st at_ m rest hmv hrest d hdab
    have hdl := _hdas.in_records; have hrr0 := _hdas.rr_eq; have hzz := _hdas.zone_eq; have hkk := _hdas.kind_dname
    have hmy0 := _hdas.at_or_below
    obtain ⟨hil, y, t, _hda⟩ :=
      DnsResponderLookupExact.dname_ainv MI hlaw (hAh (first || rp.aa)) d at_ len hdl (fun hj => hkk) m hmv hml
        hmat hdn
    have hyr := _hda.rr_eq; have hyt := _hda.rdata_eq; have htv := _hda.target_valid; have hy39 := _hda.type_dname
    have hdone := _hda.on_done; have hnext := _hda.on_next
    have e : y0 = y := by
      have : (recordRows MI s)[d.val]'hj0 = (recordRows MI s)[d.val]'hil := rfl
      rw [this, hyr, Option.some.injEq] at hrr0; exact hrr0.symm
    subst e
    have hyH : y0 ∈ held := hmem _ (List.getElem_mem hj0) y0 hrr0
    have hyM : y0 ∈ (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.2 :=
      (DnsResponderStore.mem_zoneRRs MI s z.val y0).mpr ⟨d.val, hj0, by rw [hzz], hrr0⟩
    have hyc := DnsResponderLookupNegative.zone_rr_facts MI hg z.val hzl y0 hyM
    have hcy := DnsResponderLookupChain.contains_up hcont hmy0 hyc.2
    have hZm := DnsResponderStore.zoneOf_mem MI s z.val hzl
    have hcross : ∀ a ∈ A, Dns.SameRRSet a y0 → a.ttlRaw = y0.ttlRaw := by
      intro a ha hab
      have ha39 : a.type.val = 39 := by rw [hab.2.2.1]; exact hy39
      rcases hkind a ha with h5 | ⟨-, haH, -⟩ | ⟨⟨zd, hzd, hzdc, hzn⟩, -⟩
      · exact absurd (ha39.symm.trans h5) (by decide)
      · exact hHT a haH y0 hyH hab
      · obtain ⟨hzdn, hzne⟩ := hzn
        exfalso
        exact clash MI hg hZm (by rw [hzs]; exact hzd) (hyc.1.symm.trans (hab.2.1.symm.trans hzdc.symm))
          (DnsResponderLookupNegative.contains_congr (DnsResponderStore.eqv_symm hab.1) hcy) hzdn
          (DnsResponderSpec.nameExists_iff.mpr ⟨y0,
            { mem := hyM, rclass := hyc.1, in_zone := hyc.2,
              below := DnsResponderStore.below_of_eqv (DnsResponderStore.eqv_symm hab.1) }⟩) hzne
    have hA1 : ∀ A1, ((A1 = A ∧ ∃ x ∈ A, Dns.SameRR x y0) ∨ A1 = A ++ [y0]) →
        (∀ x ∈ A, x ∈ A1) ∧ (∀ x ∈ A1, x ∈ A ∨ x = y0) ∧ OneTtl A1 ∧ ∀ x ∈ A1, Kind held Zs A1 x := by
      intro A1 hA1
      rcases hA1 with ⟨rfl, -⟩ | rfl
      · exact ⟨fun x hx => hx, fun x hx => Or.inl hx, hone, hkind⟩
      · refine ⟨fun x hx => List.mem_append_left _ hx, fun x hx => ?_,
          oneTtl_append hone (oneTtl_single y0) fun a ha b hb hab => ?_, fun x hx => ?_⟩
        · rcases List.mem_append.mp hx with hx | hx
          · exact Or.inl hx
          · exact Or.inr (List.mem_singleton.mp hx)
        · rw [List.mem_singleton] at hb; subst hb; exact hcross a ha hab
        · rcases List.mem_append.mp hx with hx | hx
          · exact kind_mono (fun y hy => List.mem_append_left _ hy) (hkind x hx)
          · rw [List.mem_singleton] at hx; subst hx
            exact Or.inr (Or.inl ⟨hy39, hyH, Exists.intro _ ⟨by rw [← hzs]; exact hZm, hyc.1.symm, hcy, hyM⟩⟩)
    have hc5 : (DnsResponderLookupExact.synthCname m y0 t).type.val = 5 := by
      unfold DnsResponderLookupExact.synthCname; rw [DnsResponderStore.fin16_val, DnsResponderStore.CNAME_val]
    have hsyn : ∀ A1, ((A1 = A ∧ ∃ x ∈ A, Dns.SameRR x y0) ∨ A1 = A ++ [y0]) →
        OneTtl (A1 ++ [DnsResponderLookupExact.synthCname m y0 t]) ∧
        ∀ x ∈ A1 ++ [DnsResponderLookupExact.synthCname m y0 t],
          Kind held Zs (A1 ++ [DnsResponderLookupExact.synthCname m y0 t]) x := by
      intro A1 hA1e
      obtain ⟨hsub, hsup, hone1, hkind1⟩ := hA1 A1 hA1e
      refine ⟨?_, ?_⟩
      · refine oneTtl_append hone1 (oneTtl_single _) fun a ha b hb hab => ?_
        rw [List.mem_singleton] at hb; subst hb
        have ha5 : a.type.val = 5 := by rw [hab.2.2.1]; exact hc5
        exfalso
        rcases hsup a ha with ha | rfl
        · exact hnc a ha ha5 hab.1
        · rw [hy39] at ha5; cases ha5
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact kind_mono (fun y hy => List.mem_append_left _ hy) (hkind1 x hx)
        · rw [List.mem_singleton] at hx; subst hx; exact Or.inl hc5
    refine ⟨fun hr => ?_, fun a l hr => ?_⟩
    · obtain ⟨A1, hDd⟩ := hdone hr
      have hA1e := hDd.answer
      have hout := hDd.out
      rcases hout with hL | hS
      · have hI1 := hL.inv
        exact oneTtl_of_ainv hI1 (hA1 A1 hA1e).2.2.1
      · have hI2 := hS.inv
        exact oneTtl_of_ainv hI2 (hsyn A1 hA1e).1
    · have hDn301 := hnext a l hr; obtain ⟨A1, hDn301c⟩ := hDn301; have hA1e := hDn301c.answer; have hsh := hDn301c.head; have hvalid := hDn301c.valid; have hl := hDn301c.len; have hsn := hDn301c.staged; have hI1 := hDn301c.inv
      exact ⟨A1 ++ [DnsResponderLookupExact.synthCname m y0 t], {
          ainv := hI1,
          zones := hdat,
          rcode := (by rw [hsh.1]; exact hrc),
          named := ⟨_, hvalid, hl, hsn⟩,
          fst := (fun h => by cases h),
          one := (hsyn A1 hA1e).1,
          kind := (hsyn A1 hA1e).2 }⟩
  | absent hfr hst hbz hz hcut hex hne hdab habs =>
    rename_i st best z
    have hnc := noc hfr
    obtain ⟨rest, hrest⟩ := drop_of_at (hmat st hst)
    obtain ⟨-, hzl, -, hcont⟩ := DnsResponderLookupChain.inzone MI hlaw hg hst at_ rp.qclass rp.qtype m rest hmv
      hrest hbz hz hcut
    have hzlen : z.val < s.zones_len.val := by
      rw [← DnsResponderStore.zoneRows_length MI (hg.toW MI none)]; exact hzl
    have hnex := DnsResponderLookupChain.not_exists_of MI hlaw hg z hzl st at_ m rest hmv hrest hne
    have hZm := DnsResponderStore.zoneOf_mem MI s z.val hzl
    have hf := DnsResponderLookupNegative.zone_rr_facts MI hg z.val hzl
    have hout := DnsResponderLookupAbsent.absent_spec MI hlaw (hAh (first || rp.aa)) hrc z hzlen at_ len m
      ⟨hmv, hml, hmat⟩ ask habs
    have hsrc : ∀ wanted cn src j y, DnsResponderLookupNegative.AtSrc MI s' z wanted cn src j y →
        y ∈ (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.2 ∧ Dns.Name.Equiv y.name src ∧ y ∈ held := by
      intro wanted cn src j y hat
      have hat' := DnsResponderLookupNegative.AtSrc.keeps' hmvs.keeps hat
      exact ⟨hat'.mem_zone, hat'.owner, hmem _ (List.getElem_mem hat'.lt) y hat'.rr⟩
    have hwild : ∀ wanted cn src (N : List Dns.RR), (∀ x ∈ N, ∃ j y, DnsResponderLookupNegative.AtSrc MI s' z wanted cn src j y ∧
        x = { y with «name» := m }) → OneTtl (A ++ N) := by
      intro wanted cn src N hNs
      refine oneTtl_append hone (fun x1 hx1 x2 hx2 hab => ?_) fun a ha x hx hab => ?_
      · obtain ⟨j1, y1, hat1, rfl⟩ := hNs x1 hx1
        obtain ⟨j2, y2, hat2, rfl⟩ := hNs x2 hx2
        obtain ⟨-, hys1, hyH1⟩ := hsrc wanted cn src j1 y1 hat1
        obtain ⟨-, hys2, hyH2⟩ := hsrc wanted cn src j2 y2 hat2
        exact hHT y1 hyH1 y2 hyH2 (srs_copy hab (DnsResponderStore.eqv_trans hys1 (DnsResponderStore.eqv_symm hys2)))
      · exfalso
        obtain ⟨j, y, hat, rfl⟩ := hNs x hx
        obtain ⟨hyM, -, -⟩ := hsrc wanted cn src j y hat
        obtain ⟨_, _, zd, _hr9⟩ := old_at hnc ha (hkind a ha) hab.1
        obtain ⟨hzd, hzdc, hzdn, haz⟩ := _hr9
        exact clash MI hg (by rw [hzs]; exact hzd) hZm (hzdc.trans (hab.2.1.trans (hf y hyM).1)) hzdn
          (DnsResponderLookupNegative.contains_congr (DnsResponderStore.eqv_symm hab.1) hcont)
          (DnsResponderSpec.nameExists_iff.mpr ⟨a,
            { mem := haz, rclass := hzdc.symm, in_zone := hzdn.1, below := DnsResponderStore.below_refl _ }⟩)
          (fun hx => by
            obtain ⟨x0, hx0⟩ := DnsResponderSpec.nameExists_iff.mp hx
            exact hnex (DnsResponderSpec.nameExists_iff.mpr ⟨x0,
              { mem := hx0.mem, rclass := hx0.rclass, in_zone := hx0.in_zone,
                below := DnsResponderStore.below_congr (DnsResponderStore.eqv_refl _) hab.1 hx0.below }⟩))
    have hW : ∀ src wanted cn, DnsResponderLookupAbsent.WildOut MI config held z rp.qtype wanted cn src m A (first || rp.aa) (.Ok v) s' rp' →
        ((core.result.Result.Ok v : core.result.Result responder.resolve.Step responder.resolve.Full) = .Ok .Done → ∀ L, Built MI s' rp' L → OneTtl L.an) ∧
        (∀ a l, (core.result.Result.Ok v : core.result.Result responder.resolve.Step responder.resolve.Full) = .Ok (.Next a l) → ∃ A1, TInv MI config held Zs A1 false s' rp' a l) := by
      intro src wanted cn hw
      refine ⟨fun hr L hb => ?_, fun a l hr => ?_⟩
      · obtain ⟨L', w⟩ := hw.1 hr
        have hB := w.built
        obtain ⟨N, hN, hNs⟩ := w.wildAn
        rw [← built_unique hB hb, hN]
        exact hwild wanted cn src N hNs
      · obtain ⟨t, L, w⟩ := hw.2 a l hr
        have hni := w.nameAt; have hinv := w.inv; have hB := w.built; have hrc1 := w.rcode
        obtain ⟨N, hN, hNs⟩ := w.wildAn
        have hall := w.covered
        obtain ⟨j, y, hcr⟩ := w.row
        have hat := hcr.atSrc; have hy5 := hcr.isCname
        have hI1 : AInv MI config held .Answer L.an s' rp' := by
          exact DnsResponderLookupNegative.AInv.ofInv hinv (fun L0 hB0 => by rw [DnsResponderLookupNegative.built_unique hB0 hB])
        refine ⟨L.an, {
            ainv := hI1,
            zones := hdat,
            rcode := hrc1,
            named := ⟨t, hni⟩,
            fst := (fun h => by cases h),
            one := (by rw [hN]; exact hwild wanted cn src N hNs),
            kind := ?_ }⟩
        obtain ⟨x0, hx0, hx0s⟩ := hall j y hat
        rw [hN] at hx0 ⊢
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact kind_mono (fun y hy => List.mem_append_left _ hy) (hkind x hx)
        · obtain ⟨j', y', hat', rfl⟩ := hNs x hx
          obtain ⟨hyM', -, -⟩ := hsrc wanted cn src j' y' hat'
          refine Or.inr (Or.inr ⟨⟨_, by rw [← hzs]; exact hZm, (hf y' hyM').1.symm, And.intro hcont hnex⟩,
            x0, hx0, And.intro ?_ hx0s.1.1⟩)
          rw [(DnsResponderStore.sameRRSet_iff.mp hx0s.1).type]; exact hy5
    rcases hout with ⟨k, -, hw, hnx⟩ | ⟨-, hnx⟩
    · by_cases hwo : DnsResponderLookupAbsent.Occupied MI s z (Dns.wildcardLabel :: m.drop k)
      · obtain ⟨wanted, cn, -, -, hwo'⟩ := hw hwo
        exact hW _ wanted cn hwo'
      · exact ⟨fun hr => oneTtl_of_ainv ((hnx hwo).1 hr).1 hone, fun a l hr => absurd hr ((hnx hwo).2 a l)⟩
    · exact ⟨fun hr => oneTtl_of_ainv (hnx.1 hr).1 hone, fun a l hr => absurd hr (hnx.2 a l)⟩

/-- A completed walk from `TInv` ends with an answer of one TTL per RRSet. -/
theorem follows_ttl (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {Zs : List (Dns.Zone × Fin (2 ^ 16) × List Dns.RR)}
    {ask : responder.Ask} {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {at_ len : Usize}
    {first : Bool} {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (hF : DnsResponderLookupNegative.Follows MI ask s rp at_ len first s' rp') :
    ∀ {A}, TInv MI config held Zs A first s rp at_ len → ∀ L, Built MI s' rp' L → OneTtl L.an := by
  induction hF with
  | done h => intro A hT; exact (one_name_ttl MI hlaw hT ask h).1 rfl
  | next h1 _ ih =>
    intro A hT
    obtain ⟨A1, hT1⟩ := (one_name_ttl MI hlaw hT ask h1).2 _ _ rfl
    exact ih hT1

theorem eq_of_len_le_one {α : Type} {l : List α} (h : l.length ≤ 1) {a b : α} (ha : a ∈ l) (hb : b ∈ l) :
    a = b := by
  rcases l with _ | ⟨x, _ | ⟨y, l⟩⟩
  · cases ha
  · rw [List.mem_singleton] at ha hb; rw [ha, hb]
  · simp at h

/-- `DoneGroups.ttls` (RFC 2181 5.2; RFC 2308 3 for the negative SOA): the
RRs of one RRSet in a complete answer's full reply have one TTL. The answer
by the walk (`follows_ttl`); the authority and additional RRs are held RRs
or the one negative SOA (`DnsResponderLookupTail.Tl`); across sections no
two RRs share an RRSet (`done_answerSep`, `done_authoritySep`). -/
theorem done_ttls (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI) :
    ∀ {config s any query ask m q Q asked t len1 s1 self1 rp1 L},
      DoneGiven MI config s any query ask m q Q asked t len1 s1 self1 rp1 L →
        ∀ a ∈ (fullOf config.udp_payload Q rp1 q L).records, ∀ b ∈ (fullOf config.udp_payload Q rp1 q L).records,
          Dns.SameRRSet a b → a.ttlRaw = b.ttlRaw := by
  intro config s any query ask m q Q asked t len1 s1 self1 rp1 L hc a ha b hb hab
  have hsepA := done_answerSep MI hlaw hc
  have hsepN := done_authoritySep MI hlaw hc
  obtain ⟨-, -, hTl1, hTl2⟩ := done_ok MI hlaw hc
  have hAn : OneTtl L.an := by
    obtain ⟨I0, hrc0, hn0, hF⟩ := done_start MI hc
    have hg := hc.good; have hd := hc.decode; have hq1 := hc.question_eq; have hcls := hc.class_ok
    have hid := hc.id_eq; have hfl := hc.flags_eq; have hkind := hc.kind_eq; have hclass := hc.class_eq
    have ht := hc.stage_ref; have hlen1 := hc.qname_len; have hl1 := hc.stage_len_eq; have hat1 := hc.qname_at
    have hfol := hc.follow_ok; have hb := hc.built; have hf := hc.all_from
    exact follows_ttl MI hlaw hF {
      ainv := I0,
      zones := rfl,
      rcode := hrc0,
      named := ⟨_, hn0⟩,
      fst := (fun _ => rfl),
      one := (fun a ha => by cases ha),
      kind := (fun a ha => by cases ha) } L hb
  have hHT : DnsResponderStore.HeldTtls (dataOf MI s).held := hc.good.ttls
  have hrec : (fullOf config.udp_payload Q rp1 q L).records =
      (fullOf config.udp_payload Q rp1 q L).answer ++
        ((fullOf config.udp_payload Q rp1 q L).authority ++ (fullOf config.udp_payload Q rp1 q L).additionalRRs) := by
    unfold Dns.Message.records; rw [List.append_assoc]
  have hans : (fullOf config.udp_payload Q rp1 q L).answer = L.an := rfl
  rw [hrec] at ha hb
  rcases List.mem_append.mp ha with ha | ha <;> rcases List.mem_append.mp hb with hb | hb
  · rw [hans] at ha hb; exact hAn a ha b hb hab
  · exact absurd hab (hsepA a ha b hb)
  · exact absurd (DnsResponderStore.sameRRSet_symm hab) (hsepA b hb a ha)
  · rw [full_authority, full_additionalRRs] at ha hb
    rcases List.mem_append.mp ha with ha | ha <;> rcases List.mem_append.mp hb with hb | hb
    · rcases hTl2 with h1 | h1
      · rw [eq_of_len_le_one h1 ha hb]
      · exact hHT a (h1 a ha) b (h1 b hb) hab
    · exact absurd hab (hsepN a (by rw [full_authority]; exact ha) b (by rw [full_additionalRRs]; exact hb))
    · exact absurd (DnsResponderStore.sameRRSet_symm hab) (hsepN b (by rw [full_authority]; exact hb) a (by rw [full_additionalRRs]; exact ha))
    · exact hHT a (hTl1 a ha) b (hTl1 b hb) hab

end DnsResponderLookupMisc

