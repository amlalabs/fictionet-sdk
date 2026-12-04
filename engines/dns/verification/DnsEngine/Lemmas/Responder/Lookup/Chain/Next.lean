import DnsEngine.Lemmas.Responder.Lookup.Chain.Done

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupFrame DnsResponderLookupBuilt DnsResponderFinish
open DnsResponderLookupExact

namespace DnsResponderLookupChain
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
variable {M Z R B O S X : Type}

section Done2

variable (MI : responder.Memory M Z R B O S X)

variable {config : responder.Config} {held : List Dns.RR} {Zs : List (Dns.Zone × Fin (2 ^ 16) × List Dns.RR)}
  {q : Dns.Message} {qn : Dns.Question} {V : List Dns.Name} {A : List Dns.RR} {m : Dns.Name} {first : Bool}
  {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {at_ len : Usize}

/-- The name of the walk lies in the stage. -/
theorem name_in (hlaw : DnsResponderArena.MemoryLawful MI) (hm : DnsResponderLookupNegative.NameIs MI s rp at_ len m)
    {L : Nat} (hL : StageLen MI s L) : at_.val + len.val ≤ L ∧ len.val ≤ 65535 := by
  obtain ⟨st, -, -, hst, -⟩ := hlaw.2.2.2.2.1 s.arenas.stage
  have h1 := DnsResponderLookupAbsent.at_len (hm.2.2 st hst) (DnsResponderLookupAbsent.flat_pos m)
  have h2 := hL st hst
  have h3 : m.flat.length ≤ 255 := by rw [DnsResponderStore.flat_length]; exact hm.1.2
  simp only [wireOf, List.length_map, List.length_take] at h1
  have : st.length = st.val.length := rfl
  rw [hm.2.1]; omega

/-- A copy of the DNAME `y` the name `m` is too long below. -/
theorem yx_witness {x y : Dns.RR} {m t : Dns.Name} (hs : Dns.SameRR x y) (hyt : y.rdata = .fields [] [t] [])
    (hy39 : y.type.val = 39) (hmy : Dns.Name.AtOrBelow m y.name) (hne : ¬ Dns.Name.Equiv m y.name)
    (hsub : m.dnameSubstitute y.name t = .yxdomain) :
    x.type.val = 39 ∧ x.rclass = y.rclass ∧ Dns.Name.AtOrBelow m x.name ∧ ¬ Dns.Name.Equiv m x.name ∧
      x.rdata = .fields [] [t] [] ∧ m.dnameSubstitute x.name t = .yxdomain := by
  obtain ⟨⟨hn, hc, ht, -, -⟩, hd⟩ := hs
  have hmx : Dns.Name.AtOrBelow m x.name := below_congr (eqv_refl _) (eqv_symm hn) hmy
  have hnx : ¬ Dns.Name.Equiv m x.name := fun h => hne (eqv_trans' h hn)
  refine ⟨by rw [ht]; exact hy39, hc, hmx, hnx, rdata_fields (by rw [hd, hyt]; rfl), ?_⟩
  rw [dnameSubstitute_below hmy hne] at hsub
  rw [dnameSubstitute_below hmx hnx, DnsResponderLookupNegative.equiv_length hn]
  exact hsub

theorem done_dname (hlaw : DnsResponderArena.MemoryLawful MI)
    (hW : WalkInv MI config held Zs q qn V A m first s rp at_ len) {st : Slice U8} {best z d : Usize}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (hzone : responder.store.Server.best_zone MI s st at_ rp.qclass = ok (some best))
    (hz : responder.resolve.Server.ds_zone MI s best rp.qtype at_ = ok z)
    (ho : responder.store.Server.cut_of MI s z st at_ = ok none)
    (hb3 : responder.store.Server.name_exists MI s z st at_ = ok false)
    (hda : responder.store.Server.dname_above MI s z st at_ = ok (some d)) {s' rp'}
    (hdn : responder.resolve.Server.dname MI s { rp with aa := first || rp.aa } d at_ len = ok (.Ok .Done, s', rp')) :
    WalkOut MI Zs q qn V [m] first s' rp' := by
  have hncut := nc_cutnone MI hlaw hW hst hzone hz ho
  have hg := hW.ainv.good
  obtain ⟨rest, hx⟩ := drop_of_at (hW.named.2.2 st hst)
  obtain ⟨rfl, hzl, hzc, hcont⟩ := inzone MI hlaw hg hst at_ rp.qclass rp.qtype m rest hW.named.1 hx hzone hz ho
  obtain ⟨hj0, y0, hd_lt, hrr0, hzz, hkk, hmy0, hne0⟩ := DnsResponderLookupBuilt.dname_above_some MI hlaw hg z st
    at_ m rest hW.named.1 hx d hda
  obtain ⟨hil, y, t, hyr, hyt, htv, hy39, hdone, -⟩ := dname_ainv MI hlaw (hW.head MI) d at_ len hd_lt
    (fun hj => hkk) m hW.named.1 hW.named.2.1 hW.named.2.2 hdn
  have e : y0 = y := by
    have : (recordRows MI s)[d.val]'hj0 = (recordRows MI s)[d.val]'hil := rfl
    rw [this, hyr, Option.some.injEq] at hrr0; exact hrr0.symm
  subst e
  obtain ⟨A1, hA1, outcome⟩ := hdone rfl
  have hym : y0 ∈ (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.2 :=
    (DnsResponderStore.mem_zoneRRs MI s z.val y0).mpr ⟨d.val, hj0, by rw [hzz], hrr0⟩
  have hyc := DnsResponderLookupNegative.zone_rr_facts MI hg z.val hzl y0 hym
  have hcy := contains_up hcont hmy0 hyc.2
  have hnex := not_exists_of MI hlaw hg z hzl st at_ m rest hW.named.1 hx hb3
  have hycl : y0.rclass = qn.qclass := hyc.1.trans (Fin.ext (by rw [hzc, hW.qclass]))
  have hcopy : ∃ x ∈ A1, Dns.SameRR x y0 := by
    rcases hA1 with ⟨rfl, x, hx, hxs⟩ | rfl
    · exact ⟨x, hx, hxs⟩
    · exact ⟨y0, by simp, sameRR_refl' y0⟩
  have hprovY : ProvE Zs q y0 := by
    intro zd hzd hzc' hcx _ _
    have e := zone_unique MI hg (by rw [hW.zones]; exact hzd) z.val hzl (hzc'.trans hyc.1) hcx hcy
    subst e
    exact Or.inl ⟨y0, hym, sameRR_refl' y0⟩
  have hsub : ∀ x ∈ A1, x ∈ A ∨ x = y0 := by
    intro x hx
    rcases hA1 with ⟨rfl, -⟩ | rfl
    · exact Or.inl hx
    · rcases List.mem_append.mp hx with hx | hx
      · exact Or.inl hx
      · exact Or.inr (List.mem_singleton.mp hx)
  obtain ⟨x2, hx2, hx2s⟩ := hcopy
  rcases outcome with ⟨hI1, hrc1, haa1, _, _, hlong⟩ | ⟨stopType, headSame, _, valid, answerInv⟩
  · obtain ⟨-, -, L, hB, -, -, hLA⟩ := hI1
    have hsubyx : m.dnameSubstitute y0.name t = .yxdomain := by
      rw [dnameSubstitute_below hmy0 hne0]
      have : ¬ Dns.Name.wireLength (m.take (m.length - y0.name.length) ++ t) ≤ 255 := by
        rw [← DnsResponderStore.flat_length]; omega
      simp [this]
    obtain ⟨w1, w2, w3, w4, w5, w6⟩ := yx_witness hx2s hyt hy39 hmy0 hne0 hsubyx
    refine walk_close MI hW L hB ?_ ?_ ?_ ?_
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨hrc1, x2, by rw [hLA]; exact hx2, w1, w2.trans hycl, w3, w4, t, w5, w6⟩))))
      (fun hf => by rw [haa1]; exact hW.aaT MI) (fun _ _ => by rw [haa1]; exact hW.aaT MI)
      (fun _ _ _ _ _ => dsAt_of_not hncut) (fun _ _ _ => ne_noerror (by rw [hrc1, yxdomain_val]; decide))
    · intro x hx
      rw [hLA]
      rcases hA1 with ⟨rfl, -⟩ | rfl
      · exact hx
      · exact List.mem_append_left _ hx
    · intro full hfa hfr hfaa zd hin
      have e := inz_eq MI hg hW.zones z.val hzl (by rw [hzc, hW.qclass]) hcont hin
      subst e
      obtain ⟨hn0, hn1⟩ := yx_not full rp'.rcode hfr hrc1
      refine ⟨fun he => absurd he hnex, fun h => by rcases h with h | h <;> contradiction,
        fun h => absurd h hn0, fun h => by rcases h with h | h <;> contradiction, ?_⟩
      intro _ d' hd' _ hdt _ hmb _ target htg
      have e := dname_unique (zone_rules MI hg z.val hzl).2.2.1 hym hd' hy39 hdt hmy0 hmb
      subst e
      rw [hyt] at htg
      simp only [Dns.RData.fields.injEq, List.cons.injEq, and_true, true_and] at htg
      subst htg
      refine ⟨fun _ => ⟨by rw [hfr, hrc1, yxdomain_val]; rfl, by rw [hfaa, haa1]; exact hW.aaT MI,
        x2, by rw [hfa, hLA]; exact hx2, hx2s⟩, fun n' hn' => by rw [hsubyx] at hn'; cases hn'⟩
    · rw [hLA]
      intro x hx
      rcases hsub x hx with hx | rfl
      · exact hW.prov x hx
      · exact hprovY
    · rw [hLA]
      intro h5 h255 x hx hxc hx5 t' ht'
      rcases hsub x hx with hx | rfl
      · exact hW.targets h5 h255 x hx hxc hx5 t' ht'
      · rw [hy39] at hx5; cases hx5

  · obtain ⟨-, -, L, hB, -, -, hLA⟩ := answerInv
    have hrc1 := headSame.1.trans hW.rcode
    have hsubstitute : m.dnameSubstitute y0.name t = .redirected (m.take (m.length - y0.name.length) ++ t) := by
      rw [dnameSubstitute_below hmy0 hne0]
      simp [valid.2]
    have cnameType : (synthCname m y0 t).type.val = Dns.RRType.cname := by
      unfold synthCname
      rw [fin16_val, CNAME_val]
      rfl
    have hstop : qn.qtype.val ≠ Dns.RRType.cname → qn.qtype.val ≠ Dns.RRType.any → False := by
      intro notCname notAny
      rcases stopType with stop | stop
      · exact notCname (by
          rw [← hW.qtype]
          change rp.qtype.val = _
          rw [show rp.qtype = responder.store.CNAME from stop, CNAME_val]
          rfl)
      · exact notAny (by
          rw [← hW.qtype]
          change rp.qtype.val = _
          rw [show rp.qtype = responder.resolve.ANY from stop, DnsResponderLookupNegative.ANY_val]
          rfl)
    refine walk_close MI hW L hB ?_ ?_ ?_ ?_
      (Or.inr (Or.inl hrc1))
      (fun _ => by rw [headSame.2.1]; exact hW.aaT MI)
      (fun _ _ => by rw [headSame.2.1]; exact hW.aaT MI)
      (fun _ _ _ _ _ => dsAt_of_not hncut) (fun h5 h255 _ => (hstop h5 h255).elim)
    · intro x hx
      rw [hLA]
      apply List.mem_append_left
      rcases hA1 with ⟨rfl, -⟩ | rfl
      · exact hx
      · exact List.mem_append_left _ hx
    · intro full hfa hfr hfaa zd hin
      have e := inz_eq MI hg hW.zones z.val hzl (by rw [hzc, hW.qclass]) hcont hin
      subst e
      have noRecord : ∀ r ∈ (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.2,
          ¬ Dns.Name.Equiv r.name m := by
        intro r member eqName
        have facts := DnsResponderLookupNegative.zone_rr_facts MI hg z.val hzl r member
        exact hnex ⟨r, member, facts.1, facts.2, below_of_eqv eqName⟩
      refine ⟨fun he => absurd he hnex,
        fun _ _ _ r member _ eqName _ _ => absurd eqName (noRecord r member),
        fun _ _ r member _ eqName _ => absurd eqName (noRecord r member),
        fun _ ⟨_, r, member, _, eqName, _⟩ => absurd eqName (noRecord r member), ?_⟩
      intro _ d' hd' _ hdt _ hmb _ target htg
      have e := dname_unique (zone_rules MI hg z.val hzl).2.2.1 hym hd' hy39 hdt hmy0 hmb
      subst d'
      rw [hyt] at htg
      simp only [Dns.RData.fields.injEq, List.cons.injEq, and_true, true_and] at htg
      subst target
      constructor
      · intro overflow
        rw [hsubstitute] at overflow
        cases overflow
      intro n' redirects
      rw [hsubstitute] at redirects
      cases redirects
      refine ⟨Or.inl ?_, ?_, ⟨x2, ?_, hx2s⟩, ⟨synthCname m y0 t, ?_, eqv_refl _, ?_, rfl⟩⟩
      · rw [hfr, hrc1, noerror_val]
        rfl
      · rw [hfaa, headSame.2.1]
        exact hW.aaT MI
      · rw [hfa, hLA]
        exact List.mem_append_left _ hx2
      · rw [hfa, hLA]
        simp
      · exact ⟨hy39, cnameType, rfl, t, _, hyt, rfl, _, hsubstitute, eqv_refl _⟩
    · rw [hLA]
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · rcases hsub x hx with hx | rfl
        · exact hW.prov x hx
        · exact hprovY
      · rw [List.mem_singleton] at hx
        subst hx
        intro zd hzd hzc' hcx _ hex
        exfalso
        have e := zone_unique MI hg (by rw [hW.zones]; exact hzd) z.val hzl
          (hzc'.trans hyc.1) hcx hcont
        subst e
        exact hnex hex
    · intro notCname notAny
      rcases stopType with stop | stop
      · exact False.elim (notCname (by
          rw [← hW.qtype]
          change rp.qtype.val = _
          rw [show rp.qtype = responder.store.CNAME from stop, CNAME_val]
          rfl))
      · exact False.elim (notAny (by
          rw [← hW.qtype]
          change rp.qtype.val = _
          rw [show rp.qtype = responder.resolve.ANY from stop, DnsResponderLookupNegative.ANY_val]
          rfl))

theorem done_absent (hlaw : DnsResponderArena.MemoryLawful MI)
    (hW : WalkInv MI config held Zs q qn V A m first s rp at_ len) {st : Slice U8} {best z : Usize}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (hzone : responder.store.Server.best_zone MI s st at_ rp.qclass = ok (some best))
    (hz : responder.resolve.Server.ds_zone MI s best rp.qtype at_ = ok z)
    (ho : responder.store.Server.cut_of MI s z st at_ = ok none)
    (hb3 : responder.store.Server.name_exists MI s z st at_ = ok false)
    (hda : responder.store.Server.dname_above MI s z st at_ = ok none) (ask : responder.Ask) {s' rp'}
    (habs : responder.resolve.Server.absent MI s { rp with aa := first || rp.aa } z at_ len ask =
      ok (.Ok .Done, s', rp')) (hnl : first = true ∨ responder.resolve.Server.followed MI s rp at_ = ok false) :
    WalkOut MI Zs q qn V [m] first s' rp' := by
  have hncut := nc_cutnone MI hlaw hW hst hzone hz ho
  have hg := hW.ainv.good
  obtain ⟨rest, hx⟩ := drop_of_at (hW.named.2.2 st hst)
  obtain ⟨rfl, hzl, hzc, hcont⟩ := inzone MI hlaw hg hst at_ rp.qclass rp.qtype m rest hW.named.1 hx hzone hz ho
  have hzlen : z.val < s.zones_len.val := by
    rw [← DnsResponderStore.zoneRows_length MI (hg.toW MI none)]; exact hzl
  have hnex := not_exists_of MI hlaw hg z hzl st at_ m rest hW.named.1 hx hb3
  have hrules := absent_rules MI hlaw hg z hzl st at_ m rest hW.named.1 hx hnex hda
  obtain ⟨Ls, hLs⟩ := stageLen_of MI hlaw s
  have hmv := (DnsResponderLookupFrame.absent_moves MI hlaw _ Ls s { rp with aa := first || rp.aa } z at_ len ask
    le_rfl hLs (DnsResponderLookup.storeGood_rowsShort MI hlaw hg) (name_in MI hlaw hW.named hLs) habs).1
  have hout := DnsResponderLookupAbsent.absent_spec MI hlaw (hW.head MI) hW.rcode z hzlen at_ len m hW.named ask habs
  have hf := DnsResponderLookupNegative.zone_rr_facts MI hg z.val hzl
  have hcl : (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.1 = qn.qclass := Fin.ext (by rw [hzc, hW.qclass])
  -- the NXDOMAIN ends
  have hnxd : DnsResponderLookupAbsent.NxOut MI config held A (first || rp.aa) (.Ok .Done) s' rp' →
      WalkOut MI Zs q qn V [m] first s' rp' := by
    intro hnx
    obtain ⟨hI1, hrc1, haa1⟩ := hnx.1 rfl
    obtain ⟨-, -, L, hB, -, -, hLA⟩ := hI1
    refine walk_close MI hW L hB (fun x hx => by rw [hLA]; exact hx) ?_ (by rw [hLA]; exact hW.prov)
      (by rw [hLA]; exact hW.targets) (Or.inr (Or.inr (Or.inl hrc1))) (fun hf => by rw [haa1]; exact hW.aaT MI)
      (fun _ _ => by rw [haa1]; exact hW.aaT MI) (fun _ _ _ _ _ => dsAt_of_not hncut)
      (fun _ _ _ => ne_noerror (by rw [hrc1, nxdomain_val]; decide))
    intro full _ _ _ zd hin
    have e := inz_eq MI hg hW.zones z.val hzl (by rw [hzc, hW.qclass]) hcont hin
    subst e
    exact hrules full qn
  rcases hout with ⟨k, -, -, -, -, hw, hnx⟩ | ⟨-, hnx⟩
  · by_cases hwo : DnsResponderLookupAbsent.Occupied MI s z (Dns.wildcardLabel :: m.drop k)
    · obtain ⟨cn, -, hwc⟩ := hw hwo
      obtain ⟨L, hB, -, hrc1, haa1, ⟨N, hN, hNs⟩, -, hno5⟩ := hwc.1 rfl
      have hNx : ∀ x ∈ N, ∃ y, y ∈ (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.2 ∧
          x = { y with «name» := m } := by
        intro x hx
        obtain ⟨j, y, hat, rfl⟩ := hNs x hx
        obtain ⟨hj, hy, hyz, -⟩ := DnsResponderLookupNegative.AtSrc.keeps' hmv.keeps hat
        exact ⟨y, (DnsResponderStore.mem_zoneRRs MI s z.val y).mpr ⟨j, hj, by rw [hyz], hy⟩, rfl⟩
      have hkeep : qn.qtype.val ≠ Dns.RRType.cname → qn.qtype.val ≠ Dns.RRType.any →
          ∀ x ∈ L.an, x.type.val = Dns.RRType.cname → x ∈ A := by
        intro h5 h255 x hx hx5
        rw [hN] at hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hx
        · obtain ⟨j, y, hat, rfl⟩ := hNs x hx
          exact absurd hx5 (hno5 (by rw [hW.qtype]; exact h5) (by rw [hW.qtype]; exact h255) j y hat)
      refine walk_close MI hW L hB (fun x hx => by rw [hN]; exact List.mem_append_left _ hx) ?_ ?_ ?_
        (Or.inr (Or.inl hrc1)) (fun hf => by rw [haa1]; exact hW.aaT MI) (fun _ _ => by rw [haa1]; exact hW.aaT MI)
        (fun _ _ _ _ _ => dsAt_of_not hncut) (hW.loopOut MI hlaw hnl hkeep)
      · intro full _ _ _ zd hin
        have e := inz_eq MI hg hW.zones z.val hzl (by rw [hzc, hW.qclass]) hcont hin
        subst e
        exact hrules full qn
      · rw [hN]
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hW.prov x hx
        · obtain ⟨y, hy, rfl⟩ := hNx x hx
          intro zd hzd hzc' hcx _ hex
          exfalso
          have e := zone_unique MI hg (by rw [hW.zones]; exact hzd) z.val hzl (hzc'.trans (hf y hy).1) hcx hcont
          subst e
          exact hnex hex
      · rw [hN]
        intro h5 h255 x hx hxc hx5 t ht
        rcases List.mem_append.mp hx with hx | hx
        · exact hW.targets h5 h255 x hx hxc hx5 t ht
        · obtain ⟨j, y, hat, rfl⟩ := hNs x hx
          exact absurd hx5 (hno5 (by rw [hW.qtype]; exact h5) (by rw [hW.qtype]; exact h255) j y hat)
    · exact hnxd (hnx hwo)
  · exact hnxd hnx

end Done2

section Next

variable (MI : responder.Memory M Z R B O S X)

variable {config : responder.Config} {held : List Dns.RR} {Zs : List (Dns.Zone × Fin (2 ^ 16) × List Dns.RR)}
  {q : Dns.Message} {qn : Dns.Question} {V : List Dns.Name} {A : List Dns.RR} {m : Dns.Name} {first : Bool}
  {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {at_ len : Usize}

theorem WalkInv.qname_in (hW : WalkInv MI config held Zs q qn V A m first s rp at_ len) :
    ∃ v ∈ V ++ [m], Dns.Name.Equiv v qn.qname := by
  cases hf : first
  · obtain ⟨v, hv, hvq⟩ := (hW.later hf).2; exact ⟨v, List.mem_append_left _ hv, hvq⟩
  · exact ⟨m, by simp, (hW.fst hf).2⟩

theorem WalkInv.settled' (hW : WalkInv MI config held Zs q qn V A m first s rp at_ len) {A' : List Dns.RR}
    (hA : ∀ x ∈ A, x ∈ A') (hm : Settled Zs q qn A' m) : ∀ v ∈ V ++ [m], Settled Zs q qn A' v := by
  intro v hv
  rcases List.mem_append.mp hv with hv | hv
  · exact settled_mono (hW.settled v hv) hA
  · rw [List.mem_singleton] at hv; subst hv; exact hm

theorem WalkInv.owners' (hW : WalkInv MI config held Zs q qn V A m first s rp at_ len) {x : Dns.RR} (hx : x ∈ A)
    (h5 : x.type.val = Dns.RRType.cname) : ∃ v ∈ V ++ [m], Dns.Name.Equiv x.name v := by
  obtain ⟨v, hv, hxv⟩ := hW.owners x hx h5; exact ⟨v, List.mem_append_left _ hv, hxv⟩

theorem WalkInv.targets' (hW : WalkInv MI config held Zs q qn V A m first s rp at_ len) (t : Dns.Name)
    (h5 : qn.qtype.val ≠ Dns.RRType.cname) (h255 : qn.qtype.val ≠ Dns.RRType.any) {x : Dns.RR} (hx : x ∈ A)
    (hxc : x.rclass = qn.qclass) (hx5 : x.type.val = Dns.RRType.cname) (u : Dns.Name) (hu : x.rdata = .cname u) :
    ∃ v ∈ V ++ [m] ++ [t], Dns.Name.Equiv v u := by
  obtain ⟨v, hv, hvu⟩ := hW.targets h5 h255 x hx hxc hx5 u hu; exact ⟨v, List.mem_append_left _ hv, hvu⟩

theorem no_dname (hlaw : DnsResponderArena.MemoryLawful MI) {s : responder.Server M Z R B O S X}
    (hg : DnsResponderStore.StoreGood MI config s) (z : Usize) (hzl : z.val < (zoneRows MI s).length)
    (x : Slice U8) (a : Usize) (n : Dns.Name) (rest : Dns.Bytes) (hv : Dns.Name.Valid n)
    (hx : (x.val.drop a.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ rest)
    (h : responder.store.Server.dname_above MI s z x a = ok none) (A : List Dns.RR) :
    DnameDone (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)) n A := by
  obtain ⟨o, ho, hnone⟩ := DnsResponderStore.dname_above_spec MI hlaw (hg.toW MI none) z x a n rest hv hx
  rw [h, ok.injEq] at ho; subst ho
  intro d hd _ hdt _ hmb hmne
  obtain ⟨j, hj, hjz, hjr⟩ := (DnsResponderStore.mem_zoneRRs MI s z.val d).mp hd
  exact absurd ⟨hmb, hmne⟩ (hnone rfl j hj d hjr (UScalar.eq_of_val_eq hjz)
    (kind_of_type hjr (by rw [hdt, DNAME_val])))

theorem canon_exclusive {rs : List Dns.RR} (hr : Dns.CnameExclusive rs) {a b : Dns.RR} (ha : a ∈ rs) (hb : b ∈ rs)
    (ha5 : a.type.val = Dns.RRType.cname) (hb5 : b.type.val = Dns.RRType.cname) (hn : Dns.Name.Equiv b.name a.name)
    (hc : b.rclass = a.rclass) : b.rdata.canon = a.rdata.canon := by
  rcases hr a ha ha5 b hb hn hc with h | h | h | h | h | ⟨-, h⟩
  all_goals first | exact h | (exfalso; rw [hb5] at h; revert h; decide)

theorem next_node (hlaw : DnsResponderArena.MemoryLawful MI)
    (hW : WalkInv MI config held Zs q qn V A m first s rp at_ len) {st : Slice U8} {best z : Usize}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (hzone : responder.store.Server.best_zone MI s st at_ rp.qclass = ok (some best))
    (hz : responder.resolve.Server.ds_zone MI s best rp.qtype at_ = ok z)
    (ho : responder.store.Server.cut_of MI s z st at_ = ok none) {a l : Usize} {s1 rp1}
    (hnode : responder.resolve.Server.node MI s { rp with aa := first || rp.aa } z at_ len =
      ok (.Ok (.Next a l), s1, rp1))
    (hdat : (dataOf MI s1).zones = (dataOf MI s).zones) (hqt : rp1.qtype = rp.qtype) (hqc : rp1.qclass = rp.qclass)
    (hnl : first = true ∨ responder.resolve.Server.followed MI s rp at_ = ok false) :
    ∃ A1 t, WalkInv MI config held Zs q qn (V ++ [m]) A1 t false s1 rp1 a l := by
  have hncut := nc_cutnone MI hlaw hW hst hzone hz ho
  have hg := hW.ainv.good
  obtain ⟨rest, hx⟩ := drop_of_at (hW.named.2.2 st hst)
  obtain ⟨rfl, hzl, hzc, hcont⟩ := inzone MI hlaw hg hst at_ rp.qclass rp.qtype m rest hW.named.1 hx hzone hz ho
  have hzlen : z.val < s.zones_len.val := by
    rw [← DnsResponderStore.zoneRows_length MI (hg.toW MI none)]; exact hzl
  obtain ⟨hnext, -⟩ := node_ainv MI hlaw (hW.head MI) z at_ len hzlen m hW.named.1 hW.named.2.2 hnode
  obtain ⟨hq5, hq255, hnb, hsh, c, hc, y, hyr, hcz, hck, hym, hI1, t, hyt, htv, hl, hsn⟩ := hnext a l rfl
  have h5 : qn.qtype.val ≠ Dns.RRType.cname := fun h => hq5 ((kind_eq_iff _ _).mpr
    (by show rp.qtype.val = _; rw [hW.qtype, h, CNAME_val]; rfl))
  have h255 : qn.qtype.val ≠ Dns.RRType.any := fun h => hq255 ((kind_eq_iff _ _).mpr
    (by show rp.qtype.val = _; rw [hW.qtype, h, DnsResponderLookupNegative.ANY_val]; rfl))
  have hyM : y ∈ (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.2 := (mem_rows MI).mpr ⟨c, hc, by rw [hcz], hyr⟩
  have hf := DnsResponderLookupNegative.zone_rr_facts MI hg z.val hzl
  have hy5 : y.type.val = Dns.RRType.cname := by rw [type_val hyr, hck, CNAME_val]; rfl
  have hycl : y.rclass = qn.qclass := (hf y hyM).1.trans (Fin.ext (by rw [hzc, hW.qclass]))
  have hcy := DnsResponderLookupNegative.contains_congr (eqv_symm hym) hcont
  refine ⟨A ++ [y], t, ⟨hI1, by rw [hdat]; exact hW.zones, by rw [hsh.1]; exact hW.rcode, ⟨htv, hl, hsn⟩,
    by rw [hqt]; exact hW.qtype, by rw [hqc]; exact hW.qclass, fun h => (by cases h),
    fun _ => ⟨by rw [hsh.2.1]; exact hW.aaT MI, hW.qname_in MI⟩, ?_, ?_, ?_, ?_, ?_, nocut_snoc hW.nocut hncut, fun _ => ⟨h5, h255⟩, ?_⟩⟩
  · refine hW.settled' MI (fun x hx => List.mem_append_left _ hx) fun zd hin => ?_
    have e := inz_eq MI hg hW.zones z.val hzl (by rw [hzc, hW.qclass]) hcont hin
    subst e
    refine Or.inl ⟨h5, h255, ⟨y, hyM, (hf y hyM).1, hym, hy5⟩,
      fun hB => hnb ((besideAt_iff MI hg z hzl rp.qtype m).mpr (by rw [hW.qtype]; exact hB)),
      fun c' hc' hcl' hcn' ht' => ⟨y, by simp, ?_⟩⟩
    exact sameRR_cname hy5 ht' (eqv_trans' hym (eqv_symm hcn')) ((hf y hyM).1.trans hcl'.symm)
      (canon_exclusive (zone_rules MI hg z.val hzl).2.1 hyM hc' hy5 ht' (eqv_trans' hcn' (eqv_symm hym))
        (hcl'.trans (hf y hyM).1.symm)).symm
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hW.prov x hx
    · rw [List.mem_singleton] at hx; subst hx
      intro zd hzd hzc' hcx _ _
      have e := zone_unique MI hg (by rw [hW.zones]; exact hzd) z.val hzl (hzc'.trans (hf x hyM).1) hcx hcy
      subst e
      exact Or.inl ⟨x, hyM, sameRR_refl' x⟩
  · intro x hx h5'
    rcases List.mem_append.mp hx with hx | hx
    · exact hW.owners' MI hx h5'
    · rw [List.mem_singleton] at hx; subst hx; exact ⟨m, by simp, hym⟩
  · intro h5' h255' x hx hxc hx5 u hu
    rcases List.mem_append.mp hx with hx | hx
    · exact hW.targets' MI t h5' h255' hx hxc hx5 u hu
    · rw [List.mem_singleton] at hx; subst hx
      rw [hyt] at hu
      simp only [Dns.RData.cname.injEq] at hu
      subst hu
      exact ⟨t, by simp, eqv_refl _⟩
  · intro h5' h255'
    exact .cname y t (by simp) hycl hy5 hyt
      (.equiv m y.name (answerName_mono (hW.reach h5' h255') (fun x hx => List.mem_append_left _ hx))
        (eqv_symm hym)) h5' h255'
  · refine followedChain_next hW.chain (fun r hr => List.mem_append_left _ hr)
      (by simp) hy5 hycl hym hyt (eqv_refl _) (hW.fresh MI hlaw hnl) fun x hx _ => ?_
    rcases List.mem_append.mp hx with hx | hx
    · exact Or.inl hx
    · rw [List.mem_singleton] at hx; subst hx; exact Or.inr (sameEdge_refl _)

theorem next_dsNode (hlaw : DnsResponderArena.MemoryLawful MI) (hq : q.question = [qn])
    (hW : WalkInv MI config held Zs q qn V A m first s rp at_ len) {st : Slice U8} {best z cut : Usize}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (hzone : responder.store.Server.best_zone MI s st at_ rp.qclass = ok (some best))
    (hz : responder.resolve.Server.ds_zone MI s best rp.qtype at_ = ok z)
    (ho : responder.store.Server.cut_of MI s z st at_ = ok (some cut))
    (hb : responder.resolve.Server.at_cut MI s cut at_ = ok true) (hqd : rp.qtype = responder.store.DS)
    {a l : Usize} {s1 rp1}
    (hnode : responder.resolve.Server.node MI s { rp with aa := first || rp.aa } z at_ len =
      ok (.Ok (.Next a l), s1, rp1))
    (_hdat : (dataOf MI s1).zones = (dataOf MI s).zones) (_hqt : rp1.qtype = rp.qtype) (_hqc : rp1.qclass = rp.qclass) :
    ∃ A1 t, WalkInv MI config held Zs q qn (V ++ [m]) A1 t false s1 rp1 a l := by
  have hg := hW.ainv.good
  obtain ⟨rest, hx⟩ := drop_of_at (hW.named.2.2 st hst)
  obtain ⟨hzl, -, -⟩ := dsnode_exempt MI hlaw hg q qn hq hst at_ rp.qclass rp.qtype hW.qclass hW.qtype m rest
    hW.named.1 hx hzone hz ho hb hqd
  have hzlen : z.val < s.zones_len.val := by
    rw [← DnsResponderStore.zoneRows_length MI (hg.toW MI none)]; exact hzl
  obtain ⟨hnext, -⟩ := node_ainv MI hlaw (hW.head MI) z at_ len hzlen m hW.named.1 hW.named.2.2 hnode
  obtain ⟨-, -, -, -, c, hc, y, hyr, hcz, hck, hym, -⟩ := hnext a l rfl
  have hyM : y ∈ (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.2 := (mem_rows MI).mpr ⟨c, hc, by rw [hcz], hyr⟩
  have hf := DnsResponderLookupNegative.zone_rr_facts MI hg z.val hzl
  have hy5 : y.type.val = Dns.RRType.cname := by rw [type_val hyr, hck, CNAME_val]; rfl
  -- a CNAME at the name would sit beside the cut's NS RR (RFC 2181 10.1)
  exfalso
  obtain ⟨_, c0, hc0, hc0n⟩ := found_cut MI hlaw hg z hzlen hst at_ m rest hW.named.1 hx ho hb
  obtain ⟨-, -, -, r, hrM, hrc0, hrcl, hrns⟩ := (zone_rules MI hg z.val hzl).1.2.2.2.1 c0 hc0
  rcases (zone_rules MI hg z.val hzl).2.1 y hyM hy5 r hrM (eqv_trans' hrc0 (eqv_trans' hc0n (eqv_symm hym)))
      (hrcl.trans (hf y hyM).1.symm) with h | h | h | h | h | ⟨h, -⟩ <;>
    (rw [hrns] at h; revert h; decide)

theorem next_dname (hlaw : DnsResponderArena.MemoryLawful MI)
    (hW : WalkInv MI config held Zs q qn V A m first s rp at_ len) {st : Slice U8} {best z d : Usize}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (hzone : responder.store.Server.best_zone MI s st at_ rp.qclass = ok (some best))
    (hz : responder.resolve.Server.ds_zone MI s best rp.qtype at_ = ok z)
    (ho : responder.store.Server.cut_of MI s z st at_ = ok none)
    (hb3 : responder.store.Server.name_exists MI s z st at_ = ok false)
    (hda : responder.store.Server.dname_above MI s z st at_ = ok (some d)) {a l : Usize} {s1 rp1}
    (hdn : responder.resolve.Server.dname MI s { rp with aa := first || rp.aa } d at_ len =
      ok (.Ok (.Next a l), s1, rp1))
    (hdat : (dataOf MI s1).zones = (dataOf MI s).zones) (hqt : rp1.qtype = rp.qtype) (hqc : rp1.qclass = rp.qclass)
    (hnl : first = true ∨ responder.resolve.Server.followed MI s rp at_ = ok false) :
    ∃ A1 t, WalkInv MI config held Zs q qn (V ++ [m]) A1 t false s1 rp1 a l := by
  have hncut := nc_cutnone MI hlaw hW hst hzone hz ho
  have hg := hW.ainv.good
  obtain ⟨rest, hx⟩ := drop_of_at (hW.named.2.2 st hst)
  obtain ⟨rfl, hzl, hzc, hcont⟩ := inzone MI hlaw hg hst at_ rp.qclass rp.qtype m rest hW.named.1 hx hzone hz ho
  obtain ⟨hj0, y0, hd_lt, hrr0, hzz, hkk, hmy0, hne0⟩ := DnsResponderLookupBuilt.dname_above_some MI hlaw hg z st
    at_ m rest hW.named.1 hx d hda
  obtain ⟨hil, y, t, hyr, hyt, htv, hy39, -, hnext⟩ := dname_ainv MI hlaw (hW.head MI) d at_ len hd_lt
    (fun hj => hkk) m hW.named.1 hW.named.2.1 hW.named.2.2 hdn
  have e : y0 = y := by
    have : (recordRows MI s)[d.val]'hj0 = (recordRows MI s)[d.val]'hil := rfl
    rw [this, hyr, Option.some.injEq] at hrr0; exact hrr0.symm
  subst e
  obtain ⟨A1, hA1, hsh, hyl, hvalid, hl, hsn, hI1, noCname, noAny⟩ := hnext a l rfl
  have h5 : qn.qtype.val ≠ Dns.RRType.cname := fun h => noCname ((kind_eq_iff _ _).mpr
    (by show rp.qtype.val = _; rw [hW.qtype, h, CNAME_val]; rfl))
  have h255 : qn.qtype.val ≠ Dns.RRType.any := fun h => noAny ((kind_eq_iff _ _).mpr
    (by show rp.qtype.val = _; rw [hW.qtype, h, DnsResponderLookupNegative.ANY_val]; rfl))
  have hym : y0 ∈ (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.2 :=
    (DnsResponderStore.mem_zoneRRs MI s z.val y0).mpr ⟨d.val, hj0, by rw [hzz], hrr0⟩
  have hyc := DnsResponderLookupNegative.zone_rr_facts MI hg z.val hzl y0 hym
  have hcy := contains_up hcont hmy0 hyc.2
  have hnex := not_exists_of MI hlaw hg z hzl st at_ m rest hW.named.1 hx hb3
  have hycl : y0.rclass = qn.qclass := hyc.1.trans (Fin.ext (by rw [hzc, hW.qclass]))
  have hred : m.dnameSubstitute y0.name t = .redirected (m.take (m.length - y0.name.length) ++ t) := by
    rw [dnameSubstitute_below hmy0 hne0]; simp [hvalid.2]
  have hc5 : (synthCname m y0 t).type.val = Dns.RRType.cname := by
    unfold synthCname; rw [fin16_val, CNAME_val]; rfl
  have hsub : ∀ x ∈ A1, x ∈ A ∨ x = y0 := by
    intro x hx
    rcases hA1 with ⟨rfl, -⟩ | rfl
    · exact Or.inl hx
    · rcases List.mem_append.mp hx with hx | hx
      · exact Or.inl hx
      · exact Or.inr (List.mem_singleton.mp hx)
  have hAA : ∀ x ∈ A, x ∈ A1 ++ [synthCname m y0 t] := by
    intro x hx
    rcases hA1 with ⟨rfl, -⟩ | rfl
    · exact List.mem_append_left _ hx
    · exact List.mem_append_left _ (List.mem_append_left _ hx)
  refine ⟨A1 ++ [synthCname m y0 t], m.take (m.length - y0.name.length) ++ t, ⟨hI1, by rw [hdat]; exact hW.zones,
    by rw [hsh.1]; exact hW.rcode, ⟨hvalid, hl, hsn⟩, by rw [hqt]; exact hW.qtype, by rw [hqc]; exact hW.qclass,
    fun h => (by cases h), fun _ => ⟨by rw [hsh.2.1]; exact hW.aaT MI, hW.qname_in MI⟩, ?_, ?_, ?_, ?_, ?_, nocut_snoc hW.nocut hncut, fun _ => ⟨h5, h255⟩, ?_⟩⟩
  · refine hW.settled' MI hAA fun zd hin => ?_
    have e := inz_eq MI hg hW.zones z.val hzl (by rw [hzc, hW.qclass]) hcont hin
    subst e
    refine Or.inr ⟨hnex, fun d' hd' _ hdt _ hmb _ target htg => ?_⟩
    have e := dname_unique (zone_rules MI hg z.val hzl).2.2.1 hym hd' hy39 hdt hmy0 hmb
    subst d'
    rw [hyt] at htg
    simp only [Dns.RData.fields.injEq, List.cons.injEq, and_true, true_and] at htg
    subst target
    refine ⟨⟨_, hred⟩, ?_, synthCname m y0 t, by simp, eqv_refl _,
      ⟨hy39, hc5, rfl, t, _, hyt, rfl, _, hred, eqv_refl _⟩, rfl⟩
    rcases hA1 with ⟨rfl, x, hx, hxs⟩ | rfl
    · exact ⟨x, List.mem_append_left _ hx, hxs⟩
    · exact ⟨y0, by simp, sameRR_refl' y0⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · rcases hsub x hx with hx | rfl
      · exact hW.prov x hx
      · intro zd hzd hzc' hcx _ _
        have e := zone_unique MI hg (by rw [hW.zones]; exact hzd) z.val hzl (hzc'.trans hyc.1) hcx hcy
        subst e
        exact Or.inl ⟨x, hym, sameRR_refl' x⟩
    · rw [List.mem_singleton] at hx; subst hx
      intro zd hzd hzc' hcx _ hex
      exfalso
      have e := zone_unique MI hg (by rw [hW.zones]; exact hzd) z.val hzl (hzc'.trans hyc.1) hcx hcont
      subst e
      exact hnex hex
  · intro x hx h5'
    rcases List.mem_append.mp hx with hx | hx
    · rcases hsub x hx with hx | rfl
      · exact hW.owners' MI hx h5'
      · rw [hy39] at h5'; cases h5'
    · rw [List.mem_singleton] at hx; subst hx; exact ⟨m, by simp, eqv_refl _⟩
  · intro h5' h255' x hx hxc hx5 u hu
    rcases List.mem_append.mp hx with hx | hx
    · rcases hsub x hx with hx | rfl
      · exact hW.targets' MI _ h5' h255' hx hxc hx5 u hu
      · rw [hy39] at hx5; cases hx5
    · rw [List.mem_singleton] at hx; subst hx
      have : u = m.take (m.length - y0.name.length) ++ t := by
        simp only [synthCname, Dns.RData.cname.injEq] at hu; exact hu.symm
      subst this
      exact ⟨_, by simp, eqv_refl _⟩
  · intro h5' h255'
    exact .cname (synthCname m y0 t) _ (by simp) hycl hc5 rfl
      (answerName_mono (hW.reach h5' h255') hAA) h5' h255'
  · refine followedChain_next hW.chain hAA
      (by simp) hc5 hycl (eqv_refl _) rfl (eqv_refl _) (hW.fresh MI hlaw hnl) fun x hx h5' => ?_
    rcases List.mem_append.mp hx with hx | hx
    · rcases hsub x hx with hx | rfl
      · exact Or.inl hx
      · rw [hy39] at h5'; cases h5'
    · rw [List.mem_singleton] at hx; subst hx; exact Or.inr (sameEdge_refl _)

theorem next_absent (hlaw : DnsResponderArena.MemoryLawful MI)
    (hW : WalkInv MI config held Zs q qn V A m first s rp at_ len) {st : Slice U8} {best z : Usize}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (hzone : responder.store.Server.best_zone MI s st at_ rp.qclass = ok (some best))
    (hz : responder.resolve.Server.ds_zone MI s best rp.qtype at_ = ok z)
    (ho : responder.store.Server.cut_of MI s z st at_ = ok none)
    (hb3 : responder.store.Server.name_exists MI s z st at_ = ok false)
    (hda : responder.store.Server.dname_above MI s z st at_ = ok none) (ask : responder.Ask) {a l : Usize} {s1 rp1}
    (habs : responder.resolve.Server.absent MI s { rp with aa := first || rp.aa } z at_ len ask =
      ok (.Ok (.Next a l), s1, rp1))
    (hdat : (dataOf MI s1).zones = (dataOf MI s).zones) (hqt : rp1.qtype = rp.qtype) (hqc : rp1.qclass = rp.qclass)
    (hnl : first = true ∨ responder.resolve.Server.followed MI s rp at_ = ok false) :
    ∃ A1 t, WalkInv MI config held Zs q qn (V ++ [m]) A1 t false s1 rp1 a l := by
  have hncut := nc_cutnone MI hlaw hW hst hzone hz ho
  have hg := hW.ainv.good
  obtain ⟨rest, hx⟩ := drop_of_at (hW.named.2.2 st hst)
  obtain ⟨rfl, hzl, hzc, hcont⟩ := inzone MI hlaw hg hst at_ rp.qclass rp.qtype m rest hW.named.1 hx hzone hz ho
  have hzlen : z.val < s.zones_len.val := by
    rw [← DnsResponderStore.zoneRows_length MI (hg.toW MI none)]; exact hzl
  have hnex := not_exists_of MI hlaw hg z hzl st at_ m rest hW.named.1 hx hb3
  obtain ⟨Ls, hLs⟩ := stageLen_of MI hlaw s
  have hmv := (DnsResponderLookupFrame.absent_moves MI hlaw _ Ls s { rp with aa := first || rp.aa } z at_ len ask
    le_rfl hLs (DnsResponderLookup.storeGood_rowsShort MI hlaw hg) (name_in MI hlaw hW.named hLs) habs).1
  have hout := DnsResponderLookupAbsent.absent_spec MI hlaw (hW.head MI) hW.rcode z hzlen at_ len m hW.named ask habs
  have hf := DnsResponderLookupNegative.zone_rr_facts MI hg z.val hzl
  have hcl : (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.1 = qn.qclass := Fin.ext (by rw [hzc, hW.qclass])
  have hwild : ∀ src cn, DnsResponderLookupAbsent.WildOut MI config held z rp.qtype cn src m A (first || rp.aa)
      (.Ok (.Next a l)) s1 rp1 → ∃ A1 t, WalkInv MI config held Zs q qn (V ++ [m]) A1 t false s1 rp1 a l := by
    intro src cn hw
    obtain ⟨t, L, hni, hinv, hB, hrc1, haa1, ⟨N, hN, hNs⟩, hall, hq5, hq255, j, y, hat, hy5, hyt⟩ := hw.2 a l rfl
    have h5 : qn.qtype.val ≠ Dns.RRType.cname := by rw [← hW.qtype]; exact hq5
    have h255 : qn.qtype.val ≠ Dns.RRType.any := by rw [← hW.qtype]; exact hq255
    have hsrc : ∀ j y, DnsResponderLookupNegative.AtSrc MI s1 z rp.qtype cn src j y →
        y ∈ (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.2 ∧ Dns.Name.Equiv y.name src := by
      intro j y hat
      obtain ⟨hj, hy, hyz, hys, -⟩ := DnsResponderLookupNegative.AtSrc.keeps' hmv.keeps hat
      exact ⟨(DnsResponderStore.mem_zoneRRs MI s z.val y).mpr ⟨j, hj, by rw [hyz], hy⟩, hys⟩
    obtain ⟨hyM, hys⟩ := hsrc j y hat
    have hI1 : DnsResponderLookupNegative.AInv MI config held .Answer L.an s1 rp1 := by
      obtain ⟨hg', hd', L0, hB0, hf0, ho0⟩ := hinv
      exact ⟨hg', hd', L0, hB0, hf0, ho0, by rw [DnsResponderLookupNegative.built_unique hB0 hB]⟩
    have hAA : ∀ x ∈ A, x ∈ L.an := fun x hx => by rw [hN]; exact List.mem_append_left _ hx
    refine ⟨L.an, t, ⟨hI1, by rw [hdat]; exact hW.zones, hrc1, hni, by rw [hqt]; exact hW.qtype,
      by rw [hqc]; exact hW.qclass, fun h => (by cases h), fun _ => ⟨by rw [haa1]; exact hW.aaT MI, hW.qname_in MI⟩,
      ?_, ?_, ?_, ?_, ?_, nocut_snoc hW.nocut hncut, fun _ => ⟨h5, h255⟩, ?_⟩⟩
    · refine hW.settled' MI hAA fun zd hin => ?_
      have e := inz_eq MI hg hW.zones z.val hzl (by rw [hzc, hW.qclass]) hcont hin
      subst e
      exact Or.inr ⟨hnex, no_dname MI hlaw hg z hzl st at_ m rest hW.named.1 hx hda _⟩
    · rw [hN]
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hW.prov x hx
      · obtain ⟨j', y', hat', rfl⟩ := hNs x hx
        obtain ⟨hyM', -⟩ := hsrc j' y' hat'
        intro zd hzd hzc' hcx _ hex
        exfalso
        have e := zone_unique MI hg (by rw [hW.zones]; exact hzd) z.val hzl (hzc'.trans (hf y' hyM').1) hcx hcont
        subst e
        exact hnex hex
    · rw [hN]
      intro x hx h5'
      rcases List.mem_append.mp hx with hx | hx
      · exact hW.owners' MI hx h5'
      · obtain ⟨j', y', hat', rfl⟩ := hNs x hx
        exact ⟨m, by simp, eqv_refl _⟩
    · rw [hN]
      intro h5' h255' x hx hxc hx5 u hu
      rcases List.mem_append.mp hx with hx | hx
      · exact hW.targets' MI t h5' h255' hx hxc hx5 u hu
      · obtain ⟨j', y', hat', rfl⟩ := hNs x hx
        obtain ⟨hyM', hys'⟩ := hsrc j' y' hat'
        have hce := canon_exclusive (zone_rules MI hg z.val hzl).2.1 hyM hyM' hy5 hx5
          (eqv_trans' hys' (eqv_symm hys)) ((hf y' hyM').1.trans (hf y hyM).1.symm)
        have hu' : y'.rdata = .cname u := hu
        rw [hu', hyt] at hce
        simp only [Dns.RData.canon, Dns.RData.cname.injEq] at hce
        exact ⟨t, by simp, hce.symm⟩
    · intro h5' h255'
      obtain ⟨x, hx, hxs⟩ := hall j y hat
      obtain ⟨⟨hxn, hxc, hxt, -, -⟩, hxd⟩ := hxs
      have hxd' : x.rdata.canon = .cname (Dns.Name.canon t) := by
        have : ({ y with «name» := m } : Dns.RR).rdata = .cname t := hyt
        rw [hxd, this]; rfl
      obtain ⟨t2, hxr, hct⟩ := rdata_cname hxd'
      have hx5 : x.type.val = Dns.RRType.cname := by rw [hxt]; exact hy5
      have hxcl : x.rclass = qn.qclass := hxc.trans ((hf y hyM).1.trans hcl)
      exact .equiv t2 t (.cname x t2 hx hxcl hx5 hxr
        (.equiv m x.name (answerName_mono (hW.reach h5' h255') hAA) (eqv_symm hxn)) h5' h255') hct
    · obtain ⟨x, hx, hxs⟩ := hall j y hat
      obtain ⟨⟨hxn, hxc, hxt, -, -⟩, hxd⟩ := hxs
      have hxd' : x.rdata.canon = .cname (Dns.Name.canon t) := by
        have : ({ y with «name» := m } : Dns.RR).rdata = .cname t := hyt
        rw [hxd, this]; rfl
      obtain ⟨t2, hxr, hct⟩ := rdata_cname hxd'
      have hx5 : x.type.val = Dns.RRType.cname := by rw [hxt]; exact hy5
      have hxcl : x.rclass = qn.qclass := hxc.trans ((hf y hyM).1.trans hcl)
      refine followedChain_next hW.chain hAA hx hx5 hxcl hxn hxr hct (hW.fresh MI hlaw hnl) fun x' hx' hx5' => ?_
      rw [hN] at hx'
      rcases List.mem_append.mp hx' with hx' | hx'
      · exact Or.inl hx'
      · obtain ⟨j', y', hat', rfl⟩ := hNs x' hx'
        obtain ⟨hyM', hys'⟩ := hsrc j' y' hat'
        have hce := canon_exclusive (zone_rules MI hg z.val hzl).2.1 hyM hyM' hy5 hx5'
          (eqv_trans' hys' (eqv_symm hys)) ((hf y' hyM').1.trans (hf y hyM).1.symm)
        refine Or.inr ⟨eqv_symm hxn, fun t' u ht' hu => ?_⟩
        have ht'' : y'.rdata = .cname t' := ht'
        rw [ht'', hyt] at hce
        simp only [Dns.RData.canon, Dns.RData.cname.injEq] at hce
        rw [hxr] at hu
        cases hu
        exact hce.trans hct.symm
  rcases hout with ⟨k, -, -, -, -, hw, hnx⟩ | ⟨-, hnx⟩
  · by_cases hwo : DnsResponderLookupAbsent.Occupied MI s z (Dns.wildcardLabel :: m.drop k)
    · obtain ⟨cn, -, hw'⟩ := hw hwo
      exact hwild _ cn hw'
    · exact absurd rfl ((hnx hwo).2 a l)
  · exact absurd rfl (hnx.2 a l)

end Next

section Walk2

variable (MI : responder.Memory M Z R B O S X)

variable {config : responder.Config} {held : List Dns.RR} {Zs : List (Dns.Zone × Fin (2 ^ 16) × List Dns.RR)}
  {q : Dns.Message} {qn : Dns.Question}

theorem walk_next (hlaw : DnsResponderArena.MemoryLawful MI) (hq : q.question = [qn]) (ask : responder.Ask)
    {V : List Dns.Name} {A : List Dns.RR} {m : Dns.Name} {first : Bool}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {at_ len : Usize}
    (hW : WalkInv MI config held Zs q qn V A m first s rp at_ len) {a l : Usize} {s1 rp1}
    (h : responder.resolve.Server.one_name MI s rp at_ len first ask = ok (.Ok (.Next a l), s1, rp1)) :
    ∃ A1 t, WalkInv MI config held Zs q qn (V ++ [m]) A1 t false s1 rp1 a l := by
  have hg := hW.ainv.good
  obtain ⟨Ls, hLs⟩ := stageLen_of MI hlaw s
  obtain ⟨hmv, -⟩ := DnsResponderLookupFrame.one_name_moves MI hlaw _ Ls s rp at_ len first ask le_rfl hLs
    (DnsResponderLookup.storeGood_rowsShort MI hlaw hg) (name_in MI hlaw hW.named hLs) h
  have hdat : (dataOf MI s1).zones = (dataOf MI s).zones := by rw [(keeps_good MI hmv.keeps hg).2]
  have hon := DnsResponderLookupNegative.one_name_cases MI s rp at_ len first ask h (.Next a l) rfl
  cases hon with
  | dsNode _ hst hzone hz ho hb hqd hn =>
    exact next_dsNode MI hlaw hq hW hst hzone hz ho hb hqd hn hdat hmv.qtype hmv.qclass
  | node hnl hst hzone hz ho _ hn => exact next_node MI hlaw hW hst hzone hz ho hn hdat hmv.qtype hmv.qclass hnl
  | dname hnl hst hzone hz ho _ hb3 hda hn =>
    exact next_dname MI hlaw hW hst hzone hz ho hb3 hda hn hdat hmv.qtype hmv.qclass hnl
  | absent hnl hst hzone hz ho _ hb3 hda hn =>
    exact next_absent MI hlaw hW hst hzone hz ho hb3 hda ask hn hdat hmv.qtype hmv.qclass hnl

theorem walk_done (hlaw : DnsResponderArena.MemoryLawful MI) (hq : q.question = [qn]) (ask : responder.Ask)
    {V : List Dns.Name} {A : List Dns.RR} {m : Dns.Name} {first : Bool}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {at_ len : Usize}
    (hW : WalkInv MI config held Zs q qn V A m first s rp at_ len) {s' rp'}
    (h : responder.resolve.Server.one_name MI s rp at_ len first ask = ok (.Ok .Done, s', rp')) :
    WalkOut MI Zs q qn V [m] first s' rp' := by
  have hon := DnsResponderLookupNegative.one_name_cases MI s rp at_ len first ask h .Done rfl
  cases hon with
  | loop hf hfol => exact done_loop MI hlaw hW hf hfol
  | outsideFirst hf hst hzone hout => exact done_outsideFirst MI hlaw hW hf hst hzone hout
  | outsideLater hf hfol hst hzone => exact done_outsideLater MI hlaw hW hf hfol hst hzone
  | referral hnl hst hzone hz ho hb hnds href => exact done_referral MI hlaw hW hst hzone hz ho hb hnds href hnl
  | dsNode hnl hst hzone hz ho hb hqd hn => exact done_dsNode MI hlaw hq hW hst hzone hz ho hb hqd hn hnl
  | node hnl hst hzone hz ho hb2 hn => exact done_node MI hlaw hW hst hzone hz ho hb2 hn hnl
  | ent hnl hst hzone hz ho hb2 hb3 hneg => exact done_ent MI hlaw hW hst hzone hz ho hb2 hb3 hneg hnl
  | dname _ hst hzone hz ho _ hb3 hda hn => exact done_dname MI hlaw hW hst hzone hz ho hb3 hda hn
  | absent hnl hst hzone hz ho _ hb3 hda hn => exact done_absent MI hlaw hW hst hzone hz ho hb3 hda ask hn hnl

/-- The walk of `Server::follow`, name by name (`Follows`). -/
theorem walk (hlaw : DnsResponderArena.MemoryLawful MI) (hq : q.question = [qn]) (ask : responder.Ask)
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {at_ len : Usize} {first : Bool}
    {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (hf : DnsResponderLookupNegative.Follows MI ask s rp at_ len first s' rp') :
    ∀ V A m, WalkInv MI config held Zs q qn V A m first s rp at_ len →
      ∃ W, WalkOut MI Zs q qn V W first s' rp' := by
  induction hf with
  | done h => intro V A m hW; exact ⟨[m], walk_done MI hlaw hq ask hW h⟩
  | next h1 _ ih =>
    intro V A m hW
    obtain ⟨A1, t, hW1⟩ := walk_next MI hlaw hq ask hW h1
    obtain ⟨W, L, hB, hout, hds, hlp⟩ := ih (V ++ [m]) A1 t hW1
    have e : V ++ m :: W = (V ++ [m]) ++ W := by simp
    refine ⟨m :: W, L, hB, fun full e1 e2 e3 => ?_, fun full e1 e2 e3 e4 => by
      rw [e]; exact hds full e1 e2 e3 e4, hlp⟩
    obtain ⟨o1, o2, o3, o4, o5, -⟩ := hout full e1 e2 e3
    rw [e]
    exact ⟨o1, o2, o3, o4, fun _ => o5 rfl, fun _ _ => o5 rfl⟩

end Walk2

/-! ## The exact-answer group -/

/-- The exact-answer group of `DnsResponderLookupDone.ContentOk.zones`: for
a completed walk from the question's name (`Follows` from `follow_follows`),
in the reply `full` the rows stand for, every served zone meets
`Dns.ZoneAnswerComplete` (origin skipped for `Dns.Run.ParentDsAt`) and, at
every reached name it contains but that origin, the DNAME and existing-name
parts of `Dns.ZoneWildcardRules` (RFC 1034 4.3.2, RFC 6672 3.2). -/
theorem exact_group (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} (q : Dns.Message) (qn : Dns.Question) (hq : q.question = [qn])
    (hqcl : qn.qclass.val ≠ Dns.RRClass.any) (ask : responder.Ask)
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply} {L : Secs}
    (hf : DnsResponderLookupNegative.Follows MI ask s rp 0#usize rp.qname_len true s' rp')
    (hI : DnsResponderLookupNegative.AInv MI config held .Answer [] s rp)
    (hrc : rp.rcode = responder.write.NOERROR)
    (hm : DnsResponderLookupNegative.NameIs MI s rp 0#usize rp.qname_len qn.qname)
    (hqt : rp.qtype.val = qn.qtype.val) (hqc : rp.qclass.val = qn.qclass.val)
    (hB : Built MI s' rp' L) (full : Dns.Message) (hfa : full.answer = L.an) (hfr : full.rcode = rp'.rcode.val)
    (hfaa : full.header.aa = rp'.aa) :
    ∀ zd ∈ (dataOf MI s).zones,
      Dns.ZoneAnswerComplete zd.1 zd.2.1 zd.2.2 q full (Dns.Run.ParentDsAt (dataOf MI s).zones q zd) ∧
      (∀ qn ∈ q.question, qn.qclass = zd.2.1 → ∀ n, Dns.AnswerName qn full.answer zd.2.1 n →
        (zd.1.Contains n ∧ ¬ (Dns.Run.ParentDsAt (dataOf MI s).zones q zd ∧ Dns.Name.Equiv n zd.1.origin)) →
        DnamePart zd.1 zd.2.1 zd.2.2 full qn n ∧ ExistsPart zd.1 zd.2.1 zd.2.2 full qn n) := by
  have hW : WalkInv MI config held (dataOf MI s).zones q qn [] [] qn.qname true s rp 0#usize rp.qname_len :=
    ⟨hI, rfl, hrc, hm, hqt, hqc, fun _ => ⟨rfl, eqv_refl _⟩, fun h => (by cases h), fun v hv => (by cases hv),
      fun x hx => (by cases hx), fun x hx => (by cases hx), fun _ _ x hx => (by cases hx),
      fun _ _ => Dns.AnswerName.question qn.qname (eqv_refl _), fun v hv => (by cases hv), (fun h => by cases h), followedChain_nil qn⟩
  obtain ⟨W, L', hB', hout, -⟩ := walk MI hlaw hq ask hf [] [] qn.qname hW
  have e := DnsResponderLookupNegative.built_unique hB hB'
  subst e
  obtain ⟨hrules, hprov, htar, hqn, -, haa⟩ := hout full hfa hfr hfaa
  intro zd hzd
  have hg := hI.good
  exact rules_of_visits (dataOf MI s).zones q full qn hq hqcl ([] ++ W) hqn htar hrules hprov zd hzd
    (hg.zones zd hzd).1 (fun _ ⟨qn', hqn', hc, hcl⟩ => by
      rw [hq, List.mem_singleton] at hqn'; subst hqn'
      rw [hfaa]; exact haa rfl ⟨zd, hzd, hcl.symm, hc⟩)

/-- Every name reached along the answer is a visited name, as DNS compares
names: the question's name is visited and every CNAME of the answer points
at a visited name (QTYPE neither CNAME nor ANY). -/
theorem answerName_visited {qn : Dns.Question} {full : Dns.Message} {V : List Dns.Name}
    (hqn : ∃ v ∈ V, Dns.Name.Equiv v qn.qname)
    (hcn : qn.qtype.val ≠ Dns.RRType.cname → qn.qtype.val ≠ Dns.RRType.any → ∀ x ∈ full.answer,
      x.rclass = qn.qclass → x.type.val = Dns.RRType.cname → ∀ t, x.rdata = .cname t →
        ∃ v ∈ V, Dns.Name.Equiv v t)
    {n : Dns.Name} (han : Dns.AnswerName qn full.answer qn.qclass n) : ∃ v ∈ V, Dns.Name.Equiv v n := by
  rcases answerName_cases han with hn | ⟨h5, h255, x, hx, hxc, hxt, t, hxd, htn⟩
  · obtain ⟨v, hv, hvq⟩ := hqn
    exact ⟨v, hv, eqv_trans' hvq (eqv_symm hn)⟩
  · obtain ⟨v, hv, hvt⟩ := hcn h5 h255 x hx hxc hxt t hxd
    exact ⟨v, hv, eqv_trans' hvt htn⟩

/-- The names a completed walk visited: every name reached along the answer
is one of them (`answerName_visited`), with the premises of `exact_group`. -/
theorem exact_visits (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} (q : Dns.Message) (qn : Dns.Question) (hq : q.question = [qn])
    (ask : responder.Ask) {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply} {L : Secs}
    (hf : DnsResponderLookupNegative.Follows MI ask s rp 0#usize rp.qname_len true s' rp')
    (hI : DnsResponderLookupNegative.AInv MI config held .Answer [] s rp)
    (hrc : rp.rcode = responder.write.NOERROR)
    (hm : DnsResponderLookupNegative.NameIs MI s rp 0#usize rp.qname_len qn.qname)
    (hqt : rp.qtype.val = qn.qtype.val) (hqc : rp.qclass.val = qn.qclass.val)
    (hB : Built MI s' rp' L) (full : Dns.Message) (hfa : full.answer = L.an) (hfr : full.rcode = rp'.rcode.val)
    (hfaa : full.header.aa = rp'.aa) :
    ∃ W : List Dns.Name, ∀ n, Dns.AnswerName qn full.answer qn.qclass n → ∃ v ∈ W, Dns.Name.Equiv v n := by
  have hW : WalkInv MI config held (dataOf MI s).zones q qn [] [] qn.qname true s rp 0#usize rp.qname_len :=
    ⟨hI, rfl, hrc, hm, hqt, hqc, fun _ => ⟨rfl, eqv_refl _⟩, fun h => (by cases h), fun v hv => (by cases hv),
      fun x hx => (by cases hx), fun x hx => (by cases hx), fun _ _ x hx => (by cases hx),
      fun _ _ => Dns.AnswerName.question qn.qname (eqv_refl _), fun v hv => (by cases hv), (fun h => by cases h), followedChain_nil qn⟩
  obtain ⟨W, L', hB', hout, -⟩ := walk MI hlaw hq ask hf [] [] qn.qname hW
  have e := DnsResponderLookupNegative.built_unique hB hB'
  subst e
  obtain ⟨-, -, htar, hqn, -, -⟩ := hout full hfa hfr hfaa
  exact ⟨[] ++ W, fun n han => answerName_visited hqn htar han⟩

/-! ## A DS query at a cut -/

/-- RFC 4035 3.1.4.1 (`Dns.Run.DsAtCutRules`, part of `Dns.Run.ServedZoneRules`
for `DnsResponderLookupContent`'s zones field): for a completed walk from the
question's name (`Follows` from `follow_follows`), in the reply `full` the
rows stand for, every served zone answers a DS query reaching one of its cuts:
NOERROR, AA, every DS RR it holds at the cut in the answer, and without one
its SOA in the authority section with the negative TTL. -/
theorem ds_group (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} (q : Dns.Message) (qn : Dns.Question) (hq : q.question = [qn])
    (ask : responder.Ask) {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply} {L : Secs}
    (hf : DnsResponderLookupNegative.Follows MI ask s rp 0#usize rp.qname_len true s' rp')
    (hI : DnsResponderLookupNegative.AInv MI config held .Answer [] s rp)
    (hrc : rp.rcode = responder.write.NOERROR)
    (hm : DnsResponderLookupNegative.NameIs MI s rp 0#usize rp.qname_len qn.qname)
    (hqt : rp.qtype.val = qn.qtype.val) (hqc : rp.qclass.val = qn.qclass.val)
    (hB : Built MI s' rp' L) (full : Dns.Message) (hfa : full.answer = L.an) (hfn : full.authority = L.ns)
    (hfr : full.rcode = rp'.rcode.val) (hfaa : full.header.aa = rp'.aa) :
    ∀ zd ∈ (dataOf MI s).zones, Dns.Run.DsAtCutRules zd.1 zd.2.1 zd.2.2 q full := by
  have hW : WalkInv MI config held (dataOf MI s).zones q qn [] [] qn.qname true s rp 0#usize rp.qname_len :=
    ⟨hI, rfl, hrc, hm, hqt, hqc, fun _ => ⟨rfl, eqv_refl _⟩, fun h => (by cases h), fun v hv => (by cases hv),
      fun x hx => (by cases hx), fun x hx => (by cases hx), fun _ _ x hx => (by cases hx),
      fun _ _ => Dns.AnswerName.question qn.qname (eqv_refl _), fun v hv => (by cases hv), (fun h => by cases h), followedChain_nil qn⟩
  obtain ⟨W, L', hB', hout, hds⟩ := walk MI hlaw hq ask hf [] [] qn.qname hW
  have e := DnsResponderLookupNegative.built_unique hB hB'
  subst e
  intro zd hzd qn' hqn' h43 hcl n han c hc hnc
  rw [hq, List.mem_singleton] at hqn'
  rw [hqn'] at h43 hcl han ⊢
  obtain ⟨-, -, htar, hqn, -, -⟩ := hout full hfa hfr hfaa
  rw [← hcl] at han
  obtain ⟨v, hv, hvn⟩ := answerName_visited hqn htar han
  exact hds.1 full hfa hfn hfr hfaa v hv h43 zd hzd hcl.symm c hc (eqv_trans' hvn hnc)

/-! ## A CNAME loop is not answered NOERROR -/

/-- RFC 1034 3.6.2 ("CNAME chains should be followed and CNAME loops
signalled as an error", `Dns.CnameLoopSignalledRecommended`): for a
completed walk from the question's name (`Follows` from `follow_follows`),
when the QTYPE is neither CNAME nor ANY and the answer holds a CNAME loop
from the question, the RCODE is not NOERROR. The walk answers SERVFAIL at
a name a CNAME of the answer owns; every other completing branch adds no
CNAME, and the followed CNAMEs then lead from the question's name through
names DNS tells apart. -/
theorem loop_group (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} (q : Dns.Message) (qn : Dns.Question) (hq : q.question = [qn])
    (ask : responder.Ask) {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply} {L : Secs}
    (hf : DnsResponderLookupNegative.Follows MI ask s rp 0#usize rp.qname_len true s' rp')
    (hI : DnsResponderLookupNegative.AInv MI config held .Answer [] s rp)
    (hrc : rp.rcode = responder.write.NOERROR)
    (hm : DnsResponderLookupNegative.NameIs MI s rp 0#usize rp.qname_len qn.qname)
    (hqt : rp.qtype.val = qn.qtype.val) (hqc : rp.qclass.val = qn.qclass.val)
    (hB : Built MI s' rp' L) :
    qn.qtype.val ≠ Dns.RRType.cname → qn.qtype.val ≠ Dns.RRType.any → Dns.CnameLoopIn qn L.an →
      rp'.rcode ≠ responder.write.NOERROR := by
  have hW : WalkInv MI config held (dataOf MI s).zones q qn [] [] qn.qname true s rp 0#usize rp.qname_len :=
    ⟨hI, rfl, hrc, hm, hqt, hqc, fun _ => ⟨rfl, eqv_refl _⟩, fun h => (by cases h), fun v hv => (by cases hv),
      fun x hx => (by cases hx), fun x hx => (by cases hx), fun _ _ x hx => (by cases hx),
      fun _ _ => Dns.AnswerName.question qn.qname (eqv_refl _), fun v hv => (by cases hv), (fun h => by cases h),
      followedChain_nil qn⟩
  obtain ⟨W, L', hB', -, -, hlp⟩ := walk MI hlaw hq ask hf [] [] qn.qname hW
  have e := DnsResponderLookupNegative.built_unique hB hB'
  subst e
  exact hlp

end DnsResponderLookupChain

#print axioms DnsResponderLookupChain.exact_group
#print axioms DnsResponderLookupChain.walk
#print axioms DnsResponderLookupChain.exact_visits
#print axioms DnsResponderLookupChain.ds_group
#print axioms DnsResponderLookupChain.loop_group
