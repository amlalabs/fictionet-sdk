import DnsEngine.Lemmas.Responder.Lookup.AbsentDoneBase

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderLookupFrame DnsResponderFinish DnsResponderLookupBuilt DnsResponderLookupDone
open DnsResponderLookupNegative DnsResponderLookupAbsent DnsResponderLookupContent
open DnsResponderEchoed (echoReply)
open DnsResponderLookup (staged0)

namespace DnsResponderLookupAbsentDone
variable {M Z R B O S X : Type}

/-! ## What the reply ends with at each visited name -/

/-- A `negative` call that completed the answer leaves the zone's SOA at its
origin in the final authority section with the negative TTL: the third case
of `NegEnd` (RFC 2308 3). -/
theorem negCall_end (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {s : responder.Server M Z R B O S X} {z : Usize}
    {rc : U16} {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (hc : NegCall MI config held s z rc s' rp') (L' : Secs) (hb' : Built MI s' rp' L')
    (hzl : z.val < (zoneRows MI s).length) :
    SoaEnd (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)) L' := by
  obtain ⟨w, hw⟩ := hc
  have hk := hw.keeps; have hI := hw.inv; have h := hw.run
  generalize w.s0 = s0 at hk hI h; generalize w.rp0 = rp0 at hI h
  have hgw := hI.good.toW MI none
  have hzl0 : z.val < (zoneRows MI s0).length := by obtain ⟨t, t2, hkeep31⟩ := hk
                                                    obtain rfl := hkeep31.eq; exact hzl
  have hz : z.val < s0.zones_len.val := by rw [← DnsResponderStore.zoneRows_length MI hgw]; exact hzl0
  obtain ⟨_hns⟩ := negative_soa MI hlaw hI (by simp [rank]) z hz rc h
  have hzl' := _hns.hzl; have hsl := _hns.hsl; let y := _hns.rr; let mn := _hns.mname; let rn := _hns.rname
  let ser := _hns.serial; let rf := _hns.refresh; let rt := _hns.retry; let ex := _hns.expire; let mi := _hns.minimum
  let L := _hns.before; let L1 := _hns.after; let sent := _hns.sent
  have hy := _hns.rr_eq; have hyz := _hns.zone_eq; have hyt := _hns.type_soa; have hyr := _hns.rdata_soa
  have hB1 := _hns.built_after; have hns := _hns.ns_after; have hsy := _hns.sent_eq; have httl := _hns.sent_ttl
  have e := built_unique hB1 hb'
  subst e
  have hym : y ∈ (zoneOf MI s0 z.val ((zoneRows MI s0)[z.val]'hzl0)).2.2 :=
    (DnsResponderStore.mem_zoneRRs MI s0 z.val y).mpr ⟨_, hsl, by rw [hyz], hy⟩
  have hyn := soa_name MI hI.good z.val hzl' hsl hy
  obtain ⟨t, t2, hkeep30⟩ := hk; obtain rfl := hkeep30.eq
  exact .mk (mem := hym) (kind := hyt) (owner := by rw [hyn]; exact DnsResponderStore.eqv_refl _)
    (rdata := hyr) (sent_mem := by rw [hns]; exact List.mem_append_right _ (List.mem_singleton_self _))
    (sent_eq := hsy) (ttl := httl)

/-- Row `j` of the store holds an RR `y` of zone `z` at `v` whose TYPE the
QTYPE selects. -/
structure SelRow (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (z : Usize)
    (qtype : U16) (v : Dns.Name) (j : Nat) (hj : j < (recordRows MI s).length) (y : Dns.RR) : Prop where
  rr : rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y
  zone : ((recordRows MI s)[j]'hj).zone = z
  selects : Dns.QuestionSelectsType qtype.val ((recordRows MI s)[j]'hj).kind.val
  owner : Dns.Name.Equiv y.name v

/-- `NegEnd` at the name `v` of one `one_name` call that is not a CNAME
loop, for every held zone `p` of the query's class containing `v` (but its
origin when `Dns.Run.ParentDsAt` exempts it): the call answers `v` from
`p`; a CNAME (from the zone, a DNAME or a wildcard) goes to the answer and
stays in the final one, or the answer completes with RRs at `v` the QTYPE
selects, or `negative` puts `p`'s SOA in the authority section (`node`
with no such row, an empty non-terminal, a wildcard with no such row,
NXDOMAIN); a DS query at a cut is exempt, a referral cannot be the answer
inside `p`, YXDOMAIN is neither NXDOMAIN nor NOERROR. -/
theorem step_end (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A0 : List Dns.RR} (ask : responder.Ask)
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {at_ len : Usize} {first : Bool}
    {v : Dns.Name} (hI : AG MI config held .Answer A0 s rp) (hm : NameIs MI s rp at_ len v)
    (hrc : rp.rcode = responder.write.NOERROR)
    (hnl : first = true ∨ responder.resolve.Server.followed MI s rp at_ = ok false)
    {q : Dns.Message} {qn : Dns.Question} (hq : q.question = [qn]) (hqt : rp.qtype.val = qn.qtype.val)
    (hqc : rp.qclass.val = qn.qclass.val)
    {w : responder.resolve.Step} {s1 : responder.Server M Z R B O S X} {rp1 : responder.write.Reply}
    (h1 : responder.resolve.Server.one_name MI s rp at_ len first ask = ok (.Ok w, s1, rp1))
    {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (hw : w = .Done ∨ ∃ a l, w = .Next a l)
    (hfin : w = .Done → s' = s1 ∧ rp' = rp1)
    (hcont : ∀ a l, w = .Next a l → Follows MI ask s1 rp1 a l false s' rp')
    (L' : Secs) (hb' : Built MI s' rp' L') :
    NegEnd MI s rp.qclass rp.qtype rp' L' (Dns.Run.ParentDsAt (dataOf MI s).zones q) v := by
  intro p hp hcls hc hpd hrc'
  have hg := ag_good hI
  have hgw := hg.toW MI none
  obtain ⟨st, _, hLw14⟩ := hlaw.stage s.arenas.stage; have hst := hLw14.as_ref
  obtain ⟨rest, hrest⟩ := drop_of_at (hm.2.2 st hst)
  have hnest : ZonesNested (dataOf MI s).zones := DnsResponderStore.StoreGood.zonesNested MI hg
  obtain ⟨hk1, -, -, -⟩ := one_name_keeps MI hlaw hg (ag_staged_le hI) at_ len hm.nameIn first ask h1
  have hcase := one_name_cases MI s rp at_ len first ask h1 w rfl
  have hst_eq : ∀ {st'}, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st' → st' = st :=
    fun h => by rw [hst, ok.injEq] at h; exact h.symm
  obtain ⟨A, hA, -⟩ := hI
  have hA' : AInv MI config held .Answer A s { rp with aa := first || rp.aa } :=
    hA.head rp.rcode (first || rp.aa) rp.blocked
  -- the zone of a cut-free branch is `p`
  have hzp : ∀ {best z : Usize}, responder.store.Server.best_zone MI s st at_ rp.qclass = ok (some best) →
      responder.resolve.Server.ds_zone MI s best rp.qtype at_ = ok z →
      responder.store.Server.cut_of MI s z st at_ = ok none → z.val = p := by
    intro best z hzone hz ho
    obtain ⟨-, hzl, hzc, hcont⟩ := DnsResponderLookupChain.inzone MI hlaw hg hst at_ rp.qclass rp.qtype v rest
      hm.1 hrest hzone hz ho
    refine DnsResponderLookupExact.contains_row_unique MI hg.nested z.val p hzl hp ?_ hcont hc
    apply UScalar.eq_of_val_eq
    have e : (DnsResponderRun.fin16 ((zoneRows MI s)[z.val]'hzl).class).val = rp.qclass.val := hzc
    rw [DnsResponderStore.fin16_val] at e
    rw [e, hcls]
  -- the class of `p`'s RRs
  have hzcl : ∀ y ∈ (zoneOf MI s p ((zoneRows MI s)[p]'hp)).2.2, y.rclass = DnsResponderRun.fin16 rp.qclass := by
    intro y hy
    rw [(zone_rr_facts MI hg p hp y hy).1, ← hcls]
    rfl
  -- what the reply a later name starts from holds in its answer section stays there
  have hkeep : ∀ a l, w = .Next a l → ∀ L1, Built MI s1 rp1 L1 → Inv MI config held .Answer s1 rp1 →
      NameIn MI s1 rp1 a l → rp1.rcode = responder.write.NOERROR → ∀ x ∈ L1.an, x ∈ L'.an := by
    intro a l hw' L1 hb1 hI1 hn1 hrc1 x hx
    exact (final_prefix MI hlaw ask (hcont a l hw') hI1 hb1 hn1 hrc1 hb').subset hx
  -- a copy of a row of `p` with `v` as owner, of a TYPE the QTYPE selects or CNAME
  have hcopy_end : ∀ (x y : Dns.RR), x ∈ L'.an → Dns.SameRR x { y with «name» := v } →
      y ∈ (zoneOf MI s p ((zoneRows MI s)[p]'hp)).2.2 →
      (Dns.QuestionSelectsType rp.qtype.val y.type.val ∨ y.type.val = Dns.RRType.cname) →
      rp'.rcode = responder.write.NOERROR →
      EndsAt (zoneOf MI s p ((zoneRows MI s)[p]'hp)) rp.qclass rp.qtype rp' L' v := by
    intro x y hx hxs hyM hsel hno
    have hxc : x.rclass = DnsResponderRun.fin16 rp.qclass := by rw [(DnsResponderStore.sameRRSet_iff.mp hxs.1).rclass]; exact hzcl y hyM
    have hxt : x.type = y.type := (DnsResponderStore.sameRRSet_iff.mp hxs.1).type
    rcases hsel with hs | h5
    · exact .positive hno x {
        mem := hx, rclass := hxc, owner := (DnsResponderStore.sameRRSet_iff.mp hxs.1).owner,
        selects := by rw [hxt]; exact hs }
    · exact .cname x {
        mem := hx, type := by rw [hxt]; exact h5, rclass := hxc,
        owner := (DnsResponderStore.sameRRSet_iff.mp hxs.1).owner }
  cases hcase with
  | loop hf hb =>
    rcases hnl with h | h
    · rw [hf] at h; cases h
    · rw [h, ok.injEq] at hb; cases hb
  | @outsideFirst st' _ _ hf hst' hbz hout =>
    have e := hst_eq hst'; subst st'
    obtain ⟨b, hb, -⟩ := best_of_contains MI hlaw hg hnest st at_ v rest hm.1 hrest rp.qclass p hp hcls hc
    rw [hb] at hbz; rw [ok.injEq] at hbz; cases hbz
  | @outsideLater st' hf hb hst' hbz =>
    have e := hst_eq hst'; subst st'
    obtain ⟨b, hb', -⟩ := best_of_contains MI hlaw hg hnest st at_ v rest hm.1 hrest rp.qclass p hp hcls hc
    rw [hb'] at hbz; rw [ok.injEq] at hbz; cases hbz
  | @referral st' best z cut b _ _ hnl' hst' hbz hz hcut hat hnds href =>
    have e := hst_eq hst'; subst st'
    exfalso
    obtain ⟨b0, hb0, hb0v⟩ := best_of_contains MI hlaw hg hnest st at_ v rest hm.1 hrest rp.qclass p hp hcls hc
    rw [hb0, ok.injEq, Option.some.injEq] at hbz
    rw [← hbz] at hz
    rcases DnsResponderLookupChain.ds_zone_cases MI s b0 rp.qtype at_ z hz with e | ⟨hqd, st2, cut2, ⟨hst2, hc2, ha2⟩⟩
    · rw [e] at hcut
      subst hb0v
      cases cut_none_of_contains MI hlaw hg b0 (by rw [← DnsResponderStore.zoneRows_length MI hgw]; exact hp) st
        at_ v rest hm.1 hrest hp hc hcut
    · have e := hst_eq hst2; subst st2
      rw [hcut, ok.injEq, Option.some.injEq] at hc2
      subst hc2
      rw [hat, ok.injEq] at ha2
      exact hnds ⟨hqd, ha2⟩
  | @dsNode st' best z cut _ _ _ hnl' hst' hbz hz hcut hat hqd hnode =>
    have e := hst_eq hst'; subst st'
    exfalso
    obtain ⟨-, -, hall⟩ := DnsResponderLookupChain.dsnode_exempt MI hlaw hg q qn hq hst at_ rp.qclass rp.qtype hqc
      hqt v rest hm.1 hrest hbz hz hcut hat hqd
    exact hpd (hall _ (DnsResponderStore.zoneOf_mem MI s p hp)
      (Fin.ext (by show (DnsResponderRun.fin16 _).val = _; rw [DnsResponderStore.fin16_val, hcls]; exact hqc)) hc)
  | @node st' best z _ _ _ hnl' hst' hbz hz hcut hex hnode =>
    have e := hst_eq hst'; subst st'
    have hzv := hzp hbz hz hcut
    subst hzv
    have hzlen : z.val < s.zones_len.val := by rw [← DnsResponderStore.zoneRows_length MI hgw]; exact hp
    obtain ⟨hnext, hdone⟩ := DnsResponderLookupExact.node_ainv MI hlaw hA' z at_ len hzlen v hm.1 hm.2.2 hnode
    rcases hw with rfl | ⟨a, l, rfl⟩
    · obtain ⟨rfl, rfl⟩ := hfin rfl
      have hNd170 := hdone rfl
      obtain ⟨wanted170, Bs, ph, hans, hNd170c⟩ := hNd170.sel
      have hI1 := hNd170c.inv
      have hselin := hNd170c.selIn
      have hrc1 := hNd170c.rcode
      have _hs25 := hI1; obtain ⟨L1, hR18⟩ := _hs25.rows; have hB1 := hR18.built; have hLA := hR18.an
      have e := built_unique hB1 hb'
      subst e
      by_cases hex' : ∃ j, ∃ hj : j < (recordRows MI s).length, ∃ y, SelRow MI s z rp.qtype v j hj y
      · obtain ⟨j, hj, y, hsr⟩ := hex'
        have hexw : ∃ j0, ∃ hj0 : j0 < (recordRows MI s).length, ∃ y0, SelRow MI s z wanted170 v j0 hj0 y0 := by
          by_cases hmin : rp.any = .First ∧ rp.qtype = responder.resolve.ANY
          · rcases hans.2 hmin.1 hmin.2 with ⟨-, hnone⟩ | ⟨r0, hr0, y0, hy0, hr0z, hy0n, hr0k⟩
            · exact (hnone _ (List.getElem_mem hj) y hsr.rr hsr.zone hsr.owner).elim
            · obtain ⟨j0, hj0, rfl⟩ := List.getElem_of_mem hr0
              exact ⟨j0, hj0, y0, { rr := hy0, zone := hr0z, selects := Or.inl (by rw [hr0k]), owner := hy0n }⟩
          · have hwq : wanted170 = rp.qtype := by
              apply hans.1
              cases ha : rp.any
              · exact Or.inl rfl
              · right; intro hq; exact hmin ⟨ha, hq⟩
            rw [hwq]
            exact ⟨j, hj, y, hsr⟩
        obtain ⟨j0, hj0, y0, hsr0⟩ := hexw
        have hy := hsr0.rr; have hjz := hsr0.zone; have hjs := hsr0.selects; have hjn := hsr0.owner
        obtain ⟨x, hx, hxs⟩ := hselin _ (List.getElem_mem hj0) y0 hy hjz hjs hjn
        have hym : y0 ∈ (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hp)).2.2 :=
          (DnsResponderStore.mem_zoneRRs MI s z.val y0).mpr ⟨j0, hj0, by rw [hjz], hy⟩
        refine .positive ?_ x {
          mem := by rw [hLA]; exact hx, rclass := ?_,
          owner := DnsResponderStore.eqv_trans (DnsResponderStore.sameRRSet_iff.mp hxs.1).owner hjn, selects := ?_ }
        · rcases hrc1 with h | h
          · rw [h]; exact hrc
          · exact h
        · rw [(DnsResponderStore.sameRRSet_iff.mp hxs.1).rclass]; exact hzcl y0 hym
        · rw [(DnsResponderStore.sameRRSet_iff.mp hxs.1).type, DnsResponderLookupChain.type_val hy]
          exact hans.sel_imp hjs
      · refine .negative ?_
        have hneg := node_soa MI hlaw hg (rp := { rp with aa := first || rp.aa }) z at_ len v hm.1 hm.2.2
          (fun j hj y hy hjz hjs hjn => hex' ⟨j, hj, y, { rr := hy, zone := hjz, selects := hjs, owner := hjn }⟩) hnode
        exact negCall_end MI hlaw (NegCall.of (Keeps.refl MI 0 s) hA' hneg) _ hb' hp
    · have hNx192 := hnext a l rfl; have hsh := hNx192.head; obtain ⟨c, y, t, hNx192c⟩ := hNx192.cname; have hcm := hNx192c.mem; have hyr := hNx192c.rr; have hcz := hNx192c.zone; have hck := hNx192c.kind; have hym := hNx192c.owner; have hI1 := hNx192c.inv; have htv := hNx192c.valid; have hl := hNx192c.len; have hsn := hNx192c.staged
      have hI1' := hI1.toInv
      have _hs17 := hI1; obtain ⟨L1, hR19⟩ := _hs17.rows; have hB1 := hR19.built; have hLA := hR19.an
      have hyM : y ∈ (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hp)).2.2 :=
        (DnsResponderLookupChain.mem_rows MI).mpr ⟨c, hcm, by rw [hcz], hyr⟩
      refine .cname y {
        mem := hkeep a l rfl L1 hB1 hI1' ⟨t, htv, hl, hsn⟩ (by rw [hsh.1]; exact hrc) y (by rw [hLA]; simp),
        type := ?_, rclass := hzcl y hyM, owner := hym }
      rw [DnsResponderLookupChain.type_val hyr, hck, DnsResponderStore.CNAME_val]; rfl
  | @ent st' best z _ _ hnl' hst' hbz hz hcut hex hne hneg =>
    have e := hst_eq hst'; subst st'
    have hzv := hzp hbz hz hcut
    subst hzv
    obtain ⟨rfl, rfl⟩ := hfin rfl
    exact .negative (negCall_end MI hlaw (NegCall.of (Keeps.refl MI 0 s) hA' hneg) _ hb' hp)
  | @dname st' best z d _ _ _ hnl' hst' hbz hz hcut hex hne hda hdn =>
    have e := hst_eq hst'; subst st'
    have hzv := hzp hbz hz hcut
    subst hzv
    obtain ⟨hj, y, _hdas⟩ := dname_above_some MI hlaw hg _ st at_ v rest hm.1 hrest _ hda
    have hdr := _hdas.in_records; have hy := _hdas.rr_eq; have hzd := _hdas.zone_eq; have hk := _hdas.kind_dname
    obtain ⟨hil, y', t, _hda⟩ := DnsResponderLookupExact.dname_ainv MI hlaw hA' d at_ len hdr
      (fun _ => hk) v hm.1 hm.2.1 hm.2.2 hdn
    have hy' := _hda.rr_eq; have hDone := _hda.on_done; have hNext := _hda.on_next
    have e : y' = y := Option.some.inj (hy'.symm.trans hy)
    have hyM : y ∈ (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hp)).2.2 :=
      (DnsResponderStore.mem_zoneRRs MI s z.val y).mpr ⟨d.val, hj, by rw [hzd], hy⟩
    have hx5 : (DnsResponderLookupExact.synthCname v y' t).type.val = Dns.RRType.cname := by
      show (DnsResponderRun.fin16 responder.store.CNAME).val = _
      rw [DnsResponderStore.fin16_val, DnsResponderStore.CNAME_val]; rfl
    have hxcl : (DnsResponderLookupExact.synthCname v y' t).rclass = DnsResponderRun.fin16 rp.qclass := by
      show y'.rclass = _
      rw [e]; exact hzcl y hyM
    have hxn : Dns.Name.Equiv (DnsResponderLookupExact.synthCname v y' t).name v := DnsResponderStore.eqv_refl v
    rcases hw with rfl | ⟨a, l, rfl⟩
    · obtain ⟨rfl, rfl⟩ := hfin rfl
      obtain ⟨A1, hDd⟩ := hDone rfl
      have hcase' := hDd.out
      rcases hcase' with hL | hS
      · have hyx := hL.rcode
        exfalso
        rcases hrc' with h | h
        · have e3 := congrArg UScalar.val (hyx.symm.trans h)
          rw [DnsResponderLookupChain.yxdomain_val, DnsResponderLookupChain.nxdomain_val] at e3
          omega
        · have e3 := congrArg UScalar.val (hyx.symm.trans h)
          rw [DnsResponderLookupChain.yxdomain_val, DnsResponderLookupChain.noerror_val] at e3
          omega
      · have hI1 := hS.inv
        have _hs15 := hI1; obtain ⟨L1, hR20⟩ := _hs15.rows; have hB1 := hR20.built; have hLA := hR20.an
        have e2 := built_unique hB1 hb'
        subst e2
        exact .cname _ {
          mem := by rw [hLA]; exact List.mem_append_right _ (List.mem_singleton_self _), type := hx5,
          rclass := hxcl, owner := hxn }
    · have hDn244 := hNext a l rfl; obtain ⟨A1, hDn244c⟩ := hDn244; have hsh := hDn244c.head; have hvalid := hDn244c.valid; have hl := hDn244c.len; have hsn := hDn244c.staged; have hI1 := hDn244c.inv
      have hI1' := hI1.toInv
      have _hs11 := hI1; obtain ⟨L1, hR21⟩ := _hs11.rows; have hB1 := hR21.built; have hLA := hR21.an
      exact .cname _ {
        mem := hkeep a l rfl L1 hB1 hI1' ⟨_, hvalid, hl, hsn⟩ (by rw [hsh.1]; exact hrc) _
          (by rw [hLA]; exact List.mem_append_right _ (List.mem_singleton_self _)),
        type := hx5, rclass := hxcl, owner := hxn }
  | @absent st' best z _ _ _ hnl' hst' hbz hz hcut hex hne hda habs =>
    have e := hst_eq hst'; subst st'
    have hzv := hzp hbz hz hcut
    subst hzv
    have hzb : z.val < s.zones_len.val := by rw [← DnsResponderStore.zoneRows_length MI hgw]; exact hp
    have hout := absent_spec MI hlaw hA' hrc z hzb at_ len v hm ask habs
    have hmemsrc : ∀ (wanted : U16) (cn : Bool) (src : Dns.Name) j y, AtSrc MI s1 z wanted cn src j y →
        y ∈ (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hp)).2.2 ∧
          (Dns.QuestionSelectsType wanted.val y.type.val ∨ y.type.val = Dns.RRType.cname) := by
      intro wanted cn src j y hy
      have hy' := AtSrc.keeps' hk1 hy
      exact ⟨hy'.mem_zone, hy'.sel.imp id And.left⟩
    rcases hw with rfl | ⟨a, l, rfl⟩
    · obtain ⟨rfl, rfl⟩ := hfin rfl
      have hsoa := absent_soa MI hlaw hA' hrc z hzb at_ len v hm ask rfl habs
      rcases hout with ⟨k, hk0, hkl, ⟨hocc, hmin, hwild, hnx⟩⟩ | ⟨hnone, -⟩
      · rcases hsoa with ⟨k', hk0', hkl', ⟨hocc', hmin', hwild', hnx'⟩⟩ | ⟨hnone', -⟩
        · have ek : k' = k := by
            rcases Nat.lt_trichotomy k' k with hlt | heq | hgt
            · exact absurd hocc' (hmin k' hk0' hlt)
            · exact heq
            · exact absurd hocc (hmin' k hk0 hgt)
          rw [ek] at hwild' hnx'
          by_cases hos : Occupied MI s z (Dns.wildcardLabel :: v.drop k)
          · obtain ⟨wanted, cn, hans, hcn, hwo⟩ := hwild hos
            obtain ⟨L1, w1⟩ := hwo.1 rfl
            have hb1 := w1.built; have hrc1 := w1.rcode; have hcopy := w1.covered
            have e := built_unique hb1 hb'
            subst e
            by_cases hat : ∃ j y, AtSrc MI s z wanted cn (Dns.wildcardLabel :: v.drop k) j y
            · obtain ⟨j, y, hy⟩ := hat
              obtain ⟨x, hx, hxs⟩ := hcopy j y (AtSrc.keeps hk1 hy)
              obtain ⟨hyM, hsel⟩ := hmemsrc wanted _ _ j y (AtSrc.keeps hk1 hy)
              have hselq : Dns.QuestionSelectsType rp.qtype.val y.type.val ∨ y.type.val = Dns.RRType.cname :=
                hsel.imp (DnsResponderLookupExact.AnsweredSpec.sel_imp (rp := rp) hans) id
              exact hcopy_end x y hx hxs hyM hselq hrc1
            · refine .negative (negCall_end MI hlaw (hwild' hos ?_) _ hb' hp)
              intro j y hy
              by_cases hmin' : rp.any = .First ∧ rp.qtype = responder.resolve.ANY
              · rcases hans.2 hmin'.1 hmin'.2 with ⟨-, hnone'⟩ | ⟨r0, hr0, y0, hy0, hr0z, hy0n, hr0k⟩
                · exact hnone' _ (List.getElem_mem hy.lt) y hy.rr hy.zone hy.owner
                · obtain ⟨j0, hj0, rfl⟩ := List.getElem_of_mem hr0
                  obtain ⟨hty0, -, -⟩ := DnsResponderStore.rrOf_fields hy0
                  exact hat ⟨j0, y0, {
                    lt := hj0, rr := hy0, zone := hr0z, owner := hy0n,
                    sel := Or.inl (Or.inl (by rw [hty0, DnsResponderStore.fin16_val, hr0k])) }⟩
              · have hwq : wanted = rp.qtype := by
                  apply hans.1
                  cases ha : rp.any
                  · exact Or.inl rfl
                  · right; intro hq; exact hmin' ⟨ha, hq⟩
                rw [hwq] at hcn hat
                exact noAtSrc_true hcn (fun j y h => hat ⟨j, y, h⟩) j y hy
          · exact .negative (negCall_end MI hlaw (hnx' hos) _ hb' hp)
        · exact absurd hocc (hnone' k hk0 hkl)
      · rcases hsoa with ⟨k', hk0', hkl', ⟨hocc', -⟩⟩ | ⟨-, hneg⟩
        · exact absurd hocc' (hnone k' hk0' hkl')
        · exact .negative (negCall_end MI hlaw hneg _ hb' hp)
    · have hwn : ∃ src wanted cn, WildOut MI config held z rp.qtype wanted cn src v A (first || rp.aa) (.Ok (.Next a l)) s1
          rp1 := by
        rcases hout with ⟨k, -, -, ⟨-, -, hwild, hnx⟩⟩ | ⟨-, hnxo⟩
        · by_cases hos : Occupied MI s z (Dns.wildcardLabel :: v.drop k)
          · obtain ⟨wanted, cn, -, -, hw⟩ := hwild hos
            exact ⟨_, wanted, cn, hw⟩
          · exact absurd rfl ((hnx hos).2 a l)
        · exact absurd rfl (hnxo.2 a l)
      obtain ⟨src, wanted, cn, hwo⟩ := hwn
      obtain ⟨t, L1, w1⟩ := hwo.2 a l rfl
      have hn1 := w1.nameAt; have hI1 := w1.inv; have hb1 := w1.built; have hrc1 := w1.rcode
      have hcopy := w1.covered
      obtain ⟨j0, y0, hcr⟩ := w1.row
      have hat0 := hcr.atSrc; have hy05 := hcr.isCname
      obtain ⟨x, hx, hxs⟩ := hcopy j0 y0 hat0
      obtain ⟨hyM, -⟩ := hmemsrc wanted cn src j0 y0 hat0
      have hxc : x.rclass = DnsResponderRun.fin16 rp.qclass := by rw [(DnsResponderStore.sameRRSet_iff.mp hxs.1).rclass]; exact hzcl y0 hyM
      exact .cname x {
        mem := hkeep a l rfl L1 hb1 hI1 hn1.nameIn hrc1 x hx,
        type := by rw [(DnsResponderStore.sameRRSet_iff.mp hxs.1).type]; exact hy05,
        rclass := hxc, owner := (DnsResponderStore.sameRRSet_iff.mp hxs.1).owner }

/-- `NegEnd` at every name a completed walk visits (not as a CNAME loop), in
the final reply. -/
theorem visit_end (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} (ask : responder.Ask)
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {at_ len : Usize} {first : Bool}
    {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply} {v : Dns.Name}
    (hv : Visits MI ask s rp at_ len first s' rp' v) :
    ∀ (A0 : List Dns.RR), AG MI config held .Answer A0 s rp → NameIn MI s rp at_ len →
      rp.rcode = responder.write.NOERROR → ∀ (q : Dns.Message) (qn : Dns.Question), q.question = [qn] →
      rp.qtype.val = qn.qtype.val → rp.qclass.val = qn.qclass.val → ∀ L', Built MI s' rp' L' →
      NegEnd MI s rp.qclass rp.qtype rp' L' (Dns.Run.ParentDsAt (dataOf MI s).zones q) v := by
  induction hv with
  | here hf hm hnl =>
    intro A0 hI hn hrc q qn hq hqt hqc L' hb'
    cases hf with
    | done h1 =>
      exact step_end MI hlaw ask hI hm hrc hnl hq hqt hqc h1 (Or.inl rfl) (fun _ => ⟨rfl, rfl⟩)
        (fun a l h => by cases h) L' hb'
    | next h1 hf' =>
      exact step_end MI hlaw ask hI hm hrc hnl hq hqt hqc h1 (Or.inr ⟨_, _, rfl⟩) (fun h => by cases h)
        (fun a l h => by cases h; exact hf') L' hb'
  | later h1 hv' ih =>
    intro A0 hI hn hrc q qn hq hqt hqc L' hb'
    obtain ⟨g1, rc1, -, hn1⟩ := (one_name_ag MI hlaw hI _ _ hn hrc _ ask h1).2 _ _ rfl
    obtain ⟨hk, hqt1, hqc1, -⟩ := one_name_keeps MI hlaw (ag_good hI) (ag_staged_le hI) _ _ hn _ ask h1
    obtain ⟨t, t2, hkeep3⟩ := hk; obtain rfl := hkeep3.eq
    have := ih A0 g1 hn1 rc1 q qn hq (by rw [hqt1]; exact hqt) (by rw [hqc1]; exact hqc) L' hb'
    rw [hqt1, hqc1] at this
    exact this

/-! ## The reached names are visited names -/

/-- The walk of `Server::follow` (`DnsResponderLookupChain.walk`) with the
names `W` it visits from here: each is one DNS compares equal to a name the
walk visits not as a CNAME loop (`Visits`), or, at a CNAME loop, to one of
the names `V` visited before. -/
theorem walk_visits (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {Zs : List (Dns.Zone × Fin (2 ^ 16) × List Dns.RR)}
    {q : Dns.Message} {qn : Dns.Question} (hq : q.question = [qn]) (ask : responder.Ask)
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {at_ len : Usize} {first : Bool}
    {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (hf : Follows MI ask s rp at_ len first s' rp') :
    ∀ V A m, DnsResponderLookupChain.WalkInv MI config held Zs q qn V A m first s rp at_ len →
      ∃ W, DnsResponderLookupChain.WalkOut MI Zs q qn V W first s' rp' (DnsResponderLookupAbsent.isFirst rp.any) ∧
        ∀ w ∈ W, (∃ v, Visits MI ask s rp at_ len first s' rp' v ∧ Dns.Name.Equiv v w) ∨
          ∃ v ∈ V, Dns.Name.Equiv v w := by
  induction hf with
  | @done s0 rp0 at0 len0 first0 s2 rp2 h =>
    intro V A m hW
    refine ⟨[m], DnsResponderLookupChain.walk_done MI hlaw hq ask hW h, fun w hw => ?_⟩
    rw [List.mem_singleton] at hw
    rw [hw]
    have hon := one_name_cases MI s0 rp0 at0 len0 first0 ask h .Done rfl
    cases hon with
    | loop hf hfol =>
      right
      obtain ⟨x, hx, hx5, hxm⟩ := (DnsResponderLookupExact.followed_spec MI hlaw hW.ainv at0 m hW.named.1
        hW.named.2.2 hfol).mp rfl
      obtain ⟨v, hv, hxv⟩ := hW.owners x hx hx5
      exact ⟨v, hv, DnsResponderStore.eqv_trans (DnsResponderStore.eqv_symm hxv) hxm⟩
    | outsideFirst hf => exact Or.inl ⟨m, Visits.here (.done h) hW.named (Or.inl hf), DnsResponderStore.eqv_refl m⟩
    | outsideLater _ hb => exact Or.inl ⟨m, Visits.here (.done h) hW.named (Or.inr hb), DnsResponderStore.eqv_refl m⟩
    | referral hnl => exact Or.inl ⟨m, Visits.here (.done h) hW.named hnl, DnsResponderStore.eqv_refl m⟩
    | dsNode hnl => exact Or.inl ⟨m, Visits.here (.done h) hW.named hnl, DnsResponderStore.eqv_refl m⟩
    | node hnl => exact Or.inl ⟨m, Visits.here (.done h) hW.named hnl, DnsResponderStore.eqv_refl m⟩
    | ent hnl => exact Or.inl ⟨m, Visits.here (.done h) hW.named hnl, DnsResponderStore.eqv_refl m⟩
    | dname hnl => exact Or.inl ⟨m, Visits.here (.done h) hW.named hnl, DnsResponderStore.eqv_refl m⟩
    | absent hnl => exact Or.inl ⟨m, Visits.here (.done h) hW.named hnl, DnsResponderStore.eqv_refl m⟩
  | @next s0 rp0 at0 len0 first0 s1 rp1 a l s2 rp2 h1 hf' ih =>
    intro V A m hW
    obtain ⟨hany, A1, t, hW1⟩ := DnsResponderLookupChain.walk_next MI hlaw hq ask hW h1
    obtain ⟨W, ⟨L, hB, hout, ⟨hds, hlp⟩⟩, hWv⟩ := ih (V ++ [m]) A1 t hW1
    rw [hany] at hout
    have hnl : first0 = true ∨ responder.resolve.Server.followed MI s0 rp0 at0 = ok false := by
      have hon := one_name_cases MI s0 rp0 at0 len0 first0 ask h1 (.Next a l) rfl
      cases hon with
      | dsNode hnl => exact hnl
      | node hnl => exact hnl
      | dname hnl => exact hnl
      | absent hnl => exact hnl
    have hmv : ∃ v, Visits MI ask s0 rp0 at0 len0 first0 s2 rp2 v ∧ Dns.Name.Equiv v m :=
      ⟨m, Visits.here (.next h1 hf') hW.named hnl, DnsResponderStore.eqv_refl m⟩
    have e : V ++ m :: W = (V ++ [m]) ++ W := by simp
    refine ⟨m :: W, ⟨L, hB, fun full e1 e2 e3 => ?_, ⟨fun full e1 e2 e3 e4 => by
      rw [e]; exact hds full e1 e2 e3 e4, hlp⟩⟩, fun w hw => ?_⟩
    · obtain ⟨o1, o2, o3, _hr2⟩ := hout full e1 e2 e3; obtain ⟨o4, o5, -⟩ := _hr2
      rw [e]
      exact ⟨o1, o2, o3, ⟨o4, fun _ => o5 rfl, fun _ _ => o5 rfl⟩⟩
    · rcases List.mem_cons.mp hw with hwm | hw
      · obtain ⟨u, hu, hum⟩ := hmv
        exact Or.inl ⟨u, hu, by rw [hwm]; exact hum⟩
      · rcases hWv w hw with ⟨v, hv, hvw⟩ | ⟨v, hv, hvw⟩
        · exact Or.inl ⟨v, Visits.later h1 hv, hvw⟩
        · rcases List.mem_append.mp hv with hv | hv
          · exact Or.inr ⟨v, hv, hvw⟩
          · rw [List.mem_singleton] at hv
            subst hv
            obtain ⟨u, hu, hum⟩ := hmv
            exact Or.inl ⟨u, hu, DnsResponderStore.eqv_trans hum hvw⟩

/-- For a complete answer, every name reached from the question along the
answer is one DNS compares equal to a name the walk visits
(`ReachedVisited`). -/
theorem reached_visited (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config s on query ask m q Q asked t len1 s1 self1 rp1 L}
    (hc : DoneGiven MI config s on query ask m q Q asked t len1 s1 self1 rp1 L) :
    ReachedVisited MI ask (staged0 s t)
      (echoReply Q.opt.isSome responder.write.NOERROR len1 asked (DnsResponderEchoed.anyOf on))
      0#usize (echoReply Q.opt.isSome responder.write.NOERROR len1 asked (DnsResponderEchoed.anyOf on)).qname_len
      true self1 rp1 L.an q q.qclass := by
  intro n han
  have hrc6 := DnsResponderLookupMisc.done_rcode MI hlaw hc
  obtain ⟨I0, hrc0, hn0, hfw⟩ := DnsResponderLookupMisc.done_start MI hc
  have hg := hc.good; have hd := hc.decode; have hq1 := hc.question_eq; have hcls := hc.class_ok
  have hid := hc.id_eq; have hfl := hc.flags_eq; have hkind := hc.kind_eq; have hclass := hc.class_eq
  have ht := hc.stage_ref; have hlen1 := hc.qname_len; have hl1 := hc.stage_len_eq; have hat1 := hc.qname_at
  have hfol := hc.follow_ok; have hb := hc.built; have hf := hc.all_from
  -- the full reply's RCODE and AA flag are the reply's
  have hdw : Dns.decodeWith true (wireOf query.val) = .ok m := hd
  obtain ⟨h12w, -⟩ := DnsResponderQuery.decoded_header _ _ _ hdw
  have h12 : 12 ≤ query.val.length := by simpa [wireOf] using h12w
  have hid16 : Q.id.val < 2 ^ 16 := by scalar_tac
  have hfr := full_rcode config.udp_payload Q rp1 q L hid16 hrc6
  have haa := (hdr_facts query.val h12 Q.id.val Q.flags.val rp1.rcode.val rp1.aa hid hfl _ rfl).aa_eq
  have hfa : (fullOf config.udp_payload Q rp1 q L).header.aa = rp1.aa := haa
  have hqt : (echoReply Q.opt.isSome responder.write.NOERROR len1 asked (DnsResponderEchoed.anyOf on)).qtype.val =
      q.qtype.val := by
    simp only [echoReply, DnsBuild.reply]; exact hkind
  have hqc : (echoReply Q.opt.isSome responder.write.NOERROR len1 asked (DnsResponderEchoed.anyOf on)).qclass.val =
      q.qclass.val := by
    simp only [echoReply, DnsBuild.reply]; exact hclass
  have hW : DnsResponderLookupChain.WalkInv MI config (dataOf MI (staged0 s t)).held (dataOf MI (staged0 s t)).zones
      m q [] [] q.qname true (staged0 s t)
      (echoReply Q.opt.isSome responder.write.NOERROR len1 asked (DnsResponderEchoed.anyOf on)) 0#usize
      (echoReply Q.opt.isSome responder.write.NOERROR len1 asked (DnsResponderEchoed.anyOf on)).qname_len :=
    {
      ainv := I0,
      zones := rfl,
      rcode := hrc0,
      named := hn0,
      qtype := hqt,
      qclass := hqc,
      fst := (fun _ => ⟨rfl, DnsResponderStore.eqv_refl _⟩),
      later := (fun h => (by cases h)),
      settled := (fun v hv => (by cases hv)),
      prov := (fun x hx => (by cases hx)),
      owners := (fun x hx => (by cases hx)),
      targets := (fun _ _ x hx => (by cases hx)),
      reach := (fun _ _ => Dns.AnswerName.question q.qname (DnsResponderStore.eqv_refl _)),
      nocut := (fun v hv => (by cases hv)),
      later_qtype := (fun h => by cases h),
      chain := DnsResponderLookupChain.followedChain_nil q }
  obtain ⟨W, ⟨L', hB', hout, -⟩, hWv⟩ := walk_visits MI hlaw hq1 ask hfw [] [] q.qname hW
  have e := built_unique hb hB'
  subst e
  obtain ⟨_, _, htar, _hr1⟩ := hout (fullOf config.udp_payload Q rp1 q L) rfl hfr hfa
  obtain ⟨hqn, -, -⟩ := _hr1
  obtain ⟨w, hw, hwn⟩ := DnsResponderLookupChain.answerName_visited (full := fullOf config.udp_payload Q rp1 q L)
    hqn htar han
  rcases hWv w (by simpa using hw) with ⟨v, hv, hvw⟩ | ⟨v, hv, -⟩
  · exact ⟨v, hv, DnsResponderStore.eqv_trans hvw hwn⟩
  · cases hv

/-! ## The wildcard and negative part of the zone rules -/

/-- The absent-name part of `Dns.ZoneWildcardRules` (RFC 1034 4.3.2 step
3c, 4.3.3, RFC 4592 3.3.1, RFC 2308 2.1, RFC 6604 3) for every served zone of
a complete answer and every reached name it contains. -/
theorem wildcard_group (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config s on query ask m q Q asked t len1 s1 self1 rp1 L}
    (hc : DoneGiven MI config s on query ask m q Q asked t len1 s1 self1 rp1 L) :
    ∀ addresses, ∀ z ∈ ((respOf config addresses).withData (dataOf MI s)).zones,
      ∀ qn ∈ m.question, qn.qclass = z.2.1 →
        ∀ n, Dns.AnswerName qn (fullOf config.udp_payload Q rp1 q L).answer z.2.1 n → z.1.Contains n →
          DnsResponderLookupExact.AbsentPart z.1 z.2.1 z.2.2 (fullOf config.udp_payload Q rp1 q L) qn n
            (DnsResponderEchoed.isUdp on) :=
  zones_absent MI hlaw hc (reached_visited MI hlaw hc)

/-- `Dns.NegativeSoaTtl` (RFC 2308 3, RFC 2181 8, RFC 1034 4.3.2 step 3a)
for every served zone of a complete answer, with the zone's
`Dns.Run.ParentDsAt` as the exemption. -/
theorem negative_group (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config s on query ask m q Q asked t len1 s1 self1 rp1 L}
    (hc : DoneGiven MI config s on query ask m q Q asked t len1 s1 self1 rp1 L) :
    ∀ addresses, ∀ z ∈ ((respOf config addresses).withData (dataOf MI s)).zones,
      Dns.NegativeSoaTtl z.1 z.2.2 m (fullOf config.udp_payload Q rp1 q L)
        (Dns.Run.ParentDsAt ((respOf config addresses).withData (dataOf MI s)).zones m z) := by
  refine zones_negative MI hlaw hc (reached_visited MI hlaw hc) fun v hv => ?_
  obtain ⟨I0, hrc0, hn0, -⟩ := DnsResponderLookupMisc.done_start MI hc
  have hg := hc.good; have hd := hc.decode; have hq1 := hc.question_eq; have hcls := hc.class_ok
  have hid := hc.id_eq; have hfl := hc.flags_eq; have hkind := hc.kind_eq; have hclass := hc.class_eq
  have ht := hc.stage_ref; have hlen1 := hc.qname_len; have hl1 := hc.stage_len_eq; have hat1 := hc.qname_at
  have hfol := hc.follow_ok; have hb := hc.built; have hf := hc.all_from
  exact visit_end MI hlaw ask hv [] (AG.of_ainv I0) hn0.nameIn hrc0 m q hq1
    (by simp only [echoReply, DnsBuild.reply]; exact hkind) (by simp only [echoReply, DnsBuild.reply]; exact hclass) L hb

end DnsResponderLookupAbsentDone

