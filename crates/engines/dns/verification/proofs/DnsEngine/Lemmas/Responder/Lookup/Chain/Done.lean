import DnsEngine.Lemmas.Responder.Lookup.Chain.Walk
import DnsEngine.Lemmas.Responder.Lookup.Exact.Dname
import DnsEngine.Lemmas.Responder.Lookup.Absent.Walk

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupFrame DnsResponderLookupBuilt DnsResponderFinish
open DnsResponderLookupExact

namespace DnsResponderLookupChain
variable {M Z R B O S X : Type}

/-! ## Each completing branch -/

section Done

variable (MI : responder.Memory M Z R B O S X)

variable {config : responder.Config} {held : List Dns.RR} {Zs : List (Dns.Zone × Fin (2 ^ 16) × List Dns.RR)}
  {q : Dns.Message} {qn : Dns.Question} {V : List Dns.Name} {A : List Dns.RR} {m : Dns.Name} {first : Bool}
  {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {at_ len : Usize}

theorem WalkInv.aaT (hW : WalkInv MI config held Zs q qn V A m first s rp at_ len) : (first || rp.aa) = true := by
  cases hf : first
  · simp [(hW.later hf).1]
  · rfl

theorem WalkInv.head (hW : WalkInv MI config held Zs q qn V A m first s rp at_ len) :
    DnsResponderLookupNegative.AInv MI config held .Answer A s { rp with aa := first || rp.aa } :=
  hW.ainv.head rp.rcode (first || rp.aa) rp.blocked

theorem WalkInv.hZ (hW : WalkInv MI config held Zs q qn V A m first s rp at_ len) :
    ∀ zd ∈ Zs, ∀ r ∈ zd.2.2, r.rclass = zd.2.1 ∧ Dns.Name.AtOrBelow r.name zd.1.origin := by
  intro zd hzd
  rw [← hW.zones] at hzd
  exact (hW.ainv.good.zones zd hzd).in_zone

/-- No CNAME of the answer so far is owned by the name `one_name` takes
past its loop check (the question's name, or a name `followed` finds no
CNAME of the answer at). -/
theorem WalkInv.fresh (hlaw : DnsResponderArena.MemoryLawful MI)
    (hW : WalkInv MI config held Zs q qn V A m first s rp at_ len)
    (hnl : first = true ∨ responder.resolve.Server.followed MI s rp at_ = ok false) :
    ∀ x ∈ A, x.type.val = Dns.RRType.cname → ¬ Dns.Name.Equiv x.name m := by
  intro x hx h5 hxm
  rcases hnl with hf | hfol
  · obtain ⟨v, hv, -⟩ := hW.owners x hx h5
    rw [(hW.fst hf).1] at hv
    cases hv
  · have := (followed_spec MI hlaw hW.ainv at_ m hW.named.1 hW.named.2.2 hfol).mpr ⟨x, hx, h5, hxm⟩
    cases this

/-- A completed answer past the loop check whose CNAMEs are the answer's so
far holds no CNAME loop, so its RCODE may be NOERROR. -/
theorem WalkInv.loopOut (hlaw : DnsResponderArena.MemoryLawful MI)
    (hW : WalkInv MI config held Zs q qn V A m first s rp at_ len)
    (hnl : first = true ∨ responder.resolve.Server.followed MI s rp at_ = ok false) {L' : List Dns.RR} {rc : U16}
    (kept : qn.qtype.val ≠ Dns.RRType.cname → qn.qtype.val ≠ Dns.RRType.any →
      ∀ x ∈ L', x.type.val = Dns.RRType.cname → x ∈ A) :
    qn.qtype.val ≠ Dns.RRType.cname → qn.qtype.val ≠ Dns.RRType.any → Dns.CnameLoopIn qn L' →
      rc ≠ responder.write.NOERROR :=
  fun h5 h255 hl => absurd hl (followedChain_free hW.chain (hW.fresh MI hlaw hnl) (kept h5 h255))

theorem ne_noerror {rc : U16} (h : rc.val ≠ 0) : rc ≠ responder.write.NOERROR := fun e => h (by rw [e, noerror_val])

theorem servfail_val : responder.write.SERVFAIL.val = 2 := DnsEffect.Responder.Write.SERVFAIL_val

/-- At a name ≡ a cut of served zone `zd` (DS question, `zd` of its class),
the branch `one_name` takes: a zone is found, and `ds_zone` answers from `zd`,
where `cut_of` finds a cut `at_cut` says the name owns. -/
theorem atcut_of (hlaw : DnsResponderArena.MemoryLawful MI)
    (hW : WalkInv MI config held Zs q qn V A m first s rp at_ len) {st : Slice U8}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    {zd : Dns.Zone × Fin (2 ^ 16) × List Dns.RR} {c : Dns.Name} (h43 : qn.qtype.val = 43) (hzd : zd ∈ Zs)
    (hzc : zd.2.1 = qn.qclass) (hc : c ∈ zd.1.cuts) (hmc : Dns.Name.Equiv m c) :
    rp.qtype = responder.store.DS ∧ responder.store.Server.best_zone MI s st at_ rp.qclass ≠ ok none ∧
    ∀ best z, responder.store.Server.best_zone MI s st at_ rp.qclass = ok (some best) →
      responder.resolve.Server.ds_zone MI s best rp.qtype at_ = ok z →
      (∃ hzl : z.val < (zoneRows MI s).length, zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl) = zd) ∧
      ∀ o, responder.store.Server.cut_of MI s z st at_ = ok o →
        ∃ cut, o = some cut ∧ ∀ b, responder.resolve.Server.at_cut MI s cut at_ = ok b → b = true := by
  have hg := hW.ainv.good
  obtain ⟨rest, hx⟩ := drop_of_at (hW.named.2.2 st hst)
  have hqd : rp.qtype = responder.store.DS := (kind_eq_iff _ _).mpr (by rw [hW.qtype, h43, DS_val])
  rw [← hW.zones] at hzd
  obtain ⟨p, hp, rfl⟩ := mem_zones MI s hzd
  have hpc : ((zoneRows MI s)[p]'hp).class = rp.qclass := by
    apply UScalar.eq_of_val_eq
    have := congrArg Fin.val hzc
    simp only [zoneOf, fin16_val] at this
    rw [this, hW.qclass]
  obtain ⟨hb, hz⟩ := at_cut_zone MI hlaw hg hst at_ rp.qclass m rest hW.named.1 hx p hp hpc hc hmc
  refine ⟨hqd, hb, fun best z hzone hzz => ?_⟩
  rw [hqd] at hzz
  obtain ⟨hzp, hcut⟩ := hz best z hzone hzz
  have key : ∀ (i : Nat) (hi : i < (zoneRows MI s).length), i = p →
      zoneOf MI s i ((zoneRows MI s)[i]'hi) = zoneOf MI s p ((zoneRows MI s)[p]'hp) := by
    intro i hi e; subst e; rfl
  exact ⟨⟨by rw [hzp]; exact hp, key z.val _ hzp⟩, hcut⟩

/-- A name `cut_of` finds no cut above is at no DS cut. -/
theorem nc_cutnone (hlaw : DnsResponderArena.MemoryLawful MI)
    (hW : WalkInv MI config held Zs q qn V A m first s rp at_ len) {st : Slice U8} {best z : Usize}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (hzone : responder.store.Server.best_zone MI s st at_ rp.qclass = ok (some best))
    (hz : responder.resolve.Server.ds_zone MI s best rp.qtype at_ = ok z)
    (ho : responder.store.Server.cut_of MI s z st at_ = ok none) : ¬ AtCut Zs qn m := by
  rintro ⟨h43, zd, hzd, ⟨hzc, c, hc, hmc⟩⟩
  obtain ⟨cut, e, -⟩ := ((atcut_of MI hlaw hW hst h43 hzd hzc hc hmc).2.2 best z hzone hz).2 none ho
  cases e

/-- A name in no zone is at no DS cut. -/
theorem nc_bznone (hlaw : DnsResponderArena.MemoryLawful MI)
    (hW : WalkInv MI config held Zs q qn V A m first s rp at_ len) {st : Slice U8}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (hzone : responder.store.Server.best_zone MI s st at_ rp.qclass = ok none) : ¬ AtCut Zs qn m := by
  rintro ⟨h43, zd, hzd, ⟨hzc, c, hc, hmc⟩⟩
  exact (atcut_of MI hlaw hW hst h43 hzd hzc hc hmc).2.1 hzone

/-- A referral is not the answer at a DS cut. -/
theorem nc_referral (hlaw : DnsResponderArena.MemoryLawful MI)
    (hW : WalkInv MI config held Zs q qn V A m first s rp at_ len) {st : Slice U8} {best z cut : Usize} {b : Bool}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (hzone : responder.store.Server.best_zone MI s st at_ rp.qclass = ok (some best))
    (hz : responder.resolve.Server.ds_zone MI s best rp.qtype at_ = ok z)
    (ho : responder.store.Server.cut_of MI s z st at_ = ok (some cut))
    (hb : responder.resolve.Server.at_cut MI s cut at_ = ok b) (hnds : ¬ (rp.qtype = responder.store.DS ∧ b = true)) :
    ¬ AtCut Zs qn m := by
  rintro ⟨h43, zd, hzd, ⟨hzc, c, hc, hmc⟩⟩
  obtain ⟨hqd, -, hz'⟩ := atcut_of MI hlaw hW hst h43 hzd hzc hc hmc
  obtain ⟨_, e, hb'⟩ := (hz' best z hzone hz).2 _ ho
  cases e
  exact hnds ⟨hqd, hb' b hb⟩

/-- The zone that has the name of the walk in it speaks for it, unless the name is one of a cut that a DS query asks about. -/
theorem WalkInv.speaks (hW : WalkInv MI config held Zs q qn V A m first s rp at_ len) (hq : q.question = [qn]) {p : Nat}
    (hp : p < (zoneRows MI s).length) (rclass : (zoneOf MI s p ((zoneRows MI s)[p]'hp)).2.1.val = rp.qclass.val)
    (here : (zoneOf MI s p ((zoneRows MI s)[p]'hp)).1.Contains m) (notCut : ¬ AtCut Zs qn m) :
    SpeaksFor Zs q qn (zoneOf MI s p ((zoneRows MI s)[p]'hp)) m where
  isZone := by rw [← hW.zones]; exact zoneOf_mem MI s p hp
  rclass := Fin.ext (rclass.trans hW.qclass)
  here := Or.inl ⟨here, by
    rintro ⟨⟨⟨qn', asked, ds, sameClass⟩, zone, held, zoneClass, cut, isCut, atOrigin⟩, atName⟩
    obtain rfl : qn' = qn := by simpa [hq] using asked
    exact notCut ⟨ds, zone, held, zoneClass.trans sameClass.symm, cut, isCut, eqv_trans' atName (eqv_symm atOrigin)⟩⟩

/-- The zone above a cut speaks for the name of the cut when a DS query asks about it. -/
theorem WalkInv.speaksDs (hlaw : DnsResponderArena.MemoryLawful MI) (hW : WalkInv MI config held Zs q qn V A m first s rp at_ len)
    {st : Slice U8} {z cut : Usize} (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (ho : responder.store.Server.cut_of MI s z st at_ = ok (some cut)) (hb : responder.resolve.Server.at_cut MI s cut at_ = ok true)
    (hqd : rp.qtype = responder.store.DS) (hzl : z.val < (zoneRows MI s).length)
    (rclass : (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.1 = qn.qclass) :
    SpeaksFor Zs q qn (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)) m where
  isZone := by rw [← hW.zones]; exact zoneOf_mem MI s z.val hzl
  rclass := rclass
  here := by
    obtain ⟨rest, hx⟩ := drop_of_at (hW.named.2.2 st hst)
    obtain ⟨_, c, isCut, atName⟩ := found_cut MI hlaw hW.ainv.good z
      (by rw [← zoneRows_length MI (hW.ainv.good.toW MI none)]; exact hzl) hst at_ m rest hW.named.1 hx ho hb
    exact Or.inr ⟨by rw [← hW.qtype, hqd, DS_val], c, isCut, eqv_symm atName⟩

/-- The answer leads to the name of the walk. -/
theorem WalkInv.here (hW : WalkInv MI config held Zs q qn V A m first s rp at_ len) : Dns.AnswerName qn A qn.qclass m := by
  cases hf : first
  · exact hW.reach (hW.later_qtype hf).1 (hW.later_qtype hf).2
  · exact .question m (hW.fst hf).2

/-- An RR that answers for the name of the walk, in an answer that keeps the RRs found before. -/
theorem WalkInv.toldHere (hW : WalkInv MI config held Zs q qn V A m first s rp at_ len) (hq : q.question = [qn]) {p : Nat}
    (hp : p < (zoneRows MI s).length) (rclass : (zoneOf MI s p ((zoneRows MI s)[p]'hp)).2.1.val = rp.qclass.val)
    (here : (zoneOf MI s p ((zoneRows MI s)[p]'hp)).1.Contains m) (notCut : ¬ AtCut Zs qn m) {A' : List Dns.RR}
    (kept : ∀ y ∈ A, y ∈ A') {x : Dns.RR} (answers : InAnswer qn (zoneOf MI s p ((zoneRows MI s)[p]'hp)) m x) : Told Zs q qn A' x :=
  .of_contains MI hW.ainv.good hW.zones hp (hW.speaks MI hq hp rclass here notCut) here (answerName_mono (hW.here MI) kept) answers

theorem noerror_ne_nx (full : Dns.Message) (rc : U16) (hfr : full.rcode = rc.val) (h : rc = responder.write.NOERROR) :
    full.rcode ≠ Dns.Rcode.nxDomain := by
  rw [hfr, h, noerror_val]; simp [Dns.Rcode.nxDomain]

theorem yx_not (full : Dns.Message) (rc : U16) (hfr : full.rcode = rc.val) (h : rc = responder.write.YXDOMAIN) :
    full.rcode ≠ Dns.Rcode.noError ∧ full.rcode ≠ Dns.Rcode.nxDomain := by
  rw [hfr, h, yxdomain_val]; simp [Dns.Rcode.noError, Dns.Rcode.nxDomain]

/-- `name_exists` false: the zone does not hold the name. -/
theorem not_exists_of (hlaw : DnsResponderArena.MemoryLawful MI) {s : responder.Server M Z R B O S X}
    (hg : DnsResponderStore.StoreGood MI config s) (z : Usize) (hzl : z.val < (zoneRows MI s).length)
    (x : Slice U8) (a : Usize) (n : Dns.Name) (rest : Dns.Bytes) (hv : Dns.Name.Valid n)
    (hx : (x.val.drop a.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ rest)
    (h : responder.store.Server.name_exists MI s z x a = ok false) :
    ¬ (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).1.NameExists
      (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.1 (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.2 n := by
  obtain ⟨b, hb, hiff⟩ := DnsResponderLookupNegative.name_exists_spec MI hlaw (hg.toW MI none) z x a n rest hv hx
  rw [h, ok.injEq] at hb; subst hb
  intro hex
  obtain ⟨j, hj, y, hrow⟩ := (DnsResponderLookupNegative.nameExists_iff MI hg z.val hzl n).mp hex
  exact hiff.mp rfl j hj y hrow.rr (UScalar.eq_of_val_eq hrow.zone) hrow.below

/-- `name_exists` true: the zone holds the name. -/
theorem exists_of (hlaw : DnsResponderArena.MemoryLawful MI) {s : responder.Server M Z R B O S X}
    (hg : DnsResponderStore.StoreGood MI config s) (z : Usize) (hzl : z.val < (zoneRows MI s).length)
    (x : Slice U8) (a : Usize) (n : Dns.Name) (rest : Dns.Bytes) (hv : Dns.Name.Valid n)
    (hx : (x.val.drop a.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ rest)
    (h : responder.store.Server.name_exists MI s z x a = ok true) :
    (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).1.NameExists
      (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.1 (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.2 n := by
  obtain ⟨b, hb, hiff⟩ := DnsResponderLookupExact.name_exists_spec MI hlaw (hg.toW MI none) z x a n rest hv hx
  rw [h, ok.injEq] at hb; subst hb
  obtain ⟨j, hj, y, hy, hz, hb⟩ := hiff.mp rfl
  exact exists_of_row MI hg z.val hzl j hj y hy (by rw [hz]) hb

/-- No DNAME of the zone above the name: the DNAME part holds. -/
theorem dnamePart_none (hlaw : DnsResponderArena.MemoryLawful MI) {s : responder.Server M Z R B O S X}
    (hg : DnsResponderStore.StoreGood MI config s) (z : Usize) (hzl : z.val < (zoneRows MI s).length)
    (x : Slice U8) (a : Usize) (n : Dns.Name) (rest : Dns.Bytes) (hv : Dns.Name.Valid n)
    (hx : (x.val.drop a.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ rest)
    (h : responder.store.Server.dname_above MI s z x a = ok none) (full : Dns.Message) (qn : Dns.Question) :
    DnamePart (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).1 (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.1
      (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.2 full qn n := by
  obtain ⟨o, ho, hnone⟩ := DnsResponderStore.dname_above_spec MI hlaw (hg.toW MI none) z x a n rest hv hx
  rw [h, ok.injEq] at ho; subst ho
  intro _ d hd _ hdt _ hmb hmne
  obtain ⟨j, hj, hjz, hjr⟩ := (DnsResponderStore.mem_zoneRRs MI s z.val d).mp hd
  exact absurd ⟨hmb, hmne⟩ (hnone.mp rfl j hj d hjr (UScalar.eq_of_val_eq hjz)
    (kind_of_type hjr (by rw [hdt, DNAME_val])))

/-- At a name the zone does not hold, with no DNAME above it, `NameRules`
holds whatever the reply. -/
theorem absent_rules (hlaw : DnsResponderArena.MemoryLawful MI) {s : responder.Server M Z R B O S X}
    (hg : DnsResponderStore.StoreGood MI config s) (z : Usize) (hzl : z.val < (zoneRows MI s).length)
    (x : Slice U8) (a : Usize) (n : Dns.Name) (rest : Dns.Bytes) (hv : Dns.Name.Valid n)
    (hx : (x.val.drop a.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ rest)
    (hne : ¬ (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).1.NameExists
      (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.1 (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.2 n)
    (h : responder.store.Server.dname_above MI s z x a = ok none) (full : Dns.Message) (qn : Dns.Question) :
    NameRules (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).1 (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.1
      (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.2 qn full n := by
  have hf := DnsResponderLookupNegative.zone_rr_facts MI hg z.val hzl
  exact {
    exists_ne_nxdomain := fun he => absurd he hne
    cname_copied := fun _ _ _ c hc hcl hcn _ _ => absurd ⟨c, hc, hcl, ⟨(hf c hc).2, below_of_eqv hcn⟩⟩ hne
    noerror_selected := fun _ _ c hc hcl hcn _ => absurd ⟨c, hc, hcl, ⟨(hf c hc).2, below_of_eqv hcn⟩⟩ hne
    beside_no_cname := fun _ ⟨_, c, hc, ⟨hcl, hcn, _⟩⟩ => absurd ⟨c, hc, hcl, ⟨(hf c hc).2, below_of_eqv hcn⟩⟩ hne
    dname_part := dnamePart_none MI hlaw hg z hzl x a n rest hv hx h full qn
  }

theorem done_loop (hlaw : DnsResponderArena.MemoryLawful MI) (hW : WalkInv MI config held Zs q qn V A m first s rp at_ len)
    (hf : first = false) (hfol : responder.resolve.Server.followed MI s rp at_ = ok true) :
    WalkOut MI Zs q qn V [m] first s { rp with rcode := responder.write.SERVFAIL } := by
  obtain ⟨L, hR7⟩ := (hW.ainv).rows; have hB := hR7.built; have hLA := hR7.an
  obtain ⟨x, hx, hx5, hxm⟩ := (followed_spec MI hlaw hW.ainv at_ m hW.named.1 hW.named.2.2 hfol).mp rfl
  obtain ⟨v, hv, hxv⟩ := hW.owners x hx hx5
  have hmv : Dns.Name.Equiv m v := eqv_trans' (eqv_symm hxm) hxv
  have cycle : Dns.CnameLoopIn qn L.an := by
    rw [hLA]
    exact followedChain_loop hW.chain hv (eqv_symm hmv)
  have hb : Built MI s { rp with rcode := responder.write.SERVFAIL } L := hB.withHead rfl rfl rfl rfl rfl rfl
  have hncut : ¬ AtCut Zs qn m := fun h => hW.nocut v hv (atCut_congr h (eqv_symm hmv))
  refine walk_close MI hW L hb (fun x hx => by rw [hLA]; exact hx) ?_ (by rw [hLA]; exact hW.told)
    (by rw [hLA]; exact hW.targets) (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, cycle⟩)))) (fun _ => (hW.later hf).1)
    (fun h => by rw [hf] at h; cases h) (fun _ _ _ _ _ => dsAt_of_not hncut)
    (fun _ _ _ => ne_noerror (by show responder.write.SERVFAIL.val ≠ 0; rw [servfail_val]; decide))
  intro full hfa hfr hfaa zd hin
  exact nameRules_congr (eqv_symm hmv) (settled_rules (hW.hZ MI) (hW.settled v hv) zd (inz_congr hin hmv)
    (fun y hy => by rw [hfa, hLA]; exact hy) (Or.inr (Or.inr (Or.inr ⟨by rw [hfr]; show responder.write.SERVFAIL.val = _; rw [servfail_val]; rfl,
      by rw [hfa]; exact cycle⟩)))
    (by rw [hfaa]; exact (hW.later hf).1))

theorem done_outsideFirst (hlaw : DnsResponderArena.MemoryLawful MI)
    (hW : WalkInv MI config held Zs q qn V A m first s rp at_ len) (hf : first = true) {st : Slice U8}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (hzone : responder.store.Server.best_zone MI s st at_ rp.qclass = ok none) {s1 rp1}
    (hout : responder.resolve.Server.outside MI s rp at_ = ok (s1, rp1)) :
    WalkOut MI Zs q qn V [m] first s1 rp1 := by
  obtain ⟨hs1, st', bl, hst', -, hrp⟩ := DnsResponderLookupReferral.outside_eq MI s rp at_ hout
  rw [hs1]
  have hI1 : DnsResponderLookupNegative.AInv MI config held .Answer A s rp1 := by
    rw [hrp]
    cases bl
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact hW.ainv.head responder.write.REFUSED rp.aa rp.blocked
    · simp only [↓reduceIte]
      exact hW.ainv.head responder.write.NXDOMAIN rp.aa true
  obtain ⟨L, hR8⟩ := (hI1).rows; have hB := hR8.built; have hLA := hR8.an
  obtain ⟨rest, hx⟩ := drop_of_at (hW.named.2.2 st hst)
  have hnc := not_contained_none MI hlaw hW.ainv.good st at_ rp.qclass m rest hW.named.1 hx hzone
  have hncut := nc_bznone MI hlaw hW hst hzone
  refine walk_close MI hW L hB (fun x hx => by rw [hLA]; exact hx) ?_ (by rw [hLA]; exact hW.told)
    (by rw [hLA]; exact hW.targets) (Or.inl hf) (fun h => by rw [hf] at h; cases h) ?_
    (fun _ _ _ _ _ => dsAt_of_not hncut) (hW.loopOut MI hlaw (Or.inl hf) fun _ _ x hx _ => by rw [hLA] at hx; exact hx)
  · intro full _ _ _ zd hin
    exact absurd hin.2.2.1 (hnc zd (by rw [hW.zones]; exact hin.1) (by rw [hin.2.1, hW.qclass]))
  · intro _ ⟨zd, hzd, hzc, hc⟩
    exact absurd hc (hnc zd (by rw [hW.zones]; exact hzd) (by rw [hzc, hW.qclass]))

theorem done_outsideLater (hlaw : DnsResponderArena.MemoryLawful MI)
    (hW : WalkInv MI config held Zs q qn V A m first s rp at_ len) (hf : first = false)
    (hfol : responder.resolve.Server.followed MI s rp at_ = ok false) {st : Slice U8}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (hzone : responder.store.Server.best_zone MI s st at_ rp.qclass = ok none) :
    WalkOut MI Zs q qn V [m] first s rp := by
  obtain ⟨L, hR9⟩ := (hW.ainv).rows; have hB := hR9.built; have hLA := hR9.an
  obtain ⟨rest, hx⟩ := drop_of_at (hW.named.2.2 st hst)
  have hnc := not_contained_none MI hlaw hW.ainv.good st at_ rp.qclass m rest hW.named.1 hx hzone
  have hncut := nc_bznone MI hlaw hW hst hzone
  refine walk_close MI hW L hB (fun x hx => by rw [hLA]; exact hx) ?_ (by rw [hLA]; exact hW.told)
    (by rw [hLA]; exact hW.targets) (Or.inr (Or.inl hW.rcode)) (fun _ => (hW.later hf).1)
    (fun h => by rw [hf] at h; cases h) (fun _ _ _ _ _ => dsAt_of_not hncut)
    (hW.loopOut MI hlaw (Or.inr hfol) fun _ _ x hx _ => by rw [hLA] at hx; exact hx)
  intro full _ _ _ zd hin
  exact absurd hin.2.2.1 (hnc zd (by rw [hW.zones]; exact hin.1) (by rw [hin.2.1, hW.qclass]))

theorem done_referral (hlaw : DnsResponderArena.MemoryLawful MI)
    (hW : WalkInv MI config held Zs q qn V A m first s rp at_ len) {st : Slice U8} {best z cut : Usize} {b : Bool}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (hzone : responder.store.Server.best_zone MI s st at_ rp.qclass = ok (some best))
    (hz : responder.resolve.Server.ds_zone MI s best rp.qtype at_ = ok z)
    (ho : responder.store.Server.cut_of MI s z st at_ = ok (some cut))
    (hb : responder.resolve.Server.at_cut MI s cut at_ = ok b) (hnds : ¬ (rp.qtype = responder.store.DS ∧ b = true))
    {s1 rp1} (href : responder.resolve.Server.referral MI s rp z cut = ok (.Ok (), s1, rp1))
    (hnl : first = true ∨ responder.resolve.Server.followed MI s rp at_ = ok false) :
    WalkOut MI Zs q qn V [m] first s1 rp1 := by
  have hncut := nc_referral MI hlaw hW hst hzone hz ho hb hnds
  obtain ⟨hrc, haa, -, hI1⟩ := DnsResponderLookupNegative.referral_ainv MI hlaw hW.ainv (by simp [rank]) z cut href
  obtain ⟨L, hR10⟩ := (hI1 rfl).rows; have hB := hR10.built; have hLA := hR10.an
  obtain ⟨rest, hx⟩ := drop_of_at (hW.named.2.2 st hst)
  have hzb : z = best := by
    rcases ds_zone_cases MI s best rp.qtype at_ z hz with h | ⟨hqd, st', cut', ⟨hst', hc', ha'⟩⟩
    · exact h
    · rw [hst, ok.injEq] at hst'; subst hst'
      rw [ho, ok.injEq, Option.some.injEq] at hc'; subst hc'
      rw [hb, ok.injEq] at ha'; subst ha'
      exact absurd ⟨hqd, rfl⟩ hnds
  subst hzb
  have hnc := not_contained_cut MI hlaw hW.ainv.good st at_ rp.qclass m rest hW.named.1 hx hzone ho
  refine walk_close MI hW L hB (fun x hx => by rw [hLA]; exact hx) ?_ (by rw [hLA]; exact hW.told)
    (by rw [hLA]; exact hW.targets) (Or.inr (Or.inl hrc)) (fun hf => by rw [haa]; exact (hW.later hf).1) ?_
    (fun _ _ _ _ _ => dsAt_of_not hncut) (hW.loopOut MI hlaw hnl fun _ _ x hx _ => by rw [hLA] at hx; exact hx)
  · intro full _ _ _ zd hin
    exact absurd hin.2.2.1 (hnc zd (by rw [hW.zones]; exact hin.1) (by rw [hin.2.1, hW.qclass]))
  · intro _ ⟨zd, hzd, hzc, hc⟩
    exact absurd hc (hnc zd (by rw [hW.zones]; exact hzd) (by rw [hzc, hW.qclass]))

theorem done_ent (hlaw : DnsResponderArena.MemoryLawful MI)
    (hW : WalkInv MI config held Zs q qn V A m first s rp at_ len) {st : Slice U8} {best z : Usize}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (hzone : responder.store.Server.best_zone MI s st at_ rp.qclass = ok (some best))
    (hz : responder.resolve.Server.ds_zone MI s best rp.qtype at_ = ok z)
    (ho : responder.store.Server.cut_of MI s z st at_ = ok none)
    (hb2 : responder.store.Server.exists_at MI s z st at_ = ok false)
    (hb3 : responder.store.Server.name_exists MI s z st at_ = ok true) {s1 rp1}
    (hneg : responder.resolve.Server.negative MI s { rp with aa := first || rp.aa } z responder.write.NOERROR =
      ok (.Ok (), s1, rp1)) (hnl : first = true ∨ responder.resolve.Server.followed MI s rp at_ = ok false) :
    WalkOut MI Zs q qn V [m] first s1 rp1 := by
  have hncut := nc_cutnone MI hlaw hW hst hzone hz ho
  have hg := hW.ainv.good
  obtain ⟨rest, hx⟩ := drop_of_at (hW.named.2.2 st hst)
  obtain ⟨rfl, hzl, hzc, hcont⟩ := inzone MI hlaw hg hst at_ rp.qclass rp.qtype m rest hW.named.1 hx hzone hz ho
  have hzlen : z.val < s.zones_len.val := by
    rw [← DnsResponderStore.zoneRows_length MI (hg.toW MI none)]; exact hzl
  obtain ⟨-, hneg'⟩ := DnsResponderLookupNegative.negative_ainv MI hlaw (hW.head MI) (by simp [rank]) z hzlen
    responder.write.NOERROR hneg
  obtain ⟨hI1, hrc1, haa1, -⟩ := hneg' rfl
  obtain ⟨L, hR11⟩ := (hI1).rows; have hB := hR11.built; have hLA := hR11.an
  have hexn := exists_of MI hlaw hg z hzl st at_ m rest hW.named.1 hx hb3
  have hnorow := exists_at_false MI hlaw hg z st at_ m rest hW.named.1 hx hb2
  refine walk_close MI hW L hB (fun x hx => by rw [hLA]; exact hx) ?_ (by rw [hLA]; exact hW.told)
    (by rw [hLA]; exact hW.targets) (Or.inr (Or.inl hrc1)) (fun hf => by rw [haa1]; exact hW.aaT MI)
    (fun _ _ => by rw [haa1]; exact hW.aaT MI) (fun _ _ _ _ _ => dsAt_of_not hncut) (hW.loopOut MI hlaw hnl fun _ _ x hx _ => by rw [hLA] at hx; exact hx)
  intro full hfa hfr hfaa zd hin
  have e := inz_eq MI hg hW.zones z.val hzl (by rw [hzc, hW.qclass]) hcont hin
  subst e
  have hrow : ∀ c ∈ (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.2, ¬ Dns.Name.Equiv c.name m := by
    intro c hc hcn
    obtain ⟨j, hj, hjz, hjr⟩ := (DnsResponderStore.mem_zoneRRs MI s z.val c).mp hc
    exact hnorow j hj c hjr (UScalar.eq_of_val_eq hjz) hcn
  exact {
    exists_ne_nxdomain := fun _ _ => noerror_ne_nx full rp1.rcode hfr hrc1
    cname_copied := fun _ _ _ c hc _ hcn _ _ => absurd hcn (hrow c hc)
    noerror_selected := fun _ _ a ha _ han _ => absurd han (hrow a ha)
    beside_no_cname := fun _ ⟨_, a, ha, ⟨_, han, _⟩⟩ => absurd han (hrow a ha)
    dname_part := fun hne => absurd hexn hne
  }

theorem done_node (hlaw : DnsResponderArena.MemoryLawful MI) (hq : q.question = [qn])
    (hW : WalkInv MI config held Zs q qn V A m first s rp at_ len) {st : Slice U8} {best z : Usize}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (hzone : responder.store.Server.best_zone MI s st at_ rp.qclass = ok (some best))
    (hz : responder.resolve.Server.ds_zone MI s best rp.qtype at_ = ok z)
    (ho : responder.store.Server.cut_of MI s z st at_ = ok none)
    (hb2 : responder.store.Server.exists_at MI s z st at_ = ok true) {s' rp'}
    (hnode : responder.resolve.Server.node MI s { rp with aa := first || rp.aa } z at_ len = ok (.Ok .Done, s', rp'))
    (hnl : first = true ∨ responder.resolve.Server.followed MI s rp at_ = ok false) :
    WalkOut MI Zs q qn V [m] first s' rp' (DnsResponderLookupAbsent.isFirst rp.any) := by
  have hncut := nc_cutnone MI hlaw hW hst hzone hz ho
  have hg := hW.ainv.good
  obtain ⟨rest, hx⟩ := drop_of_at (hW.named.2.2 st hst)
  obtain ⟨rfl, hzl, hzc, hcont⟩ := inzone MI hlaw hg hst at_ rp.qclass rp.qtype m rest hW.named.1 hx hzone hz ho
  have hzlen : z.val < s.zones_len.val := by
    rw [← DnsResponderStore.zoneRows_length MI (hg.toW MI none)]; exact hzl
  obtain ⟨-, hdone⟩ := node_ainv MI hlaw (hW.head MI) z at_ len hzlen m hW.named.1 hW.named.2.2 hnode
  have hNd362 := hdone rfl
  have hcn := hNd362.why
  obtain ⟨wanted362, Bs, ph, hans, hNd362c⟩ := hNd362.sel
  have hI1 := hNd362c.inv
  have hsel := hNd362c.sel
  have hselin := hNd362c.selIn
  have haa1 := hNd362c.aa
  have hrc1 := hNd362c.rcode
  obtain ⟨L, hR12⟩ := (hI1).rows; have hB := hR12.built; have hLA := hR12.an
  have hrc1' : rp'.rcode = responder.write.NOERROR := by
    rcases hrc1 with h | h
    · rw [h]; exact hW.rcode
    · exact h
  obtain ⟨j0, hj0, y0, hy0, hz0, hym0⟩ := exists_at_true MI hlaw hg z st at_ m rest hW.named.1 hx hb2
  have hexn := exists_of_row MI hg z.val hzl j0 hj0 y0 hy0 (by rw [hz0]) (below_of_eqv hym0)
  have hf := DnsResponderLookupNegative.zone_rr_facts MI hg z.val hzl
  have hBs : ∀ x ∈ Bs, x ∈ (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.2 ∧ Dns.Name.Equiv x.name m ∧
      ∃ r ∈ recordRows MI s, rrOf (octetsOf MI s) r = some x ∧ Dns.QuestionSelectsType rp.qtype.val r.kind.val := by
    intro x hx
    obtain ⟨r, hsr⟩ := hsel x hx
    have hr := hsr.mem; have hrr := hsr.rr; have hrz := hsr.zone_eq
    have hrs := hans.sel_imp hsr.selects; have hxm := hsr.name_equiv
    exact ⟨(mem_rows MI).mpr ⟨r, hr, by rw [hrz], hrr⟩, hxm, r, ⟨hr, hrr, hrs⟩⟩
  have hkeep : qn.qtype.val ≠ Dns.RRType.cname → qn.qtype.val ≠ Dns.RRType.any →
      ∀ x ∈ L.an, x.type.val = Dns.RRType.cname → x ∈ A := by
    intro h5 h255 x hx hx5
    rw [hLA] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hx
    · obtain ⟨_, _, r, -, hrr, hrs⟩ := hBs x hx
      exact absurd hrs fun hs => not_selects_cname (by rw [hW.qtype]; exact h5) (by rw [hW.qtype]; exact h255)
        (by rw [← type_val hrr]; exact hx5) hs
  refine walk_close MI hW L hB (fun x hx => by rw [hLA]; exact List.mem_append_left _ hx) ?_ ?_ ?_
    (Or.inr (Or.inl hrc1')) (fun hf => by rw [haa1]; exact hW.aaT MI) (fun _ _ => by rw [haa1]; exact hW.aaT MI)
    (fun _ _ _ _ _ => dsAt_of_not hncut) (hW.loopOut MI hlaw hnl hkeep)
  · intro full hfa hfr hfaa zd hin
    have e := inz_eq MI hg hW.zones z.val hzl (by rw [hzc, hW.qclass]) hcont hin
    subst e
    refine {
      exists_ne_nxdomain := fun _ _ => noerror_ne_nx full rp'.rcode hfr hrc1'
      cname_copied := fun _ h5 h255 c hc hcl hcm ht hnb => ?_
      noerror_selected := fun _ _ => ?_
      beside_no_cname := fun _ hB x hx hxc hxm => ?_
      dname_part := fun hne => absurd hexn hne
    }
    · exfalso
      rcases hcn with h | h | h | h
      · exact h5 (by rw [← hW.qtype]; show rp.qtype.val = _; rw [show rp.qtype = responder.store.CNAME from h, CNAME_val]; rfl)
      · exact h255 (by rw [← hW.qtype]; show rp.qtype.val = _; rw [show rp.qtype = responder.resolve.ANY from h,
          DnsResponderLookupNegative.ANY_val]; rfl)
      · obtain ⟨r, hr, hrz, hrr⟩ := (mem_rows MI).mp hc
        exact h ⟨r, hr, c, ⟨hrr, UScalar.eq_of_val_eq hrz, kind_of_type hrr (by rw [ht, CNAME_val]; rfl), hcm⟩⟩
      · exact hnb (by rw [← hW.qtype]; exact (besideAt_iff MI hg z hzl rp.qtype m).mp h)
    · by_cases hmin : (DnsResponderLookupAbsent.isFirst rp.any) && qn.qtype.val == Dns.RRType.any
      · simp only [hmin, ↓reduceIte]
        simp only [Bool.and_eq_true, beq_iff_eq] at hmin
        obtain ⟨hfirst0, hany⟩ := hmin
        have hfirst : rp.any = .First := by cases ha : rp.any <;> simp [DnsResponderLookupAbsent.isFirst, ha] at hfirst0 ⊢
        have hqany : rp.qtype = responder.resolve.ANY :=
          (kind_eq_iff _ _).mpr (by rw [hW.qtype, hany, DnsResponderLookupNegative.ANY_val]; rfl)
        rintro ⟨a0, ha0, -, ha0n, -⟩
        obtain ⟨r0, hr0, hr0z, hr0r⟩ := (mem_rows MI).mp ha0
        rcases hans.2 hfirst hqany with ⟨-, hempty⟩ | ⟨rw0, hrw0, yw, hyw, hrwz, hywn, hrwk⟩
        · exact (hempty r0 hr0 a0 hr0r (UScalar.eq_of_val_eq hr0z) ha0n).elim
        · have hywM : yw ∈ (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.2 :=
            (mem_rows MI).mpr ⟨rw0, hrw0, by rw [hrwz], hyw⟩
          refine ⟨wanted362.val,
            ⟨yw, hywM, (hf yw hywM).1, hywn, by rw [type_val hyw, hrwk]⟩,
            fun a ha hal han hat => ?_⟩
          obtain ⟨r, hr, hrz, hrr⟩ := (mem_rows MI).mp ha
          obtain ⟨x, hx, hxs⟩ := hselin r hr a hrr (UScalar.eq_of_val_eq hrz)
            (Or.inl (by rw [← type_val hrr, hat])) han
          exact ⟨x, by rw [hfa, hLA]; exact hx, hxs⟩
      · simp only [hmin, Bool.false_eq_true, ↓reduceIte]
        have hkeepw : rp.any = .All ∨ rp.qtype ≠ responder.resolve.ANY := by
          cases hany : rp.any with
          | All => exact Or.inl rfl
          | First =>
            right
            intro hq
            apply hmin
            simp only [hany, DnsResponderLookupAbsent.isFirst, Bool.true_and, beq_iff_eq]
            rw [← hW.qtype, hq, DnsResponderLookupNegative.ANY_val]; rfl
        have hwq : wanted362 = rp.qtype := hans.1 hkeepw
        intro a ha hal han hs
        obtain ⟨r, hr, hrz, hrr⟩ := (mem_rows MI).mp ha
        obtain ⟨x, hx, hxs⟩ := hselin r hr a hrr (UScalar.eq_of_val_eq hrz)
          (by rw [hwq]; show Dns.QuestionSelectsType rp.qtype.val r.kind.val; rw [hW.qtype, ← type_val hrr]; exact hs) han
        exact ⟨x, by rw [hfa, hLA]; exact hx, hxs⟩
    · -- RFC 1034 4.3.2 step 3a "Otherwise": the QTYPE RRset beside the CNAME, no CNAME
      rw [hfa, hLA] at hx
      rcases List.mem_append.mp hx with hx | hx
      · exact fun h5 => hW.fresh MI hlaw hnl x hx h5 hxm
      · obtain ⟨_, _, r, -, hrr, hrs⟩ := hBs x hx
        intro h5
        have hq : Dns.BesideCnameType rp.qtype.val := by rw [hW.qtype]; exact hB.1
        have e := DnsResponderLookupNegative.beside_selects hq hrs
        rw [← type_val hrr] at e
        rw [e] at h5
        exact (DnsResponderLookupNegative.beside_ne hq).1 h5
  · rw [hLA]
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact (hW.told x hx).mono fun _ => List.mem_append_left _
    · obtain ⟨hxm, hxn, r, -, hrr, hrs⟩ := hBs x hx
      exact hW.toldHere MI hq hzl hzc hcont hncut (fun _ => List.mem_append_left _)
        (.own hxm hxn (Or.inl (by rw [← hW.qtype, type_val hrr]; exact hrs)))
  · rw [hLA]
    intro h5 h255 x hx hxc hx5 t ht
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨v, hv, hvt⟩ := hW.targets h5 h255 x hx hxc hx5 t ht
      exact ⟨v, hv, hvt⟩
    · obtain ⟨_, _, r, -, hrr, hrs⟩ := hBs x hx
      exact absurd hrs fun hs => not_selects_cname (by rw [hW.qtype]; exact h5) (by rw [hW.qtype]; exact h255)
        (by rw [← type_val hrr]; exact hx5) hs

theorem done_dsNode (hlaw : DnsResponderArena.MemoryLawful MI) (hq : q.question = [qn])
    (hW : WalkInv MI config held Zs q qn V A m first s rp at_ len) {st : Slice U8} {best z cut : Usize}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (hzone : responder.store.Server.best_zone MI s st at_ rp.qclass = ok (some best))
    (hz : responder.resolve.Server.ds_zone MI s best rp.qtype at_ = ok z)
    (ho : responder.store.Server.cut_of MI s z st at_ = ok (some cut))
    (hb : responder.resolve.Server.at_cut MI s cut at_ = ok true) (hqd : rp.qtype = responder.store.DS) {s' rp'}
    (hnode : responder.resolve.Server.node MI s { rp with aa := first || rp.aa } z at_ len = ok (.Ok .Done, s', rp'))
    (hnl : first = true ∨ responder.resolve.Server.followed MI s rp at_ = ok false) :
    WalkOut MI Zs q qn V [m] first s' rp' := by
  have hg := hW.ainv.good
  obtain ⟨rest, hx⟩ := drop_of_at (hW.named.2.2 st hst)
  obtain ⟨hzl, hzcls, hex⟩ := dsnode_exempt MI hlaw hg q qn hq hst at_ rp.qclass rp.qtype hW.qclass hW.qtype m rest
    hW.named.1 hx hzone hz ho hb hqd
  have hzlen : z.val < s.zones_len.val := by
    rw [← DnsResponderStore.zoneRows_length MI (hg.toW MI none)]; exact hzl
  obtain ⟨-, hdone⟩ := node_ainv MI hlaw (hW.head MI) z at_ len hzlen m hW.named.1 hW.named.2.2 hnode
  have hNd466 := hdone rfl
  obtain ⟨wanted466, Bs, ph, hans466, hNd466c⟩ := hNd466.sel
  have hNd466w : wanted466 = rp.qtype :=
    hans466.1 (Or.inr fun hq => by
      have := congrArg UScalar.val (hqd.symm.trans hq)
      rw [DS_val, DnsResponderLookupNegative.ANY_val] at this; omega)
  rw [hNd466w] at hNd466c
  have hI1 := hNd466c.inv
  have hsel := hNd466c.sel
  have hselin := hNd466c.selIn
  have haa1 := hNd466c.aa
  have hrc1 := hNd466c.rcode
  obtain ⟨L, hR13⟩ := (hI1).rows; have hB := hR13.built; have hLA := hR13.an
  have hrc1' : rp'.rcode = responder.write.NOERROR := by
    rcases hrc1 with h | h
    · rw [h]; exact hW.rcode
    · exact h
  have hf := DnsResponderLookupNegative.zone_rr_facts MI hg z.val hzl
  have hkeep : qn.qtype.val ≠ Dns.RRType.cname → qn.qtype.val ≠ Dns.RRType.any →
      ∀ x ∈ L.an, x.type.val = Dns.RRType.cname → x ∈ A := by
    intro h5 h255 x hx hx5
    rw [hLA] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hx
    · obtain ⟨r, hsr⟩ := hsel x hx
      have hrr := hsr.rr; have hrs := hsr.selects
      exact absurd hrs fun hs => not_selects_cname (by rw [hW.qtype]; exact h5) (by rw [hW.qtype]; exact h255)
        (by rw [← type_val hrr]; exact hx5) hs
  refine walk_close MI hW L hB (fun x hx => by rw [hLA]; exact List.mem_append_left _ hx) ?_ ?_ ?_
    (Or.inr (Or.inl hrc1')) (fun hf => by rw [haa1]; exact hW.aaT MI) (fun _ _ => by rw [haa1]; exact hW.aaT MI) ?_
    (hW.loopOut MI hlaw hnl hkeep)
  · intro full _ _ _ zd hin
    have := hex zd (by rw [hW.zones]; exact hin.1) hin.2.1 hin.2.2.1
    obtain ⟨-, -, -, hin4⟩ := hin
    exact absurd ⟨by rw [← hW.zones]; exact this.1, this.2⟩ hin4
  · rw [hLA]
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact (hW.told x hx).mono fun _ => List.mem_append_left _
    · obtain ⟨r, hsr⟩ := hsel x hx
      have hr := hsr.mem; have hrr := hsr.rr; have hrz := hsr.zone_eq
      have hrs := hsr.selects; have hxm := hsr.name_equiv
      have hxm' : x ∈ (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.2 := (mem_rows MI).mpr ⟨r, hr, by rw [hrz], hrr⟩
      refine ⟨fun zd hzd hzc' hcx hnpd _ => ?_, m, answerName_mono (hW.here MI) fun _ => List.mem_append_left _, _,
        hW.speaksDs MI hlaw hst ho hb hqd hzl hzcls, .own hxm' hxm (Or.inl (by rw [← hW.qtype, type_val hrr]; exact hrs))⟩
      exfalso
      have := hex zd (by rw [hW.zones]; exact hzd) (hzc'.trans ((hf x hxm').1.trans hzcls))
        (DnsResponderLookupNegative.contains_congr hxm hcx)
      exact hnpd ⟨by rw [← hW.zones]; exact this.1, eqv_trans' hxm this.2⟩
  · rw [hLA]
    intro h5 h255 x hx hxc hx5 t ht
    rcases List.mem_append.mp hx with hx | hx
    · exact hW.targets h5 h255 x hx hxc hx5 t ht
    · obtain ⟨r, hsr⟩ := hsel x hx
      have hrr := hsr.rr; have hrs := hsr.selects
      exact absurd hrs fun hs => not_selects_cname (by rw [hW.qtype]; exact h5) (by rw [hW.qtype]; exact h255)
        (by rw [← type_val hrr]; exact hx5) hs
  · -- RFC 4035 3.1.4.1: the DS RRset of the zone above the cut, or its NODATA
    intro full hfa hfn hfr hfaa h43 zd hzd hzc c hc hmc
    obtain ⟨-, -, hz'⟩ := atcut_of MI hlaw hW hst h43 hzd hzc hc hmc
    obtain ⟨⟨hzl', hzd'⟩, -⟩ := hz' best z hzone hz
    subst hzd'
    refine ⟨by rw [hfr, hrc1', noerror_val]; rfl, fun _ => by rw [hfaa, haa1]; exact hW.aaT MI, ?_, ?_⟩
    · intro a ha _ ha43 hac
      obtain ⟨r, hr, hrz, hrr⟩ := (mem_rows MI).mp ha
      obtain ⟨x, hx, hxs⟩ := hselin r hr a hrr (UScalar.eq_of_val_eq hrz)
        (by show Dns.QuestionSelectsType rp.qtype.val r.kind.val
            rw [hqd, DS_val, ← type_val hrr, ha43]
            exact Or.inl rfl)
        (eqv_trans' hac (eqv_symm hmc))
      exact ⟨x, by rw [hfa, hLA]; exact hx, hxs⟩
    · intro hnone s0 hs0 hs0t _ hs0n
      have hno : ∀ j (hj : j < (recordRows MI s).length) y,
          rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y → ((recordRows MI s)[j]'hj).zone = z →
          y.type.val = 43 → ¬ Dns.Name.Equiv y.name m := by
        intro j hj y hy hjz hy43 hym
        have hyM : y ∈ (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.2 :=
          (mem_rows MI).mpr ⟨_, List.getElem_mem hj, by rw [hjz], hy⟩
        exact hnone ⟨y, hyM, (hf y hyM).1, ⟨hy43, eqv_trans' hym hmc⟩⟩
      have hneg := node_nodata MI hlaw hg (rp := { rp with aa := first || rp.aa }) z at_ len m hW.named.1 hW.named.2.2 hqd
        hno hnode
      obtain ⟨_hns⟩ := DnsResponderLookupAbsent.negative_soa MI hlaw (hW.head MI) (by simp [rank]) z hzlen
          responder.write.NOERROR hneg
      have hzl2 := _hns.hzl; have hsl := _hns.hsl; let y := _hns.rr; let mn := _hns.mname; let rn := _hns.rname
      let ser := _hns.serial; let rf := _hns.refresh; let rt := _hns.retry; let ex := _hns.expire; let mi := _hns.minimum
      let L0 := _hns.before; let L' := _hns.after; let sent := _hns.sent
      have hyrr := _hns.rr_eq; have hyz := _hns.zone_eq; have hyt := _hns.type_soa; have hyr := _hns.rdata_soa
      have hB' := _hns.built_after; have hns := _hns.ns_after; have hsent := _hns.sent_eq; have httl := _hns.sent_ttl
      have e := DnsResponderLookupNegative.built_unique hB' hB
      subst e
      have hyM : y ∈ (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl2)).2.2 :=
        (mem_rows MI).mpr ⟨_, List.getElem_mem hsl, by rw [hyz], hyrr⟩
      have hyn : Dns.Name.Equiv y.name (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl2)).1.origin := by
        rw [DnsResponderLookupAbsent.soa_name MI hg z.val hzl2 hsl hyrr]; exact eqv_refl _
      match DnsResponderLookupAbsent.soa_sent MI hg z.val hzl2 hyM hyt hyn hyr hsent httl s0 hs0 hs0t hs0n with
      | .mk (rdata := hsr) (same := hss) (ttl := hst') =>
        exact (DnsResponderSpec.soaSent_iff ..).mp (.mk hsr ⟨sent, by rw [hfn, hns]; simp [sent], hss, hst'⟩)

end Done


end DnsResponderLookupChain
