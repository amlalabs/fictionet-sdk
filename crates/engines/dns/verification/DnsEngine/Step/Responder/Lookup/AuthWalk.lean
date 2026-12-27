import DnsEngine.Lemmas.Responder.Lookup.Auth
import DnsEngine.Lemmas.Responder.MessageFields
import DnsEngine.Lemmas.Responder.Lookup.AbsentDoneBase

/-! # The required authority of a complete answer (RFC 2308 3, RFC 1034 4.3.2 step 3b)

`Dns.AuthorityRequired` for every authority RR of a complete answer: the
authority section is only the SOA of a negative answer or the NS RRs of a
referral, of the question's class, and with NOERROR the answer is not a
terminal one (`Dns.TerminalAnswer`).

* `Kinds`: what each answer RR is before the last name: a CNAME, an RR at
  the owner of a CNAME of the answer (a wildcard's copies, RFC 4592 3.3.1),
  or a DNAME of a served zone that contains its owner (RFC 6672 3.2).
* `kinds_next`: a step that goes on to the next name keeps `Kinds`.
* `auth_done`: at the last name, a non-empty authority section is of the
  question's class, with NXDOMAIN and SOA RRs only, or NOERROR and no DNAME
  of a served zone the QTYPE selects owned by that name (`End`).
* `not_terminal`: from these, with NOERROR the answer is not terminal: each
  answer RR the QTYPE selects is beside a CNAME of the answer, or a DNAME
  whose owner the walk passed by its CNAME or never reached.
* `done_auth`: `DoneGroups.auth`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupFrame DnsResponderLookupBuilt DnsResponderFinish
open DnsResponderLookupChain (WalkInv)
open DnsResponderEchoed (echoReply)
open DnsResponderLookup (staged0)

namespace DnsResponderLookupAuthWalk


variable {M Z R B O S X : Type}

/-! ## What the answer holds -/

/-- Every RR of `A` is a CNAME, an RR at the owner of a CNAME of `A` in its
class, or a DNAME of a served zone of the question's class that contains
its owner. -/
def Kinds (Zs : List (Dns.Zone × Fin (2 ^ 16) × List Dns.RR)) (qn : Dns.Question) (A : List Dns.RR) : Prop :=
  ∀ x ∈ A, x.type.val = Dns.RRType.cname ∨
    (∃ c ∈ A, c.type.val = Dns.RRType.cname ∧ c.rclass = x.rclass ∧ Dns.Name.Equiv c.name x.name) ∨
    (x.type.val = 39 ∧ ∃ zd ∈ Zs, zd.2.1 = qn.qclass ∧ x ∈ zd.2.2 ∧ zd.1.Contains x.name)

theorem kinds_append {Zs : List (Dns.Zone × Fin (2 ^ 16) × List Dns.RR)} {qn : Dns.Question}
    {A B : List Dns.RR} (hA : Kinds Zs qn A)
    (hB : ∀ x ∈ B, x.type.val = Dns.RRType.cname ∨
      (∃ c ∈ A ++ B, c.type.val = Dns.RRType.cname ∧ c.rclass = x.rclass ∧ Dns.Name.Equiv c.name x.name) ∨
      (x.type.val = 39 ∧ ∃ zd ∈ Zs, zd.2.1 = qn.qclass ∧ x ∈ zd.2.2 ∧ zd.1.Contains x.name)) :
    Kinds Zs qn (A ++ B) := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · rcases hA x hx with h | ⟨c, hc, h1, ⟨h2, h3⟩⟩ | h
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨c, List.mem_append_left _ hc, h1, ⟨h2, h3⟩⟩)
    · exact Or.inr (Or.inr h)
  · exact hB x hx

/-- What the last name `m` leaves for a DNAME query: no DNAME of a served
zone of the class containing `m` is owned by `m`. -/
def End (Zs : List (Dns.Zone × Fin (2 ^ 16) × List Dns.RR)) (qn : Dns.Question) (m : Dns.Name) : Prop :=
  qn.qtype.val = 39 → ∀ zd ∈ Zs, zd.2.1 = qn.qclass → zd.1.Contains m →
    ∀ a ∈ zd.2.2, a.type.val = 39 → ¬ Dns.Name.Equiv a.name m

/-- A non-empty authority section at the last name `m`: of the question's
class; NXDOMAIN with SOA RRs only, or NOERROR with `End`. -/
def AuthEnd (Zs : List (Dns.Zone × Fin (2 ^ 16) × List Dns.RR)) (qn : Dns.Question) (m : Dns.Name)
    (rp' : responder.write.Reply) (L : Secs) : Prop :=
  (∀ x ∈ L.ns, x.rclass = qn.qclass) ∧
  ((rp'.rcode = responder.write.NXDOMAIN ∧ ∀ x ∈ L.ns, x.type.val = Dns.RRType.soa) ∨
    (rp'.rcode = responder.write.NOERROR ∧ End Zs qn m))

/-! ## Not a terminal answer -/

section Terminal

variable (MI : responder.Memory M Z R B O S X)

variable {config : responder.Config} {held : List Dns.RR} {Zs : List (Dns.Zone × Fin (2 ^ 16) × List Dns.RR)}
  {q : Dns.Message} {qn : Dns.Question} {V : List Dns.Name} {A : List Dns.RR} {m : Dns.Name} {first : Bool}
  {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {at_ len : Usize}

/-- QTYPE selects DNAME only as DNAME or ANY. -/
theorem selects_dname {qt : Nat} (h : Dns.QuestionSelectsType qt 39) : qt = 39 ∨ qt = 255 := by
  simp only [Dns.QuestionSelectsType, Dns.RRType.any, Dns.RRType.mailb, Dns.RRType.mb, Dns.RRType.mg,
    Dns.RRType.mr, Dns.RRType.maila, Dns.RRType.md, Dns.RRType.mf] at h
  omega

/-- RFC 1034 4.3.2 step 3a, RFC 4035 2.5: at the last name of the walk, with
the answer `A` it started from (`Kinds`, empty at the first name) and `End`,
no RR of `A` ends the answer: a CNAME is not what a QTYPE other than CNAME
and ANY selects (and those QTYPEs stop at the first name), an RR beside a
CNAME of the answer does not count, and a DNAME's owner, if reached, was
passed by its CNAME or is the last name, where `End` excludes it. -/
theorem not_terminal (hW : WalkInv MI config held Zs q qn V A m first s rp at_ len) (hq : q.question = [qn])
    (hK : Kinds Zs qn A) (hA0 : first = true → A = []) (hE : End Zs qn m) (full : Dns.Message)
    (hfa : full.answer = A) : ¬ Dns.TerminalAnswer q full qn.qclass := by
  intro ht
  obtain ⟨r, hr, hrc, _hr34⟩ := ht qn (by rw [hq]; exact List.mem_singleton_self _) (Or.inl rfl)
  obtain ⟨han, hsel, hx⟩ := _hr34
  rw [hfa] at hr hx
  have hCA : ¬ (qn.qtype.val = Dns.RRType.cname ∨ qn.qtype.val = Dns.RRType.any) := by
    intro h
    cases hf : first
    · obtain ⟨h5, h255⟩ := hW.later_qtype hf
      rcases h with h | h
      · exact h5 h
      · exact h255 h
    · rw [hA0 hf] at hr; cases hr
  have hnc : ¬ r.type.val = Dns.RRType.cname := fun h5 =>
    hCA (by
      by_contra hn
      exact DnsResponderLookupChain.not_selects_cname (fun e => hn (Or.inl e)) (fun e => hn (Or.inr e)) h5 hsel)
  have hnoC := hx.resolve_left hnc
  rcases hK r hr with h5 | ⟨c, hc, hc5, ⟨hcc, hcn⟩⟩ | ⟨h39, zd, hzd, ⟨hzc, hrz, hcont⟩⟩
  · exact hnc h5
  · exact hnoC ⟨c, hc, hcc.trans hrc, ⟨hc5, hcn⟩⟩
  · have hq39 : qn.qtype.val = 39 := by
      have hs := hsel
      rw [h39] at hs
      rcases selects_dname hs with h | h
      · exact h
      · exact absurd (Or.inr h) hCA
    have hZ := hW.hZ MI zd hzd r hrz
    obtain ⟨v, hv, hvr⟩ := DnsResponderLookupChain.answerName_visited (full := full) (V := V ++ [m])
      (hW.qname_in MI) (by rw [hfa]; exact hW.targets) han
    rcases List.mem_append.mp hv with hv | hv
    · have hin : DnsResponderLookupChain.InZ Zs q qn zd v := by
        refine ⟨hzd, hzc, DnsResponderLookupNegative.contains_congr (eqv_symm hvr) hcont, ?_⟩
        rintro ⟨⟨⟨qn', hqn', h43, -⟩, -⟩, -⟩
        rw [hq, List.mem_singleton] at hqn'
        subst hqn'
        omega
      cases hW.settled v hv zd hin with
      | aliased ha =>
        obtain ⟨c, hcr⟩ := ha.cname
        obtain ⟨x, hx, hxs⟩ := ha.copied c hcr.mem hcr.rclass hcr.owner hcr.type
        have hxf := DnsResponderStore.sameRRSet_iff.mp hxs.1
        exact hnoC ⟨x, hx, hxf.rclass.trans (hcr.rclass.trans hzc),
          ⟨by rw [hxf.type]; exact hcr.type, eqv_trans hxf.owner (eqv_trans hcr.owner hvr)⟩⟩
      | absent hne _ =>
        exact hne (DnsResponderSpec.nameExists_iff.mpr ⟨r,
          { mem := hrz, rclass := hZ.1, in_zone := hZ.2,
            below := DnsResponderLookupChain.below_of_eqv (eqv_symm hvr) }⟩)
    · rw [List.mem_singleton] at hv
      subst hv
      exact hE hq39 zd hzd hzc (DnsResponderLookupNegative.contains_congr (eqv_symm hvr) hcont) r hrz h39
        (eqv_symm hvr)

end Terminal

/-! ## The steps of the walk -/

section Steps

variable (MI : responder.Memory M Z R B O S X)

variable {config : responder.Config} {held : List Dns.RR} {Zs : List (Dns.Zone × Fin (2 ^ 16) × List Dns.RR)}
  {q : Dns.Message} {qn : Dns.Question} {V : List Dns.Name} {A : List Dns.RR} {m : Dns.Name} {first : Bool}
  {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {at_ len : Usize}

/-- A reply in the answer phase has nothing in its authority section. -/
theorem ns_nil {A : List Dns.RR} {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    (hI : DnsResponderLookupNegative.AInv MI config held .Answer A s rp) {L : Secs} (hb : Built MI s rp L) :
    L.ns = [] := by
  have _hs32 := hI; obtain ⟨L0, hR22⟩ := _hs32.rows; have hb0 := hR22.built; have ho := hR22.isOpen
  rw [← DnsResponderLookupNegative.built_unique hb0 hb]
  exact ho.1

/-- Two answer-phase invariants of one reply hold for one answer section. -/
theorem ainv_unique {A A' : List Dns.RR} {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    {ph ph' : responder.resolve.Part} (h : DnsResponderLookupNegative.AInv MI config held ph A s rp)
    (h' : DnsResponderLookupNegative.AInv MI config held ph' A' s rp) : A = A' := by
  have _hs30 := h; obtain ⟨L, hR23⟩ := _hs30.rows; have hb := hR23.built; have hA := hR23.an
  have _hs28 := h'; obtain ⟨L', hR414⟩ := _hs28.rows; have hb' := hR414.built; have hA' := hR414.an
  rw [← hA, ← hA', DnsResponderLookupNegative.built_unique hb hb']

/-- The RR of a row of zone `z` is one of the zone's RRs, of its class. -/
theorem row_zone {s : responder.Server M Z R B O S X} (hg : StoreGood MI config s) (z : Usize)
    (hzl : z.val < (zoneRows MI s).length) {j : Nat} (hj : j < (recordRows MI s).length)
    (hjz : ((recordRows MI s)[j]'hj).zone = z) {y : Dns.RR} (hy : rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y) :
    y ∈ (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.2 ∧
      y.rclass = (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.1 := by
  have hym : y ∈ (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.2 :=
    (DnsResponderStore.mem_zoneRRs MI s z.val y).mpr ⟨j, hj, by rw [hjz], hy⟩
  exact ⟨hym, (DnsResponderLookupNegative.zone_rr_facts MI hg z.val hzl y hym).1⟩

/-- No row of zone `z` (served, of the question's class, containing `m`)
owned by `m` is a DNAME the QTYPE selects: `End` at `m` for every served
zone. -/
theorem end_of_rows (hW : WalkInv MI config held Zs q qn V A m first s rp at_ len) (z : Usize)
    (hzl : z.val < (zoneRows MI s).length)
    (hzc : (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.1.val = qn.qclass.val)
    (hcont : (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).1.Contains m)
    (hno : qn.qtype.val = 39 → ∀ j (hj : j < (recordRows MI s).length) y,
      rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y → ((recordRows MI s)[j]'hj).zone = z →
      y.type.val = 39 → ¬ Dns.Name.Equiv y.name m) :
    End Zs qn m := by
  intro hq39 zd hzd hzdc hcm a ha h39 hae
  have hg := hW.ainv.good
  have e := DnsResponderLookupChain.zone_unique MI hg (by rw [hW.zones]; exact hzd) z.val hzl
    (Fin.ext (by rw [hzdc]; exact hzc.symm)) hcm hcont
  subst e
  obtain ⟨j, hj, hjz, hjr⟩ := (DnsResponderStore.mem_zoneRRs MI s z.val a).mp ha
  exact hno hq39 j hj a hjr (UScalar.eq_of_val_eq hjz) h39 hae

/-- What `negative` of zone `z` with RCODE `rc` leaves, called on a server
that is `s` but for its stage and sections: one RR in the authority
section, the zone's SOA. -/
theorem negCall_ns {s : responder.Server M Z R B O S X} {z : Usize} {rc : U16}
    {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (hlaw : DnsResponderArena.MemoryLawful MI)
    (hc : DnsResponderLookupAbsentDone.NegCall MI config held s z rc s' rp') (hzl : z.val < (zoneRows MI s).length)
    (L : Secs) (hb : Built MI s' rp' L) :
    rp'.rcode = rc ∧ ∀ x ∈ L.ns, x.type.val = Dns.RRType.soa ∧
      x.rclass = (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.1 := by
  obtain ⟨w, hw⟩ := hc
  have hk := hw.keeps; have hI := hw.inv; have h := hw.run
  generalize w.s0 = s0 at hk hI h; generalize w.rp0 = rp0 at hI h
  have hgw := hI.good.toW MI none
  have hzl0 : z.val < (zoneRows MI s0).length := by obtain ⟨t, t2, hkeep26⟩ := hk
                                                    obtain rfl := hkeep26.eq; exact hzl
  have hz : z.val < s0.zones_len.val := by rw [← DnsResponderStore.zoneRows_length MI hgw]; exact hzl0
  obtain ⟨_hns⟩ := DnsResponderLookupAbsent.negative_soa MI hlaw hI (by simp [rank]) z hz rc h
  have hzl' := _hns.hzl; have hsl := _hns.hsl; let y := _hns.rr
  let L0 := _hns.before; let L1 := _hns.after; let sent := _hns.sent
  have hy := _hns.rr_eq; have hyz := _hns.zone_eq; have hyt := _hns.type_soa
  have hB0 := _hns.built_before; have hB1 := _hns.built_after; have hns := _hns.ns_after
  have hsy := _hns.sent_eq; have hrc := _hns.rcode_eq
  have e := DnsResponderLookupNegative.built_unique hB1 hb
  subst e
  have hn0 := ns_nil MI hI hB0
  obtain ⟨hym, hyc⟩ := row_zone MI hI.good z hzl' hsl hyz hy
  refine ⟨hrc, fun x hx => ?_⟩
  rw [hns, hn0, List.nil_append, List.mem_singleton] at hx
  subst hx
  obtain ⟨t, t2, hkeep25⟩ := hk; obtain rfl := hkeep25.eq
  rw [hsy]
  exact ⟨hyt, hyc⟩

/-- `negative` completing the answer at `m`, for zone `z` of the question's
class with RCODE `rc`: `AuthEnd` given `End` when `rc` is NOERROR. -/
theorem authEnd_neg (hlaw : DnsResponderArena.MemoryLawful MI)
    (_hW : WalkInv MI config held Zs q qn V A m first s rp at_ len) {z : Usize} {rc : U16}
    (hzl : z.val < (zoneRows MI s).length)
    (hzc : (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.1 = qn.qclass)
    {s' rp'} (hc : DnsResponderLookupAbsentDone.NegCall MI config held s z rc s' rp')
    (hrc : rc = responder.write.NXDOMAIN ∨ (rc = responder.write.NOERROR ∧ End Zs qn m)) :
    ∀ L, Built MI s' rp' L → AuthEnd Zs qn m rp' L := by
  intro L hb
  obtain ⟨hr, hns⟩ := negCall_ns MI hlaw hc hzl L hb
  refine ⟨fun x hx => (hns x hx).2.trans hzc, ?_⟩
  rcases hrc with h | ⟨h, hE⟩
  · exact Or.inl ⟨hr.trans h, fun x hx => (hns x hx).1⟩
  · exact Or.inr ⟨hr.trans h, hE⟩

theorem negCall_of {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {A : List Dns.RR} {z : Usize}
    {rc : U16} {s' rp'} (hI : DnsResponderLookupNegative.AInv MI config held .Answer A s rp)
    (h : responder.resolve.Server.negative MI s rp z rc = ok (.Ok (), s', rp')) :
    DnsResponderLookupAbsentDone.NegCall MI config held s z rc s' rp' :=
  DnsResponderLookupAbsentDone.NegCall.of (Keeps.refl MI 0 s) hI h

/-- `node` completing the answer at `m` in zone `z` of the question's
class: with a row at `m` the QTYPE selects, nothing in the authority section
(`node_sel`); otherwise NODATA from `negative` (`node_soa`), with `End` from
`hE`. -/
theorem auth_node (hlaw : DnsResponderArena.MemoryLawful MI)
    (hW : WalkInv MI config held Zs q qn V A m first s rp at_ len) {z : Usize}
    (hzl : z.val < (zoneRows MI s).length)
    (hzc : (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.1 = qn.qclass)
    (hE : ¬ DnsResponderLookupAuth.SelFrom MI s z rp.qtype m 0 → End Zs qn m) {s' rp'}
    (hnode : responder.resolve.Server.node MI s { rp with aa := first || rp.aa } z at_ len =
      ok (.Ok .Done, s', rp')) :
    ∀ L, Built MI s' rp' L → L.ns ≠ [] → AuthEnd Zs qn m rp' L := by
  intro L hb hne
  by_cases hsel : DnsResponderLookupAuth.SelFrom MI s z rp.qtype m 0
  · exact absurd (DnsResponderLookupAuth.node_sel MI hlaw (hW.head MI).toInv z at_ len m hW.named.1
      hW.named.2.2 hsel hnode L hb) hne
  · have hneg := DnsResponderLookupAbsentDone.node_soa MI hlaw hW.ainv.good (rp := { rp with aa := first || rp.aa })
      z at_ len m hW.named.1 hW.named.2.2
      (fun j hj y hy hjz hs he => hsel ⟨j, hj, Nat.zero_le _, ⟨y, hy, hjz, ⟨hs, he⟩⟩⟩) hnode
    exact authEnd_neg MI hlaw hW hzl hzc (negCall_of MI (hW.head MI) hneg) (Or.inr ⟨rfl, hE hsel⟩) L hb

theorem auth_dsNode (hlaw : DnsResponderArena.MemoryLawful MI) (hq : q.question = [qn])
    (hW : WalkInv MI config held Zs q qn V A m first s rp at_ len) {st : Slice U8} {best z cut : Usize}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (hzone : responder.store.Server.best_zone MI s st at_ rp.qclass = ok (some best))
    (hz : responder.resolve.Server.ds_zone MI s best rp.qtype at_ = ok z)
    (ho : responder.store.Server.cut_of MI s z st at_ = ok (some cut))
    (hb : responder.resolve.Server.at_cut MI s cut at_ = ok true) (hqd : rp.qtype = responder.store.DS) {s' rp'}
    (hnode : responder.resolve.Server.node MI s { rp with aa := first || rp.aa } z at_ len =
      ok (.Ok .Done, s', rp')) :
    ∀ L, Built MI s' rp' L → L.ns ≠ [] → AuthEnd Zs qn m rp' L := by
  have hg := hW.ainv.good
  obtain ⟨rest, hx⟩ := drop_of_at (hW.named.2.2 st hst)
  obtain ⟨hzl, hzc, -⟩ := DnsResponderLookupChain.dsnode_exempt MI hlaw hg q qn hq hst at_ rp.qclass rp.qtype
    hW.qclass hW.qtype m rest hW.named.1 hx hzone hz ho hb hqd
  have hE : End Zs qn m := fun hq39 =>
    absurd hq39 (by rw [← hW.qtype, hqd, DnsResponderStore.DS_val]; decide)
  exact auth_node MI hlaw hW hzl hzc (fun _ => hE) hnode

theorem auth_nodeIn (hlaw : DnsResponderArena.MemoryLawful MI)
    (hW : WalkInv MI config held Zs q qn V A m first s rp at_ len) {st : Slice U8} {best z : Usize}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (hzone : responder.store.Server.best_zone MI s st at_ rp.qclass = ok (some best))
    (hz : responder.resolve.Server.ds_zone MI s best rp.qtype at_ = ok z)
    (ho : responder.store.Server.cut_of MI s z st at_ = ok none) {s' rp'}
    (hnode : responder.resolve.Server.node MI s { rp with aa := first || rp.aa } z at_ len =
      ok (.Ok .Done, s', rp')) :
    ∀ L, Built MI s' rp' L → L.ns ≠ [] → AuthEnd Zs qn m rp' L := by
  have hg := hW.ainv.good
  obtain ⟨rest, hx⟩ := drop_of_at (hW.named.2.2 st hst)
  obtain ⟨rfl, hzl, hzcv, hcont⟩ := DnsResponderLookupChain.inzone MI hlaw hg hst at_ rp.qclass rp.qtype m rest
    hW.named.1 hx hzone hz ho
  have hzc : (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.1 = qn.qclass :=
    Fin.ext (by rw [hzcv, hW.qclass])
  refine auth_node MI hlaw hW hzl hzc (fun hsel => ?_) hnode
  refine end_of_rows MI hW z hzl (by rw [hzcv, hW.qclass]) hcont fun hq39 j hj y hy hjz h39 he => ?_
  refine hsel ⟨j, hj, Nat.zero_le _, ⟨y, hy, hjz, ⟨Or.inl ?_, he⟩⟩⟩
  rw [hW.qtype, hq39, ← DnsResponderLookupChain.type_val hy, h39]

theorem auth_ent (hlaw : DnsResponderArena.MemoryLawful MI)
    (hW : WalkInv MI config held Zs q qn V A m first s rp at_ len) {st : Slice U8} {best z : Usize}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (hzone : responder.store.Server.best_zone MI s st at_ rp.qclass = ok (some best))
    (hz : responder.resolve.Server.ds_zone MI s best rp.qtype at_ = ok z)
    (ho : responder.store.Server.cut_of MI s z st at_ = ok none)
    (hb2 : responder.store.Server.exists_at MI s z st at_ = ok false) {s1 rp1}
    (hneg : responder.resolve.Server.negative MI s { rp with aa := first || rp.aa } z responder.write.NOERROR =
      ok (.Ok (), s1, rp1)) :
    ∀ L, Built MI s1 rp1 L → L.ns ≠ [] → AuthEnd Zs qn m rp1 L := by
  have hg := hW.ainv.good
  obtain ⟨rest, hx⟩ := drop_of_at (hW.named.2.2 st hst)
  obtain ⟨rfl, hzl, hzcv, hcont⟩ := DnsResponderLookupChain.inzone MI hlaw hg hst at_ rp.qclass rp.qtype m rest
    hW.named.1 hx hzone hz ho
  have hzc : (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.1 = qn.qclass :=
    Fin.ext (by rw [hzcv, hW.qclass])
  have hnoAt := DnsResponderLookupChain.exists_at_false MI hlaw hg z st at_ m rest hW.named.1 hx hb2
  have hE : End Zs qn m := end_of_rows MI hW z hzl (by rw [hzcv, hW.qclass]) hcont
    fun _ j hj y hy hjz _ => hnoAt j hj y hy hjz
  intro L hb _
  exact authEnd_neg MI hlaw hW hzl hzc (negCall_of MI (hW.head MI) hneg) (Or.inr ⟨rfl, hE⟩) L hb

theorem auth_referral (hlaw : DnsResponderArena.MemoryLawful MI)
    (hW : WalkInv MI config held Zs q qn V A m first s rp at_ len) {st : Slice U8} {best z cut : Usize} {b : Bool}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (hzone : responder.store.Server.best_zone MI s st at_ rp.qclass = ok (some best))
    (hz : responder.resolve.Server.ds_zone MI s best rp.qtype at_ = ok z)
    (ho : responder.store.Server.cut_of MI s z st at_ = ok (some cut))
    (hb : responder.resolve.Server.at_cut MI s cut at_ = ok b) (hnds : ¬ (rp.qtype = responder.store.DS ∧ b = true))
    {s1 rp1} (href : responder.resolve.Server.referral MI s rp z cut = ok (.Ok (), s1, rp1)) :
    ∀ L, Built MI s1 rp1 L → L.ns ≠ [] → AuthEnd Zs qn m rp1 L := by
  have hg := hW.ainv.good
  obtain ⟨rest, hx⟩ := drop_of_at (hW.named.2.2 st hst)
  have hzb : z = best := by
    rcases DnsResponderLookupChain.ds_zone_cases MI s best rp.qtype at_ z hz with h | ⟨hqd, st', cut', ⟨hst', hc', ha'⟩⟩
    · exact h
    · rw [hst, ok.injEq] at hst'; subst hst'
      rw [ho, ok.injEq, Option.some.injEq] at hc'; subst hc'
      rw [hb, ok.injEq] at ha'; subst ha'
      exact absurd ⟨hqd, rfl⟩ hnds
  subst hzb
  obtain ⟨bl, hbs, -⟩ := DnsResponderLookupExact.best_zone_full MI hlaw (hg.toW MI none) st at_ rp.qclass m rest
    hW.named.1 hx hzone
  obtain ⟨hzl, hzcls, _, _hr24⟩ := hbs z rfl; obtain ⟨-, -⟩ := _hr24
  have hzc : (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.1 = qn.qclass := by
    apply Fin.ext
    show (fin16 _).val = _
    rw [DnsResponderStore.fin16_val, hzcls, hW.qclass]
  have hnc := DnsResponderLookupChain.not_contained_cut MI hlaw hg st at_ rp.qclass m rest hW.named.1 hx hzone ho
  have _hs22 := hW.ainv; have hgs := _hs22.good; have hds := _hs22.data
  obtain ⟨L0, hR24⟩ := _hs22.rows; have hb0 := hR24.built; have hf0 := hR24.allFrom; have ho0 := hR24.isOpen
  obtain ⟨hn0, hg0, he0⟩ := ho0
  have hL : L0 = ⟨L0.an, [], [], []⟩ := by
    rcases L0 with ⟨a0, b0, c0, d0⟩
    simp only at hn0 hg0 he0
    subst hn0 hg0 he0
    rfl
  rw [hL] at hb0 hf0
  have hS : DnsResponderLookupReferral.RState MI config held (recordRows MI s) (octetsOf MI s) s rp
      ⟨L0.an, [], [], []⟩ := { good := hgs, data := hds, rows := rfl, oct := rfl, built := hb0, allFrom := hf0 }
  obtain ⟨hrc, -, -, hres⟩ := DnsResponderLookupReferral.referral_ref MI hlaw hS z cut
    (DnsResponderLookupTail.cut_lt MI ho) href
  obtain ⟨hc, yc, hyc, _hr20⟩ := hres rfl; obtain ⟨N, G, E, _hr21⟩ := _hr20
  obtain ⟨hS', hN, -, -⟩ := _hr21
  intro L hbL _
  have e := DnsResponderLookupNegative.built_unique hS'.built hbL
  subst e
  refine ⟨fun x hx => ?_, Or.inr ⟨hrc, fun _ zd hzd hzdc hcm => ?_⟩⟩
  · obtain ⟨j, hj, hjz, _hr19⟩ := hN x hx; obtain ⟨-, hjr, -⟩ := _hr19
    exact (row_zone MI hg z hzl hj hjz hjr).2.trans hzc
  · exact absurd hcm (hnc zd (by rw [hW.zones]; exact hzd) (by rw [hzdc, hW.qclass]))

theorem auth_dname (hlaw : DnsResponderArena.MemoryLawful MI)
    (hW : WalkInv MI config held Zs q qn V A m first s rp at_ len) {st : Slice U8} {z d : Usize}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (hda : responder.store.Server.dname_above MI s z st at_ = ok (some d)) {s' rp'}
    (hdn : responder.resolve.Server.dname MI s { rp with aa := first || rp.aa } d at_ len =
      ok (.Ok .Done, s', rp')) :
    ∀ L, Built MI s' rp' L → L.ns ≠ [] → AuthEnd Zs qn m rp' L := by
  have hg := hW.ainv.good
  obtain ⟨rest, hx⟩ := drop_of_at (hW.named.2.2 st hst)
  obtain ⟨hj0, y0, _hdas⟩ := DnsResponderLookupBuilt.dname_above_some MI hlaw hg z st
    at_ m rest hW.named.1 hx d hda
  have hd_lt := _hdas.in_records; have hrr0 := _hdas.rr_eq; have hzz := _hdas.zone_eq; have hkk := _hdas.kind_dname
  obtain ⟨hil, y, t, _hda⟩ := DnsResponderLookupExact.dname_ainv MI hlaw (hW.head MI) d at_
    len hd_lt (fun hj => hkk) m hW.named.1 hW.named.2.1 hW.named.2.2 hdn
  have hyr := _hda.rr_eq; have hy39 := _hda.type_dname; have hdone := _hda.on_done
  obtain ⟨A1, hDd⟩ := hdone rfl
  have hc := hDd.out
  intro L hb hne
  rcases hc with hL | hS
  · have hI1 := hL.inv
    exact absurd (ns_nil MI hI1 hb) hne
  · have hI1 := hS.inv
    exact absurd (ns_nil MI hI1 hb) hne

/-- `absent` completing the answer at `m`: NXDOMAIN or NODATA from
`negative` (`absent_soa`). A wildcard with rows the QTYPE selects or a
CNAME leaves no authority: with one, the copy owned by `m` would be in the
answer the walk started from at `m`, so a CNAME owned by `m` (a loop, which
`followed` stops) or a DNAME at `m` (which `exists_at` would find). -/
theorem auth_absent (hlaw : DnsResponderArena.MemoryLawful MI)
    (hW : WalkInv MI config held Zs q qn V A m first s rp at_ len) (hK : Kinds Zs qn A)
    (hA0 : first = true → A = []) {st : Slice U8} {best z : Usize}
    (hfr : first = true ∨ responder.resolve.Server.followed MI s rp at_ = ok false)
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (hzone : responder.store.Server.best_zone MI s st at_ rp.qclass = ok (some best))
    (hz : responder.resolve.Server.ds_zone MI s best rp.qtype at_ = ok z)
    (ho : responder.store.Server.cut_of MI s z st at_ = ok none)
    (hb2 : responder.store.Server.exists_at MI s z st at_ = ok false) (ask : responder.Ask) {s' rp'}
    (habs : responder.resolve.Server.absent MI s { rp with aa := first || rp.aa } z at_ len ask =
      ok (.Ok .Done, s', rp'))
    (h : responder.resolve.Server.one_name MI s rp at_ len first ask = ok (.Ok .Done, s', rp')) :
    ∀ L, Built MI s' rp' L → L.ns ≠ [] → AuthEnd Zs qn m rp' L := by
  have hg := hW.ainv.good
  obtain ⟨rest, hx⟩ := drop_of_at (hW.named.2.2 st hst)
  obtain ⟨rfl, hzl, hzcv, hcont⟩ := DnsResponderLookupChain.inzone MI hlaw hg hst at_ rp.qclass rp.qtype m rest
    hW.named.1 hx hzone hz ho
  have hzlen : z.val < s.zones_len.val := by
    rw [← DnsResponderStore.zoneRows_length MI (hg.toW MI none)]; exact hzl
  have hzc : (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.1 = qn.qclass :=
    Fin.ext (by rw [hzcv, hW.qclass])
  have hnoAt := DnsResponderLookupChain.exists_at_false MI hlaw hg z st at_ m rest hW.named.1 hx hb2
  have hE : End Zs qn m := end_of_rows MI hW z hzl (by rw [hzcv, hW.qclass]) hcont
    fun _ j hj y hy hjz _ => hnoAt j hj y hy hjz
  have hsoa := DnsResponderLookupAbsentDone.absent_soa MI hlaw (hW.head MI) hW.rcode z hzlen at_ len m hW.named
    ask rfl habs
  intro L hb hne
  rcases hsoa with ⟨k, hk0, hkl, ⟨hocc, hmin, hw, hnx⟩⟩ | ⟨-, hnx⟩
  · by_cases hwo : DnsResponderLookupAbsent.Occupied MI s z (Dns.wildcardLabel :: m.drop k)
    · by_cases hrows : ∃ j y, DnsResponderLookupNegative.AtSrc MI s z rp.qtype true (Dns.wildcardLabel :: m.drop k) j y
      · exfalso
        obtain ⟨j, y, hat⟩ := hrows
        have hout := DnsResponderLookupAbsent.absent_spec MI hlaw (hW.head MI) hW.rcode z hzlen at_ len m hW.named
          ask habs
        obtain ⟨Ls, hLs⟩ := stageLen_of MI hlaw s
        have hmv := (DnsResponderLookupFrame.absent_moves MI hlaw _ Ls s { rp with aa := first || rp.aa } z at_
          len ask le_rfl hLs (DnsResponderLookup.storeGood_rowsShort MI hlaw hg)
          (DnsResponderLookupChain.name_in MI hlaw hW.named hLs) habs).1
        have hfin := DnsResponderLookupTail.one_name_fin MI hlaw hW.ainv.toInv (A := A)
          (fun L hb => by
            have _hs17 := hW.ainv; obtain ⟨L0, hR25⟩ := _hs17.rows; have hb0 := hR25.built; have hA := hR25.an
            rw [← DnsResponderLookupNegative.built_unique hb0 hb]; exact hA)
          at_ len hW.named.nameIn first ask h L hb
        have hLA : L.an = A := hfin.2.1 hne
        have cname_at : ∀ c ∈ A, c.type.val = Dns.RRType.cname → Dns.Name.Equiv c.name m → False := by
          intro c hc hc5 hcm
          rcases hfr with hf | hfol
          · rw [hA0 hf] at hc; cases hc
          · have := (DnsResponderLookupExact.followed_spec MI hlaw hW.ainv at_ m hW.named.1 hW.named.2.2
              hfol).mpr ⟨c, hc, hc5, hcm⟩
            cases this
        rcases hout with ⟨k', hk0', hkl', ⟨hocc', hmin', hw', -⟩⟩ | ⟨hno, -⟩
        · have hkk : k' = k := by
            rcases Nat.lt_trichotomy k' k with hl | he | hl
            · exact absurd hocc' (hmin k' hk0' hl)
            · exact he
            · exact absurd hocc (hmin' k hk0 hl)
          subst hkk
          obtain ⟨wanted, cn, hans, hcn, hwo'⟩ := hw' hwo
          have hsome : ∃ j' y', DnsResponderLookupNegative.AtSrc MI s z wanted cn (Dns.wildcardLabel :: m.drop k') j' y' := by
            by_cases hmin : rp.any = .First ∧ rp.qtype = responder.resolve.ANY
            · rcases hans.2 hmin.1 hmin.2 with ⟨-, hnone'⟩ | ⟨r0, hr0, y0, hy0, hr0z, hy0n, hr0k⟩
              · exact (hnone' _ (List.getElem_mem hat.lt) y hat.rr hat.zone hat.owner).elim
              · obtain ⟨j0, hj0, rfl⟩ := List.getElem_of_mem hr0
                obtain ⟨hty0, -, -⟩ := DnsResponderStore.rrOf_fields hy0
                exact ⟨j0, y0, {
                  lt := hj0, rr := hy0, zone := hr0z, owner := hy0n,
                  sel := Or.inl (Or.inl (by rw [hty0, DnsResponderStore.fin16_val, hr0k])) }⟩
            · have hwq : wanted = rp.qtype := by
                apply hans.1
                cases ha : rp.any
                · exact Or.inl rfl
                · right; intro hq; exact hmin ⟨ha, hq⟩
              rw [hwq] at hcn ⊢
              exact DnsResponderLookupAbsent.atSrc_some hcn ⟨j, y, hat⟩
          obtain ⟨j, y, hat⟩ := hsome
          obtain ⟨L', w'⟩ := hwo'.1 rfl
          have hB' := w'.built; have hcp := w'.covered
          have e := DnsResponderLookupNegative.built_unique hB' hb
          subst e
          obtain ⟨x, hx', hxs⟩ := hcp j y (hat.keeps hmv.keeps)
          rw [hLA] at hx'
          have hxm : Dns.Name.Equiv x.name m := hxs.1.1
          rcases hK x hx' with h5 | ⟨c, hc, hc5, ⟨-, hcn⟩⟩ | ⟨-, zd, hzd, ⟨hzdc, hxz, hzcont⟩⟩
          · exact cname_at x hx' h5 hxm
          · exact cname_at c hc hc5 (eqv_trans hcn hxm)
          · have e := DnsResponderLookupChain.zone_unique MI hg (by rw [hW.zones]; exact hzd) z.val hzl
              (hzdc.trans hzc.symm) (DnsResponderLookupNegative.contains_congr hxm hzcont) hcont
            subst e
            obtain ⟨j', hj', hjz', hjr'⟩ := (DnsResponderStore.mem_zoneRRs MI s z.val x).mp hxz
            exact hnoAt j' hj' x hjr' (UScalar.eq_of_val_eq hjz') hxm
        · exact hno k hk0 hkl hocc
      · exact authEnd_neg MI hlaw hW hzl hzc (hw hwo fun j y hy => hrows ⟨j, y, hy⟩) (Or.inr ⟨rfl, hE⟩) L hb
    · exact authEnd_neg MI hlaw hW hzl hzc (hnx hwo) (Or.inl rfl) L hb
  · exact authEnd_neg MI hlaw hW hzl hzc hnx (Or.inl rfl) L hb

/-- The last name of the walk, completing the answer: `AuthEnd` for every
non-empty authority section. -/
theorem auth_done (hlaw : DnsResponderArena.MemoryLawful MI) (hq : q.question = [qn]) (ask : responder.Ask)
    (hW : WalkInv MI config held Zs q qn V A m first s rp at_ len) (hK : Kinds Zs qn A)
    (hA0 : first = true → A = []) {s' rp'}
    (h : responder.resolve.Server.one_name MI s rp at_ len first ask = ok (.Ok .Done, s', rp')) :
    ∀ L, Built MI s' rp' L → L.ns ≠ [] → AuthEnd Zs qn m rp' L := by
  have hon := DnsResponderLookupNegative.one_name_cases MI s rp at_ len first ask h .Done rfl
  cases hon with
  | loop hf hfol =>
    exact fun L hb hne => absurd (ns_nil MI (hW.ainv.head responder.write.SERVFAIL rp.aa rp.blocked) hb) hne
  | outsideFirst hf hst hzone hout =>
    obtain ⟨hs1, st', bl, _hr14⟩ := DnsResponderLookupReferral.outside_eq MI s rp at_ hout
    obtain ⟨-, -, hrp⟩ := _hr14
    intro L hb hne
    rw [hs1, hrp] at hb
    cases bl
    · simp only [Bool.false_eq_true, ↓reduceIte] at hb
      exact absurd (ns_nil MI (hW.ainv.head responder.write.REFUSED rp.aa rp.blocked) hb) hne
    · simp only [↓reduceIte] at hb
      exact absurd (ns_nil MI (hW.ainv.head responder.write.NXDOMAIN rp.aa true) hb) hne
  | outsideLater hf _ hst hzone => exact fun L hb hne => absurd (ns_nil MI hW.ainv hb) hne
  | referral _ hst hzone hz ho hb hnds href => exact auth_referral MI hlaw hW hst hzone hz ho hb hnds href
  | dsNode _ hst hzone hz ho hb hqd hn => exact auth_dsNode MI hlaw hq hW hst hzone hz ho hb hqd hn
  | node _ hst hzone hz ho hb2 hn => exact auth_nodeIn MI hlaw hW hst hzone hz ho hn
  | ent _ hst hzone hz ho hb2 hb3 hneg => exact auth_ent MI hlaw hW hst hzone hz ho hb2 hneg
  | dname _ hst hzone hz ho _ hb3 hda hn => exact auth_dname MI hlaw hW hst hda hn
  | absent hfr hst hzone hz ho hb2 hb3 hda hn => exact auth_absent MI hlaw hW hK hA0 hfr hst hzone hz ho hb2 ask hn h

/-! ## Going on to the next name -/

theorem knext_node (hlaw : DnsResponderArena.MemoryLawful MI)
    (hW : WalkInv MI config held Zs q qn V A m first s rp at_ len) (hK : Kinds Zs qn A) {z : Usize}
    (hzlen : z.val < s.zones_len.val) {a l : Usize} {s1 rp1}
    (hnode : responder.resolve.Server.node MI s { rp with aa := first || rp.aa } z at_ len =
      ok (.Ok (.Next a l), s1, rp1)) :
    ∃ A1, DnsResponderLookupNegative.AInv MI config held .Answer A1 s1 rp1 ∧ Kinds Zs qn A1 := by
  obtain ⟨hnext, -⟩ := DnsResponderLookupExact.node_ainv MI hlaw (hW.head MI) z at_ len hzlen m hW.named.1
    hW.named.2.2 hnode
  have hNx537 := hnext a l rfl
  obtain ⟨c, y, _, hNx537c⟩ := hNx537.cname
  have hc := hNx537c.mem
  have hyr := hNx537c.rr
  have hcz := hNx537c.zone
  have hck := hNx537c.kind
  have hI1 := hNx537c.inv
  refine ⟨A ++ [y], hI1, kinds_append hK fun x hx => ?_⟩
  rw [List.mem_singleton] at hx
  subst hx
  left
  rw [DnsResponderLookupChain.type_val hyr, hck, DnsResponderStore.CNAME_val]; rfl

theorem knext_dname (hlaw : DnsResponderArena.MemoryLawful MI)
    (hW : WalkInv MI config held Zs q qn V A m first s rp at_ len) (hK : Kinds Zs qn A)
    {st : Slice U8} {best z d : Usize}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (hzone : responder.store.Server.best_zone MI s st at_ rp.qclass = ok (some best))
    (hz : responder.resolve.Server.ds_zone MI s best rp.qtype at_ = ok z)
    (ho : responder.store.Server.cut_of MI s z st at_ = ok none)
    (hda : responder.store.Server.dname_above MI s z st at_ = ok (some d)) {a l : Usize} {s1 rp1}
    (hdn : responder.resolve.Server.dname MI s { rp with aa := first || rp.aa } d at_ len =
      ok (.Ok (.Next a l), s1, rp1)) :
    ∃ A1, DnsResponderLookupNegative.AInv MI config held .Answer A1 s1 rp1 ∧ Kinds Zs qn A1 := by
  have hg := hW.ainv.good
  obtain ⟨rest, hx⟩ := drop_of_at (hW.named.2.2 st hst)
  obtain ⟨rfl, hzl, hzcv, hcont⟩ := DnsResponderLookupChain.inzone MI hlaw hg hst at_ rp.qclass rp.qtype m rest
    hW.named.1 hx hzone hz ho
  obtain ⟨hj0, y0, _hdas⟩ := DnsResponderLookupBuilt.dname_above_some MI hlaw hg z st
    at_ m rest hW.named.1 hx d hda
  have hd_lt := _hdas.in_records; have hrr0 := _hdas.rr_eq; have hzz := _hdas.zone_eq; have hkk := _hdas.kind_dname
  have hmb := _hdas.at_or_below
  obtain ⟨hil, y, t, _hda⟩ := DnsResponderLookupExact.dname_ainv MI hlaw (hW.head MI) d at_
    len hd_lt (fun hj => hkk) m hW.named.1 hW.named.2.1 hW.named.2.2 hdn
  have hyr := _hda.rr_eq; have hy39 := _hda.type_dname; have hnext := _hda.on_next
  have e : y0 = y := by
    have : (recordRows MI s)[d.val]'hj0 = (recordRows MI s)[d.val]'hil := rfl
    rw [this, hyr, Option.some.injEq] at hrr0; exact hrr0.symm
  subst e
  obtain ⟨A1, hDn⟩ := hnext a l rfl
  have hA1 := hDn.answer; have hI1 := hDn.inv
  obtain ⟨hym, -⟩ := row_zone MI hg z hzl hj0 hzz hrr0
  have hzc : (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.1 = qn.qclass :=
    Fin.ext (by rw [hzcv, hW.qclass])
  have hyd : y0.type.val = 39 ∧ ∃ zd ∈ Zs, zd.2.1 = qn.qclass ∧ y0 ∈ zd.2.2 ∧ zd.1.Contains y0.name :=
    ⟨hy39, _, by rw [← hW.zones]; exact DnsResponderStore.zoneOf_mem MI s z.val hzl, ⟨hzc, hym, DnsResponderLookupChain.contains_up hcont hmb
        (DnsResponderLookupNegative.zone_rr_facts MI hg z.val hzl y0 hym).2⟩⟩
  have hK1 : Kinds Zs qn A1 := by
    rcases hA1 with ⟨rfl, -⟩ | rfl
    · exact hK
    · exact kinds_append hK fun x hx => by
        rw [List.mem_singleton] at hx
        subst hx
        exact Or.inr (Or.inr hyd)
  refine ⟨_, hI1, kinds_append hK1 fun x hx => ?_⟩
  rw [List.mem_singleton] at hx
  subst hx
  left
  show (fin16 responder.store.CNAME).val = _
  rw [DnsResponderStore.fin16_val, DnsResponderStore.CNAME_val]; rfl

theorem knext_absent (hlaw : DnsResponderArena.MemoryLawful MI)
    (hW : WalkInv MI config held Zs q qn V A m first s rp at_ len) (hK : Kinds Zs qn A)
    {st : Slice U8} {best z : Usize}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (hzone : responder.store.Server.best_zone MI s st at_ rp.qclass = ok (some best))
    (hz : responder.resolve.Server.ds_zone MI s best rp.qtype at_ = ok z)
    (ho : responder.store.Server.cut_of MI s z st at_ = ok none) (ask : responder.Ask) {a l : Usize} {s1 rp1}
    (habs : responder.resolve.Server.absent MI s { rp with aa := first || rp.aa } z at_ len ask =
      ok (.Ok (.Next a l), s1, rp1)) :
    ∃ A1, DnsResponderLookupNegative.AInv MI config held .Answer A1 s1 rp1 ∧ Kinds Zs qn A1 := by
  have hg := hW.ainv.good
  obtain ⟨rest, hx⟩ := drop_of_at (hW.named.2.2 st hst)
  obtain ⟨rfl, hzl, hzcv, hcont⟩ := DnsResponderLookupChain.inzone MI hlaw hg hst at_ rp.qclass rp.qtype m rest
    hW.named.1 hx hzone hz ho
  have hzlen : z.val < s.zones_len.val := by
    rw [← DnsResponderStore.zoneRows_length MI (hg.toW MI none)]; exact hzl
  obtain ⟨Ls, hLs⟩ := stageLen_of MI hlaw s
  have hmv := (DnsResponderLookupFrame.absent_moves MI hlaw _ Ls s { rp with aa := first || rp.aa } z at_ len ask
    le_rfl hLs (DnsResponderLookup.storeGood_rowsShort MI hlaw hg)
    (DnsResponderLookupChain.name_in MI hlaw hW.named hLs) habs).1
  have hout := DnsResponderLookupAbsent.absent_spec MI hlaw (hW.head MI) hW.rcode z hzlen at_ len m hW.named ask habs
  have hf := DnsResponderLookupNegative.zone_rr_facts MI hg z.val hzl
  have hwild : ∀ src wanted cn, DnsResponderLookupAbsent.WildOut MI config held z rp.qtype wanted cn src m A (first || rp.aa)
      (.Ok (.Next a l)) s1 rp1 →
      ∃ A1, DnsResponderLookupNegative.AInv MI config held .Answer A1 s1 rp1 ∧ Kinds Zs qn A1 := by
    intro src wanted cn hw
    obtain ⟨t, L, w⟩ := hw.2 a l rfl
    have hni := w.nameAt; have hinv := w.inv; have hB := w.built; have hrc1 := w.rcode; have haa1 := w.aa
    obtain ⟨N, hN, hNs⟩ := w.wildAn
    have hall := w.covered; have hq5 := w.ne_cname; have hq255 := w.ne_any
    obtain ⟨j, y, hcr⟩ := w.row
    have hat := hcr.atSrc; have hy5 := hcr.isCname; have hyt := hcr.target
    have hsrc : ∀ j y, DnsResponderLookupNegative.AtSrc MI s1 z wanted cn src j y →
        y ∈ (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.2 := by
      intro j y hat
      have hat' := DnsResponderLookupNegative.AtSrc.keeps' hmv.keeps hat
      exact (row_zone MI hg z hzl hat'.lt hat'.zone hat'.rr).1
    have hI1 : DnsResponderLookupNegative.AInv MI config held .Answer L.an s1 rp1 := by
      have _hs3 := hinv; have hg' := _hs3.good; have hd' := _hs3.data
      obtain ⟨L0, hR328⟩ := _hs3.rows; have hB0 := hR328.built; have hf0 := hR328.allFrom; have ho0 := hR328.isOpen
      exact {
        good := hg',
        data := hd',
        rows := ⟨L0, { built := hB0, allFrom := hf0, isOpen := ho0, an := by rw [DnsResponderLookupNegative.built_unique hB0 hB] }⟩ }
    obtain ⟨cx, hcx, ⟨hcxn, hcxc, hcxt, ⟨-, -⟩⟩, -⟩ := hall j y hat
    refine ⟨L.an, hI1, ?_⟩
    rw [hN]
    refine kinds_append hK fun x hx => Or.inr (Or.inl ⟨cx, by rw [← hN]; exact hcx, by rw [hcxt]; exact hy5, ⟨?_, ?_⟩⟩)
    · obtain ⟨j', y', hat', rfl⟩ := hNs x hx
      show cx.rclass = y'.rclass
      rw [hcxc]
      show y.rclass = y'.rclass
      exact (hf y (hsrc j y hat)).1.trans (hf y' (hsrc j' y' hat')).1.symm
    · obtain ⟨j', y', hat', rfl⟩ := hNs x hx
      exact hcxn
  rcases hout with ⟨k, -, -, ⟨-, -, hw, hn⟩⟩ | ⟨-, hn⟩
  · exact (Classical.em _).elim (fun ho' => by obtain ⟨wanted, cn, -, -, hw'⟩ := hw ho'; exact hwild _ wanted cn hw')
      (fun ho' => absurd rfl ((hn ho').2 a l))
  · exact absurd rfl (hn.2 a l)

/-- A name the walk goes on from keeps `Kinds`. -/
theorem kinds_next (hlaw : DnsResponderArena.MemoryLawful MI) (hq : q.question = [qn]) (ask : responder.Ask)
    (hW : WalkInv MI config held Zs q qn V A m first s rp at_ len) (hK : Kinds Zs qn A) {a l : Usize} {s1 rp1}
    (h : responder.resolve.Server.one_name MI s rp at_ len first ask = ok (.Ok (.Next a l), s1, rp1)) :
    ∃ A1, DnsResponderLookupNegative.AInv MI config held .Answer A1 s1 rp1 ∧ Kinds Zs qn A1 := by
  have hg := hW.ainv.good
  have hon := DnsResponderLookupNegative.one_name_cases MI s rp at_ len first ask h (.Next a l) rfl
  cases hon with
  | dsNode _ hst hzone hz ho hb hqd hn =>
    obtain ⟨rest, hx⟩ := drop_of_at (hW.named.2.2 _ hst)
    obtain ⟨hzl, -, -⟩ := DnsResponderLookupChain.dsnode_exempt MI hlaw hg q qn hq hst at_ rp.qclass rp.qtype
      hW.qclass hW.qtype m rest hW.named.1 hx hzone hz ho hb hqd
    exact knext_node MI hlaw hW hK (by rw [← DnsResponderStore.zoneRows_length MI (hg.toW MI none)]; exact hzl) hn
  | node _ hst hzone hz ho _ hn =>
    obtain ⟨rest, hx⟩ := drop_of_at (hW.named.2.2 _ hst)
    obtain ⟨-, hzl, -, -⟩ := DnsResponderLookupChain.inzone MI hlaw hg hst at_ rp.qclass rp.qtype m rest
      hW.named.1 hx hzone hz ho
    exact knext_node MI hlaw hW hK (by rw [← DnsResponderStore.zoneRows_length MI (hg.toW MI none)]; exact hzl) hn
  | dname _ hst hzone hz ho _ hb3 hda hn => exact knext_dname MI hlaw hW hK hst hzone hz ho hda hn
  | absent _ hst hzone hz ho _ hb3 hda hn => exact knext_absent MI hlaw hW hK hst hzone hz ho ask hn

/-- The walk of `Server::follow` (`Follows`): a non-empty authority section
at its end comes with the last name's walk invariant, `Kinds` of the answer
it started from, which is the final answer, and `AuthEnd`. -/
structure AuthWalkOut (config : responder.Config) (held : List Dns.RR)
    (Zs : List (Dns.Zone × Fin (2 ^ 16) × List Dns.RR)) (q : Dns.Message) (qn : Dns.Question)
    (rp' : responder.write.Reply) (L : Secs) : Type where
  visited : List Dns.Name
  answers : List Dns.RR
  cur_name : Dns.Name
  first : Bool
  server0 : responder.Server M Z R B O S X
  reply0 : responder.write.Reply
  at0 : Usize
  len0 : Usize
  walk_inv : WalkInv MI config held Zs q qn visited answers cur_name first server0 reply0 at0 len0
  kinds : Kinds Zs qn answers
  first_empty : first = true → answers = []
  an_eq : L.an = answers
  auth_end : AuthEnd Zs qn cur_name rp' L

theorem auth_walk (hlaw : DnsResponderArena.MemoryLawful MI) (hq : q.question = [qn]) (ask : responder.Ask)
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {at_ len : Usize} {first : Bool}
    {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (hf : DnsResponderLookupNegative.Follows MI ask s rp at_ len first s' rp') :
    ∀ V A m, WalkInv MI config held Zs q qn V A m first s rp at_ len → Kinds Zs qn A → (first = true → A = []) →
      ∀ L, Built MI s' rp' L → L.ns ≠ [] →
        Nonempty (AuthWalkOut MI config held Zs q qn rp' L) := by
  induction hf with
  | done h =>
    intro V A m hW hK hA0 L hb hne
    have hfin := DnsResponderLookupTail.one_name_fin MI hlaw hW.ainv.toInv (A := A)
      (fun L hb => by
        have _hs1 := hW.ainv; obtain ⟨L0, hR26⟩ := _hs1.rows; have hb0 := hR26.built; have hA := hR26.an
        rw [← DnsResponderLookupNegative.built_unique hb0 hb]; exact hA)
      _ _ hW.named.nameIn _ ask h L hb
    exact ⟨{
      visited := V, answers := A, cur_name := m, first := _, server0 := _, reply0 := _, at0 := _, len0 := _,
      walk_inv := hW, kinds := hK, first_empty := hA0, an_eq := hfin.2.1 hne,
      auth_end := auth_done MI hlaw hq ask hW hK hA0 h L hb hne }⟩
  | next h1 _ ih =>
    intro V A m hW hK hA0
    obtain ⟨-, A1, t, hW1⟩ := DnsResponderLookupChain.walk_next MI hlaw hq ask hW h1
    obtain ⟨A1', hI1', hK1⟩ := kinds_next MI hlaw hq ask hW hK h1
    have e := ainv_unique MI hW1.ainv hI1'
    subst e
    exact ih (V ++ [m]) A1 t hW1 hK1 (fun h => by cases h)

end Steps

/-! ## `DoneGroups.auth` -/

/-- `DoneGroups.auth` (RFC 2308 3, RFC 1034 4.3.2 step 3b, RFC 2181 9):
every authority RR of a complete answer is required authority
(`Dns.AuthorityRequired`). -/
theorem done_auth (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI) :
    ∀ {config s on query ask m q Q asked t len1 s1 self1 rp1 L},
      DnsResponderLookupContent.DoneGiven MI config s on query ask m q Q asked t len1 s1 self1 rp1 L →
        ∀ r ∈ L.ns, Dns.AuthorityRequired m (DnsResponderLookupDone.fullOf config.udp_payload Q rp1 q L) r := by
  intro config s on query ask m q Q asked t len1 s1 self1 rp1 L hc r hr
  have hne : L.ns ≠ [] := List.ne_nil_of_mem hr
  have hrc6 := DnsResponderLookupMisc.done_rcode MI hlaw hc
  have hshape := (DnsResponderLookupMisc.done_shape MI hlaw hc).1
  obtain ⟨I0, hrc0, hn0, hF⟩ := DnsResponderLookupMisc.done_start MI hc
  have hg := hc.good; have hd := hc.decode; have hq1 := hc.question_eq; have hcls := hc.class_ok
  have hid := hc.id_eq; have hfl := hc.flags_eq; have hkind := hc.kind_eq; have hclass := hc.class_eq
  have ht := hc.stage_ref; have hlen1 := hc.qname_len; have hl1 := hc.stage_len_eq; have hat1 := hc.qname_at
  have hfol := hc.follow_ok; have hb := hc.built; have hf := hc.all_from
  have hid16 : Q.id.val < 2 ^ 16 := by scalar_tac
  have hfr := DnsResponderLookupDone.full_rcode config.udp_payload Q rp1 q L hid16 hrc6
  have hW : WalkInv MI config (dataOf MI (staged0 s t)).held (dataOf MI (staged0 s t)).zones m q [] [] q.qname true
      (staged0 s t) (echoReply Q.opt.isSome responder.write.NOERROR len1 asked (DnsResponderEchoed.anyOf on)) 0#usize
      (echoReply Q.opt.isSome responder.write.NOERROR len1 asked (DnsResponderEchoed.anyOf on)).qname_len :=
    {
      ainv := I0,
      zones := rfl,
      rcode := hrc0,
      named := hn0,
      qtype := hkind,
      qclass := hclass,
      fst := (fun _ => ⟨rfl, eqv_refl _⟩),
      later := (fun h => (by cases h)),
      settled := (fun v hv => (by cases hv)),
      prov := (fun x hx => (by cases hx)),
      owners := (fun x hx => (by cases hx)),
      targets := (fun _ _ x hx => (by cases hx)),
      reach := (fun _ _ => Dns.AnswerName.question q.qname (eqv_refl _)),
      nocut := (fun v hv => (by cases hv)),
      later_qtype := (fun h => by cases h),
      chain := DnsResponderLookupChain.followedChain_nil q }
  obtain ⟨_haw⟩ :=
    auth_walk MI hlaw hq1 ask hF [] [] q.qname hW (fun x hx => by cases hx) (fun _ => rfl) L hb hne
  let V' := _haw.visited; let A' := _haw.answers; let m' := _haw.cur_name; let first' := _haw.first
  let s0 := _haw.server0; let rp0 := _haw.reply0; let at0 := _haw.at0; let len0 := _haw.len0
  have hW' := _haw.walk_inv; have hK' := _haw.kinds; have hA0' := _haw.first_empty; have hLA := _haw.an_eq
  obtain ⟨hcl, hend⟩ := _haw.auth_end
  have hnt : rp1.rcode = responder.write.NOERROR → End (dataOf MI (staged0 s t)).zones q m' →
      ¬ Dns.TerminalAnswer m (DnsResponderLookupDone.fullOf config.udp_payload Q rp1 q L) r.rclass := by
    intro _ hE
    rw [hcl r hr]
    exact not_terminal MI hW' hq1 hK' hA0' hE _ hLA
  rcases hshape with ⟨hn0', -⟩ | ⟨-, -, hsoa⟩ | ⟨on, hN, -⟩
  · rw [hn0'] at hr; cases hr
  · left
    refine ⟨Or.inl (hsoa r hr), ?_⟩
    rcases hend with ⟨hnx, -⟩ | ⟨hno, hE⟩
    · left; rw [hfr, hnx, DnsResponderLookupMisc.NXDOMAIN_val]; rfl
    · right; exact ⟨by rw [hfr, hno, DnsResponderLookupMisc.NOERROR_val]; rfl, hnt hno hE⟩
  · right
    rcases hend with ⟨-, hall⟩ | ⟨hno, hE⟩
    · exfalso
      have h1 := (hN r hr).1
      rw [hall r hr] at h1
      exact absurd h1 (by decide)
    · refine ⟨(hN r hr).1, by rw [hfr, hno, DnsResponderLookupMisc.NOERROR_val]; rfl, hnt hno hE, ?_⟩
      rintro ⟨x, hx, hxt, -⟩
      have h2 := (hN x hx).1
      rw [hxt] at h2
      exact absurd h2 (by decide)

end DnsResponderLookupAuthWalk

