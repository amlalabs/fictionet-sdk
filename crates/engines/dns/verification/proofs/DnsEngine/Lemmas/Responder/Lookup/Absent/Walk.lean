import DnsEngine.Lemmas.Responder.Lookup.Absent.Grows
import DnsEngine.Lemmas.Responder.Store.SpecFields
import DnsEngine.Lemmas.Responder.MessageFields
import DnsEngine.Effect.Responder.Write.Rcodes
import DnsEngine.Effect.Responder.Resolve.DsZone
import DnsEngine.Effect.Responder.Store.ExistsAt

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderLookupFrame DnsResponderFinish DnsResponderLookupBuilt
open DnsResponderLookupNegative

namespace DnsResponderLookupAbsent
variable {M Z R B O S X : Type}

/-! ## The absent-name rules at every name the walk visits -/

/-- Whether the reply uses minimal QTYPE ANY (one RRset rather than all). -/
def isFirst (a : responder.write.AnyAnswer) : Bool :=
  match a with
  | .All => false
  | .First => true

/-- The second conjunct of `Dns.ZoneWildcardRules` (`AbsentPart`) for the
name `n` of the zone `P`, read on the reply: its RCODE `rcode`, AA flag `aa`
and answer section `an`, for QTYPE `qtype`. -/
def AbsentRows (P : Dns.Zone × Fin (2 ^ 16) × List Dns.RR) (qtype rcode : U16) (aa : Bool)
    (an : List Dns.RR) (n : Dns.Name) (minimalAny : Bool := false) : Prop :=
  ¬ P.1.NameExists P.2.1 P.2.2 n → ¬ P.1.DnameMatch P.2.1 P.2.2 n →
    ((∃ src, Dns.WildcardSource P.1 P.2.1 P.2.2 n src ∧
        (qtype.val = Dns.RRType.cname ∨ qtype.val = Dns.RRType.any ∨
          (¬ ∃ c ∈ P.2.2, c.rclass = P.2.1 ∧ Dns.Name.Equiv c.name src ∧ c.type.val = Dns.RRType.cname) ∨
          Dns.BesideCnameAnswers P.2.1 P.2.2 qtype.val src)) →
      rcode ≠ responder.write.NXDOMAIN) ∧
    (∀ src, Dns.WildcardSource P.1 P.2.1 P.2.2 n src → rcode = responder.write.NOERROR →
      if minimalAny && qtype.val == Dns.RRType.any then
        (∃ a ∈ P.2.2, a.rclass = P.2.1 ∧ Dns.Name.Equiv a.name src ∧
          (Dns.QuestionSelectsType qtype.val a.type.val ∨ a.type.val = Dns.RRType.cname) ∧
          (a.type.val = Dns.RRType.cname → ¬ Dns.BesideCnameAnswers P.2.1 P.2.2 qtype.val src)) →
        ∃ t, (∃ a ∈ P.2.2, a.rclass = P.2.1 ∧ Dns.Name.Equiv a.name src ∧ a.type.val = t) ∧
          ∀ a ∈ P.2.2, a.rclass = P.2.1 → Dns.Name.Equiv a.name src → a.type.val = t →
            ∃ x ∈ an, Dns.SameRR x { a with «name» := n }
      else
        ∀ a ∈ P.2.2, a.rclass = P.2.1 → Dns.Name.Equiv a.name src →
          (Dns.QuestionSelectsType qtype.val a.type.val ∨ a.type.val = Dns.RRType.cname) →
          (a.type.val = Dns.RRType.cname → ¬ Dns.BesideCnameAnswers P.2.1 P.2.2 qtype.val src) →
          ∃ x ∈ an, Dns.SameRR x { a with «name» := n }) ∧
    (∀ src, Dns.WildcardSource P.1 P.2.1 P.2.2 n src → rcode = responder.write.NOERROR →
      Dns.BesideCnameAnswers P.2.1 P.2.2 qtype.val src →
      ∀ x ∈ an, x.rclass = P.2.1 → Dns.Name.Equiv x.name n → x.type.val ≠ Dns.RRType.cname) ∧
    (∀ src, Dns.WildcardSource P.1 P.2.1 P.2.2 n src → rcode = responder.write.NXDOMAIN →
      qtype.val ≠ Dns.RRType.cname → qtype.val ≠ Dns.RRType.any →
      ∀ c ∈ P.2.2, c.rclass = P.2.1 → Dns.Name.Equiv c.name src → c.type.val = Dns.RRType.cname →
        ∃ x ∈ an, Dns.SameRR x { c with «name» := n }) ∧
    ((¬ ∃ src, Dns.WildcardSource P.1 P.2.1 P.2.2 n src) → rcode = responder.write.NXDOMAIN ∧ aa = true)

theorem noerror_ne_nxdomain : responder.write.NOERROR ≠ responder.write.NXDOMAIN := by
  rw [DnsEffect.Responder.Write.NOERROR_eq, DnsEffect.Responder.Write.NXDOMAIN_eq]; decide

/-- A held zone holds its origin: its SOA is there (`ZoneStructure`). -/
theorem nameExists_origin (MI : responder.Memory M Z R B O S X) {config : responder.Config}
    {s : responder.Server M Z R B O S X} (hg : DnsResponderStore.StoreGood MI config s) (p : Nat)
    (hp : p < (zoneRows MI s).length) {v : Dns.Name}
    (hv : Dns.Name.Equiv v (zoneOf MI s p ((zoneRows MI s)[p]'hp)).1.origin) :
    (zoneOf MI s p ((zoneRows MI s)[p]'hp)).1.NameExists (zoneOf MI s p ((zoneRows MI s)[p]'hp)).2.1
      (zoneOf MI s p ((zoneRows MI s)[p]'hp)).2.2 v := by
  obtain ⟨so, hso⟩ := (DnsResponderStore.zoneStructure_fields.mp
    (hg.zones _ (DnsResponderStore.zoneOf_mem MI s p hp)).zone_structure).soa
  exact DnsResponderSpec.nameExists_iff.mpr ⟨so,
    { mem := hso.mem, rclass := hso.rclass, in_zone := DnsResponderStore.below_of_eqv hso.owner,
      below := DnsResponderStore.below_of_eqv
        (DnsResponderStore.eqv_trans hso.owner (DnsResponderStore.eqv_symm hv)) }⟩

/-- `ds_zone` answers from `best`, or the name is `best`'s origin. -/
theorem ds_zone_cases (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (best : Usize) (qtype : U16) (at_ : Usize) {z : Usize}
    (h : responder.resolve.Server.ds_zone MI s best qtype at_ = ok z) :
    z = best ∨ ∃ child oc st, responder.store.Server.zone MI s best = ok child ∧
      responder.store.Server.octets MI s = ok oc ∧
      MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st ∧
      zones.same_name oc child.origin st at_ = ok true := by
  cases (DnsEffect.Responder.Resolve.ds_zone_effect MI s best qtype at_ z).mp h with
  | notDs _ => exact Or.inl rfl
  | notOrigin _ _ _ _ _ => exact Or.inl rfl
  | walked _ hst hchild hoc hb _ =>
    exact Or.inr ⟨_, _, _, And.intro hchild (And.intro hoc (And.intro hst hb))⟩

/-- The zone `one_name` answers a name from is the held zone `p` that contains
it, unless the zone holds the name. -/
theorem zone_is_p (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {s : responder.Server M Z R B O S X}
    (hg : DnsResponderStore.StoreGood MI config s) (hnest : ZonesNested (dataOf MI s).zones)
    (st : Slice U8) (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (at_ : Usize) (v : Dns.Name) (rest : Dns.Bytes) (hv : Dns.Name.Valid v)
    (hx : (st.val.drop at_.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = v.flat ++ rest)
    (cls qtype : U16) (p : Nat) (hp : p < (zoneRows MI s).length) (hcls : ((zoneRows MI s)[p]'hp).class = cls)
    (hc : (zoneOf MI s p ((zoneRows MI s)[p]'hp)).1.Contains v)
    (hnx : ¬ (zoneOf MI s p ((zoneRows MI s)[p]'hp)).1.NameExists (zoneOf MI s p ((zoneRows MI s)[p]'hp)).2.1
      (zoneOf MI s p ((zoneRows MI s)[p]'hp)).2.2 v)
    {best : Option Usize} (hb : responder.store.Server.best_zone MI s st at_ cls = ok best) :
    ∃ b, best = some b ∧ b.val = p ∧
      ∀ z, responder.resolve.Server.ds_zone MI s b qtype at_ = ok z → z = b := by
  obtain ⟨b, hb', hbv⟩ := best_of_contains MI hlaw hg hnest st at_ v rest hv hx cls p hp hcls hc
  rw [hb', ok.injEq] at hb; subst hb
  refine ⟨b, rfl, hbv, fun z hz => ?_⟩
  rcases ds_zone_cases MI s b qtype at_ hz with e | ⟨child, oc, st', hds⟩
  · exact e
  obtain ⟨hchild, hoc, hst', hsame⟩ := hds
  exfalso
  rw [hst, ok.injEq] at hst'; subst hst'
  have hgw := hg.toW MI none
  have hbz : b.val < s.zones_len.val := by
    rw [← DnsResponderStore.zoneRows_length MI hgw]; omega
  obtain ⟨hzl, hzr⟩ := DnsResponderStore.zone_view MI hlaw hgw b hbz
  rw [hzr, ok.injEq] at hchild; subst hchild
  obtain ⟨oc', hoc', hov⟩ := DnsResponderStore.octets_ok MI hlaw s
  rw [hoc', ok.injEq] at hoc; subst hoc
  have hm := origin_at MI (hg.toW MI none) b.val hzl
  have hd := DnsResponderStore.drop_of_nameAt oc' hov hm
  obtain ⟨res, hres, hiff⟩ := DnsEngineNames.zones_same_name_rfc oc' st _ at_ _ v _ rest hm.1 hv hd hx
  rw [hsame, ok.injEq] at hres; subst hres
  have heq := hiff.mp rfl
  subst hbv
  exact hnx (nameExists_origin MI hg b.val hzl (DnsResponderStore.eqv_symm heq))

theorem one_name_keeps (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    (hg : DnsResponderStore.StoreGood MI config s)
    (_hstg : ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st → rp.staged.val ≤ st.length)
    (at_ len : Usize) (hn : NameIn MI s rp at_ len) (first : Bool) (ask : responder.Ask) {r s' rp'}
    (h : responder.resolve.Server.one_name MI s rp at_ len first ask = ok (r, s', rp')) :
    Keeps MI 0 s s' ∧ rp'.qtype = rp.qtype ∧ rp'.qclass = rp.qclass ∧ rp'.any = rp.any := by
  obtain ⟨Ls, hLs⟩ := stageLen_of MI hlaw s
  have hrd : RowsShort MI s := by
    intro i row hi hrec
    obtain ⟨hil, y, hrec', hrow⟩ := DnsResponderStore.row_view MI hlaw (hg.toW MI none) i hi
    rw [hrec, ok.injEq] at hrec'; subst hrec'
    have h16 : (2 : Nat) ^ 16 = 65536 := by norm_num
    have := hrow.rdlen
    rw [h16] at this; omega
  obtain ⟨m, hmv, hml, hmat⟩ := hn
  obtain ⟨st, _, hLw11⟩ := hlaw.stage s.arenas.stage; have hst := hLw11.as_ref
  have h1 := at_len (hmat st hst) (DnsResponderLookupExact.flat_pos m)
  have h2 : (wireOf (st.val.take rp.staged.val)).length ≤ st.length := by
    rw [wireOf_length, List.length_take]; simp only [Slice.length]; omega
  have hL := hLs st hst
  have hm255 : m.flat.length ≤ 255 := by rw [Dns.Wire.length_flat]; exact hmv.2
  obtain ⟨hmv', -⟩ := one_name_moves MI hlaw 0 Ls s rp at_ len first ask (Nat.zero_le _) hLs hrd
    ⟨by omega, by omega⟩ h
  exact ⟨hmv'.keeps, hmv'.qtype, hmv'.qclass, hmv'.any⟩

/-- The names `Server::follow` answers in a walk, each at a call that is not
a CNAME loop: the first name, or one of a later call. -/
inductive Visits (MI : responder.Memory M Z R B O S X) (ask : responder.Ask) :
    responder.Server M Z R B O S X → responder.write.Reply → Usize → Usize → Bool →
      responder.Server M Z R B O S X → responder.write.Reply → Dns.Name → Prop
  | here {s rp at_ len first s' rp' v} : Follows MI ask s rp at_ len first s' rp' → NameIs MI s rp at_ len v →
      (first = true ∨ responder.resolve.Server.followed MI s rp at_ = ok false) →
      Visits MI ask s rp at_ len first s' rp' v
  | later {s rp at_ len first s1 rp1 a l s' rp' v} :
      responder.resolve.Server.one_name MI s rp at_ len first ask = ok (.Ok (.Next a l), s1, rp1) →
      Visits MI ask s1 rp1 a l false s' rp' v → Visits MI ask s rp at_ len first s' rp' v

theorem ag_good {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}
    {ph : responder.resolve.Part} {A0 : List Dns.RR} {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} (h : AG MI config held ph A0 s rp) : DnsResponderStore.StoreGood MI config s := by
  obtain ⟨A, hA, -⟩ := h; exact hA.good

/-- The answer section a step leaves, `L1`, is at the front of the final
one. -/
theorem final_prefix (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} (ask : responder.Ask)
    {s1 : responder.Server M Z R B O S X} {rp1 : responder.write.Reply} {a l : Usize}
    {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply} {L1 L' : Secs}
    (hf : Follows MI ask s1 rp1 a l false s' rp') (hI : Inv MI config held .Answer s1 rp1)
    (hb1 : Built MI s1 rp1 L1) (hn : NameIn MI s1 rp1 a l) (hrc : rp1.rcode = responder.write.NOERROR)
    (hb' : Built MI s' rp' L') : L1.an <+: L'.an := by
  have hAI12 := hI; have g := hAI12.good; have d := hAI12.data; obtain ⟨L, hR314⟩ := hAI12.rows; have hb := hR314.built; have hf1 := hR314.allFrom; have ho := hR314.isOpen
  have e := built_unique hb hb1
  subst e
  obtain ⟨A', hA', hp⟩ :=
    follows_ag MI hlaw ask hf (A0 := L.an) ⟨L.an, {
      good := g,
      data := d,
      rows := ⟨L, { built := hb, allFrom := hf1, isOpen := ho, an := rfl }⟩ }, List.prefix_refl _⟩ hn hrc
  obtain ⟨L'', hR''⟩ := hA'.rows
  have e2 := built_unique hR''.built hb'
  subst e2
  rw [hR''.an]; exact hp

/-- `AbsentRows` at the name `v` of one `one_name` call that is not a CNAME
loop, for the held zone `p` of the query's class that contains `v`: the
call takes the `absent` branch when `v` does not exist in `p` and is below
no DNAME there, and its wildcard or NXDOMAIN stays in the final reply. -/
theorem step_rows (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A0 : List Dns.RR} (ask : responder.Ask)
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {at_ len : Usize} {first : Bool}
    {v : Dns.Name} (hI : AG MI config held .Answer A0 s rp) (hm : NameIs MI s rp at_ len v)
    (hrc : rp.rcode = responder.write.NOERROR) (haa : first = false → rp.aa = true)
    (hnl : first = true ∨ responder.resolve.Server.followed MI s rp at_ = ok false)
    (hnc : first = true → ∀ A, AInv MI config held .Answer A s rp → ∀ x ∈ A, x.type.val ≠ Dns.RRType.cname)
    (hnest : ZonesNested (dataOf MI s).zones)
    {w : responder.resolve.Step} {s1 : responder.Server M Z R B O S X} {rp1 : responder.write.Reply}
    (h1 : responder.resolve.Server.one_name MI s rp at_ len first ask = ok (.Ok w, s1, rp1))
    {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (hw : w = .Done ∨ ∃ a l, w = .Next a l)
    (hfin : w = .Done → s' = s1 ∧ rp' = rp1)
    (hcont : ∀ a l, w = .Next a l → Follows MI ask s1 rp1 a l false s' rp')
    (L' : Secs) (hb' : Built MI s' rp' L')
    (p : Nat) (hp : p < (zoneRows MI s).length) (hcls : ((zoneRows MI s)[p]'hp).class = rp.qclass)
    (hc : (zoneOf MI s p ((zoneRows MI s)[p]'hp)).1.Contains v) :
    AbsentRows (zoneOf MI s p ((zoneRows MI s)[p]'hp)) rp.qtype rp'.rcode rp'.aa L'.an v (isFirst rp.any) := by
  intro hnx hdm
  have hg := ag_good hI
  have hgw := hg.toW MI none
  obtain ⟨st, _, hLw12⟩ := hlaw.stage s.arenas.stage; have hst := hLw12.as_ref
  obtain ⟨rest, hrest⟩ := drop_of_at (hm.2.2 st hst)
  have hfaa : (first || rp.aa) = true := by cases first <;> simp [haa]
  obtain ⟨hk1, -, -, -⟩ := one_name_keeps MI hlaw hg (ag_staged_le hI) at_ len hm.nameIn first ask h1
  have key : ∀ {best : Option Usize}, responder.store.Server.best_zone MI s st at_ rp.qclass = ok best →
      ∃ b, best = some b ∧ b.val = p ∧
        ∀ z, responder.resolve.Server.ds_zone MI s b rp.qtype at_ = ok z → z = b :=
    fun hb => zone_is_p MI hlaw hg hnest st hst at_ v rest hm.1 hrest rp.qclass rp.qtype p hp hcls hc hnx hb
  have hcase := one_name_cases MI s rp at_ len first ask h1 w rfl
  have hst_eq : ∀ {st'}, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st' → st' = st :=
    fun h => by rw [hst, ok.injEq] at h; exact h.symm
  have hoccx : ∀ (z : Usize), z.val = p → Occupied MI s z v → False := by
    intro z hzp ho
    subst hzp
    exact hnx ((occupied_iff MI hg z hp v).mp ho)
  cases hcase with
  | loop hf hb =>
    rcases hnl with h | h
    · rw [hf] at h; cases h
    · rw [h, ok.injEq] at hb; cases hb
  | @outsideFirst st' _ _ hf hst' hbz hout =>
    have e := hst_eq hst'; subst st'
    obtain ⟨b, hb, -⟩ := key hbz; cases hb
  | @outsideLater st' hf hb hst' hbz =>
    have e := hst_eq hst'; subst st'
    obtain ⟨b, hb, -⟩ := key hbz; cases hb
  | @referral st' best z cut _ _ _ hnl' hst' hbz hz hcut hat hnds href =>
    have e := hst_eq hst'; subst st'
    obtain ⟨b, hbe, hbv, hds⟩ := key hbz
    cases hbe
    have := hds _ hz; subst this; subst hbv
    have hzb : z.val < s.zones_len.val := by rw [← DnsResponderStore.zoneRows_length MI hgw]; exact hp
    cases cut_none_of_contains MI hlaw hg _ hzb st at_ v rest hm.1 hrest hp hc hcut
  | @dsNode st' best z cut _ _ _ hnl' hst' hbz hz hcut hat hq hnode =>
    have e := hst_eq hst'; subst st'
    obtain ⟨b, hbe, hbv, hds⟩ := key hbz
    cases hbe
    have := hds _ hz; subst this; subst hbv
    have hzb : z.val < s.zones_len.val := by rw [← DnsResponderStore.zoneRows_length MI hgw]; exact hp
    cases cut_none_of_contains MI hlaw hg _ hzb st at_ v rest hm.1 hrest hp hc hcut
  | @node st' best z _ _ _ hnl' hst' hbz hz hcut hex hnode =>
    have e := hst_eq hst'; subst st'
    obtain ⟨b, hbe, hbv, hds⟩ := key hbz
    cases hbe
    have := hds _ hz; subst this
    obtain ⟨o, ho, hex⟩ := (DnsEffect.Responder.Store.exists_at_effect MI s _ st at_ true).mp hex
    cases o with
    | none => simp at hex
    | some c =>
      obtain ⟨hj, y, hfas⟩ := first_at_some MI hlaw hg _ st at_ none v rest hm.1 hrest c ho
      have hy := hfas.rr_eq; have hzc := hfas.zone_eq; have hyv := hfas.name_equiv
      exact (hoccx _ hbv ⟨c.val, hj, y,
        { rr := hy, zone := (by rw [hzc]), below := DnsResponderStore.below_of_eqv hyv }⟩).elim
  | @ent st' best z _ _ hnl' hst' hbz hz hcut hex hne hneg =>
    have e := hst_eq hst'; subst st'
    obtain ⟨b, hbe, hbv, hds⟩ := key hbz
    cases hbe
    have := hds _ hz; subst this
    exact (hoccx _ hbv ((name_exists_occ MI hlaw hgw _ st at_ v rest hm.1 hrest hne).mp rfl)).elim
  | @dname st' best z d _ _ _ hnl' hst' hbz hz hcut hex hne hda hdn =>
    have e := hst_eq hst'; subst st'
    obtain ⟨b, hbe, hbv, hds⟩ := key hbz
    cases hbe
    have := hds _ hz; subst this; subst hbv
    obtain ⟨hj, y, hdas⟩ := dname_above_some MI hlaw hg _ st at_ v rest hm.1 hrest _ hda
    have hy := hdas.rr_eq; have hzd := hdas.zone_eq; have hk := hdas.kind_dname; have hbl := hdas.at_or_below
    have hne' := hdas.ne_name
    have hmem : y ∈ (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hp)).2.2 :=
      (DnsResponderStore.mem_zoneRRs MI s z.val y).mpr ⟨_, hj, by rw [hzd], hy⟩
    obtain ⟨hcl, hor⟩ := zone_rr_facts MI hg z.val hp y hmem
    have hty : y.type.val = 39 := by
      obtain ⟨hty, -, -⟩ := DnsResponderStore.rrOf_fields hy
      rw [hty, DnsResponderStore.fin16_val, hk, DnsResponderStore.DNAME_val]
    exact (hdm ⟨y, hmem, hcl, And.intro hty (And.intro hor (And.intro hbl hne'))⟩).elim
  | @absent st' best z _ _ _ hnl' hst' hbz hz hcut hex hne hda habs =>
    have e := hst_eq hst'; subst st'
    obtain ⟨b, hbe, hbv, hds⟩ := key hbz
    cases hbe
    have := hds _ hz; subst this; subst hbv
    have hzb : z.val < s.zones_len.val := by rw [← DnsResponderStore.zoneRows_length MI hgw]; exact hp
    obtain ⟨A, hA, hpA⟩ := hI
    have hA' : AInv MI config held .Answer A s { rp with aa := first || rp.aa } :=
      hA.head rp.rcode (first || rp.aa) rp.blocked
    have hout := absent_spec MI hlaw hA' hrc z hzb at_ len v hm ask habs
    have hsrc := absentOut_source MI hg z hp hc hnx hout
    -- the rows at the wildcard's name, as RRs of the zone
    have hat : ∀ (wanted : U16) (cn : Bool) (src : Dns.Name) (a : Dns.RR),
        a ∈ (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hp)).2.2 →
        Dns.Name.Equiv a.name src →
        (Dns.QuestionSelectsType wanted.val a.type.val ∨ (a.type.val = Dns.RRType.cname ∧ cn = true)) →
        ∃ j, AtSrc MI s1 z wanted cn src j a := by
      intro wanted cn src a ha han hsel
      obtain ⟨j, hj, hjz, hjr⟩ := (DnsResponderStore.mem_zoneRRs MI s z.val a).mp ha
      exact ⟨j, AtSrc.keeps hk1 { lt := hj, rr := hjr, zone := UScalar.eq_of_val_eq hjz, owner := han, sel := hsel }⟩
    have hmemsrc : ∀ (wanted : U16) (cn : Bool) (src : Dns.Name) j y, AtSrc MI s1 z wanted cn src j y →
        y ∈ (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hp)).2.2 ∧
          y.rclass = (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hp)).2.1 ∧ Dns.Name.Equiv y.name src := by
      intro wanted cn src j y hy
      have hy' := AtSrc.keeps' hk1 hy
      have hmem := hy'.mem_zone
      exact ⟨hmem, (zone_rr_facts MI hg z.val hp y hmem).1, hy'.owner⟩
    -- no CNAME of the answer so far is owned by `v` (the walk's loop check)
    have hfresh : ∀ x ∈ A, x.type.val = Dns.RRType.cname → ¬ Dns.Name.Equiv x.name v := by
      intro x hx h5 hxv
      rcases hnl with hf | hfol
      · exact hnc hf A hA x hx h5
      · have := (DnsResponderLookupExact.followed_spec MI hlaw hA at_ v hm.1 hm.2.2 hfol).mpr ⟨x, hx, h5, hxv⟩
        cases this
    rcases hsrc with ⟨src, hws, hcw⟩ | ⟨hnone, hnxo⟩
    · obtain ⟨wanted, cn, hans, hcn, hwo⟩ := hcw
      have hbes := DnsResponderLookupExact.besideAt_iff MI hg z hp wanted src
      -- the wildcard's CNAME is followed exactly when no RRset of `wanted` is beside it
      have hcf : Dns.BesideCnameAnswers (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hp)).2.1
          (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hp)).2.2 wanted.val src → cn = false := by
        intro hB
        cases hc : cn
        · rfl
        · exact absurd (hbes.mpr hB) (hcn.mp hc)
      have hct' : ¬ Dns.BesideCnameAnswers (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hp)).2.1
          (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hp)).2.2 wanted.val src → cn = true :=
        fun hnb => hcn.mpr fun hB => hnb (hbes.mp hB)
      rcases hw with rfl | ⟨a, l, rfl⟩
      · obtain ⟨rfl, rfl⟩ := hfin rfl
        obtain ⟨L1, w1⟩ := hwo.1 rfl
        have hb1 := w1.built; have hrc1 := w1.rcode; have hwa := w1.wildAn; have hcopy := w1.covered
        have e := built_unique hb1 hb'
        subst e
        refine ⟨fun _ => by rw [hrc1]; exact noerror_ne_nxdomain, fun src' hws' _ => ?_, fun src' hws' _ hB x hx hxc hxn => ?_, And.intro (fun src' hws' hnx' => absurd (hrc1 ▸ hnx') noerror_ne_nxdomain) (fun hno => absurd ⟨src, hws⟩ hno)⟩
        · rw [wildcardSource_unique hws' hws]
          split
          · rename_i hmin
            simp only [Bool.and_eq_true, beq_iff_eq] at hmin
            obtain ⟨hfirst0, hanyv⟩ := hmin
            have hfirst : rp.any = .First := by cases ha : rp.any <;> simp [isFirst, ha] at hfirst0 ⊢
            have hany : rp.qtype = responder.resolve.ANY :=
              UScalar.eq_of_val_eq (by rw [hanyv, DnsResponderLookupNegative.ANY_val]; rfl)
            rintro ⟨a, ha, -, han, -, -⟩
            rcases hans.2 hfirst hany with ⟨-, hnone'⟩ | ⟨r0, hr0, y0, hy0, hr0z, hy0n, hr0k⟩
            · exfalso
              obtain ⟨j, hj, hjz, hjr⟩ := (DnsResponderStore.mem_zoneRRs MI s z.val a).mp ha
              exact hnone' _ (List.getElem_mem hj) a hjr (UScalar.eq_of_val_eq hjz) han
            · obtain ⟨j0, hj0, rfl⟩ := List.getElem_of_mem hr0
              have hy0m : y0 ∈ (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hp)).2.2 :=
                (DnsResponderStore.mem_zoneRRs MI s z.val y0).mpr ⟨j0, hj0, by rw [hr0z], hy0⟩
              obtain ⟨hty0, -, -⟩ := DnsResponderStore.rrOf_fields hy0
              have hy0t : y0.type.val = wanted.val := by rw [hty0, DnsResponderStore.fin16_val, hr0k]
              refine ⟨wanted.val, ⟨y0, hy0m, (zone_rr_facts MI hg z.val hp y0 hy0m).1, hy0n, hy0t⟩,
                fun a1 ha1 _ ha1n ha1t => ?_⟩
              obtain ⟨j1, hj1⟩ := hat wanted cn src a1 ha1 ha1n (Or.inl (Or.inl ha1t.symm))
              exact hcopy j1 a1 hj1
          · rename_i hnot
            have hwq : wanted = rp.qtype := by
              apply hans.1
              cases ha : rp.any
              · exact Or.inl rfl
              · right
                intro hq
                apply hnot
                rw [ha, hq, DnsResponderLookupNegative.ANY_val]; rfl
            subst hwq
            intro a ha hac han hsel hnb
            obtain ⟨j, hj⟩ := hat rp.qtype cn src a ha han (by
              rcases hsel with hs | hs
              · exact Or.inl hs
              · exact Or.inr ⟨hs, hct' (hnb hs)⟩)
            exact hcopy j a hj
        · rw [wildcardSource_unique hws' hws] at hB
          have hne255 : rp.qtype ≠ responder.resolve.ANY := fun h =>
            (DnsResponderLookupNegative.beside_ne hB.1).2 (by rw [h, DnsResponderLookupNegative.ANY_val]; rfl)
          have hwq : wanted = rp.qtype := hans.1 (Or.inr hne255)
          subst hwq
          have hf := hcf hB
          obtain ⟨N, hN, hNs⟩ := hwa
          rw [hN] at hx
          rcases List.mem_append.mp hx with hx | hx
          · exact fun h5 => hfresh x hx h5 hxn
          · obtain ⟨j, y, hy, rfl⟩ := hNs x hx
            rcases hy.sel with hs | ⟨-, hc⟩
            · intro h5
              have e := DnsResponderLookupNegative.beside_selects hB.1 hs
              have h5' : y.type.val = Dns.RRType.cname := h5
              rw [e] at h5'
              exact (DnsResponderLookupNegative.beside_ne hB.1).1 h5'
            · rw [hf] at hc; cases hc
      · obtain ⟨t, L1, w1⟩ := hwo.2 a l rfl
        have hn1 := w1.nameAt; have hI1 := w1.inv; have hb1 := w1.built; have hrc1 := w1.rcode
        have hcopy := w1.covered; have hq5 := w1.ne_cname; have hq255 := w1.ne_any
        have hne255 : rp.qtype ≠ responder.resolve.ANY := fun h =>
          hq255 (by rw [h, DnsResponderLookupNegative.ANY_val])
        have hwq : wanted = rp.qtype := hans.1 (Or.inr hne255)
        subst hwq
        obtain ⟨j0, y0, hcr⟩ := w1.row
        have hat0 := hcr.atSrc; have hy05 := hcr.isCname
        have hpre := final_prefix MI hlaw ask (hcont a l rfl) hI1 hb1 hn1.nameIn hrc1 hb'
        have hcopy' : ∀ j y, AtSrc MI s1 z rp.qtype cn src j y → ∃ x ∈ L'.an, Dns.SameRR x { y with «name» := v } :=
          fun j y hy => by
            obtain ⟨x, hx, hxs⟩ := hcopy j y hy
            exact ⟨x, hpre.subset hx, hxs⟩
        -- the CNAME followed: the switch is on, so no QTYPE RRset is beside it
        have hnb : ¬ Dns.BesideCnameAnswers (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hp)).2.1
            (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hp)).2.2 rp.qtype.val src := by
          intro hB
          have hf := hcf hB
          rcases hat0.sel with hs | ⟨-, hc⟩
          · have e := DnsResponderLookupNegative.beside_selects hB.1 hs
            have h5' : y0.type.val = Dns.RRType.cname := hy05
            rw [e] at h5'
            exact (DnsResponderLookupNegative.beside_ne hB.1).1 h5'
          · rw [hf] at hc; cases hc
        have hcond : (isFirst rp.any && (rp.qtype.val == Dns.RRType.any)) = false := by
          have hbn : (rp.qtype.val == Dns.RRType.any) = false := beq_false_of_ne hq255
          simp only [hbn, Bool.and_false]
        refine ⟨fun ⟨src', hws', hor⟩ => ?_, fun src' hws' _ => ?_, fun src' hws' _ hB => ?_, And.intro (fun src' hws' _ _ _ c hcm hcc hcn hct => ?_) (fun hno => absurd ⟨src, hws⟩ hno)⟩
        · rw [wildcardSource_unique hws' hws] at hor
          rcases hor with h5 | h255 | hnoc | hB
          · exact absurd h5 hq5
          · exact absurd h255 hq255
          · obtain ⟨hmem, hcl, hyn⟩ := hmemsrc rp.qtype cn src j0 y0 hat0
            exact absurd ⟨y0, hmem, hcl, And.intro hyn hy05⟩ hnoc
          · exact absurd hB hnb
        · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
          intro a ha hac han hsel _
          rw [wildcardSource_unique hws' hws] at han
          obtain ⟨j, hj⟩ := hat rp.qtype cn src a ha han (by
            rcases hsel with hs | hs
            · exact Or.inl hs
            · exact Or.inr ⟨hs, hct' hnb⟩)
          exact hcopy' j a hj
        · rw [wildcardSource_unique hws' hws] at hB
          exact absurd hB hnb
        · rw [wildcardSource_unique hws' hws] at hcn
          obtain ⟨j, hj⟩ := hat rp.qtype cn src c hcm hcn (Or.inr ⟨hct, hct' hnb⟩)
          exact hcopy' j c hj
    · rcases hw with rfl | ⟨a, l, rfl⟩
      · obtain ⟨rfl, rfl⟩ := hfin rfl
        obtain ⟨-, hrc1, haa1⟩ := hnxo.1 rfl
        refine ⟨fun ⟨src, hws, _⟩ => absurd ⟨src, hws⟩ hnone, fun src hws => absurd ⟨src, hws⟩ hnone, fun src hws => absurd ⟨src, hws⟩ hnone, And.intro (fun src hws => absurd ⟨src, hws⟩ hnone) (fun _ => ⟨hrc1, by rw [haa1]; exact hfaa⟩)⟩
      · exact absurd rfl (hnxo.2 a l)

/-- `AbsentRows` at every name a completed walk visits (not as a CNAME
loop), in the final reply, for the held zone of the query's class that
contains it. -/
theorem visit_rows (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} (ask : responder.Ask)
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {at_ len : Usize} {first : Bool}
    {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply} {v : Dns.Name}
    (hv : Visits MI ask s rp at_ len first s' rp' v) :
    ∀ (A0 : List Dns.RR), AG MI config held .Answer A0 s rp → NameIn MI s rp at_ len →
      rp.rcode = responder.write.NOERROR → (first = false → rp.aa = true) →
      (first = true → ∀ A, AInv MI config held .Answer A s rp → ∀ x ∈ A, x.type.val ≠ Dns.RRType.cname) →
      ∀ L', Built MI s' rp' L' →
      ∀ p (hp : p < (zoneRows MI s).length), ((zoneRows MI s)[p]'hp).class = rp.qclass →
        (zoneOf MI s p ((zoneRows MI s)[p]'hp)).1.Contains v →
        AbsentRows (zoneOf MI s p ((zoneRows MI s)[p]'hp)) rp.qtype rp'.rcode rp'.aa L'.an v (isFirst rp.any) := by
  induction hv with
  | here hf hm hnl =>
    intro A0 hI hn hrc haa hnc L' hb' p hp hcls hc
    have hnest : ZonesNested (dataOf MI _).zones := DnsResponderStore.StoreGood.zonesNested MI (ag_good hI)
    cases hf with
    | done h1 =>
      exact step_rows MI hlaw ask hI hm hrc haa hnl hnc hnest h1 (Or.inl rfl) (fun _ => ⟨rfl, rfl⟩)
        (fun a l h => by cases h) L' hb' p hp hcls hc
    | next h1 hf' =>
      exact step_rows MI hlaw ask hI hm hrc haa hnl hnc hnest h1 (Or.inr ⟨_, _, rfl⟩) (fun h => by cases h)
        (fun a l h => by cases h; exact hf') L' hb' p hp hcls hc
  | later h1 hv' ih =>
    intro A0 hI hn hrc haa hnc L' hb' p hp hcls hc
    rename_i s0 rp0 at0 len0 first0 s1 rp1 a l s'' rp'' v0
    obtain ⟨g1, rc1, aa1, hn1⟩ := (one_name_ag MI hlaw hI _ _ hn hrc _ ask h1).2 _ _ rfl
    obtain ⟨hk, hqt, hqc, hany⟩ := one_name_keeps MI hlaw (ag_good hI) (ag_staged_le hI) _ _ hn _ ask h1
    have haa1 : rp1.aa = true := by rw [aa1]; cases first0 <;> simp [haa]
    obtain ⟨t, t2, hkeep1⟩ := hk; obtain rfl := hkeep1.eq
    have := ih A0 g1 hn1 rc1 (fun _ => haa1) (fun h => by cases h) L' hb' p hp (by rw [hqc]; exact hcls) hc
    rw [hqt, hany] at this
    exact this

/-! ## The SOA a negative answer carries, against the zone's SOAs -/

theorem sameRR_symm' {a b : Dns.RR} (h : Dns.SameRR a b) : Dns.SameRR b a := by
  have hs := DnsResponderStore.sameRRSet_iff.mp h.1
  exact ⟨DnsResponderStore.sameRRSet_iff.mpr
    { owner := DnsResponderStore.eqv_symm hs.owner, rclass := hs.rclass.symm, type := hs.type.symm,
      covered := hs.covered.symm, nxt := fun h30 => (hs.nxt (hs.type ▸ h30)).symm }, h.2.symm⟩

theorem sameRR_trans' {a b c : Dns.RR} (h1 : Dns.SameRR a b) (h2 : Dns.SameRR b c) : Dns.SameRR a c := by
  have ha := DnsResponderStore.sameRRSet_iff.mp h1.1
  have hb := DnsResponderStore.sameRRSet_iff.mp h2.1
  exact ⟨DnsResponderStore.sameRRSet_iff.mpr
    { owner := DnsResponderStore.eqv_trans ha.owner hb.owner, rclass := ha.rclass.trans hb.rclass,
      type := ha.type.trans hb.type, covered := ha.covered.trans hb.covered,
      nxt := fun h30 => (ha.nxt h30).trans (hb.nxt (ha.type ▸ h30)) }, h1.2.trans h2.2⟩

theorem sameRR_ttl (y : Dns.RR) (t : Fin (2 ^ 32)) : Dns.SameRR y { y with ttlRaw := t } :=
  ⟨DnsResponderStore.sameRRSet_iff.mpr
    { owner := DnsResponderStore.eqv_refl _, rclass := rfl, type := rfl, covered := rfl, nxt := fun _ => rfl },
    rfl⟩

/-- A held zone's apex is in the zone: its cuts are strictly below it. -/
theorem contains_apex (MI : responder.Memory M Z R B O S X) {config : responder.Config}
    {s : responder.Server M Z R B O S X} (hg : DnsResponderStore.StoreGood MI config s) (p : Nat)
    (hp : p < (zoneRows MI s).length) {n : Dns.Name}
    (hn : Dns.Name.Equiv n (zoneOf MI s p ((zoneRows MI s)[p]'hp)).1.origin) :
    (zoneOf MI s p ((zoneRows MI s)[p]'hp)).1.Contains n := by
  have hcuts := (hg.zones _ (DnsResponderStore.zoneOf_mem MI s p hp)).cuts_ok
  refine ⟨DnsResponderStore.below_of_eqv hn, fun c hc hb => ?_⟩
  have hco := (hcuts c hc).below; have hne := (hcuts c hc).ne_origin
  have h1 : Dns.Name.AtOrBelow (zoneOf MI s p ((zoneRows MI s)[p]'hp)).1.origin c :=
    DnsResponderStore.below_congr hn (DnsResponderStore.eqv_refl _) hb
  have hco' : Dns.Name.canon (zoneOf MI s p ((zoneRows MI s)[p]'hp)).1.origin <:+ Dns.Name.canon c := hco
  have h1' : Dns.Name.canon c <:+ Dns.Name.canon (zoneOf MI s p ((zoneRows MI s)[p]'hp)).1.origin := h1
  exact hne (List.IsSuffix.eq_of_length h1' (le_antisymm h1'.length_le hco'.length_le))

/-- The RR of a held zone's SOA row is owned by the zone's origin. -/
theorem soa_name (MI : responder.Memory M Z R B O S X) {config : responder.Config}
    {s : responder.Server M Z R B O S X} (hg : DnsResponderStore.StoreGood MI config s) (z : Nat)
    (hzl : z < (zoneRows MI s).length)
    (hsl : ((zoneRows MI s)[z]'hzl).soa.val < (recordRows MI s).length) {y : Dns.RR}
    (hy : rrOf (octetsOf MI s) ((recordRows MI s)[((zoneRows MI s)[z]'hzl).soa.val]'hsl) = some y) :
    y.name = (zoneOf MI s z ((zoneRows MI s)[z]'hzl)).1.origin := by
  obtain ⟨rs, _hs⟩ := (hg.zoneRowsOk z hzl).soa
  have hrs := _hs.row_eq; have hown := _hs.owner_eq; have hownl := _hs.owner_len_eq
  have hrs' : (recordRows MI s)[((zoneRows MI s)[z]'hzl).soa.val]'hsl = rs :=
    Option.some.inj ((List.getElem?_eq_getElem hsl).symm.trans hrs)
  obtain ⟨y', hy'⟩ := hg.rows _ (List.getElem_mem hsl)
  have e : y' = y := by rw [hy'.rr] at hy; exact Option.some.inj hy
  subst e
  have h1 := hy'.owner
  rw [hrs', hown, hownl] at h1
  have h2 := origin_at MI (hg.toW MI none) z hzl
  have := (DnsResponderStore.nameAt_of h1).symm.trans (DnsResponderStore.nameAt_of h2)
  exact Option.some.inj this

/-- The MINIMUM of SOA RDATA, `none` for other RDATA. -/
def soaMinimum : Dns.RData → Option (Fin (2 ^ 32))
  | .soa (minimum := m) .. => some m
  | _ => none

theorem soaMinimum_canon (r : Dns.RData) : soaMinimum r.canon = soaMinimum r := by
  cases r <;> rfl

/-- `r` is SOA RDATA with MINIMUM `minimum`. -/
inductive SoaOf (r : Dns.RData) (minimum : Fin (2 ^ 32)) : Prop
  | mk {mname rname : Dns.Name} {serial refresh retry expire : Fin (2 ^ 32)}
      (eq : r = .soa mname rname serial refresh retry expire minimum)

theorem soaOf_of_minimum {r : Dns.RData} {m : Fin (2 ^ 32)} (h : soaMinimum r = some m) : SoaOf r m := by
  cases r <;> simp [soaMinimum] at h
  subst h
  exact .mk rfl

/-- `source` is an SOA of MINIMUM `minimum` (some SOA fields), and `sent` is
the same RR with TTL `min SOA.TTL (ttlClamp MINIMUM)`. -/
inductive SoaMatch (source sent : Dns.RR) : Prop
  | mk {mname rname : Dns.Name} {serial refresh retry expire minimum : Fin (2 ^ 32)}
      (rdata : source.rdata = .soa mname rname serial refresh retry expire minimum)
      (same : Dns.SameRR source sent) (ttl : sent.ttlRaw.val = min source.ttl (Dns.ttlClamp minimum.val))

/-- The SOA `negative_soa` sends, `sent`, against every SOA of the zone at
its origin, `source`: `source` has the SOA's fields with the same MINIMUM,
`sent` is the same RR (one SOA per zone, `ZoneStructure`), and its TTL is
the lesser of `source`'s TTL (one per RRSet, RFC 2181 5.2) and the clamped
MINIMUM: the conclusion of `Dns.NegativeSoaTtl` (RFC 2308 3). -/
theorem soa_sent (MI : responder.Memory M Z R B O S X) {config : responder.Config}
    {s : responder.Server M Z R B O S X} (hg : DnsResponderStore.StoreGood MI config s) (p : Nat)
    (hp : p < (zoneRows MI s).length) {y : Dns.RR}
    (hy : y ∈ (zoneOf MI s p ((zoneRows MI s)[p]'hp)).2.2) (hyt : y.type.val = Dns.RRType.soa)
    (hyn : Dns.Name.Equiv y.name (zoneOf MI s p ((zoneRows MI s)[p]'hp)).1.origin)
    {mn rn : Dns.Name} {ser rf rt ex mi : Fin (2 ^ 32)} (hyr : y.rdata = .soa mn rn ser rf rt ex mi)
    {sent : Dns.RR} (hsent : sent = { y with ttlRaw := sent.ttlRaw })
    (httl : sent.ttlRaw.val = min y.ttl (Dns.ttlClamp mi.val)) :
    ∀ source ∈ (zoneOf MI s p ((zoneRows MI s)[p]'hp)).2.2, source.type.val = Dns.RRType.soa →
      Dns.Name.Equiv source.name (zoneOf MI s p ((zoneRows MI s)[p]'hp)).1.origin →
      SoaMatch source sent := by
  intro source hs hst hsn
  obtain ⟨s0, hsoa0⟩ := (DnsResponderStore.zoneStructure_fields.mp
    (hg.zones _ (DnsResponderStore.zoneOf_mem MI s p hp)).zone_structure).soa
  have huniq := hsoa0.unique
  have hfy := zone_rr_facts MI hg p hp y hy
  have hfs := zone_rr_facts MI hg p hp source hs
  have h0s := huniq source hs (contains_apex MI hg p hp hsn) hfs.1 hst
  have h0y := huniq y hy (contains_apex MI hg p hp hyn) hfy.1 hyt
  have hsy : Dns.SameRR source y := sameRR_trans' (sameRR_symm' h0s) h0y
  have hmin : soaMinimum source.rdata = some mi := by
    rw [← soaMinimum_canon, hsy.2, soaMinimum_canon, hyr]; rfl
  have held : ∀ x ∈ (zoneOf MI s p ((zoneRows MI s)[p]'hp)).2.2, x ∈ (dataOf MI s).held := by
    intro x hx
    obtain ⟨j, hj, -, hjr⟩ := (DnsResponderStore.mem_zoneRRs MI s p x).mp hx
    exact held_of_row MI s j hj hjr
  have httl' : y.ttlRaw = source.ttlRaw := hg.ttls y (held y hy) source (held source hs) (sameRR_symm' hsy).1
  have hsame : Dns.SameRR source sent := by rw [hsent]; exact sameRR_trans' hsy (sameRR_ttl y _)
  have httl2 : sent.ttlRaw.val = min source.ttl (Dns.ttlClamp mi.val) := by
    rw [httl]
    unfold Dns.RR.ttl
    rw [httl']
  cases soaOf_of_minimum hmin with
  | mk hr => exact .mk hr hsame httl2

end DnsResponderLookupAbsent

