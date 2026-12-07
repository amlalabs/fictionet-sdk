import DnsEngine.Lemmas.Responder.Lookup.Sets.Passes
import DnsEngine.Lemmas.Responder.Lookup.Exact.Dname
import DnsEngine.Lemmas.Responder.Lookup.Chain.Next
import DnsEngine.Lemmas.Responder.Lookup.Misc.Sections

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupFrame DnsResponderLookupBuilt DnsResponderFinish

namespace DnsResponderLookupSets
variable {M Z R B O S X : Type}

/-! ## The walk: the answer section's RRSets whole (RFC 2181 5.1, 5.3.1) -/

section RWalk

variable (MI : responder.Memory M Z R B O S X) {config : responder.Config} {held : List Dns.RR}
  {qn : Dns.Question}

/-- A SIG or ANY query (RFC 2181 5.3.1). -/
def SigQ (qn : Dns.Question) : Prop := qn.qtype.val = 24 ∨ qn.qtype.val = Dns.RRType.any

/-- What holds before each `one_name` call of the walk, for the answer
section's RRSets: the answer `A` so far, with `RC`. -/
structure RInv (config : responder.Config) (held : List Dns.RR) (qn : Dns.Question) (A : List Dns.RR)
    (m : Dns.Name) (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (at_ len : Usize) :
    Prop where
  ainv : DnsResponderLookupNegative.AInv MI config held .Answer A s rp
  named : DnsResponderLookupNegative.NameIs MI s rp at_ len m
  rcode : rp.rcode = responder.write.NOERROR
  qtype : rp.qtype.val = qn.qtype.val
  qclass : rp.qclass.val = qn.qclass.val
  rc : RC held (SigQ qn) A

/-- What the walk gives once the answer completes. -/
def ROut (held : List Dns.RR) (qn : Dns.Question) (s' : responder.Server M Z R B O S X)
    (rp' : responder.write.Reply) : Prop :=
  ∃ L, Built MI s' rp' L ∧ RC held (SigQ qn) L.an

theorem rOut_of {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply} {A : List Dns.RR}
    {ph : responder.resolve.Part} (hI : DnsResponderLookupNegative.AInv MI config held ph A s' rp')
    (hA : RC held (SigQ qn) A) : ROut MI held qn s' rp' := by
  obtain ⟨L, hB⟩ := hI.toInv.built
  exact ⟨L, hB, by rw [hI.an_eq hB]; exact hA⟩

variable {MI} in
theorem RInv.head {A : List Dns.RR} {m : Dns.Name} {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} {at_ len : Usize} (hR : RInv MI config held qn A m s rp at_ len) (first : Bool) :
    DnsResponderLookupNegative.AInv MI config held .Answer A s { rp with aa := first || rp.aa } :=
  hR.ainv.head rp.rcode (first || rp.aa) rp.blocked

variable {MI} in
theorem RInv.rcS {A : List Dns.RR} {m : Dns.Name} {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} {at_ len : Usize} (hR : RInv MI config held qn A m s rp at_ len) :
    RC (dataOf MI s).held (SigQ qn) A := by
  rw [hR.ainv.data]; exact hR.rc

/-- `RC` against `(dataOf MI s).held` is `RC` against `held`. -/
theorem rc_held {A : List Dns.RR} {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    {ph : responder.resolve.Part} {sig : Prop} (hI : DnsResponderLookupNegative.AInv MI config held ph A s rp)
    {A' : List Dns.RR} (h : RC (dataOf MI s).held sig A') : RC held sig A' := by
  rw [← hI.data]; exact h

/-- No RR of zone `z` at or below a name the zone does not hold. -/
theorem none_below {s : responder.Server M Z R B O S X}
    (hg : StoreGood MI config s) (z : Usize) (hzl : z.val < (zoneRows MI s).length) {m : Dns.Name}
    (hnex : ¬ (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).1.NameExists
      (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.1 (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.2 m) :
    ∀ y ∈ zoneRRs MI s z.val, ¬ Dns.Name.AtOrBelow y.name m := by
  intro y hy hb
  obtain ⟨j, hj, hjz, hjr⟩ := (mem_zoneRRs MI s z.val y).mp hy
  exact hnex ((DnsResponderLookupNegative.nameExists_iff MI hg z.val hzl m).mpr ⟨j, hj, y, { rr := hjr, zone := hjz, below := hb }⟩)

/-- The wildcard copies keep `RC`: each is owned by `m`, of the zone's CLASS. -/
theorem rc_wild {s s1 : responder.Server M Z R B O S X}
    (hg : StoreGood MI config s) {k : Nat} (hk : Keeps MI k s s1) (z : Usize)
    (hzl : z.val < (zoneRows MI s).length) {m : Dns.Name}
    (hc : (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).1.Contains m)
    (hnone : ∀ y ∈ zoneRRs MI s z.val, ¬ Dns.Name.AtOrBelow y.name m) {qtype : U16} {cname : Bool} {src : Dns.Name}
    {sig : Prop} {A an : List Dns.RR} (hA : RC (dataOf MI s).held sig A)
    (hw : DnsResponderLookupNegative.WildAn MI s1 z qtype cname src m A an) : RC (dataOf MI s).held sig an := by
  obtain ⟨N, rfl, hN⟩ := hw
  refine rc_none MI hg z.val hzl hc hnone hA fun a ha => ?_
  obtain ⟨j, y, hat, rfl⟩ := hN a ha
  have hyM : y ∈ zoneRRs MI s z.val := (DnsResponderLookupNegative.AtSrc.keeps' hk hat).mem_zone
  exact ⟨eqv_refl _, (DnsResponderLookupNegative.zone_rr_facts MI hg z.val hzl y hyM).1⟩

/-- The zone `z` of the name `m` staged at `at_`: its octets, and `m` in it. -/
structure RZone (st : Slice U8) (at_ : Usize) (m : Dns.Name) (s : responder.Server M Z R B O S X) (z : Usize) :
    Prop where
  rest : ∃ rest, (st.val.drop at_.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = m.flat ++ rest
  zl : z.val < (zoneRows MI s).length
  zlen : z.val < s.zones_len.val
  cont : (zoneOf MI s z.val ((zoneRows MI s)[z.val]'zl)).1.Contains m

/-- The zone of the name `m` the walk is at, when `cut_of` found no cut. -/
theorem rzone (hlaw : DnsResponderArena.MemoryLawful MI) {A : List Dns.RR} {m : Dns.Name}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {at_ len : Usize}
    (hR : RInv MI config held qn A m s rp at_ len) {st : Slice U8} {best z : Usize}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (hzone : responder.store.Server.best_zone MI s st at_ rp.qclass = ok (some best))
    (hz : responder.resolve.Server.ds_zone MI s best rp.qtype at_ = ok z)
    (ho : responder.store.Server.cut_of MI s z st at_ = ok none) :
    RZone MI st at_ m s z := by
  obtain ⟨rest, hx⟩ := drop_of_at (hR.named.2.2 st hst)
  obtain ⟨rfl, hzl, -, hcont⟩ := DnsResponderLookupChain.inzone MI hlaw hR.ainv.good hst at_ rp.qclass rp.qtype m
    rest hR.named.1 hx hzone hz ho
  exact {
    rest := ⟨rest, hx⟩,
    zl := hzl,
    zlen := by rw [← DnsResponderStore.zoneRows_length MI (hR.ainv.good.toW MI none)]; exact hzl,
    cont := hcont }

theorem rdone_node (hlaw : DnsResponderArena.MemoryLawful MI) {A : List Dns.RR} {m : Dns.Name} {first : Bool}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {at_ len : Usize}
    (hR : RInv MI config held qn A m s rp at_ len) {st : Slice U8} {best z : Usize}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (hzone : responder.store.Server.best_zone MI s st at_ rp.qclass = ok (some best))
    (hz : responder.resolve.Server.ds_zone MI s best rp.qtype at_ = ok z)
    (ho : responder.store.Server.cut_of MI s z st at_ = ok none) {s' rp'}
    (hnode : responder.resolve.Server.node MI s { rp with aa := first || rp.aa } z at_ len = ok (.Ok .Done, s', rp')) :
    ROut MI held qn s' rp' := by
  have hZ := rzone MI hlaw hR hst hzone hz ho
  obtain ⟨rest, hx⟩ := hZ.rest
  have hzl := hZ.zl; have hzlen := hZ.zlen; have hcont := hZ.cont
  obtain ⟨-, hdone⟩ := DnsResponderLookupExact.node_ainv MI hlaw (hR.head first) z at_ len hzlen m hR.named.1
    hR.named.2.2 hnode
  have hNd130 := hdone rfl
  obtain ⟨_, Bs, ph, -, hNd130c⟩ := hNd130.sel
  have hI1 := hNd130c.inv
  have hsel := hNd130c.sel
  have hselin := hNd130c.selIn
  exact rOut_of MI hI1 (rc_held MI hR.ainv (rc_node MI hR.ainv.good hzl (fun _ => hcont) hR.rcS hsel hselin))

theorem rdone_dsNode (hlaw : DnsResponderArena.MemoryLawful MI) (q : Dns.Message) (hq : q.question = [qn])
    {A : List Dns.RR} {m : Dns.Name} {first : Bool}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {at_ len : Usize}
    (hR : RInv MI config held qn A m s rp at_ len) {st : Slice U8} {best z cut : Usize}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (hzone : responder.store.Server.best_zone MI s st at_ rp.qclass = ok (some best))
    (hz : responder.resolve.Server.ds_zone MI s best rp.qtype at_ = ok z)
    (ho : responder.store.Server.cut_of MI s z st at_ = ok (some cut))
    (hb : responder.resolve.Server.at_cut MI s cut at_ = ok true) (hqd : rp.qtype = responder.store.DS) {s' rp'}
    (hnode : responder.resolve.Server.node MI s { rp with aa := first || rp.aa } z at_ len = ok (.Ok .Done, s', rp')) :
    ROut MI held qn s' rp' := by
  have hg := hR.ainv.good
  obtain ⟨rest, hx⟩ := drop_of_at (hR.named.2.2 st hst)
  obtain ⟨hzl, -, -⟩ := DnsResponderLookupChain.dsnode_exempt MI hlaw hg q qn hq hst at_ rp.qclass rp.qtype
    hR.qclass hR.qtype m rest hR.named.1 hx hzone hz ho hb hqd
  have hzlen : z.val < s.zones_len.val := by
    rw [← DnsResponderStore.zoneRows_length MI (hg.toW MI none)]; exact hzl
  obtain ⟨-, hdone⟩ := DnsResponderLookupExact.node_ainv MI hlaw (hR.head first) z at_ len hzlen m hR.named.1
    hR.named.2.2 hnode
  have hNd156 := hdone rfl
  obtain ⟨_, Bs, ph, -, hNd156c⟩ := hNd156.sel
  have hI1 := hNd156c.inv
  have hsel := hNd156c.sel
  have hselin := hNd156c.selIn
  have hnsig : ¬ SigQ qn := by
    have h43 : qn.qtype.val = 43 := by rw [← hR.qtype, hqd, DS_val]
    unfold SigQ; rw [h43]; decide
  exact rOut_of MI hI1 (rc_held MI hR.ainv (rc_node MI hg hzl (fun h => absurd h hnsig) hR.rcS hsel hselin))

theorem rdone_dname (hlaw : DnsResponderArena.MemoryLawful MI) {A : List Dns.RR} {m : Dns.Name} {first : Bool}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {at_ len : Usize}
    (hR : RInv MI config held qn A m s rp at_ len) {st : Slice U8} {best z d : Usize}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (hzone : responder.store.Server.best_zone MI s st at_ rp.qclass = ok (some best))
    (hz : responder.resolve.Server.ds_zone MI s best rp.qtype at_ = ok z)
    (ho : responder.store.Server.cut_of MI s z st at_ = ok none)
    (hb3 : responder.store.Server.name_exists MI s z st at_ = ok false)
    (hda : responder.store.Server.dname_above MI s z st at_ = ok (some d)) {s' rp'}
    (hdn : responder.resolve.Server.dname MI s { rp with aa := first || rp.aa } d at_ len = ok (.Ok .Done, s', rp')) :
    ROut MI held qn s' rp' := by
  have hg := hR.ainv.good
  have hZ := rzone MI hlaw hR hst hzone hz ho
  obtain ⟨rest, hx⟩ := hZ.rest
  have hzl := hZ.zl; have hzlen := hZ.zlen; have hcont := hZ.cont
  obtain ⟨hj0, y0, _hdas⟩ := DnsResponderLookupBuilt.dname_above_some MI hlaw hg z st
    at_ m rest hR.named.1 hx d hda
  have hd_lt := _hdas.in_records; have hrr0 := _hdas.rr_eq; have hzz := _hdas.zone_eq; have hkk := _hdas.kind_dname
  obtain ⟨hil, y, t, _hda⟩ := DnsResponderLookupExact.dname_ainv MI hlaw (hR.head first) d at_
    len hd_lt (fun hj => hkk) m hR.named.1 hR.named.2.1 hR.named.2.2 hdn
  have hyr := _hda.rr_eq; have hy39 := _hda.type_dname; have hdone := _hda.on_done
  have e : y0 = y := by
    have : (recordRows MI s)[d.val]'hj0 = (recordRows MI s)[d.val]'hil := rfl
    rw [this, hyr, Option.some.injEq] at hrr0; exact hrr0.symm
  subst e
  obtain ⟨A1, hDd⟩ := hdone rfl
  have hA1 := hDd.answer
  have hc := hDd.out
  have hym : y0 ∈ zoneRRs MI s z.val := (mem_zoneRRs MI s z.val y0).mpr ⟨d.val, hj0, by rw [hzz], hrr0⟩
  have hrc1 := (rc_dname_row MI hg z.val hzl hR.rcS hym hy39 hA1).1
  rcases hc with hL | hS
  · have hI1 := hL.inv
    exact rOut_of MI hI1 (rc_held MI hR.ainv hrc1)
  · have hI1 := hS.inv
    have hnone := none_below MI hg z hzl
      (DnsResponderLookupChain.not_exists_of MI hlaw hg z hzl st at_ m rest hR.named.1 hx hb3)
    have hrc2 : RC (dataOf MI s).held (SigQ qn) (A1 ++ [DnsResponderLookupExact.synthCname m y0 t]) :=
      rc_none MI hg z.val hzl hcont hnone hrc1 (fun x hx => by
        rw [List.mem_singleton] at hx; subst hx
        exact ⟨eqv_refl _, (DnsResponderLookupNegative.zone_rr_facts MI hg z.val hzl y0 hym).1⟩)
    exact rOut_of MI hI1 (rc_held MI hR.ainv hrc2)

theorem rdone_absent (hlaw : DnsResponderArena.MemoryLawful MI) {A : List Dns.RR} {m : Dns.Name} {first : Bool}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {at_ len : Usize}
    (hR : RInv MI config held qn A m s rp at_ len) {st : Slice U8} {best z : Usize}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (hzone : responder.store.Server.best_zone MI s st at_ rp.qclass = ok (some best))
    (hz : responder.resolve.Server.ds_zone MI s best rp.qtype at_ = ok z)
    (ho : responder.store.Server.cut_of MI s z st at_ = ok none)
    (hb3 : responder.store.Server.name_exists MI s z st at_ = ok false) (ask : responder.Ask) {s' rp'}
    (habs : responder.resolve.Server.absent MI s { rp with aa := first || rp.aa } z at_ len ask =
      ok (.Ok .Done, s', rp')) :
    ROut MI held qn s' rp' := by
  have hg := hR.ainv.good
  have hZ := rzone MI hlaw hR hst hzone hz ho
  obtain ⟨rest, hx⟩ := hZ.rest
  have hzl := hZ.zl; have hzlen := hZ.zlen; have hcont := hZ.cont
  have hnone := none_below MI hg z hzl
    (DnsResponderLookupChain.not_exists_of MI hlaw hg z hzl st at_ m rest hR.named.1 hx hb3)
  obtain ⟨Ls, hLs⟩ := stageLen_of MI hlaw s
  have hmv := (DnsResponderLookupFrame.absent_moves MI hlaw _ Ls s { rp with aa := first || rp.aa } z at_ len ask
    le_rfl hLs (DnsResponderLookup.storeGood_rowsShort MI hlaw hg)
    (DnsResponderLookupChain.name_in MI hlaw hR.named hLs) habs).1
  have hout := DnsResponderLookupAbsent.absent_spec MI hlaw (hR.head first) hR.rcode z hzlen at_ len m hR.named
    ask habs
  have hnx : DnsResponderLookupAbsent.NxOut MI config held A (first || rp.aa) (.Ok .Done) s' rp' →
      ROut MI held qn s' rp' := fun hn => rOut_of MI (hn.1 rfl).1 hR.rc
  have hwild : ∀ src wanted cn, DnsResponderLookupAbsent.WildOut MI config held z rp.qtype wanted cn src m A (first || rp.aa)
      (.Ok .Done) s' rp' → ROut MI held qn s' rp' := by
    intro src wanted cn hw
    obtain ⟨L, w⟩ := hw.1 rfl
    have hB := w.built; have hwa := w.wildAn
    exact ⟨L, hB, rc_held MI hR.ainv (rc_wild MI hg hmv.keeps z hzl hcont hnone hR.rcS hwa)⟩
  rcases hout with ⟨k, -, -, hk⟩ | ⟨-, hn⟩
  · obtain ⟨-, -, hw, hn⟩ := hk
    exact (Classical.em _).elim (fun ho' => by obtain ⟨wanted, cn, -, -, hw'⟩ := hw ho'; exact hwild _ wanted cn hw')
      (fun ho' => hnx (hn ho'))
  · exact hnx hn

theorem rwalk_done (hlaw : DnsResponderArena.MemoryLawful MI) (q : Dns.Message) (hq : q.question = [qn])
    (ask : responder.Ask) {A : List Dns.RR} {m : Dns.Name} {first : Bool}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {at_ len : Usize}
    (hR : RInv MI config held qn A m s rp at_ len) {s' rp'}
    (h : responder.resolve.Server.one_name MI s rp at_ len first ask = ok (.Ok .Done, s', rp')) :
    ROut MI held qn s' rp' := by
  have hon := DnsResponderLookupNegative.one_name_cases MI s rp at_ len first ask h .Done rfl
  cases hon with
  | loop hf hfol => exact rOut_of MI (hR.ainv.head responder.write.SERVFAIL rp.aa rp.blocked) hR.rc
  | outsideFirst hf hst hzone hout =>
    obtain ⟨hs1, run⟩ := (DnsEffect.Responder.Resolve.outside_effect MI _ _ _ _ _).mp hout
    subst hs1
    cases run with
    | blocked view isBlocked => exact rOut_of MI (hR.ainv.head responder.write.NXDOMAIN rp.aa true) hR.rc
    | refused view notBlocked =>
      exact rOut_of MI (hR.ainv.head responder.write.REFUSED rp.aa rp.blocked) hR.rc
  | outsideLater hf _ hst hzone => exact rOut_of MI hR.ainv hR.rc
  | referral _ hst hzone hz ho hb hnds href =>
    obtain ⟨-, -, -, hI'⟩ := DnsResponderLookupNegative.referral_ainv MI hlaw hR.ainv (by simp [rank]) _ _ href
    exact rOut_of MI (hI' rfl)
      hR.rc
  | dsNode _ hst hzone hz ho hb hqd hn => exact rdone_dsNode MI hlaw q hq hR hst hzone hz ho hb hqd hn
  | node _ hst hzone hz ho hb2 hn => exact rdone_node MI hlaw hR hst hzone hz ho hn
  | ent _ hst hzone hz ho hb2 hb3 hneg =>
    have hZ := rzone MI hlaw hR hst hzone hz ho
    have hzl := hZ.zl; have hzlen := hZ.zlen
    obtain ⟨-, hneg'⟩ := DnsResponderLookupNegative.negative_ainv MI hlaw (hR.head _) (by simp [rank]) _ hzlen
      responder.write.NOERROR hneg
    exact rOut_of MI (hneg' rfl).1 hR.rc
  | dname _ hst hzone hz ho _ hb3 hda hn => exact rdone_dname MI hlaw hR hst hzone hz ho hb3 hda hn
  | absent _ hst hzone hz ho _ hb3 hda hn => exact rdone_absent MI hlaw hR hst hzone hz ho hb3 ask hn

theorem rnext_node (hlaw : DnsResponderArena.MemoryLawful MI) {A : List Dns.RR} {m : Dns.Name} {first : Bool}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {at_ len : Usize}
    (hR : RInv MI config held qn A m s rp at_ len) {z : Usize} (hzl : z.val < (zoneRows MI s).length)
    (hzlen : z.val < s.zones_len.val) {a l : Usize} {s1 rp1}
    (hnode : responder.resolve.Server.node MI s { rp with aa := first || rp.aa } z at_ len =
      ok (.Ok (.Next a l), s1, rp1))
    (hqt : rp1.qtype = rp.qtype) (hqc : rp1.qclass = rp.qclass) :
    ∃ A1 t, RInv MI config held qn A1 t s1 rp1 a l := by
  obtain ⟨hnext, -⟩ := DnsResponderLookupExact.node_ainv MI hlaw (hR.head first) z at_ len hzlen m hR.named.1
    hR.named.2.2 hnode
  have hNx275 := hnext a l rfl
  have hsh := hNx275.head
  obtain ⟨c, y, t, hNx275c⟩ := hNx275.cname
  have hc := hNx275c.mem
  have hyr := hNx275c.rr
  have hcz := hNx275c.zone
  have hck := hNx275c.kind
  have hI1 := hNx275c.inv
  have htv := hNx275c.valid
  have hl := hNx275c.len
  have hsn := hNx275c.staged
  have hyM : y ∈ zoneRRs MI s z.val := (DnsResponderLookupChain.mem_rows MI).mpr ⟨c, hc, by rw [hcz], hyr⟩
  have hy5 : y.type.val = Dns.RRType.cname := by rw [(rrOf_fields hyr).1, fin16_val, hck, CNAME_val]; rfl
  exact ⟨A ++ [y], t, {
      ainv := hI1,
      named := ⟨htv, hl, hsn⟩,
      rcode := (by rw [hsh.1]; exact hR.rcode),
      qtype := (by rw [hqt]; exact hR.qtype),
      qclass := (by rw [hqc]; exact hR.qclass),
      rc := rc_held MI hR.ainv (rc_cname MI hR.ainv.good z.val hzl hR.rcS hyM hy5) }⟩

theorem rnext_dname (hlaw : DnsResponderArena.MemoryLawful MI) {A : List Dns.RR} {m : Dns.Name} {first : Bool}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {at_ len : Usize}
    (hR : RInv MI config held qn A m s rp at_ len) {st : Slice U8} {best z d : Usize}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (hzone : responder.store.Server.best_zone MI s st at_ rp.qclass = ok (some best))
    (hz : responder.resolve.Server.ds_zone MI s best rp.qtype at_ = ok z)
    (ho : responder.store.Server.cut_of MI s z st at_ = ok none)
    (hb3 : responder.store.Server.name_exists MI s z st at_ = ok false)
    (hda : responder.store.Server.dname_above MI s z st at_ = ok (some d)) {a l : Usize} {s1 rp1}
    (hdn : responder.resolve.Server.dname MI s { rp with aa := first || rp.aa } d at_ len =
      ok (.Ok (.Next a l), s1, rp1))
    (hqt : rp1.qtype = rp.qtype) (hqc : rp1.qclass = rp.qclass) :
    ∃ A1 t, RInv MI config held qn A1 t s1 rp1 a l := by
  have hg := hR.ainv.good
  have hZ := rzone MI hlaw hR hst hzone hz ho
  obtain ⟨rest, hx⟩ := hZ.rest
  have hzl := hZ.zl; have hzlen := hZ.zlen; have hcont := hZ.cont
  obtain ⟨hj0, y0, _hdas⟩ := DnsResponderLookupBuilt.dname_above_some MI hlaw hg z st
    at_ m rest hR.named.1 hx d hda
  have hd_lt := _hdas.in_records; have hrr0 := _hdas.rr_eq; have hzz := _hdas.zone_eq; have hkk := _hdas.kind_dname
  obtain ⟨hil, y, t, _hda⟩ := DnsResponderLookupExact.dname_ainv MI hlaw (hR.head first) d at_
    len hd_lt (fun hj => hkk) m hR.named.1 hR.named.2.1 hR.named.2.2 hdn
  have hyr := _hda.rr_eq; have hy39 := _hda.type_dname; have hnext := _hda.on_next
  have e : y0 = y := by
    have : (recordRows MI s)[d.val]'hj0 = (recordRows MI s)[d.val]'hil := rfl
    rw [this, hyr, Option.some.injEq] at hrr0; exact hrr0.symm
  subst e
  obtain ⟨A1, hDn⟩ := hnext a l rfl
  have hA1 := hDn.answer; have hsh := hDn.head; have hvalid := hDn.valid; have hl := hDn.len
  have hsn := hDn.staged; have hI1 := hDn.inv
  have hym : y0 ∈ zoneRRs MI s z.val := (mem_zoneRRs MI s z.val y0).mpr ⟨d.val, hj0, by rw [hzz], hrr0⟩
  have hnone := none_below MI hg z hzl
    (DnsResponderLookupChain.not_exists_of MI hlaw hg z hzl st at_ m rest hR.named.1 hx hb3)
  have hrc1 := (rc_dname_row MI hg z.val hzl hR.rcS hym hy39 hA1).1
  have hrc2 : RC (dataOf MI s).held (SigQ qn) (A1 ++ [DnsResponderLookupExact.synthCname m y0 t]) :=
    rc_none MI hg z.val hzl hcont hnone hrc1 (fun x hx => by
      rw [List.mem_singleton] at hx; subst hx
      exact ⟨eqv_refl _, (DnsResponderLookupNegative.zone_rr_facts MI hg z.val hzl y0 hym).1⟩)
  exact ⟨_, _, {
      ainv := hI1,
      named := ⟨hvalid, hl, hsn⟩,
      rcode := (by rw [hsh.1]; exact hR.rcode),
      qtype := (by rw [hqt]; exact hR.qtype),
      qclass := (by rw [hqc]; exact hR.qclass),
      rc := rc_held MI hR.ainv hrc2 }⟩

theorem rnext_absent (hlaw : DnsResponderArena.MemoryLawful MI) {A : List Dns.RR} {m : Dns.Name} {first : Bool}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {at_ len : Usize}
    (hR : RInv MI config held qn A m s rp at_ len) {st : Slice U8} {best z : Usize}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (hzone : responder.store.Server.best_zone MI s st at_ rp.qclass = ok (some best))
    (hz : responder.resolve.Server.ds_zone MI s best rp.qtype at_ = ok z)
    (ho : responder.store.Server.cut_of MI s z st at_ = ok none)
    (hb3 : responder.store.Server.name_exists MI s z st at_ = ok false) (ask : responder.Ask) {a l : Usize} {s1 rp1}
    (habs : responder.resolve.Server.absent MI s { rp with aa := first || rp.aa } z at_ len ask =
      ok (.Ok (.Next a l), s1, rp1))
    (hqt : rp1.qtype = rp.qtype) (hqc : rp1.qclass = rp.qclass) :
    ∃ A1 t, RInv MI config held qn A1 t s1 rp1 a l := by
  have hg := hR.ainv.good
  have hZ := rzone MI hlaw hR hst hzone hz ho
  obtain ⟨rest, hx⟩ := hZ.rest
  have hzl := hZ.zl; have hzlen := hZ.zlen; have hcont := hZ.cont
  have hnone := none_below MI hg z hzl
    (DnsResponderLookupChain.not_exists_of MI hlaw hg z hzl st at_ m rest hR.named.1 hx hb3)
  obtain ⟨Ls, hLs⟩ := stageLen_of MI hlaw s
  have hmv := (DnsResponderLookupFrame.absent_moves MI hlaw _ Ls s { rp with aa := first || rp.aa } z at_ len ask
    le_rfl hLs (DnsResponderLookup.storeGood_rowsShort MI hlaw hg)
    (DnsResponderLookupChain.name_in MI hlaw hR.named hLs) habs).1
  have hout := DnsResponderLookupAbsent.absent_spec MI hlaw (hR.head first) hR.rcode z hzlen at_ len m hR.named
    ask habs
  have hwild : ∀ src wanted cn, DnsResponderLookupAbsent.WildOut MI config held z rp.qtype wanted cn src m A (first || rp.aa)
      (.Ok (.Next a l)) s1 rp1 → ∃ A1 t, RInv MI config held qn A1 t s1 rp1 a l := by
    intro src wanted cn hw
    obtain ⟨t, L, w⟩ := hw.2 a l rfl
    have hni := w.nameAt; have hinv := w.inv; have hB := w.built; have hrc1 := w.rcode
    have hwa := w.wildAn
    have hI1 : DnsResponderLookupNegative.AInv MI config held .Answer L.an s1 rp1 := by
      exact DnsResponderLookupNegative.AInv.ofInv hinv (fun L0 hB0 => by rw [DnsResponderLookupNegative.built_unique hB0 hB])
    exact ⟨L.an, t, {
        ainv := hI1,
        named := hni,
        rcode := hrc1,
        qtype := (by rw [hqt]; exact hR.qtype),
        qclass := (by rw [hqc]; exact hR.qclass),
        rc := rc_held MI hR.ainv (rc_wild MI hg hmv.keeps z hzl hcont hnone hR.rcS hwa) }⟩
  rcases hout with ⟨k, -, -, hk⟩ | ⟨-, hn⟩
  · obtain ⟨-, -, hw, hn⟩ := hk
    exact (Classical.em _).elim (fun ho' => by obtain ⟨wanted, cn, -, -, hw'⟩ := hw ho'; exact hwild _ wanted cn hw')
      (fun ho' => absurd rfl ((hn ho').2 a l))
  · exact absurd rfl (hn.2 a l)

theorem rwalk_next (hlaw : DnsResponderArena.MemoryLawful MI) (q : Dns.Message) (hq : q.question = [qn])
    (ask : responder.Ask) {A : List Dns.RR} {m : Dns.Name} {first : Bool}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {at_ len : Usize}
    (hR : RInv MI config held qn A m s rp at_ len) {a l : Usize} {s1 rp1}
    (h : responder.resolve.Server.one_name MI s rp at_ len first ask = ok (.Ok (.Next a l), s1, rp1)) :
    ∃ A1 t, RInv MI config held qn A1 t s1 rp1 a l := by
  have hg := hR.ainv.good
  obtain ⟨Ls, hLs⟩ := stageLen_of MI hlaw s
  obtain ⟨hmv, -⟩ := DnsResponderLookupFrame.one_name_moves MI hlaw _ Ls s rp at_ len first ask le_rfl hLs
    (DnsResponderLookup.storeGood_rowsShort MI hlaw hg) (DnsResponderLookupChain.name_in MI hlaw hR.named hLs) h
  have hon := DnsResponderLookupNegative.one_name_cases MI s rp at_ len first ask h (.Next a l) rfl
  cases hon with
  | dsNode _ hst hzone hz ho hb hqd hn =>
    obtain ⟨rest, hx⟩ := drop_of_at (hR.named.2.2 _ hst)
    obtain ⟨hzl, -, -⟩ := DnsResponderLookupChain.dsnode_exempt MI hlaw hg q qn hq hst at_ rp.qclass rp.qtype
      hR.qclass hR.qtype m rest hR.named.1 hx hzone hz ho hb hqd
    exact rnext_node MI hlaw hR hzl (by rw [← DnsResponderStore.zoneRows_length MI (hg.toW MI none)]; exact hzl) hn
      hmv.qtype hmv.qclass
  | node _ hst hzone hz ho _ hn =>
    have hZ := rzone MI hlaw hR hst hzone hz ho
    have hzl := hZ.zl; have hzlen := hZ.zlen
    exact rnext_node MI hlaw hR hzl hzlen hn hmv.qtype hmv.qclass
  | dname _ hst hzone hz ho _ hb3 hda hn => exact rnext_dname MI hlaw hR hst hzone hz ho hb3 hda hn hmv.qtype hmv.qclass
  | absent _ hst hzone hz ho _ hb3 hda hn => exact rnext_absent MI hlaw hR hst hzone hz ho hb3 ask hn hmv.qtype hmv.qclass

/-- The walk of `Server::follow`, name by name (`Follows`), keeps the answer
section's RRSets whole. -/
theorem rwalk (hlaw : DnsResponderArena.MemoryLawful MI) (q : Dns.Message) (hq : q.question = [qn])
    (ask : responder.Ask) {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {at_ len : Usize}
    {first : Bool} {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (hf : DnsResponderLookupNegative.Follows MI ask s rp at_ len first s' rp') :
    ∀ A m, RInv MI config held qn A m s rp at_ len → ROut MI held qn s' rp' := by
  induction hf with
  | done h => intro A m hR; exact rwalk_done MI hlaw q hq ask hR h
  | next h1 _ ih =>
    intro A m hR
    obtain ⟨A1, t, hR1⟩ := rwalk_next MI hlaw q hq ask hR h1
    exact ih A1 t hR1

end RWalk

/-- RFC 2181 5.1 and 5.3.1 for every complete answer of the zone lookup
(`DoneGroups.rrsets`): every RRSet with an RR in the answer section is
there whole, and for a SIG or ANY query every held SIG at the owner of a
SIG there. -/
theorem done_rrsets (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI) :
    ∀ {config s on query ask m q Q asked t len1 s1 self1 rp1 L},
      DnsResponderLookupContent.DoneGiven MI config s on query ask m q Q asked t len1 s1 self1 rp1 L →
      ∀ addresses, Dns.AnswerRRSetsComplete ((respOf config addresses).withData (dataOf MI s)).held m
        (DnsResponderLookupDone.fullOf config.udp_payload Q rp1 q L) := by
  intro config s on query ask m q Q asked t len1 s1 self1 rp1 L hc addresses
  obtain ⟨I0, hrc0, hn0, hF⟩ := DnsResponderLookupMisc.done_start MI hc
  have hq1 := hc.question_eq; have hkind := hc.kind_eq; have hclass := hc.class_eq; have hB := hc.built
  have hR : RInv MI config (dataOf MI (DnsResponderLookup.staged0 s t)).held q [] q.qname (DnsResponderLookup.staged0 s t)
      (DnsResponderEchoed.echoReply Q.opt.isSome responder.write.NOERROR len1 asked (DnsResponderEchoed.anyOf on)) 0#usize
      (DnsResponderEchoed.echoReply Q.opt.isSome responder.write.NOERROR len1 asked (DnsResponderEchoed.anyOf on)).qname_len :=
    { ainv := I0, named := hn0, rcode := hrc0, qtype := hkind, qclass := hclass, rc := rc_nil _ _ }
  obtain ⟨L', hB', hrc⟩ := rwalk MI hlaw m hq1 ask hF [] q.qname hR
  have e := DnsResponderLookupNegative.built_unique hB hB'
  subst e
  have hheld : ((respOf config addresses).withData (dataOf MI s)).held = (dataOf MI (DnsResponderLookup.staged0 s t)).held := rfl
  rw [hheld]
  refine ⟨hrc.1, fun qn hqn hsig a ha hat b hb hs => hrc.2 ?_ a ha hat b hb hs⟩
  rw [hq1, List.mem_singleton] at hqn
  subst hqn
  exact hsig


end DnsResponderLookupSets
