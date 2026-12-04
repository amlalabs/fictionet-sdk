import DnsEngine.Lemmas.Responder.Lookup.Sets

/-! # AA only for the zones served (RFC 2181 6.1, RFC 1034 3.7.1)

`Dns.AaOnlyForServedZones`: with AA set, the question's name is in a zone
served here of the question's class (or at a cut of one, for a DS query,
RFC 4035 2.6), and so is every answer RR AA speaks for.

* `cwalk`: every RR of the answer section is of the question's class: each
  is a row of a zone of that class (`best_zone` picks only those), a copy of
  one with another owner (RFC 4592 3.3.1), or a CNAME made from a DNAME of
  one with its class (RFC 6672 3.1).
* `aa_first`: AA is set only by the first name's branch in a zone; there the
  zone contains the name, or for a DS query at a cut (RFC 4035 3.1.4.1) the
  zone above the cut has it as a cut and the answer holds DS RRs only. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupFrame DnsResponderLookupBuilt DnsResponderFinish

namespace DnsResponderLookupAa

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

variable {M Z R B O S X : Type}

/-- Every RR of `A` is of the question's class. -/
def OfClass (qn : Dns.Question) (A : List Dns.RR) : Prop := ∀ x ∈ A, x.rclass = qn.qclass

theorem ofClass_append {qn : Dns.Question} {A B : List Dns.RR} (hA : OfClass qn A) (hB : OfClass qn B) :
    OfClass qn (A ++ B) := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact hA x hx
  · exact hB x hx

theorem ofClass_single {qn : Dns.Question} {x : Dns.RR} (h : x.rclass = qn.qclass) : OfClass qn [x] := by
  intro y hy
  rw [List.mem_singleton] at hy
  subst hy
  exact h

section CWalk

variable (MI : responder.Memory M Z R B O S X) {config : responder.Config} {held : List Dns.RR}
  {qn : Dns.Question}

/-- What holds before each `one_name` call of the walk, for the answer
section's classes. -/
structure CInv (config : responder.Config) (held : List Dns.RR) (qn : Dns.Question) (A : List Dns.RR)
    (m : Dns.Name) (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (at_ len : Usize) :
    Prop where
  ainv : DnsResponderLookupNegative.AInv MI config held .Answer A s rp
  named : DnsResponderLookupNegative.NameIs MI s rp at_ len m
  rcode : rp.rcode = responder.write.NOERROR
  qtype : rp.qtype.val = qn.qtype.val
  qclass : rp.qclass.val = qn.qclass.val
  cl : OfClass qn A

/-- What the walk gives once the answer completes. -/
def COut (qn : Dns.Question) (s' : responder.Server M Z R B O S X) (rp' : responder.write.Reply) : Prop :=
  ∃ L, Built MI s' rp' L ∧ OfClass qn L.an

theorem cOut_of {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply} {A : List Dns.RR}
    {ph : responder.resolve.Part} (hI : DnsResponderLookupNegative.AInv MI config held ph A s' rp')
    (hA : OfClass qn A) : COut MI qn s' rp' := by
  obtain ⟨-, -, L, hB, -, -, hLA⟩ := hI
  exact ⟨L, hB, by rw [hLA]; exact hA⟩

variable {MI} in
theorem CInv.head {A : List Dns.RR} {m : Dns.Name} {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} {at_ len : Usize} (hR : CInv MI config held qn A m s rp at_ len) (first : Bool) :
    DnsResponderLookupNegative.AInv MI config held .Answer A s { rp with aa := first || rp.aa } :=
  hR.ainv.head rp.rcode (first || rp.aa) rp.blocked

/-- An RR of zone `z`, of the question's class. -/
theorem row_class {s : responder.Server M Z R B O S X} (hg : StoreGood MI config s) (z : Nat)
    (hzl : z < (zoneRows MI s).length) (hzc : (zoneOf MI s z ((zoneRows MI s)[z]'hzl)).2.1 = qn.qclass)
    {y : Dns.RR} (hy : y ∈ zoneRRs MI s z) : y.rclass = qn.qclass :=
  ((DnsResponderLookupNegative.zone_rr_facts MI hg z hzl y hy).1).trans hzc

/-- An RR of a row of zone `z`, of the question's class. -/
theorem rec_class {s : responder.Server M Z R B O S X} (hg : StoreGood MI config s) (z : Usize)
    (hzl : z.val < (zoneRows MI s).length) (hzc : (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.1 = qn.qclass)
    {r : responder.RecordRow} (hr : r ∈ recordRows MI s) (hrz : r.zone = z) {y : Dns.RR}
    (hy : rrOf (octetsOf MI s) r = some y) : y.rclass = qn.qclass :=
  row_class MI hg z.val hzl hzc ((DnsResponderLookupChain.mem_rows MI).mpr ⟨r, hr, by rw [hrz], hy⟩)

/-- The zone of the name `m` the walk is at, when `cut_of` found no cut: of
the question's class and containing `m`. -/
theorem czone (hlaw : DnsResponderArena.MemoryLawful MI) {A : List Dns.RR} {m : Dns.Name}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {at_ len : Usize}
    (hR : CInv MI config held qn A m s rp at_ len) {st : Slice U8} {best z : Usize}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (hzone : responder.store.Server.best_zone MI s st at_ rp.qclass = ok (some best))
    (hz : responder.resolve.Server.ds_zone MI s best rp.qtype at_ = ok z)
    (ho : responder.store.Server.cut_of MI s z st at_ = ok none) :
    ∃ rest, (st.val.drop at_.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = m.flat ++ rest ∧
      ∃ hzl : z.val < (zoneRows MI s).length, z.val < s.zones_len.val ∧
        (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.1 = qn.qclass ∧
        (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).1.Contains m := by
  obtain ⟨rest, hx⟩ := drop_of_at (hR.named.2.2 st hst)
  obtain ⟨rfl, hzl, hcl, hcont⟩ := DnsResponderLookupChain.inzone MI hlaw hR.ainv.good hst at_ rp.qclass rp.qtype m
    rest hR.named.1 hx hzone hz ho
  exact ⟨rest, hx, hzl, by rw [← DnsResponderStore.zoneRows_length MI (hR.ainv.good.toW MI none)]; exact hzl,
    Fin.ext (by rw [hcl, hR.qclass]), hcont⟩

/-- `node`'s RRs that the QTYPE selects are of the zone's class. -/
theorem sel_class {s : responder.Server M Z R B O S X} (hg : StoreGood MI config s) (z : Usize)
    (hzl : z.val < (zoneRows MI s).length) (hzc : (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.1 = qn.qclass)
    {qtype : U16} {m : Dns.Name} {Bs : List Dns.RR}
    (hB : ∀ x ∈ Bs, DnsResponderLookupExact.SelRR (recordRows MI s) (octetsOf MI s) z qtype m x) :
    OfClass qn Bs := by
  intro x hx
  obtain ⟨r, hr, hra, hrz, -, -⟩ := hB x hx
  exact rec_class MI hg z hzl hzc hr hrz hra

/-- The wildcard copies are of the zone's class. -/
theorem wild_class {s s1 : responder.Server M Z R B O S X} (hg : StoreGood MI config s) {k : Nat}
    (hk : Keeps MI k s s1) (z : Usize) (hzl : z.val < (zoneRows MI s).length)
    (hzc : (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.1 = qn.qclass) {qtype : U16} {cname : Bool} {src m : Dns.Name}
    {A an : List Dns.RR} (hA : OfClass qn A) (hw : DnsResponderLookupNegative.WildAn MI s1 z qtype cname src m A an) :
    OfClass qn an := by
  obtain ⟨N, rfl, hN⟩ := hw
  refine ofClass_append hA fun x hx => ?_
  obtain ⟨j, y, hat, rfl⟩ := hN x hx
  obtain ⟨hj, hy, hyz, -, -⟩ := DnsResponderLookupNegative.AtSrc.keeps' hk hat
  show y.rclass = qn.qclass
  exact row_class MI hg z.val hzl hzc ((mem_zoneRRs MI s z.val y).mpr ⟨j, hj, by rw [hyz], hy⟩)

/-- `dname`'s DNAME (if added) and the CNAME made from it are of the zone's
class. -/
theorem dname_class {s : responder.Server M Z R B O S X} (hg : StoreGood MI config s) (z : Usize)
    (hzl : z.val < (zoneRows MI s).length) (hzc : (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.1 = qn.qclass)
    {y : Dns.RR} (hy : y ∈ zoneRRs MI s z.val) {A A1 : List Dns.RR} (hA : OfClass qn A)
    (hA1 : (A1 = A ∧ ∃ x ∈ A, Dns.SameRR x y) ∨ A1 = A ++ [y]) :
    OfClass qn A1 ∧ ∀ m t, OfClass qn (A1 ++ [DnsResponderLookupExact.synthCname m y t]) := by
  have hyc := row_class MI hg z.val hzl hzc hy
  have h1 : OfClass qn A1 := by
    rcases hA1 with ⟨rfl, -⟩ | rfl
    · exact hA
    · exact ofClass_append hA (ofClass_single hyc)
  exact ⟨h1, fun m t => ofClass_append h1 (ofClass_single hyc)⟩

theorem cdone_node (hlaw : DnsResponderArena.MemoryLawful MI) {A : List Dns.RR} {m : Dns.Name} {first : Bool}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {at_ len : Usize}
    (hR : CInv MI config held qn A m s rp at_ len) {st : Slice U8} {best z : Usize}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (hzone : responder.store.Server.best_zone MI s st at_ rp.qclass = ok (some best))
    (hz : responder.resolve.Server.ds_zone MI s best rp.qtype at_ = ok z)
    (ho : responder.store.Server.cut_of MI s z st at_ = ok none) {s' rp'}
    (hnode : responder.resolve.Server.node MI s { rp with aa := first || rp.aa } z at_ len = ok (.Ok .Done, s', rp')) :
    COut MI qn s' rp' := by
  obtain ⟨rest, hx, hzl, hzlen, hzc, hcont⟩ := czone MI hlaw hR hst hzone hz ho
  obtain ⟨-, hdone⟩ := DnsResponderLookupExact.node_ainv MI hlaw (hR.head first) z at_ len hzlen m hR.named.1
    hR.named.2.2 hnode
  obtain ⟨-, Bs, ph, hI1, hsel, -, -⟩ := hdone rfl
  exact cOut_of MI hI1 (ofClass_append hR.cl (sel_class MI hR.ainv.good z hzl hzc hsel))

theorem cdone_dsNode (hlaw : DnsResponderArena.MemoryLawful MI) (q : Dns.Message) (hq : q.question = [qn])
    {A : List Dns.RR} {m : Dns.Name} {first : Bool}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {at_ len : Usize}
    (hR : CInv MI config held qn A m s rp at_ len) {st : Slice U8} {best z cut : Usize}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (hzone : responder.store.Server.best_zone MI s st at_ rp.qclass = ok (some best))
    (hz : responder.resolve.Server.ds_zone MI s best rp.qtype at_ = ok z)
    (ho : responder.store.Server.cut_of MI s z st at_ = ok (some cut))
    (hb : responder.resolve.Server.at_cut MI s cut at_ = ok true) (hqd : rp.qtype = responder.store.DS) {s' rp'}
    (hnode : responder.resolve.Server.node MI s { rp with aa := first || rp.aa } z at_ len = ok (.Ok .Done, s', rp')) :
    COut MI qn s' rp' := by
  have hg := hR.ainv.good
  obtain ⟨rest, hx⟩ := drop_of_at (hR.named.2.2 st hst)
  obtain ⟨hzl, hzc, -⟩ := DnsResponderLookupChain.dsnode_exempt MI hlaw hg q qn hq hst at_ rp.qclass rp.qtype
    hR.qclass hR.qtype m rest hR.named.1 hx hzone hz ho hb hqd
  have hzlen : z.val < s.zones_len.val := by
    rw [← DnsResponderStore.zoneRows_length MI (hg.toW MI none)]; exact hzl
  obtain ⟨-, hdone⟩ := DnsResponderLookupExact.node_ainv MI hlaw (hR.head first) z at_ len hzlen m hR.named.1
    hR.named.2.2 hnode
  obtain ⟨-, Bs, ph, hI1, hsel, -, -⟩ := hdone rfl
  exact cOut_of MI hI1 (ofClass_append hR.cl (sel_class MI hg z hzl hzc hsel))

theorem cdone_dname (hlaw : DnsResponderArena.MemoryLawful MI) {A : List Dns.RR} {m : Dns.Name} {first : Bool}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {at_ len : Usize}
    (hR : CInv MI config held qn A m s rp at_ len) {st : Slice U8} {best z d : Usize}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (hzone : responder.store.Server.best_zone MI s st at_ rp.qclass = ok (some best))
    (hz : responder.resolve.Server.ds_zone MI s best rp.qtype at_ = ok z)
    (ho : responder.store.Server.cut_of MI s z st at_ = ok none)
    (hda : responder.store.Server.dname_above MI s z st at_ = ok (some d)) {s' rp'}
    (hdn : responder.resolve.Server.dname MI s { rp with aa := first || rp.aa } d at_ len = ok (.Ok .Done, s', rp')) :
    COut MI qn s' rp' := by
  have hg := hR.ainv.good
  obtain ⟨rest, hx, hzl, hzlen, hzc, hcont⟩ := czone MI hlaw hR hst hzone hz ho
  obtain ⟨hj0, y0, hd_lt, hrr0, hzz, hkk, -, -⟩ := DnsResponderLookupBuilt.dname_above_some MI hlaw hg z st
    at_ m rest hR.named.1 hx d hda
  obtain ⟨hil, y, t, hyr, -, -, hy39, hdone, -⟩ := DnsResponderLookupExact.dname_ainv MI hlaw (hR.head first) d at_
    len hd_lt (fun hj => hkk) m hR.named.1 hR.named.2.1 hR.named.2.2 hdn
  have e : y0 = y := by
    have : (recordRows MI s)[d.val]'hj0 = (recordRows MI s)[d.val]'hil := rfl
    rw [this, hyr, Option.some.injEq] at hrr0; exact hrr0.symm
  subst e
  obtain ⟨A1, hA1, hc⟩ := hdone rfl
  have hym : y0 ∈ zoneRRs MI s z.val := (mem_zoneRRs MI s z.val y0).mpr ⟨d.val, hj0, by rw [hzz], hrr0⟩
  obtain ⟨hc1, hc2⟩ := dname_class MI hg z hzl hzc hym hR.cl hA1
  rcases hc with ⟨hI1, -⟩ | ⟨-, -, -, -, hI1⟩
  · exact cOut_of MI hI1 hc1
  · exact cOut_of MI hI1 (hc2 m t)

theorem cdone_absent (hlaw : DnsResponderArena.MemoryLawful MI) {A : List Dns.RR} {m : Dns.Name} {first : Bool}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {at_ len : Usize}
    (hR : CInv MI config held qn A m s rp at_ len) {st : Slice U8} {best z : Usize}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (hzone : responder.store.Server.best_zone MI s st at_ rp.qclass = ok (some best))
    (hz : responder.resolve.Server.ds_zone MI s best rp.qtype at_ = ok z)
    (ho : responder.store.Server.cut_of MI s z st at_ = ok none) (ask : responder.Ask) {s' rp'}
    (habs : responder.resolve.Server.absent MI s { rp with aa := first || rp.aa } z at_ len ask =
      ok (.Ok .Done, s', rp')) :
    COut MI qn s' rp' := by
  have hg := hR.ainv.good
  obtain ⟨rest, hx, hzl, hzlen, hzc, hcont⟩ := czone MI hlaw hR hst hzone hz ho
  obtain ⟨Ls, hLs⟩ := stageLen_of MI hlaw s
  have hmv := (DnsResponderLookupFrame.absent_moves MI hlaw _ Ls s { rp with aa := first || rp.aa } z at_ len ask
    le_rfl hLs (DnsResponderLookup.storeGood_rowsShort MI hlaw hg)
    (DnsResponderLookupChain.name_in MI hlaw hR.named hLs) habs).1
  have hout := DnsResponderLookupAbsent.absent_spec MI hlaw (hR.head first) hR.rcode z hzlen at_ len m hR.named
    ask habs
  have hnx : DnsResponderLookupAbsent.NxOut MI config held A (first || rp.aa) (.Ok .Done) s' rp' →
      COut MI qn s' rp' := fun hn => cOut_of MI (hn.1 rfl).1 hR.cl
  have hwild : ∀ src cn, DnsResponderLookupAbsent.WildOut MI config held z rp.qtype cn src m A (first || rp.aa)
      (.Ok .Done) s' rp' → COut MI qn s' rp' := by
    intro src cn hw
    obtain ⟨L, hB, -, -, -, hwa, -⟩ := hw.1 rfl
    exact ⟨L, hB, wild_class MI hg hmv.keeps z hzl hzc hR.cl hwa⟩
  rcases hout with ⟨k, -, -, -, -, hw, hn⟩ | ⟨-, hn⟩
  · exact (Classical.em _).elim (fun ho' => (hw ho').elim fun cn h => hwild _ cn h.2) (fun ho' => hnx (hn ho'))
  · exact hnx hn

theorem cwalk_done (hlaw : DnsResponderArena.MemoryLawful MI) (q : Dns.Message) (hq : q.question = [qn])
    (ask : responder.Ask) {A : List Dns.RR} {m : Dns.Name} {first : Bool}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {at_ len : Usize}
    (hR : CInv MI config held qn A m s rp at_ len) {s' rp'}
    (h : responder.resolve.Server.one_name MI s rp at_ len first ask = ok (.Ok .Done, s', rp')) :
    COut MI qn s' rp' := by
  have hon := DnsResponderLookupNegative.one_name_cases MI s rp at_ len first ask h .Done rfl
  cases hon with
  | loop hf hfol => exact cOut_of MI (hR.ainv.head responder.write.SERVFAIL rp.aa rp.blocked) hR.cl
  | outsideFirst hf hst hzone hout =>
    obtain ⟨hs1, st', bl, -, -, hrp⟩ := DnsResponderLookupReferral.outside_eq MI s rp at_ hout
    rw [hs1, hrp]
    cases bl
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact cOut_of MI (hR.ainv.head responder.write.REFUSED rp.aa rp.blocked) hR.cl
    · simp only [↓reduceIte]
      exact cOut_of MI (hR.ainv.head responder.write.NXDOMAIN rp.aa true) hR.cl
  | outsideLater hf _ hst hzone => exact cOut_of MI hR.ainv hR.cl
  | referral _ hst hzone hz ho hb hnds href =>
    exact cOut_of MI ((DnsResponderLookupNegative.referral_ainv MI hlaw hR.ainv (by simp [rank]) _ _ href).2.2.2 rfl)
      hR.cl
  | dsNode _ hst hzone hz ho hb hqd hn => exact cdone_dsNode MI hlaw q hq hR hst hzone hz ho hb hqd hn
  | node _ hst hzone hz ho hb2 hn => exact cdone_node MI hlaw hR hst hzone hz ho hn
  | ent _ hst hzone hz ho hb2 hb3 hneg =>
    obtain ⟨-, -, hzl, hzlen, -⟩ := czone MI hlaw hR hst hzone hz ho
    obtain ⟨-, hneg'⟩ := DnsResponderLookupNegative.negative_ainv MI hlaw (hR.head _) (by simp [rank]) _ hzlen
      responder.write.NOERROR hneg
    exact cOut_of MI (hneg' rfl).1 hR.cl
  | dname _ hst hzone hz ho _ hb3 hda hn => exact cdone_dname MI hlaw hR hst hzone hz ho hda hn
  | absent _ hst hzone hz ho _ hb3 hda hn => exact cdone_absent MI hlaw hR hst hzone hz ho ask hn

theorem cnext_node (hlaw : DnsResponderArena.MemoryLawful MI) {A : List Dns.RR} {m : Dns.Name} {first : Bool}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {at_ len : Usize}
    (hR : CInv MI config held qn A m s rp at_ len) {z : Usize} (hzl : z.val < (zoneRows MI s).length)
    (hzlen : z.val < s.zones_len.val) (hzc : (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.1 = qn.qclass)
    {a l : Usize} {s1 rp1}
    (hnode : responder.resolve.Server.node MI s { rp with aa := first || rp.aa } z at_ len =
      ok (.Ok (.Next a l), s1, rp1))
    (hqt : rp1.qtype = rp.qtype) (hqc : rp1.qclass = rp.qclass) :
    ∃ A1 t, CInv MI config held qn A1 t s1 rp1 a l := by
  obtain ⟨hnext, -⟩ := DnsResponderLookupExact.node_ainv MI hlaw (hR.head first) z at_ len hzlen m hR.named.1
    hR.named.2.2 hnode
  obtain ⟨-, -, -, hsh, c, hc, y, hyr, hcz, hck, -, hI1, t, -, htv, hl, hsn⟩ := hnext a l rfl
  exact ⟨A ++ [y], t, hI1, ⟨htv, hl, hsn⟩, by rw [hsh.1]; exact hR.rcode, by rw [hqt]; exact hR.qtype,
    by rw [hqc]; exact hR.qclass, ofClass_append hR.cl (ofClass_single (rec_class MI hR.ainv.good z hzl hzc hc hcz hyr))⟩

theorem cnext_dname (hlaw : DnsResponderArena.MemoryLawful MI) {A : List Dns.RR} {m : Dns.Name} {first : Bool}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {at_ len : Usize}
    (hR : CInv MI config held qn A m s rp at_ len) {st : Slice U8} {best z d : Usize}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (hzone : responder.store.Server.best_zone MI s st at_ rp.qclass = ok (some best))
    (hz : responder.resolve.Server.ds_zone MI s best rp.qtype at_ = ok z)
    (ho : responder.store.Server.cut_of MI s z st at_ = ok none)
    (hda : responder.store.Server.dname_above MI s z st at_ = ok (some d)) {a l : Usize} {s1 rp1}
    (hdn : responder.resolve.Server.dname MI s { rp with aa := first || rp.aa } d at_ len =
      ok (.Ok (.Next a l), s1, rp1))
    (hqt : rp1.qtype = rp.qtype) (hqc : rp1.qclass = rp.qclass) :
    ∃ A1 t, CInv MI config held qn A1 t s1 rp1 a l := by
  have hg := hR.ainv.good
  obtain ⟨rest, hx, hzl, hzlen, hzc, hcont⟩ := czone MI hlaw hR hst hzone hz ho
  obtain ⟨hj0, y0, hd_lt, hrr0, hzz, hkk, -, -⟩ := DnsResponderLookupBuilt.dname_above_some MI hlaw hg z st
    at_ m rest hR.named.1 hx d hda
  obtain ⟨hil, y, t, hyr, -, -, hy39, -, hnext⟩ := DnsResponderLookupExact.dname_ainv MI hlaw (hR.head first) d at_
    len hd_lt (fun hj => hkk) m hR.named.1 hR.named.2.1 hR.named.2.2 hdn
  have e : y0 = y := by
    have : (recordRows MI s)[d.val]'hj0 = (recordRows MI s)[d.val]'hil := rfl
    rw [this, hyr, Option.some.injEq] at hrr0; exact hrr0.symm
  subst e
  obtain ⟨A1, hA1, hsh, -, hvalid, hl, hsn, hI1, -⟩ := hnext a l rfl
  have hym : y0 ∈ zoneRRs MI s z.val := (mem_zoneRRs MI s z.val y0).mpr ⟨d.val, hj0, by rw [hzz], hrr0⟩
  obtain ⟨-, hc2⟩ := dname_class MI hg z hzl hzc hym hR.cl hA1
  exact ⟨_, _, hI1, ⟨hvalid, hl, hsn⟩, by rw [hsh.1]; exact hR.rcode, by rw [hqt]; exact hR.qtype,
    by rw [hqc]; exact hR.qclass, hc2 m t⟩

theorem cnext_absent (hlaw : DnsResponderArena.MemoryLawful MI) {A : List Dns.RR} {m : Dns.Name} {first : Bool}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {at_ len : Usize}
    (hR : CInv MI config held qn A m s rp at_ len) {st : Slice U8} {best z : Usize}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (hzone : responder.store.Server.best_zone MI s st at_ rp.qclass = ok (some best))
    (hz : responder.resolve.Server.ds_zone MI s best rp.qtype at_ = ok z)
    (ho : responder.store.Server.cut_of MI s z st at_ = ok none) (ask : responder.Ask) {a l : Usize} {s1 rp1}
    (habs : responder.resolve.Server.absent MI s { rp with aa := first || rp.aa } z at_ len ask =
      ok (.Ok (.Next a l), s1, rp1))
    (hqt : rp1.qtype = rp.qtype) (hqc : rp1.qclass = rp.qclass) :
    ∃ A1 t, CInv MI config held qn A1 t s1 rp1 a l := by
  have hg := hR.ainv.good
  obtain ⟨rest, hx, hzl, hzlen, hzc, hcont⟩ := czone MI hlaw hR hst hzone hz ho
  obtain ⟨Ls, hLs⟩ := stageLen_of MI hlaw s
  have hmv := (DnsResponderLookupFrame.absent_moves MI hlaw _ Ls s { rp with aa := first || rp.aa } z at_ len ask
    le_rfl hLs (DnsResponderLookup.storeGood_rowsShort MI hlaw hg)
    (DnsResponderLookupChain.name_in MI hlaw hR.named hLs) habs).1
  have hout := DnsResponderLookupAbsent.absent_spec MI hlaw (hR.head first) hR.rcode z hzlen at_ len m hR.named
    ask habs
  have hwild : ∀ src cn, DnsResponderLookupAbsent.WildOut MI config held z rp.qtype cn src m A (first || rp.aa)
      (.Ok (.Next a l)) s1 rp1 → ∃ A1 t, CInv MI config held qn A1 t s1 rp1 a l := by
    intro src cn hw
    obtain ⟨t, L, hni, hinv, hB, hrc1, -, hwa, -⟩ := hw.2 a l rfl
    have hI1 : DnsResponderLookupNegative.AInv MI config held .Answer L.an s1 rp1 := by
      obtain ⟨hg', hd', L0, hB0, hf0, ho0⟩ := hinv
      exact ⟨hg', hd', L0, hB0, hf0, ho0, by rw [DnsResponderLookupNegative.built_unique hB0 hB]⟩
    exact ⟨L.an, t, hI1, hni, hrc1, by rw [hqt]; exact hR.qtype, by rw [hqc]; exact hR.qclass,
      wild_class MI hg hmv.keeps z hzl hzc hR.cl hwa⟩
  rcases hout with ⟨k, -, -, -, -, hw, hn⟩ | ⟨-, hn⟩
  · exact (Classical.em _).elim (fun ho' => (hw ho').elim fun cn h => hwild _ cn h.2) (fun ho' => absurd rfl ((hn ho').2 a l))
  · exact absurd rfl (hn.2 a l)

theorem cwalk_next (hlaw : DnsResponderArena.MemoryLawful MI) (q : Dns.Message) (hq : q.question = [qn])
    (ask : responder.Ask) {A : List Dns.RR} {m : Dns.Name} {first : Bool}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {at_ len : Usize}
    (hR : CInv MI config held qn A m s rp at_ len) {a l : Usize} {s1 rp1}
    (h : responder.resolve.Server.one_name MI s rp at_ len first ask = ok (.Ok (.Next a l), s1, rp1)) :
    ∃ A1 t, CInv MI config held qn A1 t s1 rp1 a l := by
  have hg := hR.ainv.good
  obtain ⟨Ls, hLs⟩ := stageLen_of MI hlaw s
  obtain ⟨hmv, -⟩ := DnsResponderLookupFrame.one_name_moves MI hlaw _ Ls s rp at_ len first ask le_rfl hLs
    (DnsResponderLookup.storeGood_rowsShort MI hlaw hg) (DnsResponderLookupChain.name_in MI hlaw hR.named hLs) h
  have hon := DnsResponderLookupNegative.one_name_cases MI s rp at_ len first ask h (.Next a l) rfl
  cases hon with
  | dsNode _ hst hzone hz ho hb hqd hn =>
    obtain ⟨rest, hx⟩ := drop_of_at (hR.named.2.2 _ hst)
    obtain ⟨hzl, hzc, -⟩ := DnsResponderLookupChain.dsnode_exempt MI hlaw hg q qn hq hst at_ rp.qclass rp.qtype
      hR.qclass hR.qtype m rest hR.named.1 hx hzone hz ho hb hqd
    exact cnext_node MI hlaw hR hzl (by rw [← DnsResponderStore.zoneRows_length MI (hg.toW MI none)]; exact hzl) hzc
      hn hmv.qtype hmv.qclass
  | node _ hst hzone hz ho _ hn =>
    obtain ⟨-, -, hzl, hzlen, hzc, -⟩ := czone MI hlaw hR hst hzone hz ho
    exact cnext_node MI hlaw hR hzl hzlen hzc hn hmv.qtype hmv.qclass
  | dname _ hst hzone hz ho _ hb3 hda hn => exact cnext_dname MI hlaw hR hst hzone hz ho hda hn hmv.qtype hmv.qclass
  | absent _ hst hzone hz ho _ hb3 hda hn => exact cnext_absent MI hlaw hR hst hzone hz ho ask hn hmv.qtype hmv.qclass

/-- The walk of `Server::follow`, name by name (`Follows`), keeps every
answer RR of the question's class. -/
theorem cwalk (hlaw : DnsResponderArena.MemoryLawful MI) (q : Dns.Message) (hq : q.question = [qn])
    (ask : responder.Ask) {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {at_ len : Usize}
    {first : Bool} {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (hf : DnsResponderLookupNegative.Follows MI ask s rp at_ len first s' rp') :
    ∀ A m, CInv MI config held qn A m s rp at_ len → COut MI qn s' rp' := by
  induction hf with
  | done h => intro A m hR; exact cwalk_done MI hlaw q hq ask hR h
  | next h1 _ ih =>
    intro A m hR
    obtain ⟨A1, t, hR1⟩ := cwalk_next MI hlaw q hq ask hR h1
    exact ih A1 t hR1

/-! ## Where AA is set -/

/-- QTYPE DS selects DS only. -/
theorem selects_ds {k : Nat} (h : Dns.QuestionSelectsType 43 k) : k = 43 := by
  simp only [Dns.QuestionSelectsType, Dns.RRType.any, Dns.RRType.mailb, Dns.RRType.mb, Dns.RRType.mg,
    Dns.RRType.mr, Dns.RRType.maila, Dns.RRType.md, Dns.RRType.mf] at h
  omega

/-- A branch of the first name with a zone: the zone is served, of the
question's class, and contains the name. -/
theorem first_in (hlaw : DnsResponderArena.MemoryLawful MI) {s : responder.Server M Z R B O S X}
    (hg : StoreGood MI config s) {rp : responder.write.Reply} {at_ len : Usize} {m : Dns.Name}
    (hm : DnsResponderLookupNegative.NameIs MI s rp at_ len m) (hqc : rp.qclass.val = qn.qclass.val)
    {st : Slice U8} {best z : Usize}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (hzone : responder.store.Server.best_zone MI s st at_ rp.qclass = ok (some best))
    (hz : responder.resolve.Server.ds_zone MI s best rp.qtype at_ = ok z)
    (ho : responder.store.Server.cut_of MI s z st at_ = ok none) :
    ∃ zd ∈ (dataOf MI s).zones, zd.2.1 = qn.qclass ∧ zd.1.Contains m := by
  obtain ⟨rest, hx⟩ := drop_of_at (hm.2.2 st hst)
  obtain ⟨-, hzl, hcl, hcont⟩ := DnsResponderLookupChain.inzone MI hlaw hg hst at_ rp.qclass rp.qtype m
    rest hm.1 hx hzone hz ho
  exact ⟨_, DnsResponderStore.zoneOf_mem MI s z.val hzl, Fin.ext (by rw [hcl, hqc]), hcont⟩

/-- What AA set by the walk from the question's name says: a zone served
here of the question's class contains the name; or the question is a DS
query (RFC 4035 3.1.4.1), the name is a cut of such a zone, and the answer
holds DS RRs only. -/
theorem aa_first (hlaw : DnsResponderArena.MemoryLawful MI) (q : Dns.Message) (hq : q.question = [qn])
    (ask : responder.Ask) {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {at_ len : Usize}
    {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (hf : DnsResponderLookupNegative.Follows MI ask s rp at_ len true s' rp')
    (hI : DnsResponderLookupNegative.AInv MI config held .Answer [] s rp)
    (hm : DnsResponderLookupNegative.NameIs MI s rp at_ len qn.qname)
    (hqt : rp.qtype.val = qn.qtype.val) (hqc : rp.qclass.val = qn.qclass.val)
    (haa0 : rp.aa = false) (haa : rp'.aa = true) :
    ∃ zd ∈ (dataOf MI s).zones, zd.2.1 = qn.qclass ∧
      (zd.1.Contains qn.qname ∨
        (qn.qtype.val = 43 ∧ (∃ c ∈ zd.1.cuts, Dns.Name.Equiv qn.qname c) ∧
          ∀ L, Built MI s' rp' L → ∀ x ∈ L.an, x.type.val = 43)) := by
  have hg := hI.good
  have hin : ∀ {st : Slice U8} {best z : Usize},
      MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st →
      responder.store.Server.best_zone MI s st at_ rp.qclass = ok (some best) →
      responder.resolve.Server.ds_zone MI s best rp.qtype at_ = ok z →
      responder.store.Server.cut_of MI s z st at_ = ok none →
      ∃ zd ∈ (dataOf MI s).zones, zd.2.1 = qn.qclass ∧
        (zd.1.Contains qn.qname ∨
          (qn.qtype.val = 43 ∧ (∃ c ∈ zd.1.cuts, Dns.Name.Equiv qn.qname c) ∧
            ∀ L, Built MI s' rp' L → ∀ x ∈ L.an, x.type.val = 43)) := by
    intro st best z hst hzone hz ho
    obtain ⟨zd, hzd, hzc, hc⟩ := first_in MI hlaw hg hm hqc hst hzone hz ho
    exact ⟨zd, hzd, hzc, Or.inl hc⟩
  -- the DS query at a cut: the zone above has the name as a cut
  have hcut : ∀ {st : Slice U8} {best z cut : Usize},
      MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st →
      responder.store.Server.best_zone MI s st at_ rp.qclass = ok (some best) →
      responder.resolve.Server.ds_zone MI s best rp.qtype at_ = ok z →
      responder.store.Server.cut_of MI s z st at_ = ok (some cut) →
      responder.resolve.Server.at_cut MI s cut at_ = ok true → rp.qtype = responder.store.DS →
      ∃ hzl : z.val < (zoneRows MI s).length, z.val < s.zones_len.val ∧
        (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.1 = qn.qclass ∧
        (∃ c ∈ (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).1.cuts, Dns.Name.Equiv qn.qname c) ∧
        qn.qtype.val = 43 := by
    intro st best z cut hst hzone hz ho hb hqd
    obtain ⟨rest, hx⟩ := drop_of_at (hm.2.2 st hst)
    obtain ⟨hzl, hzc, -⟩ := DnsResponderLookupChain.dsnode_exempt MI hlaw hg q qn hq hst at_ rp.qclass rp.qtype
      hqc hqt qn.qname rest hm.1 hx hzone hz ho hb hqd
    have hzlen : z.val < s.zones_len.val := by
      rw [← DnsResponderStore.zoneRows_length MI (hg.toW MI none)]; exact hzl
    obtain ⟨_, c0, hc0, hc0n⟩ := DnsResponderLookupChain.found_cut MI hlaw hg z hzlen hst at_ qn.qname rest hm.1 hx
      ho hb
    exact ⟨hzl, hzlen, hzc, ⟨c0, hc0, DnsResponderStore.eqv_symm hc0n⟩,
      by rw [← hqt, hqd, DS_val]⟩
  have hI1 : ∀ b1 : Bool, DnsResponderLookupNegative.AInv MI config held .Answer [] s { rp with aa := b1 } :=
    fun b1 => hI.head rp.rcode b1 rp.blocked
  cases hf with
  | done h =>
    have hon := DnsResponderLookupNegative.one_name_cases MI s rp at_ len true ask h .Done rfl
    cases hon with
    | loop hf _ => cases hf
    | outsideFirst _ hst hzone hout =>
      obtain ⟨-, st', bl, -, -, hrp⟩ := DnsResponderLookupReferral.outside_eq MI s rp at_ hout
      rw [hrp] at haa
      cases bl <;> simp [haa0] at haa
    | outsideLater hf => cases hf
    | referral _ hst hzone hz ho hb hnds href =>
      have := (DnsResponderLookupNegative.referral_ainv MI hlaw hI (by simp [rank]) _ _ href).2.1
      rw [this, haa0] at haa; cases haa
    | dsNode _ hst hzone hz ho hb hqd hn =>
      rename_i st best z cut r
      obtain ⟨hzl, hzlen, hzc, hcc, h43⟩ := hcut hst hzone hz ho hb hqd
      obtain ⟨-, hdone⟩ := DnsResponderLookupExact.node_ainv MI hlaw (hI1 (true || rp.aa)) z at_ len hzlen qn.qname hm.1 hm.2.2 hn
      obtain ⟨-, Bs, ph, hIB, hsel, -⟩ := hdone rfl
      refine ⟨_, DnsResponderStore.zoneOf_mem MI s z.val hzl, hzc, Or.inr ⟨h43, hcc, fun L hB x hx => ?_⟩⟩
      obtain ⟨-, -, L0, hB0, -, -, hL0⟩ := hIB
      rw [DnsResponderLookupNegative.built_unique hB hB0, hL0, List.nil_append] at hx
      obtain ⟨r, -, hra, -, hrs, -⟩ := hsel x hx
      have e : rp.qtype.val = 43 := by rw [hqd, DS_val]
      have hrs' : Dns.QuestionSelectsType rp.qtype.val r.kind.val := hrs
      rw [e] at hrs'
      rw [(rrOf_fields hra).1, fin16_val]
      exact selects_ds hrs'
    | node _ hst hzone hz ho _ _ => exact hin hst hzone hz ho
    | ent _ hst hzone hz ho _ _ _ => exact hin hst hzone hz ho
    | dname _ hst hzone hz ho _ _ _ _ => exact hin hst hzone hz ho
    | absent _ hst hzone hz ho _ _ _ _ => exact hin hst hzone hz ho
  | next h1 _ =>
    have hon := DnsResponderLookupNegative.one_name_cases MI s rp at_ len true ask h1 _ rfl
    cases hon with
    | dsNode _ hst hzone hz ho hb hqd hn =>
      -- a CNAME at the name would sit beside the cut's NS RR (RFC 2181 10.1)
      rename_i st best z cut r
      exfalso
      obtain ⟨hzl, hzlen, -, -, -⟩ := hcut hst hzone hz ho hb hqd
      obtain ⟨rest, hx⟩ := drop_of_at (hm.2.2 _ hst)
      obtain ⟨hnext, -⟩ := DnsResponderLookupExact.node_ainv MI hlaw (hI1 (true || rp.aa)) z at_ len hzlen qn.qname hm.1 hm.2.2 hn
      obtain ⟨-, -, -, -, c, hc, y, hyr, hcz, hck, hym, -⟩ := hnext _ _ rfl
      have hyM : y ∈ (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.2 :=
        (DnsResponderLookupChain.mem_rows MI).mpr ⟨c, hc, by rw [hcz], hyr⟩
      have hf := DnsResponderLookupNegative.zone_rr_facts MI hg z.val hzl
      have hy5 : y.type.val = Dns.RRType.cname := by
        rw [DnsResponderLookupChain.type_val hyr, hck, CNAME_val]; rfl
      obtain ⟨_, c0, hc0, hc0n⟩ := DnsResponderLookupChain.found_cut MI hlaw hg z hzlen hst at_ qn.qname rest hm.1
        hx ho hb
      obtain ⟨-, -, -, r, hrM, hrc0, hrcl, hrns⟩ := (DnsResponderLookupChain.zone_rules MI hg z.val hzl).1.2.2.2.1 c0 hc0
      rcases (DnsResponderLookupChain.zone_rules MI hg z.val hzl).2.1 y hyM hy5 r hrM
          (DnsResponderLookupChain.eqv_trans' hrc0
            (DnsResponderLookupChain.eqv_trans' hc0n (DnsResponderStore.eqv_symm hym)))
          (hrcl.trans (hf y hyM).1.symm) with h | h | h | h | h | ⟨h, -⟩ <;>
        (rw [hrns] at h; revert h; decide)
    | node _ hst hzone hz ho _ _ => exact hin hst hzone hz ho
    | dname _ hst hzone hz ho _ _ _ _ => exact hin hst hzone hz ho
    | absent _ hst hzone hz ho _ _ _ _ => exact hin hst hzone hz ho

end CWalk

/-- `DoneGroups.aa` (RFC 2181 6.1, RFC 1034 3.7.1, RFC 4035 2.6): AA only
for the zones served here. -/
theorem done_aa (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI) :
    ∀ {config s query ask m q Q asked t len1 s1 self1 rp1 L},
      DnsResponderLookupContent.DoneGiven MI config s query ask m q Q asked t len1 s1 self1 rp1 L → ∀ addresses,
        Dns.AaOnlyForServedZones
          (((respOf config addresses).withData (dataOf MI s)).zones.map fun z => (z.1, z.2.1))
          (DnsResponderLookupDone.fullOf config.udp_payload Q rp1 q L) := by
  intro config s query ask m q Q asked t len1 s1 self1 rp1 L hc addresses
  obtain ⟨I0, hrc0, hn0, hF⟩ := DnsResponderLookupMisc.done_start MI hc
  obtain ⟨hg, hd, hqr, hop, hq1, hver0, hxfr, hcls, hread, hid, hfl, hkind, hclass, hn, hs, ht, hlen1, hl1, hat1,
    hfol, hb, hf⟩ := hc
  have hdw : Dns.decodeWith true (wireOf query.val) = .ok m := hd
  obtain ⟨h12w, -⟩ := DnsResponderQuery.decoded_header _ _ _ hdw
  have h12 : 12 ≤ query.val.length := by simpa [wireOf] using h12w
  obtain ⟨-, -, -, -, -, -, haa, -⟩ :=
    DnsResponderLookupDone.hdr_facts query.val h12 Q.id.val Q.flags.val rp1.rcode.val rp1.aa hid hfl _ rfl
  have hfa : (DnsResponderLookupDone.fullOf config.udp_payload Q rp1 q L).header.aa = rp1.aa := haa
  have hqf : (DnsResponderLookupDone.fullOf config.udp_payload Q rp1 q L).question = [q] := rfl
  have hfan : (DnsResponderLookupDone.fullOf config.udp_payload Q rp1 q L).answer = L.an := rfl
  intro haa1
  rw [hfa] at haa1
  obtain ⟨zd, hzd, hzc, halt⟩ := aa_first MI hlaw m hq1 ask hF I0 hn0 hkind hclass rfl haa1
  obtain ⟨L', hB', hcl⟩ := cwalk MI hlaw m hq1 ask hF [] q.qname ⟨I0, hn0, hrc0, hkind, hclass, fun x hx => by cases hx⟩
  have e := DnsResponderLookupNegative.built_unique hb hB'
  subst e
  have hzm : (zd.1, zd.2.1) ∈ ((respOf config addresses).withData (dataOf MI s)).zones.map
      fun z => (z.1, z.2.1) := List.mem_map.mpr ⟨zd, hzd, rfl⟩
  refine ⟨fun qn hqn => ?_, fun a ha hcov => ?_⟩
  · rw [hqf, List.mem_singleton] at hqn
    subst hqn
    refine ⟨_, hzm, ?_, hzc.symm⟩
    rcases halt with hcont | ⟨h43, ⟨c, hc, hqc⟩, -⟩
    · exact Or.inl hcont
    · exact Or.inr ⟨c, hc, hqc, Or.inl h43⟩
  · obtain ⟨-, -, hcv⟩ := hcov
    rw [hqf] at hcv
    split at hcv
    · rename_i hnil; exact absurd hnil (List.cons_ne_nil q [])
    obtain ⟨qn, hqn, hane⟩ := hcv
    rw [List.mem_singleton] at hqn
    subst hqn
    rw [hfan] at ha
    refine ⟨_, hzm, ?_, (hcl a ha).trans hzc.symm⟩
    rcases halt with hcont | ⟨-, ⟨c, hc, hqc⟩, hty⟩
    · exact Or.inl (DnsResponderLookupNegative.contains_congr (DnsResponderStore.eqv_symm hane) hcont)
    · exact Or.inr ⟨c, hc, DnsResponderLookupChain.eqv_trans' hane hqc, Or.inl (hty _ hb a ha)⟩

end DnsResponderLookupAa

#print axioms DnsResponderLookupAa.cwalk
#print axioms DnsResponderLookupAa.aa_first
#print axioms DnsResponderLookupAa.done_aa
