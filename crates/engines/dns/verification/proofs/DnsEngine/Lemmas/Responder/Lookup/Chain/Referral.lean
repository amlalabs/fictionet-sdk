import DnsEngine.Lemmas.Responder.Lookup.Chain.Done
import DnsEngine.Lemmas.Responder.Lookup.Tail.Base

/-! # A referral

RFC 1034 4.3.2 step 3b. `referral_rows` says what `Server::referral` leaves in the authority section, in terms of the zone: the NS RRs of the
cut above the name, all of them and nothing else. `done_referral` ends the walk with it. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupFrame DnsResponderLookupBuilt DnsResponderFinish
open DnsResponderLookupExact

namespace DnsResponderLookupChain
variable {M Z R B O S X : Type}

section Referral

variable (MI : responder.Memory M Z R B O S X)
variable {config : responder.Config} {held : List Dns.RR} {Zs : List (Dns.Zone × Fin (2 ^ 16) × List Dns.RR)}
  {q : Dns.Message} {qn : Dns.Question} {V : List Dns.Name} {A : List Dns.RR} {m : Dns.Name} {first : Bool}
  {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {at_ len : Usize}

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

/-- The zone `zd`, the closest above the name `m`, has the cut `c` above `m`. -/
structure CutAbove (Zs : List (Dns.Zone × Fin (2 ^ 16) × List Dns.RR)) (qn : Dns.Question) (m : Dns.Name)
    (zd : Dns.Zone × Fin (2 ^ 16) × List Dns.RR) (c : Dns.Name) : Prop where
  isZone : zd ∈ Zs
  rclass : zd.2.1 = qn.qclass
  closest : ∀ z ∈ Zs, z.2.1 = qn.qclass → Dns.Name.AtOrBelow m z.1.origin → z.1.origin.length ≤ zd.1.origin.length
  isCut : c ∈ zd.1.cuts
  below : Dns.Name.AtOrBelow m c

/-- And the authority RRs `N` are the NS RRs of `c`. -/
structure ReferralRows (Zs : List (Dns.Zone × Fin (2 ^ 16) × List Dns.RR)) (qn : Dns.Question) (m : Dns.Name)
    (zd : Dns.Zone × Fin (2 ^ 16) × List Dns.RR) (c : Dns.Name) (N : List Dns.RR) : Prop extends CutAbove Zs qn m zd c where
  ns : ∀ x, x ∈ N ↔ x ∈ zd.2.2 ∧ x.type.val = Dns.RRType.ns ∧ Dns.Name.Equiv x.name c

/-- The cut `cut` that `cut_of` finds above the name of the walk. -/
theorem referral_cut (hlaw : DnsResponderArena.MemoryLawful MI)
    (hW : WalkInv MI config held Zs q qn V A m first s rp at_ len) {st : Slice U8} {best z cut : Usize} {b : Bool}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (hzone : responder.store.Server.best_zone MI s st at_ rp.qclass = ok (some best))
    (hz : responder.resolve.Server.ds_zone MI s best rp.qtype at_ = ok z)
    (ho : responder.store.Server.cut_of MI s z st at_ = ok (some cut))
    (hb : responder.resolve.Server.at_cut MI s cut at_ = ok b) (hnds : ¬ (rp.qtype = responder.store.DS ∧ b = true)) :
    z = best ∧ ∃ (inZones : z.val < (zoneRows MI s).length) (inRows : cut.val < (recordRows MI s).length) (y : Dns.RR) (c : Dns.Name),
      rrOf (octetsOf MI s) (recordRows MI s)[cut.val] = some y ∧ Dns.Name.Equiv y.name c ∧
        CutAbove Zs qn m (zoneOf MI s z.val (zoneRows MI s)[z.val]) c := by
  have hg := hW.ainv.good
  have hgw := hg.toW MI none
  obtain ⟨rest, hx⟩ := drop_of_at (hW.named.2.2 st hst)
  obtain rfl : z = best := by
    rcases ds_zone_cases MI s best rp.qtype at_ z hz with h | ⟨hqd, st', cut', ⟨hst', hc', ha'⟩⟩
    · exact h
    · rw [hst, ok.injEq] at hst'; subst hst'
      rw [ho, ok.injEq, Option.some.injEq] at hc'; subst hc'
      rw [hb, ok.injEq] at ha'; subst ha'
      exact absurd ⟨hqd, rfl⟩ hnds
  obtain ⟨bl, hbs, -⟩ := best_zone_full MI hlaw hgw st at_ rp.qclass m rest hW.named.1 hx hzone
  obtain ⟨hzl, hzcls, -, len_eq, longest⟩ := hbs z rfl
  obtain ⟨inRows, y, row, c, isCut, atCut⟩ := cut_row MI hlaw hgw z (by rw [← zoneRows_length MI hgw]; exact hzl) st at_ m
    rest hW.named.1 hx _ hzl (DnsResponderLookupNegative.origin_at MI hgw z.val hzl) ho
  refine ⟨rfl, hzl, inRows, y, c, row.rr, atCut, {
    isZone := by rw [← hW.zones]; exact zoneOf_mem MI s z.val hzl
    rclass := Fin.ext (by show (fin16 _).val = _; rw [fin16_val, hzcls, hW.qclass])
    closest := fun zd held rclass above => ?_
    isCut := isCut
    below := below_trans row.above_name (below_of_eqv atCut) }⟩
  obtain ⟨p, hp, rfl⟩ := mem_zones MI s (by rw [hW.zones]; exact held)
  have := congrArg Fin.val rclass
  exact (longest p hp hp (UScalar.eq_of_val_eq (by simpa only [zoneOf, fin16_val, hW.qclass] using this)) above).trans_eq len_eq

/-- The zone refers the name on at that cut. -/
theorem CutAbove.left (hg : StoreGood MI config s) {p : Nat} {inUse : p < (zoneRows MI s).length} {c : Dns.Name}
    (cut : CutAbove Zs qn m (zoneOf MI s p (zoneRows MI s)[p]) c) (notDs : ¬ AtCut Zs qn m) :
    LeftAt Zs qn (zoneOf MI s p (zoneRows MI s)[p]) c m where
  isZone := cut.isZone
  rclass := cut.rclass
  isCut := cut.isCut
  below := cut.below
  notDs := fun ⟨ds, same⟩ => notDs ⟨ds, _, cut.isZone, cut.rclass, c, cut.isCut, same⟩
  noZone := fun ⟨zd, isZone, rclass, above, inner⟩ => by
    have ofCut := (zone_rules MI hg p inUse).cuts_ok c cut.isCut
    have := cut.closest zd isZone (rclass.trans cut.rclass) above
    have := lt_of_below ofCut.below ofCut.ne_origin
    have := DnsResponderNames.atOrBelow_length inner
    omega

/-- `referral` at the cut `cut` that `cut_of` finds above the name of the walk. -/
theorem referral_rows (hlaw : DnsResponderArena.MemoryLawful MI)
    (hW : WalkInv MI config held Zs q qn V A m first s rp at_ len) {st : Slice U8} {best z cut : Usize} {b : Bool}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (hzone : responder.store.Server.best_zone MI s st at_ rp.qclass = ok (some best))
    (hz : responder.resolve.Server.ds_zone MI s best rp.qtype at_ = ok z)
    (ho : responder.store.Server.cut_of MI s z st at_ = ok (some cut))
    (hb : responder.resolve.Server.at_cut MI s cut at_ = ok b) (hnds : ¬ (rp.qtype = responder.store.DS ∧ b = true))
    {s1 rp1} (href : responder.resolve.Server.referral MI s rp z cut = ok (.Ok (), s1, rp1)) :
    z = best ∧ rp1.rcode = responder.write.NOERROR ∧ rp1.aa = rp.aa ∧
      ∃ L, Built MI s1 rp1 L ∧ L.an = A ∧ ∃ zd c, ReferralRows Zs qn m zd c L.ns := by
  have hg := hW.ainv.good
  obtain ⟨rfl, inUse, _, y, c, rr, atCut, above⟩ := referral_cut MI hlaw hW hst hzone hz ho hb hnds
  obtain ⟨⟨a, n, g, e⟩, rows⟩ := hW.ainv.rows
  obtain ⟨rfl, rfl, rfl⟩ := rows.isOpen
  obtain rfl := rows.an
  obtain ⟨hrc, haa, -, hres⟩ := DnsResponderLookupReferral.referral_ref MI hlaw (rows := recordRows MI s) (o := octetsOf MI s)
    { good := hg, data := hW.ainv.data, rows := rfl, oct := rfl, built := rows.built, allFrom := rows.allFrom } z cut
    (DnsResponderLookupTail.cut_lt MI ho) href
  obtain ⟨_, yc, hyc, N, G, E, hS, hN, -, -⟩ := hres rfl
  obtain rfl : y = yc := Option.some.inj (rr.symm.trans hyc)
  refine ⟨rfl, hrc, haa, _, hS.built, rfl, _, c, { above with ns := fun x => (hN x).trans ⟨?_, ?_⟩ }⟩
  · rintro ⟨j, hj, zone, kind, hjr, owner⟩
    exact ⟨(mem_rows MI).mpr ⟨_, List.getElem_mem hj, by rw [zone], hjr⟩, by rw [type_val hjr, kind, NS_val]; rfl, eqv_trans' owner atCut⟩
  · rintro ⟨mem, type, owner⟩
    obtain ⟨j, hj, hjr, zone⟩ := (DnsResponderLookupExact.mem_zoneRRs MI s z.val x).mp mem
    exact DnsResponderLookupReferral.nsRow_of hj (UScalar.eq_of_val_eq zone) (kind_of_type hjr (by rw [type, NS_val]; rfl)) hjr
      (eqv_trans' owner (eqv_symm atCut))

/-- RFC 1034 4.3.2 step 3b, at the name `m`: the referral has every NS RR of the cut. -/
theorem ReferralRows.referral (hg : StoreGood MI config s) {zd : Dns.Zone × Fin (2 ^ 16) × List Dns.RR} {c : Dns.Name} {N : List Dns.RR}
    (rows : ReferralRows (dataOf MI s).zones qn m zd c N) {zd' : Dns.Zone × Fin (2 ^ 16) × List Dns.RR} {c' : Dns.Name}
    (left : LeftAt (dataOf MI s).zones qn zd' c' m) {r : Dns.RR} (mem : r ∈ zd'.2.2) (type : r.type.val = Dns.RRType.ns)
    (owner : Dns.Name.Equiv r.name c') : r ∈ N := by
  obtain ⟨p, hp, rfl⟩ := mem_zones MI s rows.isZone
  have above := below_trans rows.below ((zone_rules MI hg p hp).cuts_ok c rows.isCut).below
  obtain rfl := left.closest hg hp rows.rclass above rows.closest
  obtain rfl := cut_above_unique hg hp rows.isCut left.isCut rows.below left.below
  exact (rows.ns r).mpr ⟨mem, type, owner⟩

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
  obtain ⟨rfl, hrc, haa, L, hB, hLA, zd, c, rows⟩ := referral_rows MI hlaw hW hst hzone hz ho hb hnds href
  obtain ⟨rest, hx⟩ := drop_of_at (hW.named.2.2 st hst)
  have hnc := not_contained_cut MI hlaw hW.ainv.good st at_ rp.qclass m rest hW.named.1 hx hzone ho
  refine walk_close MI hW L hB (fun x hx => by rw [hLA]; exact hx) ?_ (by rw [hLA]; exact hW.told)
    (by rw [hLA]; exact hW.targets)
    (.noError hrc (hW.noLoop MI hlaw hnl fun _ _ x hx _ => by rw [hLA] at hx; exact hx)) (fun hf => by rw [haa]; exact (hW.later hf).1) ?_
    (fun full _ hfn _ _ => ⟨fun h43 zd hzd hzc c hc hmc =>
        absurd ⟨h43, zd, hzd, hzc, c, hc, hmc⟩ (nc_referral MI hlaw hW hst hzone hz ho hb hnds),
      fun zd' c' left r mem _ type owner => ⟨r, ?_, sameRR_refl r⟩⟩)
  · intro full _ _ _ zd hin
    exact absurd hin.2.2.1 (hnc zd (by rw [hW.zones]; exact hin.1) (by rw [hin.2.1, hW.qclass]))
  · intro _ ⟨zd, hzd, hzc, hc⟩
    exact absurd hc (hnc zd (by rw [hW.zones]; exact hzd) (by rw [hzc, hW.qclass]))
  · rw [hfn]
    rw [← hW.zones] at rows left
    exact rows.referral MI hW.ainv.good left mem type owner

end Referral

end DnsResponderLookupChain
