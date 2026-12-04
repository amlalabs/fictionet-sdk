import DnsEngine.Lemmas.Responder.Lookup.Content
import DnsEngine.Lemmas.Responder.Lookup.Exact
import DnsEngine.Lemmas.Responder.Lookup.Absent
import DnsEngine.Lemmas.Responder.Lookup.Tail
import DnsEngine.Lemmas.Responder.Lookup.Chain

/-! # `DoneGroups` fields from the lookup's walk

The fields of `DoneGroups` (DnsResponderLookupContent) proved by following
`Server::follow` name by name (`Follows`, `OneName`) with the answer
section's invariant `AInv`.

* `done_rcode`: the RCODE of a complete answer is NOERROR, NXDOMAIN, REFUSED
  or YXDOMAIN (RFC 1035 4.1.1, RFC 6672 2.2), so at most 6. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderLift DnsResponderLookupFrame DnsResponderFinish DnsResponderLookupBuilt
open DnsResponderLookupDone DnsResponderLookupNegative DnsResponderLookupContent
open DnsResponderEchoed (echoReply)
open DnsResponderLookup (staged0)

namespace DnsResponderLookupMisc

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

variable {M Z R B O S X : Type}

theorem NOERROR_val : responder.write.NOERROR.val = 0 := by unfold responder.write.NOERROR; rfl
theorem NXDOMAIN_val : responder.write.NXDOMAIN.val = 3 := by unfold responder.write.NXDOMAIN; rfl
theorem REFUSED_val : responder.write.REFUSED.val = 5 := by unfold responder.write.REFUSED; rfl
theorem YXDOMAIN_val : responder.write.YXDOMAIN.val = 6 := by unfold responder.write.YXDOMAIN; rfl

/-! ## The RCODE -/

/-- One `one_name` call from a reply with NOERROR and nothing past the
answer section: when it completes the answer, an RCODE of at most 6; when it
goes on to the name at `a`, NOERROR, nothing past the answer section, and
that name staged. -/
theorem one_name_rcode (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    (hI : AInv MI config held .Answer A s rp) (hrc : rp.rcode = responder.write.NOERROR)
    {at_ len : Usize} {m : Dns.Name} (hm : NameIs MI s rp at_ len m) (first : Bool) (ask : responder.Ask)
    {v : responder.resolve.Step} {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (h : responder.resolve.Server.one_name MI s rp at_ len first ask = ok (.Ok v, s', rp')) :
    (v = .Done → rp'.rcode.val ≤ 6) ∧
    (∀ a l, v = .Next a l → ∃ A' m', AInv MI config held .Answer A' s' rp' ∧
      rp'.rcode = responder.write.NOERROR ∧ NameIs MI s' rp' a l m') := by
  have h0 : rp.rcode.val ≤ 6 := by rw [hrc, NOERROR_val]; omega
  have hc := one_name_cases MI s rp at_ len first ask h v rfl
  have hb1 : ∀ b1 : Bool, AInv MI config held .Answer A s { rp with aa := b1 } := fun b1 =>
    hI.head rp.rcode b1 rp.blocked
  cases hc with
  | loop hf hfo =>
    have h2 : responder.write.SERVFAIL.val = 2 := by unfold responder.write.SERVFAIL; rfl
    exact ⟨fun _ => by show responder.write.SERVFAIL.val ≤ 6; omega, fun a l hv => by cases hv⟩
  | outsideFirst hf hst hbz hout =>
    refine ⟨fun _ => ?_, fun a l hv => by cases hv⟩
    unfold responder.resolve.Server.outside at hout
    obtain ⟨st1, -, hout⟩ := bind_eq_ok hout
    obtain ⟨b1, -, hout⟩ := bind_eq_ok hout
    split at hout
    · simp only [ok.injEq, Prod.mk.injEq] at hout
      obtain ⟨rfl, rfl⟩ := hout
      simp only [NXDOMAIN_val]; omega
    · simp only [ok.injEq, Prod.mk.injEq] at hout
      obtain ⟨rfl, rfl⟩ := hout
      simp only [REFUSED_val]; omega
  | outsideLater hf hfo hst hbz => exact ⟨fun _ => h0, fun a l hv => by cases hv⟩
  | referral hfr hst hbz hz hcut hat hnds href =>
    obtain ⟨e1, -, -, -⟩ := referral_ainv MI hlaw hI (by simp [rank]) _ _ href
    exact ⟨fun _ => by rw [e1, NOERROR_val]; omega, fun a l hv => by cases hv⟩
  | dsNode hfr hst hbz hz hcut hat hds hnode =>
    rename_i st best z cut
    have hzl := ds_zone_lt MI best (best_zone_lt MI hlaw hI.good st at_ _ best hbz) _ _ z hz
    obtain ⟨hN1, hN2⟩ := DnsResponderLookupExact.node_ainv MI hlaw (hb1 (first || rp.aa)) z at_ len hzl m hm.1
      hm.2.2 hnode
    refine ⟨fun hv => ?_, fun a l hv => ?_⟩
    · subst hv
      obtain ⟨-, Bs, ph, -, -, -, -, -, hr⟩ := hN2 rfl
      rcases hr with hr | hr <;> rw [hr]
      · exact h0
      · rw [NOERROR_val]; omega
    · subst hv
      obtain ⟨-, -, -, ⟨e1, -, -⟩, c, -, y, -, -, -, -, I1, t, -, htv, hl, hst1⟩ := hN1 a l rfl
      exact ⟨_, t, I1, e1.trans hrc, htv, hl, hst1⟩
  | node hfr hst hbz hz hcut hex hnode =>
    rename_i st best z
    have hzl := ds_zone_lt MI best (best_zone_lt MI hlaw hI.good st at_ _ best hbz) _ _ z hz
    obtain ⟨hN1, hN2⟩ := DnsResponderLookupExact.node_ainv MI hlaw (hb1 (first || rp.aa)) z at_ len hzl m hm.1
      hm.2.2 hnode
    refine ⟨fun hv => ?_, fun a l hv => ?_⟩
    · subst hv
      obtain ⟨-, Bs, ph, -, -, -, -, -, hr⟩ := hN2 rfl
      rcases hr with hr | hr <;> rw [hr]
      · exact h0
      · rw [NOERROR_val]; omega
    · subst hv
      obtain ⟨-, -, -, ⟨e1, -, -⟩, c, -, y, -, -, -, -, I1, t, -, htv, hl, hst1⟩ := hN1 a l rfl
      exact ⟨_, t, I1, e1.trans hrc, htv, hl, hst1⟩
  | ent hfr hst hbz hz hcut hex hne hneg =>
    rename_i st best z
    have hzl := ds_zone_lt MI best (best_zone_lt MI hlaw hI.good st at_ _ best hbz) _ _ z hz
    obtain ⟨-, hr⟩ := negative_ainv MI hlaw (hb1 (first || rp.aa)) (by simp [rank]) z hzl _ hneg
    obtain ⟨-, e1, -, -⟩ := hr rfl
    exact ⟨fun _ => by rw [e1, NOERROR_val]; omega, fun a l hv => by cases hv⟩
  | dname hfr hst hbz hz hcut hex hne hdab hdn =>
    rename_i st best z d
    obtain ⟨rest, hrest⟩ := drop_of_at (hm.2.2 st hst)
    obtain ⟨hj, y, hdl, -, -, hk, -⟩ := dname_above_some MI hlaw hI.good z st at_ m rest hm.1 hrest d hdab
    obtain ⟨hil, y', t, -, -, -, -, hdone, hnext⟩ := DnsResponderLookupExact.dname_ainv MI hlaw
      (hb1 (first || rp.aa)) d at_ len hdl (fun hj' => hk) m hm.1 hm.2.1 hm.2.2 hdn
    refine ⟨fun hv => ?_, fun a l hv => ?_⟩
    · subst hv
      obtain ⟨_, _, outcome⟩ := hdone rfl
      rcases outcome with ⟨-, e1, -⟩ | ⟨-, ⟨e1, -, -⟩, -⟩
      · rw [e1, YXDOMAIN_val]
      · rw [e1]
        exact h0
    · subst hv
      obtain ⟨A1, -, ⟨e1, -, -⟩, -, hval, hl, hst1, I1, -⟩ := hnext a l rfl
      exact ⟨_, _, I1, e1.trans hrc, hval, hl, hst1⟩
  | absent hfr hst hbz hz hcut hex hne hdab hab =>
    rename_i st best z
    have hzl := ds_zone_lt MI best (best_zone_lt MI hlaw hI.good st at_ _ best hbz) _ _ z hz
    have hA := DnsResponderLookupAbsent.absent_spec MI hlaw (hb1 (first || rp.aa)) hrc z hzl at_ len m
      (hm.head rp.rcode (first || rp.aa) rp.blocked) ask hab
    have hNx : ∀ {A0 aa0}, DnsResponderLookupAbsent.NxOut MI config held A0 aa0 (.Ok v) s' rp' →
        (v = .Done → rp'.rcode.val ≤ 6) ∧
        (∀ a l, v = .Next a l → ∃ A' m', AInv MI config held .Answer A' s' rp' ∧
          rp'.rcode = responder.write.NOERROR ∧ NameIs MI s' rp' a l m') := by
      intro A0 aa0 hx
      refine ⟨fun hv => ?_, fun a l hv => absurd (congrArg core.result.Result.Ok hv) (hx.2 a l)⟩
      subst hv
      obtain ⟨-, e1, -⟩ := hx.1 rfl
      rw [e1, NXDOMAIN_val]; omega
    rcases hA with ⟨k, -, -, -, -, hW, hX⟩ | ⟨-, hX⟩
    · by_cases hO : DnsResponderLookupAbsent.Occupied MI s z (Dns.wildcardLabel :: m.drop k)
      · obtain ⟨_, _, hw⟩ := hW hO
        refine ⟨fun hv => ?_, fun a l hv => ?_⟩
        · subst hv
          obtain ⟨L', -, -, e1, -⟩ := hw.1 rfl
          rw [e1, NOERROR_val]; omega
        · subst hv
          obtain ⟨t, L', hni, I1, -, e1, -⟩ := hw.2 a l rfl
          obtain ⟨g, d, L, hb, hf, ho⟩ := I1
          exact ⟨L.an, t, ⟨g, d, L, hb, hf, ho, rfl⟩, e1, hni⟩
      · exact hNx (hX hO)
    · exact hNx hX

/-- Along `Follows` from a reply with NOERROR and nothing past the answer
section, the completed answer's RCODE is at most 6. -/
theorem follows_rcode (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {ask : responder.Ask}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {at_ len : Usize} {first : Bool}
    {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (hF : Follows MI ask s rp at_ len first s' rp') :
    ∀ A m, AInv MI config held .Answer A s rp → rp.rcode = responder.write.NOERROR →
      NameIs MI s rp at_ len m → rp'.rcode.val ≤ 6 := by
  induction hF with
  | done h => exact fun A m hI hrc hm => (one_name_rcode MI hlaw hI hrc hm _ ask h).1 rfl
  | next h1 _ ih =>
    intro A m hI hrc hm
    obtain ⟨A', m', I', hrc', hm'⟩ := (one_name_rcode MI hlaw hI hrc hm _ ask h1).2 _ _ rfl
    exact ih A' m' I' hrc' hm'

/-- The walk's start for a complete answer (`DoneGiven`): the store
invariant, no record yet, NOERROR, and the question's name staged at the
front. -/
theorem done_start (MI : responder.Memory M Z R B O S X) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {query : Slice U8} {ask : responder.Ask} {m : Dns.Message}
    {q : Dns.Question} {Q : responder.read.Query} {asked : responder.read.Asked} {t : S} {len1 : Usize}
    {s1 : Slice U8} {self1 : responder.Server M Z R B O S X} {rp1 : responder.write.Reply} {L : Secs}
    (hc : DoneGiven MI config s query ask m q Q asked t len1 s1 self1 rp1 L) :
    AInv MI config (dataOf MI (staged0 s t)).held .Answer [] (staged0 s t)
        (echoReply Q.opt.isSome responder.write.NOERROR len1 asked) ∧
      (echoReply Q.opt.isSome responder.write.NOERROR len1 asked).rcode = responder.write.NOERROR ∧
      NameIs MI (staged0 s t) (echoReply Q.opt.isSome responder.write.NOERROR len1 asked) 0#usize
        (echoReply Q.opt.isSome responder.write.NOERROR len1 asked).qname_len q.qname ∧
      Follows MI ask (staged0 s t) (echoReply Q.opt.isSome responder.write.NOERROR len1 asked) 0#usize
        (echoReply Q.opt.isSome responder.write.NOERROR len1 asked).qname_len true self1 rp1 := by
  obtain ⟨hg, hd, hqr, hop, hq1, hver0, hxfr, hcls, hread, hid, hfl, hkind, hclass, hn, hs, ht, hlen1, hl1, hat1,
    hfol, hb, hf⟩ := hc
  obtain ⟨⟨st0, hst0, hstl, hmax0⟩, ⟨rows, hrows⟩, hrows1, -⟩ := DnsResponderUndecoded.store_ready MI config s hg
  have hl1' := hl1 st0 hst0
  have hdw : Dns.decodeWith true (wireOf query.val) = .ok m := hd
  have hv : q.qname.Valid := Dns.Wire.decode_question_names hdw q (by rw [hq1]; exact List.mem_singleton_self q)
  have hfl1 : q.qname.flat.length ≤ 255 := by rw [Dns.Wire.length_flat]; exact hv.2
  have hg0 : DnsResponderStore.StoreGood MI config (staged0 s t) :=
    DnsResponderStore.StoreGood.frame MI hg t s.arenas.sections s.scratch
      (fun x hx => by rw [hst0, ok.injEq] at hx; subst hx; exact ⟨s1, ht, hl1'⟩) (fun rs h => ⟨rs, h, rfl⟩)
  have hb0 : Built MI (staged0 s t) (echoReply Q.opt.isSome responder.write.NOERROR len1 asked) Secs.empty :=
    built_empty MI _ _ s1 ht rows hrows (by simp only [echoReply]; omega) (hrows1 rows hrows) rfl rfl rfl rfl
  refine ⟨⟨hg0, rfl, Secs.empty, hb0,
    ⟨fun x hx => by simp [Secs.all, Secs.empty] at hx, fun x hx => by simp [Secs.empty] at hx⟩,
    ⟨rfl, rfl, rfl⟩, rfl⟩, rfl, ⟨hv, hlen1, fun st h => by rw [ht, ok.injEq] at h; subst h; exact hat1⟩,
    follow_follows MI _ _ ask hfol⟩

/-- `DoneGroups.rcode`: the RCODE of a complete answer is at most 6. -/
theorem done_rcode (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI) :
    ∀ {config s query ask m q Q asked t len1 s1 self1 rp1 L},
      DoneGiven MI config s query ask m q Q asked t len1 s1 self1 rp1 L → rp1.rcode.val ≤ 6 := by
  intro config s query ask m q Q asked t len1 s1 self1 rp1 L hc
  obtain ⟨I0, hrc0, hn0, hF⟩ := done_start MI hc
  exact follows_rcode MI hlaw hF [] q.qname I0 hrc0 hn0


/-! ## The message fits (RFC 1035 4.1, 4.1.1, 4.1.3; RFC 6891 6.1.1) -/

theorem forall₂_mem_right {α β : Type} {Rel : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ Rel l₁ l₂ → ∀ {x}, x ∈ l₂ → ∃ a ∈ l₁, Rel a x
  | _, _, .nil, _, hx => by cases hx
  | _, _, .cons h t, _, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, List.mem_cons_self .., h⟩
    · obtain ⟨a, ha, hr⟩ := forall₂_mem_right t hx
      exact ⟨a, List.mem_cons_of_mem _ ha, hr⟩

/-- Every RR of the zones held fits the wire (`RRFits`). -/
theorem held_fits (MI : responder.Memory M Z R B O S X) {config : responder.Config}
    {s : responder.Server M Z R B O S X} (hg : DnsResponderStore.StoreGood MI config s) :
    ∀ a ∈ (dataOf MI s).held, Dns.Wire.RRFits a := by
  intro a ha
  simp only [dataOf, List.mem_filterMap] at ha
  obtain ⟨r, hr, hra⟩ := ha
  obtain ⟨x, hx⟩ := hg.rows r hr
  have hxa : x = a := Option.some.inj (hx.rr.symm.trans hra)
  subst hxa
  exact (DnsResponderStore.rowOk_rrFits hx hg.sizes.octets).1

/-- A row written in full for an RR taken from the zones: the RR fits the
wire. The owner, TYPE and RDATA format from the row (`RowFlat`), the
RDLENGTH from the held RR it copies or, for a synthesized CNAME, from its
target's 255 octets. -/
theorem rrFits_of_row {held : List Dns.RR} (hh : ∀ a ∈ held, Dns.Wire.RRFits a) {bytes : List Std.U8}
    {r : fictionet_proto_dns.dns_message.Record} {x : Dns.RR} (hr : RowFlat bytes r x) (hx : FromZones held x) :
    Dns.Wire.RRFits x := by
  obtain ⟨h41, hty, -, -, -, -, -, -, -, hv, hfit⟩ := hr
  refine ⟨hv, by rw [hty]; exact h41, hfit, ?_⟩
  rcases hx with ⟨a, ha, hxa⟩ | ⟨a, ha, -, -, hxa⟩ | ⟨d, -, -, -, -, -, n, hn, hnv⟩
  · rw [hxa]; exact (hh a ha).2.2.2
  · rw [hxa]; exact (hh a ha).2.2.2
  · rw [hn]
    have h1 : (Dns.flatRData (.cname n)).length = n.flat.length := rfl
    have h2 := hnv.2
    rw [← Dns.Wire.length_flat] at h2
    omega

/-- `DoneGroups.fits` given the one fact of the walk it needs beyond `Room`:
a reply with glue or other addresses has an answer or an authority RR (the
addresses are those of their targets). -/
theorem done_fits_of (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {s : responder.Server M Z R B O S X} {query : Slice U8} {ask : responder.Ask}
    {m : Dns.Message} {q : Dns.Question} {Q : responder.read.Query} {asked : responder.read.Asked} {t : S}
    {len1 : Usize} {s1 : Slice U8} {self1 : responder.Server M Z R B O S X} {rp1 : responder.write.Reply}
    {L : Secs} (hc : DoneGiven MI config s query ask m q Q asked t len1 s1 self1 rp1 L)
    (hadd : L.gl ++ L.ex ≠ [] → L.an ++ L.ns ≠ []) :
    Dns.Wire.MessageFits (fullOf config.udp_payload Q rp1 q L) := by
  obtain ⟨hg, hd, hqr, hop, hq1, hver0, hxfr, hcls, hread, hid, hfl, hkind, hclass, hn, hs, ht, hlen1, hl1, hat1,
    hfol, hb, hf⟩ := hc
  obtain ⟨⟨st0, hst0, hstl, hmax0⟩, ⟨rows, hrows⟩, hrows1, -⟩ := DnsResponderUndecoded.store_ready MI config s hg
  have hl1' := hl1 st0 hst0
  have hdw : Dns.decodeWith true (wireOf query.val) = .ok m := hd
  have hv : q.qname.Valid := Dns.Wire.decode_question_names hdw q (by rw [hq1]; exact List.mem_singleton_self q)
  have hfl1 : q.qname.flat.length ≤ 255 := by rw [Dns.Wire.length_flat]; exact hv.2
  have hL0 : StageLen MI (staged0 s t) st0.length := by
    intro x hx; rw [ht, ok.injEq] at hx; subst hx; exact hl1'
  obtain ⟨hmv, -, -⟩ := follow_moves MI hlaw len1.val st0.length (staged0 s t)
    (echoReply Q.opt.isSome responder.write.NOERROR len1 asked) ask (by simp [echoReply]) hL0
    (DnsResponderLookup.rowsShort_staged MI s _ (DnsResponderLookup.storeGood_rowsShort MI hlaw hg))
    (by simp only [echoReply]; omega) hfol
  have hR0 : Room MI (staged0 s t) (echoReply Q.opt.isSome responder.write.NOERROR len1 asked) :=
    ⟨rows, hrows, by
      have := hrows1 rows hrows; have h0 : (0#usize : Usize).val = 0 := rfl; simp only [echoReply]; omega⟩
  obtain ⟨rr, hrr, hroom⟩ := hmv.room hR0
  obtain ⟨st, rows1, hst, hrows1', hstg, hA, hN, hG, hE, hcnt, fA, fN, fG, fE⟩ := hb
  rw [hrows1', ok.injEq] at hrr; subst hrr
  have h65 : rows1.length ≤ 65536 := by
    obtain ⟨sec, st', hsec, -, -, hsec65, -⟩ := hg.sizes.arenas
    obtain ⟨t', t2, he, -, hsc⟩ := hmv.keeps
    obtain ⟨rs', h', hl'⟩ := hsc sec hsec
    have h2 : MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref t2 = ok rows1 := by
      rw [he] at hrows1'; exact hrows1'
    rw [h', ok.injEq] at h2; subst h2
    omega
  have hh := held_fits MI hg
  have hrow : ∀ {l : List fictionet_proto_dns.dns_message.Record} {xs : List Dns.RR},
      List.Forall₂ (RowFlat (st.val.take rp1.staged.val)) l xs → (∀ x ∈ xs, x ∈ L.all) →
      ∀ x ∈ xs, Dns.Wire.RRFits x := by
    intro l xs hl hsub x hx
    obtain ⟨a, -, ha⟩ := forall₂_mem_right hl hx
    exact rrFits_of_row hh ha (hf.1 x (hsub x hx))
  have hgl : L.gl.length + L.ex.length ≠ 0 → L.an.length + L.ns.length ≠ 0 := by
    intro h0 h1
    apply hadd
    · intro he; have := congrArg List.length he; rw [List.length_append] at this; exact h0 this
    · have h2 : L.an = [] ∧ L.ns = [] := ⟨List.eq_nil_of_length_eq_zero (by omega),
        List.eq_nil_of_length_eq_zero (by omega)⟩
      rw [h2.1, h2.2]; rfl
  have hol := optN_le rp1
  have hadds : (DnsResponderError.addsOf (optFor config.udp_payload Q rp1)).length = optN rp1 := by
    unfold optFor optN; split <;> rfl
  unfold fullOf DnsResponderTrunc.reply
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact hv
  · exact hrow fA (fun x hx => by simp [Secs.all, hx])
  · exact hrow fN (fun x hx => by simp [Secs.all, hx])
  · intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · unfold optFor at ha
      split at ha
      · simp only [DnsResponderError.addsOf, List.mem_singleton] at ha
        subst ha
        unfold optOf
        split <;> simp [Dns.Wire.AddFits, Dns.Wire.OptFits, edeBlocked, Dns.Encode.option]
      · simp [DnsResponderError.addsOf] at ha
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      rcases List.mem_append.mp hx with hx | hx
      · exact hrow fG (fun y hy => by simp [Secs.all, hy]) x hx
      · exact hrow fE (fun y hy => by simp [Secs.all, hy]) x hx
  · unfold optFor; split <;> simp [DnsResponderError.addsOf, Dns.optCount, List.filter_append, List.filter_map, Function.comp_def]
  · simp only [Dns.CountsFit, List.length_singleton, List.length_append, List.length_map, hadds]
    rcases Nat.eq_zero_or_pos (L.gl.length + L.ex.length) with h0 | h0
    · refine ⟨by omega, by omega, by omega, by omega⟩
    · have := hgl (by omega)
      refine ⟨by omega, by omega, by omega, by omega⟩

/-! ## The sections of a complete answer (RFC 2181 5, 5.5, 8; RFC 2308; RFC 9471 3.1) -/

/-! ## No NS or SOA RR in the answer before the last name -/

/-- No RR of `A` is an NS or SOA RR. -/
def NoNsSoa (A : List Dns.RR) : Prop :=
  ∀ x ∈ A, x.type.val ≠ Dns.RRType.ns ∧ x.type.val ≠ Dns.RRType.soa

/-- The rows of `rp` stand only for an answer section with no NS or SOA RR. -/
def AnOk (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (rp : responder.write.Reply) : Prop :=
  ∀ L, Built MI s rp L → NoNsSoa L.an

theorem noNsSoa_append {A B : List Dns.RR} (hA : NoNsSoa A) (hB : NoNsSoa B) : NoNsSoa (A ++ B) := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact hA x hx
  · exact hB x hx

theorem noNsSoa_single {x : Dns.RR} (h : x.type.val = 5 ∨ x.type.val = 39) : NoNsSoa [x] := by
  intro y hy
  rw [List.mem_singleton] at hy; subst hy
  rcases h with h | h <;> rw [h] <;> exact ⟨by decide, by decide⟩

theorem anOk_of_ainv {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}
    {ph : responder.resolve.Part} {A : List Dns.RR} {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} (hI : AInv MI config held ph A s rp) (hA : NoNsSoa A) : AnOk MI s rp := by
  intro L hb
  obtain ⟨-, -, L1, hb1, -, -, ha⟩ := hI
  rw [← built_unique hb1 hb, ha]
  exact hA

/-- A `one_name` call that goes on to another name adds no NS or SOA RR to
the answer: the name's CNAME (node), the DNAME and the CNAME made from it
(RFC 6672 3.1), or the RRs of a wildcard that owns a CNAME (RFC 4592 3.3.1),
which owns no other RR but the ones a CNAME may sit with
(`Dns.CnameExclusive`, RFC 2181 10.1). -/
theorem one_name_next_ok (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : Inv MI config held .Answer s rp)
    (at_ len : Usize) (hn : NameIn MI s rp at_ len) (hrc : rp.rcode = responder.write.NOERROR)
    (hok : AnOk MI s rp) (first : Bool) (ask : responder.Ask) {a l : Usize}
    {s1 : responder.Server M Z R B O S X} {rp1 : responder.write.Reply}
    (h : responder.resolve.Server.one_name MI s rp at_ len first ask = ok (.Ok (.Next a l), s1, rp1)) :
    AnOk MI s1 rp1 := by
  obtain ⟨hg, hd, L0, hb0, hf0, ho0⟩ := hI
  have hAI : AInv MI config held .Answer L0.an s rp := ⟨hg, hd, L0, hb0, hf0, ho0, rfl⟩
  have hA0 := hok L0 hb0
  have hAh : ∀ b1 : Bool, AInv MI config held .Answer L0.an s { rp with aa := b1 } := fun b1 =>
    hAI.head rp.rcode b1 rp.blocked
  obtain ⟨m, hmv, hml, hmat⟩ := hn
  have hon := DnsResponderLookupNegative.one_name_cases MI s rp at_ len first ask h (.Next a l) rfl
  have hnode : ∀ z, z.val < s.zones_len.val →
      responder.resolve.Server.node MI s { rp with aa := first || rp.aa } z at_ len =
        ok (.Ok (.Next a l), s1, rp1) → AnOk MI s1 rp1 := by
    intro z hzl hnd
    obtain ⟨hnext, -⟩ := DnsResponderLookupExact.node_ainv MI hlaw (hAh (first || rp.aa)) z at_ len hzl m hmv hmat hnd
    obtain ⟨-, -, -, -, c, -, y, hyr, -, hck, -, hI1, -⟩ := hnext a l rfl
    have hy5 : y.type.val = 5 := by
      rw [DnsResponderLookupChain.type_val hyr, hck, DnsResponderStore.CNAME_val]
    exact anOk_of_ainv hI1 (noNsSoa_append hA0 (noNsSoa_single (Or.inl hy5)))
  cases hon with
  | dsNode hfr hst hbz hz hcut hat hds hnd =>
    rename_i st best z cut
    exact hnode z (ds_zone_lt MI best (best_zone_lt MI hlaw hg st at_ _ best hbz) _ _ z hz) hnd
  | node hfr hst hbz hz hcut hex hnd =>
    rename_i st best z
    exact hnode z (ds_zone_lt MI best (best_zone_lt MI hlaw hg st at_ _ best hbz) _ _ z hz) hnd
  | dname hfr hst hbz hz hcut hex hne hdab hdn =>
    rename_i st best z d
    obtain ⟨rest, hrest⟩ := drop_of_at (hmat st hst)
    obtain ⟨hj0, y0, hdl, -, -, hkk, -⟩ := dname_above_some MI hlaw hg z st at_ m rest hmv hrest d hdab
    obtain ⟨hil, y, t, hyr, hyt, htv, hy39, -, hnext⟩ :=
      DnsResponderLookupExact.dname_ainv MI hlaw (hAh (first || rp.aa)) d at_ len hdl (fun hj => hkk) m hmv hml hmat hdn
    obtain ⟨A1, hA1, -, -, -, -, -, hI1, -⟩ := hnext a l rfl
    have hc5 : (DnsResponderLookupExact.synthCname m y t).type.val = 5 := by
      unfold DnsResponderLookupExact.synthCname; rw [DnsResponderStore.fin16_val, DnsResponderStore.CNAME_val]
    have hA1ok : NoNsSoa A1 := by
      rcases hA1 with ⟨rfl, -⟩ | rfl
      · exact hA0
      · exact noNsSoa_append hA0 (noNsSoa_single (Or.inr hy39))
    exact anOk_of_ainv hI1 (noNsSoa_append hA1ok (noNsSoa_single (Or.inl hc5)))
  | absent hfr hst hbz hz hcut hex hne hdab habs =>
    rename_i st best z
    have hzlen := ds_zone_lt MI best (best_zone_lt MI hlaw hg st at_ _ best hbz) _ _ z hz
    have hzl : z.val < (zoneRows MI s).length := by
      rw [DnsResponderStore.zoneRows_length MI (hg.toW MI none)]; exact hzlen
    have hNI : NameIs MI s { rp with aa := first || rp.aa } at_ len m := ⟨hmv, hml, hmat⟩
    obtain ⟨Ls, hLs⟩ := stageLen_of MI hlaw s
    have hmvs := (DnsResponderLookupFrame.absent_moves MI hlaw _ Ls s { rp with aa := first || rp.aa } z at_
      len ask le_rfl hLs (DnsResponderLookup.storeGood_rowsShort MI hlaw hg)
      (DnsResponderLookupChain.name_in MI hlaw hNI hLs) habs).1
    have hout := DnsResponderLookupAbsent.absent_spec MI hlaw (hAh (first || rp.aa)) hrc z hzlen at_ len m hNI ask habs
    have hf := DnsResponderLookupNegative.zone_rr_facts MI hg z.val hzl
    have hce := (hg.zones _ (DnsResponderStore.zoneOf_mem MI s z.val hzl)).2.1
    have hwild : ∀ src cn, DnsResponderLookupAbsent.WildOut MI config held z rp.qtype cn src m L0.an (first || rp.aa)
        (.Ok (.Next a l)) s1 rp1 → AnOk MI s1 rp1 := by
      intro src cn hw
      obtain ⟨t, L, -, -, hB, -, -, ⟨N, hN, hNs⟩, -, -, -, j, y, hat, hy5, -⟩ := hw.2 a l rfl
      have hsrc : ∀ j y, DnsResponderLookupNegative.AtSrc MI s1 z rp.qtype cn src j y →
          y ∈ (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.2 ∧ Dns.Name.Equiv y.name src := by
        intro j y hat
        obtain ⟨hj, hy, hyz, hys, -⟩ := DnsResponderLookupNegative.AtSrc.keeps' hmvs.keeps hat
        exact ⟨(DnsResponderStore.mem_zoneRRs MI s z.val y).mpr ⟨j, hj, by rw [hyz], hy⟩, hys⟩
      obtain ⟨hyM, hys⟩ := hsrc j y hat
      intro L' hb'
      rw [← built_unique hB hb', hN]
      refine noNsSoa_append hA0 (fun x hx => ?_)
      obtain ⟨j', y', hat', rfl⟩ := hNs x hx
      obtain ⟨hyM', hys'⟩ := hsrc j' y' hat'
      have hex := hce y hyM hy5 y' hyM' (DnsResponderStore.eqv_trans hys' (DnsResponderStore.eqv_symm hys))
        ((hf y' hyM').1.trans (hf y hyM).1.symm)
      show y'.type.val ≠ Dns.RRType.ns ∧ y'.type.val ≠ Dns.RRType.soa
      rcases hex with h | h | h | h | h | ⟨h, -⟩ <;> rw [h] <;> exact ⟨by decide, by decide⟩
    rcases hout with ⟨k, -, -, -, -, hw, hnx⟩ | ⟨-, hnx⟩
    · by_cases hwo : DnsResponderLookupAbsent.Occupied MI s z (Dns.wildcardLabel :: m.drop k)
      · exact (hw hwo).elim fun cn h => hwild _ cn h.2
      · exact absurd rfl ((hnx hwo).2 a l)
    · exact absurd rfl (hnx.2 a l)

/-- A completed walk from a reply whose answer has no NS or SOA RR ends with
a `Shape`, and, with an authority RR, an answer with no NS or SOA RR: the
names before the last add none (`one_name_next_ok`), and the last name keeps
the answer when it adds to the authority section (`DnsResponderLookupTail.one_name_fin`). -/
theorem follows_ok (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {ask : responder.Ask}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {at_ len : Usize} {first : Bool}
    {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (hF : DnsResponderLookupNegative.Follows MI ask s rp at_ len first s' rp') :
    Inv MI config held .Answer s rp → NameIn MI s rp at_ len → rp.rcode = responder.write.NOERROR →
      AnOk MI s rp → ∀ L, Built MI s' rp' L → DnsResponderLookupTail.Shape L ∧ (L.ns ≠ [] → NoNsSoa L.an) ∧
        DnsResponderLookupTail.Tl held L := by
  induction hF with
  | done h =>
    intro hI hn hrc hok L hb
    obtain ⟨L0, hb0, -, -⟩ := hI.rows
    have hA : DnsResponderLookupTail.AnIs MI _ _ L0.an := fun L' hb' => by rw [← built_unique hb0 hb']
    obtain ⟨hS, hns, htl⟩ := DnsResponderLookupTail.one_name_fin MI hlaw hI hA _ _ hn _ ask h L hb
    exact ⟨hS, fun hne => by rw [hns hne]; exact hok L0 hb0, htl⟩
  | next h1 _ ih =>
    intro hI hn hrc hok
    obtain ⟨I', hn'⟩ := (one_name_inv MI hlaw hI _ _ hn _ ask h1).2 _ _ rfl
    obtain ⟨L0, hb0, hf0, ho0⟩ := hI.rows
    have hAI : AInv MI config held .Answer L0.an _ _ := ⟨hI.good, hI.data, L0, hb0, hf0, ho0, rfl⟩
    have hrc' := ((DnsResponderLookupAbsent.one_name_ag MI hlaw (DnsResponderLookupAbsent.AG.of_ainv hAI) _ _
      hn hrc _ ask h1).2 _ _ rfl).2.1
    exact ih I' hn' hrc' (one_name_next_ok MI hlaw hI _ _ hn hrc hok _ ask h1)

/-- A complete answer's sections have a `Shape`, and with an authority RR
an answer with no NS or SOA RR. -/
theorem done_ok (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {s : responder.Server M Z R B O S X} {query : Slice U8} {ask : responder.Ask}
    {m : Dns.Message} {q : Dns.Question} {Q : responder.read.Query} {asked : responder.read.Asked} {t : S}
    {len1 : Usize} {s1 : Slice U8} {self1 : responder.Server M Z R B O S X} {rp1 : responder.write.Reply}
    {L : Secs} (hc : DoneGiven MI config s query ask m q Q asked t len1 s1 self1 rp1 L) :
    DnsResponderLookupTail.Shape L ∧ (L.ns ≠ [] → NoNsSoa L.an) ∧ DnsResponderLookupTail.Tl (dataOf MI s).held L := by
  obtain ⟨I0, hrc0, hn0, hF⟩ := done_start MI hc
  obtain ⟨hg, hd, hqr, hop, hq1, hver0, hxfr, hcls, hread, hid, hfl, hkind, hclass, hn, hs, ht, hlen1, hl1, hat1,
    hfol, hb, hf⟩ := hc
  exact follows_ok MI hlaw hF I0.toInv hn0.nameIn hrc0 (anOk_of_ainv I0 (fun x hx => by cases hx)) L hb

/-- A complete answer's sections have a `Shape` (DnsResponderLookupTail):
answer only, the negative SOA, or a referral. -/
theorem done_shape (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {s : responder.Server M Z R B O S X} {query : Slice U8} {ask : responder.Ask}
    {m : Dns.Message} {q : Dns.Question} {Q : responder.read.Query} {asked : responder.read.Asked} {t : S}
    {len1 : Usize} {s1 : Slice U8} {self1 : responder.Server M Z R B O S X} {rp1 : responder.write.Reply}
    {L : Secs} (hc : DoneGiven MI config s query ask m q Q asked t len1 s1 self1 rp1 L) :
    DnsResponderLookupTail.Shape L ∧ AllFrom (dataOf MI s).held L := by
  refine ⟨(done_ok MI hlaw hc).1, ?_⟩
  obtain ⟨hg, hd, hqr, hop, hq1, hver0, hxfr, hcls, hread, hid, hfl, hkind, hclass, hn, hs, ht, hlen1, hl1, hat1,
    hfol, hb, hf⟩ := hc
  exact hf

theorem ns_ne_nil {L : Secs} (h : L.an ++ L.ns = []) : L.an = [] ∧ L.ns = [] := by
  have := congrArg List.length h
  rw [List.length_append, List.length_nil] at this
  exact ⟨List.eq_nil_of_length_eq_zero (by omega), List.eq_nil_of_length_eq_zero (by omega)⟩

/-- `DoneGroups.fits`: the full reply of a complete answer fits the wire
(RFC 1035 4.1, 4.1.1, 4.1.3; RFC 6891 6.1.1). The addresses are those of
the answer's or the referral's targets, so a reply with any has an answer
or an authority RR. -/
theorem done_fits (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI) :
    ∀ {config s query ask m q Q asked t len1 s1 self1 rp1 L},
      DoneGiven MI config s query ask m q Q asked t len1 s1 self1 rp1 L →
        Dns.Wire.MessageFits (fullOf config.udp_payload Q rp1 q L) := by
  intro config s query ask m q Q asked t len1 s1 self1 rp1 L hc
  refine done_fits_of MI hlaw hc fun hne h0 => ?_
  obtain ⟨ha0, hn0⟩ := ns_ne_nil h0
  rcases (done_shape MI hlaw hc).1 with ⟨hn, hg, -, he⟩ | ⟨hg, he, -⟩ | ⟨on, hN, hG, hE, -⟩
  · exact he (fun h1 => hne (by rw [hg, h1]; rfl)) ha0
  · exact hne (by rw [hg, he]; rfl)
  · obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ hne
    rcases List.mem_append.mp hy with hy | hy
    · obtain ⟨-, x, hx, -⟩ := hG y hy; rw [hn0] at hx; cases hx
    · obtain ⟨-, x, hx, -⟩ := hE y hy; rw [hn0] at hx; cases hx

/-- Every authority RR of a complete answer is an NS or SOA RR. -/
theorem shape_ns {L : Secs} (h : DnsResponderLookupTail.Shape L) :
    ∀ x ∈ L.ns, x.type.val = Dns.RRType.ns ∨ x.type.val = Dns.RRType.soa := by
  intro x hx
  rcases h with ⟨hn, -⟩ | ⟨-, -, hs⟩ | ⟨on, hN, -⟩
  · rw [hn] at hx; cases hx
  · exact Or.inr (hs x hx)
  · exact Or.inl (hN x hx).1

/-- An NS or SOA RR and an A or AAAA RR are of different RRSets. -/
theorem ns_addr_sep {a b : Dns.RR} (ha : a.type.val = Dns.RRType.ns ∨ a.type.val = Dns.RRType.soa)
    (hb : b.type.val = Dns.RRType.a ∨ b.type.val = Dns.RRType.aaaa) : ¬ Dns.SameRRSet a b := by
  intro hab
  have he : a.type.val = b.type.val := by rw [hab.2.2.1]
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] at he <;> exact absurd he (by decide)

theorem full_authority (payload : Std.U16) (Q : responder.read.Query) (rp : responder.write.Reply)
    (q : Dns.Question) (L : Secs) : (fullOf payload Q rp q L).authority = L.ns := rfl

theorem full_additionalRRs (payload : Std.U16) (Q : responder.read.Query) (rp : responder.write.Reply)
    (q : Dns.Question) (L : Secs) : (fullOf payload Q rp q L).additionalRRs = L.gl ++ L.ex := by
  unfold fullOf; exact DnsResponderTrunc.reply_additionalRRs _ _ _ _ _ _

/-- `DoneGroups.authoritySep` (RFC 2181 5.5): no authority RR shares an RRSet
with an additional RR: the authority section holds NS or SOA RRs, the
additional section A or AAAA RRs. -/
theorem done_authoritySep (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI) :
    ∀ {config s query ask m q Q asked t len1 s1 self1 rp1 L},
      DoneGiven MI config s query ask m q Q asked t len1 s1 self1 rp1 L →
        ∀ a ∈ (fullOf config.udp_payload Q rp1 q L).authority,
          ∀ b ∈ (fullOf config.udp_payload Q rp1 q L).additionalRRs, ¬ Dns.SameRRSet a b := by
  intro config s query ask m q Q asked t len1 s1 self1 rp1 L hc a ha b hb
  obtain ⟨hS, hf⟩ := done_shape MI hlaw hc
  rw [full_authority] at ha
  rw [full_additionalRRs] at hb
  exact ns_addr_sep (shape_ns hS a ha) (hf.2 b hb)

/-- `DoneGroups.extraNotGlue` (RFC 9471 3.1): no other address of a complete
answer is in-domain glue: outside a referral the authority section has no
NS RR; in a referral every NS RR has the cut's owner, so an address
`RefAddr .NotGlue` took is below none of them. -/
theorem done_extraNotGlue (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI) :
    ∀ {config s query ask m q Q asked t len1 s1 self1 rp1 L},
      DoneGiven MI config s query ask m q Q asked t len1 s1 self1 rp1 L →
        ∀ r ∈ L.ex, ¬ Dns.InDomainGlue m (fullOf config.udp_payload Q rp1 q L) r := by
  intro config s query ask m q Q asked t len1 s1 self1 rp1 L hc y hy hgl
  obtain ⟨-, ns', hns', -, hnt', -, t', -, he', hb'⟩ := hgl
  rw [full_authority] at hns'
  rcases (done_shape MI hlaw hc).1 with ⟨hn, -⟩ | ⟨-, -, hs⟩ | ⟨on, hN, hG, hE, -⟩
  · rw [hn] at hns'; cases hns'
  · rw [hs ns' hns'] at hnt'; exact absurd hnt' (by decide)
  · obtain ⟨-, ns, hns, -, -, t, -, he, -, hnb⟩ := hE y hy
    have hnn : Dns.Name.Equiv ns'.name ns.name :=
      DnsResponderStore.eqv_trans (hN ns' hns').2 (DnsResponderStore.eqv_symm (hN ns hns).2)
    have htt : Dns.Name.Equiv t' t := DnsResponderStore.eqv_trans (DnsResponderStore.eqv_symm he') he
    exact hnb rfl (DnsResponderStore.below_congr htt hnn hb')

/-- `DoneGroups.extraSep` (RFC 2181 5.5): no other address of a complete
answer shares an RRSet with an answer, authority or glue RR. Answer: the
pass adds no RR of an answer RR's RRSet (`AnSep`); authority: NS or SOA
against A or AAAA; glue: in a referral the glue's targets are below the
cut's owner and the other addresses' are not. -/
theorem done_extraSep (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI) :
    ∀ {config s query ask m q Q asked t len1 s1 self1 rp1 L},
      DoneGiven MI config s query ask m q Q asked t len1 s1 self1 rp1 L →
        ∀ r ∈ L.ex, ∀ x ∈ L.an ++ L.ns ++ L.gl, ¬ Dns.SameRRSet x r := by
  intro config s query ask m q Q asked t len1 s1 self1 rp1 L hc r hr x hx hxr
  obtain ⟨hS, hf⟩ := done_shape MI hlaw hc
  have hrt := hf.2 r (List.mem_append_right _ hr)
  have hsep : DnsResponderLookupRRSets.AnSep L → x ∈ L.an → False := fun h hxa =>
    h r (List.mem_append_right _ hr) x hxa hxr
  rcases List.mem_append.mp hx with hx | hx
  · rcases List.mem_append.mp hx with hx | hx
    · rcases hS with ⟨-, -, h, -⟩ | ⟨-, he, -⟩ | ⟨-, -, -, -, h⟩
      · exact hsep h hx
      · rw [he] at hr; cases hr
      · exact hsep h hx
    · exact ns_addr_sep (shape_ns hS x hx) hrt hxr
  · rcases hS with ⟨-, hg, -⟩ | ⟨-, he, -⟩ | ⟨on, hN, hG, hE, -⟩
    · rw [hg] at hx; cases hx
    · rw [he] at hr; cases hr
    · obtain ⟨-, ns', hns', -, -, t', -, he', hb', -⟩ := hG x hx
      obtain ⟨-, ns, hns, -, -, t, -, he, -, hnb⟩ := hE r hr
      have hnn : Dns.Name.Equiv ns'.name ns.name :=
        DnsResponderStore.eqv_trans (hN ns' hns').2 (DnsResponderStore.eqv_symm (hN ns hns).2)
      have htt : Dns.Name.Equiv t' t :=
        DnsResponderStore.eqv_trans (DnsResponderStore.eqv_symm he')
          (DnsResponderStore.eqv_trans hxr.1 he)
      exact hnb rfl (DnsResponderStore.below_congr htt hnn (hb' rfl))

/-- `DoneGroups.answerSep` (RFC 2181 5.5) given its authority half: no
additional RR of a complete answer shares an RRSet with an answer RR
(`AnSep`). -/
theorem done_answerSep_of (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {s : responder.Server M Z R B O S X} {query : Slice U8} {ask : responder.Ask}
    {m : Dns.Message} {q : Dns.Question} {Q : responder.read.Query} {asked : responder.read.Asked} {t : S}
    {len1 : Usize} {s1 : Slice U8} {self1 : responder.Server M Z R B O S X} {rp1 : responder.write.Reply}
    {L : Secs} (hc : DoneGiven MI config s query ask m q Q asked t len1 s1 self1 rp1 L)
    (hns : ∀ a ∈ L.an, ∀ b ∈ L.ns, ¬ Dns.SameRRSet a b) :
    ∀ a ∈ (fullOf config.udp_payload Q rp1 q L).answer,
      ∀ b ∈ (fullOf config.udp_payload Q rp1 q L).authority ++
        (fullOf config.udp_payload Q rp1 q L).additionalRRs, ¬ Dns.SameRRSet a b := by
  intro a ha b hb
  have ha' : a ∈ L.an := ha
  rw [full_authority, full_additionalRRs] at hb
  rcases List.mem_append.mp hb with hb | hb
  · exact hns a ha' b hb
  · have hsep : DnsResponderLookupRRSets.AnSep L := by
      rcases (done_shape MI hlaw hc).1 with ⟨-, -, h, -⟩ | ⟨hg, he, -⟩ | ⟨-, -, -, -, h⟩
      · exact h
      · intro r hr; simp [hg, he] at hr
      · exact h
    exact hsep b hb a ha'

/-- `DoneGroups.answerSep` (RFC 2181 5.5): no authority or additional RR of
a complete answer shares an RRSet with an answer RR. Additional: `AnSep`;
authority: the authority section holds NS or SOA RRs only when the answer
holds neither (`done_ok`). -/
theorem done_answerSep (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI) :
    ∀ {config s query ask m q Q asked t len1 s1 self1 rp1 L},
      DoneGiven MI config s query ask m q Q asked t len1 s1 self1 rp1 L →
        ∀ a ∈ (fullOf config.udp_payload Q rp1 q L).answer,
          ∀ b ∈ (fullOf config.udp_payload Q rp1 q L).authority ++
            (fullOf config.udp_payload Q rp1 q L).additionalRRs, ¬ Dns.SameRRSet a b := by
  intro config s query ask m q Q asked t len1 s1 self1 rp1 L hc
  refine done_answerSep_of MI hlaw hc fun a ha b hb hab => ?_
  obtain ⟨hS, hnn, -⟩ := done_ok MI hlaw hc
  obtain ⟨h2, h6⟩ := hnn (List.ne_nil_of_mem hb) a ha
  have hty : a.type.val = b.type.val := by rw [hab.2.2.1]
  rcases shape_ns hS b hb with h | h
  · exact h2 (hty.trans h)
  · exact h6 (hty.trans h)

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

theorem srs_symm {a b : Dns.RR} (h : Dns.SameRRSet a b) : Dns.SameRRSet b a :=
  ⟨DnsResponderStore.eqv_symm h.1, h.2.1.symm, h.2.2.1.symm, h.2.2.2.1.symm,
    fun ht => (h.2.2.2.2 (by rw [h.2.2.1]; exact ht)).symm⟩

theorem srs_copy {y1 y2 : Dns.RR} {n1 n2 : Dns.Name}
    (h : Dns.SameRRSet { y1 with «name» := n1 } { y2 with «name» := n2 }) (he : Dns.Name.Equiv y1.name y2.name) :
    Dns.SameRRSet y1 y2 :=
  ⟨he, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

theorem oneTtl_append {A B : List Dns.RR} (hA : OneTtl A) (hB : OneTtl B)
    (hx : ∀ a ∈ A, ∀ b ∈ B, Dns.SameRRSet a b → a.ttlRaw = b.ttlRaw) : OneTtl (A ++ B) := by
  intro a ha b hb hab
  rcases List.mem_append.mp ha with ha | ha <;> rcases List.mem_append.mp hb with hb | hb
  · exact hA a ha b hb hab
  · exact hx a ha b hb hab
  · exact (hx b hb a ha (srs_symm hab)).symm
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
  obtain ⟨-, -, L1, hb1, -, -, ha⟩ := hI
  rw [← built_unique hb1 hb, ha]
  exact hA

theorem kind_mono {H : List Dns.RR} {Zs : List (Dns.Zone × Fin (2 ^ 16) × List Dns.RR)} {A A' : List Dns.RR}
    {x : Dns.RR} (hAA : ∀ y ∈ A, y ∈ A') (h : Kind H Zs A x) : Kind H Zs A' x := by
  rcases h with h | h | ⟨h, c, hc, h5, he⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨h, c, hAA c hc, h5, he⟩)

/-- An RR of `A` owned by the name `m`, with no CNAME of `A` owned by `m`, is
a held DNAME of a zone holding `m`. -/
theorem old_at {H : List Dns.RR} {Zs : List (Dns.Zone × Fin (2 ^ 16) × List Dns.RR)} {A : List Dns.RR}
    {m : Dns.Name} (hnoc : NoC A m) {a : Dns.RR} (ha : a ∈ A) (hK : Kind H Zs A a)
    (he : Dns.Name.Equiv a.name m) :
    a.type.val = 39 ∧ a ∈ H ∧ ∃ zd ∈ Zs, zd.2.1 = a.rclass ∧ zd.1.Contains a.name ∧ a ∈ zd.2.2 := by
  rcases hK with h5 | h39 | ⟨-, c, hc, hc5, hce⟩
  · exact absurd he (hnoc a ha h5)
  · exact h39
  · exact absurd (DnsResponderStore.eqv_trans hce he) (hnoc c hc hc5)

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
  obtain ⟨hAI, hzs, hrc, ⟨m, hmv, hml, hmat⟩, hfst, hone, hkind⟩ := hT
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
    · obtain ⟨-, Bs, ph, hI1, hBs, -⟩ := hdone hr
      have hBH : ∀ x ∈ Bs, x ∈ held := by
        intro x hx; obtain ⟨r0, hr0, hx0, -⟩ := hBs x hx; exact hmem r0 hr0 x hx0
      refine oneTtl_of_ainv hI1 (oneTtl_append hone (oneTtl_held hHT hBH) fun a ha b hb hab => ?_)
      obtain ⟨-, -, -, -, -, hbm⟩ := hBs b hb
      obtain ⟨-, haH, -⟩ := old_at hnc ha (hkind a ha) (DnsResponderStore.eqv_trans hab.1 hbm)
      exact hHT a haH b (hBH b hb) hab
    · obtain ⟨-, -, -, hsh, c, hc, y, hyr, -, hck, hym, hI1, t, hyt, htv, hl, hsn⟩ := hnext a l hr
      have hy5 : y.type.val = 5 := by
        rw [DnsResponderLookupChain.type_val hyr, hck, DnsResponderStore.CNAME_val]
      have hyH := hmem c hc y hyr
      refine ⟨A ++ [y], hI1, hdat, by rw [hsh.1]; exact hrc, ⟨t, htv, hl, hsn⟩, (fun h => by cases h), ?_, ?_⟩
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
    obtain ⟨hs1, st', bl, hst', -, hrp⟩ := DnsResponderLookupReferral.outside_eq MI s rp at_ hout
    rw [hs1]
    have hI1 : AInv MI config held .Answer A s rp' := by
      rw [hrp]
      cases bl
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact hAI.head responder.write.REFUSED rp.aa rp.blocked
      · simp only [↓reduceIte]
        exact hAI.head responder.write.NXDOMAIN rp.aa true
    exact oneTtl_of_ainv hI1 hone
  | outsideLater hf hfo hst hbz => exact ⟨fun _ => oneTtl_of_ainv hAI hone, fun _ _ h => by cases h⟩
  | referral hfr hst hbz hz hcut hat hnds href =>
    exact ⟨fun _ => oneTtl_of_ainv ((referral_ainv MI hlaw hAI (by simp [rank]) _ _ href).2.2.2 rfl) hone,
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
    obtain ⟨hj0, y0, hdl, hrr0, hzz, hkk, hmy0, -⟩ := dname_above_some MI hlaw hg z st at_ m rest hmv hrest d hdab
    obtain ⟨hil, y, t, hyr, hyt, htv, hy39, hdone, hnext⟩ :=
      DnsResponderLookupExact.dname_ainv MI hlaw (hAh (first || rp.aa)) d at_ len hdl (fun hj => hkk) m hmv hml
        hmat hdn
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
      rcases hkind a ha with h5 | ⟨-, haH, -⟩ | ⟨⟨zd, hzd, hzdc, hzdn, hzne⟩, -⟩
      · exact absurd (ha39.symm.trans h5) (by decide)
      · exact hHT a haH y0 hyH hab
      · exfalso
        exact clash MI hg hZm (by rw [hzs]; exact hzd) (hyc.1.symm.trans (hab.2.1.symm.trans hzdc.symm))
          (DnsResponderLookupNegative.contains_congr (DnsResponderStore.eqv_symm hab.1) hcy) hzdn
          ⟨y0, hyM, hyc.1, hyc.2, DnsResponderStore.below_of_eqv (DnsResponderStore.eqv_symm hab.1)⟩ hzne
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
            exact Or.inr (Or.inl ⟨hy39, hyH, _, by rw [← hzs]; exact hZm, hyc.1.symm, hcy, hyM⟩)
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
    · obtain ⟨A1, hA1e, hout⟩ := hdone hr
      rcases hout with ⟨hI1, -⟩ | ⟨-, -, -, -, hI1⟩
      · exact oneTtl_of_ainv hI1 (hA1 A1 hA1e).2.2.1
      · exact oneTtl_of_ainv hI1 (hsyn A1 hA1e).1
    · obtain ⟨A1, hA1e, hsh, -, hvalid, hl, hsn, hI1, -⟩ := hnext a l hr
      exact ⟨A1 ++ [DnsResponderLookupExact.synthCname m y0 t], hI1, hdat, by rw [hsh.1]; exact hrc,
        ⟨_, hvalid, hl, hsn⟩, (fun h => by cases h), (hsyn A1 hA1e).1, (hsyn A1 hA1e).2⟩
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
    have hsrc : ∀ cn src j y, DnsResponderLookupNegative.AtSrc MI s' z rp.qtype cn src j y →
        y ∈ (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.2 ∧ Dns.Name.Equiv y.name src ∧ y ∈ held := by
      intro cn src j y hat
      obtain ⟨hj, hy, hyz, hys, -⟩ := DnsResponderLookupNegative.AtSrc.keeps' hmvs.keeps hat
      exact ⟨(DnsResponderStore.mem_zoneRRs MI s z.val y).mpr ⟨j, hj, by rw [hyz], hy⟩, hys,
        hmem _ (List.getElem_mem hj) y hy⟩
    have hwild : ∀ cn src (N : List Dns.RR), (∀ x ∈ N, ∃ j y, DnsResponderLookupNegative.AtSrc MI s' z rp.qtype cn src j y ∧
        x = { y with «name» := m }) → OneTtl (A ++ N) := by
      intro cn src N hNs
      refine oneTtl_append hone (fun x1 hx1 x2 hx2 hab => ?_) fun a ha x hx hab => ?_
      · obtain ⟨j1, y1, hat1, rfl⟩ := hNs x1 hx1
        obtain ⟨j2, y2, hat2, rfl⟩ := hNs x2 hx2
        obtain ⟨-, hys1, hyH1⟩ := hsrc cn src j1 y1 hat1
        obtain ⟨-, hys2, hyH2⟩ := hsrc cn src j2 y2 hat2
        exact hHT y1 hyH1 y2 hyH2 (srs_copy hab (DnsResponderStore.eqv_trans hys1 (DnsResponderStore.eqv_symm hys2)))
      · exfalso
        obtain ⟨j, y, hat, rfl⟩ := hNs x hx
        obtain ⟨hyM, -, -⟩ := hsrc cn src j y hat
        obtain ⟨-, -, zd, hzd, hzdc, hzdn, haz⟩ := old_at hnc ha (hkind a ha) hab.1
        exact clash MI hg (by rw [hzs]; exact hzd) hZm (hzdc.trans (hab.2.1.trans (hf y hyM).1)) hzdn
          (DnsResponderLookupNegative.contains_congr (DnsResponderStore.eqv_symm hab.1) hcont)
          ⟨a, haz, hzdc.symm, hzdn.1, DnsResponderStore.below_refl _⟩
          (fun hx => hnex ⟨hx.choose, hx.choose_spec.1, hx.choose_spec.2.1, hx.choose_spec.2.2.1,
            DnsResponderStore.below_congr (DnsResponderStore.eqv_refl _) hab.1 hx.choose_spec.2.2.2⟩)
    have hW : ∀ src cn, DnsResponderLookupAbsent.WildOut MI config held z rp.qtype cn src m A (first || rp.aa) (.Ok v) s' rp' →
        ((core.result.Result.Ok v : core.result.Result responder.resolve.Step responder.resolve.Full) = .Ok .Done → ∀ L, Built MI s' rp' L → OneTtl L.an) ∧
        (∀ a l, (core.result.Result.Ok v : core.result.Result responder.resolve.Step responder.resolve.Full) = .Ok (.Next a l) → ∃ A1, TInv MI config held Zs A1 false s' rp' a l) := by
      intro src cn hw
      refine ⟨fun hr L hb => ?_, fun a l hr => ?_⟩
      · obtain ⟨L', hB, -, -, -, ⟨N, hN, hNs⟩, -, -⟩ := hw.1 hr
        rw [← built_unique hB hb, hN]
        exact hwild cn src N hNs
      · obtain ⟨t, L, hni, hinv, hB, hrc1, -, ⟨N, hN, hNs⟩, hall, -, -, j, y, hat, hy5, -⟩ := hw.2 a l hr
        have hI1 : AInv MI config held .Answer L.an s' rp' := by
          obtain ⟨hg', hd', L0, hB0, hf0, ho0⟩ := hinv
          exact ⟨hg', hd', L0, hB0, hf0, ho0, by rw [built_unique hB0 hB]⟩
        refine ⟨L.an, hI1, hdat, hrc1, ⟨t, hni⟩, (fun h => by cases h), by rw [hN]; exact hwild cn src N hNs, ?_⟩
        obtain ⟨x0, hx0, hx0s⟩ := hall j y hat
        rw [hN] at hx0 ⊢
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact kind_mono (fun y hy => List.mem_append_left _ hy) (hkind x hx)
        · obtain ⟨j', y', hat', rfl⟩ := hNs x hx
          obtain ⟨hyM', -, -⟩ := hsrc cn src j' y' hat'
          refine Or.inr (Or.inr ⟨⟨_, by rw [← hzs]; exact hZm, (hf y' hyM').1.symm, hcont, hnex⟩, x0, hx0, ?_, hx0s.1.1⟩)
          rw [hx0s.1.2.2.1]; exact hy5
    rcases hout with ⟨k, -, -, -, -, hw, hnx⟩ | ⟨-, hnx⟩
    · by_cases hwo : DnsResponderLookupAbsent.Occupied MI s z (Dns.wildcardLabel :: m.drop k)
      · exact (hw hwo).elim fun cn h => hW _ cn h.2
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
    ∀ {config s query ask m q Q asked t len1 s1 self1 rp1 L},
      DoneGiven MI config s query ask m q Q asked t len1 s1 self1 rp1 L →
        ∀ a ∈ (fullOf config.udp_payload Q rp1 q L).records, ∀ b ∈ (fullOf config.udp_payload Q rp1 q L).records,
          Dns.SameRRSet a b → a.ttlRaw = b.ttlRaw := by
  intro config s query ask m q Q asked t len1 s1 self1 rp1 L hc a ha b hb hab
  have hsepA := done_answerSep MI hlaw hc
  have hsepN := done_authoritySep MI hlaw hc
  obtain ⟨-, -, hTl1, hTl2⟩ := done_ok MI hlaw hc
  have hAn : OneTtl L.an := by
    obtain ⟨I0, hrc0, hn0, hF⟩ := done_start MI hc
    obtain ⟨hg, hd, hqr, hop, hq1, hver0, hxfr, hcls, hread, hid, hfl, hkind, hclass, hn, hs, ht, hlen1, hl1, hat1,
      hfol, hb, hf⟩ := hc
    exact follows_ttl MI hlaw hF ⟨I0, rfl, hrc0, ⟨_, hn0⟩, fun _ => rfl, (fun a ha => by cases ha),
      fun a ha => by cases ha⟩ L hb
  have hHT : DnsResponderStore.HeldTtls (dataOf MI s).held := hc.1.ttls
  have hrec : (fullOf config.udp_payload Q rp1 q L).records =
      (fullOf config.udp_payload Q rp1 q L).answer ++
        ((fullOf config.udp_payload Q rp1 q L).authority ++ (fullOf config.udp_payload Q rp1 q L).additionalRRs) := by
    unfold Dns.Message.records; rw [List.append_assoc]
  have hans : (fullOf config.udp_payload Q rp1 q L).answer = L.an := rfl
  rw [hrec] at ha hb
  rcases List.mem_append.mp ha with ha | ha <;> rcases List.mem_append.mp hb with hb | hb
  · rw [hans] at ha hb; exact hAn a ha b hb hab
  · exact absurd hab (hsepA a ha b hb)
  · exact absurd (srs_symm hab) (hsepA b hb a ha)
  · rw [full_authority, full_additionalRRs] at ha hb
    rcases List.mem_append.mp ha with ha | ha <;> rcases List.mem_append.mp hb with hb | hb
    · rcases hTl2 with h1 | h1
      · rw [eq_of_len_le_one h1 ha hb]
      · exact hHT a (h1 a ha) b (h1 b hb) hab
    · exact absurd hab (hsepN a (by rw [full_authority]; exact ha) b (by rw [full_additionalRRs]; exact hb))
    · exact absurd (srs_symm hab) (hsepN b (by rw [full_authority]; exact hb) a (by rw [full_additionalRRs]; exact ha))
    · exact hHT a (hTl1 a ha) b (hTl1 b hb) hab

end DnsResponderLookupMisc

#print axioms DnsResponderLookupMisc.done_rcode
#print axioms DnsResponderLookupMisc.done_fits_of
#print axioms DnsResponderLookupMisc.done_fits
#print axioms DnsResponderLookupMisc.done_authoritySep
#print axioms DnsResponderLookupMisc.done_extraNotGlue
#print axioms DnsResponderLookupMisc.done_extraSep
#print axioms DnsResponderLookupMisc.done_answerSep_of
#print axioms DnsResponderLookupMisc.done_answerSep
#print axioms DnsResponderLookupMisc.done_ttls
