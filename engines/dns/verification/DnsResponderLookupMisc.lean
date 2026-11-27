import DnsResponderLookupContent
import DnsResponderLookupExact
import DnsResponderLookupAbsent
import DnsResponderLookupTail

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
  | loop hf hfo => exact ⟨fun _ => h0, fun a l hv => by cases hv⟩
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
      obtain ⟨-, -, ⟨e1, -, -⟩, c, -, y, -, -, -, -, I1, t, -, htv, hl, hst1⟩ := hN1 a l rfl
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
      obtain ⟨-, -, ⟨e1, -, -⟩, c, -, y, -, -, -, -, I1, t, -, htv, hl, hst1⟩ := hN1 a l rfl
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
      · have hw := hW hO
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

/-- A complete answer's sections have a `Shape` (DnsResponderLookupTail):
answer only, the negative SOA, or a referral. -/
theorem done_shape (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {s : responder.Server M Z R B O S X} {query : Slice U8} {ask : responder.Ask}
    {m : Dns.Message} {q : Dns.Question} {Q : responder.read.Query} {asked : responder.read.Asked} {t : S}
    {len1 : Usize} {s1 : Slice U8} {self1 : responder.Server M Z R B O S X} {rp1 : responder.write.Reply}
    {L : Secs} (hc : DoneGiven MI config s query ask m q Q asked t len1 s1 self1 rp1 L) :
    DnsResponderLookupTail.Shape L ∧ AllFrom (dataOf MI s).held L := by
  obtain ⟨I0, -, hn0, hF⟩ := done_start MI hc
  obtain ⟨hg, hd, hqr, hop, hq1, hver0, hxfr, hcls, hread, hid, hfl, hkind, hclass, hn, hs, ht, hlen1, hl1, hat1,
    hfol, hb, hf⟩ := hc
  exact ⟨DnsResponderLookupTail.follows_fin MI hlaw hF I0.toInv hn0.nameIn L hb, hf⟩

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

end DnsResponderLookupMisc

#print axioms DnsResponderLookupMisc.done_rcode
#print axioms DnsResponderLookupMisc.done_fits_of
#print axioms DnsResponderLookupMisc.done_fits
#print axioms DnsResponderLookupMisc.done_authoritySep
#print axioms DnsResponderLookupMisc.done_extraNotGlue
#print axioms DnsResponderLookupMisc.done_extraSep
#print axioms DnsResponderLookupMisc.done_answerSep_of
