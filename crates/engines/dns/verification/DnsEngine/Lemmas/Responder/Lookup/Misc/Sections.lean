import DnsEngine.Lemmas.Responder.Error.Message
import DnsEngine.Record.Clause.Encoder.MessageFits
import DnsEngine.Effect.Responder.Write.Rcodes
import DnsEngine.Effect.Responder.Resolve.Outside
import DnsEngine.Lemmas.Responder.Lookup.Content
import DnsEngine.Lemmas.Responder.Lookup.Fields
import DnsEngine.Lemmas.Responder.MessageFields
import DnsEngine.Lemmas.Responder.Lookup.Exact.Dname
import DnsEngine.Lemmas.Responder.Lookup.Absent.Walk
import DnsEngine.Lemmas.Responder.Lookup.Tail.Walk
import DnsEngine.Lemmas.Responder.Lookup.Chain.Next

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


variable {M Z R B O S X : Type}

theorem NOERROR_val : responder.write.NOERROR.val = 0 := DnsEffect.Responder.Write.NOERROR_val
theorem NXDOMAIN_val : responder.write.NXDOMAIN.val = 3 := DnsEffect.Responder.Write.NXDOMAIN_val
theorem REFUSED_val : responder.write.REFUSED.val = 5 := DnsEffect.Responder.Write.REFUSED_val
theorem YXDOMAIN_val : responder.write.YXDOMAIN.val = 6 := DnsEffect.Responder.Write.YXDOMAIN_val

/-! ## The RCODE -/

/-- Where a name's scan goes on: an answer section `A` with `AInv`, NOERROR,
and the next name `m` staged at `a`. -/
structure NextAt (MI : responder.Memory M Z R B O S X) (config : responder.Config) (held A : List Dns.RR)
    (m : Dns.Name) (s' : responder.Server M Z R B O S X) (rp' : responder.write.Reply) (a l : Usize) : Prop where
  ainv : AInv MI config held .Answer A s' rp'
  rcode : rp'.rcode = responder.write.NOERROR
  named : NameIs MI s' rp' a l m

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
    (∀ a l, v = .Next a l → ∃ A' m', NextAt MI config held A' m' s' rp' a l) := by
  have h0 : rp.rcode.val ≤ 6 := by rw [hrc, NOERROR_val]; omega
  have hc := one_name_cases MI s rp at_ len first ask h v rfl
  have hb1 : ∀ b1 : Bool, AInv MI config held .Answer A s { rp with aa := b1 } := fun b1 =>
    hI.head rp.rcode b1 rp.blocked
  cases hc with
  | loop hf hfo =>
    have h2 := DnsEffect.Responder.Write.SERVFAIL_val
    exact ⟨fun _ => by show responder.write.SERVFAIL.val ≤ 6; omega, fun a l hv => by cases hv⟩
  | outsideFirst hf hst hbz hout =>
    refine ⟨fun _ => ?_, fun a l hv => by cases hv⟩
    obtain ⟨-, run⟩ := (DnsEffect.Responder.Resolve.outside_effect MI _ _ _ _ _).mp hout
    cases run with
    | blocked view isBlocked => show responder.write.NXDOMAIN.val ≤ 6; rw [NXDOMAIN_val]; omega
    | refused view notBlocked => show responder.write.REFUSED.val ≤ 6; rw [REFUSED_val]; omega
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
      have hNd87 := hN2 rfl
      obtain ⟨_, Bs, ph, -, hNd87c⟩ := hNd87.sel
      have hr := hNd87c.rcode
      rcases hr with hr | hr <;> rw [hr]
      · exact h0
      · rw [NOERROR_val]; omega
    · subst hv
      have hN := hN1 a l rfl
      have e1 := hN.head.1
      obtain ⟨_, _, t, hC⟩ := hN.cname
      have I1 := hC.inv; have htv := hC.valid; have hl := hC.len; have hst1 := hC.staged
      exact ⟨_, t, { ainv := I1, rcode := e1.trans hrc, named := ⟨htv, hl, hst1⟩ }⟩
  | node hfr hst hbz hz hcut hex hnode =>
    rename_i st best z
    have hzl := ds_zone_lt MI best (best_zone_lt MI hlaw hI.good st at_ _ best hbz) _ _ z hz
    obtain ⟨hN1, hN2⟩ := DnsResponderLookupExact.node_ainv MI hlaw (hb1 (first || rp.aa)) z at_ len hzl m hm.1
      hm.2.2 hnode
    refine ⟨fun hv => ?_, fun a l hv => ?_⟩
    · subst hv
      have hNd105 := hN2 rfl
      obtain ⟨_, Bs, ph, -, hNd105c⟩ := hNd105.sel
      have hr := hNd105c.rcode
      rcases hr with hr | hr <;> rw [hr]
      · exact h0
      · rw [NOERROR_val]; omega
    · subst hv
      have hN := hN1 a l rfl
      have e1 := hN.head.1
      obtain ⟨_, _, t, hC⟩ := hN.cname
      have I1 := hC.inv; have htv := hC.valid; have hl := hC.len; have hst1 := hC.staged
      exact ⟨_, t, { ainv := I1, rcode := e1.trans hrc, named := ⟨htv, hl, hst1⟩ }⟩
  | ent hfr hst hbz hz hcut hex hne hneg =>
    rename_i st best z
    have hzl := ds_zone_lt MI best (best_zone_lt MI hlaw hI.good st at_ _ best hbz) _ _ z hz
    obtain ⟨-, hr⟩ := negative_ainv MI hlaw (hb1 (first || rp.aa)) (by simp [rank]) z hzl _ hneg
    obtain ⟨-, e1, -, -⟩ := hr rfl
    exact ⟨fun _ => by rw [e1, NOERROR_val]; omega, fun a l hv => by cases hv⟩
  | dname hfr hst hbz hz hcut hex hne hdab hdn =>
    rename_i st best z d
    obtain ⟨rest, hrest⟩ := drop_of_at (hm.2.2 st hst)
    obtain ⟨hj, y, _hdas⟩ := dname_above_some MI hlaw hI.good z st at_ m rest hm.1 hrest d hdab
    have hdl := _hdas.in_records; have hk := _hdas.kind_dname
    obtain ⟨hil, y', t, _hda⟩ := DnsResponderLookupExact.dname_ainv MI hlaw
      (hb1 (first || rp.aa)) d at_ len hdl (fun hj' => hk) m hm.1 hm.2.1 hm.2.2 hdn
    have hdone := _hda.on_done; have hnext := _hda.on_next
    refine ⟨fun hv => ?_, fun a l hv => ?_⟩
    · subst hv
      obtain ⟨_, hDd⟩ := hdone rfl
      have outcome := hDd.out
      rcases outcome with hL | hS
      · have e1 := hL.rcode
        rw [e1, YXDOMAIN_val]
      · have hsh := hS.head
        rw [hsh.1]
        exact h0
    · subst hv
      obtain ⟨A1, hDn⟩ := hnext a l rfl
      have e1 := hDn.head.1; have hval := hDn.valid; have hl := hDn.len; have hst1 := hDn.staged
      have I1 := hDn.inv
      exact ⟨_, _, { ainv := I1, rcode := e1.trans hrc, named := ⟨hval, hl, hst1⟩ }⟩
  | absent hfr hst hbz hz hcut hex hne hdab hab =>
    rename_i st best z
    have hzl := ds_zone_lt MI best (best_zone_lt MI hlaw hI.good st at_ _ best hbz) _ _ z hz
    have hA := DnsResponderLookupAbsent.absent_spec MI hlaw (hb1 (first || rp.aa)) hrc z hzl at_ len m
      (hm.head rp.rcode (first || rp.aa) rp.blocked) ask hab
    have hNx : ∀ {A0 aa0}, DnsResponderLookupAbsent.NxOut MI config held A0 aa0 (.Ok v) s' rp' →
        (v = .Done → rp'.rcode.val ≤ 6) ∧
        (∀ a l, v = .Next a l → ∃ A' m', NextAt MI config held A' m' s' rp' a l) := by
      intro A0 aa0 hx
      refine ⟨fun hv => ?_, fun a l hv => absurd (congrArg core.result.Result.Ok hv) (hx.2 a l)⟩
      subst hv
      obtain ⟨-, e1, -⟩ := hx.1 rfl
      rw [e1, NXDOMAIN_val]; omega
    rcases hA with ⟨k, -, -, hk⟩ | ⟨-, hX⟩
    · obtain ⟨-, -, hW, hX⟩ := hk
      by_cases hO : DnsResponderLookupAbsent.Occupied MI s z (Dns.wildcardLabel :: m.drop k)
      · obtain ⟨_, _, -, -, hw⟩ := hW hO
        refine ⟨fun hv => ?_, fun a l hv => ?_⟩
        · subst hv
          obtain ⟨L', w⟩ := hw.1 rfl
          rw [w.rcode, NOERROR_val]; omega
        · subst hv
          obtain ⟨t, L', w⟩ := hw.2 a l rfl
          exact ⟨L'.an, t, {
            ainv := DnsResponderLookupNegative.AInv.ofInv w.inv
              (fun L hb => by rw [DnsResponderLookupNegative.built_unique hb w.built]),
            rcode := w.rcode, named := w.nameAt }⟩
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
    obtain ⟨A', m', hN⟩ := (one_name_rcode MI hlaw hI hrc hm _ ask h1).2 _ _ rfl
    exact ih A' m' hN.ainv hN.rcode hN.named

/-- The walk's start for a complete answer (`DoneGiven`): the store
invariant, no record yet, NOERROR, and the question's name staged at the
front. -/
theorem done_start (MI : responder.Memory M Z R B O S X) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {on : responder.Transport} {query : Slice U8} {ask : responder.Ask}
    {m : Dns.Message} {q : Dns.Question} {Q : responder.read.Query} {asked : responder.read.Asked} {t : S}
    {len1 : Usize} {s1 : Slice U8} {self1 : responder.Server M Z R B O S X} {rp1 : responder.write.Reply}
    {L : Secs} (hc : DoneGiven MI config s on query ask m q Q asked t len1 s1 self1 rp1 L) :
    AInv MI config (dataOf MI (staged0 s t)).held .Answer [] (staged0 s t)
        (echoReply Q.opt.isSome responder.write.NOERROR len1 asked (DnsResponderEchoed.anyOf on)) ∧
      (echoReply Q.opt.isSome responder.write.NOERROR len1 asked (DnsResponderEchoed.anyOf on)).rcode =
        responder.write.NOERROR ∧
      NameIs MI (staged0 s t)
        (echoReply Q.opt.isSome responder.write.NOERROR len1 asked (DnsResponderEchoed.anyOf on)) 0#usize
        (echoReply Q.opt.isSome responder.write.NOERROR len1 asked (DnsResponderEchoed.anyOf on)).qname_len q.qname ∧
      Follows MI ask (staged0 s t)
        (echoReply Q.opt.isSome responder.write.NOERROR len1 asked (DnsResponderEchoed.anyOf on)) 0#usize
        (echoReply Q.opt.isSome responder.write.NOERROR len1 asked (DnsResponderEchoed.anyOf on)).qname_len
        true self1 rp1 := by
  have hg := hc.good; have hd := hc.decode; have hq1 := hc.question_eq; have hcls := hc.class_ok
  have hid := hc.id_eq; have hfl := hc.flags_eq; have hkind := hc.kind_eq; have hclass := hc.class_eq
  have ht := hc.stage_ref; have hlen1 := hc.qname_len; have hl1 := hc.stage_len_eq; have hat1 := hc.qname_at
  have hfol := hc.follow_ok; have hb := hc.built; have hf := hc.all_from
  have hrd := DnsResponderUndecoded.store_ready MI config s hg
  obtain ⟨st0, hst0, hstl, hmax0⟩ := hrd.stage
  obtain ⟨rows, hrows⟩ := hrd.sections
  have hrows1 := hrd.rows_pos
  have hl1' := hl1 st0 hst0
  have hdw : Dns.decodeWith true (wireOf query.val) = .ok m := hd
  have hv : q.qname.Valid := Dns.Wire.decode_question_names hdw q (by rw [hq1]; exact List.mem_singleton_self q)
  have hfl1 : q.qname.flat.length ≤ 255 := by rw [Dns.Wire.length_flat]; exact hv.2
  have hg0 : DnsResponderStore.StoreGood MI config (staged0 s t) :=
    DnsResponderStore.StoreGood.frame MI hg t s.arenas.sections s.scratch
      (fun x hx => by rw [hst0, ok.injEq] at hx; subst hx; exact ⟨s1, ht, hl1'⟩) (fun rs h => ⟨rs, h, rfl⟩)
  have hb0 : Built MI (staged0 s t)
      (echoReply Q.opt.isSome responder.write.NOERROR len1 asked (DnsResponderEchoed.anyOf on)) Secs.empty :=
    built_empty MI _ _ s1 ht rows hrows (by simp only [echoReply, DnsBuild.reply]; omega) (hrows1 rows hrows) rfl rfl rfl rfl
  have hf0 : AllFrom (dataOf MI (staged0 s t)).held Secs.empty :=
    ⟨fun x hx => by simp [Secs.all, Secs.empty] at hx, fun x hx => by simp [Secs.empty] at hx⟩
  refine ⟨AInv.ofRows hg0 rfl { built := hb0, allFrom := hf0, isOpen := ⟨rfl, rfl, rfl⟩, an := rfl }, rfl, ⟨hv, hlen1, fun st h => by rw [ht, ok.injEq] at h; subst h; exact hat1⟩,
    follow_follows MI _ _ ask hfol⟩

/-- `DoneGroups.rcode`: the RCODE of a complete answer is at most 6. -/
theorem done_rcode (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI) :
    ∀ {config s on query ask m q Q asked t len1 s1 self1 rp1 L},
      DoneGiven MI config s on query ask m q Q asked t len1 s1 self1 rp1 L → rp1.rcode.val ≤ 6 := by
  intro config s on query ask m q Q asked t len1 s1 self1 rp1 L hc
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
  have h41 := hr.not_opt; have hty := hr.type_eq; have hv := hr.name_valid; have hfit := hr.rdata_fits
  refine ⟨hv, by rw [hty]; exact h41, hfit, ?_⟩
  rcases hx with ⟨a, ha, hxa⟩ | ⟨a, ha, -, hs⟩ | ⟨d, -, -, hc⟩
  · rw [hxa]; obtain ⟨-, -, -, h4⟩ := hh a ha; exact h4
  · rw [hs.2]; obtain ⟨-, -, -, h4⟩ := hh a ha; exact h4
  · obtain ⟨-, -, -, hn'⟩ := hc
    obtain ⟨n, hn, hnv⟩ := hn'
    rw [hn]
    have h1 : (Dns.flatRData (.cname n)).length = n.flat.length := rfl
    have h2 := hnv.2
    rw [← Dns.Wire.length_flat] at h2
    omega

/-- `DoneGroups.fits` given the one fact of the walk it needs beyond `Room`:
a reply with glue or other addresses has an answer or an authority RR (the
addresses are those of their targets). -/
theorem done_fits_of (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {s : responder.Server M Z R B O S X} {on : responder.Transport}
    {query : Slice U8} {ask : responder.Ask}
    {m : Dns.Message} {q : Dns.Question} {Q : responder.read.Query} {asked : responder.read.Asked} {t : S}
    {len1 : Usize} {s1 : Slice U8} {self1 : responder.Server M Z R B O S X} {rp1 : responder.write.Reply}
    {L : Secs} (hc : DoneGiven MI config s on query ask m q Q asked t len1 s1 self1 rp1 L)
    (hadd : L.gl ++ L.ex ≠ [] → L.an ++ L.ns ≠ []) :
    Dns.Wire.MessageFits (fullOf config.udp_payload Q rp1 q L) := by
  have hg := hc.good; have hd := hc.decode; have hq1 := hc.question_eq; have hcls := hc.class_ok
  have hid := hc.id_eq; have hfl := hc.flags_eq; have hkind := hc.kind_eq; have hclass := hc.class_eq
  have ht := hc.stage_ref; have hlen1 := hc.qname_len; have hl1 := hc.stage_len_eq; have hat1 := hc.qname_at
  have hfol := hc.follow_ok; have hb := hc.built; have hf := hc.all_from
  have hrd := DnsResponderUndecoded.store_ready MI config s hg
  obtain ⟨st0, hst0, hstl, hmax0⟩ := hrd.stage
  obtain ⟨rows, hrows⟩ := hrd.sections
  have hrows1 := hrd.rows_pos
  have hl1' := hl1 st0 hst0
  have hdw : Dns.decodeWith true (wireOf query.val) = .ok m := hd
  have hv : q.qname.Valid := Dns.Wire.decode_question_names hdw q (by rw [hq1]; exact List.mem_singleton_self q)
  have hfl1 : q.qname.flat.length ≤ 255 := by rw [Dns.Wire.length_flat]; exact hv.2
  have hL0 : StageLen MI (staged0 s t) st0.length := by
    intro x hx; rw [ht, ok.injEq] at hx; subst hx; exact hl1'
  obtain ⟨hmv, -, -⟩ := follow_moves MI hlaw len1.val st0.length (staged0 s t)
    (echoReply Q.opt.isSome responder.write.NOERROR len1 asked (DnsResponderEchoed.anyOf on)) ask
    (by simp [echoReply, DnsBuild.reply]) hL0
    (DnsResponderLookup.rowsShort_staged MI s _ (DnsResponderLookup.storeGood_rowsShort MI hlaw hg))
    (by simp only [echoReply, DnsBuild.reply]; omega) hfol
  have hR0 : Room MI (staged0 s t)
      (echoReply Q.opt.isSome responder.write.NOERROR len1 asked (DnsResponderEchoed.anyOf on)) :=
    ⟨rows, hrows, by
      have := hrows1 rows hrows; have h0 : (0#usize : Usize).val = 0 := rfl; simp only [echoReply, DnsBuild.reply]; omega⟩
  obtain ⟨rr, hrr, hroom⟩ := hmv.room hR0
  obtain ⟨st, rows1, _hba⟩ := hb
  have hst := _hba.stage_ref; have hrows1' := _hba.sections_ref; have hstg := _hba.staged_le; have hA := _hba.answers_len
  have hN := _hba.authorities_len; have hG := _hba.glue_len; have hE := _hba.extra_len; have hcnt := _hba.sections_fit
  have fA := _hba.answers_flat; have fN := _hba.authorities_flat; have fG := _hba.glue_flat; have fE := _hba.extra_flat
  rw [hrows1', ok.injEq] at hrr; subst hrr
  have h65 : rows1.length ≤ 65536 := by
    obtain ⟨sec, st', _har⟩ := hg.sizes.arenas
    have hsec := _har.sections_ref; have hsec65 := _har.sections_le
    obtain ⟨t', t2, hkeep22⟩ := hmv.keeps; have he := hkeep22.eq; have hsc := hkeep22.kept.sections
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
  refine DnsEncoderFields.messageFits_iff.mpr
    { questions := ?_, answers := ?_, authorities := ?_, additionals := ?_, opt_count := ?_, counts := ?_ }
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
  rw [hI.an_eq hb]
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
  have _hs19 := hI; have hg := _hs19.good; have hd := _hs19.data
  obtain ⟨L0, hR321⟩ := _hs19.rows; have hb0 := hR321.built; have hf0 := hR321.allFrom; have ho0 := hR321.isOpen
  have hAI : AInv MI config held .Answer L0.an s rp := {
    good := hg,
    data := hd,
    rows := ⟨L0, { built := hb0, allFrom := hf0, isOpen := ho0, an := rfl }⟩ }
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
    have hNx421 := hnext a l rfl
    obtain ⟨c, y, _, hNx421c⟩ := hNx421.cname
    have hyr := hNx421c.rr
    have hck := hNx421c.kind
    have hI1 := hNx421c.inv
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
    obtain ⟨hj0, y0, _hdas⟩ := dname_above_some MI hlaw hg z st at_ m rest hmv hrest d hdab
    have hdl := _hdas.in_records; have hkk := _hdas.kind_dname
    obtain ⟨hil, y, t, _hda⟩ :=
      DnsResponderLookupExact.dname_ainv MI hlaw (hAh (first || rp.aa)) d at_ len hdl (fun hj => hkk) m hmv hml hmat hdn
    have hyr := _hda.rr_eq; have hyt := _hda.rdata_eq; have htv := _hda.target_valid; have hy39 := _hda.type_dname
    have hnext := _hda.on_next
    obtain ⟨A1, hDn⟩ := hnext a l rfl
    have hA1 := hDn.answer; have hI1 := hDn.inv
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
    have hce := (hg.zones _ (DnsResponderStore.zoneOf_mem MI s z.val hzl)).cname_exclusive
    have hwild : ∀ src wanted cn, DnsResponderLookupAbsent.WildOut MI config held z rp.qtype wanted cn src m L0.an (first || rp.aa)
        (.Ok (.Next a l)) s1 rp1 → AnOk MI s1 rp1 := by
      intro src wanted cn hw
      obtain ⟨t, L, w⟩ := hw.2 a l rfl
      have hB := w.built
      obtain ⟨N, hN, hNs⟩ := w.wildAn
      obtain ⟨j, y, hcr⟩ := w.row
      have hat := hcr.atSrc; have hy5 := hcr.isCname
      have hsrc : ∀ j y, DnsResponderLookupNegative.AtSrc MI s1 z wanted cn src j y →
          y ∈ (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.2 ∧ Dns.Name.Equiv y.name src := by
        intro j y hat
        have hat' := DnsResponderLookupNegative.AtSrc.keeps' hmvs.keeps hat
        exact ⟨hat'.mem_zone, hat'.owner⟩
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
    rcases hout with ⟨k, -, -, hk⟩ | ⟨-, hnx⟩
    · obtain ⟨-, -, hw, hnx⟩ := hk
      by_cases hwo : DnsResponderLookupAbsent.Occupied MI s z (Dns.wildcardLabel :: m.drop k)
      · obtain ⟨wanted, cn, -, -, hw'⟩ := hw hwo
        exact hwild _ wanted cn hw'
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
    obtain ⟨L0, hR322⟩ := hI.rows; have hb0 := hR322.built
    have hA : DnsResponderLookupTail.AnIs MI _ _ L0.an := fun L' hb' => by rw [← built_unique hb0 hb']
    obtain ⟨hS, hns, htl⟩ := DnsResponderLookupTail.one_name_fin MI hlaw hI hA _ _ hn _ ask h L hb
    exact ⟨hS, fun hne => by rw [hns hne]; exact hok L0 hb0, htl⟩
  | next h1 _ ih =>
    intro hI hn hrc hok
    obtain ⟨I', hn'⟩ := (one_name_inv MI hlaw hI _ _ hn _ ask h1).2 _ _ rfl
    obtain ⟨L0, hR323⟩ := hI.rows; have hb0 := hR323.built; have hf0 := hR323.allFrom; have ho0 := hR323.isOpen
    have hAI : AInv MI config held .Answer L0.an _ _ := {
      good := hI.good,
      data := hI.data,
      rows := ⟨L0, { built := hb0, allFrom := hf0, isOpen := ho0, an := rfl }⟩ }
    have hrc' := ((DnsResponderLookupAbsent.one_name_ag MI hlaw (DnsResponderLookupAbsent.AG.of_ainv hAI) _ _
      hn hrc _ ask h1).2 _ _ rfl).2.1
    exact ih I' hn' hrc' (one_name_next_ok MI hlaw hI _ _ hn hrc hok _ ask h1)

/-- A complete answer's sections have a `Shape`, and with an authority RR
an answer with no NS or SOA RR. -/
theorem done_ok (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {s : responder.Server M Z R B O S X} {on : responder.Transport}
    {query : Slice U8} {ask : responder.Ask}
    {m : Dns.Message} {q : Dns.Question} {Q : responder.read.Query} {asked : responder.read.Asked} {t : S}
    {len1 : Usize} {s1 : Slice U8} {self1 : responder.Server M Z R B O S X} {rp1 : responder.write.Reply}
    {L : Secs} (hc : DoneGiven MI config s on query ask m q Q asked t len1 s1 self1 rp1 L) :
    DnsResponderLookupTail.Shape L ∧ (L.ns ≠ [] → NoNsSoa L.an) ∧ DnsResponderLookupTail.Tl (dataOf MI s).held L := by
  obtain ⟨I0, hrc0, hn0, hF⟩ := done_start MI hc
  have hg := hc.good; have hd := hc.decode; have hq1 := hc.question_eq; have hcls := hc.class_ok
  have hid := hc.id_eq; have hfl := hc.flags_eq; have hkind := hc.kind_eq; have hclass := hc.class_eq
  have ht := hc.stage_ref; have hlen1 := hc.qname_len; have hl1 := hc.stage_len_eq; have hat1 := hc.qname_at
  have hfol := hc.follow_ok; have hb := hc.built; have hf := hc.all_from
  exact follows_ok MI hlaw hF I0.toInv hn0.nameIn hrc0 (anOk_of_ainv I0 (fun x hx => by cases hx)) L hb

/-- A complete answer's sections have a `Shape` (DnsResponderLookupTail):
answer only, the negative SOA, or a referral. -/
theorem done_shape (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {s : responder.Server M Z R B O S X} {on : responder.Transport}
    {query : Slice U8} {ask : responder.Ask}
    {m : Dns.Message} {q : Dns.Question} {Q : responder.read.Query} {asked : responder.read.Asked} {t : S}
    {len1 : Usize} {s1 : Slice U8} {self1 : responder.Server M Z R B O S X} {rp1 : responder.write.Reply}
    {L : Secs} (hc : DoneGiven MI config s on query ask m q Q asked t len1 s1 self1 rp1 L) :
    DnsResponderLookupTail.Shape L ∧ AllFrom (dataOf MI s).held L := by
  refine ⟨(done_ok MI hlaw hc).1, ?_⟩
  have hg := hc.good; have hd := hc.decode; have hq1 := hc.question_eq; have hcls := hc.class_ok
  have hid := hc.id_eq; have hfl := hc.flags_eq; have hkind := hc.kind_eq; have hclass := hc.class_eq
  have ht := hc.stage_ref; have hlen1 := hc.qname_len; have hl1 := hc.stage_len_eq; have hat1 := hc.qname_at
  have hfol := hc.follow_ok; have hb := hc.built; have hf := hc.all_from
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
    ∀ {config s on query ask m q Q asked t len1 s1 self1 rp1 L},
      DoneGiven MI config s on query ask m q Q asked t len1 s1 self1 rp1 L →
        Dns.Wire.MessageFits (fullOf config.udp_payload Q rp1 q L) := by
  intro config s on query ask m q Q asked t len1 s1 self1 rp1 L hc
  refine done_fits_of MI hlaw hc fun hne h0 => ?_
  obtain ⟨ha0, hn0⟩ := ns_ne_nil h0
  rcases (done_shape MI hlaw hc).1 with ⟨hn, hg, -, he⟩ | ⟨hg, he, -⟩ | ⟨on, hN, hG, hEx⟩
  · exact he (fun h1 => hne (by rw [hg, h1]; rfl)) ha0
  · exact hne (by rw [hg, he]; rfl)
  · have hE := hEx
    obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ hne
    rcases List.mem_append.mp hy with hy | hy
    · obtain ⟨x, _, hxr⟩ := (hG y hy).ns; have hx := hxr.mem; rw [hn0] at hx; cases hx
    · obtain ⟨x, _, hxr⟩ := (hE y hy).ns; have hx := hxr.mem; rw [hn0] at hx; cases hx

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
    ∀ {config s on query ask m q Q asked t len1 s1 self1 rp1 L},
      DoneGiven MI config s on query ask m q Q asked t len1 s1 self1 rp1 L →
        ∀ a ∈ (fullOf config.udp_payload Q rp1 q L).authority,
          ∀ b ∈ (fullOf config.udp_payload Q rp1 q L).additionalRRs, ¬ Dns.SameRRSet a b := by
  intro config s on query ask m q Q asked t len1 s1 self1 rp1 L hc a ha b hb
  obtain ⟨hS, hf⟩ := done_shape MI hlaw hc
  rw [full_authority] at ha
  rw [full_additionalRRs] at hb
  exact ns_addr_sep (shape_ns hS a ha) (hf.2 b hb)

/-- `DoneGroups.extraNotGlue` (RFC 9471 3.1): no other address of a complete
answer is in-domain glue: outside a referral the authority section has no
NS RR; in a referral every NS RR has the cut's owner, so an address
`RefAddr .NotGlue` took is below none of them. -/
theorem done_extraNotGlue (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI) :
    ∀ {config s on query ask m q Q asked t len1 s1 self1 rp1 L},
      DoneGiven MI config s on query ask m q Q asked t len1 s1 self1 rp1 L →
        ∀ r ∈ L.ex, ¬ Dns.InDomainGlue m (fullOf config.udp_payload Q rp1 q L) r := by
  intro config s on query ask m q Q asked t len1 s1 self1 rp1 L hc y hy hgl
  obtain ⟨ns', hgn⟩ := (DnsResponderSpec.inDomainGlue_iff.mp hgl).ns
  have hns' := hgn.mem; have hnt' := hgn.ns_type
  obtain ⟨t', -, he', hb'⟩ := hgn.target
  rw [full_authority] at hns'
  rcases (done_shape MI hlaw hc).1 with ⟨hn, -⟩ | ⟨-, -, hs⟩ | ⟨on, hN, hG, hEx⟩
  · rw [hn] at hns'; cases hns'
  · rw [hs ns' hns'] at hnt'; exact absurd hnt' (by decide)
  · have hE := hEx
    obtain ⟨ns, t, hrn⟩ := (hE y hy).ns
    have hns := hrn.mem; have he := hrn.owned; have hnb := hrn.notGlue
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
    ∀ {config s on query ask m q Q asked t len1 s1 self1 rp1 L},
      DoneGiven MI config s on query ask m q Q asked t len1 s1 self1 rp1 L →
        ∀ r ∈ L.ex, ∀ x ∈ L.an ++ L.ns ++ L.gl, ¬ Dns.SameRRSet x r := by
  intro config s on query ask m q Q asked t len1 s1 self1 rp1 L hc r hr x hx hxr
  obtain ⟨hS, hf⟩ := done_shape MI hlaw hc
  have hrt := hf.2 r (List.mem_append_right _ hr)
  have hsep : DnsResponderLookupRRSets.AnSep L → x ∈ L.an → False := fun h hxa =>
    h r (List.mem_append_right _ hr) x hxa hxr
  rcases List.mem_append.mp hx with hx | hx
  · rcases List.mem_append.mp hx with hx | hx
    · rcases hS with ⟨-, -, h, -⟩ | ⟨-, he, -⟩ | ⟨_, hh⟩
      · exact hsep h hx
      · rw [he] at hr; cases hr
      · exact hsep hh.an_sep hx
    · exact ns_addr_sep (shape_ns hS x hx) hrt hxr
  · rcases hS with ⟨-, hg, -⟩ | ⟨-, he, -⟩ | ⟨on, hN, hG, hEx⟩
    · rw [hg] at hx; cases hx
    · rw [he] at hr; cases hr
    · have hE := hEx
      obtain ⟨ns', t', hrn'⟩ := (hG x hx).ns
      have hns' := hrn'.mem; have he' := hrn'.owned; have hb' := hrn'.glue
      obtain ⟨ns, t, hrn⟩ := (hE r hr).ns
      have hns := hrn.mem; have he := hrn.owned; have hnb := hrn.notGlue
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
    {config : responder.Config} {s : responder.Server M Z R B O S X} {on : responder.Transport}
    {query : Slice U8} {ask : responder.Ask}
    {m : Dns.Message} {q : Dns.Question} {Q : responder.read.Query} {asked : responder.read.Asked} {t : S}
    {len1 : Usize} {s1 : Slice U8} {self1 : responder.Server M Z R B O S X} {rp1 : responder.write.Reply}
    {L : Secs} (hc : DoneGiven MI config s on query ask m q Q asked t len1 s1 self1 rp1 L)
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
      rcases (done_shape MI hlaw hc).1 with ⟨-, -, h, -⟩ | ⟨hg, he, -⟩ | ⟨_, hh⟩
      · exact h
      · intro r hr; simp [hg, he] at hr
      · exact hh.an_sep
    exact hsep b hb a ha'

/-- `DoneGroups.answerSep` (RFC 2181 5.5): no authority or additional RR of
a complete answer shares an RRSet with an answer RR. Additional: `AnSep`;
authority: the authority section holds NS or SOA RRs only when the answer
holds neither (`done_ok`). -/
theorem done_answerSep (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI) :
    ∀ {config s on query ask m q Q asked t len1 s1 self1 rp1 L},
      DoneGiven MI config s on query ask m q Q asked t len1 s1 self1 rp1 L →
        ∀ a ∈ (fullOf config.udp_payload Q rp1 q L).answer,
          ∀ b ∈ (fullOf config.udp_payload Q rp1 q L).authority ++
            (fullOf config.udp_payload Q rp1 q L).additionalRRs, ¬ Dns.SameRRSet a b := by
  intro config s on query ask m q Q asked t len1 s1 self1 rp1 L hc
  refine done_answerSep_of MI hlaw hc fun a ha b hb hab => ?_
  obtain ⟨hS, hnn, -⟩ := done_ok MI hlaw hc
  obtain ⟨h2, h6⟩ := hnn (List.ne_nil_of_mem hb) a ha
  have hty : a.type.val = b.type.val := by rw [hab.2.2.1]
  rcases shape_ns hS b hb with h | h
  · exact h2 (hty.trans h)
  · exact h6 (hty.trans h)


end DnsResponderLookupMisc
