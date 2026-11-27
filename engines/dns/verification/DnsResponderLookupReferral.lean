import DnsResponderLookupExact

/-! # Referrals, DS at a cut and names outside every zone

The groups of `DoneContent` (`DnsResponderLookupDone.ContentOk`) for a
complete answer that ends

* at a zone cut (RFC 1034 4.3.2 step 3b): "Copy the NS RRs for the subzone
  into the authority section of the reply. Put whatever addresses are
  available into the additional section, using glue RRs if the addresses
  are not available from authoritative data or the cache";
* at a DS query for the cut itself, answered from the zone above it (RFC 4035
  3.1.4.1, `Dns.Run.DsAtCutRules`);
* outside every zone held (REFUSED, or NXDOMAIN with the Blocked extended
  error, RFC 8914 4.16).

This file states what those replies' RRs meet, from what their rows are:

* `referral_auth`, `referral_glue`: the authority NS RRs of a referral are
  required (`Dns.AuthorityRequired`) and its glue is in-domain glue
  (`Dns.InDomainGlue`, RFC 9471 3.1);
* `not_contains_below_cut`: a name at or below a cut is not in the zone
  above it (RFC 2181 6);
* `outside_zone_rules`: a reply with no answer to a query for a name in no
  zone of its class meets every zone's `Dns.Run.ServedZoneRules`;
* `outside_zones`: the same for the zones a store holds, when no zone row of
  the question's class is at or above its name (what `best_zone` finding none
  means, `DnsResponderLookupExact.BestSoFar`);
* `follow_outside`: when the first name is in no zone held, `Server::follow`
  completes the answer at once: REFUSED, or NXDOMAIN with the Blocked flag
  for a blocked name, nothing staged. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsResponderLookupReferral

/-! ## Names -/

/-- With no CNAME RR in the answer, a name reached from a question is the
question's name. -/
theorem reached_eqv {qn : Dns.Question} {ans : List Dns.RR} {cls : Fin (2 ^ 16)} {n : Dns.Name}
    (hno : ∀ x ∈ ans, x.type.val ≠ Dns.RRType.cname) (h : Dns.AnswerName qn ans cls n) :
    Dns.Name.Equiv n qn.qname := by
  induction h with
  | question _ he => exact he
  | cname r _ hr => exact absurd ‹r.type.val = Dns.RRType.cname› (hno r hr)
  | equiv _ _ _ he ih => exact DnsResponderStore.eqv_trans (DnsResponderStore.eqv_symm he) ih

theorem contains_congr {z : Dns.Zone} {m n : Dns.Name} (h : Dns.Name.Equiv m n) :
    z.Contains m ↔ z.Contains n := by
  unfold Dns.Zone.Contains Dns.Name.AtOrBelow
  rw [show Dns.Name.canon m = Dns.Name.canon n from h]

/-- RFC 2181 6: "Each zone comprises that subset of the DNS tree that is at
or below the zone's origin, and that is above the cuts that separate the
zone from its children": a name at or below a cut is not in the zone. -/
theorem not_contains_below_cut {z : Dns.Zone} {c n : Dns.Name} (hc : c ∈ z.cuts)
    (hn : Dns.Name.AtOrBelow n c) : ¬ z.Contains n :=
  fun h => h.2 c hc hn

/-! ## The referral's authority and glue -/

/-- No answer RR of a reply whose answer holds CNAME RRs only completes a
question whose QTYPE does not select CNAME. -/
theorem not_terminal {q M : Dns.Message} {qn : Dns.Question} (hq : q.question = [qn])
    (hcn : ∀ x ∈ M.answer, x.type.val = Dns.RRType.cname)
    (hsel : ¬ Dns.QuestionSelectsType qn.qtype.val Dns.RRType.cname) (cls : Fin (2 ^ 16))
    (hcls : qn.qclass = cls ∨ qn.qclass.val = Dns.RRClass.any) : ¬ Dns.TerminalAnswer q M cls := by
  intro ht
  obtain ⟨r, hr, -, -, hs⟩ := ht qn (by rw [hq]; exact List.mem_singleton_self _) hcls
  rw [hcn r hr] at hs
  exact hsel hs

/-- RFC 1034 4.3.2 step 3b, RFC 2181 6.1: a referral's NS RRs, in the
question's class, with NOERROR, no SOA in the authority section and an answer
of CNAME RRs only, are required authority (`Dns.AuthorityRequired`). -/
theorem referral_auth {q M : Dns.Message} {qn : Dns.Question} (hq : q.question = [qn])
    (hrc : M.rcode = Dns.Rcode.noError)
    (hcn : ∀ x ∈ M.answer, x.type.val = Dns.RRType.cname)
    (hsel : ¬ Dns.QuestionSelectsType qn.qtype.val Dns.RRType.cname)
    (hns : ∀ r ∈ M.authority, r.type.val = Dns.RRType.ns ∧ r.rclass = qn.qclass) :
    ∀ r ∈ M.authority, Dns.AuthorityRequired q M r := by
  intro r hr
  refine Or.inr ⟨(hns r hr).1, hrc, not_terminal hq hcn hsel _ (Or.inl (hns r hr).2.symm), ?_⟩
  rintro ⟨s, hs, hst, -⟩
  rw [(hns s hs).1] at hst
  exact absurd hst (by decide)

/-- RFC 9471 3.1: an address RR whose owner is the target of a required NS
RR of the authority section, at or below that NS RR's owner, is in-domain
glue (`Dns.InDomainGlue`). -/
theorem referral_glue {q M : Dns.Message} {r : Dns.RR}
    (hty : r.type.val = Dns.RRType.a ∨ r.type.val = Dns.RRType.aaaa)
    (hauth : ∀ x ∈ M.authority, Dns.AuthorityRequired q M x)
    (hns : ∃ ns ∈ M.authority, ns.type.val = Dns.RRType.ns ∧ ns.rclass = r.rclass ∧
      ∃ t, ns.rdata = .ns t ∧ Dns.Name.Equiv r.name t ∧ Dns.Name.AtOrBelow t ns.name) :
    Dns.InDomainGlue q M r := by
  obtain ⟨ns, hm, ht, hc, t, hd, he, hb⟩ := hns
  exact ⟨hty, ns, hm, hauth ns hm, ht, hc, t, hd, he, hb⟩

/-! ## Outside every zone -/

/-- A reply with no answer to the one question `qn`, whose name is in no
zone of its class (not at or below the zone's origin; QCLASS not ANY), meets
the rules of every structured zone `z` whose RRs are all of its class: no
name reached from the question is in `z` (`Dns.Run.ServedZoneRules`). -/
theorem outside_zone_rules {zones : List (Dns.Zone × Fin (2 ^ 16) × List Dns.RR)} {q M : Dns.Message}
    {qn : Dns.Question} (z : Dns.Zone × Fin (2 ^ 16) × List Dns.RR)
    (hzs : Dns.ZoneStructure z.1 z.2.1 z.2.2) (hcl : ∀ r ∈ z.2.2, r.rclass = z.2.1)
    (hq : q.question = [qn]) (hany : qn.qclass.val ≠ Dns.RRClass.any)
    (hout : qn.qclass = z.2.1 → ¬ Dns.Name.AtOrBelow qn.qname z.1.origin)
    (hans : M.answer = []) : Dns.Run.ServedZoneRules zones q M z := by
  have hno : ∀ x ∈ M.answer, x.type.val ≠ Dns.RRType.cname := by
    intro x hx; rw [hans] at hx; cases hx
  have hmem : ∀ qn' ∈ q.question, qn' = qn := by
    intro qn' h; rw [hq, List.mem_singleton] at h; exact h
  -- a reached name in the zone's class is not in the zone
  have hreach : ∀ qn' ∈ q.question, ∀ c n, Dns.AnswerName qn' M.answer c n → qn'.qclass = z.2.1 →
      ¬ z.1.Contains n := by
    intro qn' hqn' c n han hc hcon
    rw [hmem qn' hqn'] at han hc
    have heq := reached_eqv hno han
    exact hout hc ((contains_congr heq).mp hcon).1
  have hcls : ∀ qn' ∈ q.question, (qn'.qclass = z.2.1 ∨ qn'.qclass.val = Dns.RRClass.any) →
      qn'.qclass = z.2.1 := by
    intro qn' hqn' h
    rw [hmem qn' hqn'] at h ⊢
    exact h.resolve_right hany
  refine ⟨⟨hzs, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rintro - ⟨qn', hqn', hc, hcl'⟩
    rw [hmem qn' hqn'] at hc hcl'
    exact absurd hc.1 (hout hcl')
  · intro qn' hqn' hc n han hcon
    exact absurd hcon.1 (hreach qn' hqn' _ n han hc)
  · intro _ qn' hqn' hc _ _ n han hcon
    exact absurd hcon.1 (hreach qn' hqn' _ n han (hcls qn' hqn' hc))
  · intro _ qn' hqn' hc n han hcon
    exact absurd hcon.1 (hreach qn' hqn' _ n han (hcls qn' hqn' hc))
  · intro qn' hqn' hc n han hcon
    exact absurd hcon.1 (hreach qn' hqn' _ n han hc)
  · rintro source hs - - - ⟨qn', hqn', hc, n, han, hcon, -⟩
    rw [hcl source hs] at han hc
    exact absurd hcon.1 (hreach qn' hqn' _ n han (hcls qn' hqn' hc))
  · intro qn' hqn' _ hc n han c hcut he
    have heq := reached_eqv hno han
    rw [hmem qn' hqn'] at hc heq
    obtain ⟨-, -, -, hcuts, -⟩ := hzs
    exact (hout hc (DnsResponderStore.below_trans
      (DnsResponderStore.below_of_eqv (DnsResponderStore.eqv_trans (DnsResponderStore.eqv_symm heq) he))
      (hcuts c hcut).2.1)).elim

/-! ## Outside every zone held -/

variable {M Z R B O S X : Type}

open DnsResponderRun in
/-- The zones a store holds, for a reply with no answer to the one question
`qn` (QCLASS not ANY) when no zone row of its class `cls` is at or above its
name: every zone meets `Dns.Run.ServedZoneRules`. The zone-class fact is
`DnsResponderStore.ZoneRules`' (every RR of a zone is of its class). -/
theorem outside_zones (MI : responder.Memory M Z R B O S X) {config : responder.Config}
    {s : responder.Server M Z R B O S X} (hg : DnsResponderStore.StoreGood MI config s)
    {m M' : Dns.Message} {qn : Dns.Question} (hq : m.question = [qn])
    (hany : qn.qclass.val ≠ Dns.RRClass.any) (hans : M'.answer = []) (cls : U16)
    (hcls : cls.val = qn.qclass.val)
    (hnone : ∀ j (hj : j < (zoneRows MI s).length), j < (zoneRows MI s).length →
      ((zoneRows MI s)[j]).class = cls →
      ¬ Dns.Name.AtOrBelow qn.qname (DnsResponderLookupExact.originOf MI s j hj)) :
    ∀ z ∈ (dataOf MI s).zones, Dns.Run.ServedZoneRules (dataOf MI s).zones m M' z := by
  intro z hz
  have hr := hg.zones z hz
  obtain ⟨p, hp, rfl⟩ := DnsResponderLookupExact.mem_zones MI s hz
  refine outside_zone_rules _ hr.1 (fun r h => (hr.2.2.2.2 r h).1) hq hany (fun hc => ?_) hans
  have hv : ((zoneRows MI s)[p]).class.val = qn.qclass.val := (congrArg Fin.val hc).symm
  exact hnone p hp hp (UScalar.eq_of_val_eq (by rw [hv, hcls]))

open DnsResponderLookupFrame in
/-- RFC 1034 4.3.2 step 2 (no zone held is the nearest ancestor of the name;
no recursion offered): when the first name, at the stage's front, is in no
zone held (`best_zone` finds none), `Server::follow` completes the answer at
once, the server as it was: REFUSED, or NXDOMAIN with the Blocked flag
(`is_blocked` true: the name is at or below a blocked name). -/
theorem follow_outside (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (rp : responder.write.Reply) (ask : responder.Ask)
    (hbz : ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st →
      responder.store.Server.best_zone MI s st 0#usize rp.qclass = ok none)
    {r : core.result.Result responder.resolve.Step responder.resolve.Full}
    {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (h : responder.resolve.Server.follow MI s rp ask = ok (r, s', rp')) :
    r = .Ok .Done ∧ s' = s ∧ ∃ st bl, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st ∧
      responder.store.Server.is_blocked MI s st 0#usize = ok bl ∧
      rp' = if bl then { rp with rcode := responder.write.NXDOMAIN, blocked := true }
        else { rp with rcode := responder.write.REFUSED } := by
  unfold responder.resolve.Server.follow at h
  obtain ⟨sec, -, h⟩ := bind_eq_ok h
  obtain ⟨turns, ht, h⟩ := bind_eq_ok h
  have htv := add_one_val ht
  rw [responder.resolve.Server.follow_loop] at h
  have h0 : (0#usize : Usize) < turns := by scalar_tac
  simp only [h0, ↓reduceIte] at h
  obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
  unfold responder.resolve.Server.one_name at h1
  obtain ⟨b, -, h1⟩ := bind_eq_ok h1
  split at h1
  · rename_i hc; simp at hc
  obtain ⟨st, hst, h1⟩ := bind_eq_ok h1
  obtain ⟨zone, hz, h1⟩ := bind_eq_ok h1
  rw [hbz st hst, ok.injEq] at hz
  subst hz
  simp only [↓reduceIte] at h1
  obtain ⟨⟨s2, rp2⟩, h2, h1⟩ := bind_eq_ok h1
  simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h1
  obtain ⟨rfl, rfl, rfl⟩ := h1
  unfold responder.resolve.Server.outside at h2
  obtain ⟨st2, hst2, h2⟩ := bind_eq_ok h2
  rw [hst, ok.injEq] at hst2
  subst hst2
  obtain ⟨bl, hbl, h2⟩ := bind_eq_ok h2
  simp only [uncurry_apply_pair] at h
  obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
  simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
  subst hcf
  simp only [ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  refine ⟨rfl, ?_, st, bl, hst, hbl, ?_⟩ <;> cases bl <;> simp at h2 <;> simp [← h2]

end DnsResponderLookupReferral

#print axioms DnsResponderLookupReferral.referral_auth
#print axioms DnsResponderLookupReferral.referral_glue
#print axioms DnsResponderLookupReferral.outside_zone_rules
#print axioms DnsResponderLookupReferral.outside_zones
#print axioms DnsResponderLookupReferral.follow_outside
