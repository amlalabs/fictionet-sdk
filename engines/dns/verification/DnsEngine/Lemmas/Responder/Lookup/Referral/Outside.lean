import DnsEngine.Lemmas.Responder.Lookup.Exact.Node
import DnsEngine.Lemmas.Responder.Lookup.Done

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
  obtain ⟨r, hr, _, _hr4⟩ := ht qn (by rw [hq]; exact List.mem_singleton_self _) hcls
  obtain ⟨-, hs, -⟩ := _hr4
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
  obtain ⟨ns, hm, ht, _hr2⟩ := hns; obtain ⟨hc, t, hd, _hr3⟩ := _hr2; obtain ⟨he, hb⟩ := _hr3
  exact ⟨hty, ns, hm, ⟨hauth ns hm, ht, hc, ⟨t, hd, he, hb⟩⟩⟩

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
  refine ⟨⟨hzs, ?_, ?_, ⟨?_, ?_, ?_⟩⟩, ?_, ?_, ?_⟩
  · rintro - ⟨qn', hqn', hc, hcl'⟩
    rw [hmem qn' hqn'] at hc hcl'
    exact absurd hc.1 (hout hcl')
  · intro qn' hqn' hc n han hcon
    exact absurd hcon.1 (hreach qn' hqn' _ n han hc)
  · intro _ qn' hqn' hc _ _ n han hcon
    exact absurd hcon.1 (hreach qn' hqn' _ n han (hcls qn' hqn' hc))
  · intro _ qn' hqn' hc n han hcon
    exact absurd hcon.1 (hreach qn' hqn' _ n han (hcls qn' hqn' hc))
  · intro _ qn' hqn' hc n han hcon
    exact absurd hcon.1 (hreach qn' hqn' _ n han (hcls qn' hqn' hc))
  · intro qn' hqn' hc n han hcon
    exact absurd hcon.1 (hreach qn' hqn' _ n han hc)
  · rintro source hs - - - ⟨qn', hqn', hc, ⟨n, han, hcon, -⟩⟩
    rw [hcl source hs] at han hc
    exact absurd hcon.1 (hreach qn' hqn' _ n han (hcls qn' hqn' hc))
  · intro qn' hqn' _ hc n han c hcut he
    have heq := reached_eqv hno han
    rw [hmem qn' hqn'] at hc heq
    obtain ⟨_, _, _, _hr1⟩ := hzs; obtain ⟨hcuts, -⟩ := _hr1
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
  refine outside_zone_rules _ hr.zone_structure (fun r h => (hr.in_zone r h).1) hq hany (fun hc => ?_) hans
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
  refine ⟨rfl, ?_, st, ⟨bl, hst, hbl, ?_⟩⟩ <;> cases bl <;> simp at h2 <;> simp [← h2]

/-! ## The reply for a name outside every zone held -/

open DnsResponderFinish DnsResponderError in
/-- `DnsResponderEchoed.echo_rules` for a reply whose OPT record, if any, may
carry the Blocked extended error (RFC 8914 2, 4.16: INFO-CODE 15, no
EXTRA-TEXT): the question and nothing else fit, meet the sender rules and
the RRSet rules. -/
theorem echo_rules_ede (H : Dns.Header) (q : Dns.Question) (hv : q.qname.Valid) (oo : Option Dns.Opt)
    (hoo : ∀ o, oo = some o → (o.options = [] ∨ o.options = [edeBlocked]) ∧ o.z.val = 0) (hz : H.z.val < 4) (hqr : H.qr = true)
    (hrc : (DnsResponderTrunc.reply H [q] [] [] oo []).rcode ≤ Dns.Rcode.yxDomain ∨
      ((DnsResponderTrunc.reply H [q] [] [] oo []).rcode = Dns.Rcode.badVers ∧ oo.isSome = true)) :
    Dns.Wire.MessageFits (DnsResponderTrunc.reply H [q] [] [] oo []) ∧
    Dns.SenderRules (DnsResponderTrunc.reply H [q] [] [] oo []) ∧
    Dns.ResponseRRSetRules (DnsResponderTrunc.reply H [q] [] [] oo []) := by
  have hrecs : (DnsResponderTrunc.reply H [q] [] [] oo []).records = [] := by
    rw [DnsResponderTrunc.reply_records]; rfl
  have hadd : (DnsResponderTrunc.reply H [q] [] [] oo []).additionalRRs = [] := by
    rw [DnsResponderTrunc.reply_additionalRRs]
  have hopt := DnsResponderTrunc.reply_opt H [q] [] [] oo []
  refine ⟨⟨?_, ?_, ?_, ⟨?_, ?_, ?_⟩⟩, ⟨?_, ?_, ?_, ⟨?_, ?_, ?_, ⟨?_, ?_, ?_, ⟨?_, ?_, ?_⟩⟩⟩⟩, ?_, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro x hx; simp [DnsResponderTrunc.reply] at hx; subst hx; exact hv
  · intro r hr; simp [DnsResponderTrunc.reply] at hr
  · intro r hr; simp [DnsResponderTrunc.reply] at hr
  · intro a ha
    cases oo with
    | none => simp [DnsResponderTrunc.reply, addsOf] at ha
    | some o =>
      simp [DnsResponderTrunc.reply, addsOf] at ha
      subst ha
      rcases (hoo o rfl).1 with h | h <;>
        simp [Dns.Wire.AddFits, Dns.Wire.OptFits, h, edeBlocked, Dns.Encode.option]
  · cases oo <;> simp [DnsResponderTrunc.reply, addsOf, Dns.optCount]
  · cases oo <;> simp [DnsResponderTrunc.reply, addsOf, Dns.CountsFit]
  · exact hz
  · rcases hrc with h | ⟨h1, h2⟩
    · left; simp only [DnsResponderTrunc.reply, hqr, Dns.Rcode.baseLimit, ↓reduceIte] at h ⊢; exact h
    · right; right
      refine ⟨hqr, h1, ?_⟩
      rw [hopt]; exact h2
  · intro r hr; rw [hrecs] at hr; cases hr
  · intro r hr; rw [hrecs] at hr; cases hr
  · intro r hr; rw [hrecs] at hr; cases hr
  · intro r hr x hx
    cases oo with
    | none => simp [DnsResponderTrunc.reply, addsOf] at hr
    | some o => simp [DnsResponderTrunc.reply, addsOf] at hr; subst hr; cases hx
  · intro r hr; simp [DnsResponderTrunc.reply] at hr
  · intro r hr; simp [DnsResponderTrunc.reply] at hr
  · intro r hr; rw [hadd] at hr; cases hr
  · intro o ho
    rw [hopt] at ho
    obtain ⟨h1, h2⟩ := hoo o ho
    refine ⟨h2, ?_⟩
    rcases h1 with h | h <;> simp [h, edeBlocked]
  · intro pre x post h ht
    cases oo with
    | none => simp [DnsResponderTrunc.reply, addsOf] at h
    | some o =>
      simp only [DnsResponderTrunc.reply, addsOf, List.map_nil, List.append_nil] at h
      cases pre with
      | nil =>
        simp at h
        obtain ⟨rfl, rfl⟩ := h
        rfl
      | cons p ps => simp at h
  · intro _; simp [DnsResponderTrunc.reply]
  · intro a ha; rw [hrecs] at ha; cases ha
  · rw [hrecs]; exact List.Pairwise.nil
  · intro a ha; simp [DnsResponderTrunc.reply] at ha
  · intro a ha; simp [DnsResponderTrunc.reply] at ha
  · intro r hr; rw [hadd] at hr; cases hr


open DnsResponderRun DnsResponderLookupBuilt DnsResponderLookupDone DnsResponderFinish DnsResponderError in
/-- `ContentOk` for the reply `outside` completes (RFC 1034 4.3.2 step 2 with
no zone held for the name and no recursion offered; RFC 8914 4.16 for a
blocked name): the reply echoing the question `q` (`echoReply`, no RRs), with
RCODE REFUSED, or NXDOMAIN and the Blocked flag, meets `ContentOk` for the
zones and RRs a store holds when no zone row of the question's class is at
or above its name (the "none" half of `DnsResponderLookupExact.BestSoFar`). -/
theorem outside_content (MI : responder.Memory M Z R B O S X) {config : responder.Config}
    {s : responder.Server M Z R B O S X} (hg : DnsResponderStore.StoreGood MI config s)
    {m : Dns.Message} {q : Dns.Question} (hq : m.question = [q]) (hv : q.qname.Valid)
    (hcl : ¬ (q.qclass.val = 0 ∨ 254 ≤ q.qclass.val)) (Q : responder.read.Query)
    (asked : responder.read.Asked) (hac : asked.class.val = q.qclass.val) (b : Bool) (len : Usize)
    (bl : Bool)
    (hnone : ∀ j (hj : j < (zoneRows MI s).length), j < (zoneRows MI s).length →
      ((zoneRows MI s)[j]).class = asked.class →
      ¬ Dns.Name.AtOrBelow q.qname (DnsResponderLookupExact.originOf MI s j hj))
    (payload : Std.U16) (addresses) :
    ContentOk ((respOf config addresses).withData (dataOf MI s)) m
      (fullOf payload Q (if bl then
          { DnsResponderEchoed.echoReply b responder.write.NOERROR len asked with
            rcode := responder.write.NXDOMAIN, blocked := true }
        else { DnsResponderEchoed.echoReply b responder.write.NOERROR len asked with
            rcode := responder.write.REFUSED }) q Secs.empty) Secs.empty := by
  -- the reply, its RCODE (NXDOMAIN 3 or REFUSED 5) and AA (clear)
  generalize hrp : (if bl then
      { DnsResponderEchoed.echoReply b responder.write.NOERROR len asked with
        rcode := responder.write.NXDOMAIN, blocked := true }
    else { DnsResponderEchoed.echoReply b responder.write.NOERROR len asked with
        rcode := responder.write.REFUSED }) = rp
  have hrc6 : rp.rcode.val ≤ 6 := by
    subst hrp
    cases bl
    · simp only [Bool.false_eq_true, ↓reduceIte]; unfold responder.write.REFUSED; simp
    · simp only [↓reduceIte]; unfold responder.write.NXDOMAIN; simp
  have hraa : rp.aa = false := by subst hrp; cases bl <;> rfl
  have hqcl : rp.qclass = asked.class := by subst hrp; cases bl <;> rfl
  have hid : Q.id.val < 2 ^ 16 := by scalar_tac
  have _hhdr := header_of Q.id.val (flagsAT Q.flags.val rp.rcode.val rp.aa false)
    hid (flagsAT_lt _ _ _ _)
  have a2 := _hhdr.qr; have a4 := _hhdr.aa; have a8 := _hhdr.z_val
  have hz : (hdrOf Q rp).z.val < 4 := by simp only [hdrOf]; rw [a8, fa_z]; omega
  have hqr : (hdrOf Q rp).qr = true := by simp only [hdrOf]; rw [a2, fa_qr]; rfl
  have haa : (hdrOf Q rp).aa = false := by simp only [hdrOf]; rw [a4, fa_aa, hraa]; rfl
  have hfull : fullOf payload Q rp q Secs.empty =
      DnsResponderTrunc.reply (hdrOf Q rp) [q] [] [] (optFor payload Q rp) [] := rfl
  have hoo : ∀ o, optFor payload Q rp = some o → (o.options = [] ∨ o.options = [edeBlocked]) ∧ o.z.val = 0 := by
    intro o ho
    unfold optFor at ho
    split at ho
    · cases ho
      simp only [optOf]
      split
      · exact ⟨Or.inr rfl, rfl⟩
      · exact ⟨Or.inl rfl, rfl⟩
    · cases ho
  have hrcv := full_rcode payload Q rp q Secs.empty hid hrc6
  rw [hfull] at hrcv
  obtain ⟨hfits, hsend, hrules⟩ := echo_rules_ede (hdrOf Q rp) q hv (optFor payload Q rp) hoo hz hqr
    (Or.inl (by rw [hrcv]; exact hrc6))
  have hans : (fullOf payload Q rp q Secs.empty).answer = [] := by rw [hfull]; rfl
  have hauth : (fullOf payload Q rp q Secs.empty).authority = [] := by rw [hfull]; rfl
  have hany : q.qclass.val ≠ Dns.RRClass.any := by
    have : Dns.RRClass.any = 255 := rfl
    omega
  refine {
    fits := (by rw [hfull]; exact hfits),
    send := (by rw [hfull]; exact hsend),
    rules := (by rw [hfull]; exact hrules),
    aa := ?_,
    rrsets := ?_,
    addrs := ?_,
    zones := ?_,
    extraNotGlue := ?_,
    extraSep := ?_,
    auth := ?_,
    glue := ?_,
    loop := (Dns.Run.cnameLoopSignalled_of_no_cname fun x hx => by rw [hans] at hx; cases hx) }
  · intro h
    rw [full_header, haa] at h
    cases h
  · refine ⟨?_, ?_⟩
    · intro a ha; rw [hans] at ha; cases ha
    · intro _ _ _ a ha; rw [hans] at ha; cases ha
  · intro r hr; rw [hans, hauth] at hr; cases hr
  · exact outside_zones MI hg hq hany hans asked.class hac hnone
  · intro r hr; cases hr
  · intro r hr; cases hr
  · intro r hr; cases hr
  · intro r hr; cases hr

open DnsResponderRun in
/-- No zone row of the class is at or above the name when `best_zone` finds
none (`DnsResponderLookupExact.best_zone_full`). -/
theorem none_of_best_zone (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {s : responder.Server M Z R B O S X}
    (hg : DnsResponderStore.StoreGood MI config s) (x : Slice U8) (a : Usize) (cls : U16) (n : Dns.Name)
    (rest : Dns.Bytes) (hv : Dns.Name.Valid n)
    (hx : (x.val.drop a.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ rest)
    (h : responder.store.Server.best_zone MI s x a cls = ok none) :
    ∀ j (hj : j < (zoneRows MI s).length), j < (zoneRows MI s).length →
      ((zoneRows MI s)[j]).class = cls →
      ¬ Dns.Name.AtOrBelow n (DnsResponderLookupExact.originOf MI s j hj) := by
  obtain ⟨bl, -, h2⟩ := DnsResponderLookupExact.best_zone_full MI hlaw (hg.toW MI none) x a cls n rest hv hx h
  exact h2 rfl

/-- `Server::outside` keeps the server and sets REFUSED, or NXDOMAIN and the
Blocked flag when `is_blocked` holds for the name. -/
theorem outside_eq (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (rp : responder.write.Reply) (at_ : Usize) {s1 : responder.Server M Z R B O S X}
    {rp1 : responder.write.Reply} (h : responder.resolve.Server.outside MI s rp at_ = ok (s1, rp1)) :
    s1 = s ∧ ∃ st bl, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st ∧
      responder.store.Server.is_blocked MI s st at_ = ok bl ∧
      rp1 = if bl then { rp with rcode := responder.write.NXDOMAIN, blocked := true }
        else { rp with rcode := responder.write.REFUSED } := by
  unfold responder.resolve.Server.outside at h
  obtain ⟨st, hst, h⟩ := DnsResponderLookupFrame.bind_eq_ok h
  obtain ⟨bl, hbl, h⟩ := DnsResponderLookupFrame.bind_eq_ok h
  refine ⟨?_, st, bl, ⟨hst, hbl, ?_⟩⟩ <;> cases bl <;> simp at h <;> simp [← h]


end DnsResponderLookupReferral
