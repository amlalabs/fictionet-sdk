import DnsEngine.Lemmas.Responder.Lookup.Misc
import DnsEngine.Lemmas.Responder.Lookup.Chain

/-! # The absent-name rules of a complete answer

`Dns.ZoneWildcardRules`' second conjunct (`DnsResponderLookupExact.AbsentPart`)
asks, at every name reached from the question in a served zone that does not
hold it and has no DNAME above it, for the wildcard's answer or an
authoritative NXDOMAIN (RFC 1034 4.3.2 step 3c, 4.3.3, RFC 4592 3.3.1, RFC
2308 2.1). `DnsResponderLookupAbsent.visit_rows` proves it on the reply at
every name the walk visits; this file reads it on the full reply of a
complete answer (`DoneGiven`).

* `absentRules_of_rows`: `AbsentRows` on the reply is `AbsentRules` on a
  message with the reply's RCODE, AA flag, answer section and QTYPE.
* `ReachedVisited`: every name reached from the question along the answer is
  one DNS compares equal to a name the walk visits (stated here; proved with
  the walk's reached names).
* `zones_absent`: the absent-name part of `ZoneWildcardRules` for every
  served zone and every reached name it contains.
* `NegEnd`, `zones_negative`: `NegativeSoaTtl` from what the reply ends with
  at each visited name.
* `node_soa`, `wildcard_skip`, `nxdomain_soa`, `absent_soa`: where the code
  calls `negative` (no row at the name, no row at the wildcard, NXDOMAIN).
* `step_end`, `visit_end`: `NegEnd` at every visited name.
* `walk_visits`, `reached_visited`: the walk's names are the visited ones.
* `wildcard_group`, `negative_group`: the wildcard and negative part of the
  zone rules for every complete answer, with no other premise. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderLookupFrame DnsResponderFinish DnsResponderLookupBuilt DnsResponderLookupDone
open DnsResponderLookupNegative DnsResponderLookupAbsent DnsResponderLookupContent
open DnsResponderEchoed (echoReply)
open DnsResponderLookup (staged0)

namespace DnsResponderLookupAbsentDone

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

variable {M Z R B O S X : Type}

/-- `AbsentRows` read on a message whose RCODE, AA flag and answer section
are the reply's, for a question of the reply's QTYPE. -/
theorem absentRules_of_rows {P : Dns.Zone × Fin (2 ^ 16) × List Dns.RR} {qtype rcode : U16} {aa : Bool}
    {an : List Dns.RR} {v : Dns.Name} {qn : Dns.Question} {full : Dns.Message}
    (h : AbsentRows P qtype rcode aa an v) (hq : qtype.val = qn.qtype.val) (hr : full.rcode = rcode.val)
    (ha : full.header.aa = aa) (han : full.answer = an) :
    AbsentRules P.1 P.2.1 P.2.2 qn full v := by
  intro hnx hdm
  obtain ⟨h1, h2, hb3, h3, h4⟩ := h hnx hdm
  rw [hq] at h1 h2 hb3 h3
  have hnx3 : full.rcode = Dns.Rcode.nxDomain → rcode = responder.write.NXDOMAIN := fun e =>
    UScalar.eq_of_val_eq (by rw [DnsResponderLookupMisc.NXDOMAIN_val, ← hr]; exact e)
  have hno0 : full.rcode = Dns.Rcode.noError → rcode = responder.write.NOERROR := fun e =>
    UScalar.eq_of_val_eq (by rw [DnsResponderLookupMisc.NOERROR_val, ← hr]; exact e)
  refine ⟨fun hw e => h1 hw (hnx3 e), fun src hws e a ha' hac han' hsel hnb => ?_,
    fun src hws e hB x hx => ?_, fun src hws e hq5 hq255 c hc hcc hcn hct => ?_, fun hno => ?_⟩
  · rw [han]; exact h2 src hws (hno0 e) a ha' hac han' hsel hnb
  · rw [han] at hx; exact hb3 src hws (hno0 e) hB x hx
  · rw [han]; exact h3 src hws (hnx3 e) hq5 hq255 c hc hcc hcn hct
  · obtain ⟨e1, e2⟩ := h4 hno
    refine ⟨?_, by rw [ha]; exact e2⟩
    rw [hr, e1, DnsResponderLookupMisc.NXDOMAIN_val]; rfl

/-- Every name reached from the question `qn` along the answer section `an`
in class `cls` is one DNS compares equal to a name the walk from `s`, `rp`
visits (`Visits`). -/
def ReachedVisited (MI : responder.Memory M Z R B O S X) (ask : responder.Ask)
    (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (at_ len : Usize) (first : Bool)
    (s' : responder.Server M Z R B O S X) (rp' : responder.write.Reply) (an : List Dns.RR) (qn : Dns.Question)
    (cls : Fin (2 ^ 16)) : Prop :=
  ∀ n, Dns.AnswerName qn an cls n → ∃ v, Visits MI ask s rp at_ len first s' rp' v ∧ Dns.Name.Equiv v n

/-- The absent-name part of `Dns.ZoneWildcardRules` (RFC 1034 4.3.2 step 3c,
4.3.3, RFC 4592 3.3.1, RFC 2308 2.1, RFC 6604 3) for a complete answer: at
every name reached from the question that a served zone of the question's
class contains, given that the reached names are the visited ones
(`ReachedVisited`). -/
theorem zones_absent (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config s query ask m q Q asked t len1 s1 self1 rp1 L}
    (hc : DoneGiven MI config s query ask m q Q asked t len1 s1 self1 rp1 L)
    (hreach : ReachedVisited MI ask (staged0 s t) (echoReply Q.opt.isSome responder.write.NOERROR len1 asked)
      0#usize (echoReply Q.opt.isSome responder.write.NOERROR len1 asked).qname_len true self1 rp1 L.an q
      q.qclass) :
    ∀ addresses, ∀ z ∈ ((respOf config addresses).withData (dataOf MI s)).zones,
      ∀ qn ∈ m.question, qn.qclass = z.2.1 →
        ∀ n, Dns.AnswerName qn (fullOf config.udp_payload Q rp1 q L).answer z.2.1 n → z.1.Contains n →
          DnsResponderLookupExact.AbsentPart z.1 z.2.1 z.2.2 (fullOf config.udp_payload Q rp1 q L) qn n := by
  intro addresses z hz qn hqn hcl n han hcn
  have hrc6 := DnsResponderLookupMisc.done_rcode MI hlaw hc
  obtain ⟨I0, hrc0, hn0, -⟩ := DnsResponderLookupMisc.done_start MI hc
  obtain ⟨hg, hd, hqr, hop, hq1, hver0, hxfr, hcls, hread, hid, hfl, hkind, hclass, hn, hs, ht, hlen1, hl1, hat1,
    hfol, hb, hf⟩ := hc
  rw [hq1, List.mem_singleton] at hqn
  subst hqn
  have hz' : z ∈ (dataOf MI s).zones := hz
  obtain ⟨p, hp, rfl⟩ := DnsResponderLookupExact.mem_zones MI s hz'
  have han' : Dns.AnswerName qn L.an qn.qclass n := by rw [hcl]; exact han
  obtain ⟨v, hv, hvn⟩ := hreach n han'
  have hcls' : ((zoneRows MI (staged0 s t))[p]'hp).class =
      (echoReply Q.opt.isSome responder.write.NOERROR len1 asked).qclass := by
    apply UScalar.eq_of_val_eq
    have e := congrArg Fin.val hcl
    simp only [zoneOf, DnsResponderStore.fin16_val] at e
    simp only [echoReply]
    rw [hclass, e]; rfl
  have hrows := visit_rows MI hlaw ask hv [] (AG.of_ainv I0) hn0.nameIn hrc0 (fun h => by cases h)
    (fun _ A hA x hx => by
      obtain ⟨-, -, L0, hb0, -, -, ha0⟩ := I0
      obtain ⟨-, -, L1, hb1, -, -, ha1⟩ := hA
      have e := built_unique hb1 hb0
      subst e
      rw [← ha1, ha0] at hx
      cases hx) L hb p hp hcls'
    (contains_congr (DnsResponderStore.eqv_symm hvn) hcn)
  -- the full reply's RCODE and AA flag are the reply's
  have hdw : Dns.decodeWith true (wireOf query.val) = .ok m := hd
  obtain ⟨h12w, -⟩ := DnsResponderQuery.decoded_header _ _ _ hdw
  have h12 : 12 ≤ query.val.length := by simpa [wireOf] using h12w
  have hid16 : Q.id.val < 2 ^ 16 := by scalar_tac
  have hfr := full_rcode config.udp_payload Q rp1 qn L hid16 hrc6
  obtain ⟨-, -, -, -, -, -, haa, -⟩ :=
    hdr_facts query.val h12 Q.id.val Q.flags.val rp1.rcode.val rp1.aa hid hfl _ rfl
  have hfa : (fullOf config.udp_payload Q rp1 qn L).header.aa = rp1.aa := haa
  have hqt : (echoReply Q.opt.isSome responder.write.NOERROR len1 asked).qtype.val = qn.qtype.val := by
    simp only [echoReply]; exact hkind
  exact absentRules_congr hvn (absentRules_of_rows hrows hqt hfr hfa rfl)

/-! ## `Dns.NegativeSoaTtl` from the walk's names -/

/-- What the reply `rp'` (RRs `L'`) ends with at the visited name `v`, for
every held zone row `p` of the query's class `qclass` that contains `v`
(but its origin when `pd` exempts the zone): with NXDOMAIN or NOERROR, a
CNAME owned by `v` is in the answer (the walk went on from `v`), or with
NOERROR an RR at `v` the QTYPE selects is (a positive answer), or the zone's
SOA at its origin went to the authority section with TTL
`min SOA.TTL (ttlClamp MINIMUM)` (`negative`, RFC 2308 3). -/
def NegEnd (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (qclass qtype : U16)
    (rp' : responder.write.Reply) (L' : Secs) (pd : Dns.Zone × Fin (2 ^ 16) × List Dns.RR → Prop)
    (v : Dns.Name) : Prop :=
  ∀ p (hp : p < (zoneRows MI s).length), ((zoneRows MI s)[p]'hp).class = qclass →
    (zoneOf MI s p ((zoneRows MI s)[p]'hp)).1.Contains v →
    ¬ (pd (zoneOf MI s p ((zoneRows MI s)[p]'hp)) ∧
      Dns.Name.Equiv v (zoneOf MI s p ((zoneRows MI s)[p]'hp)).1.origin) →
    (rp'.rcode = responder.write.NXDOMAIN ∨ rp'.rcode = responder.write.NOERROR) →
    (∃ x ∈ L'.an, x.type.val = Dns.RRType.cname ∧ x.rclass = DnsResponderRun.fin16 qclass ∧
      Dns.Name.Equiv x.name v) ∨
    (rp'.rcode = responder.write.NOERROR ∧ ∃ r ∈ L'.an, r.rclass = DnsResponderRun.fin16 qclass ∧
      Dns.Name.Equiv r.name v ∧ Dns.QuestionSelectsType qtype.val r.type.val) ∨
    (∃ y ∈ (zoneOf MI s p ((zoneRows MI s)[p]'hp)).2.2, y.type.val = Dns.RRType.soa ∧
      Dns.Name.Equiv y.name (zoneOf MI s p ((zoneRows MI s)[p]'hp)).1.origin ∧
      ∃ (mn rn : Dns.Name) (ser rf rt ex mi : Fin (2 ^ 32)), y.rdata = .soa mn rn ser rf rt ex mi ∧
        ∃ sent ∈ L'.ns, sent = { y with ttlRaw := sent.ttlRaw } ∧
          sent.ttlRaw.val = min y.ttl (Dns.ttlClamp mi.val))

/-- `Dns.NegativeSoaTtl` (RFC 2308 3, RFC 2181 8, RFC 1034 4.3.2 step 3a)
for every served zone of a complete answer, given that the reached names
are the visited ones (`ReachedVisited`) and what the reply ends with at each
visited name (`NegEnd`, with the zone's `Dns.Run.ParentDsAt` as the
exemption). -/
theorem zones_negative (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config s query ask m q Q asked t len1 s1 self1 rp1 L}
    (hc : DoneGiven MI config s query ask m q Q asked t len1 s1 self1 rp1 L)
    (hreach : ReachedVisited MI ask (staged0 s t) (echoReply Q.opt.isSome responder.write.NOERROR len1 asked)
      0#usize (echoReply Q.opt.isSome responder.write.NOERROR len1 asked).qname_len true self1 rp1 L.an q
      q.qclass)
    (hend : ∀ v, Visits MI ask (staged0 s t) (echoReply Q.opt.isSome responder.write.NOERROR len1 asked)
      0#usize (echoReply Q.opt.isSome responder.write.NOERROR len1 asked).qname_len true self1 rp1 v →
      NegEnd MI (staged0 s t) asked.class asked.kind rp1 L (Dns.Run.ParentDsAt (dataOf MI s).zones m) v) :
    ∀ addresses, ∀ z ∈ ((respOf config addresses).withData (dataOf MI s)).zones,
      Dns.NegativeSoaTtl z.1 z.2.2 m (fullOf config.udp_payload Q rp1 q L)
        (Dns.Run.ParentDsAt ((respOf config addresses).withData (dataOf MI s)).zones m z) := by
  intro addresses z hz source hsrc hst hsn hrc hpre
  obtain ⟨qn, hqn, hqc, n, han, ⟨hcn, hpd⟩, hnoc⟩ := hpre
  have hrc6 := DnsResponderLookupMisc.done_rcode MI hlaw hc
  obtain ⟨hg, hd, hqr, hop, hq1, hver0, hxfr, hcls, hread, hid, hfl, hkind, hclass, hn, hs, ht, hlen1, hl1, hat1,
    hfol, hb, hf⟩ := hc
  rw [hq1, List.mem_singleton] at hqn
  subst hqn
  have hz' : z ∈ (dataOf MI s).zones := hz
  obtain ⟨p, hp, rfl⟩ := DnsResponderLookupExact.mem_zones MI s hz'
  have hsc : source.rclass = (zoneOf MI s p ((zoneRows MI s)[p]'hp)).2.1 :=
    (zone_rr_facts MI hg p hp source hsrc).1
  have hcl : qn.qclass = source.rclass := by
    rcases hqc with h | h
    · exact h
    · exact (hcls (Or.inr (by rw [h]; decide))).elim
  have hcl2 : qn.qclass = (zoneOf MI s p ((zoneRows MI s)[p]'hp)).2.1 := hcl.trans hsc
  have han' : Dns.AnswerName qn L.an qn.qclass n := by rw [hcl]; exact han
  obtain ⟨v, hv, hvn⟩ := hreach n han'
  have hcls' : ((zoneRows MI (staged0 s t))[p]'hp).class = asked.class := by
    apply UScalar.eq_of_val_eq
    have e := congrArg Fin.val hcl2
    simp only [zoneOf, DnsResponderStore.fin16_val] at e
    rw [hclass, e]; rfl
  have hfq : DnsResponderRun.fin16 asked.class = source.rclass := by
    apply Fin.ext; rw [DnsResponderStore.fin16_val, hclass, hcl]
  -- the full reply's RCODE is the reply's
  have hid16 : Q.id.val < 2 ^ 16 := by scalar_tac
  have hfr := full_rcode config.udp_payload Q rp1 qn L hid16 hrc6
  have hrc' : rp1.rcode = responder.write.NXDOMAIN ∨ rp1.rcode = responder.write.NOERROR := by
    rcases hrc with e | ⟨e, -⟩
    · left; apply UScalar.eq_of_val_eq; rw [DnsResponderLookupMisc.NXDOMAIN_val, ← hfr]; exact e
    · right; apply UScalar.eq_of_val_eq; rw [DnsResponderLookupMisc.NOERROR_val, ← hfr]; exact e
  rcases hend v hv p hp hcls' (contains_congr (DnsResponderStore.eqv_symm hvn) hcn)
    (fun ⟨h1, h2⟩ => hpd ⟨h1, DnsResponderStore.eqv_trans (DnsResponderStore.eqv_symm hvn) h2⟩) hrc' with
    ⟨x, hx, hx5, hxc, hxn⟩ | ⟨hno, r, hr, hrcl, hrn, hsel⟩ | ⟨y, hy, hyt, hyn, mn, rn, ser, rf, rt, ex, mi, hyr, sent,
      hsm, hsy, httl⟩
  · exact absurd ⟨x, hx, hx5, hxc.trans hfq, DnsResponderStore.eqv_trans hxn hvn⟩ hnoc
  · exfalso
    rcases hrc with e | ⟨-, hnt⟩
    · rw [hfr, hno, DnsResponderLookupMisc.NOERROR_val] at e; cases e
    · refine hnt fun qn' hqn' _ => ?_
      rw [hq1, List.mem_singleton] at hqn'
      subst hqn'
      refine ⟨r, hr, hrcl.trans hfq, ?_, ?_, Or.inr ?_⟩
      · exact Dns.AnswerName.equiv n r.name han
          (DnsResponderStore.eqv_trans (DnsResponderStore.eqv_symm hvn) (DnsResponderStore.eqv_symm hrn))
      · rw [← hkind]; exact hsel
      · rintro ⟨c, hc, hcc, hct, hcn⟩
        exact hnoc ⟨c, hc, hct, hcc, DnsResponderStore.eqv_trans hcn (DnsResponderStore.eqv_trans hrn hvn)⟩
  · obtain ⟨mn', rn', ser', rf', rt', ex', mi', hsr, hsame, httl'⟩ :=
      soa_sent MI hg p hp hy hyt hyn hyr hsy httl source hsrc hst hsn
    exact ⟨mn', rn', ser', rf', rt', ex', mi', hsr, sent, hsm, hsame, httl'⟩

/-- `node`'s second scan (node_loop1, QTYPE CNAME or `*`) where no row of zone `z` the QTYPE selects is
owned by the name `m` from row `i` on, with nothing added: NODATA, the
zone's SOA from `negative`. -/
theorem node_loop1_skip (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    (z at_ : Usize) (qtype : U16) (m : Dns.Name) (hmv : m.Valid) (fresh : Bool) (added : I32)
    (hadd : added = 0#i32) :
    ∀ k (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (i : Usize) r s' rp',
      s.records_len.val - i.val ≤ k → DnsResponderStore.StoreGood MI config s → DnsResponderLookupExact.StagedName MI s rp at_ m →
      (∀ j (hj : j < (recordRows MI s).length), i.val ≤ j → ∀ y,
        rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y → ((recordRows MI s)[j]'hj).zone = z →
        Dns.QuestionSelectsType qtype.val ((recordRows MI s)[j]'hj).kind.val → ¬ Dns.Name.Equiv y.name m) →
      responder.resolve.Server.node_loop1 MI s rp z at_ qtype fresh added i = ok (r, s', rp') →
      ∀ st, r = .Ok st →
        responder.resolve.Server.negative MI s rp z responder.write.NOERROR = ok (.Ok (), s', rp') := by
  have hend : ∀ (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (i : Usize) r s' rp',
      s.records_len.val ≤ i.val →
      responder.resolve.Server.node_loop1 MI s rp z at_ qtype fresh added i = ok (r, s', rp') →
      ∀ st, r = .Ok st →
        responder.resolve.Server.negative MI s rp z responder.write.NOERROR = ok (.Ok (), s', rp') := by
    intro s rp i r s' rp' hi h st hst
    rw [responder.resolve.Server.node_loop1] at h
    simp only [lt_false hi, ↓reduceIte] at h
    split at h
    · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      simp only [uncurry_apply_pair] at h
      obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
      split at h
      · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        rw [branch_cont hcf] at h1
        exact h1
      · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨e, rfl⟩ := from_residual_err hr2
        cases hst
    · rename_i h0
      exact absurd hadd h0
  intro k
  induction k with
  | zero =>
    intro s rp i r s' rp' hn _ _ _ h
    exact hend s rp i r s' rp' (by omega) h
  | succ k ih =>
    intro s rp i r s' rp' hn hg hm hno h
    by_cases hlt : i < s.records_len
    swap
    · exact hend s rp i r s' rp' (by simp only [UScalar.lt_equiv, not_lt] at hlt; omega) h
    have hi : i.val < s.records_len.val := by simpa using hlt
    obtain ⟨hil, y, hrec, hrow⟩ := DnsResponderStore.row_view MI hlaw (hg.toW MI none) i hi
    obtain ⟨sb, hsb, hsbv⟩ := DnsResponderNames.selects_rfc qtype ((recordRows MI s)[i.val]'hil).kind
    rw [responder.resolve.Server.node_loop1] at h
    simp only [hlt, ↓reduceIte, hrec, bind_ok, hsb] at h
    have hskip : ∀ i1 : Usize, i1.val = i.val + 1 →
        responder.resolve.Server.node_loop1 MI s rp z at_ qtype fresh added i1 = ok (r, s', rp') →
        ∀ st, r = .Ok st →
          responder.resolve.Server.negative MI s rp z responder.write.NOERROR = ok (.Ok (), s', rp') :=
      fun i1 hi1 h' => ih s rp i1 r s' rp' (by omega) hg hm
        (fun j hj hij => hno j hj (by omega)) h'
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨hcz, hcb⟩ := hc
      have hsel := hsbv.mp hcb
      obtain ⟨oc, hoc, hov⟩ := DnsResponderStore.octets_ok MI hlaw s
      obtain ⟨o1, ho1, h⟩ := bind_eq_ok h
      rw [hoc, ok.injEq] at ho1; subst ho1
      obtain ⟨st, hst, h⟩ := bind_eq_ok h
      obtain ⟨rest, hrest⟩ := DnsResponderLookupBuilt.drop_of_at (hm st hst)
      obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
      obtain ⟨c, hcb1, hcv⟩ := DnsEngineNames.zones_same_name_rfc oc st _ at_ y.name m _ _ hrow.owner.1 hmv
        (DnsResponderStore.drop_of_nameAt oc hov hrow.owner) hrest
      rw [hcb1, ok.injEq] at hb1; subst hb1
      split at h
      · rename_i hb1
        exact absurd (hcv.mp hb1) (hno i.val hil le_rfl y hrow.rr hcz hsel)
      · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
        exact hskip i1 (add_one_val hi1) h
    · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
      exact hskip i1 (add_one_val hi1) h

/-! ## The negative answers the code gives

`negative` puts the zone's SOA in the authority section (`negative_soa`).
The code calls it where `node` adds no row, where the wildcard adds no row,
and in `nxdomain`; the lemmas here say so. -/

/-- `node` completing the answer when no row of zone `z` owned by the name
`m` has a TYPE the QTYPE selects: NODATA from `negative` (RFC 2308 2.2). -/
theorem node_soa (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {s : responder.Server M Z R B O S X}
    (hg : DnsResponderStore.StoreGood MI config s) {rp : responder.write.Reply} (z at_ len : Usize)
    (m : Dns.Name) (hmv : m.Valid) (hm : DnsResponderLookupExact.StagedName MI s rp at_ m)
    (hno : ∀ j (hj : j < (recordRows MI s).length) y,
      rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y → ((recordRows MI s)[j]'hj).zone = z →
      Dns.QuestionSelectsType rp.qtype.val ((recordRows MI s)[j]'hj).kind.val → ¬ Dns.Name.Equiv y.name m)
    {s' rp'} (h : responder.resolve.Server.node MI s rp z at_ len = ok (.Ok .Done, s', rp')) :
    responder.resolve.Server.negative MI s rp z responder.write.NOERROR = ok (.Ok (), s', rp') := by
  unfold responder.resolve.Server.node at h
  obtain ⟨bb, -, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨st, hst, h⟩ := bind_eq_ok h
    obtain ⟨o, ho, h⟩ := bind_eq_ok h
    cases o with
    | none =>
      exact DnsResponderLookupChain.node_loop0_skip MI hlaw z at_ rp.qtype m hmv _ _ rfl _ s rp 0#usize _ s' rp'
        le_rfl hg hm (fun j hj _ y hy hjz hs => hno j hj y hy hjz hs) h _ rfl
    | some c =>
      obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      simp only [uncurry_apply_pair] at h
      obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
      split at h
      · obtain ⟨row, -, h⟩ := bind_eq_ok h
        rw [ok.injEq, Prod.mk.injEq] at h
        cases h.1
      · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
        rw [ok.injEq, Prod.mk.injEq] at h
        obtain ⟨e, he⟩ := from_residual_err hr2
        rw [he] at h
        cases h.1
  · exact node_loop1_skip MI hlaw z at_ rp.qtype m hmv _ _ rfl _ s rp 0#usize _ s' rp' le_rfl hg hm
      (fun j hj _ y hy hjz hs => hno j hj y hy hjz hs) h _ rfl

/-- `wildcard`'s scan where no row of zone `z` at the wildcard's name `src`
of a TYPE the QTYPE selects, nor a CNAME, is left from row `i` on, with
nothing added and no CNAME target: NODATA, the zone's SOA from `negative`
(RFC 4592 3.3.1, RFC 2308 2.2). -/
theorem wildcard_skip (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} (z at_ len star : Usize) (qtype : U16) (cname : Bool) (src : Dns.Name)
    (hsv : src.Valid) :
    ∀ k (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (next : Option (Usize × Usize))
      (added : I32) (i : Usize) r s' rp',
      s.records_len.val - i.val ≤ k → DnsResponderStore.StoreGood MI config s →
      (∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st →
        Dns.Wire.At (wireOf (st.val.take rp.staged.val)) star.val src.flat) →
      (∀ j, i.val ≤ j → ∀ y, ¬ AtSrc MI s z qtype cname src j y) → next = none → added = 0#i32 →
      responder.resolve.Server.wildcard_loop MI s rp z at_ len star qtype cname next added i = ok (r, s', rp') →
      ∀ st, r = .Ok st →
        responder.resolve.Server.negative MI s rp z responder.write.NOERROR = ok (.Ok (), s', rp') := by
  have hend : ∀ (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (next : Option (Usize × Usize))
      (added : I32) (i : Usize) r s' rp', s.records_len.val ≤ i.val → next = none → added = 0#i32 →
      responder.resolve.Server.wildcard_loop MI s rp z at_ len star qtype cname next added i = ok (r, s', rp') →
      ∀ st, r = .Ok st →
        responder.resolve.Server.negative MI s rp z responder.write.NOERROR = ok (.Ok (), s', rp') := by
    intro s rp next added i r s' rp' hi hnx hadd h st hst
    rw [responder.resolve.Server.wildcard_loop.eq_def] at h
    simp only [lt_false hi, ↓reduceIte] at h
    split at h
    · split at h
      · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
        simp only [uncurry_apply_pair] at h
        obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
        split at h
        · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          rw [branch_cont hcf] at h1
          exact h1
        · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
          rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          obtain ⟨e, rfl⟩ := from_residual_err hr2
          cases hst
      · rename_i h0
        exact absurd hadd h0
    · cases hnx
  intro k
  induction k with
  | zero =>
    intro s rp next added i r s' rp' hn _ _ _ hnx hadd h
    exact hend s rp next added i r s' rp' (by omega) hnx hadd h
  | succ k ih =>
    intro s rp next added i r s' rp' hn hg hstar hno hnx hadd h
    by_cases hlt : i < s.records_len
    swap
    · exact hend s rp next added i r s' rp' (by simp only [UScalar.lt_equiv, not_lt] at hlt; omega) hnx hadd h
    have hi : i.val < s.records_len.val := by simpa using hlt
    obtain ⟨hil, y, hrec, hrow⟩ := DnsResponderStore.row_view MI hlaw (hg.toW MI none) i hi
    obtain ⟨sb, hsb, hsbv⟩ := DnsResponderNames.selects_rfc qtype ((recordRows MI s)[i.val]'hil).kind
    obtain ⟨hty, -, -⟩ := DnsResponderStore.rrOf_fields hrow.rr
    have htyv : y.type.val = ((recordRows MI s)[i.val]'hil).kind.val := by rw [hty]; rfl
    rw [responder.resolve.Server.wildcard_loop.eq_def] at h
    simp only [hlt, ↓reduceIte, hrec, bind_ok, hsb] at h
    have hskip : ∀ i1 : Usize, i1.val = i.val + 1 →
        responder.resolve.Server.wildcard_loop MI s rp z at_ len star qtype cname next added i1 = ok (r, s', rp') →
        ∀ st, r = .Ok st →
          responder.resolve.Server.negative MI s rp z responder.write.NOERROR = ok (.Ok (), s', rp') :=
      fun i1 hi1 h' => ih s rp next added i1 r s' rp' (by omega) hg hstar
        (fun j hj => hno j (by omega)) hnx hadd h'
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hc
      obtain ⟨hzr, hsel⟩ := hc
      obtain ⟨oc, hoc, hov⟩ := DnsResponderStore.octets_ok MI hlaw s
      obtain ⟨o1, ho1, h⟩ := bind_eq_ok h
      rw [hoc, ok.injEq] at ho1; subst ho1
      obtain ⟨st, hst, h⟩ := bind_eq_ok h
      obtain ⟨rest, hrest⟩ := DnsResponderLookupBuilt.drop_of_at (hstar st hst)
      obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
      obtain ⟨c, hcb1, hcv⟩ := DnsEngineNames.zones_same_name_rfc oc st _ star y.name src _ _ hrow.owner.1 hsv
        (DnsResponderStore.drop_of_nameAt oc hov hrow.owner) hrest
      rw [hcb1, ok.injEq] at hb1; subst hb1
      split at h
      · rename_i hb1
        have hsel' : Dns.QuestionSelectsType qtype.val y.type.val ∨
            (y.type.val = Dns.RRType.cname ∧ cname = true) := by
          rcases hsel with hs | ⟨hs, hcn⟩
          · left; rw [htyv]; exact hsbv.mp hs
          · right; exact ⟨by rw [htyv, hs]; exact DnsResponderStore.CNAME_val, hcn⟩
        exact (hno i.val le_rfl y ⟨hil, hrow.rr, hzr, hcv.mp hb1, hsel'⟩).elim
      · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
        exact hskip i1 (add_one_val hi1) h
    · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
      exact hskip i1 (add_one_val hi1) h

/-- `nxdomain` completing the answer: NXDOMAIN from `negative` (RFC 2308
2.1), on the reply with or without the blocked mark. -/
theorem nxdomain_soa (MI : responder.Memory M Z R B O S X) {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} (z at_ len : Usize) (ask : responder.Ask) {s' rp'}
    (h : responder.resolve.Server.nxdomain MI s rp z at_ len ask = ok (.Ok .Done, s', rp')) :
    ∃ b : Bool, responder.resolve.Server.negative MI s { rp with blocked := b } z responder.write.NXDOMAIN =
      ok (.Ok (), s', rp') := by
  unfold responder.resolve.Server.nxdomain at h
  obtain ⟨st, -, h⟩ := bind_eq_ok h
  obtain ⟨b, -, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
    simp only [uncurry_apply_pair] at h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
    split at h
    · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, rfl⟩ := h
      rw [branch_cont hcf] at h1
      exact ⟨true, h1⟩
    · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
      rw [ok.injEq, Prod.mk.injEq] at h
      obtain ⟨e, he⟩ := from_residual_err hr2
      rw [he] at h
      cases h.1
  · obtain ⟨b1, -, h⟩ := bind_eq_ok h
    split at h
    · rw [ok.injEq, Prod.mk.injEq] at h
      cases h.1
    · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      simp only [uncurry_apply_pair] at h
      obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
      split at h
      · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, rfl⟩ := h
        rw [branch_cont hcf] at h1
        exact ⟨rp.blocked, h1⟩
      · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
        rw [ok.injEq, Prod.mk.injEq] at h
        obtain ⟨e, he⟩ := from_residual_err hr2
        rw [he] at h
        cases h.1

/-- `negative` of zone `z` with RCODE `rc` completed the answer, called on a
server that is `s` but for its stage and sections, and a reply its answer
RRs `A` stand for. -/
def NegCall (MI : responder.Memory M Z R B O S X) (config : responder.Config) (held : List Dns.RR)
    (s : responder.Server M Z R B O S X) (z : Usize) (rc : U16) (s' : responder.Server M Z R B O S X)
    (rp' : responder.write.Reply) : Prop :=
  ∃ k A s0 rp0, Keeps MI k s s0 ∧ AInv MI config held .Answer A s0 rp0 ∧
    responder.resolve.Server.negative MI s0 rp0 z rc = ok (.Ok (), s', rp')

/-- What `absent` completing the answer for the name `m` gives (the shape of
`AbsentOut`): at the closest encloser `m.drop k`, NODATA from `negative`
when the wildcard below it is held without a row of a TYPE the QTYPE
selects nor a CNAME, NXDOMAIN from `negative` when it is not held; with no
closest encloser, NXDOMAIN from `negative`. -/
def AbsentSoa (MI : responder.Memory M Z R B O S X) (config : responder.Config) (held : List Dns.RR)
    (s : responder.Server M Z R B O S X) (z : Usize) (qtype : U16) (m : Dns.Name)
    (s' : responder.Server M Z R B O S X) (rp' : responder.write.Reply) : Prop :=
  (∃ k, 0 < k ∧ k ≤ m.length ∧ Occupied MI s z (m.drop k) ∧
    (∀ j, 0 < j → j < k → ¬ Occupied MI s z (m.drop j)) ∧
    (Occupied MI s z (Dns.wildcardLabel :: m.drop k) →
      (∀ j y, ¬ AtSrc MI s z qtype true (Dns.wildcardLabel :: m.drop k) j y) →
      NegCall MI config held s z responder.write.NOERROR s' rp') ∧
    (¬ Occupied MI s z (Dns.wildcardLabel :: m.drop k) →
      NegCall MI config held s z responder.write.NXDOMAIN s' rp')) ∨
  ((∀ k, 0 < k → k ≤ m.length → ¬ Occupied MI s z (m.drop k)) ∧
    NegCall MI config held s z responder.write.NXDOMAIN s' rp')

/-- `Server::closest` completing the answer (as `closest_spec`): with the
wildcard `*.<m.drop k>` held but no row there of a TYPE the QTYPE selects,
nor a CNAME, NODATA from `negative` (RFC 4592 3.3.1, RFC 2308 2.2); with no
such wildcard, NXDOMAIN from `negative` (RFC 2308 2.1). -/
theorem closest_soa (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : AInv MI config held .Answer A s rp)
    (hrc : rp.rcode = responder.write.NOERROR) (z : Usize) (hz : z.val < s.zones_len.val)
    (at_ len : Usize) (m : Dns.Name) (hm : NameIs MI s rp at_ len m) (k : Nat) (hk0 : 0 < k)
    (hkl : k ≤ m.length) (st : Slice U8) (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (rest : Dns.Bytes) (hrest : (st.val.drop at_.val).map u8b = m.flat ++ rest) (ancestor : Usize)
    (hanc : (st.val.drop ancestor.val).map u8b = Dns.Name.flat (m.drop k) ++ rest) (ask : responder.Ask) {r s' rp'}
    (hr : r = .Ok .Done)
    (h : responder.resolve.Server.closest MI s rp z (at_, len) ancestor ask = ok (r, s', rp')) :
    (Occupied MI s z (Dns.wildcardLabel :: m.drop k) →
      (∀ j y, ¬ AtSrc MI s z rp.qtype true (Dns.wildcardLabel :: m.drop k) j y) →
      NegCall MI config held s z responder.write.NOERROR s' rp') ∧
    (¬ Occupied MI s z (Dns.wildcardLabel :: m.drop k) →
      NegCall MI config held s z responder.write.NXDOMAIN s' rp') := by
  set src : Dns.Name := Dns.wildcardLabel :: m.drop k with hsrc
  obtain ⟨hsv, hsfl⟩ := valid_star hm.1 hk0 hkl
  -- lengths
  have hstg : rp.staged.val ≤ st.length := by
    obtain ⟨-, -, L, ⟨st0, rows, hst', -, hstg, -⟩, -⟩ := hI
    rw [hst, ok.injEq] at hst'; subst hst'; exact hstg
  have hmat := at_len (hm.2.2 st hst) (flat_pos m)
  have hwl : (wireOf (st.val.take rp.staged.val)).length ≤ rp.staged.val := by
    rw [wireOf_length, List.length_take]; omega
  have hsplit := congrArg List.length (flat_split m k)
  have hl1 := congrArg List.length hrest
  have hl2 := congrArg List.length hanc
  have hdp := flat_pos (m.drop k)
  simp only [List.length_map, List.length_drop, List.length_append] at hsplit hl1 hl2
  have hslen : st.length = st.val.length := rfl
  have hanc_v : ancestor.val + (Dns.Name.flat (m.drop k)).length ≤ rp.staged.val := by omega
  have hmax : st.length ≤ Usize.max := slice_len_le st
  unfold responder.resolve.Server.closest at h
  obtain ⟨st0, hst0, h⟩ := bind_eq_ok h
  rw [hst, ok.injEq] at hst0; subst hst0
  obtain ⟨iend, hiend, h⟩ := bind_eq_ok h
  obtain ⟨e, he, hev⟩ := DnsResponderStore.name_end_loop_flat st (m.drop k) ancestor
    (valid_drop hm.1 k).1 ⟨rest, by have := hanc; rw [List.map_drop] at this; exact this⟩ (by omega)
  unfold zones.name_end at hiend
  rw [he, ok.injEq] at hiend; subst hiend
  obtain ⟨rst, hrst, h⟩ := bind_eq_ok h
  have hrstv := DnsResponderStore.sub_val hrst
  have hrl : rst.val = (Dns.Name.flat (m.drop k)).length := by omega
  obtain ⟨x, hx, h⟩ := bind_eq_ok h
  have hxv : x.val = [1#u8, 42#u8] := by
    simp only [lift, ok.injEq] at hx; subst hx; simp [Array.to_slice, Array.make]
  obtain ⟨⟨o1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  obtain ⟨Ls, hLs⟩ := stageLen_of MI hlaw s
  obtain ⟨hm1, -, -⟩ := stage_len_moves MI hlaw s rp x _ _ rp.staged.val le_rfl Ls hLs h1
  have hsh1 := stage_shape MI hlaw s rp x _ _ h1
  obtain ⟨t1, st1, hs1, hst1, hl1', hc1⟩ := stage_prefix MI hlaw s rp x _ _ st hst hstg h1
  rcases hc1 with ⟨rfl, -, -⟩ | ⟨rfl, -, hroom1, i1, hi1v, hrp1, hP1⟩
  · simp [core.option.Option.is_none] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    cases hr
  try simp only [core.option.Option.is_none, Bool.false_eq_true, ↓reduceIte] at h
  subst hs1 hrp1
  have hi1v' : i1.val = rp.staged.val + 2 := by simpa using hi1v
  have hroom1' : rp.staged.val + 2 ≤ st.length := by simpa using hroom1
  have I1 := ainv_staged hI hsh1 hm1 (fun st' h' => by
    rw [hst, ok.injEq] at h'; subst h'; show i1.val ≤ _; rw [hi1v']; exact hroom1')
  have hL1 := hm1.keeps.stageLen hLs hlaw
  obtain ⟨⟨o2, s2, rp2⟩, h2, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  rcases o2 with _ | a2
  · simp [core.option.Option.is_none] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    cases hr
  try simp only [core.option.Option.is_none, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨hm2, -, -⟩ := stage_again_moves MI hlaw _ _ _ _ _ le_rfl Ls hL1 h2
  have hsh2 := stage_again_shape MI hlaw _ _ _ _ h2
  obtain ⟨t2, st2, i2, hs2, hst2, hl2', ha2, hrp2, hi2v, hfit2, hi2le, hP2⟩ :=
    stage_again_prefix MI hlaw _ _ ancestor rst st1 hst1 h2
  have I2 := ainv_staged I1 hsh2 hm2 (fun st' h' => by
    rw [hst1, ok.injEq] at h'; subst h'; rw [hrp2]; exact hi2le)
  have hm12 := hm1.trans (moves_mono hm2 hm1.staged)
  have hm2n := (hm.moves hm1 hlaw).moves hm2 hlaw
  subst hs2 hrp2
  -- the wildcard name staged at `rp.staged`
  have hP1' : st1.val.take i1.val = st.val.take rp.staged.val ++ [1#u8, 42#u8] := by
    rw [hP1, hxv]; simp
  have hseg : (st1.val.drop ancestor.val).take rst.val = (st.val.drop ancestor.val).take rst.val := by
    apply take_drop_of_take (p := rp.staged.val)
    · have e1 := congrArg (List.take rp.staged.val) hP1'
      rw [List.take_take, Nat.min_eq_left (by omega)] at e1
      rw [e1, List.take_append_of_le_length (by simp; omega), List.take_take, Nat.min_self]
    · omega
  have hsegw : wireOf ((st.val.drop ancestor.val).take rst.val) = Dns.Name.flat (m.drop k) := by
    have : wireOf ((st.val.drop ancestor.val).take rst.val) =
        ((st.val.drop ancestor.val).map u8b).take rst.val := by
      simp only [wireOf, List.map_take]; rfl
    rw [this, hanc, hrl, List.take_left]
  have hP2' : st2.val.take i2.val = st.val.take rp.staged.val ++ [1#u8, 42#u8] ++
      (st.val.drop ancestor.val).take rst.val := by
    rw [hP2, hP1', hseg]
  have hstar : Dns.Wire.At (wireOf (st2.val.take i2.val)) rp.staged.val src.flat := by
    refine ⟨[], ?_⟩
    have hlen : (wireOf (st.val.take rp.staged.val)).length = rp.staged.val := by
      rw [wireOf_length, List.length_take]; omega
    rw [hP2', wireOf_append, wireOf_append, List.append_assoc, List.drop_left' hlen, hsegw, hsrc,
      name_flat_cons', List.append_nil]
    rfl
  obtain ⟨st2', hst2', h⟩ := bind_eq_ok h
  rw [hst2, ok.injEq] at hst2'; subst hst2'
  obtain ⟨b2, hb2, h⟩ := bind_eq_ok h
  obtain ⟨restS, hrestS⟩ := drop_of_at hstar
  have hocc := name_exists_occ MI hlaw (I2.good.toW MI none) z st2 rp.staged src restS hsv hrestS hb2
  split at h
  · rename_i hbt
    have hocc' : Occupied MI s z src := hocc.mp hbt
    refine ⟨fun _ hno => ?_, fun hn => absurd hocc' hn⟩
    unfold responder.resolve.Server.wildcard at h
    obtain ⟨bb, hbb, h⟩ := bind_eq_ok h
    obtain ⟨bb', hbb', hbiff⟩ := DnsResponderLookupExact.beside_answers_spec MI hlaw I2.good z rp.staged rp.qtype src
      (rp := { rp with staged := i2 }) hsv (fun st' h' => by rw [hst2, ok.injEq] at h'; subst h'; exact hstar)
    rw [hbb', ok.injEq] at hbb; subst hbb
    -- a QTYPE RRset beside the wildcard's CNAME is a row the QTYPE selects
    have hno' : ∀ j y, ¬ AtSrc MI s z rp.qtype (!bb') src j y := by
      cases hc : bb'
      · exact hno
      · exfalso
        obtain ⟨-, r, hr, y, hy, hrz, hrk, hyn⟩ := hbiff.mp hc
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
        refine hno j y ⟨hj, hy, hrz, hyn, Or.inl ?_⟩
        obtain ⟨hty, -, -⟩ := DnsResponderStore.rrOf_fields hy
        rw [hty, DnsResponderStore.fin16_val, hrk]; exact Or.inl rfl
    subst hr
    exact ⟨_, A, _, _, hm12.keeps, I2, wildcard_skip MI hlaw z at_ len rp.staged rp.qtype (!bb') src hsv _ _ _
      none 0#i32 0#usize _ s' rp' le_rfl I2.good (fun st' h' => by rw [hst2, ok.injEq] at h'; subst h'; exact hstar)
      (fun j _ y hy => hno' j y (AtSrc.keeps' hm12.keeps hy)) rfl rfl h _ rfl⟩
  · rename_i hbf
    have hno : ¬ Occupied MI s z src := fun ho => hbf (hocc.mpr ho)
    refine ⟨fun ho => absurd ho hno, fun _ => ?_⟩
    have I3 : AInv MI config held .Answer A { s with arenas := { s.arenas with stage := t2 } } rp :=
      ainv_staged hI ⟨t2, rfl, Or.inl ⟨rfl, rfl⟩⟩ ⟨hm12.keeps, le_rfl, rfl, rfl, rfl, rfl, rfl, hm12.keeps.room (le_refl _)⟩
        (fun st' h' => by rw [hst, ok.injEq] at h'; subst h'; exact hstg)
    subst hr
    obtain ⟨b, hb⟩ := nxdomain_soa MI z at_ len ask h
    exact ⟨_, A, _, _, hm12.keeps, I3.head rp.rcode rp.aa b, hb⟩


/-- `absent`'s loop completing the answer (as `absent_loop_spec`). -/
theorem absent_loop_soa (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A : List Dns.RR}
    (s : responder.Server M Z R B O S X) (z at_ len : Usize) (ask : responder.Ask)
    (st : Slice U8) (labels : Usize) (hz : z.val < s.zones_len.val) (m : Dns.Name) (rest : Dns.Bytes)
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (hrest : (st.val.drop at_.val).map u8b = m.flat ++ rest) (hlab : labels.val = m.length) :
    ∀ n (rp : responder.write.Reply) (j : Usize) r s' rp', labels.val + 1 - j.val ≤ n → 1 ≤ j.val →
      AInv MI config held .Answer A s rp → rp.rcode = responder.write.NOERROR → NameIs MI s rp at_ len m →
      (∀ k, 0 < k → k < j.val → ¬ Occupied MI s z (m.drop k)) → r = .Ok .Done →
      responder.resolve.Server.absent_loop MI s.zones_len s.records_len s.blocked_len s.octets_len s.config
        s.arenas.zones s.arenas.records s.arenas.blocked s.arenas.octets s.arenas.stage s.arenas.sections
        s.scratch rp z at_ len ask st labels j = ok (r, s', rp') →
      AbsentSoa MI config held s z rp.qtype m s' rp' := by
  intro n
  induction n with
  | zero =>
    intro rp j r s' rp' hn hj1 hI hrc hm hprev hr h
    rw [responder.resolve.Server.absent_loop] at h
    have : ¬ j ≤ labels := by scalar_tac
    simp only [this, ↓reduceIte] at h
    subst hr
    obtain ⟨b, hb⟩ := nxdomain_soa MI z at_ len ask h
    exact Or.inr ⟨fun k hk0 hkl => hprev k hk0 (by omega),
      ⟨0, A, s, _, Keeps.refl MI 0 s, hI.head rp.rcode rp.aa b, hb⟩⟩
  | succ n ih =>
    intro rp j r s' rp' hn hj1 hI hrc hm hprev hr h
    rw [responder.resolve.Server.absent_loop] at h
    split at h
    · rename_i hjl
      have hjv : j.val ≤ labels.val := by scalar_tac
      obtain ⟨anc, hanc, h⟩ := bind_eq_ok h
      obtain ⟨pos, hpos, hposd⟩ := skip_spec st at_ j m rest (by omega) hm.1.1 hrest
      rw [hpos, ok.injEq] at hanc; subst hanc
      obtain ⟨b, hb, h⟩ := bind_eq_ok h
      have hocc := name_exists_occ MI hlaw (hI.good.toW MI none) z st pos (m.drop j.val) rest
        (valid_drop hm.1 _) hposd hb
      split at h
      · rename_i hbt
        exact Or.inl ⟨j.val, by omega, by omega, hocc.mp hbt, hprev,
          closest_soa MI hlaw hI hrc z hz at_ len m hm j.val (by omega) (by omega) st hst rest hrest pos
            hposd ask hr h⟩
      · rename_i hbf
        obtain ⟨j1, hj1, h⟩ := bind_eq_ok h
        have := add_one_val hj1
        refine ih rp j1 r s' rp' (by omega) (by omega) hI hrc hm (fun k hk0 hkj => ?_) hr h
        rcases Nat.lt_or_ge k j.val with hk | hk
        · exact hprev k hk0 hk
        · have hkj' : k = j.val := by omega
          subst hkj'
          exact fun ho => hbf (hocc.mpr ho)
    · rename_i hjl
      have hjv : labels.val < j.val := by scalar_tac
      subst hr
      obtain ⟨b, hb⟩ := nxdomain_soa MI z at_ len ask h
      exact Or.inr ⟨fun k hk0 hkl => hprev k hk0 (by omega),
        ⟨0, A, s, _, Keeps.refl MI 0 s, hI.head rp.rcode rp.aa b, hb⟩⟩

/-- `absent` completing the answer for the name `m` staged at `at_`. -/
theorem absent_soa (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : AInv MI config held .Answer A s rp)
    (hrc : rp.rcode = responder.write.NOERROR) (z : Usize) (hz : z.val < s.zones_len.val)
    (at_ len : Usize) (m : Dns.Name) (hm : NameIs MI s rp at_ len m) (ask : responder.Ask) {r s' rp'}
    (hr : r = .Ok .Done) (h : responder.resolve.Server.absent MI s rp z at_ len ask = ok (r, s', rp')) :
    AbsentSoa MI config held s z rp.qtype m s' rp' := by
  unfold responder.resolve.Server.absent at h
  obtain ⟨st, hst, h⟩ := bind_eq_ok h
  obtain ⟨labels, hlab, h⟩ := bind_eq_ok h
  obtain ⟨rest, hrest⟩ := drop_of_at (hm.2.2 st hst)
  obtain ⟨lv, hlv, hlvv⟩ := DnsEngineNames.zones_labels_rfc st at_ m rest hm.1 hrest
  rw [hlv, ok.injEq] at hlab; subst hlab
  exact absent_loop_soa MI hlaw s z at_ len ask st lv hz m rest hst hrest hlvv _ rp 1#usize r s' rp' le_rfl
    (by simp) hI hrc hm (fun k hk0 hk1 => absurd hk1 (by simp; omega)) hr h


/-! ## What the reply ends with at each visited name -/

/-- A `negative` call that completed the answer leaves the zone's SOA at its
origin in the final authority section with the negative TTL: the third case
of `NegEnd` (RFC 2308 3). -/
theorem negCall_end (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {s : responder.Server M Z R B O S X} {z : Usize}
    {rc : U16} {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (hc : NegCall MI config held s z rc s' rp') (L' : Secs) (hb' : Built MI s' rp' L')
    (hzl : z.val < (zoneRows MI s).length) :
    ∃ y ∈ (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.2, y.type.val = Dns.RRType.soa ∧
      Dns.Name.Equiv y.name (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).1.origin ∧
      ∃ (mn rn : Dns.Name) (ser rf rt ex mi : Fin (2 ^ 32)), y.rdata = .soa mn rn ser rf rt ex mi ∧
        ∃ sent ∈ L'.ns, sent = { y with ttlRaw := sent.ttlRaw } ∧
          sent.ttlRaw.val = min y.ttl (Dns.ttlClamp mi.val) := by
  obtain ⟨k, A, s0, rp0, hk, hI, h⟩ := hc
  have hgw := hI.good.toW MI none
  have hzl0 : z.val < (zoneRows MI s0).length := by obtain ⟨t, t2, rfl, -, -⟩ := hk; exact hzl
  have hz : z.val < s0.zones_len.val := by rw [← DnsResponderStore.zoneRows_length MI hgw]; exact hzl0
  obtain ⟨hzl', hsl, y, mn, rn, ser, rf, rt, ex, mi, L, L1, sent, hy, hyz, hyt, hyr, -, -, hB1, -, hns, hsy, httl,
    -, -⟩ := negative_soa MI hlaw hI (by simp [rank]) z hz rc h
  have e := built_unique hB1 hb'
  subst e
  have hym : y ∈ (zoneOf MI s0 z.val ((zoneRows MI s0)[z.val]'hzl0)).2.2 :=
    (DnsResponderStore.mem_zoneRRs MI s0 z.val y).mpr ⟨_, hsl, by rw [hyz], hy⟩
  have hyn := soa_name MI hI.good z.val hzl' hsl hy
  obtain ⟨t, t2, rfl, -, -⟩ := hk
  exact ⟨y, hym, hyt, by rw [hyn]; exact DnsResponderStore.eqv_refl _, mn, rn, ser, rf, rt, ex, mi, hyr, sent,
    by rw [hns]; exact List.mem_append_right _ (List.mem_singleton_self _), hsy, httl⟩

/-- `NegEnd` at the name `v` of one `one_name` call that is not a CNAME
loop, for every held zone `p` of the query's class containing `v` (but its
origin when `Dns.Run.ParentDsAt` exempts it): the call answers `v` from
`p`; a CNAME (from the zone, a DNAME or a wildcard) goes to the answer and
stays in the final one, or the answer completes with RRs at `v` the QTYPE
selects, or `negative` puts `p`'s SOA in the authority section (`node`
with no such row, an empty non-terminal, a wildcard with no such row,
NXDOMAIN); a DS query at a cut is exempt, a referral cannot be the answer
inside `p`, YXDOMAIN is neither NXDOMAIN nor NOERROR. -/
theorem step_end (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A0 : List Dns.RR} (ask : responder.Ask)
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {at_ len : Usize} {first : Bool}
    {v : Dns.Name} (hI : AG MI config held .Answer A0 s rp) (hm : NameIs MI s rp at_ len v)
    (hrc : rp.rcode = responder.write.NOERROR)
    (hnl : first = true ∨ responder.resolve.Server.followed MI s rp at_ = ok false)
    {q : Dns.Message} {qn : Dns.Question} (hq : q.question = [qn]) (hqt : rp.qtype.val = qn.qtype.val)
    (hqc : rp.qclass.val = qn.qclass.val)
    {w : responder.resolve.Step} {s1 : responder.Server M Z R B O S X} {rp1 : responder.write.Reply}
    (h1 : responder.resolve.Server.one_name MI s rp at_ len first ask = ok (.Ok w, s1, rp1))
    {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (hw : w = .Done ∨ ∃ a l, w = .Next a l)
    (hfin : w = .Done → s' = s1 ∧ rp' = rp1)
    (hcont : ∀ a l, w = .Next a l → Follows MI ask s1 rp1 a l false s' rp')
    (L' : Secs) (hb' : Built MI s' rp' L') :
    NegEnd MI s rp.qclass rp.qtype rp' L' (Dns.Run.ParentDsAt (dataOf MI s).zones q) v := by
  intro p hp hcls hc hpd hrc'
  have hg := ag_good hI
  have hgw := hg.toW MI none
  obtain ⟨st, -, -, hst, -⟩ := hlaw.2.2.2.2.1 s.arenas.stage
  obtain ⟨rest, hrest⟩ := drop_of_at (hm.2.2 st hst)
  have hnest : ZonesNested (dataOf MI s).zones := DnsResponderStore.StoreGood.zonesNested MI hg
  obtain ⟨hk1, -, -⟩ := one_name_keeps MI hlaw hg (ag_staged_le hI) at_ len hm.nameIn first ask h1
  have hcase := one_name_cases MI s rp at_ len first ask h1 w rfl
  have hst_eq : ∀ {st'}, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st' → st' = st :=
    fun h => by rw [hst, ok.injEq] at h; exact h.symm
  obtain ⟨A, hA, -⟩ := hI
  have hA' : AInv MI config held .Answer A s { rp with aa := first || rp.aa } :=
    hA.head rp.rcode (first || rp.aa) rp.blocked
  -- the zone of a cut-free branch is `p`
  have hzp : ∀ {best z : Usize}, responder.store.Server.best_zone MI s st at_ rp.qclass = ok (some best) →
      responder.resolve.Server.ds_zone MI s best rp.qtype at_ = ok z →
      responder.store.Server.cut_of MI s z st at_ = ok none → z.val = p := by
    intro best z hzone hz ho
    obtain ⟨-, hzl, hzc, hcont⟩ := DnsResponderLookupChain.inzone MI hlaw hg hst at_ rp.qclass rp.qtype v rest
      hm.1 hrest hzone hz ho
    refine DnsResponderLookupExact.contains_row_unique MI hg.nested z.val p hzl hp ?_ hcont hc
    apply UScalar.eq_of_val_eq
    have e : (DnsResponderRun.fin16 ((zoneRows MI s)[z.val]'hzl).class).val = rp.qclass.val := hzc
    rw [DnsResponderStore.fin16_val] at e
    rw [e, hcls]
  -- the class of `p`'s RRs
  have hzcl : ∀ y ∈ (zoneOf MI s p ((zoneRows MI s)[p]'hp)).2.2, y.rclass = DnsResponderRun.fin16 rp.qclass := by
    intro y hy
    rw [(zone_rr_facts MI hg p hp y hy).1, ← hcls]
    rfl
  -- what the reply a later name starts from holds in its answer section stays there
  have hkeep : ∀ a l, w = .Next a l → ∀ L1, Built MI s1 rp1 L1 → Inv MI config held .Answer s1 rp1 →
      NameIn MI s1 rp1 a l → rp1.rcode = responder.write.NOERROR → ∀ x ∈ L1.an, x ∈ L'.an := by
    intro a l hw' L1 hb1 hI1 hn1 hrc1 x hx
    exact (final_prefix MI hlaw ask (hcont a l hw') hI1 hb1 hn1 hrc1 hb').subset hx
  -- a copy of a row of `p` with `v` as owner, of a TYPE the QTYPE selects or CNAME
  have hcopy_end : ∀ (x y : Dns.RR), x ∈ L'.an → Dns.SameRR x { y with «name» := v } →
      y ∈ (zoneOf MI s p ((zoneRows MI s)[p]'hp)).2.2 →
      (Dns.QuestionSelectsType rp.qtype.val y.type.val ∨ y.type.val = Dns.RRType.cname) →
      rp'.rcode = responder.write.NOERROR →
      (∃ x ∈ L'.an, x.type.val = Dns.RRType.cname ∧ x.rclass = DnsResponderRun.fin16 rp.qclass ∧
        Dns.Name.Equiv x.name v) ∨
      (rp'.rcode = responder.write.NOERROR ∧ ∃ r ∈ L'.an, r.rclass = DnsResponderRun.fin16 rp.qclass ∧
        Dns.Name.Equiv r.name v ∧ Dns.QuestionSelectsType rp.qtype.val r.type.val) := by
    intro x y hx hxs hyM hsel hno
    have hxc : x.rclass = DnsResponderRun.fin16 rp.qclass := by rw [hxs.1.2.1]; exact hzcl y hyM
    have hxt : x.type = y.type := hxs.1.2.2.1
    rcases hsel with hs | h5
    · exact Or.inr ⟨hno, x, hx, hxc, hxs.1.1, by rw [hxt]; exact hs⟩
    · exact Or.inl ⟨x, hx, by rw [hxt]; exact h5, hxc, hxs.1.1⟩
  cases hcase with
  | loop hf hb =>
    rcases hnl with h | h
    · rw [hf] at h; cases h
    · rw [h, ok.injEq] at hb; cases hb
  | @outsideFirst st' _ _ hf hst' hbz hout =>
    have e := hst_eq hst'; subst st'
    obtain ⟨b, hb, -⟩ := best_of_contains MI hlaw hg hnest st at_ v rest hm.1 hrest rp.qclass p hp hcls hc
    rw [hb] at hbz; rw [ok.injEq] at hbz; cases hbz
  | @outsideLater st' hf hb hst' hbz =>
    have e := hst_eq hst'; subst st'
    obtain ⟨b, hb', -⟩ := best_of_contains MI hlaw hg hnest st at_ v rest hm.1 hrest rp.qclass p hp hcls hc
    rw [hb'] at hbz; rw [ok.injEq] at hbz; cases hbz
  | @referral st' best z cut b _ _ hnl' hst' hbz hz hcut hat hnds href =>
    have e := hst_eq hst'; subst st'
    exfalso
    obtain ⟨b0, hb0, hb0v⟩ := best_of_contains MI hlaw hg hnest st at_ v rest hm.1 hrest rp.qclass p hp hcls hc
    rw [hb0, ok.injEq, Option.some.injEq] at hbz
    rw [← hbz] at hz
    rcases DnsResponderLookupChain.ds_zone_cases MI s b0 rp.qtype at_ z hz with e | ⟨hqd, st2, cut2, hst2, hc2, ha2⟩
    · rw [e] at hcut
      subst hb0v
      cases cut_none_of_contains MI hlaw hg b0 (by rw [← DnsResponderStore.zoneRows_length MI hgw]; exact hp) st
        at_ v rest hm.1 hrest hp hc hcut
    · have e := hst_eq hst2; subst st2
      rw [hcut, ok.injEq, Option.some.injEq] at hc2
      subst hc2
      rw [hat, ok.injEq] at ha2
      exact hnds ⟨hqd, ha2⟩
  | @dsNode st' best z cut _ _ _ hnl' hst' hbz hz hcut hat hqd hnode =>
    have e := hst_eq hst'; subst st'
    exfalso
    obtain ⟨-, -, hall⟩ := DnsResponderLookupChain.dsnode_exempt MI hlaw hg q qn hq hst at_ rp.qclass rp.qtype hqc
      hqt v rest hm.1 hrest hbz hz hcut hat hqd
    exact hpd (hall _ (DnsResponderStore.zoneOf_mem MI s p hp)
      (Fin.ext (by show (DnsResponderRun.fin16 _).val = _; rw [DnsResponderStore.fin16_val, hcls]; exact hqc)) hc)
  | @node st' best z _ _ _ hnl' hst' hbz hz hcut hex hnode =>
    have e := hst_eq hst'; subst st'
    have hzv := hzp hbz hz hcut
    subst hzv
    have hzlen : z.val < s.zones_len.val := by rw [← DnsResponderStore.zoneRows_length MI hgw]; exact hp
    obtain ⟨hnext, hdone⟩ := DnsResponderLookupExact.node_ainv MI hlaw hA' z at_ len hzlen v hm.1 hm.2.2 hnode
    rcases hw with rfl | ⟨a, l, rfl⟩
    · obtain ⟨rfl, rfl⟩ := hfin rfl
      obtain ⟨-, Bs, ph, hI1, -, hselin, -, -, hrc1⟩ := hdone rfl
      obtain ⟨-, -, L1, hB1, -, -, hLA⟩ := hI1
      have e := built_unique hB1 hb'
      subst e
      by_cases hex' : ∃ j, ∃ hj : j < (recordRows MI s).length, ∃ y,
          rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y ∧ ((recordRows MI s)[j]'hj).zone = z ∧
          Dns.QuestionSelectsType rp.qtype.val ((recordRows MI s)[j]'hj).kind.val ∧ Dns.Name.Equiv y.name v
      · obtain ⟨j, hj, y, hy, hjz, hjs, hjn⟩ := hex'
        obtain ⟨x, hx, hxs⟩ := hselin _ (List.getElem_mem hj) y hy hjz hjs hjn
        have hym : y ∈ (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hp)).2.2 :=
          (DnsResponderStore.mem_zoneRRs MI s z.val y).mpr ⟨j, hj, by rw [hjz], hy⟩
        refine Or.inr (Or.inl ⟨?_, x, by rw [hLA]; exact hx, ?_, DnsResponderStore.eqv_trans hxs.1.1 hjn, ?_⟩)
        · rcases hrc1 with h | h
          · rw [h]; exact hrc
          · exact h
        · rw [hxs.1.2.1]; exact hzcl y hym
        · rw [hxs.1.2.2.1, DnsResponderLookupChain.type_val hy]; exact hjs
      · refine Or.inr (Or.inr ?_)
        have hneg := node_soa MI hlaw hg (rp := { rp with aa := first || rp.aa }) z at_ len v hm.1 hm.2.2
          (fun j hj y hy hjz hjs hjn => hex' ⟨j, hj, y, hy, hjz, hjs, hjn⟩) hnode
        exact negCall_end MI hlaw ⟨0, A, s, _, Keeps.refl MI 0 s, hA', hneg⟩ _ hb' hp
    · obtain ⟨-, -, -, hsh, c, hcm, y, hyr, hcz, hck, hym, hI1, t, -, htv, hl, hsn⟩ := hnext a l rfl
      have hI1' := hI1.toInv
      obtain ⟨-, -, L1, hB1, -, -, hLA⟩ := hI1
      have hyM : y ∈ (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hp)).2.2 :=
        (DnsResponderLookupChain.mem_rows MI).mpr ⟨c, hcm, by rw [hcz], hyr⟩
      refine Or.inl ⟨y, hkeep a l rfl L1 hB1 hI1' ⟨t, htv, hl, hsn⟩ (by rw [hsh.1]; exact hrc) y
        (by rw [hLA]; simp), ?_, hzcl y hyM, hym⟩
      rw [DnsResponderLookupChain.type_val hyr, hck, DnsResponderStore.CNAME_val]; rfl
  | @ent st' best z _ _ hnl' hst' hbz hz hcut hex hne hneg =>
    have e := hst_eq hst'; subst st'
    have hzv := hzp hbz hz hcut
    subst hzv
    obtain ⟨rfl, rfl⟩ := hfin rfl
    exact Or.inr (Or.inr (negCall_end MI hlaw ⟨0, A, s, _, Keeps.refl MI 0 s, hA', hneg⟩ _ hb' hp))
  | @dname st' best z d _ _ _ hnl' hst' hbz hz hcut hex hne hda hdn =>
    have e := hst_eq hst'; subst st'
    have hzv := hzp hbz hz hcut
    subst hzv
    obtain ⟨hj, y, hdr, hy, hzd, hk, -, -⟩ := dname_above_some MI hlaw hg _ st at_ v rest hm.1 hrest _ hda
    obtain ⟨hil, y', t, hy', -, -, -, hDone, hNext⟩ := DnsResponderLookupExact.dname_ainv MI hlaw hA' d at_ len hdr
      (fun _ => hk) v hm.1 hm.2.1 hm.2.2 hdn
    have e : y' = y := Option.some.inj (hy'.symm.trans hy)
    have hyM : y ∈ (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hp)).2.2 :=
      (DnsResponderStore.mem_zoneRRs MI s z.val y).mpr ⟨d.val, hj, by rw [hzd], hy⟩
    have hx5 : (DnsResponderLookupExact.synthCname v y' t).type.val = Dns.RRType.cname := by
      show (DnsResponderRun.fin16 responder.store.CNAME).val = _
      rw [DnsResponderStore.fin16_val, DnsResponderStore.CNAME_val]; rfl
    have hxcl : (DnsResponderLookupExact.synthCname v y' t).rclass = DnsResponderRun.fin16 rp.qclass := by
      show y'.rclass = _
      rw [e]; exact hzcl y hyM
    have hxn : Dns.Name.Equiv (DnsResponderLookupExact.synthCname v y' t).name v := DnsResponderStore.eqv_refl v
    rcases hw with rfl | ⟨a, l, rfl⟩
    · obtain ⟨rfl, rfl⟩ := hfin rfl
      obtain ⟨A1, -, hcase'⟩ := hDone rfl
      rcases hcase' with ⟨-, hyx, -⟩ | ⟨-, -, -, -, hI1⟩
      · exfalso
        rcases hrc' with h | h
        · have e3 := congrArg UScalar.val (hyx.symm.trans h)
          rw [DnsResponderLookupChain.yxdomain_val, DnsResponderLookupChain.nxdomain_val] at e3
          omega
        · have e3 := congrArg UScalar.val (hyx.symm.trans h)
          rw [DnsResponderLookupChain.yxdomain_val, DnsResponderLookupChain.noerror_val] at e3
          omega
      · obtain ⟨-, -, L1, hB1, -, -, hLA⟩ := hI1
        have e2 := built_unique hB1 hb'
        subst e2
        exact Or.inl ⟨_, by rw [hLA]; exact List.mem_append_right _ (List.mem_singleton_self _), hx5, hxcl, hxn⟩
    · obtain ⟨A1, -, hsh, -, hvalid, hl, hsn, hI1, -, -⟩ := hNext a l rfl
      have hI1' := hI1.toInv
      obtain ⟨-, -, L1, hB1, -, -, hLA⟩ := hI1
      exact Or.inl ⟨_, hkeep a l rfl L1 hB1 hI1' ⟨_, hvalid, hl, hsn⟩ (by rw [hsh.1]; exact hrc) _
        (by rw [hLA]; exact List.mem_append_right _ (List.mem_singleton_self _)), hx5, hxcl, hxn⟩
  | @absent st' best z _ _ _ hnl' hst' hbz hz hcut hex hne hda habs =>
    have e := hst_eq hst'; subst st'
    have hzv := hzp hbz hz hcut
    subst hzv
    have hzb : z.val < s.zones_len.val := by rw [← DnsResponderStore.zoneRows_length MI hgw]; exact hp
    have hout := absent_spec MI hlaw hA' hrc z hzb at_ len v hm ask habs
    have hmemsrc : ∀ (cn : Bool) (src : Dns.Name) j y, AtSrc MI s1 z rp.qtype cn src j y →
        y ∈ (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hp)).2.2 ∧
          (Dns.QuestionSelectsType rp.qtype.val y.type.val ∨ y.type.val = Dns.RRType.cname) := by
      intro cn src j y hy
      obtain ⟨hj, hjr, hjz, -, hsel⟩ := AtSrc.keeps' hk1 hy
      exact ⟨(DnsResponderStore.mem_zoneRRs MI s z.val y).mpr ⟨j, hj, by rw [hjz], hjr⟩, hsel.imp id And.left⟩
    rcases hw with rfl | ⟨a, l, rfl⟩
    · obtain ⟨rfl, rfl⟩ := hfin rfl
      have hsoa := absent_soa MI hlaw hA' hrc z hzb at_ len v hm ask rfl habs
      rcases hout with ⟨k, hk0, hkl, hocc, hmin, hwild, hnx⟩ | ⟨hnone, -⟩
      · rcases hsoa with ⟨k', hk0', hkl', hocc', hmin', hwild', hnx'⟩ | ⟨hnone', -⟩
        · have ek : k' = k := by
            rcases Nat.lt_trichotomy k' k with hlt | heq | hgt
            · exact absurd hocc' (hmin k' hk0' hlt)
            · exact heq
            · exact absurd hocc (hmin' k hk0 hgt)
          rw [ek] at hwild' hnx'
          by_cases hos : Occupied MI s z (Dns.wildcardLabel :: v.drop k)
          · obtain ⟨cn, hcn, hwo⟩ := hwild hos
            obtain ⟨L1, hb1, -, hrc1, -, -, hcopy, -⟩ := hwo.1 rfl
            have e := built_unique hb1 hb'
            subst e
            by_cases hat : ∃ j y, AtSrc MI s z rp.qtype cn (Dns.wildcardLabel :: v.drop k) j y
            · obtain ⟨j, y, hy⟩ := hat
              obtain ⟨x, hx, hxs⟩ := hcopy j y (AtSrc.keeps hk1 hy)
              obtain ⟨hyM, hsel⟩ := hmemsrc _ _ j y (AtSrc.keeps hk1 hy)
              exact (hcopy_end x y hx hxs hyM hsel hrc1).elim Or.inl (fun h => Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (negCall_end MI hlaw
                (hwild' hos (noAtSrc_true hcn (fun j y h => hat ⟨j, y, h⟩))) _ hb' hp))
          · exact Or.inr (Or.inr (negCall_end MI hlaw (hnx' hos) _ hb' hp))
        · exact absurd hocc (hnone' k hk0 hkl)
      · rcases hsoa with ⟨k', hk0', hkl', hocc', -⟩ | ⟨-, hneg⟩
        · exact absurd hocc' (hnone k' hk0' hkl')
        · exact Or.inr (Or.inr (negCall_end MI hlaw hneg _ hb' hp))
    · have hwn : ∃ src cn, WildOut MI config held z rp.qtype cn src v A (first || rp.aa) (.Ok (.Next a l)) s1
          rp1 := by
        rcases hout with ⟨k, -, -, -, -, hwild, hnx⟩ | ⟨-, hnxo⟩
        · by_cases hos : Occupied MI s z (Dns.wildcardLabel :: v.drop k)
          · obtain ⟨cn, -, hw⟩ := hwild hos
            exact ⟨_, cn, hw⟩
          · exact absurd rfl ((hnx hos).2 a l)
        · exact absurd rfl (hnxo.2 a l)
      obtain ⟨src, cn, hwo⟩ := hwn
      obtain ⟨t, L1, hn1, hI1, hb1, hrc1, -, -, hcopy, -, -, j0, y0, hat0, hy05, -⟩ := hwo.2 a l rfl
      obtain ⟨x, hx, hxs⟩ := hcopy j0 y0 hat0
      obtain ⟨hyM, -⟩ := hmemsrc cn src j0 y0 hat0
      have hxc : x.rclass = DnsResponderRun.fin16 rp.qclass := by rw [hxs.1.2.1]; exact hzcl y0 hyM
      exact Or.inl ⟨x, hkeep a l rfl L1 hb1 hI1 hn1.nameIn hrc1 x hx, by rw [hxs.1.2.2.1]; exact hy05, hxc,
        hxs.1.1⟩

/-- `NegEnd` at every name a completed walk visits (not as a CNAME loop), in
the final reply. -/
theorem visit_end (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} (ask : responder.Ask)
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {at_ len : Usize} {first : Bool}
    {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply} {v : Dns.Name}
    (hv : Visits MI ask s rp at_ len first s' rp' v) :
    ∀ (A0 : List Dns.RR), AG MI config held .Answer A0 s rp → NameIn MI s rp at_ len →
      rp.rcode = responder.write.NOERROR → ∀ (q : Dns.Message) (qn : Dns.Question), q.question = [qn] →
      rp.qtype.val = qn.qtype.val → rp.qclass.val = qn.qclass.val → ∀ L', Built MI s' rp' L' →
      NegEnd MI s rp.qclass rp.qtype rp' L' (Dns.Run.ParentDsAt (dataOf MI s).zones q) v := by
  induction hv with
  | here hf hm hnl =>
    intro A0 hI hn hrc q qn hq hqt hqc L' hb'
    cases hf with
    | done h1 =>
      exact step_end MI hlaw ask hI hm hrc hnl hq hqt hqc h1 (Or.inl rfl) (fun _ => ⟨rfl, rfl⟩)
        (fun a l h => by cases h) L' hb'
    | next h1 hf' =>
      exact step_end MI hlaw ask hI hm hrc hnl hq hqt hqc h1 (Or.inr ⟨_, _, rfl⟩) (fun h => by cases h)
        (fun a l h => by cases h; exact hf') L' hb'
  | later h1 hv' ih =>
    intro A0 hI hn hrc q qn hq hqt hqc L' hb'
    obtain ⟨g1, rc1, -, hn1⟩ := (one_name_ag MI hlaw hI _ _ hn hrc _ ask h1).2 _ _ rfl
    obtain ⟨hk, hqt1, hqc1⟩ := one_name_keeps MI hlaw (ag_good hI) (ag_staged_le hI) _ _ hn _ ask h1
    obtain ⟨t, t2, rfl, -, -⟩ := hk
    have := ih A0 g1 hn1 rc1 q qn hq (by rw [hqt1]; exact hqt) (by rw [hqc1]; exact hqc) L' hb'
    rw [hqt1, hqc1] at this
    exact this

/-! ## The reached names are visited names -/

/-- The walk of `Server::follow` (`DnsResponderLookupChain.walk`) with the
names `W` it visits from here: each is one DNS compares equal to a name the
walk visits not as a CNAME loop (`Visits`), or, at a CNAME loop, to one of
the names `V` visited before. -/
theorem walk_visits (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {Zs : List (Dns.Zone × Fin (2 ^ 16) × List Dns.RR)}
    {q : Dns.Message} {qn : Dns.Question} (hq : q.question = [qn]) (ask : responder.Ask)
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {at_ len : Usize} {first : Bool}
    {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (hf : Follows MI ask s rp at_ len first s' rp') :
    ∀ V A m, DnsResponderLookupChain.WalkInv MI config held Zs q qn V A m first s rp at_ len →
      ∃ W, DnsResponderLookupChain.WalkOut MI Zs q qn V W first s' rp' ∧
        ∀ w ∈ W, (∃ v, Visits MI ask s rp at_ len first s' rp' v ∧ Dns.Name.Equiv v w) ∨
          ∃ v ∈ V, Dns.Name.Equiv v w := by
  induction hf with
  | @done s0 rp0 at0 len0 first0 s2 rp2 h =>
    intro V A m hW
    refine ⟨[m], DnsResponderLookupChain.walk_done MI hlaw hq ask hW h, fun w hw => ?_⟩
    rw [List.mem_singleton] at hw
    rw [hw]
    have hon := one_name_cases MI s0 rp0 at0 len0 first0 ask h .Done rfl
    cases hon with
    | loop hf hfol =>
      right
      obtain ⟨x, hx, hx5, hxm⟩ := (DnsResponderLookupExact.followed_spec MI hlaw hW.ainv at0 m hW.named.1
        hW.named.2.2 hfol).mp rfl
      obtain ⟨v, hv, hxv⟩ := hW.owners x hx hx5
      exact ⟨v, hv, DnsResponderStore.eqv_trans (DnsResponderStore.eqv_symm hxv) hxm⟩
    | outsideFirst hf => exact Or.inl ⟨m, Visits.here (.done h) hW.named (Or.inl hf), DnsResponderStore.eqv_refl m⟩
    | outsideLater _ hb => exact Or.inl ⟨m, Visits.here (.done h) hW.named (Or.inr hb), DnsResponderStore.eqv_refl m⟩
    | referral hnl => exact Or.inl ⟨m, Visits.here (.done h) hW.named hnl, DnsResponderStore.eqv_refl m⟩
    | dsNode hnl => exact Or.inl ⟨m, Visits.here (.done h) hW.named hnl, DnsResponderStore.eqv_refl m⟩
    | node hnl => exact Or.inl ⟨m, Visits.here (.done h) hW.named hnl, DnsResponderStore.eqv_refl m⟩
    | ent hnl => exact Or.inl ⟨m, Visits.here (.done h) hW.named hnl, DnsResponderStore.eqv_refl m⟩
    | dname hnl => exact Or.inl ⟨m, Visits.here (.done h) hW.named hnl, DnsResponderStore.eqv_refl m⟩
    | absent hnl => exact Or.inl ⟨m, Visits.here (.done h) hW.named hnl, DnsResponderStore.eqv_refl m⟩
  | @next s0 rp0 at0 len0 first0 s1 rp1 a l s2 rp2 h1 hf' ih =>
    intro V A m hW
    obtain ⟨A1, t, hW1⟩ := DnsResponderLookupChain.walk_next MI hlaw hq ask hW h1
    obtain ⟨W, ⟨L, hB, hout, hds, hlp⟩, hWv⟩ := ih (V ++ [m]) A1 t hW1
    have hnl : first0 = true ∨ responder.resolve.Server.followed MI s0 rp0 at0 = ok false := by
      have hon := one_name_cases MI s0 rp0 at0 len0 first0 ask h1 (.Next a l) rfl
      cases hon with
      | dsNode hnl => exact hnl
      | node hnl => exact hnl
      | dname hnl => exact hnl
      | absent hnl => exact hnl
    have hmv : ∃ v, Visits MI ask s0 rp0 at0 len0 first0 s2 rp2 v ∧ Dns.Name.Equiv v m :=
      ⟨m, Visits.here (.next h1 hf') hW.named hnl, DnsResponderStore.eqv_refl m⟩
    have e : V ++ m :: W = (V ++ [m]) ++ W := by simp
    refine ⟨m :: W, ⟨L, hB, fun full e1 e2 e3 => ?_, fun full e1 e2 e3 e4 => by
      rw [e]; exact hds full e1 e2 e3 e4, hlp⟩, fun w hw => ?_⟩
    · obtain ⟨o1, o2, o3, o4, o5, -⟩ := hout full e1 e2 e3
      rw [e]
      exact ⟨o1, o2, o3, o4, fun _ => o5 rfl, fun _ _ => o5 rfl⟩
    · rcases List.mem_cons.mp hw with hwm | hw
      · obtain ⟨u, hu, hum⟩ := hmv
        exact Or.inl ⟨u, hu, by rw [hwm]; exact hum⟩
      · rcases hWv w hw with ⟨v, hv, hvw⟩ | ⟨v, hv, hvw⟩
        · exact Or.inl ⟨v, Visits.later h1 hv, hvw⟩
        · rcases List.mem_append.mp hv with hv | hv
          · exact Or.inr ⟨v, hv, hvw⟩
          · rw [List.mem_singleton] at hv
            subst hv
            obtain ⟨u, hu, hum⟩ := hmv
            exact Or.inl ⟨u, hu, DnsResponderStore.eqv_trans hum hvw⟩

/-- For a complete answer, every name reached from the question along the
answer is one DNS compares equal to a name the walk visits
(`ReachedVisited`). -/
theorem reached_visited (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config s query ask m q Q asked t len1 s1 self1 rp1 L}
    (hc : DoneGiven MI config s query ask m q Q asked t len1 s1 self1 rp1 L) :
    ReachedVisited MI ask (staged0 s t) (echoReply Q.opt.isSome responder.write.NOERROR len1 asked)
      0#usize (echoReply Q.opt.isSome responder.write.NOERROR len1 asked).qname_len true self1 rp1 L.an q
      q.qclass := by
  intro n han
  have hrc6 := DnsResponderLookupMisc.done_rcode MI hlaw hc
  obtain ⟨I0, hrc0, hn0, hfw⟩ := DnsResponderLookupMisc.done_start MI hc
  obtain ⟨hg, hd, hqr, hop, hq1, hver0, hxfr, hcls, hread, hid, hfl, hkind, hclass, hn, hs, ht, hlen1, hl1, hat1,
    hfol, hb, hf⟩ := hc
  -- the full reply's RCODE and AA flag are the reply's
  have hdw : Dns.decodeWith true (wireOf query.val) = .ok m := hd
  obtain ⟨h12w, -⟩ := DnsResponderQuery.decoded_header _ _ _ hdw
  have h12 : 12 ≤ query.val.length := by simpa [wireOf] using h12w
  have hid16 : Q.id.val < 2 ^ 16 := by scalar_tac
  have hfr := full_rcode config.udp_payload Q rp1 q L hid16 hrc6
  obtain ⟨-, -, -, -, -, -, haa, -⟩ :=
    hdr_facts query.val h12 Q.id.val Q.flags.val rp1.rcode.val rp1.aa hid hfl _ rfl
  have hfa : (fullOf config.udp_payload Q rp1 q L).header.aa = rp1.aa := haa
  have hqt : (echoReply Q.opt.isSome responder.write.NOERROR len1 asked).qtype.val = q.qtype.val := by
    simp only [echoReply]; exact hkind
  have hqc : (echoReply Q.opt.isSome responder.write.NOERROR len1 asked).qclass.val = q.qclass.val := by
    simp only [echoReply]; exact hclass
  have hW : DnsResponderLookupChain.WalkInv MI config (dataOf MI (staged0 s t)).held (dataOf MI (staged0 s t)).zones
      m q [] [] q.qname true (staged0 s t) (echoReply Q.opt.isSome responder.write.NOERROR len1 asked) 0#usize
      (echoReply Q.opt.isSome responder.write.NOERROR len1 asked).qname_len :=
    ⟨I0, rfl, hrc0, hn0, hqt, hqc, fun _ => ⟨rfl, DnsResponderStore.eqv_refl _⟩, fun h => (by cases h),
      fun v hv => (by cases hv), fun x hx => (by cases hx), fun x hx => (by cases hx), fun _ _ x hx => (by cases hx),
      fun _ _ => Dns.AnswerName.question q.qname (DnsResponderStore.eqv_refl _), fun v hv => (by cases hv),
      (fun h => by cases h), DnsResponderLookupChain.followedChain_nil q⟩
  obtain ⟨W, ⟨L', hB', hout, -⟩, hWv⟩ := walk_visits MI hlaw hq1 ask hfw [] [] q.qname hW
  have e := built_unique hb hB'
  subst e
  obtain ⟨-, -, htar, hqn, -, -⟩ := hout (fullOf config.udp_payload Q rp1 q L) rfl hfr hfa
  obtain ⟨w, hw, hwn⟩ := DnsResponderLookupChain.answerName_visited (full := fullOf config.udp_payload Q rp1 q L)
    hqn htar han
  rcases hWv w (by simpa using hw) with ⟨v, hv, hvw⟩ | ⟨v, hv, -⟩
  · exact ⟨v, hv, DnsResponderStore.eqv_trans hvw hwn⟩
  · cases hv

/-! ## The wildcard and negative part of the zone rules -/

/-- The absent-name part of `Dns.ZoneWildcardRules` (RFC 1034 4.3.2 step
3c, 4.3.3, RFC 4592 3.3.1, RFC 2308 2.1, RFC 6604 3) for every served zone of
a complete answer and every reached name it contains. -/
theorem wildcard_group (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config s query ask m q Q asked t len1 s1 self1 rp1 L}
    (hc : DoneGiven MI config s query ask m q Q asked t len1 s1 self1 rp1 L) :
    ∀ addresses, ∀ z ∈ ((respOf config addresses).withData (dataOf MI s)).zones,
      ∀ qn ∈ m.question, qn.qclass = z.2.1 →
        ∀ n, Dns.AnswerName qn (fullOf config.udp_payload Q rp1 q L).answer z.2.1 n → z.1.Contains n →
          DnsResponderLookupExact.AbsentPart z.1 z.2.1 z.2.2 (fullOf config.udp_payload Q rp1 q L) qn n :=
  zones_absent MI hlaw hc (reached_visited MI hlaw hc)

/-- `Dns.NegativeSoaTtl` (RFC 2308 3, RFC 2181 8, RFC 1034 4.3.2 step 3a)
for every served zone of a complete answer, with the zone's
`Dns.Run.ParentDsAt` as the exemption. -/
theorem negative_group (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config s query ask m q Q asked t len1 s1 self1 rp1 L}
    (hc : DoneGiven MI config s query ask m q Q asked t len1 s1 self1 rp1 L) :
    ∀ addresses, ∀ z ∈ ((respOf config addresses).withData (dataOf MI s)).zones,
      Dns.NegativeSoaTtl z.1 z.2.2 m (fullOf config.udp_payload Q rp1 q L)
        (Dns.Run.ParentDsAt ((respOf config addresses).withData (dataOf MI s)).zones m z) := by
  refine zones_negative MI hlaw hc (reached_visited MI hlaw hc) fun v hv => ?_
  obtain ⟨I0, hrc0, hn0, -⟩ := DnsResponderLookupMisc.done_start MI hc
  obtain ⟨hg, hd, hqr, hop, hq1, hver0, hxfr, hcls, hread, hid, hfl, hkind, hclass, hn, hs, ht, hlen1, hl1, hat1,
    hfol, hb, hf⟩ := hc
  exact visit_end MI hlaw ask hv [] (AG.of_ainv I0) hn0.nameIn hrc0 m q hq1
    (by simp only [echoReply]; exact hkind) (by simp only [echoReply]; exact hclass) L hb

end DnsResponderLookupAbsentDone

#print axioms DnsResponderLookupAbsentDone.absentRules_of_rows
#print axioms DnsResponderLookupAbsentDone.zones_absent
#print axioms DnsResponderLookupAbsentDone.zones_negative
#print axioms DnsResponderLookupAbsentDone.node_soa
#print axioms DnsResponderLookupAbsentDone.wildcard_skip
#print axioms DnsResponderLookupAbsentDone.nxdomain_soa
#print axioms DnsResponderLookupAbsentDone.closest_soa
#print axioms DnsResponderLookupAbsentDone.absent_soa
#print axioms DnsResponderLookupAbsentDone.step_end
#print axioms DnsResponderLookupAbsentDone.visit_end
#print axioms DnsResponderLookupAbsentDone.walk_visits
#print axioms DnsResponderLookupAbsentDone.reached_visited
#print axioms DnsResponderLookupAbsentDone.wildcard_group
#print axioms DnsResponderLookupAbsentDone.negative_group
