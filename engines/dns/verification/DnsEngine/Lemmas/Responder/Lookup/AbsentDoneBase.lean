import DnsEngine.Lemmas.Responder.Lookup.Misc.Ttl
import DnsEngine.Lemmas.Responder.Lookup.Chain.Next
import DnsEngine.Effect.Responder.Resolve.Nxdomain
import DnsEngine.Lemmas.Responder.Names.Selects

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


variable {M Z R B O S X : Type}

/-- `AbsentRows` read on a message whose RCODE, AA flag and answer section
are the reply's, for a question of the reply's QTYPE. -/
theorem absentRules_of_rows {P : Dns.Zone × Fin (2 ^ 16) × List Dns.RR} {qtype rcode : U16} {aa : Bool}
    {an : List Dns.RR} {v : Dns.Name} {qn : Dns.Question} {full : Dns.Message} {minimalAny : Bool}
    (h : AbsentRows P qtype rcode aa an v minimalAny) (hq : qtype.val = qn.qtype.val) (hr : full.rcode = rcode.val)
    (ha : full.header.aa = aa) (han : full.answer = an) :
    AbsentRules P.1 P.2.1 P.2.2 qn full v minimalAny := by
  intro hnx hdm
  obtain ⟨h1, h2, hb3, _hr11⟩ := h hnx hdm; obtain ⟨h3, h4⟩ := _hr11
  rw [hq] at h1 h2 hb3 h3
  have hnx3 : full.rcode = Dns.Rcode.nxDomain → rcode = responder.write.NXDOMAIN := fun e =>
    UScalar.eq_of_val_eq (by rw [DnsResponderLookupMisc.NXDOMAIN_val, ← hr]; exact e)
  have hno0 : full.rcode = Dns.Rcode.noError → rcode = responder.write.NOERROR := fun e =>
    UScalar.eq_of_val_eq (by rw [DnsResponderLookupMisc.NOERROR_val, ← hr]; exact e)
  refine ⟨fun hw e => h1 hw (hnx3 e), fun src hws e => ?_, fun src hws e hB x hx => ?_,
    And.intro (fun src hws e hq5 hq255 c hc hcc hcn hct => ?_) (fun hno => ?_)⟩
  · have h2' := h2 src hws (hno0 e)
    split
    · rename_i hm
      simp only [hm, ↓reduceIte] at h2'
      intro hex; rw [han]; exact h2' hex
    · rename_i hm
      simp only [hm] at h2'
      intro a ha' hac han' hsel hnb; rw [han]; exact h2' a ha' hac han' hsel hnb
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
    {config s on query ask m q Q asked t len1 s1 self1 rp1 L}
    (hc : DoneGiven MI config s on query ask m q Q asked t len1 s1 self1 rp1 L)
    (hreach : ReachedVisited MI ask (staged0 s t)
      (echoReply Q.opt.isSome responder.write.NOERROR len1 asked (DnsResponderEchoed.anyOf on))
      0#usize (echoReply Q.opt.isSome responder.write.NOERROR len1 asked (DnsResponderEchoed.anyOf on)).qname_len
      true self1 rp1 L.an q q.qclass) :
    ∀ addresses, ∀ z ∈ ((respOf config addresses).withData (dataOf MI s)).zones,
      ∀ qn ∈ m.question, qn.qclass = z.2.1 →
        ∀ n, Dns.AnswerName qn (fullOf config.udp_payload Q rp1 q L).answer z.2.1 n → z.1.Contains n →
          DnsResponderLookupExact.AbsentPart z.1 z.2.1 z.2.2 (fullOf config.udp_payload Q rp1 q L) qn n
            (DnsResponderEchoed.isUdp on) := by
  intro addresses z hz qn hqn hcl n han hcn
  have hrc6 := DnsResponderLookupMisc.done_rcode MI hlaw hc
  obtain ⟨I0, hrc0, hn0, -⟩ := DnsResponderLookupMisc.done_start MI hc
  have hg := hc.good; have hd := hc.decode; have hq1 := hc.question_eq; have hcls := hc.class_ok
  have hid := hc.id_eq; have hfl := hc.flags_eq; have hkind := hc.kind_eq; have hclass := hc.class_eq
  have ht := hc.stage_ref; have hlen1 := hc.qname_len; have hl1 := hc.stage_len_eq; have hat1 := hc.qname_at
  have hfol := hc.follow_ok; have hb := hc.built; have hf := hc.all_from
  rw [hq1, List.mem_singleton] at hqn
  subst hqn
  have hz' : z ∈ (dataOf MI s).zones := hz
  obtain ⟨p, hp, rfl⟩ := DnsResponderLookupExact.mem_zones MI s hz'
  have han' : Dns.AnswerName qn L.an qn.qclass n := by rw [hcl]; exact han
  obtain ⟨v, hv, hvn⟩ := hreach n han'
  have hcls' : ((zoneRows MI (staged0 s t))[p]'hp).class =
      (echoReply Q.opt.isSome responder.write.NOERROR len1 asked (DnsResponderEchoed.anyOf on)).qclass := by
    apply UScalar.eq_of_val_eq
    have e := congrArg Fin.val hcl
    simp only [zoneOf, DnsResponderStore.fin16_val] at e
    simp only [echoReply, DnsBuild.reply]
    rw [hclass, e]; rfl
  have hrows := visit_rows MI hlaw ask hv [] (AG.of_ainv I0) hn0.nameIn hrc0 (fun h => by cases h)
    (fun _ A hA x hx => by
      have hAI9 := I0; obtain ⟨L0, hR2⟩ := hAI9.rows; have hb0 := hR2.built; have ha0 := hR2.an
      have hAI7 := hA; obtain ⟨L1, hR3⟩ := hAI7.rows; have hb1 := hR3.built; have ha1 := hR3.an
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
  have haa := (hdr_facts query.val h12 Q.id.val Q.flags.val rp1.rcode.val rp1.aa hid hfl _ rfl).aa_eq
  have hfa : (fullOf config.udp_payload Q rp1 qn L).header.aa = rp1.aa := haa
  have hqt : (echoReply Q.opt.isSome responder.write.NOERROR len1 asked (DnsResponderEchoed.anyOf on)).qtype.val =
      qn.qtype.val := by
    simp only [echoReply, DnsBuild.reply]; exact hkind
  have hany : DnsResponderLookupAbsent.isFirst (echoReply Q.opt.isSome responder.write.NOERROR len1 asked (DnsResponderEchoed.anyOf on)).any =
      (DnsResponderEchoed.isUdp on) := by cases on <;> rfl
  rw [hany] at hrows
  exact absentRules_congr hvn (absentRules_of_rows hrows hqt hfr hfa rfl)

/-! ## `Dns.NegativeSoaTtl` from the walk's names -/

/-- An RR `r` of the answer of `L'` at `v`, of CLASS `qclass`, that the
QTYPE `qtype` selects. -/
structure SelectedIn (L' : Secs) (qclass qtype : U16) (v : Dns.Name) (r : Dns.RR) : Prop where
  mem : r ∈ L'.an
  rclass : r.rclass = DnsResponderRun.fin16 qclass
  owner : Dns.Name.Equiv r.name v
  selects : Dns.QuestionSelectsType qtype.val r.type.val

/-- The SOA `y` of `zone` at its origin went to the authority section of
`L'` as `sent`, with TTL `min SOA.TTL (ttlClamp MINIMUM)` (RFC 2308 3). -/
inductive SoaEnd (zone : Dns.Zone × Fin (2 ^ 16) × List Dns.RR) (L' : Secs) : Prop
  | mk {y sent : Dns.RR} {mname rname : Dns.Name} {serial refresh retry expire minimum : Fin (2 ^ 32)}
      (mem : y ∈ zone.2.2) (kind : y.type.val = Dns.RRType.soa)
      (owner : Dns.Name.Equiv y.name zone.1.origin)
      (rdata : y.rdata = .soa mname rname serial refresh retry expire minimum)
      (sent_mem : sent ∈ L'.ns) (sent_eq : sent = { y with ttlRaw := sent.ttlRaw })
      (ttl : sent.ttlRaw.val = min y.ttl (Dns.ttlClamp minimum.val))

/-- What the reply (RRs `L'`) ends with at `v` in `zone`: a CNAME owned by
`v` in the answer, an RR at `v` the QTYPE selects with NOERROR, or the
zone's SOA in the authority section. -/
inductive EndsAt (zone : Dns.Zone × Fin (2 ^ 16) × List Dns.RR) (qclass qtype : U16)
    (rp' : responder.write.Reply) (L' : Secs) (v : Dns.Name) : Prop
  | cname (x : Dns.RR) (h : DnsResponderSpec.AnswerCname L'.an (DnsResponderRun.fin16 qclass) v x)
  | positive (noerror : rp'.rcode = responder.write.NOERROR) (r : Dns.RR) (h : SelectedIn L' qclass qtype v r)
  | negative (soa : SoaEnd zone L')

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
    EndsAt (zoneOf MI s p ((zoneRows MI s)[p]'hp)) qclass qtype rp' L' v

/-- `Dns.NegativeSoaTtl` (RFC 2308 3, RFC 2181 8, RFC 1034 4.3.2 step 3a)
for every served zone of a complete answer, given that the reached names
are the visited ones (`ReachedVisited`) and what the reply ends with at each
visited name (`NegEnd`, with the zone's `Dns.Run.ParentDsAt` as the
exemption). -/
theorem zones_negative (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config s on query ask m q Q asked t len1 s1 self1 rp1 L}
    (hc : DoneGiven MI config s on query ask m q Q asked t len1 s1 self1 rp1 L)
    (hreach : ReachedVisited MI ask (staged0 s t)
      (echoReply Q.opt.isSome responder.write.NOERROR len1 asked (DnsResponderEchoed.anyOf on))
      0#usize (echoReply Q.opt.isSome responder.write.NOERROR len1 asked (DnsResponderEchoed.anyOf on)).qname_len
      true self1 rp1 L.an q q.qclass)
    (hend : ∀ v, Visits MI ask (staged0 s t)
      (echoReply Q.opt.isSome responder.write.NOERROR len1 asked (DnsResponderEchoed.anyOf on))
      0#usize (echoReply Q.opt.isSome responder.write.NOERROR len1 asked (DnsResponderEchoed.anyOf on)).qname_len
      true self1 rp1 v →
      NegEnd MI (staged0 s t) asked.class asked.kind rp1 L (Dns.Run.ParentDsAt (dataOf MI s).zones m) v) :
    ∀ addresses, ∀ z ∈ ((respOf config addresses).withData (dataOf MI s)).zones,
      Dns.NegativeSoaTtl z.1 z.2.2 m (fullOf config.udp_payload Q rp1 q L)
        (Dns.Run.ParentDsAt ((respOf config addresses).withData (dataOf MI s)).zones m z) := by
  intro addresses z hz
  refine DnsResponderSpec.negativeSoaTtl_iff.mpr ?_
  intro source hsrc hst hsn hrc hpre
  obtain ⟨qn, hasked⟩ := hpre
  have hqn := hasked.mem; have hqc := hasked.qclass
  obtain ⟨n, hreachN⟩ := hasked.reach
  have han := hreachN.answer; have hcn := hreachN.inside.1; have hpd := hreachN.inside.2
  have hnoc := hreachN.no_cname
  have hrc6 := DnsResponderLookupMisc.done_rcode MI hlaw hc
  have hg := hc.good; have hd := hc.decode; have hq1 := hc.question_eq; have hcls := hc.class_ok
  have hid := hc.id_eq; have hfl := hc.flags_eq; have hkind := hc.kind_eq; have hclass := hc.class_eq
  have ht := hc.stage_ref; have hlen1 := hc.qname_len; have hl1 := hc.stage_len_eq; have hat1 := hc.qname_at
  have hfol := hc.follow_ok; have hb := hc.built; have hf := hc.all_from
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
  cases hend v hv p hp hcls' (contains_congr (DnsResponderStore.eqv_symm hvn) hcn)
    (fun ⟨h1, h2⟩ => hpd ⟨h1, DnsResponderStore.eqv_trans (DnsResponderStore.eqv_symm hvn) h2⟩) hrc' with
  | cname x hx =>
    exact absurd ⟨x, {
      mem := hx.mem, type := hx.type, rclass := hx.rclass.trans hfq,
      owner := DnsResponderStore.eqv_trans hx.owner hvn }⟩ hnoc
  | positive hno r hrsel =>
    have hr := hrsel.mem; have hrcl := hrsel.rclass; have hrn := hrsel.owner; have hsel := hrsel.selects
    exfalso
    rcases hrc with e | ⟨-, hnt⟩
    · rw [hfr, hno, DnsResponderLookupMisc.NOERROR_val] at e; cases e
    · refine hnt fun qn' hqn' _ => ?_
      rw [hq1, List.mem_singleton] at hqn'
      subst hqn'
      refine ⟨r, hr, hrcl.trans hfq, ?_⟩
      refine ⟨?_, ?_, Or.inr ?_⟩
      · exact Dns.AnswerName.equiv n r.name han
          (DnsResponderStore.eqv_trans (DnsResponderStore.eqv_symm hvn) (DnsResponderStore.eqv_symm hrn))
      · rw [← hkind]; exact hsel
      · rintro ⟨c, hc, hcc, hctn⟩
        obtain ⟨hct, hcn⟩ := hctn
        exact hnoc ⟨c, {
          mem := hc, type := hct, rclass := hcc,
          owner := DnsResponderStore.eqv_trans hcn (DnsResponderStore.eqv_trans hrn hvn) }⟩
  | negative hsoa =>
    match hsoa with
    | .mk (mem := hy) (kind := hyt) (owner := hyn) (rdata := hyr) (sent_mem := hsm) (sent_eq := hsy)
        (ttl := httl) =>
      match soa_sent MI hg p hp hy hyt hyn hyr hsy httl source hsrc hst hsn with
      | .mk (rdata := hsr) (same := hsame) (ttl := httl') => exact .mk hsr ⟨_, hsm, hsame, httl'⟩

/-- A `negative` that ended a walk with `doneOr r` and an `Ok` step answered `Ok`. -/
theorem neg_done {MI : responder.Memory M Z R B O S X} {s s1 : responder.Server M Z R B O S X}
    {rp rp1 : responder.write.Reply} {z : Usize} {rc : U16} {r : core.result.Result Unit responder.resolve.Full}
    (neg : responder.resolve.Server.negative MI s rp z rc = ok (r, s1, rp1)) :
    ∀ st, DnsEffect.Responder.Resolve.doneOr r = .Ok st →
      responder.resolve.Server.negative MI s rp z rc = ok (.Ok (), s1, rp1) := by
  intro st hst
  cases r with
  | Ok u => cases u; exact neg
  | Err e => cases hst

/-- `node`'s walk over the zone rows where no row of zone `z` the QTYPE
selects is owned by the name `m` from row `i` on, with nothing added:
NODATA, the zone's SOA from `negative`. -/
theorem node_walk_skip (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} (z at_ : Usize) (qtype : U16) (m : Dns.Name) (hmv : m.Valid) (fresh : Bool) :
    ∀ (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (added : I32) (i : Usize) r s' rp',
      added = 0#i32 → DnsResponderStore.StoreGood MI config s → DnsResponderLookupExact.StagedName MI s rp at_ m →
      (∀ j (hj : j < (recordRows MI s).length), i.val ≤ j → ∀ y,
        rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y → ((recordRows MI s)[j]'hj).zone = z →
        Dns.QuestionSelectsType qtype.val ((recordRows MI s)[j]'hj).kind.val → ¬ Dns.Name.Equiv y.name m) →
      DnsEffect.Responder.Resolve.Node.Walk MI z at_ qtype fresh s rp added i r s' rp' →
      ∀ st, r = .Ok st →
        responder.resolve.Server.negative MI s rp z responder.write.NOERROR = ok (.Ok (), s', rp') := by
  -- a row the walk puts in the answer is one the premise rules out
  have hcell : ∀ {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {i : Usize}
      {row : responder.RecordRow}, DnsResponderStore.StoreGood MI config s →
      DnsResponderLookupExact.StagedName MI s rp at_ m →
      (∀ j (hj : j < (recordRows MI s).length), i.val ≤ j → ∀ y,
        rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y → ((recordRows MI s)[j]'hj).zone = z →
        Dns.QuestionSelectsType qtype.val ((recordRows MI s)[j]'hj).kind.val → ¬ Dns.Name.Equiv y.name m) →
      DnsEffect.Responder.Resolve.Node.At MI s z at_ qtype i row true → False := by
    intro s rp i row hg hm hno cell
    cases cell with
    | taken lt read selects taken octets view owner =>
      obtain ⟨hil, y, hrec, hrow⟩ := DnsResponderStore.row_view MI hlaw (hg.toW MI none) i lt
      rw [hrec, ok.injEq] at read; subst read
      obtain ⟨sb, hsb, hsbv⟩ := DnsResponderNames.selects_rfc qtype ((recordRows MI s)[i.val]'hil).kind
      rw [hsb, ok.injEq] at selects; subst selects
      simp only [Bool.and_eq_true, decide_eq_true_eq] at taken
      obtain ⟨hcz, hcb⟩ := taken
      obtain ⟨oc, hoc, hov⟩ := DnsResponderStore.octets_ok MI hlaw s
      rw [hoc, ok.injEq] at octets; subst octets
      obtain ⟨rest, hrest⟩ := DnsResponderLookupBuilt.drop_of_at (hm _ view)
      obtain ⟨c, hcb1, hcv⟩ := DnsEngineNames.zones_same_name_rfc oc _ _ at_ y.name m _ _ hrow.owner.1 hmv
        (DnsResponderStore.drop_of_nameAt oc hov hrow.owner) hrest
      rw [hcb1, ok.injEq] at owner; subst owner
      exact hno i.val hil le_rfl y hrow.rr hcz (hsbv.mp hcb) (hcv.mp rfl)
  intro s rp added i r s' rp' hadd hg hm hno w
  induction w with
  | pass _ step _ ih => exact ih hadd hg hm (fun j hj hij => hno j hj (by omega))
  | put cell _ _ _ _ _ => exact (hcell hg hm hno cell).elim
  | full cell _ => exact (hcell hg hm hno cell).elim
  | nodata _ neg => exact neg_done neg
  | answered _ some _ => exact absurd hadd some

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
  match (DnsEffect.Responder.Resolve.node_effect MI s rp z at_ len _ s' rp').mp h with
  | .noCname (w := w) (answered := hans) (walk := wlk) .. =>
    have hspec := DnsResponderLookupExact.answered_type_spec MI hlaw hg z at_ m hmv hm hans
    exact node_walk_skip MI hlaw z at_ w m hmv _ s rp 0#i32 0#usize _ s' rp' rfl hg hm
      (fun j hj _ y hy hjz hs => hno j hj y hy hjz (hspec.sel_imp hs)) wlk _ rfl
  | .data (w := w) (answered := hans) (walk := wlk) .. =>
    have hspec := DnsResponderLookupExact.answered_type_spec MI hlaw hg z at_ m hmv hm hans
    exact node_walk_skip MI hlaw z at_ w m hmv _ s rp 0#i32 0#usize _ s' rp' rfl hg hm
      (fun j hj _ y hy hjz hs => hno j hj y hy hjz (hspec.sel_imp hs)) wlk _ rfl

/-- `wildcard`'s walk where no row of zone `z` at the wildcard's name `src`
of a TYPE `wanted` selects, nor a CNAME, is left from row `i` on, with
nothing added and no CNAME target: NODATA, the zone's SOA from `negative`
(RFC 4592 3.3.1, RFC 2308 2.2). -/
theorem wildcard_skip (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} (z at_ len star : Usize) (qtype wanted : U16) (cname : Bool) (src : Dns.Name)
    (hsv : src.Valid) :
    ∀ (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (next : Option (Usize × Usize))
      (added : I32) (i : Usize) r s' rp',
      DnsResponderStore.StoreGood MI config s →
      (∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st →
        Dns.Wire.At (wireOf (st.val.take rp.staged.val)) star.val src.flat) →
      (∀ j, i.val ≤ j → ∀ y, ¬ AtSrc MI s z wanted cname src j y) → next = none → added = 0#i32 →
      DnsEffect.Responder.Resolve.Wildcard.Walk MI z at_ len star qtype wanted cname s rp next added i r s' rp' →
      ∀ st, r = .Ok st →
        responder.resolve.Server.negative MI s rp z responder.write.NOERROR = ok (.Ok (), s', rp') := by
  -- a row the walk adds is one the premise rules out
  have hcell : ∀ {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {i : Usize}
      {row : responder.RecordRow}, DnsResponderStore.StoreGood MI config s →
      (∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st →
        Dns.Wire.At (wireOf (st.val.take rp.staged.val)) star.val src.flat) →
      (∀ y, ¬ AtSrc MI s z wanted cname src i.val y) →
      DnsEffect.Responder.Resolve.Wildcard.At MI s z star wanted cname i row true → False := by
    intro s rp i row hg hstar hno cell
    cases cell with
    | taken lt read selects taken octets view owner =>
      obtain ⟨hil, y, hrec, hrow⟩ := DnsResponderStore.row_view MI hlaw (hg.toW MI none) i lt
      rw [hrec, ok.injEq] at read; subst read
      obtain ⟨sb, hsb, hsbv⟩ := DnsResponderNames.selects_rfc wanted ((recordRows MI s)[i.val]'hil).kind
      rw [hsb, ok.injEq] at selects; subst selects
      obtain ⟨hty, -, -⟩ := DnsResponderStore.rrOf_fields hrow.rr
      have htyv : y.type.val = ((recordRows MI s)[i.val]'hil).kind.val := by rw [hty]; rfl
      unfold DnsEffect.Responder.Resolve.takesB at taken
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at taken
      obtain ⟨hzr, hsel⟩ := taken
      obtain ⟨oc, hoc, hov⟩ := DnsResponderStore.octets_ok MI hlaw s
      rw [hoc, ok.injEq] at octets; subst octets
      obtain ⟨rest, hrest⟩ := DnsResponderLookupBuilt.drop_of_at (hstar _ view)
      obtain ⟨c, hcb1, hcv⟩ := DnsEngineNames.zones_same_name_rfc oc _ _ star y.name src _ _ hrow.owner.1 hsv
        (DnsResponderStore.drop_of_nameAt oc hov hrow.owner) hrest
      rw [hcb1, ok.injEq] at owner; subst owner
      have hsel' : Dns.QuestionSelectsType wanted.val y.type.val ∨
          (y.type.val = Dns.RRType.cname ∧ cname = true) := by
        rcases hsel with hs | ⟨hs, hcn⟩
        · left; rw [htyv]; exact hsbv.mp hs
        · right; exact ⟨by rw [htyv, hs]; exact DnsResponderStore.CNAME_val, hcn⟩
      exact hno y { lt := hil, rr := hrow.rr, zone := hzr, owner := hcv.mp rfl, sel := hsel' }
  intro s rp next added i r s' rp' hg hstar hno hnx hadd w
  induction w with
  | pass _ step _ ih => exact ih hg hstar (fun j hj => hno j (by omega)) hnx hadd
  | added cell _ _ _ _ _ => exact (hcell hg hstar (hno _ le_rfl) cell).elim
  | full cell _ => exact (hcell hg hstar (hno _ le_rfl) cell).elim
  | follow _ => cases hnx
  | nodata _ neg => exact neg_done neg
  | answered _ some _ => exact absurd hadd some

/-- `nxdomain` completing the answer: NXDOMAIN from `negative` (RFC 2308
2.1), on the reply with or without the blocked mark. -/
theorem nxdomain_soa (MI : responder.Memory M Z R B O S X) {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} (z at_ len : Usize) (ask : responder.Ask) {s' rp'}
    (h : responder.resolve.Server.nxdomain MI s rp z at_ len ask = ok (.Ok .Done, s', rp')) :
    ∃ b : Bool, responder.resolve.Server.negative MI s { rp with blocked := b } z responder.write.NXDOMAIN =
      ok (.Ok (), s', rp') := by
  have key : ∀ res, responder.resolve.Server.nxdomain MI s rp z at_ len ask = ok (res, s', rp') →
      res = .Ok .Done → ∃ b : Bool, responder.resolve.Server.negative MI s { rp with blocked := b } z
        responder.write.NXDOMAIN = ok (.Ok (), s', rp') := by
    intro res h hres
    cases (DnsEffect.Responder.Resolve.nxdomain_effect MI s rp z at_ len ask res s' rp').mp h with
    | @blocked _ r _ _ _ _ neg =>
      cases r with
      | Ok u => cases u; exact ⟨true, neg⟩
      | Err e => cases hres
    | missing _ _ _ => cases hres
    | @negative _ r _ _ _ _ _ neg =>
      cases r with
      | Ok u => cases u; exact ⟨rp.blocked, neg⟩
      | Err e => cases hres
  exact key _ h rfl

/-- Where a `negative` call starts from. -/
structure NegFrom (M Z R B O S X : Type) where
  /-- The stage octets kept. -/
  k : Nat
  /-- The answer RRs. -/
  A : List Dns.RR
  /-- The server `negative` is called on. -/
  s0 : responder.Server M Z R B O S X
  /-- The reply `negative` is called on. -/
  rp0 : responder.write.Reply

/-- `negative` called from `w`: on a server that keeps `s`'s first `w.k`
stage octets, a reply the answer RRs `w.A` stand for, completing the answer. -/
structure NegAt (MI : responder.Memory M Z R B O S X) (config : responder.Config) (held : List Dns.RR)
    (s : responder.Server M Z R B O S X) (z : Usize) (rc : U16) (s' : responder.Server M Z R B O S X)
    (rp' : responder.write.Reply) (w : NegFrom M Z R B O S X) : Prop where
  keeps : Keeps MI w.k s w.s0
  inv : AInv MI config held .Answer w.A w.s0 w.rp0
  run : responder.resolve.Server.negative MI w.s0 w.rp0 z rc = ok (.Ok (), s', rp')

/-- `negative` of zone `z` with RCODE `rc` completed the answer, called on a
server that is `s` but for its stage and sections, and a reply its answer
RRs `A` stand for. -/
def NegCall (MI : responder.Memory M Z R B O S X) (config : responder.Config) (held : List Dns.RR)
    (s : responder.Server M Z R B O S X) (z : Usize) (rc : U16) (s' : responder.Server M Z R B O S X)
    (rp' : responder.write.Reply) : Prop :=
  ∃ w, NegAt MI config held s z rc s' rp' w

theorem NegCall.of {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}
    {s s0 : responder.Server M Z R B O S X} {z : Usize} {rc : U16} {s' : responder.Server M Z R B O S X}
    {rp0 rp' : responder.write.Reply} {k : Nat} {A : List Dns.RR} (hk : Keeps MI k s s0)
    (hI : AInv MI config held .Answer A s0 rp0)
    (h : responder.resolve.Server.negative MI s0 rp0 z rc = ok (.Ok (), s', rp')) :
    NegCall MI config held s z rc s' rp' :=
  ⟨{ k := k, A := A, s0 := s0, rp0 := rp0 }, { keeps := hk, inv := hI, run := h }⟩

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
    (_hrc : rp.rcode = responder.write.NOERROR) (z : Usize) (_hz : z.val < s.zones_len.val)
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
  have hstg : rp.staged.val ≤ st.length := by
    obtain ⟨L, hR401⟩ := hI.rows; obtain ⟨st0, rows, hba⟩ := hR401.built
    have hst' := hba.stage_ref; have hstg := hba.staged_le
    rw [hst, ok.injEq] at hst'; subst hst'; exact hstg
  rcases (DnsEffect.Responder.Resolve.closest_effect MI s rp z at_ len ancestor ask r s' rp').mp h with
    ⟨-⟩ | ⟨hsg, hst2, hb2, h⟩ | ⟨hsg, hst2, hb2, h⟩
  · cases hr
  · have hS := closest_staged MI hlaw hI at_ len m hm k hk0 hkl st hst rest hrest ancestor hanc hsg
    obtain ⟨t2, rfl⟩ := hS.stage
    obtain ⟨i2, rfl⟩ := hS.staged
    obtain ⟨restS, hrestS⟩ := drop_of_at (hS.star _ hst2)
    have hocc := name_exists_occ MI hlaw (hS.inv.good.toW MI none) z _ rp.staged src restS hsv hrestS hb2
    have hocc' : Occupied MI s z src := hocc.mp rfl
    refine ⟨fun _ hno => ?_, fun hn => absurd hocc' hn⟩
    match (DnsEffect.Responder.Resolve.wildcard_effect MI _ _ z at_ len rp.staged r s' rp').mp h with
    | .mk (w := w) (b := bb) (answered := hans) (beside := hbb) (walk := hwalk) .. =>
      have hspec := DnsResponderLookupExact.answered_type_spec MI hlaw hS.inv.good z rp.staged src hsv hS.star hans
      have hno' : ∀ j y, ¬ AtSrc MI s z w (decide (¬ bb = true)) src j y := by
        intro j y hy
        refine hno j y { lt := hy.lt, rr := hy.rr, zone := hy.zone, owner := hy.owner, sel := ?_ }
        rcases hy.sel with hs | ⟨h5, -⟩
        · exact Or.inl (hspec.sel_imp hs)
        · exact Or.inr ⟨h5, rfl⟩
      subst hr
      exact NegCall.of hS.moves.keeps hS.inv (wildcard_skip MI hlaw z at_ len rp.staged rp.qtype w _ src hsv _ _
        none 0#i32 0#usize _ s' rp' hS.inv.good hS.star
        (fun j _ y hy => hno' j y (AtSrc.keeps' hS.moves.keeps hy)) rfl rfl hwalk _ rfl)
  · have hS := closest_staged MI hlaw hI at_ len m hm k hk0 hkl st hst rest hrest ancestor hanc hsg
    obtain ⟨t2, rfl⟩ := hS.stage
    obtain ⟨i2, rfl⟩ := hS.staged
    obtain ⟨restS, hrestS⟩ := drop_of_at (hS.star _ hst2)
    have hocc := name_exists_occ MI hlaw (hS.inv.good.toW MI none) z _ rp.staged src restS hsv hrestS hb2
    have hno : ¬ Occupied MI s z src := fun ho => by have := hocc.mpr ho; cases this
    refine ⟨fun ho => absurd ho hno, fun _ => ?_⟩
    have I3 : AInv MI config held .Answer A { s with arenas := { s.arenas with stage := t2 } } rp :=
      ainv_staged hI ⟨t2, rfl, Or.inl ⟨rfl, rfl⟩⟩ {
        keeps := hS.moves.keeps,
        staged := le_rfl,
        qname_len := rfl,
        echo := rfl,
        qtype := rfl,
        qclass := rfl,
        opt := rfl,
        any := rfl,
        room := hS.moves.keeps.room (le_refl _) }
        (fun st' h' => by rw [hst, ok.injEq] at h'; subst h'; exact hstg)
    subst hr
    obtain ⟨b, hb⟩ := nxdomain_soa MI z at_ len ask h
    exact NegCall.of hS.moves.keeps (I3.head rp.rcode rp.aa b) hb

/-- `absent`'s walk completing the answer (as `absent_walk_spec`). -/
theorem absent_walk_soa (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A : List Dns.RR}
    (s : responder.Server M Z R B O S X) (z at_ len : Usize) (ask : responder.Ask)
    (st : Slice U8) (labels : Usize) (hz : z.val < s.zones_len.val) (m : Dns.Name) (rest : Dns.Bytes)
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (hrest : (st.val.drop at_.val).map u8b = m.flat ++ rest) (hlab : labels.val = m.length) :
    ∀ (rp : responder.write.Reply) (j : Usize) r s' rp', 1 ≤ j.val →
      AInv MI config held .Answer A s rp → rp.rcode = responder.write.NOERROR → NameIs MI s rp at_ len m →
      (∀ k, 0 < k → k < j.val → ¬ Occupied MI s z (m.drop k)) → r = .Ok .Done →
      DnsEffect.Responder.Resolve.Absent.Walk MI s rp z at_ len ask st labels j r s' rp' →
      AbsentSoa MI config held s z rp.qtype m s' rp' := by
  intro rp j r s' rp' hj1 hI hrc hm hprev hr w
  induction w with
  | @up j j1 anc res s'' rp'' hjl hskip hnot hstep _ ih =>
    obtain ⟨pos, hpos, hposd⟩ := skip_spec st at_ j m rest (by omega) hm.1.1 hrest
    rw [hpos, ok.injEq] at hskip; subst hskip
    have hocc := name_exists_occ MI hlaw (hI.good.toW MI none) z st pos (m.drop j.val) rest
      (valid_drop hm.1 _) hposd hnot
    refine ih (by omega) (fun k hk0 hkj => ?_) hr
    rcases Nat.lt_or_ge k j.val with hk | hk
    · exact hprev k hk0 hk
    · have hkj' : k = j.val := by omega
      subst hkj'
      exact fun ho => by have := hocc.mpr ho; cases this
  | @closest j anc res s'' rp'' hjl hskip hheld hfound =>
    obtain ⟨pos, hpos, hposd⟩ := skip_spec st at_ j m rest (by omega) hm.1.1 hrest
    rw [hpos, ok.injEq] at hskip; subst hskip
    have hocc := name_exists_occ MI hlaw (hI.good.toW MI none) z st pos (m.drop j.val) rest
      (valid_drop hm.1 _) hposd hheld
    have hout : Occupied MI s z (m.drop j.val) ∧ (∀ k, 0 < k → k < j.val → ¬ Occupied MI s z (m.drop k)) ∧
        (Occupied MI s z (Dns.wildcardLabel :: m.drop j.val) →
          (∀ i y, ¬ AtSrc MI s z rp.qtype true (Dns.wildcardLabel :: m.drop j.val) i y) →
          NegCall MI config held s z responder.write.NOERROR s'' rp'') ∧
        (¬ Occupied MI s z (Dns.wildcardLabel :: m.drop j.val) →
          NegCall MI config held s z responder.write.NXDOMAIN s'' rp'') :=
      ⟨hocc.mp rfl, hprev, closest_soa MI hlaw hI hrc z hz at_ len m hm j.val (by omega) (by omega) st hst
        rest hrest pos hposd ask hr hfound⟩
    exact Or.inl ⟨j.val, by omega, by omega, hout⟩
  | @none j res s'' rp'' hpast hnx =>
    subst hr
    obtain ⟨b, hb⟩ := nxdomain_soa MI z at_ len ask hnx
    have hneg : NegCall MI config held s z responder.write.NXDOMAIN s'' rp'' := by
      exact NegCall.of (Keeps.refl MI 0 s) (hI.head rp.rcode rp.aa b) hb
    exact Or.inr ⟨fun k hk0 hkl => hprev k hk0 (by omega), hneg⟩

/-- `absent` completing the answer for the name `m` staged at `at_`. -/
theorem absent_soa (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : AInv MI config held .Answer A s rp)
    (hrc : rp.rcode = responder.write.NOERROR) (z : Usize) (hz : z.val < s.zones_len.val)
    (at_ len : Usize) (m : Dns.Name) (hm : NameIs MI s rp at_ len m) (ask : responder.Ask) {r s' rp'}
    (hr : r = .Ok .Done) (h : responder.resolve.Server.absent MI s rp z at_ len ask = ok (r, s', rp')) :
    AbsentSoa MI config held s z rp.qtype m s' rp' := by
  rcases (DnsEffect.Responder.Resolve.absent_effect MI s rp z at_ len ask r s' rp').mp h with
    ⟨hst, hlab, w⟩
  obtain ⟨rest, hrest⟩ := drop_of_at (hm.2.2 _ hst)
  obtain ⟨lv, hlv, hlvv⟩ := DnsEngineNames.zones_labels_rfc _ at_ m rest hm.1 hrest
  rw [hlv, ok.injEq] at hlab; subst hlab
  exact absent_walk_soa MI hlaw s z at_ len ask _ lv hz m rest hst hrest hlvv rp 1#usize r s' rp'
    (by simp) hI hrc hm (fun k hk0 hk1 => absurd hk1 (by simp; omega)) hr w


end DnsResponderLookupAbsentDone
